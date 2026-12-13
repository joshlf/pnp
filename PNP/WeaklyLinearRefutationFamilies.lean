/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WeaklyLinearResolutionCore
import PNP.WeaklyLinearExpWidthCore
import PNP.WeaklyLinearResolutionTreeLB
import PNP.PigeonholeTreeResolution
import PNP.OptimalProofSystems
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Strictly Treelike Linear CNF Families & Zero-Mathlib `§4.5` Synthesis Atlas (SCH10)

This zero-direct-Mathlib synthesis module completes the formalization of Dominik Scheder,
*Unsatisfiable Linear CNF Formulas Are Large and Complex* (`https://arxiv.org/abs/0905.1587`,
STACS 2010, `https://doi.org/10.4230/LIPIcs.STACS.2010.2490`):

1. **Strictly Treelike Linear `k`-CNF Family `schederF k` (`Theorem 1.1`):**
   - Recursively constructs Scheder's tower family `F_0 = (1, 0)`, `F_1 = (2, 1)`,
     `F_2 = (8, 6)`, `F_3 = (2048, 1544)`, ..., `F_{k+1}` with `m * 2^m` clauses and
     `m + 2^m * n` variables (`m = |F_k|, n = vars(F_k)`).
   - Proves `IsKCNF k (schederF k)`, `IsLinearCNF (schederF k)`, strict literal-finset
     uniqueness `(schederF k |>.map List.toFinset).Nodup`, constructive unsatisfiability
     `CNF.Unsatisfiable (schederF k)`, and an explicit strict Tree-Resolution refutation
     `strictTreeRes k` whose leaf count equals `(schederF k).length` with no repeated input
     clause (`IsStrictTreeRes`).
   - Provides kernel-checked concrete witnesses for `F_0`, `F_1`, `F_2 = (8, 6)` (including
     `decide` verification of strict refutation, linearity, and unsatisfiability), and
     `F_3 = (2048, 1544)`.
2. **Clocked `Type 0` Proof-Word & Walk-Budget Receipts (`checkTreeResProof`, `BMPolyTimeFn`):**
   - Connects `PigeonholeTreeResolution.checkTreeResProof` (`Primrec₂`, completeness, soundness)
     with `WeaklyLinearResolutionTreeLB.checkTreeResProof_weaklyLinear_exp_lb`, proving that
     every RPN refutation word of a weakly linear `k`-CNF (`k ≥ 2`, including `schederF k`)
     must have length at least `2^(lTight k)` (`> 2^k` for `k ≥ 9`).
   - Builds a constructive `CorePolyTimeFn` → `BMPolyTimeFn` → `InBM_P` decider
     `sch10WalkBudgetLang` checking `2 ≤ k ∧ 1 ≤ ℓ ∧ 2 * ℓ * (ℓ - 1) ≤ halfBudget`, verified
     by `decide` on `(9, 11, 256)` (`[SCH10-E1]`), `(9, 12, 256)` negative control, and
     `(1, 1, 1)` (`[SCH10-E3]`), and bridges `OptimalProofSystems` (`CoNP_Q4_Model`).
3. **Peano-Free Master Atlas & Isolated Peano-Conditional Grand Capstone:**
   - Unifies all four SCH10 modules and `[SCH10-0BB, E1..E3]` with all live classical
     Peano-free barriers (`sch10_peano_free_master_atlas`), followed by the **sole**
     declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`sch10_peano_consistent_grand_capstone`).

## Scope Fence

All lower and upper bounds in this atlas apply unconditionally to propositional DPLL /
Tree-Resolution (`DPLLRefutation`, `TreeResProof`, `checkTreeResProof`) and bounded-degree
hypergraph/CNF combinatorics. Unrelativized `P` vs. `NP`, `NP = coNP`, and classical `S¹₂`/`PA`
circuit-lower-bound provability remain open and neutral outside the single Peano capstone.
-/

set_option autoImplicit false

namespace PNP.WeaklyLinearRefutationFamilies

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.SATCertificate hiding Word
open PNP.WeaklyLinearResolutionCore
open PNP.WeaklyLinearExpWidthCore
open PNP.WeaklyLinearResolutionTreeLB
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_const core_fst core_snd)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_encodeNatB ltNatB ltNatB_iff mulNatB mulNatB_spec subNatB
    subNatB_spec core_fst_of core_snd_of core_notW core_ltNatB_of core_mulNatB_of core_subNatB_of)
open PNP.ClockedPratt75PrimalityRepair (core_andW inBM_P_of_corePolyTimeFn)

/-! ## Section 1: Strictly Treelike Linear `k`-CNF Family `schederF` (`Theorem 1.1`) -/

/-- `j`-th binary digit (`Bool`) of `i : Nat`. -/
def bitBool (i j : Nat) : Bool :=
  decide ((i / 2 ^ j) % 2 = 1)

/-- Convert a Boolean predicate on `{0, ..., m - 1}` into a natural number `< 2 ^ m`. -/
def bitsToNat : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat m (fun j => b (j + 1))

private theorem bitsToNat_lt : ∀ (m : Nat) (b : Nat → Bool), bitsToNat m b < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, b => by
      have ih := bitsToNat_lt m (fun j => b (j + 1))
      dsimp only [bitsToNat]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
      cases b 0 <;> simp <;> omega

private theorem bitBool_bitsToNat :
    ∀ (m : Nat) (b : Nat → Bool) (j : Nat), j < m → bitBool (bitsToNat m b) j = b j
  | 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | m + 1, b, 0, _ => by
      dsimp only [bitBool, bitsToNat]
      rw [Nat.pow_zero, Nat.div_one]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hm0 : (0 + 2 * bitsToNat m (fun j => b (j + 1))) % 2 = 0 := by omega
        rw [hm0]
        rfl
      · simp only [↓reduceIte]
        have hm1 : (1 + 2 * bitsToNat m (fun j => b (j + 1))) % 2 = 1 := by omega
        rw [hm1]
        rfl
  | m + 1, b, j + 1, hj => by
      have ih := bitBool_bitsToNat m (fun t => b (t + 1)) j (by omega)
      dsimp only [bitBool, bitsToNat] at ih ⊢
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat m (fun t => b (t + 1))) /
          2 ^ (j + 1) = bitsToNat m (fun t => b (t + 1)) / 2 ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
        have hhalf : ((if b 0 then 1 else 0) + 2 * bitsToNat m (fun t => b (t + 1))) / 2 =
            bitsToNat m (fun t => b (t + 1)) := by
          cases b 0
          · simp
          · simp; omega
        rw [hhalf]
      rw [hdiv]
      exact ih

/-- Fresh top variable `x_j` inside `Fin (m + 2 ^ m * n)`. -/
def schederTopVar (m n : Nat) (j : Fin m) : Fin (m + 2 ^ m * n) :=
  ⟨j.val, by omega⟩

/-- Variable `u` inside copy `i < 2 ^ m` of block size `n` in `Fin (m + 2 ^ m * n)`. -/
def schederBlockVar (m n : Nat) (i : Fin (2 ^ m)) (u : Fin n) : Fin (m + 2 ^ m * n) :=
  ⟨m + i.val * n + u.val, by
    have hi : i.val + 1 ≤ 2 ^ m := i.isLt
    have hm1 : (i.val + 1) * n ≤ 2 ^ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at hm1
    omega⟩

private theorem schederTopVar_ne_blockVar (m n : Nat) (j : Fin m) (i : Fin (2 ^ m))
    (u : Fin n) : schederTopVar m n j ≠ schederBlockVar m n i u := by
  intro h
  have hv := Fin.mk.inj h
  have hj := j.isLt
  omega

private theorem schederTopVar_inj (m n : Nat) : Function.Injective (schederTopVar m n) := by
  intro j₁ j₂ h
  exact Fin.ext (Fin.mk.inj h)

private theorem schederBlockVar_inj (m n : Nat) {i₁ i₂ : Fin (2 ^ m)} {u₁ u₂ : Fin n}
    (h : schederBlockVar m n i₁ u₁ = schederBlockVar m n i₂ u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  have hv := Fin.mk.inj h
  have hu1 := u₁.isLt
  have hu2 := u₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
        have hm : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hm
        omega
    | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
            have hm : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
            rw [Nat.succ_mul] at hm
            omega
  have hu : u₁.val = u₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hu⟩

/-- Embed a clause `c : Clause n` into copy `i` inside `Fin (m + 2 ^ m * n)`. -/
def liftClauseBlock (m n : Nat) (i : Fin (2 ^ m)) (c : Clause n) : Clause (m + 2 ^ m * n) :=
  c.map (fun l => ⟨schederBlockVar m n i l.var, l.sign⟩)

/-- The `j`-th clause of the `i`-th modified copy `F̃_k^{(i)}` inside `F_{k+1}`. -/
def schederClauseAt {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length)) (j : Fin F.length) :
    Clause (F.length + 2 ^ F.length * n) :=
  ⟨schederTopVar F.length n j, bitBool i.val j.val⟩ ::
    liftClauseBlock F.length n i (F[j.val])

/-- Full `i`-th modified block `F̃_k^{(i)}` of `|F|` clauses. -/
def schederBlockClauses {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length)) :
    CNF (F.length + 2 ^ F.length * n) :=
  (List.finRange F.length).map (schederClauseAt F i)

/-- One Scheder recursive lifting step `F ↦ F_{k+1}` over `|F| + 2^|F| * n` variables. -/
def schederNextCNF {n : Nat} (F : CNF n) : CNF (F.length + 2 ^ F.length * n) :=
  (List.finRange (2 ^ F.length)).flatMap (schederBlockClauses F)

/-- Paired `(schederN k, schederF k)` recursive construction starting at `F_0 = (0, [[]])`. -/
def schederCNF : (k : Nat) → Σ n : Nat, CNF n
  | 0 => ⟨0, [[]]⟩
  | k + 1 =>
      let prev := schederCNF k
      ⟨prev.2.length + 2 ^ prev.2.length * prev.1, schederNextCNF prev.2⟩

/-- Variable count `schederN k` of Scheder's `k`-CNF `F_k`. -/
def schederN (k : Nat) : Nat := (schederCNF k).1

/-- Scheder's linear `k`-CNF family `schederF k : CNF (schederN k)` (`Theorem 1.1`). -/
def schederF (k : Nat) : CNF (schederN k) := (schederCNF k).2

private theorem schederNextCNF_length {n : Nat} (F : CNF n) :
    (schederNextCNF F).length = F.length * 2 ^ F.length := by
  dsimp only [schederNextCNF]
  rw [List.length_flatMap]
  have hmap : ((List.finRange (2 ^ F.length)).map
      (fun i => (schederBlockClauses F i).length)) =
      List.replicate (2 ^ F.length) F.length := by
    refine List.ext_getElem (by simp) fun p hp1 hp2 => by
      simp only [schederBlockClauses, List.getElem_map, List.getElem_replicate,
        List.length_map, List.length_finRange]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Exact step recurrence for `(schederF (k + 1)).length`: `m * 2^m` where `m = |F_k|`. -/
theorem schederF_length_succ (k : Nat) :
    (schederF (k + 1)).length = (schederF k).length * 2 ^ (schederF k).length :=
  schederNextCNF_length (schederCNF k).2

/-- Exact step recurrence for variable count `schederN (k + 1) = |F_k| + 2^|F_k| * schederN k`. -/
theorem schederN_succ (k : Nat) :
    schederN (k + 1) = (schederF k).length + 2 ^ (schederF k).length * schederN k := rfl

private theorem liftClauseBlock_clean {m n : Nat} (i : Fin (2 ^ m)) {c : Clause n}
    (hc : clauseIsClean c) : clauseIsClean (liftClauseBlock m n i c) := by
  dsimp only [clauseIsClean, liftClauseBlock] at hc ⊢
  rw [List.map_map]
  have hcomp : Lit.var ∘ (fun l : Lit n =>
      (⟨schederBlockVar m n i l.var, l.sign⟩ : Lit (m + 2 ^ m * n))) =
      (fun u : Fin n => schederBlockVar m n i u) ∘ Lit.var := rfl
  rw [hcomp, ← List.map_map]
  exact hc.map fun u₁ u₂ h => (schederBlockVar_inj m n h).2

private theorem liftClauseBlock_var_mem {m n : Nat} (i : Fin (2 ^ m)) {c : Clause n}
    {v : Fin (m + 2 ^ m * n)} :
    v ∈ clauseVars (liftClauseBlock m n i c) ↔
      ∃ u ∈ clauseVars c, schederBlockVar m n i u = v := by
  simp only [mem_clauseVars_iff, liftClauseBlock, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l.var, ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨⟨schederBlockVar m n i l.var, l.sign⟩, ⟨l, hl, rfl⟩, rfl⟩

private theorem schederClauseAt_clean {n : Nat} {F : CNF n} (hclean : ∀ c ∈ F, clauseIsClean c)
    (i : Fin (2 ^ F.length)) (j : Fin F.length) :
    clauseIsClean (schederClauseAt F i j) := by
  dsimp only [schederClauseAt, clauseIsClean]
  rw [List.map_cons, List.nodup_cons]
  refine ⟨?_, liftClauseBlock_clean i (hclean F[j.val] (List.getElem_mem _))⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨l, hl, hvar⟩
  rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
  exact schederTopVar_ne_blockVar F.length n j i l₀.var hvar.symm

private theorem schederClauseAt_vars {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length))
    (j : Fin F.length) :
    clauseVars (schederClauseAt F i j) =
      insert (schederTopVar F.length n j) (clauseVars (liftClauseBlock F.length n i F[j.val])) := by
  ext v
  simp only [schederClauseAt, mem_clauseVars_iff, List.mem_cons, Finset.mem_insert]
  constructor
  · rintro ⟨l, rfl | hl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨l, hl, rfl⟩
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨⟨schederTopVar F.length n j, bitBool i.val j.val⟩, Or.inl rfl, rfl⟩
    · exact ⟨l, Or.inr hl, rfl⟩

private theorem schederClauseAt_eval_iff {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length))
    (j : Fin F.length) (a : Assignment (F.length + 2 ^ F.length * n)) :
    Clause.eval (schederClauseAt F i j) a =
      ((a (schederTopVar F.length n j) == bitBool i.val j.val) ||
        Clause.eval F[j.val] (fun u => a (schederBlockVar F.length n i u))) := by
  dsimp only [schederClauseAt, Clause.eval_cons, Lit.eval]
  congr 1
  dsimp only [liftClauseBlock, Clause.eval, Lit.eval]
  induction F[j.val] with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, List.any_cons, ih]

private theorem schederBlockClauses_length {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length)) :
    (schederBlockClauses F i).length = F.length := by
  simp [schederBlockClauses]

private theorem mem_schederNextCNF_iff {n : Nat} {F : CNF n}
    {c : Clause (F.length + 2 ^ F.length * n)} :
    c ∈ schederNextCNF F ↔
      ∃ (i : Fin (2 ^ F.length)) (j : Fin F.length), c = schederClauseAt F i j := by
  simp only [schederNextCNF, schederBlockClauses, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j, rfl⟩

private theorem mem_liftClauseBlock_iff {m n : Nat} {i : Fin (2 ^ m)} {c : Clause n}
    {l' : Lit (m + 2 ^ m * n)} :
    l' ∈ liftClauseBlock m n i c ↔
      ∃ l ∈ c, (⟨schederBlockVar m n i l.var, l.sign⟩ : Lit (m + 2 ^ m * n)) = l' := by
  simp [liftClauseBlock]

private theorem getElem_toFinset_ne {n : Nat} :
    ∀ {F : CNF n}, (F.map List.toFinset).Nodup →
      ∀ {j₁ j₂ : Fin F.length}, j₁ ≠ j₂ → F[j₁.val].toFinset ≠ F[j₂.val].toFinset
  | [], _, j₁, _, _ => Fin.elim0 j₁
  | _ :: cs, hnd, j₁, j₂, hne => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases j₁ with ⟨_ | k₁, hk₁⟩ <;> rcases j₂ with ⟨_ | k₂, hk₂⟩
      · exact absurd rfl hne
      · intro heq
        have hk₂' : k₂ < cs.length := by simp at hk₂; omega
        exact hnd.1 ⟨cs[k₂]'hk₂', List.getElem_mem hk₂', heq.symm⟩
      · intro heq
        have hk₁' : k₁ < cs.length := by simp at hk₁; omega
        exact hnd.1 ⟨cs[k₁]'hk₁', List.getElem_mem hk₁', heq⟩
      · have hne' : k₁ ≠ k₂ := fun h => hne (Fin.ext (by dsimp; omega))
        have hk_ne : (⟨k₁, by simp at hk₁; omega⟩ : Fin cs.length) ≠
            ⟨k₂, by simp at hk₂; omega⟩ := fun h => hne' (congrArg Fin.val h)
        exact getElem_toFinset_ne hnd.2 hk_ne

private theorem schederClauseAt_toFinset_inj {n k : Nat} {F : CNF n} (hkF : IsKCNF k F)
    (hnd : (F.map List.toFinset).Nodup)
    {i₁ i₂ : Fin (2 ^ F.length)} {j₁ j₂ : Fin F.length}
    (heq : (schederClauseAt F i₁ j₁).toFinset = (schederClauseAt F i₂ j₂).toFinset) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have htop_mem : (⟨schederTopVar F.length n j₁, bitBool i₁.val j₁.val⟩ :
      Lit (F.length + 2 ^ F.length * n)) ∈ schederClauseAt F i₂ j₂ := by
    rw [← List.mem_toFinset, ← heq, List.mem_toFinset]
    exact List.mem_cons_self
  rcases List.mem_cons.mp htop_mem with htop_eq | hblk_mem
  · have hv := congrArg Lit.var htop_eq
    have hs := congrArg Lit.sign htop_eq
    have hj : j₁ = j₂ := schederTopVar_inj F.length n hv
    subst hj
    refine ⟨?_, rfl⟩
    cases k with
    | zero =>
        have hlen_le1 : F.length ≤ 1 := by
          by_contra hgt
          have h0 : 0 < F.length := by omega
          have h1 : 1 < F.length := by omega
          have hc0 : F[0].length = 0 := (hkF F[0] (List.getElem_mem _)).length_eq
          have hc1 : F[1].length = 0 := (hkF F[1] (List.getElem_mem _)).length_eq
          have hn0 : F[0] = [] := List.eq_nil_of_length_eq_zero hc0
          have hn1 : F[1] = [] := List.eq_nil_of_length_eq_zero hc1
          have hne := getElem_toFinset_ne hnd (j₁ := ⟨0, h0⟩) (j₂ := ⟨1, h1⟩)
            (fun h => by have := Fin.mk.inj h; omega)
          simp only [hn0, hn1, ne_eq, not_true_eq_false] at hne
        have hm1 : F.length = 1 := by have hjlt := j₁.isLt; omega
        have hj0 : j₁.val = 0 := by have hjlt := j₁.isLt; omega
        rw [hj0] at hs
        rcases i₁ with ⟨v₁, hv₁_lt⟩
        rcases i₂ with ⟨v₂, hv₂_lt⟩
        have hv₁2 : v₁ < 2 := by
          calc v₁ < 2 ^ F.length := hv₁_lt
            _ = 2 := by rw [hm1, Nat.pow_one]
        have hv₂2 : v₂ < 2 := by
          calc v₂ < 2 ^ F.length := hv₂_lt
            _ = 2 := by rw [hm1, Nat.pow_one]
        have hs' : bitBool v₁ 0 = bitBool v₂ 0 := hs
        simp only [bitBool, Nat.pow_zero, Nat.div_one] at hs'
        have hmod1 : v₁ = 0 ∨ v₁ = 1 := by omega
        have hmod2 : v₂ = 0 ∨ v₂ = 1 := by omega
        have hv : v₁ = v₂ := by
          rcases hmod1 with rfl | rfl <;> rcases hmod2 with rfl | rfl <;>
            first | rfl | cases hs'
        exact Fin.ext hv
    | succ k' =>
        have hcl_len : F[j₁.val].length = k' + 1 :=
          (hkF F[j₁.val] (List.getElem_mem _)).length_eq
        have hpos : 0 < F[j₁.val].length := by omega
        let l₀ : Lit n := F[j₁.val][0]
        have hl₀_mem : l₀ ∈ F[j₁.val] := List.getElem_mem _
        have hblk : (⟨schederBlockVar F.length n i₁ l₀.var, l₀.sign⟩ :
            Lit (F.length + 2 ^ F.length * n)) ∈ schederClauseAt F i₂ j₁ := by
          rw [← List.mem_toFinset, ← heq, List.mem_toFinset]
          exact List.mem_cons_of_mem _ (mem_liftClauseBlock_iff.mpr ⟨l₀, hl₀_mem, rfl⟩)
        rcases List.mem_cons.mp hblk with htop_blk | hblk2
        · exfalso
          exact schederTopVar_ne_blockVar F.length n j₁ i₁ l₀.var (congrArg Lit.var htop_blk).symm
        · rcases mem_liftClauseBlock_iff.mp hblk2 with ⟨l', _, hl'eq⟩
          have hi : i₂ = i₁ := (schederBlockVar_inj F.length n (congrArg Lit.var hl'eq)).1
          exact hi.symm
  · exfalso
    rcases mem_liftClauseBlock_iff.mp hblk_mem with ⟨l₀, _, hl₀⟩
    exact schederTopVar_ne_blockVar F.length n j₁ i₂ l₀.var (congrArg Lit.var hl₀).symm

private theorem flatMap_nodup_of_inj {α β γ : Type*} (l₁ : List α) (l₂ : α → List β)
    (f : α → β → γ)
    (hl₁ : l₁.Nodup) (hl₂ : ∀ a, (l₂ a).Nodup)
    (hinj : ∀ a₁ a₂ b₁ b₂, a₁ ∈ l₁ → a₂ ∈ l₁ → b₁ ∈ l₂ a₁ → b₂ ∈ l₂ a₂ →
      f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (l₁.flatMap (fun a => (l₂ a).map (f a))).Nodup := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
      simp only [List.nodup_cons] at hl₁
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Nodup.map_on (fun b₁ hb₁ b₂ hb₂ heq =>
          (hinj a a b₁ b₂ List.mem_cons_self List.mem_cons_self hb₁ hb₂ heq).2) (hl₂ a)
      · exact ih hl₁.2 (fun a₁ a₂ b₁ b₂ h₁ h₂ hb₁ hb₂ heq =>
          hinj a₁ a₂ b₁ b₂ (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂) hb₁ hb₂ heq)
      · intro x hx₁ y hy heq
        subst heq
        rcases List.mem_map.mp hx₁ with ⟨b₁, hb₁, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a₂, ha₂, hx₂⟩
        rcases List.mem_map.mp hx₂ with ⟨b₂, hb₂, heq2⟩
        have haeq := (hinj a a₂ b₁ b₂ List.mem_cons_self (List.mem_cons_of_mem _ ha₂)
          hb₁ hb₂ heq2.symm).1
        exact hl₁.1 (haeq ▸ ha₂)

private theorem schederNextCNF_preserves {n k : Nat} {F : CNF n}
    (hkF : IsKCNF k F) (hlin : IsLinearCNF F)
    (hnd : (F.map List.toFinset).Nodup) (hunsat : CNF.Unsatisfiable F) :
    IsKCNF (k + 1) (schederNextCNF F) ∧
    IsLinearCNF (schederNextCNF F) ∧
    ((schederNextCNF F).map List.toFinset).Nodup ∧
    CNF.Unsatisfiable (schederNextCNF F) := by
  have hcleanF : ∀ c ∈ F, clauseIsClean c := fun c hc => (hkF c hc).1
  have hk_clause : ∀ (i : Fin (2 ^ F.length)) (j : Fin F.length),
      IsKClause (k + 1) (schederClauseAt F i j) := by
    intro i j
    have hcl := schederClauseAt_clean hcleanF i j
    have hlen : (schederClauseAt F i j).length = k + 1 := by
      dsimp only [schederClauseAt, liftClauseBlock]
      rw [List.length_cons, List.length_map, (hkF F[j.val] (List.getElem_mem _)).length_eq]
    refine ⟨hcl, ?_⟩
    calc (schederClauseAt F i j).toFinset.card
        = (schederClauseAt F i j).length := clauseIsClean_litSet_card hcl
      _ = k + 1 := hlen
  have hk_next : IsKCNF (k + 1) (schederNextCNF F) := by
    intro c hc
    rcases mem_schederNextCNF_iff.mp hc with ⟨i, j, rfl⟩
    exact hk_clause i j
  refine ⟨hk_next, ?_, ?_, ?_⟩
  · refine ⟨fun c hc => (hk_next c hc).1, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
    rcases mem_schederNextCNF_iff.mp hc₁ with ⟨i₁, j₁, rfl⟩
    rcases mem_schederNextCNF_iff.mp hc₂ with ⟨i₂, j₂, rfl⟩
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rw [Finset.mem_inter, schederClauseAt_vars, schederClauseAt_vars] at hv₁ hv₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hjne : j₁ ≠ j₂ := by
        intro hjeq; subst hjeq; exact hne rfl
      have hvar_in : ∀ {v : Fin (F.length + 2 ^ F.length * n)},
          v ∈ insert (schederTopVar F.length n j₁)
              (clauseVars (liftClauseBlock F.length n i₁ F[j₁.val])) ∧
            v ∈ insert (schederTopVar F.length n j₂)
              (clauseVars (liftClauseBlock F.length n i₁ F[j₂.val])) →
          ∃ u ∈ clauseVars F[j₁.val] ∩ clauseVars F[j₂.val],
            schederBlockVar F.length n i₁ u = v := by
        intro v hv
        rcases Finset.mem_insert.mp hv.1 with rfl | hblk₁
        · exfalso
          rcases Finset.mem_insert.mp hv.2 with htop | hblk₂
          · exact hjne (schederTopVar_inj F.length n htop)
          · rcases (liftClauseBlock_var_mem i₁).mp hblk₂ with ⟨u₂, _, hu₂⟩
            exact schederTopVar_ne_blockVar F.length n j₁ i₁ u₂ hu₂.symm
        · rcases Finset.mem_insert.mp hv.2 with htop | hblk₂
          · exfalso
            rcases (liftClauseBlock_var_mem i₁).mp hblk₁ with ⟨u₁, _, hu₁⟩
            exact schederTopVar_ne_blockVar F.length n j₂ i₁ u₁ (hu₁.trans htop).symm
          · rcases (liftClauseBlock_var_mem i₁).mp hblk₁ with ⟨u₁, hu₁, hveq₁⟩
            rcases (liftClauseBlock_var_mem i₁).mp hblk₂ with ⟨u₂, hu₂, hveq₂⟩
            have hueq : u₁ = u₂ :=
              (schederBlockVar_inj F.length n (hveq₁.trans hveq₂.symm)).2
            exact ⟨u₁, Finset.mem_inter.mpr ⟨hu₁, hueq ▸ hu₂⟩, hveq₁⟩
      obtain ⟨u₁, hu₁, rfl⟩ := hvar_in hv₁
      obtain ⟨u₂, hu₂, rfl⟩ := hvar_in hv₂
      have hcard_le1 : (clauseVars F[j₁.val] ∩ clauseVars F[j₂.val]).card ≤ 1 :=
        hlin.2 F[j₁.val] (List.getElem_mem _) F[j₂.val] (List.getElem_mem _)
          (getElem_toFinset_ne hnd hjne)
      rw [Finset.card_le_one.mp hcard_le1 u₁ hu₁ u₂ hu₂]
    · have htop_only : ∀ {v : Fin (F.length + 2 ^ F.length * n)},
          v ∈ insert (schederTopVar F.length n j₁)
              (clauseVars (liftClauseBlock F.length n i₁ F[j₁.val])) ∧
            v ∈ insert (schederTopVar F.length n j₂)
              (clauseVars (liftClauseBlock F.length n i₂ F[j₂.val])) →
          v = schederTopVar F.length n j₁ := by
        intro v hv
        rcases Finset.mem_insert.mp hv.1 with rfl | hblk₁
        · rfl
        · exfalso
          rcases (liftClauseBlock_var_mem i₁).mp hblk₁ with ⟨u₁, _, hveq₁⟩
          rcases Finset.mem_insert.mp hv.2 with htop₂ | hblk₂
          · exact schederTopVar_ne_blockVar F.length n j₂ i₁ u₁ (htop₂.symm.trans hveq₁.symm)
          · rcases (liftClauseBlock_var_mem i₂).mp hblk₂ with ⟨u₂, _, hveq₂⟩
            exact hi (schederBlockVar_inj F.length n (hveq₁.trans hveq₂.symm)).1
      exact (htop_only hv₁).trans (htop_only hv₂).symm
  · have hmap_eq : ((schederNextCNF F).map List.toFinset) =
        (List.finRange (2 ^ F.length)).flatMap
          (fun i => (List.finRange F.length).map (fun j => (schederClauseAt F i j).toFinset)) := by
      dsimp only [schederNextCNF]
      rw [List.map_flatMap]
      congr 1
      funext i
      dsimp only [schederBlockClauses]
      rw [List.map_map]
      rfl
    rw [hmap_eq]
    refine flatMap_nodup_of_inj (List.finRange (2 ^ F.length))
      (fun _ => List.finRange F.length) (fun i j => (schederClauseAt F i j).toFinset)
      (List.nodup_finRange _) (fun _ => List.nodup_finRange _) ?_
    intro i₁ i₂ j₁ j₂ _ _ _ _ heq
    exact schederClauseAt_toFinset_inj hkF hnd heq
  · intro a
    cases hev : CNF.eval (schederNextCNF F) a with
    | false => rfl
    | true =>
        exfalso
        let b : Nat → Bool := fun j =>
          if hj : j < F.length then !(a (schederTopVar F.length n ⟨j, hj⟩)) else false
        let i : Fin (2 ^ F.length) := ⟨bitsToNat F.length b, bitsToNat_lt F.length b⟩
        let aBlk : Assignment n := fun u => a (schederBlockVar F.length n i u)
        have hsat_F : CNF.eval F aBlk = true := by
          refine (CNF.eval_eq_true_iff F aBlk).mpr fun c hc => ?_
          obtain ⟨j_idx, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc
          let j : Fin F.length := ⟨j_idx, hj_lt⟩
          have hmem : schederClauseAt F i j ∈ schederNextCNF F :=
            mem_schederNextCNF_iff.mpr ⟨i, j, rfl⟩
          have hcl_ev := (CNF.eval_eq_true_iff _ a).mp hev _ hmem
          rw [schederClauseAt_eval_iff] at hcl_ev
          have hbit : bitBool i.val j.val = !(a (schederTopVar F.length n j)) := by
            have hb := bitBool_bitsToNat F.length b j.val j.isLt
            dsimp only [i, b] at hb ⊢
            simp only [j.isLt, ↓reduceDIte] at hb
            exact hb
          have htop_false : (a (schederTopVar F.length n j) == bitBool i.val j.val) = false := by
            rw [hbit]
            cases a (schederTopVar F.length n j) <;> rfl
          rw [htop_false, Bool.false_or] at hcl_ev
          exact hcl_ev
        have hfalse := hunsat aBlk
        rw [hsat_F] at hfalse
        cases hfalse

/-- **Structural Specification of Scheder's Family `schederF k` (`Theorem 1.1`):**
For every `k : Nat`, `schederF k` is an unsatisfiable linear `k`-CNF with unique clause literal
finsets and positive clause count `1 ≤ (schederF k).length`. -/
theorem schederCNF_spec : ∀ k : Nat,
    IsKCNF k (schederF k) ∧
    IsLinearCNF (schederF k) ∧
    ((schederF k).map List.toFinset).Nodup ∧
    CNF.Unsatisfiable (schederF k) ∧
    1 ≤ (schederF k).length
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · intro a; rfl
      · decide
  | k + 1 => by
      obtain ⟨hkF, hlin, hnd, hunsat, hlen⟩ := schederCNF_spec k
      obtain ⟨hk', hlin', hnd', hunsat'⟩ := schederNextCNF_preserves hkF hlin hnd hunsat
      refine ⟨hk', hlin', hnd', hunsat', ?_⟩
      rw [schederF_length_succ k]
      exact le_trans hlen (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

/-- Positive clause count `0 < (schederF k).length` for every `k : Nat`. -/
theorem schederF_len_pos (k : Nat) : 0 < (schederF k).length :=
  (schederCNF_spec k).2.2.2.2

/-- List of leaf clauses appearing across a `TreeResTree n` in pre-order traversal. -/
def treeLeafClauses {n : Nat} : TreeResTree n → List (Clause n)
  | .leaf c => [c]
  | .resolve _ _ l r => treeLeafClauses l ++ treeLeafClauses r

private theorem treeLeafClauses_length {n : Nat} (t : TreeResTree n) :
    (treeLeafClauses t).length = t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [treeLeafClauses, TreeResTree.leaves, List.length_append, ihL, ihR]

/-- A `TreeResProof F` is **strict** (Scheder `§1.1`, `Theorem 1.1`) if no two leaves share the
same clause literal finset. -/
def IsStrictTreeRes {n : Nat} {F : CNF n} (p : TreeResProof F) : Prop :=
  ((treeLeafClauses p.tree).map List.toFinset).Nodup

private def findClausePos {n : Nat} : (F : CNF n) → 0 < F.length → Clause n → Fin F.length
  | [], hpos, _ => False.elim (Nat.not_lt_zero _ hpos)
  | [c₀], _, _ => ⟨0, by simp⟩
  | c₀ :: c₁ :: cs, _, c =>
      if c₀ = c then ⟨0, by simp⟩
      else
        let r := findClausePos (c₁ :: cs) (by simp) c
        ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

private theorem findClausePos_spec {n : Nat} :
    ∀ (F : CNF n) (hpos : 0 < F.length) (c : Clause n),
      c ∈ F → F[(findClausePos F hpos c).val] = c
  | [], hpos, _, _ => False.elim (Nat.not_lt_zero _ hpos)
  | [c₀], _, c, hc => by
      simp only [List.mem_singleton] at hc
      exact hc.symm
  | c₀ :: c₁ :: cs, hpos, c, hc => by
      dsimp only [findClausePos]
      split_ifs with heq
      · exact heq
      · have hmem : c ∈ c₁ :: cs := by
          rcases List.mem_cons.mp hc with rfl | hm
          · exact absurd rfl heq
          · exact hm
        exact findClausePos_spec (c₁ :: cs) (by simp) c hmem

/-- Block top-literal prefix `{(top j, bit_j(i)) | j < |F|}` attached to block `i`. -/
def schederBlockTopLits {n : Nat} (F : CNF n) (i : Fin (2 ^ F.length)) :
    Clause (F.length + 2 ^ F.length * n) :=
  (List.finRange F.length).map
    (fun j => ⟨schederTopVar F.length n j, bitBool i.val j.val⟩)

/-- Lift a `TreeResTree n` for `F` into block `i` of `schederNextCNF F`. -/
def liftBlockTree {n : Nat} (F : CNF n) (hpos : 0 < F.length) (i : Fin (2 ^ F.length)) :
    TreeResTree n → TreeResTree (F.length + 2 ^ F.length * n)
  | .leaf c => .leaf (schederClauseAt F i (findClausePos F hpos c))
  | .resolve v c l r =>
      .resolve (schederBlockVar F.length n i v)
        (schederBlockTopLits F i ++ liftClauseBlock F.length n i c)
        (liftBlockTree F hpos i l)
        (liftBlockTree F hpos i r)

/-- Suffix of unresolved top literals `(top j, bit_j(q * 2^r))` for `j ≥ r`. -/
def tailTopClause {n : Nat} (F : CNF n) (r q : Nat) :
    Clause (F.length + 2 ^ F.length * n) :=
  ((List.finRange F.length).drop r).map
    (fun j => ⟨schederTopVar F.length n j, bitBool (q * 2 ^ r) j.val⟩)

/-- Binary resolution tree eliminating top variables `0 .. r - 1` above `2^r` lifted block trees. -/
def buildTopTree {n : Nat} (F : CNF n) (hpos : 0 < F.length) (t : TreeResTree n) :
    (r q : Nat) → r ≤ F.length → q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length →
      TreeResTree (F.length + 2 ^ F.length * n)
  | 0, q, _, hq =>
      liftBlockTree F hpos ⟨q, by simpa using hq⟩ t
  | r + 1, q, hr_le, hq =>
      let right := buildTopTree F hpos t r (2 * q) (by omega) (by
        have h1 : (2 * q) * 2 ^ r + 2 ^ r ≤ q * 2 ^ (r + 1) + 2 ^ (r + 1) := by
          rw [Nat.pow_succ]; ring_nf; omega
        exact le_trans h1 hq)
      let left := buildTopTree F hpos t r (2 * q + 1) (by omega) (by
        have h1 : (2 * q + 1) * 2 ^ r + 2 ^ r = q * 2 ^ (r + 1) + 2 ^ (r + 1) := by
          rw [Nat.pow_succ]; ring
        exact h1 ▸ hq)
      .resolve (schederTopVar F.length n ⟨r, hr_le⟩) (tailTopClause F (r + 1) q) left right

private theorem liftBlockTree_leaves {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) (t : TreeResTree n) :
    (liftBlockTree F hpos i t).leaves = t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [liftBlockTree, TreeResTree.leaves, ihL, ihR]

private theorem liftBlockTree_leafClauses {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) (t : TreeResTree n) :
    treeLeafClauses (liftBlockTree F hpos i t) =
      (treeLeafClauses t).map (fun c => schederClauseAt F i (findClausePos F hpos c)) := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [liftBlockTree, treeLeafClauses, List.map_append, ihL, ihR]

private theorem mem_liftBlockTree_root_of_orig {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) (t : TreeResTree n) (ht : t.isValid F = true)
    {l : Lit n} (hl : l ∈ t.rootClause) :
    (⟨schederBlockVar F.length n i l.var, l.sign⟩ : Lit (F.length + 2 ^ F.length * n)) ∈
      (liftBlockTree F hpos i t).rootClause := by
  cases t with
  | leaf c =>
      have hc : c ∈ F := of_decide_eq_true ht
      have heq := findClausePos_spec F hpos c hc
      dsimp only [liftBlockTree, TreeResTree.rootClause, schederClauseAt]
      apply List.mem_cons_of_mem
      apply mem_liftClauseBlock_iff.mpr
      refine ⟨l, ?_, rfl⟩
      rw [heq]; exact hl
  | resolve _ c _ _ =>
      dsimp only [liftBlockTree, TreeResTree.rootClause]
      apply List.mem_append.mpr
      right
      exact mem_liftClauseBlock_iff.mpr ⟨l, hl, rfl⟩

private theorem mem_liftBlockTree_root_cases {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) (t : TreeResTree n) (ht : t.isValid F = true)
    {lt : Lit (F.length + 2 ^ F.length * n)}
    (hlt : lt ∈ (liftBlockTree F hpos i t).rootClause) :
    lt ∈ schederBlockTopLits F i ∨
      ∃ l ∈ t.rootClause,
        (⟨schederBlockVar F.length n i l.var, l.sign⟩ : Lit (F.length + 2 ^ F.length * n)) = lt := by
  cases t with
  | leaf c =>
      have hc : c ∈ F := of_decide_eq_true ht
      have heq := findClausePos_spec F hpos c hc
      dsimp only [liftBlockTree, TreeResTree.rootClause, schederClauseAt] at hlt
      rcases List.mem_cons.mp hlt with rfl | hblk
      · left
        dsimp only [schederBlockTopLits]
        exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
      · right
        rcases mem_liftClauseBlock_iff.mp hblk with ⟨l, hl, rfl⟩
        rw [heq] at hl
        exact ⟨l, hl, rfl⟩
  | resolve _ c _ _ =>
      dsimp only [liftBlockTree, TreeResTree.rootClause] at hlt
      rcases List.mem_append.mp hlt with htop | hblk
      · exact Or.inl htop
      · right
        exact mem_liftClauseBlock_iff.mp hblk

private theorem liftBlockTree_isValid {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) (t : TreeResTree n) (ht : t.isValid F = true) :
    (liftBlockTree F hpos i t).isValid (schederNextCNF F) = true := by
  induction t with
  | leaf c =>
      exact decide_eq_true (mem_schederNextCNF_iff.mpr ⟨i, findClausePos F hpos c, rfl⟩)
  | resolve v c l r ihL ihR =>
      dsimp only [liftBlockTree]
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht ⊢
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hltL⟩, hltR⟩, hsubL⟩, hsubR⟩ := ht
      refine ⟨⟨⟨⟨⟨ihL hlv, ihR hrv⟩,
        mem_liftBlockTree_root_of_orig F hpos i l hlv hltL⟩,
        mem_liftBlockTree_root_of_orig F hpos i r hrv hltR⟩, ?_⟩, ?_⟩
      · intro lt hlt
        rcases mem_liftBlockTree_root_cases F hpos i l hlv hlt with htop | ⟨l₀, hl₀, rfl⟩
        · right
          exact List.mem_append.mpr (Or.inl htop)
        · rcases hsubL l₀ hl₀ with rfl | hinc
          · left; rfl
          · right
            exact List.mem_append.mpr (Or.inr (mem_liftClauseBlock_iff.mpr ⟨l₀, hinc, rfl⟩))
      · intro lt hlt
        rcases mem_liftBlockTree_root_cases F hpos i r hrv hlt with htop | ⟨l₀, hl₀, rfl⟩
        · right
          exact List.mem_append.mpr (Or.inl htop)
        · rcases hsubR l₀ hl₀ with rfl | hinc
          · left; rfl
          · right
            exact List.mem_append.mpr (Or.inr (mem_liftClauseBlock_iff.mpr ⟨l₀, hinc, rfl⟩))

private theorem liftBlockTree_rootClause_of_nil {n k : Nat} {F : CNF n}
    (hkF : IsKCNF k F) (hnd : (F.map List.toFinset).Nodup) (hpos : 0 < F.length)
    (i : Fin (2 ^ F.length)) {t : TreeResTree n} (ht : t.isValid F = true)
    (hnil : t.rootClause = []) :
    (liftBlockTree F hpos i t).rootClause = schederBlockTopLits F i := by
  cases t with
  | leaf c =>
      dsimp only [TreeResTree.rootClause] at hnil
      subst hnil
      have hmem : ([] : Clause n) ∈ F := of_decide_eq_true ht
      have hk0 : k = 0 := (hkF [] hmem).length_eq.symm
      have hm1 : F.length = 1 := by
        by_contra hne
        have h1 : 1 < F.length := by omega
        have hc0 : F[0] = [] :=
          List.eq_nil_of_length_eq_zero ((hkF F[0] (List.getElem_mem _)).length_eq.trans hk0)
        have hc1 : F[1] = [] :=
          List.eq_nil_of_length_eq_zero ((hkF F[1] (List.getElem_mem _)).length_eq.trans hk0)
        have hget := getElem_toFinset_ne hnd (j₁ := ⟨0, hpos⟩) (j₂ := ⟨1, h1⟩)
          (fun h => by have := Fin.mk.inj h; omega)
        simp only [hc0, hc1, ne_eq, not_true_eq_false] at hget
      have hfr : List.finRange F.length = [⟨0, hpos⟩] := by
        refine List.ext_getElem (by simp [hm1]) fun p hp1 _ => ?_
        have hp0 : p = 0 := by simp [hm1] at hp1; omega
        subst hp0
        simp [List.getElem_finRange]
      have hj0 : (findClausePos F hpos []).val = 0 := by omega
      have hsub_fin : findClausePos F hpos [] = ⟨0, hpos⟩ := Fin.ext hj0
      dsimp only [liftBlockTree, TreeResTree.rootClause, schederBlockTopLits]
      rw [hfr, hsub_fin]
      simp [schederClauseAt, liftClauseBlock,
        List.eq_nil_of_length_eq_zero ((hkF F[0] (List.getElem_mem _)).length_eq.trans hk0)]
  | resolve _ c _ _ =>
      dsimp only [TreeResTree.rootClause] at hnil
      subst hnil
      simp [liftBlockTree, TreeResTree.rootClause, liftClauseBlock]

private theorem bitBool_odd_pow (q r : Nat) :
    bitBool ((2 * q + 1) * 2 ^ r) r = true := by
  dsimp only [bitBool]
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), Nat.mul_add_mod_self_left]
  decide

private theorem bitBool_even_pow (q r : Nat) :
    bitBool ((2 * q) * 2 ^ r) r = false := by
  dsimp only [bitBool]
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), Nat.mul_mod_right]
  decide

private theorem bitBool_prefix_eq (q r j : Nat) (hj : r + 1 ≤ j) :
    bitBool ((2 * q + 1) * 2 ^ r) j = bitBool (q * 2 ^ (r + 1)) j ∧
    bitBool ((2 * q) * 2 ^ r) j = bitBool (q * 2 ^ (r + 1)) j := by
  have heven : (2 * q) * 2 ^ r = q * 2 ^ (r + 1) := by
    rw [Nat.pow_succ]; ring
  refine ⟨?_, by rw [heven]⟩
  dsimp only [bitBool]
  have hpow_j : 2 ^ j = 2 ^ (r + 1) * 2 ^ (j - (r + 1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_split : (2 * q + 1) * 2 ^ r = 2 ^ r + 2 ^ (r + 1) * q := by
    rw [Nat.pow_succ]; ring
  have hpow_lt : 2 ^ r < 2 ^ (r + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    omega
  rw [hpow_j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpow_split,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hpow_lt,
    Nat.zero_add, Nat.mul_comm q (2 ^ (r + 1)),
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

private theorem drop_finRange_succ (m r : Nat) (hr : r < m) :
    (List.finRange m).drop r = ⟨r, hr⟩ :: (List.finRange m).drop (r + 1) := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_drop, List.length_finRange, List.length_cons]
    omega
  · intro i hi1 hi2
    cases i with
    | zero => simp [List.getElem_drop, List.getElem_finRange]
    | succ i =>
        apply Fin.ext
        simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ, Fin.val_cast]
        omega

private theorem top_right_hq {M r q : Nat} (hq : q * 2 ^ (r + 1) + 2 ^ (r + 1) ≤ M) :
    (2 * q) * 2 ^ r + 2 ^ r ≤ M := by
  have h1 : (2 * q) * 2 ^ r + 2 ^ r ≤ q * 2 ^ (r + 1) + 2 ^ (r + 1) := by
    rw [Nat.pow_succ]; ring_nf; omega
  exact le_trans h1 hq

private theorem top_left_hq {M r q : Nat} (hq : q * 2 ^ (r + 1) + 2 ^ (r + 1) ≤ M) :
    (2 * q + 1) * 2 ^ r + 2 ^ r ≤ M := by
  have h1 : (2 * q + 1) * 2 ^ r + 2 ^ r = q * 2 ^ (r + 1) + 2 ^ (r + 1) := by
    rw [Nat.pow_succ]; ring
  exact h1 ▸ hq

private theorem buildTopTree_root {n k : Nat} {F : CNF n}
    (hkF : IsKCNF k F) (hnd : (F.map List.toFinset).Nodup) (hpos : 0 < F.length)
    {t : TreeResTree n} (ht : t.isValid F = true) (hnil : t.rootClause = []) :
    ∀ (r q : Nat) (hr : r ≤ F.length) (hq : q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length),
      (buildTopTree F hpos t r q hr hq).rootClause = tailTopClause F r q
  | 0, q, _, hq => by
      dsimp only [buildTopTree, tailTopClause]
      rw [liftBlockTree_rootClause_of_nil hkF hnd hpos _ ht hnil]
      simp [schederBlockTopLits]
  | r + 1, _, _, _ => rfl

private theorem buildTopTree_isValid {n k : Nat} {F : CNF n}
    (hkF : IsKCNF k F) (hnd : (F.map List.toFinset).Nodup) (hpos : 0 < F.length)
    {t : TreeResTree n} (ht : t.isValid F = true) (hnil : t.rootClause = []) :
    ∀ (r q : Nat) (hr : r ≤ F.length) (hq : q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length),
      (buildTopTree F hpos t r q hr hq).isValid (schederNextCNF F) = true
  | 0, q, _, _ => liftBlockTree_isValid F hpos _ t ht
  | r + 1, q, hr, hq => by
      have hleft_val := buildTopTree_isValid hkF hnd hpos ht hnil r (2 * q + 1) (by omega)
        (top_left_hq hq)
      have hright_val := buildTopTree_isValid hkF hnd hpos ht hnil r (2 * q) (by omega)
        (top_right_hq hq)
      have hleft_rc := buildTopTree_root hkF hnd hpos ht hnil r (2 * q + 1) (by omega)
        (top_left_hq hq)
      have hright_rc := buildTopTree_root hkF hnd hpos ht hnil r (2 * q) (by omega)
        (top_right_hq hq)
      have hdrop : (List.finRange F.length).drop r =
          ⟨r, hr⟩ :: (List.finRange F.length).drop (r + 1) := drop_finRange_succ F.length r hr
      dsimp only [buildTopTree, TreeResTree.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨⟨⟨hleft_val, hright_val⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [hleft_rc]
        dsimp only [tailTopClause]
        rw [hdrop, List.map_cons, bitBool_odd_pow q r]
        exact List.mem_cons_self
      · rw [hright_rc]
        dsimp only [tailTopClause]
        rw [hdrop, List.map_cons, bitBool_even_pow q r]
        exact List.mem_cons_self
      · intro lt hlt
        rw [hleft_rc] at hlt
        dsimp only [tailTopClause] at hlt
        rw [hdrop, List.map_cons, bitBool_odd_pow q r] at hlt
        rcases List.mem_cons.mp hlt with rfl | hrest
        · left; rfl
        · right
          rcases List.mem_map.mp hrest with ⟨j, hj_mem, rfl⟩
          have hj_ge : r + 1 ≤ j.val := by
            have hidx := List.mem_iff_getElem.mp hj_mem
            rcases hidx with ⟨p, hp, rfl⟩
            simp [List.getElem_drop, List.getElem_finRange]
          dsimp only [tailTopClause]
          rw [(bitBool_prefix_eq q r j.val hj_ge).1]
          exact List.mem_map.mpr ⟨j, hj_mem, rfl⟩
      · intro lt hlt
        rw [hright_rc] at hlt
        dsimp only [tailTopClause] at hlt
        rw [hdrop, List.map_cons, bitBool_even_pow q r] at hlt
        rcases List.mem_cons.mp hlt with rfl | hrest
        · left; rfl
        · right
          rcases List.mem_map.mp hrest with ⟨j, hj_mem, rfl⟩
          have hj_ge : r + 1 ≤ j.val := by
            have hidx := List.mem_iff_getElem.mp hj_mem
            rcases hidx with ⟨p, hp, rfl⟩
            simp [List.getElem_drop, List.getElem_finRange]
          dsimp only [tailTopClause]
          rw [(bitBool_prefix_eq q r j.val hj_ge).2]
          exact List.mem_map.mpr ⟨j, hj_mem, rfl⟩

private theorem buildTopTree_leaves {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (t : TreeResTree n) :
    ∀ (r q : Nat) (hr : r ≤ F.length) (hq : q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length),
      (buildTopTree F hpos t r q hr hq).leaves = 2 ^ r * t.leaves
  | 0, q, _, hq => by
      dsimp only [buildTopTree]
      rw [liftBlockTree_leaves]
      ring
  | r + 1, q, hr, hq => by
      have ihL := buildTopTree_leaves F hpos t r (2 * q + 1) (by omega) (top_left_hq hq)
      have ihR := buildTopTree_leaves F hpos t r (2 * q) (by omega) (top_right_hq hq)
      dsimp only [buildTopTree, TreeResTree.leaves]
      rw [ihL, ihR, Nat.pow_succ]
      ring

private theorem buildTopTree_leafClauses_mem {n : Nat} (F : CNF n) (hpos : 0 < F.length)
    (t : TreeResTree n) (ht : t.isValid F = true) :
    ∀ (r q : Nat) (hr : r ≤ F.length) (hq : q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length)
      {c : Clause (F.length + 2 ^ F.length * n)},
      c ∈ treeLeafClauses (buildTopTree F hpos t r q hr hq) →
      ∃ off : Nat, off < 2 ^ r ∧ ∃ j : Fin F.length,
        ∃ hlt : q * 2 ^ r + off < 2 ^ F.length,
          c = schederClauseAt F ⟨q * 2 ^ r + off, hlt⟩ j
  | 0, q, _, hq, c, hc => by
      dsimp only [buildTopTree] at hc
      rw [liftBlockTree_leafClauses] at hc
      rcases List.mem_map.mp hc with ⟨c₀, _, rfl⟩
      have hq' : q * 2 ^ 0 + 0 < 2 ^ F.length := by simpa using hq
      have hfin : (⟨q, by simpa using hq⟩ : Fin (2 ^ F.length)) = ⟨q * 2 ^ 0 + 0, hq'⟩ :=
        Fin.ext (by simp)
      refine ⟨0, by decide, findClausePos F hpos c₀, hq', ?_⟩
      rw [hfin]
  | r + 1, q, hr, hq, c, hc => by
      dsimp only [buildTopTree, treeLeafClauses] at hc
      rcases List.mem_append.mp hc with hcL | hcR
      · obtain ⟨off, hoff_lt, j, hlt, rfl⟩ :=
          buildTopTree_leafClauses_mem F hpos t ht r (2 * q + 1) (by omega) (top_left_hq hq) hcL
        have heq_idx : (2 * q + 1) * 2 ^ r + off = q * 2 ^ (r + 1) + (2 ^ r + off) := by
          rw [Nat.pow_succ]; ring
        have hlt' : q * 2 ^ (r + 1) + (2 ^ r + off) < 2 ^ F.length := heq_idx ▸ hlt
        have hfin : (⟨(2 * q + 1) * 2 ^ r + off, hlt⟩ : Fin (2 ^ F.length)) =
            ⟨q * 2 ^ (r + 1) + (2 ^ r + off), hlt'⟩ := Fin.ext heq_idx
        refine ⟨2 ^ r + off, by rw [Nat.pow_succ]; omega, j, hlt', ?_⟩
        rw [hfin]
      · obtain ⟨off, hoff_lt, j, hlt, rfl⟩ :=
          buildTopTree_leafClauses_mem F hpos t ht r (2 * q) (by omega) (top_right_hq hq) hcR
        have heq_idx : (2 * q) * 2 ^ r + off = q * 2 ^ (r + 1) + off := by
          rw [Nat.pow_succ]; ring
        have hlt' : q * 2 ^ (r + 1) + off < 2 ^ F.length := heq_idx ▸ hlt
        have hfin : (⟨(2 * q) * 2 ^ r + off, hlt⟩ : Fin (2 ^ F.length)) =
            ⟨q * 2 ^ (r + 1) + off, hlt'⟩ := Fin.ext heq_idx
        refine ⟨off, by rw [Nat.pow_succ]; omega, j, hlt', ?_⟩
        rw [hfin]

private theorem treeLeafClauses_mem_isValid {n : Nat} {F : CNF n} :
    ∀ {t : TreeResTree n}, t.isValid F = true → ∀ c ∈ treeLeafClauses t, c ∈ F
  | .leaf c₀, ht, c, hc => by
      simp only [treeLeafClauses, List.mem_singleton] at hc
      subst hc
      exact of_decide_eq_true ht
  | .resolve _ _ l r, ht, c, hc => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at ht
      rcases List.mem_append.mp hc with hcL | hcR
      · exact treeLeafClauses_mem_isValid ht.1.1.1.1.1 c hcL
      · exact treeLeafClauses_mem_isValid ht.1.1.1.1.2 c hcR

private theorem buildTopTree_strict_clean {n k : Nat} {F : CNF n}
    (hkF : IsKCNF k F) (hnd : (F.map List.toFinset).Nodup) (hpos : 0 < F.length)
    {t : TreeResTree n} (ht : t.isValid F = true)
    (ht_strict : ((treeLeafClauses t).map List.toFinset).Nodup)
    (r q : Nat) (hr : r ≤ F.length) (hq : q * 2 ^ r + 2 ^ r ≤ 2 ^ F.length) :
    ((treeLeafClauses (buildTopTree F hpos t r q hr hq)).map List.toFinset).Nodup := by
  induction r generalizing q with
  | zero =>
      dsimp only [buildTopTree]
      rw [liftBlockTree_leafClauses, List.map_map]
      have hnod_orig : (treeLeafClauses t).Nodup := List.Nodup.of_map List.toFinset ht_strict
      have hmap : ((treeLeafClauses t).map (fun x => (schederClauseAt F ⟨q, by simpa using hq⟩
          (findClausePos F hpos x)).toFinset)).Nodup := by
        refine List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ heq => ?_) hnod_orig
        have h1mem := treeLeafClauses_mem_isValid ht c₁ hc₁
        have h2mem := treeLeafClauses_mem_isValid ht c₂ hc₂
        have hj_eq : findClausePos F hpos c₁ = findClausePos F hpos c₂ :=
          (schederClauseAt_toFinset_inj hkF hnd heq).2
        have hjval : (findClausePos F hpos c₁).val = (findClausePos F hpos c₂).val :=
          congrArg Fin.val hj_eq
        calc c₁ = F[(findClausePos F hpos c₁).val] := (findClausePos_spec F hpos c₁ h1mem).symm
          _ = F[(findClausePos F hpos c₂).val] := by simp only [hjval]
          _ = c₂ := findClausePos_spec F hpos c₂ h2mem
      exact hmap
  | succ r ih =>
      dsimp only [buildTopTree, treeLeafClauses]
      rw [List.map_append, List.nodup_append]
      refine ⟨ih (2 * q + 1) (by omega) (top_left_hq hq),
        ih (2 * q) (by omega) (top_right_hq hq), ?_⟩
      intro x hxL y hyR heq
      subst heq
      rcases List.mem_map.mp hxL with ⟨c₁, hc₁, hx_eq⟩
      rcases List.mem_map.mp hyR with ⟨c₂, hc₂, hy_eq⟩
      obtain ⟨off₁, hoff₁, j₁, hlt₁, rfl⟩ :=
        buildTopTree_leafClauses_mem F hpos t ht r (2 * q + 1) (by omega) (top_left_hq hq) hc₁
      obtain ⟨off₂, hoff₂, j₂, hlt₂, rfl⟩ :=
        buildTopTree_leafClauses_mem F hpos t ht r (2 * q) (by omega) (top_right_hq hq) hc₂
      have hi_eq := (schederClauseAt_toFinset_inj hkF hnd (hx_eq.trans hy_eq.symm)).1
      have hval := congrArg Fin.val hi_eq
      dsimp only at hval
      have hneq : (2 * q + 1) * 2 ^ r + off₁ ≠ (2 * q) * 2 ^ r + off₂ := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hneq hval

/-- Recursive strict `TreeResTree` refutation for `schederF k`. -/
def strictTreeResTree : (k : Nat) → TreeResTree (schederN k)
  | 0 => .leaf []
  | k + 1 =>
      buildTopTree (schederF k) (schederF_len_pos k) (strictTreeResTree k)
        (schederF k).length 0 le_rfl (by omega)

private theorem strictTreeResTree_spec : ∀ k : Nat,
    (strictTreeResTree k).isValid (schederF k) = true ∧
    (strictTreeResTree k).rootClause = [] ∧
    ((treeLeafClauses (strictTreeResTree k)).map List.toFinset).Nodup ∧
    (strictTreeResTree k).leaves = (schederF k).length
  | 0 => ⟨rfl, rfl, by decide, rfl⟩
  | k + 1 => by
      obtain ⟨hval, hnil, hstrict, hleaves⟩ := strictTreeResTree_spec k
      obtain ⟨hkF, _, hnd, _, _⟩ := schederCNF_spec k
      have hv := buildTopTree_isValid hkF hnd (schederF_len_pos k) hval hnil
        (schederF k).length 0 le_rfl (by omega)
      have hrc : (buildTopTree (schederF k) (schederF_len_pos k) (strictTreeResTree k)
          (schederF k).length 0 le_rfl (by omega)).rootClause =
          tailTopClause (schederF k) (schederF k).length 0 :=
        buildTopTree_root hkF hnd (schederF_len_pos k) hval hnil
          (schederF k).length 0 le_rfl (by omega)
      have htail : tailTopClause (schederF k) (schederF k).length 0 = [] := by
        dsimp only [tailTopClause]
        rw [List.drop_of_length_le (by simp)]
        rfl
      have hst := buildTopTree_strict_clean hkF hnd (schederF_len_pos k) hval hstrict
        (schederF k).length 0 le_rfl (by omega)
      have hlv : (strictTreeResTree (k + 1)).leaves =
          2 ^ (schederF k).length * (strictTreeResTree k).leaves :=
        buildTopTree_leaves (schederF k) (schederF_len_pos k) (strictTreeResTree k)
          (schederF k).length 0 le_rfl (by omega)
      have hlen_eq : (strictTreeResTree (k + 1)).leaves = (schederF (k + 1)).length := by
        rw [hlv, hleaves, schederF_length_succ k, Nat.mul_comm]
      exact ⟨hv, hrc.trans htail, hst, hlen_eq⟩

/-- **Explicit Strict `TreeResProof` of `schederF k` (`Theorem 1.1`):**
Every `schederF k` admits a valid Tree-Resolution refutation using each clause literal finset at
most once (`IsStrictTreeRes`) and having exactly `(schederF k).length` leaves. -/
def strictTreeRes (k : Nat) : TreeResProof (schederF k) :=
  ⟨strictTreeResTree k, (strictTreeResTree_spec k).1, (strictTreeResTree_spec k).2.1⟩

/-- Specification of `strictTreeRes k`: strictness (`IsStrictTreeRes`) and exact leaf equality. -/
theorem strictTreeRes_spec (k : Nat) :
    IsStrictTreeRes (strictTreeRes k) ∧
    (strictTreeRes k).tree.leaves = (schederF k).length ∧
    (strictTreeRes k).tree.isValid (schederF k) = true ∧
    (strictTreeRes k).tree.rootClause = [] :=
  ⟨(strictTreeResTree_spec k).2.2.1, (strictTreeResTree_spec k).2.2.2,
    (strictTreeResTree_spec k).1, (strictTreeResTree_spec k).2.1⟩

/-! ## Section 2: Concrete Kernel Witnesses (`F_0`, `F_1`, `F_2 = (8, 6)`, `F_3 = (2048, 1544)`) -/

/-- **Kernel-Verified Concrete Witnesses of `schederF` (`F_0`, `F_1`, `F_2`, `F_3`):**
1. `F_0 = (1, 0)`, `F_1 = (2, 1)`, `F_2 = (8, 6)`, `F_3 = (2048, 1544)`;
2. Kernel `decide` verification of `IsKCNF 2 (schederF 2)`, `IsLinearCNF (schederF 2)`, clause
   uniqueness, and explicit `strictTreeRes 2` validity and strictness (`8` leaves);
3. Constructive specification `schederCNF_spec 3` and `strictTreeRes_spec 3` on `F_3 = (2048, 1544)`
   plus `Theorem 1.4` lower-bound instantiation on `schederF k` (`k ≥ 2` and `k ≥ 9`). -/
theorem scheder_concrete_families_verified :
    ((schederF 0).length = 1 ∧ schederN 0 = 0) ∧
    ((schederF 1).length = 2 ∧ schederN 1 = 1) ∧
    ((schederF 2).length = 8 ∧ schederN 2 = 6 ∧
      IsKCNF 2 (schederF 2) ∧ IsLinearCNF (schederF 2) ∧
      ((schederF 2).map List.toFinset).Nodup ∧
      (strictTreeRes 2).tree.isValid (schederF 2) = true ∧
      (strictTreeRes 2).tree.rootClause = [] ∧
      (strictTreeRes 2).tree.leaves = 8 ∧
      IsStrictTreeRes (strictTreeRes 2) ∧
      CNF.Unsatisfiable (schederF 2)) ∧
    ((schederF 3).length = 2048 ∧ schederN 3 = 1544 ∧
      IsKCNF 3 (schederF 3) ∧ IsLinearCNF (schederF 3) ∧
      ((schederF 3).map List.toFinset).Nodup ∧
      CNF.Unsatisfiable (schederF 3) ∧
      IsStrictTreeRes (strictTreeRes 3) ∧
      (strictTreeRes 3).tree.leaves = 2048) ∧
    (∀ k : Nat, 2 ≤ k → 2 ^ (lTight k) ≤ (schederF k).length ∧
      (9 ≤ k → 2 ^ k < 2 ^ (lTight k) ∧ 2 ^ (lTight k) ≤ (strictTreeRes k).tree.size)) := by
  have h0 : (schederF 0).length = 1 ∧ schederN 0 = 0 := by decide
  have h1 : (schederF 1).length = 2 ∧ schederN 1 = 1 := by decide
  have h2_dec : (schederF 2).length = 8 ∧ schederN 2 = 6 ∧
      IsKCNF 2 (schederF 2) ∧ IsLinearCNF (schederF 2) ∧
      ((schederF 2).map List.toFinset).Nodup ∧
      (strictTreeRes 2).tree.isValid (schederF 2) = true ∧
      (strictTreeRes 2).tree.rootClause = [] ∧
      (strictTreeRes 2).tree.leaves = 8 ∧
      IsStrictTreeRes (strictTreeRes 2) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact (strictTreeRes_spec 2).2.2.1
    · exact (strictTreeRes_spec 2).2.2.2
    · exact (strictTreeRes_spec 2).2.1
    · exact (strictTreeRes_spec 2).1
  have h2_unsat : CNF.Unsatisfiable (schederF 2) := (schederCNF_spec 2).2.2.2.1
  have h3_len : (schederF 3).length = 2048 := by
    rw [schederF_length_succ 2, h2_dec.1]
    decide
  have h3_n : schederN 3 = 1544 := by
    rw [schederN_succ 2, h2_dec.1, h2_dec.2.1]
    decide
  obtain ⟨h3k, h3l, h3nd, h3u, _⟩ := schederCNF_spec 3
  obtain ⟨h3st, h3lv, _, _⟩ := strictTreeRes_spec 3
  refine ⟨h0, h1, ⟨h2_dec.1, h2_dec.2.1, h2_dec.2.2.1, h2_dec.2.2.2.1, h2_dec.2.2.2.2.1,
    h2_dec.2.2.2.2.2.1, h2_dec.2.2.2.2.2.2.1, h2_dec.2.2.2.2.2.2.2.1,
    h2_dec.2.2.2.2.2.2.2.2, h2_unsat⟩,
    ⟨h3_len, h3_n, h3k, h3l, h3nd, h3u, h3st, h3lv.trans h3_len⟩, fun k hk => ?_⟩
  obtain ⟨hkF, hlin, _, _, _⟩ := schederCNF_spec k
  have hlb := treeRes_weaklyLinear_exp_lb hk hkF hlin.isWeaklyLinearCNF (strictTreeRes k)
  have hlv := (strictTreeRes_spec k).2.1
  refine ⟨hlv ▸ hlb.1, fun hk9 => ?_⟩
  exact treeRes_weaklyLinear_nontrivial_ge9 hk9 hkF hlin.isWeaklyLinearCNF (strictTreeRes k)

/-! ## Section 3: Clocked `Type 0` Proof-Word Lower Bounds, `InBM_P` Walk Verifier, & Proof Systems -/

/-- **Clocked `Type 0` RPN Proof-Word Lower Bound (`sch10_checkTreeResProof_clocked_lower_bound`):**
Unites the primitive-recursive RPN checker `checkTreeResProof` (`Primrec₂`, sound, complete) with:
1. The unconditional `2 ^ (lTight k)` proof-word bit-length lower bound for every weakly linear
   `k`-CNF (`k ≥ 2`);
2. Explicit small unsatisfiable linear `k`-CNF witnesses from `Theorem 1.2` (`≤ 4 * k^2 * 4^k`
   clauses) whose accepted RPN refutations still require `≥ 2 ^ (lTight k)` bits;
3. Constructive acceptance of `schederF k`'s strict RPN refutation word alongside the
   `2 ^ (lTight k)` lower bound for every accepted refutation word (`> 2^k` when `k ≥ 9`). -/
theorem sch10_checkTreeResProof_clocked_lower_bound :
    Primrec₂ checkTreeResProof ∧
    (∀ {x pf : Word}, checkTreeResProof x pf = true → OptimalProofSystems.unSatWord x = true) ∧
    (∀ {n k : Nat}, 2 ≤ k → ∀ {F : CNF n}, IsKCNF k F → IsWeaklyLinearCNF F →
      ∀ pf : Word, checkTreeResProof (encodeFormula F.toFormula) pf = true →
        2 ^ (lTight k) ≤ pf.length ∧ 2 ^ (lFloor k) ≤ pf.length ∧
        ∃ p : TreeResProof F, p.tree.size ≤ pf.length) ∧
    (∀ {k : Nat}, 2 ≤ k →
      ∃ (n : Nat) (F : CNF n), IsKCNF k F ∧ IsLinearCNF F ∧ (F.map List.toFinset).Nodup ∧
        CNF.Unsatisfiable F ∧ F.length ≤ 4 * k ^ 2 * 4 ^ k ∧
        OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true ∧
        ∀ pf : Word, checkTreeResProof (encodeFormula F.toFormula) pf = true →
          2 ^ (lTight k) ≤ pf.length) ∧
    (∀ k : Nat, 2 ≤ k →
      let p := strictTreeRes k
      let pfStrict := encodeProofWord (schederN k) (cnfToRaw (schederF k)) (treeResToRPN p.tree)
      checkTreeResProof (encodeFormula (schederF k).toFormula) pfStrict = true ∧
      (treeResToRPN p.tree).length = p.tree.size ∧
      p.tree.leaves = (schederF k).length ∧
      ∀ pf : Word, checkTreeResProof (encodeFormula (schederF k).toFormula) pf = true →
        2 ^ (lTight k) ≤ pf.length ∧ (9 ≤ k → 2 ^ k < pf.length)) := by
  refine ⟨checkTreeResProof_primrec, @checkTreeResProof_sound, ?_, ?_, ?_⟩
  · intro n k hk F hkF hwl pf hacc
    exact checkTreeResProof_weaklyLinear_exp_lb hk hkF hwl hacc
  · intro k hk
    obtain ⟨n, F, hkF, hlin, hnd, hunsat, hlen⟩ := thm1_2_linear_upper_bound (by omega : 1 ≤ k)
    refine ⟨n, F, hkF, hlin, hnd, hunsat, hlen, (CNF.unsat_iff_unSatWord F).mp hunsat, ?_⟩
    intro pf hacc
    exact (checkTreeResProof_weaklyLinear_exp_lb hk hkF hlin.isWeaklyLinearCNF hacc).1
  · intro k hk
    obtain ⟨hkF, hlin, _, _, _⟩ := schederCNF_spec k
    obtain ⟨hcomp, hrpn_len⟩ := checkTreeResProof_complete (strictTreeRes k)
    have hlv := (strictTreeRes_spec k).2.1
    refine ⟨hcomp, hrpn_len, hlv, fun pf hacc => ?_⟩
    have hlb := (checkTreeResProof_weaklyLinear_exp_lb hk hkF hlin.isWeaklyLinearCNF hacc).1
    refine ⟨hlb, fun hk9 => lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide)
      (forall_ge9_lt_lTight k hk9)) hlb⟩

/-- Exact arithmetic equivalence for `ltNatB a b = false` (`decodeNatB b ≤ decodeNatB a`). -/
theorem ltNatB_false_iff (a b : Word) :
    ltNatB a b = false ↔ decodeNatB b ≤ decodeNatB a := by
  cases h : ltNatB a b with
  | false =>
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_contra hlt
      have ht : ltNatB a b = true := (ltNatB_iff a b).mpr (Nat.lt_of_not_le hlt)
      rw [h] at ht
      cases ht
  | true =>
      have hl : decodeNatB a < decodeNatB b := (ltNatB_iff a b).mp h
      exact ⟨fun hc => Bool.noConfusion hc, fun hle => by omega⟩

/-- Canonical binary encoding of a random-walk budget triple `(k, ℓ, halfBudget)`. -/
def encodeSch10BudgetB (k ell halfBudget : Nat) : Word :=
  pairWord (encodeNatB k) (pairWord (encodeNatB ell) (encodeNatB halfBudget))

/-- Constructive binary decider checking Scheder `Lemma 3.1` / `Theorem 1.4` walk budget
feasibility `2 ≤ k ∧ 1 ≤ ℓ ∧ 2 * ℓ * (ℓ - 1) ≤ halfBudget`. -/
def sch10WalkBudgetLang (u : Word) : Bool :=
  let kW := fstWord u
  let rest := sndWord u
  let ellW := fstWord rest
  let halfW := sndWord rest
  !ltNatB kW (encodeNatB 2) &&
    !ltNatB ellW (encodeNatB 1) &&
    !ltNatB halfW (mulNatB (mulNatB (encodeNatB 2) ellW) (subNatB ellW (encodeNatB 1)))

/-- Single-bit clocked `BinaryMachine` word transducer `[sch10WalkBudgetLang u]`. -/
def sch10WalkBudgetVerifier (u : Word) : Word :=
  [sch10WalkBudgetLang u]

/-- **Soundness & Completeness of `sch10WalkBudgetLang`:**
Accepts `encodeSch10BudgetB k ℓ halfBudget` if and only if
`2 ≤ k ∧ 1 ≤ ℓ ∧ 2 * ℓ * (ℓ - 1) ≤ halfBudget`. -/
theorem sch10WalkBudgetLang_spec (k ell halfBudget : Nat) :
    sch10WalkBudgetLang (encodeSch10BudgetB k ell halfBudget) = true ↔
      2 ≤ k ∧ 1 ≤ ell ∧ 2 * ell * (ell - 1) ≤ halfBudget := by
  dsimp only [sch10WalkBudgetLang, encodeSch10BudgetB]
  simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true']
  rw [ltNatB_false_iff, ltNatB_false_iff, ltNatB_false_iff]
  simp only [decodeNatB_encodeNatB]
  constructor
  · rintro ⟨⟨hk, hell⟩, hbud⟩
    have h1le : decodeNatB (encodeNatB 1) ≤ decodeNatB (encodeNatB ell) := by
      simp only [decodeNatB_encodeNatB]; exact hell
    rw [(mulNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1, (subNatB_spec h1le).2.1] at hbud
    simp only [decodeNatB_encodeNatB] at hbud
    exact ⟨hk, hell, hbud⟩
  · rintro ⟨hk, hell, hbud⟩
    refine ⟨⟨hk, hell⟩, ?_⟩
    have h1le : decodeNatB (encodeNatB 1) ≤ decodeNatB (encodeNatB ell) := by
      simp only [decodeNatB_encodeNatB]; exact hell
    rw [(mulNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1, (subNatB_spec h1le).2.1]
    simp only [decodeNatB_encodeNatB]
    exact hbud

/-- `sch10WalkBudgetVerifier` lies inside the pure clocked polynomial-time core `CorePolyTimeFn`. -/
theorem core_sch10WalkBudgetVerifier : CorePolyTimeFn sch10WalkBudgetVerifier :=
  let hk := core_fst
  let hell := core_fst_of core_snd
  let hhalf := core_snd_of core_snd
  let hge2 := core_notW (core_ltNatB_of hk (core_const (encodeNatB 2)))
  let hge1 := core_notW (core_ltNatB_of hell (core_const (encodeNatB 1)))
  let hprod := core_mulNatB_of (core_mulNatB_of (core_const (encodeNatB 2)) hell)
    (core_subNatB_of hell (core_const (encodeNatB 1)))
  let hbud := core_notW (core_ltNatB_of hhalf hprod)
  (core_andW (core_andW hge2 hge1) hbud).of_eq fun _ => rfl

/-- **`InBM_P` & `BMPolyTimeFn` Realization + Kernel Controls for `sch10WalkBudgetLang`:**
Certifies `BMPolyTimeFn sch10WalkBudgetVerifier`, `InBM_P sch10WalkBudgetLang`, `[SCH10-E1]` acceptance
on `(9, 11, 256)` (`2 * 11 * 10 = 220 ≤ 256`), rejection on `(9, 12, 256)` (`264 > 256`), and
`[SCH10-E3]` `k = 1` rejection on `(1, 1, 1)`. -/
theorem sch10WalkBudget_in_BM_P :
    BMPolyTimeFn sch10WalkBudgetVerifier ∧
    PNP.ClockedAlternationCore.InBM_P sch10WalkBudgetLang ∧
    sch10WalkBudgetLang (encodeSch10BudgetB 9 11 256) = true ∧
    sch10WalkBudgetLang (encodeSch10BudgetB 9 12 256) = false ∧
    sch10WalkBudgetLang (encodeSch10BudgetB 1 1 1) = false := by
  refine ⟨(corePolyTimeFn_iff_bmPolyTimeFn sch10WalkBudgetVerifier).mp
      core_sch10WalkBudgetVerifier,
    inBM_P_of_corePolyTimeFn core_sch10WalkBudgetVerifier, ?_, ?_, ?_⟩
  · exact (sch10WalkBudgetLang_spec 9 11 256).mpr (by decide)
  · exact Bool.eq_false_iff.mpr fun h => by
      have hp := (sch10WalkBudgetLang_spec 9 12 256).mp h
      omega
  · exact Bool.eq_false_iff.mpr fun h => by
      have hp := (sch10WalkBudgetLang_spec 1 1 1).mp h
      omega

/-- **Cook–Reckhow Proof-System & `CoNP_Q4` Bridge (`sch10_optimal_proofSystem_bridge`):**
Every `CookReckhowVerifier U` satisfying Krajíček–Pudlák optimality (`IsOptimalProofSystem U`) or
Cook–Reckhow p-optimality (`IsPOptimalProofSystem U`) witnesses `CoNP_Q4_Model` and must accept
every encoded `schederF k` instance in `unSatWord`, while `checkTreeResProof` unconditionally
enforces `≥ 2 ^ (lTight k)` bits on every RPN refutation word (`k ≥ 2`). -/
theorem sch10_optimal_proofSystem_bridge :
    (∀ U : OptimalProofSystems.CookReckhowVerifier,
      OptimalProofSystems.IsOptimalProofSystem U → OptimalProofSystems.CoNP_Q4_Model) ∧
    (∀ U : OptimalProofSystems.CookReckhowVerifier,
      OptimalProofSystems.IsPOptimalProofSystem U → OptimalProofSystems.CoNP_Q4_Model) ∧
    (∀ (U : OptimalProofSystems.CookReckhowVerifier) (k : Nat),
      OptimalProofSystems.unSatWord (encodeFormula (schederF k).toFormula) = true ∧
      ∃ pf : Word, U.accepts (encodeFormula (schederF k).toFormula) pf = true) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ (pf : Word),
      checkTreeResProof (encodeFormula (schederF k).toFormula) pf = true →
        2 ^ (lTight k) ≤ pf.length) := by
  refine ⟨@OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4,
    @OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4, ?_, ?_⟩
  · intro U k
    have hunsat_word : OptimalProofSystems.unSatWord (encodeFormula (schederF k).toFormula) = true :=
      (CNF.unsat_iff_unSatWord (schederF k)).mp (schederCNF_spec k).2.2.2.1
    have hsat_f : SATCertificate.satWord (encodeFormula (schederF k).toFormula) = false :=
      (OptimalProofSystems.coSatWord_eq_true_iff _).mp
        (OptimalProofSystems.unSatWord_imp_coSatWord hunsat_word)
    exact ⟨hunsat_word, U.complete_unsat hsat_f⟩
  · intro k hk pf hacc
    obtain ⟨hkF, hlin, _, _, _⟩ := schederCNF_spec k
    exact (checkTreeResProof_weaklyLinear_exp_lb hk hkF hlin.isWeaklyLinearCNF hacc).1

/-! ## Section 4: Peano-Free Master Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- **Complete Peano-Free SCH10 Core Combinatorics & Proof-Complexity Package:**
Packages all three foundational SCH10 modules (`WeaklyLinearResolutionCore`,
`WeaklyLinearExpWidthCore`, `WeaklyLinearResolutionTreeLB`) plus `[SCH10-E1..E3]` controls. -/
theorem sch10_weaklyLinear_core_package :
    -- Module 1 (`WeaklyLinearResolutionCore`): linearity hierarchy, weight, `[SCH10-E1]`
    (type_of% @IsLinearCNF.isWeaklyLinearCNF) ∧
    (type_of% @degKMinusOne_restrictVar_weaklyLinear) ∧
    (type_of% @degKMinusOne_restrictVar_linear) ∧
    (type_of% @sch10_deg_step_controls) ∧
    (type_of% @formulaWeight_restrict_pair_le) ∧
    (type_of% @two_mul_lTight_mul_le) ∧
    (type_of% @forall_ge9_lt_lTight) ∧
    (type_of% @sch10_e1_controls) ∧
    -- Module 2 (`WeaklyLinearExpWidthCore`): Lemmas 2.1-2.4, LLL, Thm 1.2, `[SCH10-E2/E3]`
    (type_of% @lemma2_1_dense_hg_to_unsat_linear_cnf) ∧
    (type_of% @lemma2_2_vandermonde_linear_hg) ∧
    (type_of% @lemma2_2_vandermonde_fin) ∧
    (type_of% @gf4_char_lt_k_collision_and_fix) ∧
    (type_of% @linear_hg_plotkin_bound) ∧
    (type_of% @sch10_e2_plotkin_counterexamples) ∧
    (type_of% @lopsided_lll_kcnf_sat) ∧
    (type_of% @lemma2_3_weaklyLinear_sat_of_few_highOcc) ∧
    (type_of% @lemma2_4_rich_linear_hg_edges) ∧
    (type_of% @lemma2_4_tight_complete_graph) ∧
    (type_of% @thm1_2_weaklyLinear_lower_bound) ∧
    (type_of% @thm1_2_linear_upper_bound) ∧
    (type_of% @sch10_e3_guards) ∧
    -- Module 3 (`WeaklyLinearResolutionTreeLB`): DPLL / Tree-Resolution / RPN `Theorem 1.4`
    (type_of% @dpll_weaklyLinear_exp_lb) ∧
    (type_of% @dpll_linear_exp_lb_of) ∧
    (type_of% @treeRes_weaklyLinear_exp_lb) ∧
    (type_of% @treeRes_weaklyLinear_nontrivial_ge9) ∧
    (type_of% @checkTreeResProof_weaklyLinear_exp_lb) :=
  ⟨@IsLinearCNF.isWeaklyLinearCNF,
   @degKMinusOne_restrictVar_weaklyLinear,
   @degKMinusOne_restrictVar_linear,
   sch10_deg_step_controls,
   @formulaWeight_restrict_pair_le,
   @two_mul_lTight_mul_le,
   forall_ge9_lt_lTight,
   sch10_e1_controls,
   @lemma2_1_dense_hg_to_unsat_linear_cnf,
   @lemma2_2_vandermonde_linear_hg,
   @lemma2_2_vandermonde_fin,
   gf4_char_lt_k_collision_and_fix,
   @linear_hg_plotkin_bound,
   sch10_e2_plotkin_counterexamples,
   @lopsided_lll_kcnf_sat,
   @lemma2_3_weaklyLinear_sat_of_few_highOcc,
   @lemma2_4_rich_linear_hg_edges,
   lemma2_4_tight_complete_graph,
   @thm1_2_weaklyLinear_lower_bound,
   @thm1_2_linear_upper_bound,
   sch10_e3_guards,
   @dpll_weaklyLinear_exp_lb,
   @dpll_linear_exp_lb_of,
   @treeRes_weaklyLinear_exp_lb,
   @treeRes_weaklyLinear_nontrivial_ge9,
   @checkTreeResProof_weaklyLinear_exp_lb⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`sch10_peano_free_barriers_fence`):**
Fences the SCH10 weakly linear CNF atlas against all four classical Peano-free `P` vs. `NP`
barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability` for
`VTC⁰` and `VNC¹`), `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
and `UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas`. -/
theorem sch10_peano_free_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-- **Unified Peano-Free Scheder (2010) Master Synthesis Atlas (`sch10_peano_free_master_atlas`):**
Zero-direct-Mathlib, Peano-free unification of all four SCH10 modules (`Theorem 1.1`, `Theorem 1.2`,
`Theorem 1.4`, `Lemmas 2.1–2.4`, `Lemma 3.1`, `[SCH10-0BB, E1..E3]`), concrete `F_0..F_3` kernel
witnesses, clocked `InBM_P` / `checkTreeResProof` lower bounds, `OptimalProofSystems` bridges,
and all four Peano-free complexity barriers. -/
theorem sch10_peano_free_master_atlas :
    (type_of% @sch10_weaklyLinear_core_package) ∧
    (type_of% @schederCNF_spec) ∧
    (type_of% @strictTreeRes_spec) ∧
    (type_of% @scheder_concrete_families_verified) ∧
    (type_of% @sch10_checkTreeResProof_clocked_lower_bound) ∧
    (type_of% @sch10WalkBudget_in_BM_P) ∧
    (type_of% @sch10_optimal_proofSystem_bridge) ∧
    (type_of% @sch10_peano_free_barriers_fence) :=
  ⟨sch10_weaklyLinear_core_package,
   schederCNF_spec,
   strictTreeRes_spec,
   scheder_concrete_families_verified,
   sch10_checkTreeResProof_clocked_lower_bound,
   sch10WalkBudget_in_BM_P,
   sch10_optimal_proofSystem_bridge,
   sch10_peano_free_barriers_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`sch10_peano_consistent_grand_capstone`):**
The **sole** declaration across all four SCH10 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`sch10_peano_free_master_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
`PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone`,
while keeping unrelativized `P` versus `NP`, `NP = coNP`, and classical `S¹₂`/`PA`
circuit-lower-bound provability completely open and neutral. -/
theorem sch10_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @sch10_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone) :=
  ⟨sch10_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone⟩

end PNP.WeaklyLinearRefutationFamilies
