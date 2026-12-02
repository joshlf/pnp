/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SBISmallRestrictionSwitchingLemma
import PNP.ResKSwitchingAndSeparations
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovTseitinWidthLB

/-!
# `Res(k)` Lower Bounds from the Switching Lemma for Small Restrictions

This module instantiates the switching lemma for small restrictions
(`PNP.SBISmallRestrictionSwitchingLemma.sbi_switching_lemma`; Segerlind, Buss, and Impagliazzo,
*SIAM J. Comput.* 33(5):1171–1200, 2004) with the independent small-restriction space
`bernoulliRes` and derives exponential lower bounds for `k`-DNF Resolution `Res(k)` on XOR-lifted
formulas `liftXorCNF H K` (each base variable of `H` replaced by the XOR of `K + 1` fresh
variables), for two base families: the ordering principle `e3OrdCNF n` and Tseitin formulas on
explicit expanders.

## Main results

1. **Section 1 (projecting restricted refutations):** `exists_projected_dagRes_of_restricted`
   transports a DAG-like Resolution refutation of a restricted CNF along a variable map that
   extends the restriction.
2. **Section 2 (XOR blocks):** if every block of the lift keeps exactly one variable mapped to its
   base variable and the constants on the block have even parity, every surviving lifted clause
   projects exactly onto its base clause (`liftXorClause_proj`).
3. **Section 3 (good restrictions):** `liftVarMap ρ` realizes such a map whenever every block keeps
   at least two free variables under `ρ` (`GoodBlocks ρ`), so `restricted_liftXor_width_lb`: the
   restricted lift is at least as hard for width as the base CNF.
4. **Section 4 (counting bad restrictions):** `bernoulli_bad_count` bounds the restrictions with a
   block of at most one free variable by `M * (K + 1) * (2 * b) ^ K * W ^ (N - K)`.
5. **Section 5 (the lower bounds):** `sbi_resK_liftXor_lb` is the general transfer: a width lower
   bound `w` for `H` yields a `2 ^ (s - 1)` size lower bound for `Res(k)` on `liftXorCNF H K` once
   the parameters fit. `sbi_resK_lifted_ord_exp_lb`: for every `k` and every
   `R ≥ 18 * (sbiLiftConst k + 4 * k ^ 2 + 10)`, with `n = R ^ (2 * (k ^ 2 + 1))` and
   `K = 4 * (k ^ 2 + 1) + 4`, every `Res(k)` refutation of `e3OrdXorCNF n K` has symbol size greater
   than `2 ^ (R ^ (k ^ 2 + 1) - 2)`, i.e. `2 ^ (√n - 2)`. The restrictions used fix each variable
   with probability only `1 / (2 * R)`, so almost all variables stay free
   (`sbi_lifted_restriction_is_small`).
6. **Section 6 (separation and parameter regime):** `sbi_resK_not_p_simulates`: `Res(k)` does not
   polynomially simulate `Res(4 * k ^ 2 + 9)`, because the lifted ordering principles have
   polynomial-size `Res(K + 1)` refutations. `dense_restriction_spoils_blocks` makes the contrast
   with dense (Håstad-style) restrictions quantitative: if each variable stays free with
   probability only `1 / W`, a fixed block keeps two free variables with probability at most
   `(K + 1) ^ 2 / W ^ 2`.
7. **Section 7 (Tseitin formulas on expanders):** `sbi_resK_tseitin_exp_lb`: for the explicit
   Margulis–Gabber–Galil expander on `m = R ^ (2 * (k ^ 2 + 1))` vertices and any odd charge, every
   `Res(k)` refutation of the XOR-lifted Tseitin formula with lift `2 * (k ^ 2 + 1) + 8` has
   symbol size greater than `2 ^ (√m - 2)`; this is `2 ^ Ω(√N)` in the number `N` of variables.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace PNP.SBIKDNFResolutionLowerBounds

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.BSWWidthSizeAndExpanderRes
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.BussFregePHP

/-! ## Section 1: Projecting Refutations of Restricted CNFs -/

/-- Literals killed by `ρ` disappear under any variable map extending `ρ`. -/
theorem projClause_filter_killed {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (ρ : PartialRes N₁) (hext : ∀ v b, ρ v = some b → varMap v = Sum.inl b) :
    ∀ c : Clause N₁, projClause varMap (c.filter fun l => !(litKilledBy ρ l)) = projClause varMap c
  | [] => rfl
  | l :: ls => by
      have ih := projClause_filter_killed varMap ρ hext ls
      rw [List.filter_cons]
      cases hk : litKilledBy ρ l
      · simp only [Bool.not_false, ↓reduceIte]
        simp only [projClause, List.filterMap_cons] at ih ⊢
        rw [ih]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        have hρ : ∃ b, ρ l.var = some b := by
          unfold litKilledBy at hk
          cases h : ρ l.var with
          | none => rw [h] at hk; cases hk
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hρ
        simp only [projClause, List.filterMap_cons, hext l.var b hb]

/-- Literals killed by `ρ` are never fixed true by a variable map extending `ρ`. -/
theorem clauseFixedTrue_filter_killed {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (ρ : PartialRes N₁) (hext : ∀ v b, ρ v = some b → varMap v = Sum.inl b) :
    ∀ c : Clause N₁,
      clauseFixedTrue varMap (c.filter fun l => !(litKilledBy ρ l)) = clauseFixedTrue varMap c
  | [] => rfl
  | l :: ls => by
      have ih := clauseFixedTrue_filter_killed varMap ρ hext ls
      rw [List.filter_cons]
      cases hk : litKilledBy ρ l
      · simp only [Bool.not_false, ↓reduceIte]
        simp only [clauseFixedTrue, List.any_cons] at ih ⊢
        rw [ih]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        unfold litKilledBy at hk
        cases h : ρ l.var with
        | none => rw [h] at hk; cases hk
        | some b =>
            rw [h] at hk
            have hlt : litFixedTrue varMap l = false := by
              simp only [litFixedTrue, hext l.var b h]
              cases b <;> cases hs : l.sign <;> simp_all
            simp only [clauseFixedTrue, List.any_cons, hlt, Bool.false_or]

/-- **Projection of restricted refutations.** If `varMap` extends `ρ` and maps every clause of
`cnf₁` that is not fixed true onto a clause of `cnf₂`, then every DAG-like Resolution refutation of
`applyResCNF ρ cnf₁` yields one of `cnf₂` of no larger width. -/
theorem exists_projected_dagRes_of_restricted {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (ρ : PartialRes N₁) (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hext : ∀ v b, ρ v = some b → varMap v = Sum.inl b)
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (δ : DAGResProof (applyResCNF ρ cnf₁)) : ∃ δ' : DAGResProof cnf₂, δ'.width ≤ δ.width := by
  have hax' : ∀ c ∈ applyResCNF ρ cnf₁, clauseFixedTrue varMap c = false →
      projClause varMap c ∈ cnf₂ := by
    intro c' hc' hft
    obtain ⟨c, hc, hrc⟩ := List.mem_filterMap.mp hc'
    unfold applyResClause at hrc
    split_ifs at hrc
    injection hrc with heq
    subst heq
    rw [clauseFixedTrue_filter_killed varMap ρ hext] at hft
    rw [projClause_filter_killed varMap ρ hext]
    exact hax c hc hft
  exact ⟨projectDAGResProof varMap hax' δ, (projectDAGResProof_size_and_width_le varMap hax' δ).2⟩

/-! ## Section 2: Projecting XOR Blocks -/

/-- The Boolean constant of an image of a variable map (`false` for a surviving variable). -/
def constOf {N : Nat} : Sum Bool (Fin N) → Bool
  | .inl b => b
  | .inr _ => false

/-- Whether an image of a variable map is a surviving variable. -/
def isFreeImg {N : Nat} : Sum Bool (Fin N) → Bool
  | .inl _ => false
  | .inr _ => true

/-- XOR of the constants assigned by `varMap` to the variables of `zs`. -/
def parConst {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) : List (Fin N₁) → Bool
  | [] => false
  | z :: zs => bne (constOf (varMap z)) (parConst varMap zs)

/-- Number of variables of `zs` that survive under `varMap`. -/
def numFree {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) : List (Fin N₁) → Nat
  | [] => 0
  | z :: zs => (if isFreeImg (varMap z) then 1 else 0) + numFree varMap zs

/-- XOR of a list of Booleans. -/
def xorBools : List Bool → Bool
  | [] => false
  | b :: bs => bne b (xorBools bs)

/-- Unfolding `numFree` on a cons. -/
theorem numFree_cons {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (z : Fin N₁)
    (zs : List (Fin N₁)) :
    numFree varMap (z :: zs) = (if isFreeImg (varMap z) then 1 else 0) + numFree varMap zs := rfl

/-- Unfolding `parConst` on a cons. -/
theorem parConst_cons {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (z : Fin N₁)
    (zs : List (Fin N₁)) :
    parConst varMap (z :: zs) = bne (constOf (varMap z)) (parConst varMap zs) := rfl

/-- A block with no surviving variable: every surviving XOR clause projects to the empty clause, and
the constants have the wrong parity. -/
theorem xorBlock_proj_noFree {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    ∀ (zs : List (Fin N₁)) (sgn : Bool), numFree varMap zs = 0 →
      ∀ c ∈ xorBlockClauses zs sgn, clauseFixedTrue varMap c = false →
        projClause varMap c = [] ∧ parConst varMap zs = !sgn
  | [], false, _, c, hc, _ => by simp [xorBlockClauses] at hc
  | [], true, _, c, hc, _ => by
      simp only [xorBlockClauses, List.mem_singleton] at hc
      subst hc
      exact ⟨rfl, rfl⟩
  | [z], sgn, h0, c, hc, hft => by
      simp only [xorBlockClauses, List.mem_singleton] at hc
      subst hc
      cases hz : varMap z with
      | inr u => simp [numFree, isFreeImg, hz] at h0
      | inl b =>
          simp only [clauseFixedTrue, List.any_cons, List.any_nil, Bool.or_false, litFixedTrue,
            hz] at hft
          refine ⟨by simp [projClause, hz], ?_⟩
          simp only [parConst, constOf, hz]
          cases b <;> cases sgn <;> simp_all
  | z :: z₂ :: zs, sgn, h0, c, hc, hft => by
      cases hz : varMap z with
      | inr u => rw [numFree_cons, hz] at h0; simp [isFreeImg] at h0
      | inl b =>
          have h0' : numFree varMap (z₂ :: zs) = 0 := by
            rw [numFree_cons, hz] at h0; simp only [isFreeImg, Bool.false_eq_true, ↓reduceIte] at h0; omega
          simp only [xorBlockClauses, List.mem_append, List.mem_map] at hc
          rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.or_eq_false_iff]
              at hft
            obtain ⟨hb, hft'⟩ := hft
            obtain ⟨hp, hpar⟩ := xorBlock_proj_noFree varMap (z₂ :: zs) sgn h0' c' hc' hft'
            refine ⟨?_, ?_⟩
            · simp only [projClause, List.filterMap_cons, hz] at hp ⊢; exact hp
            · rw [parConst_cons varMap z, hz, hpar]; simp only [constOf]
              cases b <;> cases sgn <;> simp_all
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.or_eq_false_iff]
              at hft
            obtain ⟨hb, hft'⟩ := hft
            obtain ⟨hp, hpar⟩ := xorBlock_proj_noFree varMap (z₂ :: zs) (!sgn) h0' c' hc' hft'
            refine ⟨?_, ?_⟩
            · simp only [projClause, List.filterMap_cons, hz] at hp ⊢; exact hp
            · rw [parConst_cons varMap z, hz, hpar]; simp only [constOf]
              cases b <;> cases sgn <;> simp_all

/-- A block with exactly one surviving variable, mapped to `u`: every surviving XOR clause for
`⊕ zs = sgn` projects to the unit clause on `u` with sign `sgn` twisted by the constants' parity. -/
theorem xorBlock_proj_oneFree {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (u : Fin N₂) :
    ∀ (zs : List (Fin N₁)) (sgn : Bool), numFree varMap zs = 1 →
      (∀ z ∈ zs, ∀ u', varMap z = Sum.inr u' → u' = u) →
      ∀ c ∈ xorBlockClauses zs sgn, clauseFixedTrue varMap c = false →
        projClause varMap c = [⟨u, bne sgn (parConst varMap zs)⟩]
  | [], _, h1, _, _, _, _ => by simp [numFree] at h1
  | [z], sgn, h1, hu, c, hc, _ => by
      simp only [xorBlockClauses, List.mem_singleton] at hc
      subst hc
      cases hz : varMap z with
      | inl b => simp [numFree, isFreeImg, hz] at h1
      | inr u' =>
          have hu' := hu z List.mem_cons_self u' hz
          subst hu'
          simp [projClause, parConst, constOf, hz]
  | z :: z₂ :: zs, sgn, h1, hu, c, hc, hft => by
      have hu' : ∀ z' ∈ z₂ :: zs, ∀ u', varMap z' = Sum.inr u' → u' = u :=
        fun z' hz' => hu z' (List.mem_cons_of_mem _ hz')
      simp only [xorBlockClauses, List.mem_append, List.mem_map] at hc
      cases hz : varMap z with
      | inl b =>
          have h1' : numFree varMap (z₂ :: zs) = 1 := by
            rw [numFree_cons, hz] at h1; simp only [isFreeImg, Bool.false_eq_true, ↓reduceIte] at h1; omega
          rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.or_eq_false_iff]
              at hft
            obtain ⟨hb, hft'⟩ := hft
            have hp := xorBlock_proj_oneFree varMap u (z₂ :: zs) sgn h1' hu' c' hc' hft'
            simp only [projClause, List.filterMap_cons, hz] at hp ⊢
            rw [hp, parConst_cons varMap z, hz]
            simp only [constOf]
            cases b <;> simp_all
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.or_eq_false_iff]
              at hft
            obtain ⟨hb, hft'⟩ := hft
            have hp := xorBlock_proj_oneFree varMap u (z₂ :: zs) (!sgn) h1' hu' c' hc' hft'
            simp only [projClause, List.filterMap_cons, hz] at hp ⊢
            rw [hp, parConst_cons varMap z, hz]
            simp only [constOf]
            generalize parConst varMap (z₂ :: zs) = p
            cases b <;> cases sgn <;> cases p <;> simp_all
      | inr u' =>
          have huu := hu z List.mem_cons_self u' hz
          subst huu
          have h0' : numFree varMap (z₂ :: zs) = 0 := by
            rw [numFree_cons, hz] at h1; simp only [isFreeImg, Bool.false_eq_true, ↓reduceIte] at h1; omega
          rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.false_or] at hft
            obtain ⟨hp, hpar⟩ := xorBlock_proj_noFree varMap (z₂ :: zs) sgn h0' c' hc' hft
            simp only [projClause, List.filterMap_cons, hz] at hp ⊢
            rw [hp, parConst_cons varMap z, hz, hpar]
            simp only [constOf]
            cases sgn <;> rfl
          · simp only [clauseFixedTrue, List.any_cons, litFixedTrue, hz, Bool.false_or] at hft
            obtain ⟨hp, hpar⟩ := xorBlock_proj_noFree varMap (z₂ :: zs) (!sgn) h0' c' hc' hft
            simp only [projClause, List.filterMap_cons, hz] at hp ⊢
            rw [hp, parConst_cons varMap z, hz, hpar]
            simp only [constOf]
            cases sgn <;> rfl

/-- **Lifted clauses project onto base clauses.** If every block keeps exactly one surviving
variable, mapped to its base variable, and its constants have even parity, then every lifted
clause of `C` that is not fixed true projects exactly onto `C`. -/
theorem liftXorClause_proj {M K : Nat} (varMap : Fin (M * (K + 1)) → Sum Bool (Fin M))
    (hblk : ∀ u : Fin M, numFree varMap (blockVarsList M K u) = 1 ∧
      (∀ z ∈ blockVarsList M K u, ∀ u', varMap z = Sum.inr u' → u' = u) ∧
      parConst varMap (blockVarsList M K u) = false) :
    ∀ C : Clause M, ∀ c ∈ liftXorClause M K C, clauseFixedTrue varMap c = false →
      projClause varMap c = C
  | [], c, hc, _ => by
      simp only [liftXorClause, List.mem_singleton] at hc
      subst hc; rfl
  | l :: ls, c, hc, hft => by
      simp only [liftXorClause, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
      simp only [clauseFixedTrue, List.any_append, Bool.or_eq_false_iff] at hft
      obtain ⟨hft₁, hft₂⟩ := hft
      obtain ⟨h1, hu, hpar⟩ := hblk l.var
      have hp₁ := xorBlock_proj_oneFree varMap l.var _ l.sign h1 hu c₁ hc₁ hft₁
      have hp₂ := liftXorClause_proj varMap hblk ls c₂ hc₂ hft₂
      rw [hpar] at hp₁
      simp only [projClause, List.filterMap_append] at hp₁ hp₂ ⊢
      rw [hp₁, hp₂]
      simp

/-! ## Section 3: Good Restrictions and the Width Lower Bound -/

/-- The block of the variable `(u, j)` is `u`. -/
theorem varBlock_blockVar' (M K : Nat) (u : Fin M) (j : Fin (K + 1)) :
    varBlock (blockVar M K u j) = u := by
  apply Fin.ext
  dsimp only [varBlock, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- The coordinate of the variable `(u, j)` is `j`. -/
theorem varCoord_blockVar' (M K : Nat) (u : Fin M) (j : Fin (K + 1)) :
    varCoord (blockVar M K u j) = j := by
  apply Fin.ext
  dsimp only [varCoord, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Distinct coordinates of a block give distinct variables. -/
theorem blockVar_inj (M K : Nat) (u : Fin M) : Function.Injective (blockVar M K u) := by
  intro j j' h
  have := congrArg varCoord h
  rwa [varCoord_blockVar', varCoord_blockVar'] at this

/-- Coordinates of block `u` left free by `ρ`. -/
def freeCoords {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M) : List (Fin (K + 1)) :=
  (List.finRange (K + 1)).filter fun j => (ρ (blockVar M K u j)).isNone

/-- Every block keeps at least two free variables under `ρ`. -/
def GoodBlocks {M K : Nat} (ρ : PartialRes (M * (K + 1))) : Prop :=
  ∀ u : Fin M, 2 ≤ (freeCoords ρ u).length

/-- A coordinate is free in block `u` iff `ρ` leaves its variable unset. -/
theorem mem_freeCoords {M K : Nat} {ρ : PartialRes (M * (K + 1))} {u : Fin M} {j : Fin (K + 1)} :
    j ∈ freeCoords ρ u ↔ ρ (blockVar M K u j) = none := by
  simp [freeCoords, List.mem_filter, List.mem_finRange, Option.isNone_iff_eq_none]

/-- The free coordinates of a block are listed without repetition. -/
theorem nodup_freeCoords {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M) :
    (freeCoords ρ u).Nodup :=
  (List.nodup_finRange _).filter _

/-- The free coordinate of block `u` that survives as the base variable. -/
def designated {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M) : Fin (K + 1) :=
  (freeCoords ρ u).getD 0 0

/-- The free coordinate of block `u` that absorbs the parity of the fixed coordinates. -/
def auxCoord {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M) : Fin (K + 1) :=
  (freeCoords ρ u).getD 1 0

/-- Parity of the values that `ρ` assigns in block `u` (free coordinates count as `false`). -/
def blockPar {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M) : Bool :=
  xorBools ((List.finRange (K + 1)).map fun j => (ρ (blockVar M K u j)).getD false)

/-- The projection map attached to `ρ`: fixed variables keep their values, the designated free
coordinate of each block becomes the base variable, the auxiliary free coordinate takes the parity
of the fixed ones, and all other free coordinates are set to `false`. -/
def liftVarMap {M K : Nat} (ρ : PartialRes (M * (K + 1))) : Fin (M * (K + 1)) → Sum Bool (Fin M) :=
  fun v =>
    match ρ v with
    | some b => .inl b
    | none =>
        if varCoord v = designated ρ (varBlock v) then .inr (varBlock v)
        else if varCoord v = auxCoord ρ (varBlock v) then .inl (blockPar ρ (varBlock v))
        else .inl false

/-- The projection map extends the restriction. -/
theorem liftVarMap_ext {M K : Nat} (ρ : PartialRes (M * (K + 1))) :
    ∀ v b, ρ v = some b → liftVarMap ρ v = .inl b := by
  intro v b h
  simp [liftVarMap, h]

/-- The projection map on the variable `(u, j)`. -/
theorem liftVarMap_blockVar {M K : Nat} (ρ : PartialRes (M * (K + 1))) (u : Fin M)
    (j : Fin (K + 1)) :
    liftVarMap ρ (blockVar M K u j) =
      match ρ (blockVar M K u j) with
      | some b => .inl b
      | none =>
          if j = designated ρ u then .inr u
          else if j = auxCoord ρ u then .inl (blockPar ρ u) else .inl false := by
  simp only [liftVarMap, varBlock_blockVar', varCoord_blockVar']

/-- Under a good restriction, the designated and auxiliary coordinates are distinct free
coordinates. -/
theorem good_facts {M K : Nat} {ρ : PartialRes (M * (K + 1))} (hgood : GoodBlocks ρ) (u : Fin M) :
    designated ρ u ∈ freeCoords ρ u ∧ auxCoord ρ u ∈ freeCoords ρ u ∧
      designated ρ u ≠ auxCoord ρ u := by
  have hlen := hgood u
  have h0 : 0 < (freeCoords ρ u).length := by omega
  have h1 : 1 < (freeCoords ρ u).length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [designated, List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0
  · rw [auxCoord, List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
  · rw [designated, auxCoord, List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1]
    intro heq
    have := (nodup_freeCoords ρ u).getElem_inj_iff.mp heq
    omega

/-- A mapped list with no surviving image has no surviving variable. -/
theorem numFree_map_zero {α : Type} {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (g : α → Fin N₁) :
    ∀ js : List α, (∀ j ∈ js, isFreeImg (varMap (g j)) = false) → numFree varMap (js.map g) = 0
  | [], _ => rfl
  | j :: js, h => by
      rw [List.map_cons, numFree_cons, h j List.mem_cons_self,
        numFree_map_zero varMap g js fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]
      rfl

/-- A duplicate-free mapped list whose only surviving image comes from `d` has exactly one
surviving variable. -/
theorem numFree_map_one {α : Type} {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (g : α → Fin N₁) (d : α) :
    ∀ js : List α, js.Nodup → d ∈ js →
      (∀ j ∈ js, isFreeImg (varMap (g j)) = true ↔ j = d) → numFree varMap (js.map g) = 1
  | [], _, hd, _ => by cases hd
  | j :: js, hnd, hd, h => by
      obtain ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, numFree_cons]
      by_cases hjd : j = d
      · subst hjd
        rw [(h j List.mem_cons_self).mpr rfl, numFree_map_zero varMap g js fun j' hj' => by
          cases hf : isFreeImg (varMap (g j')) with
          | false => rfl
          | true =>
              have := (h j' (List.mem_cons_of_mem _ hj')).mp hf
              subst this
              exact absurd hj' hj]
        rfl
      · have hfj : isFreeImg (varMap (g j)) = false := by
          cases hf : isFreeImg (varMap (g j)) with
          | false => rfl
          | true => exact absurd ((h j List.mem_cons_self).mp hf) hjd
        rw [hfj, numFree_map_one varMap g d js hnd' ((List.mem_cons.mp hd).resolve_left
          (Ne.symm hjd)) fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]
        rfl

/-- If the constants agree with `h`, the parity of a mapped list is the XOR of `h`. -/
theorem parConst_map_eq {α : Type} {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (g : α → Fin N₁) (h : α → Bool) :
    ∀ js : List α, (∀ j ∈ js, constOf (varMap (g j)) = h j) →
      parConst varMap (js.map g) = xorBools (js.map h)
  | [], _ => rfl
  | j :: js, hj => by
      rw [List.map_cons, parConst_cons, hj j List.mem_cons_self,
        parConst_map_eq varMap g h js fun j' hj' => hj j' (List.mem_cons_of_mem _ hj')]
      rfl

/-- Changing the constant at a single entry `e` of a duplicate-free list changes the parity by
the difference at `e`. -/
theorem parConst_map_swap {α : Type} {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (g : α → Fin N₁) (h : α → Bool) (e : α) :
    ∀ js : List α, js.Nodup → e ∈ js → (∀ j ∈ js, j ≠ e → constOf (varMap (g j)) = h j) →
      parConst varMap (js.map g) = bne (xorBools (js.map h)) (bne (h e) (constOf (varMap (g e))))
  | [], _, he, _ => by cases he
  | j :: js, hnd, he, hj => by
      obtain ⟨hjn, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, parConst_cons, List.map_cons]
      by_cases hje : j = e
      · subst hje
        rw [parConst_map_eq varMap g h js fun j' hj' =>
          hj j' (List.mem_cons_of_mem _ hj') fun heq => hjn (heq ▸ hj')]
        show _ = bne (bne (h j) (xorBools (js.map h))) _
        generalize xorBools (js.map h) = X
        generalize h j = a
        generalize constOf (varMap (g j)) = c
        cases X <;> cases a <;> cases c <;> rfl
      · rw [hj j List.mem_cons_self hje, parConst_map_swap varMap g h e js hnd'
          ((List.mem_cons.mp he).resolve_left (Ne.symm hje))
          fun j' hj' => hj j' (List.mem_cons_of_mem _ hj')]
        show _ = bne (bne (h j) (xorBools (js.map h))) _
        generalize xorBools (js.map h) = X
        generalize h j = a
        generalize h e = a'
        generalize constOf (varMap (g e)) = c
        cases X <;> cases a <;> cases a' <;> cases c <;> rfl

/-- Under a good restriction, every block satisfies the hypotheses of `liftXorClause_proj`. -/
theorem liftVarMap_block {M K : Nat} {ρ : PartialRes (M * (K + 1))} (hgood : GoodBlocks ρ)
    (u : Fin M) :
    numFree (liftVarMap ρ) (blockVarsList M K u) = 1 ∧
      (∀ z ∈ blockVarsList M K u, ∀ u', liftVarMap ρ z = Sum.inr u' → u' = u) ∧
      parConst (liftVarMap ρ) (blockVarsList M K u) = false := by
  obtain ⟨hd, he, hde⟩ := good_facts hgood u
  have hdn := mem_freeCoords.mp hd
  have hen := mem_freeCoords.mp he
  refine ⟨?_, ?_, ?_⟩
  · unfold blockVarsList
    refine numFree_map_one _ _ (designated ρ u) _ (List.nodup_finRange _) (List.mem_finRange _)
      fun j _ => ?_
    rw [liftVarMap_blockVar]
    constructor
    · intro hf
      cases hρ : ρ (blockVar M K u j) with
      | some b => rw [hρ] at hf; simp [isFreeImg] at hf
      | none =>
          rw [hρ] at hf
          by_contra hjd
          simp only [hjd, ↓reduceIte] at hf
          split_ifs at hf <;> simp [isFreeImg] at hf
    · intro hj
      subst hj
      rw [hdn]
      simp [isFreeImg]
  · intro z hz u' hu'
    unfold blockVarsList at hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    rw [liftVarMap_blockVar] at hu'
    cases hρ : ρ (blockVar M K u j) with
    | some b => rw [hρ] at hu'; cases hu'
    | none =>
        rw [hρ] at hu'
        simp only at hu'
        split_ifs at hu' with h1 h2
        · injection hu' with h; exact h.symm
  · unfold blockVarsList
    have hne : auxCoord ρ u ≠ designated ρ u := fun h => hde h.symm
    rw [parConst_map_swap (liftVarMap ρ) (blockVar M K u)
      (fun j => (ρ (blockVar M K u j)).getD false) (auxCoord ρ u) _ (List.nodup_finRange _)
      (List.mem_finRange _) ?_]
    · rw [liftVarMap_blockVar, hen]
      simp only [hne, ↓reduceIte, constOf, Option.getD_none]
      show bne (blockPar ρ u) (bne false (blockPar ρ u)) = false
      cases blockPar ρ u <;> rfl
    · intro j _ hje
      rw [liftVarMap_blockVar]
      cases hρ : ρ (blockVar M K u j) with
      | some b => simp [constOf]
      | none =>
          by_cases hjd : j = designated ρ u
          · simp [hjd, constOf]
          · simp [hjd, hje, constOf]

/-- The XOR lift of an arbitrary base CNF `H` over `M` variables: each base variable becomes the XOR
of `K + 1` fresh variables. The lifted ordering principle is `liftXorCNF (e3OrdCNF n) K`. -/
def liftXorCNF {M : Nat} (H : CNF M) (K : Nat) : CNF (M * (K + 1)) :=
  H.flatMap (liftXorClause M K)

/-- The lifted ordering principle is the XOR lift of the ordering principle. -/
theorem e3OrdXorCNF_eq_lift (n K : Nat) : e3OrdXorCNF n K = liftXorCNF (e3OrdCNF n) K := rfl

/-- If every base clause has at most `c₀` literals, every clause of the restricted XOR lift has width
at most `c₀ * (K + 1)`. -/
theorem cnfWidth_restricted_liftXor_le {M K c₀ : Nat} (H : CNF M) (hH : ∀ C ∈ H, C.length ≤ c₀)
    (ρ : PartialRes (M * (K + 1))) :
    cnfWidth (applyResCNF ρ (liftXorCNF H K)) ≤ c₀ * (K + 1) := by
  refine cnfWidth_le_of_all fun c' hc' => ?_
  obtain ⟨c, hc, hrc⟩ := List.mem_filterMap.mp hc'
  obtain ⟨C, hC, hcl⟩ := List.mem_flatMap.mp hc
  have hlen := (liftXorClause_spec M K C).2 c hcl
  unfold applyResClause at hrc
  split_ifs at hrc
  injection hrc with heq
  subst heq
  calc clauseWidth (c.filter fun l => !(litKilledBy ρ l))
      ≤ (c.filter fun l => !(litKilledBy ρ l)).length := length_dedupLits_le _
    _ ≤ c.length := List.length_filter_le _ _
    _ = C.length * (K + 1) := hlen
    _ ≤ c₀ * (K + 1) := Nat.mul_le_mul_right _ (hH C hC)

/-- Every clause of the restricted lifted ordering principle has width at most `3 * (K + 1)`. -/
theorem cnfWidth_restricted_lift_le (n K : Nat) (ρ : PartialRes (ordVarCount n * (K + 1))) :
    cnfWidth (applyResCNF ρ (e3OrdXorCNF n K)) ≤ 3 * (K + 1) :=
  cnfWidth_restricted_liftXor_le (e3OrdCNF n) (fun _ hC => length_le_three_of_mem_e3OrdCNF hC) ρ

/-- **Width transfer under good restrictions.** If every DAG-like Resolution refutation of the base
CNF `H` has width at least `w`, and every block keeps at least two free variables under `ρ`, then
every DAG-like Resolution refutation of the restricted XOR lift has width at least `w`. -/
theorem restricted_liftXor_width_lb {M K w : Nat} (H : CNF M)
    (hw : ∀ δ : DAGResProof H, w ≤ δ.width) (ρ : PartialRes (M * (K + 1))) (hgood : GoodBlocks ρ)
    (δ : DAGResProof (applyResCNF ρ (liftXorCNF H K))) : w ≤ δ.width := by
  obtain ⟨δ', hδ'⟩ := exists_projected_dagRes_of_restricted ρ (liftVarMap ρ) (liftVarMap_ext ρ)
    (fun c hc hft => by
      obtain ⟨C, hC, hcl⟩ := List.mem_flatMap.mp hc
      rw [liftXorClause_proj (liftVarMap ρ) (liftVarMap_block hgood) C c hcl hft]
      exact hC) δ
  exact Nat.le_trans (hw δ') hδ'

/-- **Width lower bound under good restrictions.** If every block keeps at least two free
variables under `ρ`, then every DAG-like Resolution refutation of the restricted lifted ordering
principle has width at least `n / 6`. -/
theorem restricted_lifted_width_lb {n K : Nat} (hn : 6 ≤ n)
    (ρ : PartialRes (ordVarCount n * (K + 1))) (hgood : GoodBlocks ρ)
    (δ : DAGResProof (applyResCNF ρ (e3OrdXorCNF n K))) : n / 6 ≤ δ.width :=
  restricted_liftXor_width_lb (e3OrdCNF n) (fun δ' => e3OrdCNF_dagRes_width_lb n hn δ') ρ hgood δ

/-! ## Section 4: Counting Bad Restrictions -/

/-- A restriction that is not good leaves some block with all coordinates but one fixed. -/
theorem exists_block_of_not_good {M K : Nat} {ρ : PartialRes (M * (K + 1))}
    (h : ¬ GoodBlocks ρ) :
    ∃ u : Fin M, ∃ j : Fin (K + 1), ∀ j' : Fin (K + 1), j' ≠ j → ρ (blockVar M K u j') ≠ none := by
  obtain ⟨u, hu⟩ : ∃ u, (freeCoords ρ u).length < 2 := by
    by_contra hall
    exact h fun u => by
      by_contra hlt
      exact hall ⟨u, by omega⟩
  refine ⟨u, ?_⟩
  rcases hL : freeCoords ρ u with _ | ⟨j₀, _ | ⟨j₁, rest⟩⟩
  · refine ⟨0, fun j' _ hj' => ?_⟩
    have := mem_freeCoords.mpr hj'
    rw [hL] at this
    cases this
  · refine ⟨j₀, fun j' hne hj' => ?_⟩
    have := mem_freeCoords.mpr hj'
    rw [hL] at this
    exact hne (List.mem_singleton.mp this)
  · rw [hL] at hu
    simp at hu

/-- The block variables of block `u` other than coordinate `j`. -/
def blockOthers (M K : Nat) (u : Fin M) (j : Fin (K + 1)) : Finset (Fin (M * (K + 1))) :=
  (Finset.univ.erase j).map ⟨blockVar M K u, blockVar_inj M K u⟩

/-- There are `K` block variables other than a given coordinate. -/
theorem card_blockOthers (M K : Nat) (u : Fin M) (j : Fin (K + 1)) :
    (blockOthers M K u j).card = K := by
  rw [blockOthers, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

private theorem sum_map_le_const {α : Type} (g : α → Nat) (x : Nat) :
    ∀ L : List α, (∀ a ∈ L, g a ≤ x) → (L.map g).sum ≤ L.length * x
  | [], _ => by simp
  | a :: L, h => by
      have ih := sum_map_le_const g x L fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ha := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-- **Bad restrictions are rare.** In the independent small-restriction space over the
`M * (K + 1)` lifted variables, the restrictions leaving some block with at most one free
variable number at most `M * (K + 1) * ((2 * b) ^ K * W ^ (M * (K + 1) - K))`. -/
theorem bernoulli_bad_count {M K W b : Nat} (hb : 2 * b ≤ W) :
    cnt (fun f : Fin (M * (K + 1)) → Fin W => ¬ GoodBlocks (bernoulliRes (M * (K + 1)) W b f)) ≤
      M * (K + 1) * ((2 * b) ^ K * W ^ (M * (K + 1) - K)) := by
  let E : Fin M → Fin (K + 1) → (Fin (M * (K + 1)) → Fin W) → Prop := fun u j f =>
    ∀ v ∈ blockOthers M K u j, bernoulliRes (M * (K + 1)) W b f v ≠ none
  have hE : ∀ u j, cnt (E u j) = (2 * b) ^ K * W ^ (M * (K + 1) - K) := by
    intro u j
    rw [bernoulli_card_allSet hb, card_blockOthers]
  have himp : ∀ f, ¬ GoodBlocks (bernoulliRes (M * (K + 1)) W b f) →
      ∃ u ∈ List.finRange M, ∃ j ∈ List.finRange (K + 1), E u j f := by
    intro f hf
    obtain ⟨u, j, hj⟩ := exists_block_of_not_good hf
    refine ⟨u, List.mem_finRange u, j, List.mem_finRange j, fun v hv => ?_⟩
    simp only [blockOthers, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk] at hv
    obtain ⟨j', hj', rfl⟩ := hv
    exact hj j' hj'
  calc cnt (fun f => ¬ GoodBlocks (bernoulliRes (M * (K + 1)) W b f))
      ≤ cnt (fun f => ∃ u ∈ List.finRange M, ∃ j ∈ List.finRange (K + 1), E u j f) :=
        cnt_mono himp
    _ ≤ ((List.finRange M).map fun u =>
          cnt (fun f => ∃ j ∈ List.finRange (K + 1), E u j f)).sum :=
        cnt_exists_le_sum (fun u f => ∃ j ∈ List.finRange (K + 1), E u j f) _
    _ ≤ (List.finRange M).length * ((K + 1) * ((2 * b) ^ K * W ^ (M * (K + 1) - K))) := by
        refine sum_map_le_const _ _ _ fun u _ => ?_
        calc cnt (fun f => ∃ j ∈ List.finRange (K + 1), E u j f)
            ≤ ((List.finRange (K + 1)).map fun j => cnt (E u j)).sum :=
              cnt_exists_le_sum (fun j f => E u j f) _
          _ ≤ (List.finRange (K + 1)).length * ((2 * b) ^ K * W ^ (M * (K + 1) - K)) :=
              sum_map_le_const _ _ _ fun j _ => (hE u j).le
          _ = (K + 1) * ((2 * b) ^ K * W ^ (M * (K + 1) - K)) := by rw [List.length_finRange]
    _ = M * (K + 1) * ((2 * b) ^ K * W ^ (M * (K + 1) - K)) := by
        rw [List.length_finRange, Nat.mul_assoc]

/-! ## Section 5: Exponential `Res(k)` Lower Bound via Small Restrictions -/

/-- The constant `(1 + k * 4 ^ k) ^ k` that controls the decision-tree height in the lower bound. -/
def sbiLiftConst (k : Nat) : Nat := (1 + k * 4 ^ k) ^ k

private theorem six_mul_lt_two_pow (K : Nat) (hK : 8 ≤ K) : 6 * (K + 1) < 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K hK ih =>
      have h8 : 8 ≤ 2 ^ K :=
        le_trans (by decide : 8 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hK)
      rw [pow_succ]
      omega

/-- The height factor: `(1 + k * (4 * R) ^ k) ^ k ≤ sbiLiftConst k * R ^ (k * k)`. -/
theorem height_factor_le (k R : Nat) (hR : 1 ≤ R) :
    (1 + k * (4 * R) ^ k) ^ k ≤ sbiLiftConst k * R ^ (k * k) := by
  have hRk : 1 ≤ R ^ k := Nat.one_le_pow _ _ hR
  have h1 : 1 + k * (4 * R) ^ k ≤ (1 + k * 4 ^ k) * R ^ k := by
    rw [mul_pow]
    nlinarith
  calc (1 + k * (4 * R) ^ k) ^ k ≤ ((1 + k * 4 ^ k) * R ^ k) ^ k := Nat.pow_le_pow_left h1 k
    _ = sbiLiftConst k * R ^ (k * k) := by rw [mul_pow, ← pow_mul]; rfl

/-- **Small-restriction lower bound for an arbitrary XOR-lifted CNF.** Let `H` be a CNF over `M`
variables whose clauses have at most `c₀` literals and whose DAG-like Resolution refutations all
have width at least `w`. Use the independent small-restriction space with `W = 4 * R` codes and
`b = 1` over the `M * (K + 1)` lifted variables. If bad restrictions are rare
(`2 * (M * (K + 1)) * 2 ^ K < W ^ K`), the restricted clause width `c₀ * (K + 1)` is below `w`, and
`3 * ((1 + k * W ^ k) ^ k * (s + 1)) ≤ w` (which bounds the switching height), then every `Res(k)`
refutation of `liftXorCNF H K` has symbol size greater than `2 ^ (s - 1)`. -/
theorem sbi_resK_liftXor_lb {M : Nat} (k K R s c₀ w : Nat) (H : CNF M) (hR : 1 ≤ R) (hs : 1 ≤ s)
    (hH : ∀ C ∈ H, C.length ≤ c₀) (hw : ∀ δ : DAGResProof H, w ≤ δ.width)
    (hbad : 2 * (M * (K + 1)) * 2 ^ K < (4 * R) ^ K) (hw1 : c₀ * (K + 1) < w)
    (hw2 : 3 * ((1 + k * (4 * R) ^ k) ^ k * (s + 1)) ≤ w)
    (π : ResKProof k (liftXorCNF H K)) : 2 ^ (s - 1) < π.symbolSize := by
  by_contra hle
  have hle' : π.symbolSize ≤ 2 ^ (s - 1) := Nat.le_of_not_lt hle
  have hW : 0 < 4 * R := by omega
  have hWk : 1 ≤ (4 * R) ^ k := Nat.one_le_pow _ _ hW
  have hreg := bernoulli_sbiRegular (M * (K + 1)) (4 * R) 1 k (by omega) hW
  rw [one_pow] at hreg
  have hc := sbi_decay_exponent hWk
  have hcard : Fintype.card (Fin (M * (K + 1)) → Fin (4 * R)) = (4 * R) ^ (M * (K + 1)) := by
    simp
  have hWpos : 0 < (4 * R) ^ (M * (K + 1)) := Nat.pow_pos hW
  set Bad : (Fin (M * (K + 1)) → Fin (4 * R)) → Prop :=
    fun f => ¬ GoodBlocks (bernoulliRes (M * (K + 1)) (4 * R) 1 f) with hBad
  have h2bad : 2 * cnt Bad < (4 * R) ^ (M * (K + 1)) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hM1
    · have h0 : cnt Bad = 0 := by
        have : cnt Bad ≤ cnt (fun _ : Fin (M * (K + 1)) → Fin (4 * R) => False) :=
          cnt_mono fun f hf => hf fun u => absurd u.isLt (by omega)
        rw [cnt_false] at this
        omega
      rw [h0]
      omega
    · have hbadc := bernoulli_bad_count (M := M) (K := K) (W := 4 * R) (b := 1) (by omega)
      rw [Nat.mul_one] at hbadc
      have hKN : K ≤ M * (K + 1) := by nlinarith
      have hWN : (4 * R) ^ (M * (K + 1)) = (4 * R) ^ K * (4 * R) ^ (M * (K + 1) - K) := by
        rw [← pow_add]; congr 1; omega
      have hWNK : 0 < (4 * R) ^ (M * (K + 1) - K) := Nat.pow_pos hW
      calc 2 * cnt Bad
          ≤ 2 * (M * (K + 1) * (2 ^ K * (4 * R) ^ (M * (K + 1) - K))) :=
            Nat.mul_le_mul_left 2 hbadc
        _ = (2 * (M * (K + 1)) * 2 ^ K) * (4 * R) ^ (M * (K + 1) - K) := by ring
        _ < (4 * R) ^ K * (4 * R) ^ (M * (K + 1) - K) := Nat.mul_lt_mul_of_pos_right hbad hWNK
        _ = (4 * R) ^ (M * (K + 1)) := hWN.symm
  have hlines : π.lineCount < 2 ^ (s - 1) := Nat.lt_of_lt_of_le π.lineCount_lt_symbolSize hle'
  have hs2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcount : π.lineCount * Fintype.card (Fin (M * (K + 1)) → Fin (4 * R)) +
      2 ^ s * cnt Bad < 2 ^ s * Fintype.card (Fin (M * (K + 1)) → Fin (4 * R)) := by
    rw [hcard, hs2]
    have h1 : π.lineCount * (4 * R) ^ (M * (K + 1)) < 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) :=
      Nat.mul_lt_mul_of_pos_right hlines hWpos
    have h2 : 2 * 2 ^ (s - 1) * cnt Bad ≤ 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) := by
      calc 2 * 2 ^ (s - 1) * cnt Bad = 2 ^ (s - 1) * (2 * cnt Bad) := by ring
        _ ≤ 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) := Nat.mul_le_mul_left _ h2bad.le
    calc π.lineCount * (4 * R) ^ (M * (K + 1)) + 2 * 2 ^ (s - 1) * cnt Bad
        < 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) + 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) :=
          Nat.add_lt_add_of_lt_of_le h1 h2
      _ = 2 * 2 ^ (s - 1) * (4 * R) ^ (M * (K + 1)) := by ring
  obtain ⟨f, hf, δ, hδ⟩ := sbi_resK_to_narrow_dagRes hreg hc π Bad s hcount
  have hgood : GoodBlocks (bernoulliRes (M * (K + 1)) (4 * R) 1 f) := by
    by_contra hng
    exact hf hng
  have hwlb := restricted_liftXor_width_lb H hw _ hgood δ
  have hcw := cnfWidth_restricted_liftXor_le (K := K) H hH (bernoulliRes (M * (K + 1)) (4 * R) 1 f)
  have hH' := sbiHeight_lt ((4 * R) ^ k) k s
  have h3H : 3 * sbiHeight ((4 * R) ^ k) k s < w := by
    have : 3 * (sbiHeight ((4 * R) ^ k) k s + 1) ≤ 3 * ((1 + k * (4 * R) ^ k) ^ k * (s + 1)) :=
      Nat.mul_le_mul_left 3 hH'
    omega
  have hcw' : cnfWidth (applyResCNF (bernoulliRes (M * (K + 1)) (4 * R) 1 f) (liftXorCNF H K)) < w :=
    by omega
  have hmax : max (cnfWidth (applyResCNF (bernoulliRes (M * (K + 1)) (4 * R) 1 f)
      (liftXorCNF H K))) (3 * sbiHeight ((4 * R) ^ k) k s) < w := Nat.max_lt.mpr ⟨hcw', h3H⟩
  omega

/-- **General form of the lifted-ordering lower bound.** With `W = 4 * R` codes and `b = 1` over the
`N = ordVarCount n * (K + 1)` lifted variables: if bad restrictions are rare
(`2 * N * 2 ^ K < W ^ K`) and both the clause width `3 * (K + 1)` and the switching height
`3 * sbiHeight (W ^ k) k s` stay below `n / 6`, then every `Res(k)` refutation of
`e3OrdXorCNF n K` has symbol size greater than `2 ^ (s - 1)`. -/
theorem sbi_resK_lifted_ord_lb_general (k n K R s : Nat) (hR : 1 ≤ R) (hs : 1 ≤ s)
    (hn6 : 6 ≤ n) (hbad : 2 * (ordVarCount n * (K + 1)) * 2 ^ K < (4 * R) ^ K)
    (hw1 : 18 * (K + 1) + 18 ≤ n) (hw2 : 18 * ((1 + k * (4 * R) ^ k) ^ k * (s + 1)) ≤ n)
    (π : ResKProof k (e3OrdXorCNF n K)) : 2 ^ (s - 1) < π.symbolSize :=
  sbi_resK_liftXor_lb k K R s 3 (n / 6) (e3OrdCNF n) hR hs
    (fun _ hC => length_le_three_of_mem_e3OrdCNF hC) (fun δ => e3OrdCNF_dagRes_width_lb n hn6 δ)
    hbad (by omega) (by omega) π

/-- **Unconditional exponential `Res(k)` lower bound via small restrictions.** For every `k` and
every `R ≥ 18 * (sbiLiftConst k + 4 * k ^ 2 + 10)`, let `n = R ^ (2 * (k ^ 2 + 1))` and
`K = 4 * (k ^ 2 + 1) + 4`. Every `Res(k)` refutation of the XOR-lifted ordering principle
`e3OrdXorCNF n K` (over `ordVarCount n * (K + 1)` variables) has symbol size greater than
`2 ^ (R ^ (k ^ 2 + 1) - 2)`, that is, `2 ^ (√n - 2)` (see `sbi_resK_lifted_ord_exp_lb_sqrt`).

The restrictions used fix each variable with probability `1 / (2 * R)` only. -/
theorem sbi_resK_lifted_ord_exp_lb (k R : Nat) (hR : 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R)
    (π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4))) :
    2 ^ (R ^ (k ^ 2 + 1) - 2) < π.symbolSize := by
  have hR1 : 1 ≤ R := by omega
  have hRT : R ≤ R ^ (k ^ 2 + 1) := Nat.le_self_pow (by omega) R
  have hRn : R ≤ R ^ (2 * (k ^ 2 + 1)) := Nat.le_self_pow (by omega) R
  have hn1 : 1 ≤ R ^ (2 * (k ^ 2 + 1)) := le_trans hR1 hRn
  have hA := height_factor_le k R hR1
  have hM : ordVarCount (R ^ (2 * (k ^ 2 + 1))) ≤ 3 * (R ^ (2 * (k ^ 2 + 1))) ^ 2 := by
    unfold ordVarCount
    nlinarith
  have hn2 : (R ^ (2 * (k ^ 2 + 1))) ^ 2 = R ^ (4 * (k ^ 2 + 1)) := by
    rw [← pow_mul]; ring_nf
  have hRK : R ^ (4 * (k ^ 2 + 1)) ≤ R ^ (4 * (k ^ 2 + 1) + 4) :=
    Nat.pow_le_pow_right hR1 (by omega)
  have hKpos : 0 < R ^ (4 * (k ^ 2 + 1)) := Nat.pow_pos hR1
  have h6 := six_mul_lt_two_pow (4 * (k ^ 2 + 1) + 4) (by omega)
  have hbad : 2 * (ordVarCount (R ^ (2 * (k ^ 2 + 1))) * (4 * (k ^ 2 + 1) + 4 + 1)) *
      2 ^ (4 * (k ^ 2 + 1) + 4) < (4 * R) ^ (4 * (k ^ 2 + 1) + 4) := by
    have h4 : (4 * R) ^ (4 * (k ^ 2 + 1) + 4) =
        2 ^ (4 * (k ^ 2 + 1) + 4) * (2 ^ (4 * (k ^ 2 + 1) + 4) * R ^ (4 * (k ^ 2 + 1) + 4)) := by
      rw [show (4 : Nat) * R = 2 * 2 * R by ring, mul_pow, mul_pow]; ring
    rw [h4]
    have hlt : 2 * (ordVarCount (R ^ (2 * (k ^ 2 + 1))) * (4 * (k ^ 2 + 1) + 4 + 1)) <
        2 ^ (4 * (k ^ 2 + 1) + 4) * R ^ (4 * (k ^ 2 + 1) + 4) := by
      calc 2 * (ordVarCount (R ^ (2 * (k ^ 2 + 1))) * (4 * (k ^ 2 + 1) + 4 + 1))
          ≤ 2 * (3 * R ^ (4 * (k ^ 2 + 1)) * (4 * (k ^ 2 + 1) + 4 + 1)) := by
            rw [← hn2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM)
        _ = 6 * (4 * (k ^ 2 + 1) + 4 + 1) * R ^ (4 * (k ^ 2 + 1)) := by ring
        _ < 2 ^ (4 * (k ^ 2 + 1) + 4) * R ^ (4 * (k ^ 2 + 1)) :=
            Nat.mul_lt_mul_of_pos_right h6 hKpos
        _ ≤ 2 ^ (4 * (k ^ 2 + 1) + 4) * R ^ (4 * (k ^ 2 + 1) + 4) := Nat.mul_le_mul_left _ hRK
    calc 2 * (ordVarCount (R ^ (2 * (k ^ 2 + 1))) * (4 * (k ^ 2 + 1) + 4 + 1)) *
          2 ^ (4 * (k ^ 2 + 1) + 4)
        = 2 ^ (4 * (k ^ 2 + 1) + 4) *
            (2 * (ordVarCount (R ^ (2 * (k ^ 2 + 1))) * (4 * (k ^ 2 + 1) + 4 + 1))) := by ring
      _ < 2 ^ (4 * (k ^ 2 + 1) + 4) *
            (2 ^ (4 * (k ^ 2 + 1) + 4) * R ^ (4 * (k ^ 2 + 1) + 4)) :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  have hsT : R ^ (k ^ 2 + 1) - 1 + 1 = R ^ (k ^ 2 + 1) := by omega
  have hw2 : 18 * ((1 + k * (4 * R) ^ k) ^ k * (R ^ (k ^ 2 + 1) - 1 + 1)) ≤
      R ^ (2 * (k ^ 2 + 1)) := by
    rw [hsT]
    have hsplit : R ^ (2 * (k ^ 2 + 1)) = R * R ^ (k * k + (k ^ 2 + 1)) := by
      rw [← pow_succ']; congr 1; ring
    rw [hsplit]
    calc 18 * ((1 + k * (4 * R) ^ k) ^ k * R ^ (k ^ 2 + 1))
        ≤ 18 * (sbiLiftConst k * R ^ (k * k) * R ^ (k ^ 2 + 1)) :=
          Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right _ hA)
      _ = (18 * sbiLiftConst k) * R ^ (k * k + (k ^ 2 + 1)) := by rw [pow_add]; ring
      _ ≤ R * R ^ (k * k + (k ^ 2 + 1)) := Nat.mul_le_mul_right _ (by omega)
  have h := sbi_resK_lifted_ord_lb_general k (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4) R
    (R ^ (k ^ 2 + 1) - 1) hR1 (by omega) (by omega) hbad (by omega) hw2 π
  have hs : R ^ (k ^ 2 + 1) - 1 - 1 = R ^ (k ^ 2 + 1) - 2 := by omega
  rwa [hs] at h

/-- **Square-root form.** With `n = R ^ (2 * (k ^ 2 + 1))`, every `Res(k)` refutation of
`e3OrdXorCNF n (4 * (k ^ 2 + 1) + 4)` has symbol size greater than `2 ^ (√n - 2)`. -/
theorem sbi_resK_lifted_ord_exp_lb_sqrt (k R : Nat)
    (hR : 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R)
    (π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4))) :
    2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize := by
  have hsq : Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) = R ^ (k ^ 2 + 1) := by
    rw [show 2 * (k ^ 2 + 1) = (k ^ 2 + 1) * 2 by ring, pow_mul, Nat.sqrt_eq']
  rw [hsq]
  exact sbi_resK_lifted_ord_exp_lb k R hR π

/-- **The restrictions are small.** In the space used for `sbi_resK_lifted_ord_exp_lb`
(`W = 4 * R` codes, `b = 1`), each variable stays free for exactly a `(4 * R - 2) / (4 * R)`
fraction of the restrictions, i.e. it is fixed with probability only `1 / (2 * R)`. -/
theorem sbi_lifted_restriction_is_small {N R : Nat} (hR : 1 ≤ R) (v : Fin N) :
    cnt (fun f : Fin N → Fin (4 * R) => bernoulliRes N (4 * R) 1 f v = none) * (4 * R) =
      (4 * R - 2) * (4 * R) ^ N := by
  have h := bernoulli_card_free (n := N) (W := 4 * R) (b := 1) (by omega) v
  rwa [Nat.mul_one] at h

/-! ## Section 6: Separation and the Small-Versus-Dense Parameter Regime -/

private theorem lin_sq_le_two_pow (m : Nat) (hm : 6 ≤ m) : m + m * m + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [pow_succ]
      nlinarith

/-- For all `C`, `D`, and `R₀` there is `R ≥ R₀` with `C * R ^ D ≤ 2 ^ (R - 2)`. -/
theorem exists_poly_le_two_pow_sub (C D R₀ : Nat) : ∃ R, R₀ ≤ R ∧ C * R ^ D ≤ 2 ^ (R - 2) := by
  have hm := lin_sq_le_two_pow (C + D + R₀ + 6) (by omega)
  refine ⟨2 ^ (C + D + R₀ + 6), le_trans (by omega) Nat.lt_two_pow_self.le, ?_⟩
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hmD : (C + D + R₀ + 6) * D ≤ (C + D + R₀ + 6) * (C + D + R₀ + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  calc C * (2 ^ (C + D + R₀ + 6)) ^ D
      ≤ 2 ^ C * 2 ^ ((C + D + R₀ + 6) * D) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ hC
    _ = 2 ^ (C + (C + D + R₀ + 6) * D) := (pow_add 2 C _).symm
    _ ≤ 2 ^ (2 ^ (C + D + R₀ + 6) - 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- The polynomial size constant for simulating the `Res(K + 1)` refutations of
`e3OrdXorCNF n K`. -/
def liftedSimConst (K : Nat) : Nat :=
  resKSuccRefutConst K + 8 * (K + 1) * (2 ^ (K + 1)) ^ 3 + 2 * (K + 1) + 2

/-- A polynomial bound on the size parameter of a simulation of the `Res(K + 1)` refutations of
`e3OrdXorCNF n K`. -/
theorem lifted_sim_size_le (K n c deg S : Nat) (π' : ResKProof (K + 1) (e3OrdXorCNF n K))
    (hπ' : π'.symbolSize ≤ resKSuccRefutConst K * (n + 2) ^ 5)
    (hS : S ≤ c * (π'.symbolSize + cnfSize (e3OrdXorCNF n K) + ordVarCount n * (K + 1) + 2) ^ deg) :
    S ≤ c * (liftedSimConst K * (n + 2) ^ 5) ^ deg := by
  have hpos5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hcnf : cnfSize (e3OrdXorCNF n K) ≤ 8 * (K + 1) * (2 ^ (K + 1)) ^ 3 * (n + 2) ^ 5 :=
    le_trans (cnfSize_e3OrdXorCNF_le n K)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hvar : ordVarCount n * (K + 1) ≤ 2 * (K + 1) * (n + 2) ^ 5 := by
    have h1 : ordVarCount n ≤ 2 * (n + 2) ^ 2 := by unfold ordVarCount; nlinarith
    have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    calc ordVarCount n * (K + 1) ≤ (2 * (n + 2) ^ 2) * (K + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ (2 * (n + 2) ^ 5) * (K + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = 2 * (K + 1) * (n + 2) ^ 5 := by ring
  have hsum : π'.symbolSize + cnfSize (e3OrdXorCNF n K) + ordVarCount n * (K + 1) + 2 ≤
      liftedSimConst K * (n + 2) ^ 5 := by
    unfold liftedSimConst
    have : 2 ≤ 2 * (n + 2) ^ 5 := by omega
    calc π'.symbolSize + cnfSize (e3OrdXorCNF n K) + ordVarCount n * (K + 1) + 2
        ≤ resKSuccRefutConst K * (n + 2) ^ 5 + 8 * (K + 1) * (2 ^ (K + 1)) ^ 3 * (n + 2) ^ 5 +
            2 * (K + 1) * (n + 2) ^ 5 + 2 * (n + 2) ^ 5 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hπ' hcnf) hvar) this
      _ = (resKSuccRefutConst K + 8 * (K + 1) * (2 ^ (K + 1)) ^ 3 + 2 * (K + 1) + 2) *
            (n + 2) ^ 5 := by ring
  exact le_trans hS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _))

/-- **Small-restriction separation `Res(k) ⊊_p Res(4 * k ^ 2 + 9)`.** `Res(k)` does not
polynomially simulate `Res(4 * (k ^ 2 + 1) + 5)`: the lifted ordering principles
`e3OrdXorCNF n (4 * (k ^ 2 + 1) + 4)` have polynomial-size `Res(4 * (k ^ 2 + 1) + 5)` refutations
(`e3OrdXorCNF_resKSucc_poly_refutation`), but by `sbi_resK_lifted_ord_exp_lb` every `Res(k)`
refutation has size `2 ^ (√n - 2)`. -/
theorem sbi_resK_not_p_simulates (k : Nat) :
    ¬ PSimulates (resKSystem k) (resKSystem (4 * (k ^ 2 + 1) + 5)) := by
  rintro ⟨c, deg, hsim⟩
  obtain ⟨R, hR, hpoly⟩ := exists_poly_le_two_pow_sub
    (c * (liftedSimConst (4 * (k ^ 2 + 1) + 4) * 3 ^ 5) ^ deg)
    (10 * (k ^ 2 + 1) * deg) (18 * (sbiLiftConst k + 4 * k ^ 2 + 10))
  have hR1 : 1 ≤ R := by omega
  have hRn : R ≤ R ^ (2 * (k ^ 2 + 1)) := Nat.le_self_pow (by omega) R
  have hRT : R ≤ R ^ (k ^ 2 + 1) := Nat.le_self_pow (by omega) R
  have hn1 : 1 ≤ R ^ (2 * (k ^ 2 + 1)) := le_trans hR1 hRn
  obtain ⟨π', hπ'⟩ := e3OrdXorCNF_resKSucc_poly_refutation (R ^ (2 * (k ^ 2 + 1)))
    (4 * (k ^ 2 + 1) + 4) hn1
  obtain ⟨π, hπ⟩ := hsim π'
  dsimp only [resKSystem] at hπ
  have hlb := sbi_resK_lifted_ord_exp_lb k R hR π
  have hub := lifted_sim_size_le (4 * (k ^ 2 + 1) + 4) (R ^ (2 * (k ^ 2 + 1))) c deg
    π.symbolSize π' hπ' hπ
  have h5 : (R ^ (2 * (k ^ 2 + 1)) + 2) ^ 5 ≤ 3 ^ 5 * R ^ (10 * (k ^ 2 + 1)) := by
    calc (R ^ (2 * (k ^ 2 + 1)) + 2) ^ 5 ≤ (3 * R ^ (2 * (k ^ 2 + 1))) ^ 5 :=
          Nat.pow_le_pow_left (by omega) 5
      _ = 3 ^ 5 * R ^ (10 * (k ^ 2 + 1)) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hub2 : π.symbolSize ≤
      c * (liftedSimConst (4 * (k ^ 2 + 1) + 4) * 3 ^ 5) ^ deg * R ^ (10 * (k ^ 2 + 1) * deg) := by
    calc π.symbolSize
        ≤ c * (liftedSimConst (4 * (k ^ 2 + 1) + 4) * (R ^ (2 * (k ^ 2 + 1)) + 2) ^ 5) ^ deg := hub
      _ ≤ c * (liftedSimConst (4 * (k ^ 2 + 1) + 4) * (3 ^ 5 * R ^ (10 * (k ^ 2 + 1)))) ^ deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h5) _)
      _ = c * (liftedSimConst (4 * (k ^ 2 + 1) + 4) * 3 ^ 5) ^ deg *
            R ^ (10 * (k ^ 2 + 1) * deg) := by
          rw [pow_mul R, ← mul_assoc, mul_pow (liftedSimConst _ * 3 ^ 5)]
          ring
  have hmono : 2 ^ (R - 2) ≤ 2 ^ (R ^ (k ^ 2 + 1) - 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The codes leaving a variable free are exactly those from `2 * b` to `W - 1`. -/
theorem bernDecode_eq_none_iff {b W : Nat} (hb : 2 * b ≤ W) (c : Fin W) :
    bernDecode b c = none ↔ 2 * b ≤ c.val ∧ c.val < 2 * b + (W - 2 * b) := by
  unfold bernDecode
  have := c.isLt
  by_cases h1 : c.val < b <;> by_cases h2 : c.val < 2 * b <;> simp [h1, h2] <;> omega

/-- The number of independent small restrictions leaving every variable of `S` free is exactly
`(W - 2 * b) ^ |S| * W ^ (n - |S|)`. -/
theorem bernoulli_card_allFree {n W b : Nat} (hb : 2 * b ≤ W) (S : Finset (Fin n)) :
    cnt (fun f : Fin n → Fin W => ∀ v ∈ S, bernoulliRes n W b f v = none) =
      (W - 2 * b) ^ S.card * W ^ (n - S.card) := by
  let A : Fin n → Finset (Fin W) := fun v =>
    if v ∈ S then Finset.univ.filter (fun c : Fin W => bernDecode b c = none) else Finset.univ
  have h1 : (fun f : Fin n → Fin W => ∀ v ∈ S, bernoulliRes n W b f v = none) =
      fun f => ∀ v, f v ∈ A v := by
    funext f
    apply propext
    constructor
    · intro h v
      by_cases hv : v ∈ S
      · simp only [A, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h v hv
      · simp [A, hv]
    · intro h v hv
      have := h v
      simp only [A, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  rw [h1, cnt_box]
  have h2 : ∀ v, (A v).card = if v ∈ S then W - 2 * b else W := by
    intro v
    by_cases hv : v ∈ S
    · simp only [A, hv, ↓reduceIte]
      rw [Finset.filter_congr fun c _ => bernDecode_eq_none_iff hb c]
      exact card_codes_range (2 * b) (W - 2 * b) (by omega)
    · simp [A, hv]
  rw [Finset.prod_congr rfl fun v _ => h2 v]
  exact prod_ite_mem_const S (W - 2 * b) W

/-- A duplicate-free list of length at least two has two distinct members. -/
theorem exists_two_of_length {α : Type} {L : List α} (hnd : L.Nodup) (h : 2 ≤ L.length) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  match L, hnd, h with
  | a :: b :: _, hnd, _ =>
      refine ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, fun hab => ?_⟩
      subst hab
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self

/-- **Dense restrictions destroy the blocks.** Contrast with the small restrictions above: in the
dense space where each variable stays free with probability only `1 / W` (`W = 2 * b + 1`, the
regime of Håstad-style restrictions with `p = 1 / W`), a fixed block of `K + 1` lifted variables
keeps at least two free variables for at most a `(K + 1) ^ 2 / W ^ 2` fraction of the
restrictions. So for `W ≫ K` almost every block collapses to at most one free variable, and the
projection onto the base formula used in `restricted_lifted_width_lb` is unavailable; the small
restrictions of `sbi_resK_lifted_ord_exp_lb` keep every block intact with high probability. -/
theorem dense_restriction_spoils_blocks {M K b : Nat} (u : Fin M) :
    cnt (fun f : Fin (M * (K + 1)) → Fin (2 * b + 1) =>
        2 ≤ (freeCoords (bernoulliRes (M * (K + 1)) (2 * b + 1) b f) u).length) *
        (2 * b + 1) ^ 2 ≤ (K + 1) ^ 2 * (2 * b + 1) ^ (M * (K + 1)) := by
  set N := M * (K + 1) with hN
  set W := 2 * b + 1 with hW
  let E : Fin (K + 1) → Fin (K + 1) → (Fin N → Fin W) → Prop := fun j j' f =>
    j ≠ j' ∧ ∀ v ∈ ({blockVar M K u j, blockVar M K u j'} : Finset (Fin N)),
      bernoulliRes N W b f v = none
  have himp : ∀ f : Fin N → Fin W, 2 ≤ (freeCoords (bernoulliRes N W b f) u).length →
      ∃ j ∈ List.finRange (K + 1), ∃ j' ∈ List.finRange (K + 1), E j j' f := by
    intro f hlen
    obtain ⟨j₀, hj₀, j₁, hj₁, hne⟩ := exists_two_of_length (nodup_freeCoords _ u) hlen
    refine ⟨j₀, List.mem_finRange _, j₁, List.mem_finRange _, hne, fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_freeCoords.mp hj₀
    · exact mem_freeCoords.mp hj₁
  have hNK : 2 ≤ N ∨ K = 0 := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact Or.inr hK
    · left
      have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
      rw [hN]; nlinarith
  rcases hNK with hN2 | hK0
  · have hE : ∀ j j', cnt (E j j') ≤ W ^ (N - 2) := by
      intro j j'
      by_cases hjj : j = j'
      · have : cnt (E j j') ≤ cnt (fun _ : Fin N → Fin W => False) :=
          cnt_mono fun f hf => hf.1 hjj
        rw [cnt_false] at this
        omega
      · have hcard : ({blockVar M K u j, blockVar M K u j'} : Finset (Fin N)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            exact fun h => hjj (blockVar_inj M K u h)), Finset.card_singleton]
        calc cnt (E j j')
            ≤ cnt (fun f : Fin N → Fin W => ∀ v ∈ ({blockVar M K u j, blockVar M K u j'} :
                Finset (Fin N)), bernoulliRes N W b f v = none) := cnt_mono fun f hf => hf.2
          _ = (W - 2 * b) ^ 2 * W ^ (N - 2) := by
              rw [bernoulli_card_allFree (by omega), hcard]
          _ = W ^ (N - 2) := by rw [hW]; simp
    have hsum : cnt (fun f : Fin N → Fin W => 2 ≤ (freeCoords (bernoulliRes N W b f) u).length) ≤
        (K + 1) * ((K + 1) * W ^ (N - 2)) := by
      calc cnt (fun f : Fin N → Fin W => 2 ≤ (freeCoords (bernoulliRes N W b f) u).length)
          ≤ cnt (fun f => ∃ j ∈ List.finRange (K + 1), ∃ j' ∈ List.finRange (K + 1), E j j' f) :=
            cnt_mono himp
        _ ≤ ((List.finRange (K + 1)).map fun j =>
              cnt (fun f => ∃ j' ∈ List.finRange (K + 1), E j j' f)).sum :=
            cnt_exists_le_sum (fun j f => ∃ j' ∈ List.finRange (K + 1), E j j' f) _
        _ ≤ (List.finRange (K + 1)).length * ((K + 1) * W ^ (N - 2)) := by
            refine sum_map_le_const _ _ _ fun j _ => ?_
            calc cnt (fun f => ∃ j' ∈ List.finRange (K + 1), E j j' f)
                ≤ ((List.finRange (K + 1)).map fun j' => cnt (E j j')).sum :=
                  cnt_exists_le_sum (fun j' f => E j j' f) _
              _ ≤ (List.finRange (K + 1)).length * W ^ (N - 2) :=
                  sum_map_le_const _ _ _ fun j' _ => hE j j'
              _ = (K + 1) * W ^ (N - 2) := by rw [List.length_finRange]
        _ = (K + 1) * ((K + 1) * W ^ (N - 2)) := by rw [List.length_finRange]
    have hWN : W ^ N = W ^ (N - 2) * W ^ 2 := by rw [← pow_add]; congr 1; omega
    calc cnt (fun f : Fin N → Fin W => 2 ≤ (freeCoords (bernoulliRes N W b f) u).length) * W ^ 2
        ≤ (K + 1) * ((K + 1) * W ^ (N - 2)) * W ^ 2 := Nat.mul_le_mul_right _ hsum
      _ = (K + 1) ^ 2 * W ^ N := by rw [hWN]; ring
  · have hzero : cnt (fun f : Fin N → Fin W =>
        2 ≤ (freeCoords (bernoulliRes N W b f) u).length) = 0 := by
      have : cnt (fun f : Fin N → Fin W => 2 ≤ (freeCoords (bernoulliRes N W b f) u).length) ≤
          cnt (fun _ : Fin N → Fin W => False) := by
        refine cnt_mono fun f hf => ?_
        have hle : (freeCoords (bernoulliRes N W b f) u).length ≤ K + 1 := by
          unfold freeCoords
          exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        omega
      rw [cnt_false] at this
      omega
    rw [hzero, Nat.zero_mul]
    exact Nat.zero_le _

/-! ## Section 7: XOR-Lifted Tseitin Formulas on Explicit Expanders -/

/-- Every clause of the parity CNF `parityClausesAux vs target` has at most `|vs|` literals. -/
theorem parityClausesAux_length_le' {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool), ∀ c ∈ parityClausesAux vs target, c.length ≤ vs.length
  | [], target, c, hc => by
      cases target
      · simp [parityClausesAux] at hc
      · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
        subst hc
        simp
  | v :: vs, target, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have := parityClausesAux_length_le' vs (!target) c₀ hc₀
        simp only [List.length_cons]
        omega
      · have := parityClausesAux_length_le' vs target c₀ hc₀
        simp only [List.length_cons]
        omega

/-- In a Tseitin CNF of maximum degree `D`, every clause has at most `D` literals. -/
theorem tseitinCNF_clause_length_le (G : TseitinGraph) (charge : Fin G.numV → Bool) (D : Nat)
    (hdeg : PNP.GraphBranchWidthAndTreeWidthCore.TseitinHasMaxDeg G D) :
    ∀ C ∈ tseitinCNF G charge, C.length ≤ D := by
  intro C hC
  rw [tseitinCNF, List.mem_flatMap] at hC
  obtain ⟨v, _, hCv⟩ := hC
  exact le_trans (parityClausesAux_length_le' _ _ C hCv) (hdeg v)

/-- The explicit Margulis–Gabber–Galil expander on `m` vertices, viewed as a Tseitin graph. -/
def mgtTseitinGraph (m : Nat) : TseitinGraph :=
  PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
    (PNP.GraphOrderingPrincipleCore.explicitMGTGraph m)

private theorem tseitin_param_w1 (k A : Nat) :
    (22 * (2 * (k ^ 2 + 1) + 8 + 1) + 1) * 93 ≤ 13000 * (A + k ^ 2 + 6) := by
  generalize k ^ 2 = q
  omega

private theorem forty_four_mul_lt_two_pow (K : Nat) (hK : 10 ≤ K) : 44 * (K + 1) < 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K hK ih =>
      have h8 : 44 ≤ 2 ^ K :=
        le_trans (by decide : 44 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hK)
      rw [pow_succ]
      omega

/-- **Unconditional exponential `Res(k)` lower bound on XOR-lifted Tseitin formulas over explicit
expanders, via small restrictions.** For every `k`, every `R ≥ 13000 * (sbiLiftConst k + k ^ 2 + 6)`,
and every odd charge on the explicit Margulis–Gabber–Galil expander `G` with
`m = R ^ (2 * (k ^ 2 + 1))` vertices (degree at most `22`, at most `22 * m` edges), every `Res(k)`
refutation of the XOR lift `liftXorCNF (tseitinCNF G charge) (2 * (k ^ 2 + 1) + 8)` has symbol size
greater than `2 ^ (R ^ (k ^ 2 + 1) - 2) = 2 ^ (√m - 2)`. The formula has at most
`22 * m * (2 * k ^ 2 + 11)` variables, so the bound is `2 ^ Ω(√N)` in the number `N` of variables
for each fixed `k`.

The proof combines `sbi_resK_liftXor_lb` with the width lower bound `m / 93` of
`explicit_mgt_tseitin_dagRes_exp_lb`; the restrictions fix each variable with probability
`1 / (2 * R)` only. -/
theorem sbi_resK_tseitin_exp_lb (k R : Nat) (hR : 13000 * (sbiLiftConst k + k ^ 2 + 6) ≤ R)
    (charge : Fin (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numV → Bool)
    (hodd : totalCharge (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge = true)
    (π : ResKProof k (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge)
      (2 * (k ^ 2 + 1) + 8))) :
    2 ^ (R ^ (k ^ 2 + 1) - 2) < π.symbolSize := by
  have hR1 : 1 ≤ R := by omega
  have hRT : R ≤ R ^ (k ^ 2 + 1) := Nat.le_self_pow (by omega) R
  have hRn : R ≤ R ^ (2 * (k ^ 2 + 1)) := Nat.le_self_pow (by omega) R
  have hm64 : 64 ≤ R ^ (2 * (k ^ 2 + 1)) := by omega
  have hexp := PNP.AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb
    (R ^ (2 * (k ^ 2 + 1))) hm64 charge hodd
  dsimp only at hexp
  obtain ⟨hdeg, hnumE, -, -, hwid⟩ := hexp
  have hA := height_factor_le k R hR1
  have h44 := forty_four_mul_lt_two_pow (2 * (k ^ 2 + 1) + 8) (by omega)
  have hRK : R ^ (2 * (k ^ 2 + 1)) ≤ R ^ (2 * (k ^ 2 + 1) + 8) :=
    Nat.pow_le_pow_right hR1 (by omega)
  have hKpos : 0 < R ^ (2 * (k ^ 2 + 1)) := Nat.pow_pos hR1
  have hbad : 2 * ((mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numE * (2 * (k ^ 2 + 1) + 8 + 1)) *
      2 ^ (2 * (k ^ 2 + 1) + 8) < (4 * R) ^ (2 * (k ^ 2 + 1) + 8) := by
    have h4 : (4 * R) ^ (2 * (k ^ 2 + 1) + 8) =
        2 ^ (2 * (k ^ 2 + 1) + 8) * (2 ^ (2 * (k ^ 2 + 1) + 8) * R ^ (2 * (k ^ 2 + 1) + 8)) := by
      rw [show (4 : Nat) * R = 2 * 2 * R by ring, mul_pow, mul_pow]; ring
    rw [h4]
    have hlt : 2 * ((mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numE * (2 * (k ^ 2 + 1) + 8 + 1)) <
        2 ^ (2 * (k ^ 2 + 1) + 8) * R ^ (2 * (k ^ 2 + 1) + 8) := by
      calc 2 * ((mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numE * (2 * (k ^ 2 + 1) + 8 + 1))
          ≤ 2 * (22 * R ^ (2 * (k ^ 2 + 1)) * (2 * (k ^ 2 + 1) + 8 + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnumE)
        _ = 44 * (2 * (k ^ 2 + 1) + 8 + 1) * R ^ (2 * (k ^ 2 + 1)) := by ring
        _ < 2 ^ (2 * (k ^ 2 + 1) + 8) * R ^ (2 * (k ^ 2 + 1)) :=
            Nat.mul_lt_mul_of_pos_right h44 hKpos
        _ ≤ 2 ^ (2 * (k ^ 2 + 1) + 8) * R ^ (2 * (k ^ 2 + 1) + 8) := Nat.mul_le_mul_left _ hRK
    calc 2 * ((mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numE * (2 * (k ^ 2 + 1) + 8 + 1)) *
          2 ^ (2 * (k ^ 2 + 1) + 8)
        = 2 ^ (2 * (k ^ 2 + 1) + 8) *
            (2 * ((mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numE * (2 * (k ^ 2 + 1) + 8 + 1))) := by
          ring
      _ < 2 ^ (2 * (k ^ 2 + 1) + 8) *
            (2 ^ (2 * (k ^ 2 + 1) + 8) * R ^ (2 * (k ^ 2 + 1) + 8)) :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  have hsT : R ^ (k ^ 2 + 1) - 1 + 1 = R ^ (k ^ 2 + 1) := by omega
  clear hnumE
  have hw1 : 22 * (2 * (k ^ 2 + 1) + 8 + 1) < R ^ (2 * (k ^ 2 + 1)) / 93 := by
    have h1 := tseitin_param_w1 k (sbiLiftConst k)
    have h2 : (22 * (2 * (k ^ 2 + 1) + 8 + 1) + 1) * 93 ≤ R ^ (2 * (k ^ 2 + 1)) :=
      le_trans h1 (le_trans hR hRn)
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 93)).mpr h2
  have hw2 : 3 * ((1 + k * (4 * R) ^ k) ^ k * (R ^ (k ^ 2 + 1) - 1 + 1)) ≤
      R ^ (2 * (k ^ 2 + 1)) / 93 := by
    rw [hsT]
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 93)).mpr ?_
    have hsplit : R ^ (2 * (k ^ 2 + 1)) = R * R ^ (k * k + (k ^ 2 + 1)) := by
      rw [← pow_succ']; congr 1; ring
    rw [hsplit]
    calc 3 * ((1 + k * (4 * R) ^ k) ^ k * R ^ (k ^ 2 + 1)) * 93
        ≤ 3 * (sbiLiftConst k * R ^ (k * k) * R ^ (k ^ 2 + 1)) * 93 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hA))
      _ = (279 * sbiLiftConst k) * R ^ (k * k + (k ^ 2 + 1)) := by rw [pow_add]; ring
      _ ≤ R * R ^ (k * k + (k ^ 2 + 1)) := Nat.mul_le_mul_right _ (by omega)
  have h := sbi_resK_liftXor_lb k (2 * (k ^ 2 + 1) + 8) R (R ^ (k ^ 2 + 1) - 1) 22
    (R ^ (2 * (k ^ 2 + 1)) / 93) (tseitinCNF (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge)
    hR1 (by omega) (tseitinCNF_clause_length_le _ charge 22 hdeg) (fun δ => (hwid δ).1) hbad hw1
    hw2 π
  have hs : R ^ (k ^ 2 + 1) - 1 - 1 = R ^ (k ^ 2 + 1) - 2 := by omega
  rwa [hs] at h

/-- **Square-root form for Tseitin.** With `m = R ^ (2 * (k ^ 2 + 1))` expander vertices, every
`Res(k)` refutation of the XOR-lifted Tseitin formula has symbol size greater than
`2 ^ (√m - 2)`. -/
theorem sbi_resK_tseitin_exp_lb_sqrt (k R : Nat) (hR : 13000 * (sbiLiftConst k + k ^ 2 + 6) ≤ R)
    (charge : Fin (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numV → Bool)
    (hodd : totalCharge (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge = true)
    (π : ResKProof k (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge)
      (2 * (k ^ 2 + 1) + 8))) :
    2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize := by
  have hsq : Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) = R ^ (k ^ 2 + 1) := by
    rw [show 2 * (k ^ 2 + 1) = (k ^ 2 + 1) * 2 by ring, pow_mul, Nat.sqrt_eq']
  rw [hsq]
  exact sbi_resK_tseitin_exp_lb k R hR charge hodd π

end PNP.SBIKDNFResolutionLowerBounds
