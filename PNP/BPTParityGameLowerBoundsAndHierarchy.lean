/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BPTParityGameUpperBounds
import PNP.SkelleyThapenGIHierarchyBounds

/-!
# Tree-Resolution Lower Bounds for Parity-Game Principles & the Priority Hierarchy Bridge

This module proves lower bounds for the parity-game principles of
`PNP.ParityGamePropositionalCore`, complementing the upper bounds of
`PNP.BPTParityGameUpperBounds`, in the setting of Arnold Beckmann, Pavel Pudlák, and Neil
Thapen (*Parity games and propositional proofs*, ACM Trans. Comput. Logic 15(2), Article 17, 2014).

1. **Section 1 — Substitution transfer for tree-like resolution:** if every clause of `F`, once
   its literals are interpreted through a substitution `τ`, can only be falsified by a partial
   assignment that already falsifies a clause of `H` (`SubstReduces F H τ`), then every DPLL
   refutation of `F` converts into a DPLL refutation of `H` with no more leaves
   (`dpllSubst_valid`, `dpllSubst_leaves_le`), hence `treeRes_subst_transfer`.
2. **Section 2 — Exponential tree-resolution lower bound (`hubPG_treeRes_exp_lb`):** the
   `2`-priority hub formulas `pgDisjointCNF (hubGame n) (hubV n)` reduce in this sense to the
   Least Number Principle `lnpCNF (n + 1)`, so every tree-like refutation has at least `2 ^ n`
   leaves, exponential in the number `n + 2` of vertices. With the `O(n^4)` DAG refutations of
   `hubPG_dagRes_poly_ub` this separates tree-like from DAG-like resolution on a single explicit
   family of parity games (`hubPG_treeRes_vs_dagRes_separation`).
3. **Section 3 — Priority lifting and the hierarchy bridge:** raising every priority of a game by
   two keeps the winner (`liftPrio2`, `evenWinsFrom_liftPrio2_iff`), so `k`-priority games are
   `(k + 2)`-priority games, and `bpt_priority_hierarchy_bridge` assembles the `GI_1` embedding
   into `2`-priority games, the tree/DAG separation at two priorities, and the black-box
   game-induction hierarchy `GI_k^O ⊊ GI_{k+1}^O` of Skelley and Thapen.

## Scope

The exponential lower bound is proved for tree-like resolution on the explicit hub family; no
lower bound for DAG-like resolution or stronger systems is claimed. The hierarchy bridge places
the parity-game principle at the `GI_1` (`PLS`) level and lifts priorities semantically; an exact
correspondence between `k` priorities and level `k` of the `GI_k` hierarchy is not claimed.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.BPTParityGameLowerBoundsAndHierarchy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.ParityGamePropositionalCore
open PNP.BPTParityGameUpperBounds
open PNP.LeastNumberPrincipleSeparations (lnpCNF lnpVar lnpIrreflClause lnpTransClause lnpNoMinClause
  lnpIrreflClause_mem_lnpCNF lnpTransClause_mem_lnpCNF lnpNoMinClause_mem_lnpCNF
  lnpCNF_exp_treeRes_lower_bound)

/-! ## Section 1: Substitution Transfer for Tree-Like Resolution -/

/-- Value of a source variable under a substitution and a partial target assignment. -/
def substValPA {m n : Nat} (τ : Subst m n) (ρ : PartialAssign n) (x : Fin m) : Option Bool :=
  match τ x with
  | .fixed b => some b
  | .atom l => (ρ l.var).map (fun v => v == l.sign)

/-- Invariant linking a source partial assignment with a target partial assignment. -/
def SubstInv {m n : Nat} (τ : Subst m n) (ρF : PartialAssign m) (ρH : PartialAssign n) : Prop :=
  ∀ x b, ρF x = some b → substValPA τ ρH x = some b

/-- A source literal is false under `τ` and the target partial assignment `ρ`. -/
def LitFalseUnder {m n : Nat} (τ : Subst m n) (ρ : PartialAssign n) (l : Lit m) : Prop :=
  substValPA τ ρ l.var = some (!l.sign)

/-- **Reduction condition:** whenever a target partial assignment makes every literal of a clause
of `F` false through `τ`, it already falsifies a clause of `H`. -/
def SubstReduces {m n : Nat} (F : CNF m) (H : CNF n) (τ : Subst m n) : Prop :=
  ∀ C ∈ F, ∀ ρ : PartialAssign n, (∀ l ∈ C, LitFalseUnder τ ρ l) → CNF.hasFalsifiedClause ρ H = true

/-- First clause of `H` falsified by `ρ` (default `[]`). -/
def pickFalsified {n : Nat} (H : CNF n) (ρ : PartialAssign n) : Clause n :=
  (H.find? (fun D => D.falsifiedBy ρ)).getD []

/-- Translation of a DPLL tree over the source variables into one over the target variables:
branches on constant variables or already-assigned target variables follow the forced child, and
other branches query the target variable. -/
def dpllSubst {m n : Nat} (τ : Subst m n) (H : CNF n) : DPLLTree m → PartialAssign n → DPLLTree n
  | .falsified _, ρ => .falsified (pickFalsified H ρ)
  | .branch x d0 d1, ρ =>
      match τ x with
      | .fixed b => if b then dpllSubst τ H d1 ρ else dpllSubst τ H d0 ρ
      | .atom l =>
          match ρ l.var with
          | some v => if (v == l.sign) then dpllSubst τ H d1 ρ else dpllSubst τ H d0 ρ
          | none =>
              match l.sign with
              | true => .branch l.var (dpllSubst τ H d0 (assignSet ρ l.var false))
                  (dpllSubst τ H d1 (assignSet ρ l.var true))
              | false => .branch l.var (dpllSubst τ H d1 (assignSet ρ l.var false))
                  (dpllSubst τ H d0 (assignSet ρ l.var true))

/-- The translation never increases the number of leaves. -/
theorem dpllSubst_leaves_le {m n : Nat} (τ : Subst m n) (H : CNF n) :
    ∀ (d : DPLLTree m) (ρ : PartialAssign n), (dpllSubst τ H d ρ).leaves ≤ d.leaves
  | .falsified _, _ => Nat.le_refl _
  | .branch x d0 d1, ρ => by
      have h0 := dpllSubst_leaves_le τ H d0
      have h1 := dpllSubst_leaves_le τ H d1
      simp only [dpllSubst, DPLLTree.leaves]
      split
      next b _ =>
        split
        next => exact Nat.le_trans (h1 ρ) (Nat.le_add_left _ _)
        next => exact Nat.le_trans (h0 ρ) (Nat.le_add_right _ _)
      next l _ =>
        split
        next v _ =>
          split
          next => exact Nat.le_trans (h1 ρ) (Nat.le_add_left _ _)
          next => exact Nat.le_trans (h0 ρ) (Nat.le_add_right _ _)
        next _ =>
          split
          next _ =>
            simp only [DPLLTree.leaves]
            have := h0 (assignSet ρ l.var false); have := h1 (assignSet ρ l.var true); omega
          next _ =>
            simp only [DPLLTree.leaves]
            have := h1 (assignSet ρ l.var false); have := h0 (assignSet ρ l.var true); omega

/-- Extending the target assignment at an unassigned variable preserves known source values. -/
theorem substValPA_extend {m n : Nat} {τ : Subst m n} {ρ : PartialAssign n} {y : Fin n}
    (hy : ρ y = none) (c : Bool) {x : Fin m} {b : Bool} (h : substValPA τ ρ x = some b) :
    substValPA τ (assignSet ρ y c) x = some b := by
  cases hx : τ x with
  | fixed b' => simp only [substValPA, hx] at h ⊢; exact h
  | atom l =>
      simp only [substValPA, hx] at h ⊢
      by_cases hly : l.var = y
      · rw [hly, hy] at h; cases h
      · rw [assignSet_ne ρ hly]; exact h

/-- Updating the source assignment at a fresh variable keeps the invariant if the new value is
the source value read through `τ`. -/
theorem substInv_set {m n : Nat} {τ : Subst m n} {ρF : PartialAssign m} {ρH : PartialAssign n}
    (hinv : SubstInv τ ρF ρH) (x : Fin m) (b : Bool) (hx : substValPA τ ρH x = some b) :
    SubstInv τ (assignSet ρF x b) ρH := by
  intro x' b' h'
  by_cases hxx : x' = x
  · rw [hxx, assignSet_self] at h'; rw [hxx]; rw [hx]; exact h'
  · rw [assignSet_ne ρF hxx] at h'; exact hinv x' b' h'

/-- **Validity of the translation (`dpllSubst_valid`).** -/
theorem dpllSubst_valid {m n : Nat} {F : CNF m} {H : CNF n} {τ : Subst m n}
    (hred : SubstReduces F H τ) :
    ∀ (d : DPLLTree m) (ρF : PartialAssign m) (ρH : PartialAssign n),
      d.isValid F ρF = true → SubstInv τ ρF ρH → (dpllSubst τ H d ρH).isValid H ρH = true
  | .falsified c, ρF, ρH, hv, hinv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hc, hfal⟩ := hv
      have hall : ∀ l ∈ c, LitFalseUnder τ ρH l := fun l hl =>
        hinv l.var _ ((Clause.falsifiedBy_iff ρF c).mp hfal l hl)
      have hH := hred c hc ρH hall
      simp only [CNF.hasFalsifiedClause, List.any_eq_true] at hH
      cases hf : H.find? (fun D => D.falsifiedBy ρH) with
      | none =>
          obtain ⟨D, hD, hDf⟩ := hH
          exact absurd hDf (by simpa using List.find?_eq_none.mp hf D hD)
      | some D =>
          simp only [dpllSubst, pickFalsified, hf, Option.getD_some, DPLLTree.isValid,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  | .branch x d0 d1, ρF, ρH, hv, hinv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨hnone, hv0⟩, hv1⟩ := hv
      have ih0 := dpllSubst_valid hred d0 (assignSet ρF x false)
      have ih1 := dpllSubst_valid hred d1 (assignSet ρF x true)
      simp only [dpllSubst]
      split
      next b htx =>
        have hval : substValPA τ ρH x = some b := by simp only [substValPA, htx]
        split
        next hb =>
          rw [hb] at hval
          exact ih1 ρH hv1 (substInv_set hinv x true hval)
        next hb =>
          have hb' : b = false := by
            cases b
            · rfl
            · exact absurd rfl hb
          rw [hb'] at hval
          exact ih0 ρH hv0 (substInv_set hinv x false hval)
      next l htx =>
        split
        next v hρl =>
          have hval : substValPA τ ρH x = some (v == l.sign) := by
            simp only [substValPA, htx, hρl, Option.map_some]
          split
          next hvs =>
            rw [hvs] at hval
            exact ih1 ρH hv1 (substInv_set hinv x true hval)
          next hvs =>
            have hvs' : (v == l.sign) = false := by
              cases h : (v == l.sign)
              · rfl
              · exact absurd h hvs
            rw [hvs'] at hval
            exact ih0 ρH hv0 (substInv_set hinv x false hval)
        next hρl =>
          have hext : ∀ c, SubstInv τ ρF (assignSet ρH l.var c) := fun c x' b' h' =>
            substValPA_extend hρl c (hinv x' b' h')
          have hvalc : ∀ c, substValPA τ (assignSet ρH l.var c) x = some (c == l.sign) := by
            intro c; simp only [substValPA, htx, assignSet_self, Option.map_some]
          split
          next hs =>
            simp only [DPLLTree.isValid, Bool.and_eq_true]
            refine ⟨⟨by rw [hρl]; rfl, ?_⟩, ?_⟩
            · have h := hvalc false; rw [hs] at h
              exact ih0 _ hv0 (substInv_set (hext false) x false h)
            · have h := hvalc true; rw [hs] at h
              exact ih1 _ hv1 (substInv_set (hext true) x true h)
          next hs =>
            simp only [DPLLTree.isValid, Bool.and_eq_true]
            refine ⟨⟨by rw [hρl]; rfl, ?_⟩, ?_⟩
            · have h := hvalc false; rw [hs] at h
              exact ih1 _ hv1 (substInv_set (hext false) x true h)
            · have h := hvalc true; rw [hs] at h
              exact ih0 _ hv0 (substInv_set (hext true) x false h)

/-- **Tree-resolution substitution transfer (`treeRes_subst_transfer`):** under
`SubstReduces F H τ`, every tree-like refutation of `F` yields a tree-like refutation of `H` with
at most as many leaves. Lower bounds on leaves of refutations of `H` therefore transfer to `F`. -/
theorem treeRes_subst_transfer {m n : Nat} {F : CNF m} {H : CNF n} {τ : Subst m n}
    (hred : SubstReduces F H τ) (t : TreeResProof F) :
    ∃ t' : TreeResProof H, t'.tree.leaves ≤ t.tree.leaves := by
  let d := t.toDPLL
  let d' : DPLLRefutation H :=
    ⟨dpllSubst τ H d.tree (emptyAssign n),
      dpllSubst_valid hred d.tree (emptyAssign m) (emptyAssign n) d.valid (fun x b h => by cases h)⟩
  refine ⟨d'.toTreeRes, ?_⟩
  exact Nat.le_trans (dpllToTreeRes_leaves_le _ _)
    (Nat.le_trans (dpllSubst_leaves_le τ H _ _) (treeResToDPLL_leaves_le _ _))


/-! ## Section 2: Exponential Tree-Resolution Lower Bound for the Hub Family -/

/-- Image of Odd's choice and order variables `R(v, u)` under the reduction to `LNP_{n+1}`:
`R(h, u) = [u ≠ h]`, `R(o_i, h) = false`, and `R(o_i, o_j) = e_{j, i}`. -/
def hubRel (n : Nat) (v u : Fin (n + 2)) : SubstVal ((n + 1) * (n + 1)) :=
  if v.val = 0 then .fixed (decide (u.val ≠ 0))
  else if hu : u.val = 0 then .fixed false
  else if hv : v.val = 0 then .fixed false
  else .atom ⟨lnpVar (n + 1) ⟨u.val - 1, by have := u.isLt; omega⟩
    ⟨v.val - 1, by have := v.isLt; omega⟩, true⟩

/-- `R(h, u)`. -/
theorem hubRel_hub (n : Nat) (u : Fin (n + 2)) :
    hubRel n (hubV n) u = .fixed (decide (u.val ≠ 0)) := by
  simp only [hubRel, hubV, ↓reduceIte]

/-- `R(o_i, h)`. -/
theorem hubRel_odd_hub (n : Nat) (i : Fin (n + 1)) : hubRel n (oddV i) (hubV n) = .fixed false := by
  have h1 : (oddV i).val ≠ 0 := by simp [oddV]
  simp only [hubRel, h1, hubV, ↓reduceIte, ↓reduceDIte]

/-- `R(o_i, o_j) = e_{j, i}`. -/
theorem hubRel_odd_odd (n : Nat) (i j : Fin (n + 1)) :
    hubRel n (oddV i) (oddV j) = .atom ⟨lnpVar (n + 1) j i, true⟩ := by
  have h1 : (oddV i).val ≠ 0 := by simp [oddV]
  have h2 : (oddV j).val ≠ 0 := by simp [oddV]
  simp only [hubRel, h1, h2, ↓reduceIte, ↓reduceDIte]
  have ej : (⟨(oddV j).val - 1, by have := (oddV j).isLt; omega⟩ : Fin (n + 1)) = j := by
    apply Fin.ext; simp [oddV]
  have ei : (⟨(oddV i).val - 1, by have := (oddV i).isLt; omega⟩ : Fin (n + 1)) = i := by
    apply Fin.ext; simp [oddV]
  rw [ej, ei]

/-- **Substitution reducing the hub formula to `LNP_{n+1}`:** Even's witness is fixed to a
trivially valid one (`ch_E = adj`, `reach_E = true`, `ge_E = true`, `gt_E = false`), Odd's region
is everything, and Odd's choice and order variables are `hubRel`. -/
def hubTau (n : Nat) (x : Fin (pgNumVars (n + 2) 1)) : SubstVal ((n + 1) * (n + 1)) :=
  if pgKindOf x = 0 then .fixed (decide ((pgUOf x).val ≠ 0))
  else if pgKindOf x = 1 ∨ pgKindOf x = 2 ∨ pgKindOf x = 5 then .fixed true
  else if pgKindOf x = 3 then .fixed false
  else if pgKindOf x = 4 ∨ pgKindOf x = 6 ∨ pgKindOf x = 7 then hubRel n (pgVOf x) (pgUOf x)
  else .fixed false

/-- Value of a `SubstVal` under a partial assignment. -/
def relVal {n : Nat} (sv : SubstVal n) (ρ : PartialAssign n) : Option Bool :=
  match sv with
  | .fixed b => some b
  | .atom l => (ρ l.var).map (fun v => v == l.sign)

/-- `substValPA` is `relVal` of the image. -/
theorem substValPA_eq {m n : Nat} (τ : Subst m n) (ρ : PartialAssign n) (x : Fin m) :
    substValPA τ ρ x = relVal (τ x) ρ := rfl

/-- Reading a positive LNP literal. -/
theorem relVal_atom_pos {n : Nat} (e : Fin n) (ρ : PartialAssign n) (b : Bool) :
    relVal (.atom ⟨e, true⟩) ρ = some b ↔ ρ e = some b := by
  simp only [relVal]
  cases h : ρ e with
  | none => simp
  | some v => cases v <;> cases b <;> simp

/-- Source-literal falsity in the hub reduction: game literals are false in `hubGame n`, witness
literals are false through `hubTau`. -/
def SrcF (n : Nat) (ρ : PartialAssign ((n + 1) * (n + 1))) (l : Lit (pgNumVars (n + 2) 1)) : Prop :=
  match gameSubst (hubGame n) l.var with
  | .fixed b => b = !l.sign
  | .atom _ => LitFalseUnder (hubTau n) ρ l

/-- `gameSubst` only produces positive atoms on the variable itself. -/
theorem gameSubst_atom {V P : Nat} (G : ParityGame V P) {x : Fin (pgNumVars V P)} {l0 : Lit (pgNumVars V P)}
    (h : gameSubst G x = .atom l0) : l0 = pgPos x := by
  unfold gameSubst at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

/-- Every literal of a source clause of a hub-formula clause is false in the sense of `SrcF`. -/
theorem srcF_of_mem {n : Nat} {C : Clause (pgNumVars (n + 2) 1)} {ρ : PartialAssign ((n + 1) * (n + 1))}
    (hsat : clauseSatBy (gameSubst (hubGame n)) C = false)
    (hall : ∀ l ∈ C.flatMap (substKeep (gameSubst (hubGame n))), LitFalseUnder (hubTau n) ρ l) :
    ∀ l ∈ C, SrcF n ρ l := by
  intro l hl
  unfold SrcF
  cases hg : gameSubst (hubGame n) l.var with
  | fixed b =>
      have hs : (substLit (gameSubst (hubGame n)) l == .fixed true) = false := by
        simp only [clauseSatBy, List.any_eq_false] at hsat
        cases h : (substLit (gameSubst (hubGame n)) l == .fixed true)
        · rfl
        · exact absurd h (hsat l hl)
      have he : substLit (gameSubst (hubGame n)) l = .fixed (b == l.sign) := by
        unfold substLit; rw [hg]
      rw [he] at hs
      cases b <;> cases hsgn : l.sign <;> simp_all
  | atom l0 =>
      have hl0 := gameSubst_atom _ hg
      have he : substKeep (gameSubst (hubGame n)) l = [l] := by
        obtain ⟨x, sg⟩ := l
        unfold substKeep substLit
        simp only at hg hl0 ⊢
        rw [hg, hl0]
        cases sg <;> rfl
      exact hall l (List.mem_flatMap.mpr ⟨l, hl, by rw [he]; exact List.mem_singleton_self _⟩)

/-- `gameSubst` on edge variables. -/
theorem gameSubst_adj {V P : Nat} (G : ParityGame V P) (v u : Fin V) :
    gameSubst G (pgAdjVar v u) = .fixed (G.adj v u) := by
  simp only [gameSubst, pgAdjVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, ↓reduceIte]

/-- `gameSubst` on ownership variables. -/
theorem gameSubst_own {V P : Nat} (G : ParityGame V P) (v : Fin V) :
    gameSubst G (pgOwnVar (P := P) v) = .fixed (G.owner v) := by
  simp only [gameSubst, pgOwnVar, pgKindOf_pgVar, pgVOf_pgVar, ↓reduceIte, Nat.reduceEqDiff]

/-- `gameSubst` on priority variables. -/
theorem gameSubst_pr {V P : Nat} (G : ParityGame V P) (v : Fin V) (q : Fin (P + 1)) :
    gameSubst G (pgPrVar v q) = .fixed (decide (G.prio v = q)) := by
  simp only [gameSubst, pgPrVar, pgKindOf_pgVar, pgVOf_pgVar, pgPOf_pgVar, ↓reduceIte, Nat.reduceEqDiff]

section SrcFLemmas

variable {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))}

/-- `SrcF` on witness literals. -/
theorem srcF_witness (x : Fin (pgNumVars (n + 2) 1)) (hk : pgKindOf x < 8) (s : Bool) :
    SrcF n ρ ⟨x, s⟩ ↔ relVal (hubTau n x) ρ = some (!s) := by
  unfold SrcF
  rw [gameSubst_witness _ x hk]
  rfl

/-- `SrcF` on edge literals. -/
theorem srcF_adj (v u : Fin (n + 2)) (s : Bool) :
    SrcF n ρ ⟨pgAdjVar v u, s⟩ ↔ (hubGame n).adj v u = !s := by
  unfold SrcF; rw [gameSubst_adj]

/-- `SrcF` on ownership literals. -/
theorem srcF_own (v : Fin (n + 2)) (s : Bool) :
    SrcF n ρ ⟨pgOwnVar (P := 1) v, s⟩ ↔ (hubGame n).owner v = !s := by
  unfold SrcF; rw [gameSubst_own]

/-- `SrcF` on priority literals. -/
theorem srcF_pr (v : Fin (n + 2)) (q : Fin 2) (s : Bool) :
    SrcF n ρ ⟨pgPrVar v q, s⟩ ↔ decide ((hubGame n).prio v = q) = !s := by
  unfold SrcF; rw [gameSubst_pr]

/-- `hubTau` on Even's choice variables. -/
theorem hubTau_ch0 (v u : Fin (n + 2)) : hubTau n (pgChVar false v u) = .fixed (decide (u.val ≠ 0)) := by
  simp only [hubTau, pgChVar, pgKindOf_pgVar, pgUOf_pgVar, plOff, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceAdd]

/-- `hubTau` on Even's region variables. -/
theorem hubTau_reach0 (v : Fin (n + 2)) : hubTau n (pgReachVar false v) = .fixed true := by
  simp only [hubTau, pgReachVar, pgKindOf_pgVar, plOff, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Even's weak order variables. -/
theorem hubTau_ge0 (p : Fin 2) (v u : Fin (n + 2)) : hubTau n (pgGeVar false p v u) = .fixed true := by
  simp only [hubTau, pgGeVar, pgKindOf_pgVar, plOff, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Even's strict order variables. -/
theorem hubTau_gt0 (p : Fin 2) (v u : Fin (n + 2)) : hubTau n (pgGtVar false p v u) = .fixed false := by
  simp only [hubTau, pgGtVar, pgKindOf_pgVar, plOff, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Odd's choice variables. -/
theorem hubTau_ch1 (v u : Fin (n + 2)) : hubTau n (pgChVar true v u) = hubRel n v u := by
  simp only [hubTau, pgChVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, plOff, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Odd's region variables. -/
theorem hubTau_reach1 (v : Fin (n + 2)) : hubTau n (pgReachVar true v) = .fixed true := by
  simp only [hubTau, pgReachVar, pgKindOf_pgVar, plOff, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Odd's weak order variables. -/
theorem hubTau_ge1 (p : Fin 2) (v u : Fin (n + 2)) : hubTau n (pgGeVar true p v u) = hubRel n v u := by
  simp only [hubTau, pgGeVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, plOff, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

/-- `hubTau` on Odd's strict order variables. -/
theorem hubTau_gt1 (p : Fin 2) (v u : Fin (n + 2)) : hubTau n (pgGtVar true p v u) = hubRel n v u := by
  simp only [hubTau, pgGtVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, plOff, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, true_or, or_true, or_self, false_or]

end SrcFLemmas


/-! ### The reduction to `LNP_{n+1}` -/

/-- Every vertex of the hub game is the hub or an Odd vertex. -/
theorem hub_cases {n : Nat} (v : Fin (n + 2)) : v = hubV n ∨ ∃ i, v = oddV i := by
  cases v using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨i, rfl⟩

/-- A falsified clause of `LNP_{n+1}`. -/
theorem lnp_fals {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} {D : Clause ((n + 1) * (n + 1))}
    (hD : D ∈ lnpCNF (n + 1)) (hf : ∀ l ∈ D, ρ l.var = some (!l.sign)) :
    CNF.hasFalsifiedClause ρ (lnpCNF (n + 1)) = true :=
  List.any_eq_true.mpr ⟨D, hD, (Clause.falsifiedBy_iff ρ D).mpr hf⟩

/-- `R(v, h)` is constantly false. -/
theorem hubRel_to_hub (n : Nat) (v : Fin (n + 2)) : hubRel n v (hubV n) = .fixed false := by
  rcases hub_cases v with rfl | ⟨i, rfl⟩
  · rw [hubRel_hub]; rfl
  · exact hubRel_odd_hub n i

/-- Values of `relVal` on the three kinds of `R(v, u)`. -/
theorem relVal_hub {n : Nat} (ρ : PartialAssign ((n + 1) * (n + 1))) (u : Fin (n + 2)) :
    relVal (hubRel n (hubV n) u) ρ = some (decide (u.val ≠ 0)) := by rw [hubRel_hub]; rfl

/-- The transitivity pattern `¬R(v, u) ∨ ¬R(u, w) ∨ R(v, w)` can only be falsified together with a
clause of `LNP_{n+1}`. -/
theorem hub_trans_case {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} (v u w : Fin (n + 2))
    (h1 : relVal (hubRel n v u) ρ = some true) (h2 : relVal (hubRel n u w) ρ = some true)
    (h3 : relVal (hubRel n v w) ρ = some false) : CNF.hasFalsifiedClause ρ (lnpCNF (n + 1)) = true := by
  rcases hub_cases u with rfl | ⟨b, rfl⟩
  · rw [hubRel_to_hub] at h1; cases h1
  rcases hub_cases w with rfl | ⟨c, rfl⟩
  · rw [hubRel_to_hub] at h2; cases h2
  rcases hub_cases v with rfl | ⟨a, rfl⟩
  · rw [relVal_hub] at h3; simp [oddV] at h3
  rw [hubRel_odd_odd, relVal_atom_pos] at h1 h2 h3
  by_cases hcb : c = b
  · subst hcb
    exact lnp_fals (lnpIrreflClause_mem_lnpCNF c)
      (fun l hl => by rw [List.mem_singleton.mp hl]; exact h2)
  by_cases hba : b = a
  · subst hba
    exact lnp_fals (lnpIrreflClause_mem_lnpCNF b)
      (fun l hl => by rw [List.mem_singleton.mp hl]; exact h1)
  refine lnp_fals (lnpTransClause_mem_lnpCNF hcb hba) (fun l hl => ?_)
  simp only [lnpTransClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact h2
  · exact h1
  · exact h3


/-- Odd vertices are not the hub. -/
theorem decide_oddV {n : Nat} (i : Fin (n + 1)) : decide ((oddV i).val ≠ 0) = true :=
  decide_eq_true (by rw [oddV, Fin.val_succ]; exact Nat.succ_ne_zero _)

/-- Contradiction from a Boolean being both `!s` and `s`. -/
theorem bool_contra {b s : Bool} (h1 : b = !s) (h2 : b = s) : False := by
  subst h2; cases b <;> cases h1

/-- A witness literal whose image is the constant equal to its sign cannot be false. -/
theorem srcF_fixed_contra {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} {x : Fin (pgNumVars (n + 2) 1)}
    (hk : pgKindOf x < 8) {s b : Bool} (hτ : hubTau n x = .fixed b) (hb : b = s)
    (h : SrcF n ρ ⟨x, s⟩) : False := by
  have h' := (srcF_witness x hk s).mp h
  rw [hτ] at h'
  have h'' : some b = some (!s) := h'
  subst hb; cases b <;> cases h''

/-- Edge guard for opponent vertices. -/
theorem pgEdgeGuard_false {V P : Nat} (pl : Bool) (v u : Fin V) :
    pgEdgeGuard (P := P) pl false v u = [⟨pgOwnVar v, pl⟩, pgNeg (pgAdjVar v u)] := rfl

/-- Edge guard for the player's own vertices. -/
theorem pgEdgeGuard_true {V P : Nat} (pl : Bool) (v u : Fin V) :
    pgEdgeGuard (P := P) pl true v u = [⟨pgOwnVar v, !pl⟩, pgNeg (pgChVar pl v u)] := rfl

/-- The game-structure clauses never survive in the hub formula with all literals false. -/
theorem hub_game_vacuous {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} {C : Clause (pgNumVars (n + 2) 1)}
    (hC : C ∈ pgGameClauses (n + 2) 1) (hs : ∀ l ∈ C, SrcF n ρ l) : False := by
  rcases mem_pgGameClauses_cases hC with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, q, q', hqq, rfl⟩
  · exact bool_contra ((srcF_adj v (oddV 0) true).mp
      (hs _ (List.mem_map.mpr ⟨oddV 0, List.mem_finRange _, rfl⟩))) (hubGame_adj_odd v 0)
  · exact bool_contra ((srcF_pr v (pgP0 1) true).mp
      (hs _ (List.mem_map.mpr ⟨pgP0 1, List.mem_finRange _, rfl⟩))) (decide_eq_true rfl)
  · have h := (srcF_pr v q' false).mp (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hq : (hubGame n).prio v = q' := of_decide_eq_true h
    have hq0 : q'.val = 0 := by rw [← hq]; rfl
    omega

/-- Even's witness clauses all contain a literal made true by the reduction. -/
theorem hub_even_vacuous {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} {C : Clause (pgNumVars (n + 2) 1)}
    (hC : C ∈ pgPlayerClauses (n + 2) 1 false (hubV n)) (hs : ∀ l ∈ C, SrcF n ρ l) : False := by
  rcases mem_pgPlayerClauses_cases hC with ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | rfl | ⟨o, v, u, rfl⟩ | ⟨p, hp, hshape⟩
  · exact srcF_fixed_contra (pgKindOf_ch _ _ _) (hubTau_ch0 v (oddV 0)) (decide_oddV 0)
      (hs _ (List.mem_map.mpr ⟨oddV 0, List.mem_finRange _, rfl⟩))
  · rcases hub_cases u with rfl | ⟨j, rfl⟩
    · exact srcF_fixed_contra (pgKindOf_ch _ _ _) (hubTau_ch0 v (hubV n)) rfl (hs _ List.mem_cons_self)
    · exact bool_contra ((srcF_adj v (oddV j) true).mp (hs _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hubGame_adj_odd v j)
  · exact srcF_fixed_contra (pgKindOf_reach _ _) (hubTau_reach0 _) rfl (hs _ List.mem_cons_self)
  · exact srcF_fixed_contra (pgKindOf_reach _ _) (hubTau_reach0 _) rfl
      (hs _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · rcases hshape with ⟨o, v, u, hc | hc⟩ | ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, u, w, rfl | rfl⟩
    · subst hc
      exact srcF_fixed_contra (pgKindOf_ge _ _ _ _) (hubTau_ge0 p v u) rfl
        (hs _ (List.mem_append_right _ (List.mem_singleton_self _)))
    · subst hc
      have h := (srcF_pr v p false).mp
        (hs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
      have hq : (hubGame n).prio v = p := of_decide_eq_true h
      have hq0 : p.val = 0 := by rw [← hq]; rfl
      simp only [pgBad, Bool.false_eq_true, ↓reduceIte] at hp
      omega
    · exact srcF_fixed_contra (pgKindOf_gt _ _ _ _) (hubTau_gt0 p v v) rfl (hs _ List.mem_cons_self)
    · exact srcF_fixed_contra (pgKindOf_gt _ _ _ _) (hubTau_gt0 p v u) rfl (hs _ List.mem_cons_self)
    · exact srcF_fixed_contra (pgKindOf_ge _ _ _ _) (hubTau_ge0 p v w) rfl
        (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact srcF_fixed_contra (pgKindOf_gt _ _ _ _) (hubTau_gt0 p v u) rfl (hs _ List.mem_cons_self)

/-- Odd's witness clauses falsified through the reduction falsify a clause of `LNP_{n+1}`. -/
theorem hub_odd_case {n : Nat} {ρ : PartialAssign ((n + 1) * (n + 1))} {C : Clause (pgNumVars (n + 2) 1)}
    (hC : C ∈ pgPlayerClauses (n + 2) 1 true (hubV n)) (hs : ∀ l ∈ C, SrcF n ρ l) :
    CNF.hasFalsifiedClause ρ (lnpCNF (n + 1)) = true := by
  rcases mem_pgPlayerClauses_cases hC with ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | rfl | ⟨o, v, u, rfl⟩ | ⟨p, hp, hshape⟩
  · rcases hub_cases v with rfl | ⟨i, rfl⟩
    · exfalso
      exact srcF_fixed_contra (pgKindOf_ch _ _ _) (by rw [hubTau_ch1, hubRel_hub]) (decide_oddV 0)
        (hs _ (List.mem_map.mpr ⟨oddV 0, List.mem_finRange _, rfl⟩))
    · refine lnp_fals (lnpNoMinClause_mem_lnpCNF i) (fun l hl => ?_)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      have h := (srcF_witness _ (pgKindOf_ch true (oddV i) (oddV j)) true).mp
        (hs _ (List.mem_map.mpr ⟨oddV j, List.mem_finRange _, rfl⟩))
      rw [hubTau_ch1, hubRel_odd_odd, relVal_atom_pos] at h
      exact h
  · exfalso
    rcases hub_cases u with rfl | ⟨j, rfl⟩
    · exact srcF_fixed_contra (pgKindOf_ch _ _ _) (by rw [hubTau_ch1, hubRel_to_hub]) rfl
        (hs _ List.mem_cons_self)
    · exact bool_contra ((srcF_adj v (oddV j) true).mp (hs _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hubGame_adj_odd v j)
  · exfalso
    exact srcF_fixed_contra (pgKindOf_reach _ _) (hubTau_reach1 _) rfl (hs _ List.mem_cons_self)
  · exfalso
    exact srcF_fixed_contra (pgKindOf_reach _ _) (hubTau_reach1 _) rfl
      (hs _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · have hp0 : p = pgP0 1 := by
      apply Fin.ext
      have := p.isLt
      simp only [pgBad, ↓reduceIte] at hp
      show p.val = 0
      omega
    subst hp0
    rcases hshape with ⟨o, v, u, hc⟩ | ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, u, w, rfl | rfl⟩
    · have key : (∀ x ∈ pgEdgeGuard true o v u, SrcF n ρ x) ∧ relVal (hubRel n v u) ρ = some false := by
        rcases hc with rfl | rfl
        · refine ⟨fun x hx => hs x (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_cons_of_mem _ hx)))), ?_⟩
          have h := (srcF_witness _ (pgKindOf_ge true (pgP0 1) v u) true).mp
            (hs _ (List.mem_append_right _ (List.mem_singleton_self _)))
          rwa [hubTau_ge1] at h
        · refine ⟨fun x hx => hs x (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))))), ?_⟩
          have h := (srcF_witness _ (pgKindOf_gt true (pgP0 1) v u) true).mp
            (hs _ (List.mem_append_right _ (List.mem_singleton_self _)))
          rwa [hubTau_gt1] at h
      obtain ⟨hg, hl⟩ := key
      exfalso
      rcases hub_cases v with rfl | ⟨i, rfl⟩
      · cases o
        · rcases hub_cases u with rfl | ⟨j, rfl⟩
          · exact bool_contra ((srcF_adj _ _ false).mp
              (hg _ (by rw [pgEdgeGuard_false]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
              (hubGame_adj_hub _)
          · rw [relVal_hub, decide_oddV] at hl; cases hl
        · exact bool_contra ((srcF_own _ false).mp
            (hg _ (by rw [pgEdgeGuard_true]; exact List.mem_cons_self))) (hubGame_owner_hub n)
      · cases o
        · exact bool_contra ((srcF_own _ true).mp
            (hg _ (by rw [pgEdgeGuard_false]; exact List.mem_cons_self))) (hubGame_owner_odd i)
        · rcases hub_cases u with rfl | ⟨j, rfl⟩
          · exact srcF_fixed_contra (pgKindOf_ch _ _ _) (by rw [hubTau_ch1, hubRel_odd_hub n i]) rfl
              (hg _ (by rw [pgEdgeGuard_true]; exact List.mem_cons_of_mem _ List.mem_cons_self))
          · have h := (srcF_witness _ (pgKindOf_ch true (oddV i) (oddV j)) false).mp
              (hg _ (by rw [pgEdgeGuard_true]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            rw [hubTau_ch1] at h
            rw [h] at hl
            cases hl
    · rcases hub_cases v with rfl | ⟨i, rfl⟩
      · exfalso
        exact srcF_fixed_contra (pgKindOf_gt _ _ _ _) (by rw [hubTau_gt1, hubRel_to_hub]) rfl
          (hs _ List.mem_cons_self)
      · have h := (srcF_witness _ (pgKindOf_gt true (pgP0 1) (oddV i) (oddV i)) false).mp
          (hs _ List.mem_cons_self)
        rw [hubTau_gt1, hubRel_odd_odd, relVal_atom_pos] at h
        exact lnp_fals (lnpIrreflClause_mem_lnpCNF i)
          (fun l hl => by rw [List.mem_singleton.mp hl]; exact h)
    · exfalso
      have h1 := (srcF_witness _ (pgKindOf_gt true (pgP0 1) v u) false).mp (hs _ List.mem_cons_self)
      have h2 := (srcF_witness _ (pgKindOf_ge true (pgP0 1) v u) true).mp
        (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hubTau_gt1] at h1
      rw [hubTau_ge1, h1] at h2
      cases h2
    · have h1 := (srcF_witness _ (pgKindOf_ge true (pgP0 1) v u) false).mp (hs _ List.mem_cons_self)
      have h2 := (srcF_witness _ (pgKindOf_ge true (pgP0 1) u w) false).mp
        (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h3 := (srcF_witness _ (pgKindOf_ge true (pgP0 1) v w) true).mp
        (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [hubTau_ge1] at h1 h2 h3
      exact hub_trans_case v u w h1 h2 h3
    · have h1 := (srcF_witness _ (pgKindOf_gt true (pgP0 1) v u) false).mp (hs _ List.mem_cons_self)
      have h2 := (srcF_witness _ (pgKindOf_ge true (pgP0 1) u w) false).mp
        (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h3 := (srcF_witness _ (pgKindOf_gt true (pgP0 1) v w) true).mp
        (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [hubTau_gt1] at h1 h3
      rw [hubTau_ge1] at h2
      exact hub_trans_case v u w h1 h2 h3

/-- **The hub formula reduces to the Least Number Principle (`hub_reduces`).** -/
theorem hub_reduces (n : Nat) : SubstReduces (pgDisjointCNF (hubGame n) (hubV n)) (lnpCNF (n + 1)) (hubTau n) := by
  intro C' hC' ρ hall
  obtain ⟨C, hC, hsat, rfl⟩ := mem_cnfSubst.mp hC'
  have hs := srcF_of_mem hsat hall
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · exact absurd (hub_game_vacuous hC hs) id
    · exact absurd (hub_even_vacuous hC hs) id
  · exact hub_odd_case hC hs

/-- **Exponential tree-resolution lower bound for parity games (`hubPG_treeRes_exp_lb`):** every
tree-like resolution refutation of the `2`-priority hub formula on `n + 2` vertices has at least
`2 ^ n` leaves (and nodes). -/
theorem hubPG_treeRes_exp_lb (n : Nat) (t : TreeResProof (pgDisjointCNF (hubGame n) (hubV n))) :
    2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size := by
  obtain ⟨t', ht'⟩ := treeRes_subst_transfer (hub_reduces n) t
  have h := (lnpCNF_exp_treeRes_lower_bound (n + 1) t').1
  rw [Nat.add_sub_cancel] at h
  exact ⟨Nat.le_trans h ht', Nat.le_trans (Nat.le_trans h ht') t.tree.leaves_le_size⟩

/-- **Tree-like vs. DAG-like resolution on parity games (`hubPG_treeRes_vs_dagRes_separation`):**
the same explicit `2`-priority family has DAG refutations of size `O(n^4)` but needs tree-like
refutations of size `2 ^ n`. -/
theorem hubPG_treeRes_vs_dagRes_separation (n : Nat) :
    (∃ π : PNP.DAGResolutionWidthSize.DAGResProof (pgDisjointCNF (hubGame n) (hubV n)),
      π.size ≤ hubDagBound n) ∧
    (∀ t : TreeResProof (pgDisjointCNF (hubGame n) (hubV n)), 2 ^ n ≤ t.tree.size) :=
  ⟨hubPG_dagRes_poly_ub n, fun t => (hubPG_treeRes_exp_lb n t).2⟩


/-! ## Section 3: Priority Lifting and the Priority-Hierarchy Bridge -/

/-- Raise every priority of a game by `2` (same arena, priorities in `{2, ..., P + 2}`). -/
def liftPrio2 {V P : Nat} (G : ParityGame V P) : ParityGame V (P + 2) where
  owner := G.owner
  prio v := ⟨(G.prio v).val + 2, by have := (G.prio v).isLt; omega⟩
  adj := G.adj
  has_succ := G.has_succ

/-- Lifting shifts the maximal priority of every nonempty vertex list by `2`. -/
theorem maxPrioList_liftPrio2 {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)}, l ≠ [] → maxPrioList (liftPrio2 G) l = maxPrioList G l + 2
  | [], h => absurd rfl h
  | [v], _ => by simp only [maxPrioList, liftPrio2]; omega
  | v :: u :: us, _ => by
      have ih := maxPrioList_liftPrio2 G (List.cons_ne_nil u us)
      simp only [maxPrioList, liftPrio2] at ih ⊢
      omega

/-- Lifting preserves the parity of every cycle. -/
theorem maxPrioList_liftPrio2_mod {V P : Nat} (G : ParityGame V P) {l : List (Fin V)} (h : l ≠ []) :
    maxPrioList (liftPrio2 G) l % 2 = maxPrioList G l % 2 := by
  rw [maxPrioList_liftPrio2 G h, Nat.add_mod_right]

/-- **Priority lifting preserves Even's winning region (`evenWinsFrom_liftPrio2_iff`).** -/
theorem evenWinsFrom_liftPrio2_iff {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    EvenWinsFrom (liftPrio2 G) v₀ ↔ EvenWinsFrom G v₀ := by
  constructor
  · rintro ⟨σ, hv, hc⟩
    refine ⟨σ, hv, fun stem cyc w h1 h2 h3 => ?_⟩
    have h := hc stem cyc w h1 h2 h3
    rwa [maxPrioList_liftPrio2_mod G h2] at h
  · rintro ⟨σ, hv, hc⟩
    refine ⟨σ, hv, fun stem cyc w h1 h2 h3 => ?_⟩
    rw [maxPrioList_liftPrio2_mod G h2]
    exact hc stem cyc w h1 h2 h3

/-- **Priority lifting preserves Odd's winning region (`oddWinsFrom_liftPrio2_iff`).** -/
theorem oddWinsFrom_liftPrio2_iff {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    OddWinsFrom (liftPrio2 G) v₀ ↔ OddWinsFrom G v₀ := by
  constructor
  · rintro ⟨σ, hv, hc⟩
    refine ⟨σ, hv, fun stem cyc w h1 h2 h3 => ?_⟩
    have h := hc stem cyc w h1 h2 h3
    rwa [maxPrioList_liftPrio2_mod G h2] at h
  · rintro ⟨σ, hv, hc⟩
    refine ⟨σ, hv, fun stem cyc w h1 h2 h3 => ?_⟩
    rw [maxPrioList_liftPrio2_mod G h2]
    exact hc stem cyc w h1 h2 h3

/-- **Priority-hierarchy bridge (`bpt_priority_hierarchy_bridge`):** the parity-game principle
`PG(n, k)` is unsatisfiable for every number of priorities; `GI_1` (equivalently `PLS`) embeds into
`2`-priority parity games through solution-preserving witnesses on the chain game; every
`k`-priority game is a `(k + 2)`-priority game with the same winning regions; at two priorities the
hub family already separates tree-like from DAG-like resolution; and the Skelley–Thapen black-box
hierarchy `GI_k^O ⊊ GI_{k+1}^O` holds for every `k`. -/
theorem bpt_priority_hierarchy_bridge :
    (∀ (V P : Nat) (v₀ : Fin V), CNF.Unsatisfiable (pgCNF V P v₀)) ∧
    (∀ (I : PNP.GameInductionAndKTurnSearchCore.GIKInstance 1)
        (W : PGWitness (gi1Game I) (gi1Root I) (gi1Succ I) (gi1Succ I)),
      ∃ v ∈ W.cycle, ∃ s : PNP.GameInductionAndKTurnSearchCore.GIKSolution I,
        giSolMoves s = fun _ => gi1Mv I v) ∧
    (∀ (V P : Nat) (G : ParityGame V P) (v₀ : Fin V),
      (EvenWinsFrom (liftPrio2 G) v₀ ↔ EvenWinsFrom G v₀) ∧
      (OddWinsFrom (liftPrio2 G) v₀ ↔ OddWinsFrom G v₀)) ∧
    (∀ n : Nat,
      (∃ π : PNP.DAGResolutionWidthSize.DAGResProof (pgDisjointCNF (hubGame n) (hubV n)),
        π.size ≤ hubDagBound n) ∧
      (∀ t : TreeResProof (pgDisjointCNF (hubGame n) (hubV n)), 2 ^ n ≤ t.tree.size)) ∧
    (type_of% @PNP.SkelleyThapenGIHierarchyBounds.giK_strictly_below_succ_oracle) :=
  ⟨fun V P v₀ => pgCNF_unsat V P v₀, fun I W => gi1_reduces_to_pg I W,
    fun V P G v₀ => ⟨evenWinsFrom_liftPrio2_iff G v₀, oddWinsFrom_liftPrio2_iff G v₀⟩,
    hubPG_treeRes_vs_dagRes_separation,
    @PNP.SkelleyThapenGIHierarchyBounds.giK_strictly_below_succ_oracle⟩

end PNP.BPTParityGameLowerBoundsAndHierarchy
