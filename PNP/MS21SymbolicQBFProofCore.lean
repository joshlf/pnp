/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OBDDProofSystemCore
import PNP.QBFProofComplexityCore
import PNP.QBFFregeStrategyCore

/-!
# Symbolic QBF OBDD Proof Calculi, Cut-Width Rectangles, `QU-Res` Simulation, & Strategy Extraction

This module formalizes the foundational sections (`Sections 2.3–3`, `Proposition 1`, `Theorem 1`,
`Proposition 3`, `Theorem 6`, and `Lemma 7`) of Stefan Mengel and Friedrich Slivovsky, *"Proof
Complexity of Symbolic QBF Reasoning"* (*SAT* 2021, `doi:10.1007/978-3-030-80223-3_28`,
`arXiv:2104.02563`):

1. **OBDD Cut-Width & Rectangle Decomposition (`Section 1`):**
   - Defines cut nodes `obddCutNodes π D k`, cut width `obddCutWidth π D k`, and full width
     `obddWidth π D` on `WellOrderedOBDD π D`, proving `obddWidth π D ≤ D.size`, invariance under
     `obddNot`, and a transparent layered DFA compiler `layeredOBDD` with
     `obddWidth π (layeredOBDD π S hS init accept step) ≤ S`.
   - Proves **Theorem 1** (`obdd_cut_rectangle_decomp`): any `π`-OBDD `D` of width `w` decomposes
     over any prefix/suffix cut `k ≤ m` into at most `w` disjoint combinatorial rectangles.

2. **Symbolic QBF OBDD Proof Systems & Soundness (`Section 2`):**
   - Formalizes fixed-order `OBDD(∧, ∀)` (`QOBDDConjProof`), `OBDD(∧, ∃, ∀)` (`QOBDDProjProof`,
     polynomial-time Cook–Reckhow checkable), and `OBDD(∧, ∃, |=, ∀)` (`QOBDDProof`, with
     general semantic entailment `|=`), preserving size, line count, and maximum width under the
     embeddings `QOBDDConjProof → QOBDDProjProof → QOBDDProof`.
   - Proves **Proposition 1** (`qobdd_prefix_conj_true_of_evalPCNF_true` and `qobdd_sound`).

3. **All-Orders `p`-Simulation of `QU-Res` by `OBDD(∧, ∃, ∀)` (`Section 3`):**
   - Proves **Proposition 3** (`obddProj_p_simulates_quRes`): for every PCNF `Φ`, bound
     `m ≥ pcnfVarBound Φ`, and variable order `π : Equiv.Perm (Fin m)`, every `QUResProof Φ`
     translates into a `QOBDDProjProof Φ m hm π` of total size `≤ 6 * (m + 1)^2 * P.size + 1`
     and line count `≤ (m + 2) * P.size + 1` by tracking deduplicated active subclauses and
     peeling high-level universal literals top-down.

4. **Linear-Time Strategy Extraction & Rectangle Decision Lists (`Section 4`):**
   - Proves **Theorem 6** (`qobdd_extracts_winning_strategy`): extracts from any `QOBDDProof`
     `(w, π)`-OBDD decision lists `extractQOBDDDecisionList P u` in a single forward pass that
     compose along `Φ.qprefix` to a causal winning `UnivStrategy Φ`.
   - Proves **Lemma 7** (`obddDecisionList_to_rectDecisionList`): compiles any `(w, π)`-OBDD
     decision list of length `s` into an `(α, β)`-rectangle decision list of length
     `≤ w * (s - 1) + 1` across any `π`-prefix cut `k ≤ m`.
-/

namespace PNP.MS21SymbolicQBFProofCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Lit Clause CNF
open PNP.OBDDProofSystemCore
open PNP.QBFProofComplexityCore
open PNP.QBFFregeStrategyCore

/-! ## Section 1: List Helpers, Semantic Variable Support, Cut-Width, & Theorem 1 -/

private theorem nodup_length_le_fold {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      obtain ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ l₂ := hsub x List.mem_cons_self
      have erase_mem : ∀ {y : α}, y ∈ xs → y ∈ l₂.erase x := fun {y} hy =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact hx_nmem hy)).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have ih : xs.length ≤ (l₂.erase x).length :=
        nodup_length_le_fold xs (l₂.erase x) hxs_nd fun y hy => erase_mem hy
      have hlen_erase : (l₂.erase x).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem hx_mem]
        have hpos : 0 < l₂.length := List.length_pos_of_mem hx_mem
        omega
      dsimp only [List.length_cons]
      omega

private theorem lt_len_of_getElem? {α : Type} {l : List α} {k : Nat} {a : α}
    (h : l[k]? = some a) : k < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

private theorem le_foldr_max : ∀ (l : List Nat) {x : Nat},
    x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max ys hrest) (Nat.le_max_right _ _)

private theorem foldr_max_le : ∀ (l : List Nat) {B : Nat},
    (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => Nat.zero_le _
  | y :: ys, B, h => by
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr
        ⟨h y List.mem_cons_self, foldr_max_le ys (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem foldl_add_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc s => acc + f s) init = init + xs.foldl (fun acc s => acc + f s) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega

private theorem foldl_add_append {α : Type} (f : α → Nat) (xs ys : List α) :
    (xs ++ ys).foldl (fun acc s => acc + f s) 0 =
      xs.foldl (fun acc s => acc + f s) 0 + ys.foldl (fun acc s => acc + f s) 0 := by
  rw [List.foldl_append, foldl_add_init]

private theorem foldl_add_le_const {α : Type} (f : α → Nat) (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : xs.foldl (fun acc s => acc + f s) 0 ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init]
      have hx := h x List.mem_cons_self
      have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      calc f x + xs.foldl (fun acc s => acc + f s) 0 ≤ B + xs.length * B := Nat.add_le_add hx hxs
        _ = (xs.length + 1) * B := by rw [Nat.succ_mul, Nat.add_comm]

private theorem exists_min_true_nat : ∀ (k : Nat) (p : Nat → Bool), p k = true →
    ∃ m ≤ k, p m = true ∧ ∀ j < m, p j = false
  | 0, p, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, p, hk1 => by
      cases hp0 : p 0
      · obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true_nat k (fun i => p (i + 1)) hk1
        refine ⟨m + 1, Nat.succ_le_succ hm_le, hpm, fun j hj => ?_⟩
        cases j with
        | zero => exact hp0
        | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)
      · exact ⟨0, Nat.zero_le _, hp0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

/-- Check whether `D` is semantically independent of variable `w` (`D|_{w=0} ≡ D|_{w=1}`). -/
def obddSemIndepVar {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (w : Fin m) : Bool :=
  obddEquivSameOrder π (obddRestrict w false D) (obddRestrict w true D)

/-- Semantic specification of `obddSemIndepVar`: flipping coordinate `w` never alters `evalOBDD D`. -/
theorem obddSemIndepVar_iff {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) (w : Fin m) :
    obddSemIndepVar π D w = true ↔
      ∀ (x : Assignment m) (b : Bool), evalOBDD D (Function.update x w b) = evalOBDD D x := by
  have hr0 := (wellOrdered_obddRestrict hord w false).1
  have hr1 := (wellOrdered_obddRestrict hord w true).1
  dsimp only [obddSemIndepVar]
  rw [obddEquivSameOrder_iff hr0 hr1]
  constructor
  · intro heq x b
    have hx := heq x
    rw [evalOBDD_obddRestrict hord w false x, evalOBDD_obddRestrict hord w true x] at hx
    cases hxw : x w with
    | false =>
        have hup0 : Function.update x w false = x := by
          funext v
          by_cases hv : v = w
          · rw [hv, Function.update_self, hxw]
          · exact Function.update_of_ne hv false x
        cases b
        · rw [hup0]
        · rw [← hx, hup0]
    | true =>
        have hup1 : Function.update x w true = x := by
          funext v
          by_cases hv : v = w
          · rw [hv, Function.update_self, hxw]
          · exact Function.update_of_ne hv true x
        cases b
        · rw [hx, hup1]
        · rw [hup1]
  · intro hind x
    rw [evalOBDD_obddRestrict hord w false x, evalOBDD_obddRestrict hord w true x,
      hind x false, hind x true]

private theorem evalOBDD_eq_of_indep_list {m : Nat} (D : OBDD m)
    (ws : List (Fin m))
    (hind : ∀ w ∈ ws, ∀ (x : Assignment m) (b : Bool),
      evalOBDD D (Function.update x w b) = evalOBDD D x) :
    ∀ {x₁ x₂ : Assignment m},
      (∀ v : Fin m, v ∉ ws → x₁ v = x₂ v) →
      evalOBDD D x₁ = evalOBDD D x₂ := by
  induction ws with
  | nil =>
      intro x₁ x₂ hagree
      have heq : x₁ = x₂ := funext fun v => hagree v (by simp)
      rw [heq]
  | cons w ws ih =>
      intro x₁ x₂ hagree
      have h1 : evalOBDD D x₁ = evalOBDD D (Function.update x₁ w (x₂ w)) :=
        (hind w List.mem_cons_self x₁ (x₂ w)).symm
      rw [h1]
      apply ih (fun u hu => hind u (List.mem_cons_of_mem _ hu))
      intro v hv
      by_cases hvw : v = w
      · subst hvw; exact Function.update_self v (x₂ v) x₁
      · rw [Function.update_of_ne hvw]
        exact hagree v fun hmem => by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hvw rfl
          · exact hv hrest

/-- Two assignments agreeing on all variables where `S v = true` yield the same value on `D`
whenever `D` is semantically independent of every variable outside `S`. -/
theorem evalOBDD_eq_of_indep_outside {m : Nat} {D : OBDD m} (S : Fin m → Bool)
    (hind : ∀ w : Fin m, S w = false → ∀ (x : Assignment m) (b : Bool),
      evalOBDD D (Function.update x w b) = evalOBDD D x)
    {x₁ x₂ : Assignment m} (hagree : ∀ v : Fin m, S v = true → x₁ v = x₂ v) :
    evalOBDD D x₁ = evalOBDD D x₂ := by
  let ws := (List.finRange m).filter (fun w => !S w)
  apply evalOBDD_eq_of_indep_list D ws
  · intro w hw
    simp only [ws, List.mem_filter, Bool.not_eq_true'] at hw
    exact hind w hw.2
  · intro v hv
    cases hsv : S v with
    | true => exact hagree v hsv
    | false =>
        exfalso; apply hv
        simp only [ws, List.mem_filter, List.mem_finRange, hsv, Bool.not_false, and_self]

/-- Masked assignment matching `x` on `S v = true` and `false` elsewhere. -/
def maskAssign {m : Nat} (S : Fin m → Bool) (x : Assignment m) : Assignment m :=
  fun v => if S v then x v else false

/-- Evaluation invariant for `maskAssign` under semantic support `S`. -/
theorem evalOBDD_maskAssign_of_indep {m : Nat} {D : OBDD m} (S : Fin m → Bool)
    (hind : ∀ w : Fin m, S w = false → ∀ (x : Assignment m) (b : Bool),
      evalOBDD D (Function.update x w b) = evalOBDD D x)
    (x : Assignment m) :
    evalOBDD D (maskAssign S x) = evalOBDD D x :=
  evalOBDD_eq_of_indep_outside S hind fun v hv => by simp [maskAssign, hv]

/-- Combine left and right assignments along prefix cut `k` in variable order `π`. -/
def splitAssign {m : Nat} (π : Equiv.Perm (Fin m)) (k : Nat)
    (a₁ a₂ : Assignment m) : Assignment m :=
  fun v => if (π.symm v).val < k then a₁ v else a₂ v

/-- `splitAssign π k a₁ a₂` reads from `a₁` on variables of `π`-rank `< k`. -/
@[simp] theorem splitAssign_lt {m : Nat} (π : Equiv.Perm (Fin m)) (k : Nat)
    (a₁ a₂ : Assignment m) {v : Fin m} (hv : (π.symm v).val < k) :
    splitAssign π k a₁ a₂ v = a₁ v := by
  simp [splitAssign, hv]

/-- `splitAssign π k a₁ a₂` reads from `a₂` on variables of `π`-rank `≥ k`. -/
@[simp] theorem splitAssign_ge {m : Nat} (π : Equiv.Perm (Fin m)) (k : Nat)
    (a₁ a₂ : Assignment m) {v : Fin m} (hv : k ≤ (π.symm v).val) :
    splitAssign π k a₁ a₂ v = a₂ v := by
  have hlt : ¬(π.symm v).val < k := Nat.not_lt.mpr hv
  simp [splitAssign, hlt]

/-- Splitting an assignment `a` against itself across any cut recovers `a`. -/
@[simp] theorem splitAssign_self {m : Nat} (π : Equiv.Perm (Fin m)) (k : Nat)
    (a : Assignment m) :
    splitAssign π k a a = a := by
  funext v; dsimp only [splitAssign]; split <;> rfl

/-- Bounded walk down `D` from node `idx` stopping at the first node whose `π`-rank is `≥ k`. -/
def walkToCutStep {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m)
    (k : Nat) (x : Assignment m) : Nat → Nat → Nat
  | 0, idx => idx
  | fuel + 1, idx =>
      match D.nodes.getD idx .falseSink with
      | .falseSink => idx
      | .trueSink => idx
      | .branch v lo hi =>
          if (π.symm v).val < k then
            walkToCutStep π D k x fuel (if x v then hi else lo)
          else idx

/-- Entry node in cut `k` reached from `D.root` on prefix variables `< k` of `x`. -/
def walkToCut {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat)
    (x : Assignment m) : Nat :=
  walkToCutStep π D k x D.nodes.length D.root

/-- List of cut nodes of `D` at rank boundary `k`: nodes `r < D.nodes.length` of rank `≥ k` that are
either `D.root` or a child of a branching node of rank `< k`. -/
def obddCutNodes {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat) : List Nat :=
  (List.range D.nodes.length).filter fun r =>
    decide (k ≤ nodeRank π (D.nodes.getD r .falseSink)) &&
      (decide (r = D.root) || D.nodes.any fun nd =>
        match nd with
        | .branch v lo hi => decide ((π.symm v).val < k) && (decide (lo = r) || decide (hi = r))
        | _ => false)

/-- Cut width of `D` at rank boundary `k` in variable order `π`. -/
def obddCutWidth {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat) : Nat :=
  (obddCutNodes π D k).length

/-- Full width of `π`-OBDD `D`: maximum cut width across all rank boundaries `0 ≤ k ≤ m`. -/
def obddWidth {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) : Nat :=
  ((List.range (m + 1)).map (obddCutWidth π D)).foldr max 0

/-- `obddCutNodes π D k` has no duplicate node indices. -/
theorem obddCutNodes_nodup {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat) :
    (obddCutNodes π D k).Nodup :=
  List.nodup_range.filter _

/-- Cut width is always bounded above by `D.size`. -/
theorem obddCutWidth_le_size {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat) :
    obddCutWidth π D k ≤ D.size := by
  dsimp only [obddCutWidth, obddCutNodes, OBDD.size]
  calc (List.filter _ (List.range D.nodes.length)).length
      ≤ (List.range D.nodes.length).length := List.length_filter_le _ _
    _ = D.nodes.length := List.length_range

/-- Full OBDD width `obddWidth π D` is always bounded above by `D.size`. -/
theorem obddWidth_le_size {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) :
    obddWidth π D ≤ D.size := by
  dsimp only [obddWidth]
  refine foldr_max_le _ ?_
  intro w hw
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  exact obddCutWidth_le_size π D k

/-- Any cut boundary `k ≤ m` has cut width at most `obddWidth π D`. -/
theorem obddCutWidth_le_obddWidth {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m)
    {k : Nat} (hk : k ≤ m) :
    obddCutWidth π D k ≤ obddWidth π D := by
  refine le_foldr_max _ ?_
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

private theorem nodeRank_flipSink {m : Nat} (π : Equiv.Perm (Fin m)) (nd : OBDDNode m) :
    nodeRank π nd.flipSink = nodeRank π nd := by
  cases nd <;> rfl

/-- `obddCutNodes` is invariant under sink negation `obddNot`. -/
theorem obddCutNodes_obddNot {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) (k : Nat) :
    obddCutNodes π (obddNot D) k = obddCutNodes π D k := by
  dsimp only [obddCutNodes, obddNot]
  rw [List.length_map]
  refine List.filter_congr fun r hr => ?_
  rw [List.mem_range] at hr
  have hget : ((D.nodes.map OBDDNode.flipSink).getD r .falseSink) =
      (D.nodes.getD r .falseSink).flipSink := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
    rfl
  rw [hget, nodeRank_flipSink]
  congr 1
  rw [List.any_map]
  congr 1; congr 1; funext nd
  cases nd <;> rfl

/-- `obddNot` preserves exact OBDD width (`obddWidth π (obddNot D) = obddWidth π D`). -/
@[simp] theorem obddWidth_obddNot {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m) :
    obddWidth π (obddNot D) = obddWidth π D := by
  dsimp only [obddWidth]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  dsimp only [obddCutWidth]
  rw [obddCutNodes_obddNot]

private theorem evalOBDDNodes_getD_obddNot {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) (x : Assignment m) :
    ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes x (obddNot D).nodes []).getD i false =
        !((evalOBDDNodes x D.nodes []).getD i false) := by
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  have hwf_not := (WellOrderedOBDD.wellFormed (wellOrdered_obddNot hord)).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf hwf_not
  refine nat_strong_ind fun i ih hi => ?_
  have hi_n : i < (obddNot D).nodes.length := by simpa [obddNot] using hi
  rw [evalOBDDNodes_getD_step x (obddNot D).nodes hi_n (hwf_not.2 i hi_n),
    evalOBDDNodes_getD_step x D.nodes hi (hwf.2 i hi)]
  have hget_n : (obddNot D).nodes.getD i .falseSink =
      (D.nodes.getD i .falseSink).flipSink := by
    dsimp only [obddNot]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  rw [hget_n]
  have hw := hwf.2 i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hw
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw
    dsimp only [OBDDNode.flipSink, OBDDNode.evalStep]
    rw [ih lo hw.1 (Nat.lt_trans hw.1 hi), ih hi_c hw.2 (Nat.lt_trans hw.2 hi)]
    cases x v <;> rfl

private theorem walkToCutStep_spec {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) {k : Nat} (hk : k ≤ m) (x : Assignment m) :
    ∀ (fuel idx : Nat), idx < D.nodes.length → idx < fuel →
      let r := walkToCutStep π D k x fuel idx
      r < D.nodes.length ∧
      k ≤ nodeRank π (D.nodes.getD r .falseSink) ∧
      (evalOBDDNodes x D.nodes []).getD idx false = (evalOBDDNodes x D.nodes []).getD r false ∧
      ((r = idx ∧ k ≤ nodeRank π (D.nodes.getD idx .falseSink)) ∨
        ∃ p_nd ∈ D.nodes, ∃ v lo hi, p_nd = .branch v lo hi ∧
          (π.symm v).val < k ∧ (lo = r ∨ hi = r)) := by
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  intro fuel
  induction fuel with
  | zero =>
      intro idx _ hlt
      exact False.elim (Nat.not_lt_zero idx hlt)
  | succ fuel ih =>
      intro idx hi hlt_f
      dsimp only [walkToCutStep]
      have hget : D.nodes.getD idx .falseSink = D.nodes[idx] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hwf_i := hwf.2 idx hi
      rcases hnd : D.nodes.getD idx .falseSink with _ | _ | ⟨v, lo, hi_c⟩
      · simp only [hnd, nodeRank]
        exact ⟨hi, hk, trivial, Or.inl ⟨trivial, hk⟩⟩
      · simp only [hnd, nodeRank]
        exact ⟨hi, hk, trivial, Or.inl ⟨trivial, hk⟩⟩
      · rw [hnd] at hwf_i
        simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf_i
        by_cases hlt : (π.symm v).val < k
        · simp only [hlt, ↓reduceIte]
          let nxt := if x v then hi_c else lo
          have hnxt_lt : nxt < idx := by
            dsimp only [nxt]; cases x v <;> [exact hwf_i.1; exact hwf_i.2]
          obtain ⟨hr_lt, hr_rk, hr_ev, hr_src⟩ :=
            ih nxt (Nat.lt_trans hnxt_lt hi) (Nat.lt_of_lt_of_le hnxt_lt (Nat.le_of_lt_succ hlt_f))
          refine ⟨hr_lt, hr_rk, ?_, ?_⟩
          · rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 idx hi), hnd]
            dsimp only [OBDDNode.evalStep]
            rw [← hr_ev]
            dsimp only [nxt]
            cases x v <;> rfl
          · refine Or.inr ?_
            rcases hr_src with ⟨heq_r, _⟩ | hpar
            · refine ⟨.branch v lo hi_c, ?_, v, lo, hi_c, rfl, hlt, ?_⟩
              · rw [← hnd, hget]; exact List.getElem_mem hi
              · rw [heq_r]; dsimp only [nxt]
                cases hxv : x v <;> simp
            · exact hpar
        · simp only [hlt, ↓reduceIte, hnd, nodeRank]
          have hrk : k ≤ (π.symm v).val := Nat.le_of_not_lt hlt
          exact ⟨hi, hrk, trivial, Or.inl ⟨trivial, hrk⟩⟩

/-- `walkToCut π D k x` always lands inside `obddCutNodes π D k` when `k ≤ m`. -/
theorem walkToCut_mem_obddCutNodes {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) {k : Nat} (hk : k ≤ m) (x : Assignment m) :
    walkToCut π D k x ∈ obddCutNodes π D k := by
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  obtain ⟨hr_lt, hr_rk, _, hr_src⟩ :=
    walkToCutStep_spec hord hk x D.nodes.length D.root hwf.1 hwf.1
  simp only [walkToCut, obddCutNodes, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨hr_lt, hr_rk, ?_⟩
  rcases hr_src with ⟨heq, _⟩ | ⟨p_nd, hp_mem, v, lo, hi_c, rfl, hlt, hchild⟩
  · exact Or.inl heq
  · refine Or.inr ⟨.branch v lo hi_c, hp_mem, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hlt, hchild⟩

private theorem walkToCutStep_congr_lt {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (k : Nat) {x₁ x₂ : Assignment m} (hagree : ∀ v : Fin m, (π.symm v).val < k → x₁ v = x₂ v) :
    ∀ (fuel idx : Nat),
      walkToCutStep π D k x₁ fuel idx = walkToCutStep π D k x₂ fuel idx
  | 0, _ => rfl
  | fuel + 1, idx => by
      dsimp only [walkToCutStep]
      rcases D.nodes.getD idx .falseSink with _ | _ | ⟨v, lo, hi⟩
      · rfl
      · rfl
      · by_cases hlt : (π.symm v).val < k
        · simp only [hlt, ↓reduceIte, hagree v hlt]
          exact walkToCutStep_congr_lt k hagree fuel _
        · simp only [hlt, ↓reduceIte]

/-- Prefix assignments agreeing below `k` yield the same `walkToCut` target node. -/
theorem walkToCut_splitAssign_left {m : Nat} (π : Equiv.Perm (Fin m)) (D : OBDD m)
    (k : Nat) (a₁ a₂ : Assignment m) :
    walkToCut π D k (splitAssign π k a₁ a₂) = walkToCut π D k a₁ :=
  walkToCutStep_congr_lt k (fun _ hv => splitAssign_lt π k a₁ a₂ hv) D.nodes.length D.root

/-- **Theorem 1 (`obdd_cut_rectangle_decomp`):**
Any `WellOrderedOBDD π D` evaluates `splitAssign π k a₁ a₂` to `true` iff `a₁` routes to some cut
node `r ∈ obddCutNodes π D k` (where `|obddCutNodes π D k| ≤ obddWidth π D ≤ D.size`) from which
suffix assignment `a₂` evaluates to `true`. Moreover, distinct cut nodes `r` correspond to pairwise
disjoint left fibers. -/
theorem obdd_cut_rectangle_decomp {m : Nat} {π : Equiv.Perm (Fin m)} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) {k : Nat} (hk : k ≤ m)
    (a₁ a₂ : Assignment m) :
    evalOBDD D (splitAssign π k a₁ a₂) = true ↔
      ∃ r ∈ obddCutNodes π D k,
        walkToCut π D k a₁ = r ∧ (evalOBDDNodes a₂ D.nodes []).getD r false = true := by
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  obtain ⟨hr_lt, hr_rk, hr_ev, _⟩ :=
    walkToCutStep_spec hord hk (splitAssign π k a₁ a₂) D.nodes.length D.root hwf.1 hwf.1
  have hcut : walkToCut π D k (splitAssign π k a₁ a₂) = walkToCut π D k a₁ :=
    walkToCut_splitAssign_left π D k a₁ a₂
  change walkToCut π D k (splitAssign π k a₁ a₂) < D.nodes.length at hr_lt
  change k ≤ nodeRank π (D.nodes.getD (walkToCut π D k (splitAssign π k a₁ a₂)) .falseSink) at hr_rk
  change (evalOBDDNodes (splitAssign π k a₁ a₂) D.nodes []).getD D.root false =
      (evalOBDDNodes (splitAssign π k a₁ a₂) D.nodes []).getD
        (walkToCut π D k (splitAssign π k a₁ a₂)) false at hr_ev
  rw [hcut] at hr_lt hr_rk hr_ev
  have hsuf : (evalOBDDNodes (splitAssign π k a₁ a₂) D.nodes []).getD (walkToCut π D k a₁) false =
      (evalOBDDNodes a₂ D.nodes []).getD (walkToCut π D k a₁) false :=
    evalOBDDNodes_eq_of_agree_ge_rank (hord := hord) (walkToCut π D k a₁) hr_lt fun w hw =>
      splitAssign_ge π k a₁ a₂ (Nat.le_trans hr_rk hw)
  constructor
  · intro hev
    refine ⟨walkToCut π D k a₁, walkToCut_mem_obddCutNodes hord hk a₁, rfl, ?_⟩
    dsimp only [evalOBDD] at hev
    rw [hr_ev, hsuf] at hev
    exact hev
  · rintro ⟨r, _, rfl, hre⟩
    dsimp only [evalOBDD]
    rw [hr_ev, hsuf]
    exact hre

/-! ### Transparent Layered DFA-to-OBDD Compiler with Exact Width Bound `≤ S` -/

private def layeredSinkNodes (m S : Nat) (accept : Fin S → Bool) : List (OBDDNode m) :=
  (List.finRange S).map fun s => if accept s then .trueSink else .falseSink

private def layeredLayerNodes {m S : Nat} (π : Equiv.Perm (Fin m))
    (step : Fin m → Fin S → Bool → Fin S) (lvl : Fin m) (childBase : Nat) :
    List (OBDDNode m) :=
  (List.finRange S).map fun s =>
    .branch (π lvl) (childBase + (step lvl s false).val) (childBase + (step lvl s true).val)

private def layeredBuildNodes {m S : Nat} (π : Equiv.Perm (Fin m)) (accept : Fin S → Bool)
    (step : Fin m → Fin S → Bool → Fin S) : Nat → List (OBDDNode m)
  | 0 => layeredSinkNodes m S accept
  | r + 1 =>
      let prev := layeredBuildNodes π accept step r
      if hl : m - 1 - r < m then
        prev ++ layeredLayerNodes π step ⟨m - 1 - r, hl⟩ (r * S)
      else
        prev

/-- Transparent `S`-state layered DFA-to-`π`-OBDD compiler matching `dfaToOBDD` and exposing exact
layer structure for `obddWidth ≤ S` proofs. -/
def layeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (S : Nat) (_hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) : OBDD m :=
  { nodes := layeredBuildNodes π accept step m
    root := m * S + init.val }

private theorem layeredBuildNodes_length {m S : Nat} (π : Equiv.Perm (Fin m))
    (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    ∀ r : Nat, r ≤ m → (layeredBuildNodes π accept step r).length = (r + 1) * S
  | 0, _ => by
      simp [layeredBuildNodes, layeredSinkNodes, List.length_map, List.length_finRange]
  | r + 1, hr => by
      have hl : m - 1 - r < m := by omega
      simp only [layeredBuildNodes, hl, ↓reduceDIte, List.length_append,
        layeredBuildNodes_length π accept step r (by omega),
        layeredLayerNodes, List.length_map, List.length_finRange]
      exact (Nat.succ_mul (r + 1) S).symm

/-- Exact node count `(m + 1) * S` of `layeredOBDD`. -/
@[simp] theorem layeredOBDD_size {m : Nat} (π : Equiv.Perm (Fin m)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    (layeredOBDD π S hS init accept step).size = (m + 1) * S :=
  layeredBuildNodes_length π accept step m (Nat.le_refl m)

private theorem layeredBuildNodes_getD_sink {m S : Nat} (π : Equiv.Perm (Fin m))
    (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    ∀ (r : Nat), r ≤ m → ∀ (s : Fin S),
      (layeredBuildNodes π accept step r).getD s.val .falseSink =
        (if accept s then .trueSink else .falseSink)
  | 0, _, s => by
      simp [layeredBuildNodes, layeredSinkNodes, List.getD_eq_getElem?_getD,
        List.getElem_finRange]
  | r + 1, hr, s => by
      have hl : m - 1 - r < m := by omega
      have hlen := layeredBuildNodes_length π accept step r (by omega)
      have hslt : s.val < (layeredBuildNodes π accept step r).length := by
        rw [hlen]; exact Nat.lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_left S (Nat.succ_pos r))
      simp only [layeredBuildNodes, hl, ↓reduceDIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hslt]
      simpa only [List.getD_eq_getElem?_getD] using
        layeredBuildNodes_getD_sink π accept step r (by omega) s

private theorem layeredBuildNodes_getD_layer {m S : Nat} (π : Equiv.Perm (Fin m))
    (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    ∀ (r : Nat) (hr : r ≤ m) (k : Nat) (hk1 : 1 ≤ k) (hkr : k ≤ r) (s : Fin S),
      let hl : m - k < m := by omega
      (layeredBuildNodes π accept step r).getD (k * S + s.val) .falseSink =
        .branch (π ⟨m - k, hl⟩) ((k - 1) * S + (step ⟨m - k, hl⟩ s false).val)
          ((k - 1) * S + (step ⟨m - k, hl⟩ s true).val)
  | 0, _, _, hk1, hkr, _ => False.elim (by omega)
  | r + 1, hr, k, hk1, hkr, s => by
      have hl0 : m - 1 - r < m := by omega
      have hlen := layeredBuildNodes_length π accept step r (by omega)
      rcases Nat.lt_or_eq_of_le hkr with hklt | rfl
      · have hk_le : k ≤ r := Nat.le_of_lt_succ hklt
        have idx_lt : k * S + s.val < (layeredBuildNodes π accept step r).length := by
          rw [hlen]
          calc k * S + s.val < k * S + S := Nat.add_lt_add_left s.isLt _
            _ = (k + 1) * S := (Nat.succ_mul k S).symm
            _ ≤ (r + 1) * S := Nat.mul_le_mul_right S (Nat.succ_le_succ hk_le)
        simp only [layeredBuildNodes, hl0, ↓reduceDIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left idx_lt]
        simpa only [List.getD_eq_getElem?_getD] using
          layeredBuildNodes_getD_layer π accept step r (by omega) k hk1 hk_le s
      · have hge : (layeredBuildNodes π accept step r).length ≤ (r + 1) * S + s.val := by
          rw [hlen]; exact Nat.le_add_right _ _
        have hsub : (r + 1) * S + s.val - (layeredBuildNodes π accept step r).length = s.val := by
          rw [hlen, Nat.add_sub_cancel_left]
        have heq_lvl : m - (r + 1) = m - 1 - r := by omega
        have hlt_s : s.val < (List.finRange S).length := by rw [List.length_finRange]; exact s.isLt
        have hfin : (⟨m - 1 - r, hl0⟩ : Fin m) = ⟨m - (r + 1), by omega⟩ := Fin.ext heq_lvl.symm
        have hcast : Fin.cast (List.length_finRange) ⟨s.val, hlt_s⟩ = s := Fin.ext rfl
        simp only [layeredBuildNodes, hl0, ↓reduceDIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hge, hsub, layeredLayerNodes, List.getElem?_map,
          List.getElem?_eq_getElem hlt_s, List.getElem_finRange, hcast, hfin,
          Option.map_some, Option.getD_some, Nat.add_sub_cancel]

/-- `layeredOBDD` always satisfies `WellOrderedOBDD π`. -/
theorem wellOrdered_layeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    WellOrderedOBDD π (layeredOBDD π S hS init accept step) = true := by
  rw [wellOrderedOBDD_iff]
  have hlen := layeredBuildNodes_length π accept step m (Nat.le_refl m)
  refine ⟨by dsimp only [layeredOBDD]; rw [hlen, Nat.succ_mul]; exact Nat.add_lt_add_left init.isLt _, ?_⟩
  intro i hi
  dsimp only [layeredOBDD] at hi ⊢
  rw [hlen] at hi
  have hq_le : i / S ≤ m := by
    have : i / S < m + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  have hr_lt : i % S < S := Nat.mod_lt i hS
  have hi_eq : i = (i / S) * S + i % S := by rw [Nat.mul_comm (i / S) S, Nat.div_add_mod i S]
  let s : Fin S := ⟨i % S, hr_lt⟩
  cases hq : i / S with
  | zero =>
      have his : i = s.val := by
        calc i = (i / S) * S + i % S := hi_eq
          _ = 0 * S + i % S := by rw [hq]
          _ = s.val := by simp [s]
      rw [his, layeredBuildNodes_getD_sink π accept step m (Nat.le_refl m) s]
      cases accept s <;> rfl
  | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hkm : k' + 1 ≤ m := by rw [← hq]; exact hq_le
      have his : i = (k' + 1) * S + s.val := by
        calc i = (i / S) * S + i % S := hi_eq
          _ = (k' + 1) * S + i % S := by rw [hq]
          _ = (k' + 1) * S + s.val := rfl
      rw [his, layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m) (k' + 1) hk1 hkm s]
      dsimp only [OBDDNode.orderedAt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      let loS := step ⟨m - (k' + 1), by omega⟩ s false
      let hiS := step ⟨m - (k' + 1), by omega⟩ s true
      have hlo_lt : k' * S + loS.val < (k' + 1) * S + s.val := by
        rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left loS.isLt _) (Nat.le_add_right _ _)
      have hhi_lt : k' * S + hiS.val < (k' + 1) * S + s.val := by
        rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiS.isLt _) (Nat.le_add_right _ _)
      have hrk : ∀ cS : Fin S,
          nodeRank π ((layeredBuildNodes π accept step m).getD (k' * S + cS.val) .falseSink) =
            if k' = 0 then m else m - k' := by
        intro cS
        cases k' with
        | zero =>
            simp only [Nat.zero_mul, ↓reduceIte]
            rw [Nat.zero_add, layeredBuildNodes_getD_sink π accept step m (Nat.le_refl m) cS]
            cases accept cS <;> rfl
        | succ k'' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rw [layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m) (k'' + 1)
              (Nat.succ_pos _) (by omega) cS]
            dsimp only [nodeRank]; rw [Equiv.symm_apply_apply]
      have hksub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
      rw [hksub]
      have hlo_rk : nodeRank π (.branch (π ⟨m - (k' + 1), by omega⟩) 0 0) <
          nodeRank π ((layeredBuildNodes π accept step m).getD (k' * S + loS.val) .falseSink) := by
        rw [hrk loS]; dsimp only [nodeRank]; rw [Equiv.symm_apply_apply]
        cases k' with
        | zero => simp; omega
        | succ k'' => simp; omega
      have hhi_rk : nodeRank π (.branch (π ⟨m - (k' + 1), by omega⟩) 0 0) <
          nodeRank π ((layeredBuildNodes π accept step m).getD (k' * S + hiS.val) .falseSink) := by
        rw [hrk hiS]; dsimp only [nodeRank]; rw [Equiv.symm_apply_apply]
        cases k' with
        | zero => simp; omega
        | succ k'' => simp; omega
      exact ⟨⟨⟨hlo_lt, hhi_lt⟩, hlo_rk⟩, hhi_rk⟩

/-- Exact evaluation of `layeredOBDD` equals running the DFA `step` across `Fin m` in order `π`. -/
theorem evalOBDD_layeredOBDD {m : Nat} (π : Equiv.Perm (Fin m)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S)
    (x : Assignment m) :
    evalOBDD (layeredOBDD π S hS init accept step) x =
      accept ((List.finRange m).foldl (fun st lvl => step lvl st (x (π lvl))) init) := by
  let runFrom : Nat → Fin S → Bool := fun k st =>
    ((List.finRange m).drop (m - k)).foldl (fun s lvl => step lvl s (x (π lvl))) st |> accept
  let D := layeredOBDD π S hS init accept step
  have hwf := (WellOrderedOBDD.wellFormed (wellOrdered_layeredOBDD π S hS init accept step)).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  have hlen := layeredBuildNodes_length π accept step m (Nat.le_refl m)
  have hlayer : ∀ (k : Nat) (hk : k ≤ m) (s : Fin S),
      (evalOBDDNodes x D.nodes []).getD (k * S + s.val) false = runFrom k s := by
    intro k
    induction k with
    | zero =>
        intro _ s
        have hi : s.val < D.nodes.length := by
          dsimp only [D, layeredOBDD]; rw [hlen]
          exact Nat.lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_left S (Nat.succ_pos m))
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 s.val hi)]
        dsimp only [D, layeredOBDD, runFrom]
        rw [layeredBuildNodes_getD_sink π accept step m (Nat.le_refl m) s, Nat.sub_zero,
          List.drop_eq_nil_of_le (by rw [List.length_finRange])]
        cases hacc : accept s <;> simp [hacc, OBDDNode.evalStep]
    | succ k ih =>
        intro hk s
        have hi : (k + 1) * S + s.val < D.nodes.length := by
          dsimp only [D, layeredOBDD]; rw [hlen]
          calc (k + 1) * S + s.val < (k + 1) * S + S := Nat.add_lt_add_left s.isLt _
            _ = (k + 2) * S := (Nat.succ_mul (k + 1) S).symm
            _ ≤ (m + 1) * S := Nat.mul_le_mul_right S (Nat.succ_le_succ hk)
        have hl : m - (k + 1) < m := by omega
        rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 _ hi)]
        have hnd : D.nodes.getD ((k + 1) * S + s.val) .falseSink =
            .branch (π ⟨m - (k + 1), hl⟩) (k * S + (step ⟨m - (k + 1), hl⟩ s false).val)
              (k * S + (step ⟨m - (k + 1), hl⟩ s true).val) := by
          simpa only [D, layeredOBDD, Nat.add_sub_cancel] using
            layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m) (k + 1) (Nat.succ_pos k) hk s
        rw [hnd]
        dsimp only [OBDDNode.evalStep, runFrom]
        have hlen_fin : m - (k + 1) < (List.finRange m).length := by
          rw [List.length_finRange]; exact hl
        have hdrop : (List.finRange m).drop (m - (k + 1)) =
            ⟨m - (k + 1), hl⟩ :: (List.finRange m).drop (m - k) := by
          have hd := List.drop_eq_getElem_cons hlen_fin
          rw [List.getElem_finRange] at hd
          have heq_sub : m - (k + 1) + 1 = m - k := by omega
          simpa [heq_sub] using hd
        rw [hdrop, List.foldl_cons]
        cases hx : x (π ⟨m - (k + 1), hl⟩) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ih (by omega) _
  have hroot := hlayer m (Nat.le_refl m) init
  simpa only [D, layeredOBDD, runFrom, Nat.sub_self, List.drop_zero, evalOBDD] using hroot

/-- **Width Bound for `layeredOBDD`:** Every cut width and the full OBDD width of
`layeredOBDD π S hS init accept step` is at most `S`. -/
theorem layeredOBDD_obddWidth_le {m : Nat} (π : Equiv.Perm (Fin m)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin m → Fin S → Bool → Fin S) :
    obddWidth π (layeredOBDD π S hS init accept step) ≤ S := by
  dsimp only [obddWidth]
  refine foldr_max_le _ ?_
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hk
  have hkm : k ≤ m := Nat.le_of_lt_succ hk
  let D := layeredOBDD π S hS init accept step
  have hlen : D.nodes.length = (m + 1) * S := layeredOBDD_size π S hS init accept step
  by_cases hk0 : k = 0
  · subst hk0
    have hsub : ∀ r ∈ obddCutNodes π D 0, r ∈ [D.root] := by
      intro r hr
      simp only [obddCutNodes, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
      rcases hr.2.2 with rfl | ⟨pnd, _, hbr⟩
      · exact List.mem_singleton.mpr rfl
      · rcases pnd with _ | _ | ⟨v, lo, hi⟩
        · cases hbr
        · cases hbr
        · exfalso
          have hlt := of_decide_eq_true (Bool.and_eq_true_iff.mp hbr).1
          exact Nat.not_lt_zero _ hlt
    have := nodup_length_le_fold (obddCutNodes π D 0) [D.root] (obddCutNodes_nodup π D 0) hsub
    simpa [obddCutWidth] using Nat.le_trans this hS
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hm1 : 1 ≤ m := Nat.le_trans hk1 hkm
    let layerList : List Nat := (List.range S).map fun s => (m - k) * S + s
    have hsub : ∀ r ∈ obddCutNodes π D k, r ∈ layerList := by
      intro r hr
      simp only [obddCutNodes, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
      obtain ⟨hr_lt, hr_rk, hr_src⟩ := hr
      rcases hr_src with hroot | ⟨p_nd, hp_mem, hbr⟩
      · exfalso
        rw [hroot] at hr_rk
        have hnd_root : D.nodes.getD D.root .falseSink =
            .branch (π ⟨0, hm1⟩) ((m - 1) * S + (step ⟨0, hm1⟩ init false).val)
              ((m - 1) * S + (step ⟨0, hm1⟩ init true).val) := by
          dsimp only [D, layeredOBDD]
          have h0 : m - m = 0 := Nat.sub_self m
          have hlay := layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m) m hm1
            (Nat.le_refl m) init
          simp only [h0] at hlay
          exact hlay
        rw [hnd_root] at hr_rk
        dsimp only [nodeRank] at hr_rk
        rw [Equiv.symm_apply_apply] at hr_rk
        dsimp only at hr_rk
        omega
      · rcases p_nd with _ | _ | ⟨v, lo, hi⟩
        · cases hbr
        · cases hbr
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
          obtain ⟨hlt_v, hchild⟩ := hbr
          obtain ⟨p_idx, hp_lt, hp_eq⟩ := List.getElem_of_mem hp_mem
          have hp_lt_mul : p_idx < (m + 1) * S := by rw [← hlen]; exact hp_lt
          have hpq_le : p_idx / S ≤ m := by
            have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            omega
          let ps : Fin S := ⟨p_idx % S, Nat.mod_lt p_idx hS⟩
          have hp_eq' : D.nodes.getD p_idx .falseSink = .branch v lo hi := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt] using hp_eq
          cases hpq : p_idx / S with
          | zero =>
              exfalso
              have hpi : p_idx = ps.val := by
                have := Nat.div_add_mod p_idx S
                rw [hpq, Nat.mul_zero, Nat.zero_add] at this
                exact this.symm
              rw [hpi] at hp_eq'
              have hs_nd := layeredBuildNodes_getD_sink π accept step m (Nat.le_refl m) ps
              change (layeredBuildNodes π accept step m).getD ps.val .falseSink = _ at hp_eq'
              rw [hs_nd] at hp_eq'
              cases hacc : accept ps <;> simp [hacc] at hp_eq'
          | succ q' =>
              have hq1 : 1 ≤ q' + 1 := Nat.succ_pos q'
              have hqm : q' + 1 ≤ m := by rw [← hpq]; exact hpq_le
              have hpi : p_idx = (q' + 1) * S + ps.val := by
                have := Nat.div_add_mod p_idx S
                rw [hpq, Nat.mul_comm S (q' + 1)] at this
                exact this.symm
              rw [hpi] at hp_eq'
              have hl_nd := layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m)
                (q' + 1) hq1 hqm ps
              change (layeredBuildNodes π accept step m).getD ((q' + 1) * S + ps.val) .falseSink =
                .branch v lo hi at hp_eq'
              rw [hl_nd] at hp_eq'
              have hinj := OBDDNode.branch.inj hp_eq'
              have hv_eq : v = π ⟨m - (q' + 1), by omega⟩ := hinj.1.symm
              rw [hv_eq, Equiv.symm_apply_apply] at hlt_v
              dsimp only at hlt_v
              have hq_gt : m - k < q' + 1 := by omega
              rcases hchild with hlo_eq | hhi_eq
              · have hr_eq : r = q' * S + (step ⟨m - (q' + 1), by omega⟩ ps false).val := by
                  rw [← hlo_eq, ← hinj.2.1, Nat.add_sub_cancel]
                have hq'_eq : q' = m - k := by
                  by_cases hqz : q' = 0
                  · have : m - k < 1 := by rw [hqz] at hq_gt; exact hq_gt
                    omega
                  · obtain ⟨q'', hqq⟩ := Nat.exists_eq_succ_of_ne_zero hqz
                    have hr_rk' := hr_rk
                    have hnd_r := layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m)
                      (q'' + 1) (Nat.succ_pos _) (by omega)
                      (step ⟨m - (q'' + 1 + 1), by omega⟩ ps false)
                    have hstep_eq : q' * S + (step ⟨m - (q' + 1), by omega⟩ ps false).val =
                        (q'' + 1) * S + (step ⟨m - (q'' + 1 + 1), by omega⟩ ps false).val := by
                      have h1 : q' * S = (q'' + 1) * S := congrArg (· * S) hqq
                      have hfin : (⟨m - (q' + 1), by omega⟩ : Fin m) =
                          ⟨m - (q'' + 1 + 1), by omega⟩ := by
                        apply Fin.ext; dsimp only; rw [hqq]
                      rw [h1, hfin]
                    have hr_eq' : r = (q'' + 1) * S +
                        (step ⟨m - (q'' + 1 + 1), by omega⟩ ps false).val := by
                      rw [hr_eq, hstep_eq]
                    dsimp only [D, layeredOBDD] at hr_rk'
                    rw [hr_eq', hnd_r] at hr_rk'
                    dsimp only [nodeRank] at hr_rk'
                    rw [Equiv.symm_apply_apply] at hr_rk'
                    dsimp only at hr_rk'
                    omega
                rw [hr_eq, show q' * S = (m - k) * S from congrArg (· * S) hq'_eq]
                exact List.mem_map.mpr
                  ⟨(step ⟨m - (q' + 1), by omega⟩ ps false).val,
                    List.mem_range.mpr (step ⟨m - (q' + 1), by omega⟩ ps false).isLt, rfl⟩
              · have hr_eq : r = q' * S + (step ⟨m - (q' + 1), by omega⟩ ps true).val := by
                  rw [← hhi_eq, ← hinj.2.2, Nat.add_sub_cancel]
                have hq'_eq : q' = m - k := by
                  by_cases hqz : q' = 0
                  · have : m - k < 1 := by rw [hqz] at hq_gt; exact hq_gt
                    omega
                  · obtain ⟨q'', hqq⟩ := Nat.exists_eq_succ_of_ne_zero hqz
                    have hr_rk' := hr_rk
                    have hnd_r := layeredBuildNodes_getD_layer π accept step m (Nat.le_refl m)
                      (q'' + 1) (Nat.succ_pos _) (by omega)
                      (step ⟨m - (q'' + 1 + 1), by omega⟩ ps true)
                    have hstep_eq : q' * S + (step ⟨m - (q' + 1), by omega⟩ ps true).val =
                        (q'' + 1) * S + (step ⟨m - (q'' + 1 + 1), by omega⟩ ps true).val := by
                      have h1 : q' * S = (q'' + 1) * S := congrArg (· * S) hqq
                      have hfin : (⟨m - (q' + 1), by omega⟩ : Fin m) =
                          ⟨m - (q'' + 1 + 1), by omega⟩ := by
                        apply Fin.ext; dsimp only; rw [hqq]
                      rw [h1, hfin]
                    have hr_eq' : r = (q'' + 1) * S +
                        (step ⟨m - (q'' + 1 + 1), by omega⟩ ps true).val := by
                      rw [hr_eq, hstep_eq]
                    dsimp only [D, layeredOBDD] at hr_rk'
                    rw [hr_eq', hnd_r] at hr_rk'
                    dsimp only [nodeRank] at hr_rk'
                    rw [Equiv.symm_apply_apply] at hr_rk'
                    dsimp only at hr_rk'
                    omega
                rw [hr_eq, show q' * S = (m - k) * S from congrArg (· * S) hq'_eq]
                exact List.mem_map.mpr
                  ⟨(step ⟨m - (q' + 1), by omega⟩ ps true).val,
                    List.mem_range.mpr (step ⟨m - (q' + 1), by omega⟩ ps true).isLt, rfl⟩
    have := nodup_length_le_fold (obddCutNodes π D k) layerList (obddCutNodes_nodup π D k) hsub
    simpa [obddCutWidth, layerList, List.length_map, List.length_range] using this

/-! ## Section 2: Symbolic QBF OBDD Proof Calculi & Proposition 1 (Soundness) -/

/-- Variable support predicate on `Fin m` allowing variables in `Φ.qprefix` up to `levelOf u`
(inclusive iff `allowSelf = true`). -/
def isAllowedVarBefore (Φ : PCNF) (u : Nat) (allowSelf : Bool) (w : Nat) : Bool :=
  decide (w ∈ prefixVars Φ.qprefix) &&
    if allowSelf then decide (levelOf Φ.qprefix w ≤ levelOf Φ.qprefix u)
    else decide (levelOf Φ.qprefix w < levelOf Φ.qprefix u)

/-- Computable check that `D` is semantically independent of all variables outside `S`. -/
def obddOnlyDepsIn {m : Nat} (π : Equiv.Perm (Fin m)) (S : Fin m → Bool) (D : OBDD m) : Bool :=
  (List.finRange m).all fun w => S w || obddSemIndepVar π D w

/-- Semantic invariance property stating `D` ignores all coordinates outside `S`. -/
def OBDDOnlyDepsIn {m : Nat} (S : Fin m → Bool) (D : OBDD m) : Prop :=
  ∀ w : Fin m, S w = false → ∀ (x : Assignment m) (b : Bool),
    evalOBDD D (Function.update x w b) = evalOBDD D x

/-- Soundness of the computable `obddOnlyDepsIn` check against `OBDDOnlyDepsIn`. -/
theorem obddOnlyDepsIn_imp {m : Nat} {π : Equiv.Perm (Fin m)} {S : Fin m → Bool} {D : OBDD m}
    (hord : WellOrderedOBDD π D = true) (hchk : obddOnlyDepsIn π S D = true) :
    OBDDOnlyDepsIn S D := by
  intro w hw
  simp only [obddOnlyDepsIn, List.all_eq_true, Bool.or_eq_true] at hchk
  have hmem := hchk w (List.mem_finRange w)
  rw [hw] at hmem
  rcases hmem with habs | hind
  · cases habs
  · exact (obddSemIndepVar_iff hord w).mp hind

/-- `OBDDOnlyDepsIn` is invariant under substituting semantically equivalent OBDDs. -/
theorem obddOnlyDepsIn_of_equiv {m : Nat} {S : Fin m → Bool} {D₁ D₂ : OBDD m}
    (h1 : OBDDOnlyDepsIn S D₁) (heq : ∀ x, evalOBDD D₂ x = evalOBDD D₁ x) :
    OBDDOnlyDepsIn S D₂ := by
  intro w hw x b
  rw [heq, heq, h1 w hw x b]

/-- Universal variable restriction preserves `OBDDOnlyDepsIn` while removing `u` from support. -/
theorem obddOnlyDepsIn_univ_elim {m : Nat} {Φ : PCNF} {u : Nat} (hu_quant : quantOf Φ.qprefix u = some .univ)
    (hu : u < m) {cVal : Bool} {D₁ D : OBDD m}
    (h1 : OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u true w.val) D₁)
    (heq : ∀ x : Assignment m, evalOBDD D x = evalOBDD D₁ (Function.update x ⟨u, hu⟩ cVal)) :
    OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u false w.val) D := by
  intro w hw x b
  rw [heq, heq]
  by_cases hwu : w = ⟨u, hu⟩
  · subst hwu
    rw [Function.update_idem]
  · have hwn : w.val ≠ u := fun h => hwu (Fin.ext h)
    have hnot : isAllowedVarBefore Φ u true w.val = false := by
      dsimp only [isAllowedVarBefore] at hw ⊢
      cases hmem : decide (w.val ∈ prefixVars Φ.qprefix)
      · rfl
      · have hw_mem : w.val ∈ prefixVars Φ.qprefix := of_decide_eq_true hmem
        have hu_mem : u ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu_quant
        simp only [hmem, ↓reduceIte, Bool.true_and, decide_eq_false_iff_not,
          Bool.false_eq_true] at hw ⊢
        intro hle
        apply hw
        refine Nat.lt_of_le_of_ne hle fun heq_lvl => hwn ?_
        exact levelOf_inj_of_nodup Φ.wf_prefix hw_mem hu_mem heq_lvl
    rw [Function.update_comm hwu, h1 w hnot]

/-- Proof step in fixed-order `OBDD(∧, ∀)` (`QOBDDConjProof`). -/
inductive QOBDDConjStep (m : Nat) where
  | axiomClause (c : QClause) (obdd : OBDD m)
  | conjImplies (i j : Nat) (obdd : OBDD m)
  | univRed (i u : Nat) (cVal : Bool) (obdd : OBDD m)
  deriving DecidableEq, Repr

/-- Derived OBDD line of a `QOBDDConjStep`. -/
def QOBDDConjStep.obdd {m : Nat} : QOBDDConjStep m → OBDD m
  | .axiomClause _ D => D
  | .conjImplies _ _ D => D
  | .univRed _ _ _ D => D

/-- Polynomial-time step verifier for `OBDD(∧, ∀)`. -/
def QOBDDConjStep.isValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (prev : List (OBDD m)) : QOBDDConjStep m → Bool
  | .axiomClause c D =>
      decide (c ∈ Φ.matrix) && WellOrderedOBDD π D &&
        obddImplies π (clauseOBDD π (qClauseToClause m c)) D
  | .conjImplies i j D =>
      match prev[i]?, prev[j]? with
      | some D₁, some D₂ => WellOrderedOBDD π D && obddImpliesPair π D₁ D₂ D
      | _, _ => false
  | .univRed i u cVal D =>
      match prev[i]? with
      | some D₁ =>
          if hu : u < m then
            (quantOf Φ.qprefix u == some .univ) &&
            WellOrderedOBDD π D &&
            obddOnlyDepsIn π (fun w : Fin m => isAllowedVarBefore Φ u true w.val) D₁ &&
            obddEquivSameOrder π D (obddRestrict ⟨u, hu⟩ cVal D₁)
          else false
      | none => false

/-- Sequential step validator for `OBDD(∧, ∀)`. -/
def qobddConjStepsValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (prev : List (OBDD m)) : List (QOBDDConjStep m) → Bool
  | [] => true
  | s :: ss => s.isValid Φ m π prev && qobddConjStepsValid Φ m π (prev ++ [s.obdd]) ss

/-- Valid fixed-order `OBDD(∧, ∀)` refutation of `Φ` under variable order `π`. -/
structure QOBDDConjProof (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) where
  steps : List (QOBDDConjStep m)
  valid : qobddConjStepsValid Φ m π [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst m

/-- Total OBDD size (`∑ |D_k|`) of a `QOBDDConjProof`. -/
def QOBDDConjProof.totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Number of lines in a `QOBDDConjProof`. -/
def QOBDDConjProof.lineCount {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) : Nat :=
  P.steps.length

/-- Maximum OBDD width across all lines in a `QOBDDConjProof`. -/
def QOBDDConjProof.maxWidth {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) : Nat :=
  (P.steps.map (fun s => obddWidth π s.obdd)).foldr max 0

/-- Proof step in fixed-order `OBDD(∧, ∃, ∀)` (`QOBDDProjProof`). -/
inductive QOBDDProjStep (m : Nat) where
  | axiomClause (c : QClause) (obdd : OBDD m)
  | conjImplies (i j : Nat) (obdd : OBDD m)
  | projImplies (i : Nat) (v : Fin m) (obdd : OBDD m)
  | univRed (i u : Nat) (cVal : Bool) (obdd : OBDD m)
  deriving DecidableEq, Repr

/-- Derived OBDD line of a `QOBDDProjStep`. -/
def QOBDDProjStep.obdd {m : Nat} : QOBDDProjStep m → OBDD m
  | .axiomClause _ D => D
  | .conjImplies _ _ D => D
  | .projImplies _ _ D => D
  | .univRed _ _ _ D => D

/-- Polynomial-time step verifier for `OBDD(∧, ∃, ∀)`. -/
def QOBDDProjStep.isValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (prev : List (OBDD m)) : QOBDDProjStep m → Bool
  | .axiomClause c D =>
      decide (c ∈ Φ.matrix) && WellOrderedOBDD π D &&
        obddImplies π (clauseOBDD π (qClauseToClause m c)) D
  | .conjImplies i j D =>
      match prev[i]?, prev[j]? with
      | some D₁, some D₂ => WellOrderedOBDD π D && obddImpliesPair π D₁ D₂ D
      | _, _ => false
  | .projImplies i v D =>
      match prev[i]? with
      | some D₁ => WellOrderedOBDD π D && obddImplies π (obddExists π v D₁) D
      | none => false
  | .univRed i u cVal D =>
      match prev[i]? with
      | some D₁ =>
          if hu : u < m then
            (quantOf Φ.qprefix u == some .univ) &&
            WellOrderedOBDD π D &&
            obddOnlyDepsIn π (fun w : Fin m => isAllowedVarBefore Φ u true w.val) D₁ &&
            obddEquivSameOrder π D (obddRestrict ⟨u, hu⟩ cVal D₁)
          else false
      | none => false

/-- Sequential step validator for `OBDD(∧, ∃, ∀)`. -/
def qobddProjStepsValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (prev : List (OBDD m)) : List (QOBDDProjStep m) → Bool
  | [] => true
  | s :: ss => s.isValid Φ m π prev && qobddProjStepsValid Φ m π (prev ++ [s.obdd]) ss

/-- Valid fixed-order `OBDD(∧, ∃, ∀)` refutation of `Φ` under variable order `π`. -/
structure QOBDDProjProof (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) where
  steps : List (QOBDDProjStep m)
  valid : qobddProjStepsValid Φ m π [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst m

/-- Total OBDD size (`∑ |D_k|`) of a `QOBDDProjProof`. -/
def QOBDDProjProof.totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Number of lines in a `QOBDDProjProof`. -/
def QOBDDProjProof.lineCount {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) : Nat :=
  P.steps.length

/-- Maximum OBDD width across all lines in a `QOBDDProjProof`. -/
def QOBDDProjProof.maxWidth {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) : Nat :=
  (P.steps.map (fun s => obddWidth π s.obdd)).foldr max 0

/-- Proof step in fixed-order `OBDD(∧, ∃, |=, ∀)` (`QOBDDProof`), including semantic entailment. -/
inductive QOBDDStep (m : Nat) where
  | axiomClause (c : QClause) (obdd : OBDD m)
  | conjImplies (i j : Nat) (obdd : OBDD m)
  | projImplies (i : Nat) (v : Fin m) (obdd : OBDD m)
  | entails (idxs : List Nat) (obdd : OBDD m)
  | univRed (i u : Nat) (cVal : Bool) (obdd : OBDD m)
  deriving DecidableEq, Repr

/-- Derived OBDD line of a `QOBDDStep`. -/
def QOBDDStep.obdd {m : Nat} : QOBDDStep m → OBDD m
  | .axiomClause _ D => D
  | .conjImplies _ _ D => D
  | .projImplies _ _ D => D
  | .entails _ D => D
  | .univRed _ _ _ D => D

/-- Step validity predicate (`Prop`) for `OBDD(∧, ∃, |=, ∀)`. -/
def QOBDDStep.IsValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (prev : List (OBDD m)) : QOBDDStep m → Prop
  | .axiomClause c D =>
      c ∈ Φ.matrix ∧ WellOrderedOBDD π D = true ∧
        ∀ x : Assignment m, evalOBDD (clauseOBDD π (qClauseToClause m c)) x = true → evalOBDD D x = true
  | .conjImplies i j D =>
      ∃ D₁ D₂ : OBDD m, prev[i]? = some D₁ ∧ prev[j]? = some D₂ ∧
        WellOrderedOBDD π D = true ∧
        ∀ x : Assignment m, evalOBDD D₁ x = true → evalOBDD D₂ x = true → evalOBDD D x = true
  | .projImplies i v D =>
      ∃ D₁ : OBDD m, prev[i]? = some D₁ ∧ WellOrderedOBDD π D = true ∧
        ∀ x : Assignment m,
          evalOBDD D₁ (Function.update x v false) = true ∨
            evalOBDD D₁ (Function.update x v true) = true →
          evalOBDD D x = true
  | .entails idxs D =>
      WellOrderedOBDD π D = true ∧ (∀ idx ∈ idxs, idx < prev.length) ∧
        ∀ x : Assignment m,
          (∀ idx ∈ idxs, evalOBDD (prev.getD idx (OBDD.falseConst m)) x = true) →
          evalOBDD D x = true
  | .univRed i u cVal D =>
      ∃ (D₁ : OBDD m) (hu : u < m), prev[i]? = some D₁ ∧ quantOf Φ.qprefix u = some .univ ∧
        WellOrderedOBDD π D = true ∧
        OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u true w.val) D₁ ∧
        ∀ x : Assignment m, evalOBDD D x = evalOBDD D₁ (Function.update x ⟨u, hu⟩ cVal)

/-- Sequential step validity predicate for `OBDD(∧, ∃, |=, ∀)`. -/
def qobddStepsValid (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m)) :
    List (OBDD m) → List (QOBDDStep m) → Prop
  | _, [] => True
  | prev, s :: ss => s.IsValid Φ m π prev ∧ qobddStepsValid Φ m π (prev ++ [s.obdd]) ss

/-- Valid fixed-order `OBDD(∧, ∃, |=, ∀)` refutation of `Φ` under variable order `π`. -/
structure QOBDDProof (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) where
  steps : List (QOBDDStep m)
  valid : qobddStepsValid Φ m π [] steps
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst m

/-- Total OBDD size (`∑ |D_k|`) of a `QOBDDProof`. -/
def QOBDDProof.totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Number of lines in a `QOBDDProof`. -/
def QOBDDProof.lineCount {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) : Nat :=
  P.steps.length

/-- Maximum OBDD width across all lines in a `QOBDDProof`. -/
def QOBDDProof.maxWidth {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) : Nat :=
  (P.steps.map (fun s => obddWidth π s.obdd)).foldr max 0

/-- Every `QOBDDProof` has `maxWidth ≤ totalSize`. -/
theorem QOBDDProof.maxWidth_le_totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) :
    P.maxWidth ≤ P.totalSize := by
  dsimp only [QOBDDProof.maxWidth, QOBDDProof.totalSize]
  refine foldr_max_le _ ?_
  intro w hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
  refine Nat.le_trans (obddWidth_le_size π s.obdd) ?_
  clear hw
  have hle : ∀ (xs : List (QOBDDStep m)) {t : QOBDDStep m},
      t ∈ xs → t.obdd.size ≤ xs.foldl (fun acc st => acc + st.obdd.size) 0 := by
    intro xs
    induction xs with
    | nil => intro t ht; cases ht
    | cons x xs ih =>
        intro t ht
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init (fun st : QOBDDStep m => st.obdd.size) xs x.obdd.size]
        rcases List.mem_cons.mp ht with rfl | hrest
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)
  exact hle P.steps hs

/-- Embed an `OBDD(∧, ∀)` step into `OBDD(∧, ∃, ∀)`. -/
def QOBDDConjStep.toProj {m : Nat} : QOBDDConjStep m → QOBDDProjStep m
  | .axiomClause c D => .axiomClause c D
  | .conjImplies i j D => .conjImplies i j D
  | .univRed i u cVal D => .univRed i u cVal D

/-- Embedding a `QOBDDConjStep` into `QOBDDProjStep` preserves its OBDD line. -/
@[simp] theorem QOBDDConjStep.toProj_obdd {m : Nat} (s : QOBDDConjStep m) :
    s.toProj.obdd = s.obdd := by
  cases s <;> rfl

/-- Embed an `OBDD(∧, ∃, ∀)` step into `OBDD(∧, ∃, |=, ∀)`. -/
def QOBDDProjStep.toQOBDD {m : Nat} : QOBDDProjStep m → QOBDDStep m
  | .axiomClause c D => .axiomClause c D
  | .conjImplies i j D => .conjImplies i j D
  | .projImplies i v D => .projImplies i v D
  | .univRed i u cVal D => .univRed i u cVal D

/-- Embedding a `QOBDDProjStep` into `QOBDDStep` preserves its OBDD line. -/
@[simp] theorem QOBDDProjStep.toQOBDD_obdd {m : Nat} (s : QOBDDProjStep m) :
    s.toQOBDD.obdd = s.obdd := by
  cases s <;> rfl

private theorem qobddConjStepsValid_toProj {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)} :
    ∀ (prev : List (OBDD m)) (ss : List (QOBDDConjStep m)),
      qobddConjStepsValid Φ m π prev ss = true →
      qobddProjStepsValid Φ m π prev (ss.map QOBDDConjStep.toProj) = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [qobddConjStepsValid, Bool.and_eq_true] at hv
      have hs : s.toProj.isValid Φ m π prev = true := by
        cases s <;> exact hv.1
      simp only [List.map_cons, qobddProjStepsValid, Bool.and_eq_true, QOBDDConjStep.toProj_obdd]
      exact ⟨hs, qobddConjStepsValid_toProj (prev ++ [s.obdd]) ss hv.2⟩

/-- Embed any `QOBDDConjProof` into `QOBDDProjProof` with identical size, line count, and width. -/
def QOBDDConjProof.toProj {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) :
    QOBDDProjProof Φ m hm π where
  steps := P.steps.map QOBDDConjStep.toProj
  valid := qobddConjStepsValid_toProj [] P.steps P.valid
  nonempty := by simp [P.nonempty]
  last_false := by
    rw [List.getLast_map]
    simp [P.last_false]

private theorem qobddProjStepsValid_toQOBDD {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)} :
    ∀ (prev : List (OBDD m)) (_hwo : ∀ D ∈ prev, WellOrderedOBDD π D = true)
      (ss : List (QOBDDProjStep m)),
      qobddProjStepsValid Φ m π prev ss = true →
      qobddStepsValid Φ m π prev (ss.map QOBDDProjStep.toQOBDD)
  | _, _, [], _ => trivial
  | prev, _hwo, s :: ss, hv => by
      have hwo := _hwo
      simp only [qobddProjStepsValid, Bool.and_eq_true] at hv
      have hs_wo : WellOrderedOBDD π s.obdd = true := by
        cases s with
        | axiomClause c D =>
            simp only [QOBDDProjStep.isValid, Bool.and_eq_true] at hv
            exact hv.1.1.2
        | conjImplies i j D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁ <;> rcases hj : prev[j]? with _ | D₂ <;>
              simp [hi, hj] at hv
            exact hv.1.1
        | projImplies i v D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁ <;> simp [hi] at hv
            exact hv.1.1
        | univRed i u cVal D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · simp [hi] at hv
            · simp only [hi] at hv
              split at hv
              · simp only [Bool.and_eq_true] at hv; exact hv.1.1.1.2
              · cases hv.1
      have hs : s.toQOBDD.IsValid Φ m π prev := by
        cases s with
        | axiomClause c D =>
            simp only [QOBDDProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            refine ⟨hv.1.1.1, hv.1.1.2, ?_⟩
            exact (obddImplies_iff (wellOrdered_clauseOBDD π _) hv.1.1.2).2.mp hv.1.2
        | conjImplies i j D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · simp [hi] at hv
            · rcases hj : prev[j]? with _ | D₂
              · simp [hi, hj] at hv
              · simp only [hi, hj, Bool.and_eq_true] at hv
                have hwo1 := hwo D₁ (List.mem_of_getElem? hi)
                have hwo2 := hwo D₂ (List.mem_of_getElem? hj)
                exact ⟨D₁, D₂, hi, hj, hv.1.1,
                  (obddImpliesPair_iff hwo1 hwo2 hv.1.1).2.mp hv.1.2⟩
        | projImplies i v D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · simp [hi] at hv
            · simp only [hi, Bool.and_eq_true] at hv
              have hwo1 := hwo D₁ (List.mem_of_getElem? hi)
              obtain ⟨hwo_ex, _, hev_ex⟩ := obddExists_spec hwo1 v
              have himp := (obddImplies_iff hwo_ex hv.1.1).2.mp hv.1.2
              refine ⟨D₁, hi, hv.1.1, fun x hx => himp x ?_⟩
              rw [hev_ex x, Bool.or_eq_true]
              exact hx
        | univRed i u cVal D =>
            simp only [QOBDDProjStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · simp [hi] at hv
            · simp only [hi] at hv
              split at hv
              · next hu =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hv
                  have hwo1 := hwo D₁ (List.mem_of_getElem? hi)
                  have hwo_r := (wellOrdered_obddRestrict hwo1 ⟨u, hu⟩ cVal).1
                  have heqv := (obddEquivSameOrder_iff hv.1.1.1.2 hwo_r).mp hv.1.2
                  refine ⟨D₁, hu, hi, hv.1.1.1.1, hv.1.1.1.2,
                    obddOnlyDepsIn_imp hwo1 hv.1.1.2, fun x => ?_⟩
                  rw [heqv x, evalOBDD_obddRestrict hwo1 ⟨u, hu⟩ cVal x]
              · cases hv.1
      have hwo' : ∀ D ∈ prev ++ [s.obdd], WellOrderedOBDD π D = true := by
        intro D hD
        rcases List.mem_append.mp hD with h1 | h2
        · exact hwo D h1
        · rw [List.mem_singleton.mp h2]; exact hs_wo
      simp only [List.map_cons, qobddStepsValid, QOBDDProjStep.toQOBDD_obdd]
      exact ⟨hs, qobddProjStepsValid_toQOBDD (prev ++ [s.obdd]) hwo' ss hv.2⟩

/-- Embed any `QOBDDProjProof` into `QOBDDProof` with identical size, line count, and width. -/
def QOBDDProjProof.toQOBDD {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) :
    QOBDDProof Φ m hm π where
  steps := P.steps.map QOBDDProjStep.toQOBDD
  valid := qobddProjStepsValid_toQOBDD [] (fun _ h => by cases h) P.steps P.valid
  nonempty := by simp [P.nonempty]
  last_false := by
    rw [List.getLast_map]
    simp [P.last_false]

/-- Embed any `QOBDDConjProof` into `QOBDDProof` with identical size, line count, and width. -/
def QOBDDConjProof.toQOBDD {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) :
    QOBDDProof Φ m hm π :=
  P.toProj.toQOBDD

/-- Embedding a `QOBDDConjProof` into `QOBDDProjProof` preserves total OBDD size. -/
@[simp] theorem QOBDDConjProof.toProj_totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) :
    P.toProj.totalSize = P.totalSize := by
  simp [QOBDDConjProof.toProj, QOBDDProjProof.totalSize, QOBDDConjProof.totalSize,
    List.foldl_map]

/-- Embedding a `QOBDDConjProof` into `QOBDDProjProof` preserves maximum OBDD width. -/
@[simp] theorem QOBDDConjProof.toProj_maxWidth {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDConjProof Φ m hm π) :
    P.toProj.maxWidth = P.maxWidth := by
  simp [QOBDDConjProof.toProj, QOBDDProjProof.maxWidth, QOBDDConjProof.maxWidth,
    List.map_map, Function.comp_def]

/-- Embedding a `QOBDDProjProof` into `QOBDDProof` preserves total OBDD size. -/
@[simp] theorem QOBDDProjProof.toQOBDD_totalSize {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) :
    P.toQOBDD.totalSize = P.totalSize := by
  simp [QOBDDProjProof.toQOBDD, QOBDDProof.totalSize, QOBDDProjProof.totalSize, List.foldl_map]

/-- Embedding a `QOBDDProjProof` into `QOBDDProof` preserves maximum OBDD width. -/
@[simp] theorem QOBDDProjProof.toQOBDD_maxWidth {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProjProof Φ m hm π) :
    P.toQOBDD.maxWidth = P.maxWidth := by
  simp [QOBDDProjProof.toQOBDD, QOBDDProof.maxWidth, QOBDDProjProof.maxWidth,
    List.map_map, Function.comp_def]

private theorem eval_qobddStep_existStrategy {Φ : PCNF} {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    {π : Equiv.Perm (Fin m)} {E : ExistStrategy Φ} (hE : E.satisfies)
    {prev : List (OBDD m)}
    (hprev : ∀ D ∈ prev, ∀ α : QAssign, evalOBDD D (qAssignToFin (E.playAssign α)) = true)
    {s : QOBDDStep m} (hs : s.IsValid Φ m π prev) :
    ∀ α : QAssign, evalOBDD s.obdd (qAssignToFin (E.playAssign α)) = true := by
  intro α
  cases s with
  | axiomClause c D =>
      rcases hs with ⟨hc, _, himp⟩
      apply himp
      rw [evalOBDD_clauseOBDD]
      have hvars : ∀ l ∈ c, l.var < m := fun l hl =>
        Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hc hl) hm
      rw [eval_qClauseToClause (E.playAssign α) c hvars]
      exact (evalMatrix_eq_true_iff Φ.matrix _).mp (hE α) c hc
  | conjImplies i j D =>
      rcases hs with ⟨D₁, D₂, hi, hj, _, himp⟩
      exact himp _ (hprev D₁ (List.mem_of_getElem? hi) α) (hprev D₂ (List.mem_of_getElem? hj) α)
  | projImplies i v D =>
      rcases hs with ⟨D₁, hi, _, himp⟩
      apply himp
      have hx := hprev D₁ (List.mem_of_getElem? hi) α
      have hself : Function.update (qAssignToFin (E.playAssign α)) v
          (qAssignToFin (E.playAssign α) v) = qAssignToFin (E.playAssign α) := by
        funext w; by_cases hw : w = v
        · subst hw; exact Function.update_self _ _ _
        · exact Function.update_of_ne hw _ _
      cases hval : (qAssignToFin (E.playAssign α) v : Bool) with
      | false =>
          left
          rw [hval] at hself
          rw [hself]
          exact hx
      | true =>
          right
          rw [hval] at hself
          rw [hself]
          exact hx
  | entails idxs D =>
      rcases hs with ⟨_, hlt, himp⟩
      apply himp
      intro idx hidx
      have hidx_lt := hlt idx hidx
      have hget : prev.getD idx (OBDD.falseConst m) = prev[idx] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
      rw [hget]
      exact hprev prev[idx] (List.getElem_mem hidx_lt) α
  | univRed i u cVal D =>
      rcases hs with ⟨D₁, hu, hi, hqu, _, hind₁, heqD⟩
      let α' : QAssign := updateAssign α u cVal
      have h1 := hprev D₁ (List.mem_of_getElem? hi) α'
      have htau_u : E.playAssign α' u = cVal := by
        simp [ExistStrategy.playAssign, hqu, α']
      have hupd_eq : Function.update (qAssignToFin (E.playAssign α')) ⟨u, hu⟩ cVal =
          qAssignToFin (E.playAssign α') := by
        funext v; by_cases hv : v = ⟨u, hu⟩
        · subst hv; simp [qAssignToFin, htau_u]
        · exact Function.update_of_ne hv _ _
      have hindD : OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u false w.val) D :=
        obddOnlyDepsIn_univ_elim hqu hu hind₁ heqD
      have hagree : ∀ v : Fin m, isAllowedVarBefore Φ u false v.val = true →
          qAssignToFin (E.playAssign α) v = qAssignToFin (E.playAssign α') v := by
        intro v hv
        simp only [isAllowedVarBefore, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hv
        have hv_ne : v.val ≠ u := fun heq => by
          have hlt := hv.2; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
        dsimp only [qAssignToFin, ExistStrategy.playAssign]
        cases hqv : quantOf Φ.qprefix v.val with
        | none =>
            simp [α', hv_ne]
        | some q =>
            cases q with
            | univ =>
                simp [α', hv_ne]
            | exist =>
                simp only [beq_self_eq_true, ↓reduceIte]
                refine E.respects_prefix v.val hqv α α' fun u' hqu' hlt_u' => ?_
                have hu'_ne : u' ≠ u := fun heq => by
                  have := Nat.lt_trans hlt_u' hv.2
                  rw [heq] at this; exact Nat.lt_irrefl _ this
                simp [α', hu'_ne]
      dsimp only [QOBDDStep.obdd]
      rw [evalOBDD_eq_of_indep_outside _ hindD hagree, heqD, hupd_eq]
      exact h1

/-- If `E : ExistStrategy Φ` satisfies `Φ.matrix`, then `E` satisfies every line in any valid
`QOBDD` derivation prefix. -/
theorem qobdd_all_lines_satisfied_of_existStrategy {Φ : PCNF} {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    {π : Equiv.Perm (Fin m)} {E : ExistStrategy Φ} (hE : E.satisfies) :
    ∀ (prev : List (OBDD m))
      (_hprev : ∀ D ∈ prev, ∀ α : QAssign, evalOBDD D (qAssignToFin (E.playAssign α)) = true)
      (ss : List (QOBDDStep m)),
      qobddStepsValid Φ m π prev ss →
      ∀ s ∈ ss, ∀ α : QAssign, evalOBDD s.obdd (qAssignToFin (E.playAssign α)) = true
  | _, _, [], _, _, hs => by cases hs
  | prev, hprev, s :: ss, hv, t, ht => by
      have hline := eval_qobddStep_existStrategy hm hE hprev hv.1
      rcases List.mem_cons.mp ht with rfl | hrest
      · exact hline
      · refine qobdd_all_lines_satisfied_of_existStrategy hm hE (prev ++ [s.obdd]) ?_ ss hv.2 t hrest
        intro D hD
        rcases List.mem_append.mp hD with h1 | h2
        · exact hprev D h1
        · rw [List.mem_singleton.mp h2]; exact hline

/-- **Proposition 1 (`qobdd_prefix_sound`):** For every `PCNF` formula `Φ`, if `Φ` is true, then
every prefix of a `QOBDDProof` derivation remains simultaneously satisfiable along `E : ExistStrategy Φ`. -/
theorem qobdd_prefix_conj_true_of_evalPCNF_true {Φ : PCNF} {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    {π : Equiv.Perm (Fin m)} (hΦ : evalPCNF Φ = true)
    (steps : List (QOBDDStep m)) (hv : qobddStepsValid Φ m π [] steps) :
    ∃ E : ExistStrategy Φ, E.satisfies ∧
      ∀ s ∈ steps, ∀ α : QAssign, evalOBDD s.obdd (qAssignToFin (E.playAssign α)) = true := by
  obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy Φ).mp hΦ
  exact ⟨E, hE, qobdd_all_lines_satisfied_of_existStrategy hm hE [] (fun _ h => by cases h) steps hv⟩

/-- **Proposition 1 (`qobdd_sound`):** Every `QOBDDProof` (`OBDD(∧, ∃, |=, ∀)`) refutation
certifies `evalPCNF Φ = false`. -/
theorem qobdd_sound {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m} {π : Equiv.Perm (Fin m)}
    (P : QOBDDProof Φ m hm π) : evalPCNF Φ = false := by
  by_contra htrue
  have hpcnf : evalPCNF Φ = true := by
    cases h : evalPCNF Φ <;> simp_all
  obtain ⟨E, _, hsat⟩ := qobdd_prefix_conj_true_of_evalPCNF_true hm hpcnf P.steps P.valid
  have hlast := hsat (P.steps.getLast P.nonempty) (List.getLast_mem P.nonempty) (fun _ => false)
  rw [P.last_false] at hlast
  cases hlast

/-- Every `QOBDDProjProof` (`OBDD(∧, ∃, ∀)`) refutation certifies `evalPCNF Φ = false`. -/
theorem qobddProj_sound {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m} {π : Equiv.Perm (Fin m)}
    (P : QOBDDProjProof Φ m hm π) : evalPCNF Φ = false :=
  qobdd_sound P.toQOBDD

/-- Every `QOBDDConjProof` (`OBDD(∧, ∀)`) refutation certifies `evalPCNF Φ = false`. -/
theorem qobddConj_sound {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m} {π : Equiv.Perm (Fin m)}
    (P : QOBDDConjProof Φ m hm π) : evalPCNF Φ = false :=
  qobdd_sound P.toQOBDD

/-! ## Section 3: All-Orders `p`-Simulation of `QU-Res` (`Proposition 3`) -/

/-- Deduplicate literals in a `QClause` while preserving membership. -/
def dedupQClause : QClause → QClause
  | [] => []
  | l :: ls => if l ∈ ls then dedupQClause ls else l :: dedupQClause ls

private theorem mem_dedupQClause {l : QLit} : ∀ {c : QClause}, l ∈ dedupQClause c ↔ l ∈ c
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [dedupQClause]
      by_cases hx : x ∈ xs
      · simp only [hx, ↓reduceIte, mem_dedupQClause, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h' <;> assumption⟩
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupQClause]

private theorem nodup_dedupQClause : ∀ (c : QClause), (dedupQClause c).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupQClause]
      by_cases hx : x ∈ xs
      · simp only [hx, ↓reduceIte]; exact nodup_dedupQClause xs
      · simp only [hx, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hmem => hx (mem_dedupQClause.mp hmem), nodup_dedupQClause xs⟩

private theorem length_le_of_nodup_nonTaut (Φ : PCNF) {d : QClause}
    (hnd : d.Nodup) (hnt : isNonTaut d = true)
    (hvars : ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) :
    d.length ≤ (prefixVars Φ.qprefix).length := by
  have hvar_nd : (d.map QLit.var).Nodup := by
    clear hvars
    induction d with
    | nil => exact List.nodup_nil
    | cons l ls ih =>
        obtain ⟨hl_nmem, hls_nd⟩ := List.nodup_cons.mp hnd
        have hnt_ls : isNonTaut ls = true :=
          isNonTaut_of_subset (fun x hx => List.mem_cons_of_mem _ hx) hnt
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hls_nd hnt_ls⟩
        obtain ⟨l', hl', hl'_var⟩ := List.mem_map.mp hmem
        have hl'_ne : l' ≠ l := fun heq => hl_nmem (heq ▸ hl')
        have hl'_comp : l' = { var := l.var, sign := !l.sign } := by
          rcases l with ⟨v, b⟩; rcases l' with ⟨v', b'⟩
          dsimp only at hl'_var; subst hl'_var
          cases b <;> cases b' <;> simp_all
        have hcomp_mem : ({ var := l.var, sign := !l.sign } : QLit) ∈ l :: ls :=
          hl'_comp ▸ List.mem_cons_of_mem _ hl'
        exact nonTaut_no_complementary hnt List.mem_cons_self hcomp_mem
  rw [← List.length_map (f := QLit.var)]
  exact nodup_length_le_fold (d.map QLit.var) (prefixVars Φ.qprefix) hvar_nd fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    exact hvars l hl

private theorem prefixVars_length_le {Φ : PCNF} {m : Nat} (hm : pcnfVarBound Φ ≤ m) :
    (prefixVars Φ.qprefix).length ≤ m := by
  let vs : List Nat := (List.finRange m).map Fin.val
  have hsub : ∀ v ∈ prefixVars Φ.qprefix, v ∈ vs := fun v hv => by
    have hlt : v < m := Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hv) hm
    exact List.mem_map.mpr ⟨⟨v, hlt⟩, List.mem_finRange _, rfl⟩
  calc (prefixVars Φ.qprefix).length ≤ vs.length :=
        nodup_length_le_fold (prefixVars Φ.qprefix) vs Φ.wf_prefix hsub
    _ = m := by simp [vs]

private theorem eval_qClauseToClause_fin {m : Nat} (x : Assignment m) (d : QClause)
    (hvars : ∀ l ∈ d, l.var < m) :
    PigeonholeTreeResolution.Clause.eval (qClauseToClause m d) x =
      QClause.eval d (finToQAssign x) := by
  calc PigeonholeTreeResolution.Clause.eval (qClauseToClause m d) x
      = PigeonholeTreeResolution.Clause.eval (qClauseToClause m d)
          (qAssignToFin (finToQAssign x)) := by rw [qAssignToFin_finToQAssign]
    _ = QClause.eval d (finToQAssign x) := eval_qClauseToClause (finToQAssign x) d hvars

/-- Find a literal in `c` maximizing `levelOf P l.var`. -/
def maxLevelLit (P : Prefix) : QClause → Option QLit
  | [] => none
  | l :: ls =>
      match maxLevelLit P ls with
      | none => some l
      | some r => if levelOf P r.var < levelOf P l.var then some l else some r

private theorem maxLevelLit_mem {P : Prefix} :
    ∀ {c : QClause} {l : QLit}, maxLevelLit P c = some l → l ∈ c
  | [], _, h => by cases h
  | x :: xs, l, h => by
      dsimp only [maxLevelLit] at h
      rcases hrec : maxLevelLit P xs with _ | r <;> rw [hrec] at h
      · cases h; exact List.mem_cons_self
      · by_cases hlt : levelOf P r.var < levelOf P x.var
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
          subst h; exact List.mem_cons_self
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
          subst h; exact List.mem_cons_of_mem _ (maxLevelLit_mem hrec)

private theorem maxLevelLit_cons (P : Prefix) (x : QLit) (xs : List QLit) :
    maxLevelLit P (x :: xs) =
      match maxLevelLit P xs with
      | none => some x
      | some r => if levelOf P r.var < levelOf P x.var then some x else some r := rfl

private theorem maxLevelLit_ne_none_of_ne_nil {P : Prefix} :
    ∀ {xs : List QLit}, xs ≠ [] → maxLevelLit P xs ≠ none
  | [], h => False.elim (h rfl)
  | [_], _ => by simp [maxLevelLit]
  | x :: y :: ys, _ => by
      rw [maxLevelLit_cons]
      have ih := maxLevelLit_ne_none_of_ne_nil (P := P) (xs := y :: ys) (List.cons_ne_nil _ _)
      cases hrec : maxLevelLit P (y :: ys) with
      | none => exact False.elim (ih hrec)
      | some r =>
          by_cases hlt : levelOf P r.var < levelOf P x.var <;> simp [hlt]

private theorem le_maxLevelLit {P : Prefix} :
    ∀ {c : QClause} {lMax : QLit}, maxLevelLit P c = some lMax →
      ∀ l ∈ c, levelOf P l.var ≤ levelOf P lMax.var
  | [], _, h => by cases h
  | [x], lMax, h => by
      dsimp only [maxLevelLit] at h
      cases h
      intro l hl
      rcases List.mem_singleton.mp hl with rfl
      exact Nat.le_refl _
  | x :: y :: ys, lMax, h => by
      rw [maxLevelLit_cons] at h
      have hne := maxLevelLit_ne_none_of_ne_nil (P := P) (xs := y :: ys) (List.cons_ne_nil _ _)
      cases hrec : maxLevelLit P (y :: ys) with
      | none => exact False.elim (hne hrec)
      | some r =>
          rw [hrec] at h
          have ih := le_maxLevelLit hrec
          by_cases hlt : levelOf P r.var < levelOf P x.var
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
            subst h
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hmem
            · exact Nat.le_refl _
            · exact Nat.le_trans (ih l hmem) (Nat.le_of_lt hlt)
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
            subst h
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hmem
            · exact Nat.le_of_not_lt hlt
            · exact ih l hmem

private theorem clauseOBDD_onlyDepsIn_of_le (Φ : PCNF) {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) (u : Nat) (d : QClause)
    (hvars : ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix ∧ levelOf Φ.qprefix l.var ≤ levelOf Φ.qprefix u) :
    obddOnlyDepsIn π (fun w : Fin m => isAllowedVarBefore Φ u true w.val)
      (clauseOBDD π (qClauseToClause m d)) = true := by
  simp only [obddOnlyDepsIn, List.all_eq_true, Bool.or_eq_true]
  intro w _
  cases hallow : isAllowedVarBefore Φ u true w.val with
  | true => exact Or.inl rfl
  | false =>
      right
      refine (obddSemIndepVar_iff (wellOrdered_clauseOBDD π _) w).mpr fun x b => ?_
      have hd_vars : ∀ l ∈ d, l.var < m := fun l hl =>
        Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (hvars l hl).1) hm
      rw [evalOBDD_clauseOBDD, evalOBDD_clauseOBDD,
        eval_qClauseToClause_fin (Function.update x w b) d hd_vars,
        eval_qClauseToClause_fin x d hd_vars]
      apply QClause.eval_congr
      intro l hl
      have hne : l.var ≠ w.val := fun heq => by
        have hok := hvars l hl
        have hal : isAllowedVarBefore Φ u true w.val = true := by
          simp only [isAllowedVarBefore, Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq]
          rw [← heq]; exact hok
        rw [hal] at hallow; cases hallow
      have hfin_ne : (⟨l.var, hd_vars l hl⟩ : Fin m) ≠ w := fun h => hne (congrArg Fin.val h)
      simp [finToQAssign, hd_vars l hl, Function.update_of_ne hfin_ne]

private theorem obddEquiv_clause_univRed {m : Nat} (π : Equiv.Perm (Fin m))
    (d : QClause) (u : Nat) (hu : u < m) (cVal : Bool)
    (hvars : ∀ l ∈ d, l.var < m)
    (hsign : ∀ l ∈ d, l.var = u → l.sign = !cVal) :
    obddEquivSameOrder π
      (clauseOBDD π (qClauseToClause m (d.filter (fun l => decide (l.var ≠ u)))))
      (obddRestrict ⟨u, hu⟩ cVal (clauseOBDD π (qClauseToClause m d))) = true := by
  let d' := d.filter (fun l => decide (l.var ≠ u))
  have hd'_vars : ∀ l ∈ d', l.var < m := fun l hl =>
    hvars l (List.mem_filter.mp hl).1
  have hord_l := wellOrdered_clauseOBDD π (qClauseToClause m d')
  have hord_d := wellOrdered_clauseOBDD π (qClauseToClause m d)
  have hord_r := (wellOrdered_obddRestrict hord_d ⟨u, hu⟩ cVal).1
  rw [obddEquivSameOrder_iff hord_l hord_r]
  intro x
  rw [evalOBDD_obddRestrict hord_d ⟨u, hu⟩ cVal x,
    evalOBDD_clauseOBDD, evalOBDD_clauseOBDD,
    eval_qClauseToClause_fin x d' hd'_vars,
    eval_qClauseToClause_fin (Function.update x ⟨u, hu⟩ cVal) d hvars]
  cases hlhs : QClause.eval d' (finToQAssign x) with
  | true =>
      obtain ⟨l, hl_f, hl_ev⟩ := (QClause.eval_eq_true_iff d' _).mp hlhs
      obtain ⟨hl_d, hl_ne⟩ := List.mem_filter.mp hl_f
      have hne : l.var ≠ u := of_decide_eq_true hl_ne
      symm
      refine (QClause.eval_eq_true_iff d _).mpr ⟨l, hl_d, ?_⟩
      have hfin_ne : (⟨l.var, hvars l hl_d⟩ : Fin m) ≠ ⟨u, hu⟩ := fun h => hne (congrArg Fin.val h)
      simpa [QLit.eval, finToQAssign, hvars l hl_d, Function.update_of_ne hfin_ne] using hl_ev
  | false =>
      symm
      cases hrhs : QClause.eval d (finToQAssign (Function.update x ⟨u, hu⟩ cVal)) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨l, hl_d, hl_ev⟩ := (QClause.eval_eq_true_iff d _).mp hrhs
          by_cases hlu : l.var = u
          · have hs := hsign l hl_d hlu
            dsimp only [QLit.eval] at hl_ev
            simp only [finToQAssign, hvars l hl_d, ↓reduceDIte] at hl_ev
            have hfin_eq : (⟨l.var, hvars l hl_d⟩ : Fin m) = ⟨u, hu⟩ := Fin.ext hlu
            rw [hfin_eq, Function.update_self, hs] at hl_ev
            cases cVal <;> cases hl_ev
          · have hl_f : l ∈ d' := List.mem_filter.mpr ⟨hl_d, decide_eq_true hlu⟩
            have hfin_ne : (⟨l.var, hvars l hl_d⟩ : Fin m) ≠ ⟨u, hu⟩ := fun h => hlu (congrArg Fin.val h)
            have hl_ev' : l.eval (finToQAssign x) = true := by
              simpa [QLit.eval, finToQAssign, hvars l hl_d, Function.update_of_ne hfin_ne] using hl_ev
            have htrue : QClause.eval d' (finToQAssign x) = true :=
              (QClause.eval_eq_true_iff d' _).mpr ⟨l, hl_f, hl_ev'⟩
            rw [htrue] at hlhs; cases hlhs

private theorem obddImplies_clause_resolve {m : Nat} (π : Equiv.Perm (Fin m))
    (piv : Nat) (hpiv : piv < m) (dL dR d : QClause)
    (hntL : isNonTaut dL = true) (hntR : isNonTaut dR = true)
    (hmemL : ({ var := piv, sign := true } : QLit) ∈ dL)
    (hmemR : ({ var := piv, sign := false } : QLit) ∈ dR)
    (hvarsL : ∀ l ∈ dL, l.var < m) (hvarsR : ∀ l ∈ dR, l.var < m)
    (hvarsD : ∀ l ∈ d, l.var < m)
    (hsubL : ∀ l ∈ dL, l ≠ { var := piv, sign := true } → l ∈ d)
    (hsubR : ∀ l ∈ dR, l ≠ { var := piv, sign := false } → l ∈ d) :
    obddImplies π
      (obddExists π ⟨piv, hpiv⟩
        (obddAnd π (clauseOBDD π (qClauseToClause m dL)) (clauseOBDD π (qClauseToClause m dR))))
      (clauseOBDD π (qClauseToClause m d)) = true := by
  have hordL := wellOrdered_clauseOBDD π (qClauseToClause m dL)
  have hordR := wellOrdered_clauseOBDD π (qClauseToClause m dR)
  have hordD := wellOrdered_clauseOBDD π (qClauseToClause m d)
  obtain ⟨hordAnd, _, hevAnd⟩ := obddAnd_spec hordL hordR
  obtain ⟨hordEx, _, hevEx⟩ := obddExists_spec hordAnd ⟨piv, hpiv⟩
  refine (obddImplies_iff hordEx hordD).2.mpr fun x hx => ?_
  rw [hevEx x, Bool.or_eq_true] at hx
  rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x d hvarsD, QClause.eval_eq_true_iff]
  rcases hx with h0 | h1
  · rw [hevAnd, Bool.and_eq_true, evalOBDD_clauseOBDD, eval_qClauseToClause_fin _ dL hvarsL,
      QClause.eval_eq_true_iff] at h0
    obtain ⟨l, hlL, hl_ev⟩ := h0.1
    have hne_piv : l ≠ { var := piv, sign := true } := by
      intro heq
      rw [heq] at hl_ev
      simp [QLit.eval, finToQAssign, hpiv, Function.update_self] at hl_ev
    refine ⟨l, hsubL l hlL hne_piv, ?_⟩
    have hvar : l.var ≠ piv := by
      intro heq
      have hcomp : l = { var := piv, sign := false } := by
        cases hs : l.sign
        · exact match l, heq, hs with | ⟨_, _⟩, rfl, rfl => rfl
        · exfalso; apply hne_piv; exact match l, heq, hs with | ⟨_, _⟩, rfl, rfl => rfl
      exact nonTaut_no_complementary hntL hmemL (hcomp ▸ hlL)
    have hfin_ne : (⟨l.var, hvarsL l hlL⟩ : Fin m) ≠ ⟨piv, hpiv⟩ := fun h => hvar (congrArg Fin.val h)
    simpa [QLit.eval, finToQAssign, hvarsL l hlL, Function.update_of_ne hfin_ne] using hl_ev
  · rw [hevAnd, Bool.and_eq_true, evalOBDD_clauseOBDD, evalOBDD_clauseOBDD,
      eval_qClauseToClause_fin _ dR hvarsR, QClause.eval_eq_true_iff] at h1
    obtain ⟨l, hlR, hl_ev⟩ := h1.2
    have hne_piv : l ≠ { var := piv, sign := false } := by
      intro heq
      rw [heq] at hl_ev
      simp [QLit.eval, finToQAssign, hpiv, Function.update_self] at hl_ev
    refine ⟨l, hsubR l hlR hne_piv, ?_⟩
    have hvar : l.var ≠ piv := by
      intro heq
      have hcomp : l = { var := piv, sign := true } := by
        cases hs : l.sign
        · exfalso; apply hne_piv; exact match l, heq, hs with | ⟨_, _⟩, rfl, rfl => rfl
        · exact match l, heq, hs with | ⟨_, _⟩, rfl, rfl => rfl
      exact nonTaut_no_complementary hntR hmemR (hcomp ▸ hlR)
    have hfin_ne : (⟨l.var, hvarsR l hlR⟩ : Fin m) ≠ ⟨piv, hpiv⟩ := fun h => hvar (congrArg Fin.val h)
    simpa [QLit.eval, finToQAssign, hvarsR l hlR, Function.update_of_ne hfin_ne] using hl_ev

private theorem length_filter_lt_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · rw [hp]; dsimp only [List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le p ys)
      · have ih' := ih hrest
        have hle := List.length_filter_le p ys
        cases hpy : p y
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [↓reduceIte, List.length_cons]; omega

private theorem qobddProjStepsValid_append {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)} :
    ∀ (prev : List (OBDD m)) (s₁ s₂ : List (QOBDDProjStep m)),
      qobddProjStepsValid Φ m π prev s₁ = true →
      qobddProjStepsValid Φ m π (prev ++ s₁.map QOBDDProjStep.obdd) s₂ = true →
      qobddProjStepsValid Φ m π prev (s₁ ++ s₂) = true
  | _, [], _, _, h2 => by simpa using h2
  | prev, s :: ss, s₂, h1, h2 => by
      simp only [qobddProjStepsValid, Bool.and_eq_true, List.cons_append] at h1 h2 ⊢
      refine ⟨h1.1, qobddProjStepsValid_append (prev ++ [s.obdd]) ss s₂ h1.2 ?_⟩
      simpa [List.map_cons, List.append_assoc] using h2

private theorem qobddProjStepsValid_single {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)}
    (prev : List (OBDD m)) (s : QOBDDProjStep m) (hs : s.isValid Φ m π prev = true) :
    qobddProjStepsValid Φ m π prev [s] = true := by
  simp [qobddProjStepsValid, hs]

private structure QUResTrackEntry where
  sub : QClause
  idx : Nat

private theorem clauseOBDD_empty_false {m : Nat} (π : Equiv.Perm (Fin m)) (x : Assignment m) :
    evalOBDD (clauseOBDD π (qClauseToClause m [])) x = false := by
  rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x [] (fun _ h => by cases h)]
  rfl

private def peelUnivStep (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m)) (u baseLen : Nat) :
    Nat → QClause → Nat → List (QOBDDProjStep m) → QClause × Nat × List (QOBDDProjStep m)
  | 0, d, ptr, acc => (d, ptr, acc)
  | fuel + 1, d, ptr, acc =>
      match maxLevelLit Φ.qprefix d with
      | none => (d, ptr, acc)
      | some lMax =>
          if levelOf Φ.qprefix lMax.var < levelOf Φ.qprefix u then
            (d, ptr, acc)
          else
            let d' := d.filter (fun l => decide (l.var ≠ lMax.var))
            let D' := clauseOBDD π (qClauseToClause m d')
            let st : QOBDDProjStep m := .univRed ptr lMax.var (!lMax.sign) D'
            let ptr' := baseLen + acc.length
            peelUnivStep Φ m π u baseLen fuel d' ptr' (acc ++ [st])

private theorem peelUnivStep_spec (Φ : PCNF) {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) (u : Nat) (prev0 : List (OBDD m))
    (_hu_univ : quantOf Φ.qprefix u = some .univ) :
    ∀ (fuel : Nat) (d : QClause) (ptr : Nat) (acc : List (QOBDDProjStep m)),
      d.length ≤ fuel →
      d.Nodup →
      isNonTaut d = true →
      (∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      (∀ l ∈ d, quantOf Φ.qprefix l.var = some .exist →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) →
      ptr < prev0.length + acc.length →
      (prev0 ++ acc.map QOBDDProjStep.obdd).getD ptr (OBDD.falseConst m) =
        clauseOBDD π (qClauseToClause m d) →
      qobddProjStepsValid Φ m π prev0 acc = true →
      let res := peelUnivStep Φ m π u prev0.length fuel d ptr acc
      (∀ l ∈ res.1, l ∈ d) ∧
      res.1.Nodup ∧
      (∀ l ∈ res.1, levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) ∧
      res.2.1 < prev0.length + res.2.2.length ∧
      (prev0 ++ res.2.2.map QOBDDProjStep.obdd).getD res.2.1 (OBDD.falseConst m) =
        clauseOBDD π (qClauseToClause m res.1) ∧
      qobddProjStepsValid Φ m π prev0 res.2.2 = true ∧
      res.2.2.length ≤ acc.length + d.length ∧
      res.2.2.foldl (fun s st => s + st.obdd.size) 0 ≤
        acc.foldl (fun s st => s + st.obdd.size) 0 + d.length * ((m + 1) * 2) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d ptr acc hlen hnd hnt hvars hde hptr hget hval
      have hd_nil : d = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hd_nil
      dsimp only [peelUnivStep]
      refine ⟨fun _ h => h, List.nodup_nil, ?_, hptr, hget, hval, ?_, ?_⟩
      · intro _ h; cases h
      · simp
      · simp
  | succ fuel ih =>
      intro d ptr acc hlen hnd hnt hvars hde hptr hget hval
      cases hmax : maxLevelLit Φ.qprefix d with
      | none =>
          have hd_nil : d = [] := by
            by_contra hne
            exact maxLevelLit_ne_none_of_ne_nil hne hmax
          dsimp only [peelUnivStep]
          rw [hmax]
          dsimp only
          subst hd_nil
          refine ⟨fun _ h => h, List.nodup_nil, ?_, hptr, hget, hval, ?_, ?_⟩
          · intro _ h; cases h
          · simp
          · simp
      | some lMax =>
          by_cases hlt : levelOf Φ.qprefix lMax.var < levelOf Φ.qprefix u
          · dsimp only [peelUnivStep]
            rw [hmax]
            simp only [hlt, ↓reduceIte]
            refine ⟨fun _ h => h, hnd, fun l hl => ?_, hptr, hget, hval, ?_, ?_⟩
            · exact Nat.lt_of_le_of_lt (le_maxLevelLit hmax l hl) hlt
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
          · have hlMax_mem : lMax ∈ d := maxLevelLit_mem hmax
            have hlMax_var_mem : lMax.var ∈ prefixVars Φ.qprefix := hvars lMax hlMax_mem
            have hlMax_qu : quantOf Φ.qprefix lMax.var = some .univ := by
              cases hq : quantOf Φ.qprefix lMax.var with
              | none =>
                  exfalso
                  have his := quantOf_isSome_iff_mem_vars.mpr hlMax_var_mem
                  rw [hq] at his
                  cases his
              | some q =>
                  cases q with
                  | univ => rfl
                  | exist => exact False.elim (hlt (hde lMax hlMax_mem hq))
            have hlMax_lt_m : lMax.var < m :=
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hlMax_var_mem) hm
            let d' := d.filter (fun l => decide (l.var ≠ lMax.var))
            let D' := clauseOBDD π (qClauseToClause m d')
            let st : QOBDDProjStep m := .univRed ptr lMax.var (!lMax.sign) D'
            let ptr' := prev0.length + acc.length
            have hd'_len_lt : d'.length < d.length :=
              length_filter_lt_of_mem hlMax_mem (by simp)
            have hd'_len : d'.length ≤ fuel := by omega
            have hd'_sub : ∀ l ∈ d', l ∈ d := fun l hl => (List.mem_filter.mp hl).1
            have hd'_nd : d'.Nodup := hnd.filter _
            have hd'_nt : isNonTaut d' = true := isNonTaut_of_subset hd'_sub hnt
            have hd'_vars : ∀ l ∈ d', l.var ∈ prefixVars Φ.qprefix := fun l hl =>
              hvars l (hd'_sub l hl)
            have hd'_de : ∀ l ∈ d', quantOf Φ.qprefix l.var = some .exist →
                levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := fun l hl =>
              hde l (hd'_sub l hl)
            have hptr' : ptr' < prev0.length + (acc ++ [st]).length := by
              rw [List.length_append, List.length_singleton]; dsimp only [ptr']; omega
            have hget' : (prev0 ++ (acc ++ [st]).map QOBDDProjStep.obdd).getD ptr'
                (OBDD.falseConst m) = D' := by
              rw [List.map_append, List.map_singleton, ← List.append_assoc]
              have hlen_l : (prev0 ++ acc.map QOBDDProjStep.obdd).length = ptr' := by
                rw [List.length_append, List.length_map]
              rw [List.getD_eq_getElem?_getD, ← hlen_l,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have hst_val : st.isValid Φ m π (prev0 ++ acc.map QOBDDProjStep.obdd) = true := by
              dsimp only [QOBDDProjStep.isValid, st]
              let curPrev := prev0 ++ acc.map QOBDDProjStep.obdd
              have hget_some : curPrev[ptr]? =
                  some (clauseOBDD π (qClauseToClause m d)) := by
                have hlt_cur : ptr < curPrev.length := by
                  dsimp only [curPrev]; rw [List.length_append, List.length_map]; exact hptr
                have hget_c : curPrev[ptr]'hlt_cur = clauseOBDD π (qClauseToClause m d) := by
                  simpa [curPrev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_cur] using hget
                rw [List.getElem?_eq_getElem hlt_cur, hget_c]
              change (match curPrev[ptr]? with
                | some D₁ => _
                | none => false) = true
              rw [hget_some]
              simp only [hlMax_lt_m, ↓reduceDIte, hlMax_qu, beq_self_eq_true, Bool.true_and,
                wellOrdered_clauseOBDD, D', Bool.and_eq_true]
              refine ⟨clauseOBDD_onlyDepsIn_of_le Φ hm π lMax.var d fun l hl =>
                  ⟨hvars l hl, le_maxLevelLit hmax l hl⟩, ?_⟩
              refine obddEquiv_clause_univRed π d lMax.var hlMax_lt_m (!lMax.sign)
                (fun l hl => Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (hvars l hl)) hm)
                fun l hl hvar => ?_
              rw [Bool.not_not]
              cases hs : l.sign
              · cases hms : lMax.sign
                · rfl
                · exfalso
                  have hc_eq : l = { var := lMax.var, sign := !lMax.sign } := by
                    cases l; simp_all
                  exact nonTaut_no_complementary hnt hlMax_mem (hc_eq ▸ hl)
              · cases hms : lMax.sign
                · exfalso
                  have hc_eq : l = { var := lMax.var, sign := !lMax.sign } := by
                    cases l; simp_all
                  exact nonTaut_no_complementary hnt hlMax_mem (hc_eq ▸ hl)
                · rfl
            have hval' : qobddProjStepsValid Φ m π prev0 (acc ++ [st]) = true :=
              qobddProjStepsValid_append prev0 acc [st] hval
                (qobddProjStepsValid_single _ st hst_val)
            have hres_eq : peelUnivStep Φ m π u prev0.length (fuel + 1) d ptr acc =
                peelUnivStep Φ m π u prev0.length fuel d' ptr' (acc ++ [st]) := by
              dsimp only [peelUnivStep]; rw [hmax]; simp only [hlt, ↓reduceIte]; rfl
            obtain ⟨hs1, hs1_nd, hs2, hs3, hs4, hs5, hs6, hs7⟩ :=
              ih d' ptr' (acc ++ [st]) hd'_len hd'_nd hd'_nt hd'_vars hd'_de hptr' hget' hval'
            dsimp only
            rw [hres_eq]
            refine ⟨fun l hl => hd'_sub l (hs1 l hl), hs1_nd, hs2, hs3, hs4, hs5, ?_, ?_⟩
            · rw [List.length_append, List.length_singleton] at hs6
              omega
            · have hacc' : (acc ++ [st]).foldl (fun s t => s + t.obdd.size) 0 =
                  acc.foldl (fun s t => s + t.obdd.size) 0 + (m + 1) * 2 := by
                rw [foldl_add_append]
                simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, st, QOBDDProjStep.obdd, D']
                rw [clauseOBDD_size]
              rw [hacc'] at hs7
              have hmul : (d'.length + 1) * ((m + 1) * 2) ≤ d.length * ((m + 1) * 2) :=
                Nat.mul_le_mul_right _ hd'_len_lt
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at hmul
              omega

private def simStepQURes (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m))
    (tracked : List QUResTrackEntry) (baseLen : Nat) (step : QBFResStep) :
    QUResTrackEntry × List (QOBDDProjStep m) :=
  match step with
  | .axiomClause c =>
      let d := dedupQClause c
      let D := clauseOBDD π (qClauseToClause m d)
      (⟨d, baseLen⟩, [.axiomClause c D])
  | .univRed u idx _ =>
      match tracked[idx]? with
      | none => (⟨[], baseLen⟩, [])
      | some ent =>
          let res := peelUnivStep Φ m π u baseLen ent.sub.length ent.sub ent.idx []
          (⟨res.1, res.2.1⟩, res.2.2)
  | .resolve piv iL iR _ =>
      match tracked[iL]?, tracked[iR]? with
      | some eL, some eR =>
          if ({ var := piv, sign := true } : QLit) ∉ eL.sub then
            (eL, [])
          else if ({ var := piv, sign := false } : QLit) ∉ eR.sub then
            (eR, [])
          else
            let d := dedupQClause
              ((eL.sub.filter (· != { var := piv, sign := true })) ++
               (eR.sub.filter (· != { var := piv, sign := false })))
            let DL := clauseOBDD π (qClauseToClause m eL.sub)
            let DR := clauseOBDD π (qClauseToClause m eR.sub)
            let D := clauseOBDD π (qClauseToClause m d)
            if hpiv : piv < m then
              (⟨d, baseLen + 1⟩,
                [.conjImplies eL.idx eR.idx (obddAnd π DL DR),
                 .projImplies baseLen ⟨piv, hpiv⟩ D])
            else
              (⟨d, baseLen⟩, [])
      | _, _ => (⟨[], baseLen⟩, [])

private def buildSimQURes (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m)) :
    List QUResTrackEntry → List (QOBDDProjStep m) → List QBFResStep →
      List QUResTrackEntry × List (QOBDDProjStep m)
  | tr, em, [] => (tr, em)
  | tr, em, s :: ss =>
      let r := simStepQURes Φ m π tr em.length s
      buildSimQURes Φ m π (tr ++ [r.1]) (em ++ r.2) ss

private theorem buildSimQURes_length (Φ : PCNF) (m : Nat) (π : Equiv.Perm (Fin m)) :
    ∀ (tr : List QUResTrackEntry) (em : List (QOBDDProjStep m)) (ss : List QBFResStep),
      (buildSimQURes Φ m π tr em ss).1.length = tr.length + ss.length
  | _, _, [] => rfl
  | tr, em, s :: ss => by
      dsimp only [buildSimQURes]
      rw [buildSimQURes_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem simQURes_inv (Φ : PCNF) {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) :
    ∀ (prevClauses : List QClause) (tr : List QUResTrackEntry) (em : List (QOBDDProjStep m))
      (ss : List QBFResStep) (hlen : tr.length = prevClauses.length),
      qbfStepsValid true Φ prevClauses ss = true →
      qobddProjStepsValid Φ m π [] em = true →
      (∀ (k : Nat) (hk : k < tr.length),
        let ent := tr[k]
        let c₀ := prevClauses[k]'(hlen ▸ hk)
        (∀ l ∈ ent.sub, l ∈ c₀) ∧
        ent.sub.Nodup ∧
        isNonTaut ent.sub = true ∧
        (∀ l ∈ ent.sub, l.var ∈ prefixVars Φ.qprefix) ∧
        ent.idx < em.length ∧
        (em.getD ent.idx (.axiomClause [] (OBDD.falseConst m))).obdd =
          clauseOBDD π (qClauseToClause m ent.sub)) →
      let out := buildSimQURes Φ m π tr em ss
      qobddProjStepsValid Φ m π [] out.2 = true ∧
      out.1.length = prevClauses.length + ss.length ∧
      (∀ (k : Nat) (hk : k < out.1.length),
        let ent := out.1[k]
        let allC := prevClauses ++ ss.map QBFResStep.clause
        let hkc : k < allC.length := by
          dsimp only [allC, out]
          rw [List.length_append, List.length_map, ← hlen, ← buildSimQURes_length]
          exact hk
        let c₀ := allC[k]'hkc
        (∀ l ∈ ent.sub, l ∈ c₀) ∧
        ent.sub.Nodup ∧
        isNonTaut ent.sub = true ∧
        (∀ l ∈ ent.sub, l.var ∈ prefixVars Φ.qprefix) ∧
        ent.idx < out.2.length ∧
        (out.2.getD ent.idx (.axiomClause [] (OBDD.falseConst m))).obdd =
          clauseOBDD π (qClauseToClause m ent.sub)) ∧
      out.2.length ≤ em.length + (m + 2) * ss.length ∧
      out.2.foldl (fun s st => s + st.obdd.size) 0 ≤
        em.foldl (fun s st => s + st.obdd.size) 0 + 6 * (m + 1) ^ 2 * ss.length := by
  intro prevClauses tr em ss hlen hss hvalid htr
  induction ss generalizing prevClauses tr em with
  | nil =>
      dsimp only [buildSimQURes]
      refine ⟨hvalid, hlen, ?_, Nat.le_refl _, Nat.le_refl _⟩
      intro k hk
      simpa using htr k hk
  | cons s ss ih =>
      simp only [qbfStepsValid, Bool.and_eq_true] at hss
      obtain ⟨hs_val, hss_val⟩ := hss
      let r := simStepQURes Φ m π tr em.length s
      have hstep : qobddProjStepsValid Φ m π (em.map QOBDDProjStep.obdd) r.2 = true ∧
          (∀ l ∈ r.1.sub, l ∈ s.clause) ∧
          r.1.sub.Nodup ∧
          isNonTaut r.1.sub = true ∧
          (∀ l ∈ r.1.sub, l.var ∈ prefixVars Φ.qprefix) ∧
          r.1.idx < (em ++ r.2).length ∧
          ((em ++ r.2).getD r.1.idx (.axiomClause [] (OBDD.falseConst m))).obdd =
            clauseOBDD π (qClauseToClause m r.1.sub) ∧
          r.2.length ≤ m + 2 ∧
          r.2.foldl (fun a st => a + st.obdd.size) 0 ≤ 6 * (m + 1) ^ 2 := by
        cases s with
        | axiomClause c =>
            simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨hc_mem, hc_nt⟩ := hs_val
            dsimp only [simStepQURes, QBFResStep.clause, r]
            let d := dedupQClause c
            let D := clauseOBDD π (qClauseToClause m d)
            have hd_sub : ∀ l ∈ d, l ∈ c := fun l hl => mem_dedupQClause.mp hl
            have hc_sub : ∀ l ∈ c, l ∈ d := fun l hl => mem_dedupQClause.mpr hl
            have hc_vars : ∀ l ∈ c, l.var < m := fun l hl =>
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hc_mem hl) hm
            have hd_vars : ∀ l ∈ d, l.var < m := fun l hl => hc_vars l (hd_sub l hl)
            have himp : obddImplies π (clauseOBDD π (qClauseToClause m c)) D = true := by
              refine (obddImplies_iff (wellOrdered_clauseOBDD π _) (wellOrdered_clauseOBDD π _)).2.mpr
                fun x hx => ?_
              rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x c hc_vars,
                QClause.eval_eq_true_iff] at hx
              rw [evalOBDD_clauseOBDD, eval_qClauseToClause_fin x d hd_vars,
                QClause.eval_eq_true_iff]
              obtain ⟨l, hl, hl_ev⟩ := hx
              exact ⟨l, hc_sub l hl, hl_ev⟩
            have hst : qobddProjStepsValid Φ m π (em.map QOBDDProjStep.obdd)
                [QOBDDProjStep.axiomClause c D] = true := by
              apply qobddProjStepsValid_single
              dsimp only [QOBDDProjStep.isValid]
              simp [hc_mem, D, wellOrdered_clauseOBDD, himp]
            have hidx_lt : em.length < (em ++ [QOBDDProjStep.axiomClause c D]).length := by
              rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
            have hget_em : ((em ++ [QOBDDProjStep.axiomClause c D]).getD em.length
                (.axiomClause [] (OBDD.falseConst m))).obdd = D := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self]
              rfl
            have hsz_le : ([QOBDDProjStep.axiomClause c D]).foldl (fun a st => a + st.obdd.size) 0 ≤
                6 * (m + 1) ^ 2 := by
              simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, QOBDDProjStep.obdd,
                D, clauseOBDD_size]
              nlinarith
            exact ⟨hst, hd_sub, nodup_dedupQClause c, isNonTaut_of_subset hd_sub hc_nt,
              fun l hl => Φ.wf_matrix c hc_mem l (hd_sub l hl), hidx_lt, hget_em,
              by simp, hsz_le⟩
        | univRed u idx c =>
            simp only [QBFResStep.isValid] at hs_val
            rcases hprev_idx : prevClauses[idx]? with _ | c₀
            · rw [hprev_idx] at hs_val; cases hs_val
            · rw [hprev_idx] at hs_val
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
                Bool.not_eq_true', decide_eq_true_eq] at hs_val
              obtain ⟨⟨⟨⟨hu_univ, hc_de⟩, hc_sub_back⟩, _⟩, _⟩ := hs_val
              have hidx_lt_p : idx < prevClauses.length := lt_len_of_getElem? hprev_idx
              have hidx_lt_tr : idx < tr.length := hlen.symm ▸ hidx_lt_p
              have hget_tr : tr[idx]? = some tr[idx] := List.getElem?_eq_getElem hidx_lt_tr
              dsimp only [simStepQURes, QBFResStep.clause, r]
              rw [hget_tr]
              dsimp only
              obtain ⟨hent_sub, hent_nd, hent_nt, hent_vars, hent_idx_lt, hent_eq⟩ :=
                htr idx hidx_lt_tr
              have hc₀_eq : prevClauses[idx] = c₀ := by
                have hget_p : prevClauses[idx]? = some prevClauses[idx] :=
                  List.getElem?_eq_getElem hidx_lt_p
                rw [hget_p] at hprev_idx; cases hprev_idx; rfl
              have hsub_c0 : ∀ l ∈ tr[idx].sub, l ∈ c₀ := fun l hl => hc₀_eq ▸ hent_sub l hl
              have hde : ∀ l ∈ tr[idx].sub, quantOf Φ.qprefix l.var = some .exist →
                  levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by
                intro l hl hqe
                rcases hc_de l (hsub_c0 l hl) with hne | hlt
                · simp [hqe] at hne
                · exact hlt
              have hget_obdd : (em.map QOBDDProjStep.obdd).getD tr[idx].idx (OBDD.falseConst m) =
                  clauseOBDD π (qClauseToClause m tr[idx].sub) := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hent_idx_lt, Option.map_some, Option.getD_some]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hent_idx_lt,
                  Option.getD_some] at hent_eq
                exact hent_eq
              have hlen_map : (em.map QOBDDProjStep.obdd).length = em.length := List.length_map _
              have hidx_lt_map :
                  tr[idx].idx < (em.map QOBDDProjStep.obdd).length +
                    ([] : List (QOBDDProjStep m)).length := by
                simpa [hlen_map] using hent_idx_lt
              have hpeel := peelUnivStep_spec Φ hm π u (em.map QOBDDProjStep.obdd) hu_univ
                tr[idx].sub.length tr[idx].sub tr[idx].idx [] (Nat.le_refl _)
                hent_nd hent_nt hent_vars hde hidx_lt_map (by simpa using hget_obdd) rfl
              rw [hlen_map] at hpeel
              obtain ⟨hs1, hs1_nd, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hpeel
              simp only [List.length_nil, Nat.zero_add, List.foldl_nil] at hs3 hs4 hs6 hs7
              have hsub_len : tr[idx].sub.length ≤ m :=
                Nat.le_trans (length_le_of_nodup_nonTaut Φ hent_nd hent_nt hent_vars)
                  (prefixVars_length_le hm)
              let res := peelUnivStep Φ m π u em.length tr[idx].sub.length tr[idx].sub tr[idx].idx []
              change res.2.1 < em.length + res.2.2.length at hs3
              have hs3' : res.2.1 < (em ++ res.2.2).length := by
                rwa [List.length_append]
              have hs4' : ((em ++ res.2.2).getD res.2.1 (.axiomClause [] (OBDD.falseConst m))).obdd =
                  clauseOBDD π (qClauseToClause m res.1) := by
                have hg := hs4
                rw [← List.map_append] at hg
                let emRes := em ++ res.2.2
                have hs3'' : res.2.1 < emRes.length := hs3'
                change (emRes.map QOBDDProjStep.obdd).getD res.2.1 (OBDD.falseConst m) = _ at hg
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hs3'', Option.map_some, Option.getD_some] at hg
                change (emRes.getD res.2.1 (.axiomClause [] (OBDD.falseConst m))).obdd = _
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs3'', Option.getD_some]
                exact hg
              have hs_sub_c : ∀ l ∈ res.1, l ∈ c := fun l hl => by
                have hl0 := hsub_c0 l (hs1 l hl)
                rcases hc_sub_back l hl0 with heq_u | hl_c
                · exfalso
                  have hlt_u := hs2 l hl
                  rw [heq_u] at hlt_u
                  exact Nat.lt_irrefl _ hlt_u
                · exact hl_c
              have hsz_6 : res.2.2.foldl (fun a st => a + st.obdd.size) 0 ≤ 6 * (m + 1) ^ 2 := by
                calc res.2.2.foldl (fun a st => a + st.obdd.size) 0
                    ≤ tr[idx].sub.length * ((m + 1) * 2) := hs7
                  _ ≤ m * ((m + 1) * 2) := Nat.mul_le_mul_right _ hsub_len
                  _ ≤ 6 * (m + 1) ^ 2 := by nlinarith
              exact ⟨hs5, hs_sub_c, hs1_nd,
                isNonTaut_of_subset hs1 hent_nt, fun l hl => hent_vars l (hs1 l hl),
                hs3', hs4', Nat.le_trans hs6 (by omega), hsz_6⟩
        | resolve piv iL iR c =>
            simp only [QBFResStep.isValid] at hs_val
            rcases hiL : prevClauses[iL]? with _ | cL <;> rw [hiL] at hs_val
            · cases hs_val
            · rcases hiR : prevClauses[iR]? with _ | cR <;> rw [hiR] at hs_val
              · cases hs_val
              · simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hs_val
                obtain ⟨⟨⟨⟨⟨⟨hpiv_mem, _⟩, _⟩, hcL_sub⟩, hcR_sub⟩, _⟩, hc_nt⟩ := hs_val
                have hiL_lt_p : iL < prevClauses.length := lt_len_of_getElem? hiL
                have hiR_lt_p : iR < prevClauses.length := lt_len_of_getElem? hiR
                have hiL_lt_tr : iL < tr.length := hlen.symm ▸ hiL_lt_p
                have hiR_lt_tr : iR < tr.length := hlen.symm ▸ hiR_lt_p
                dsimp only [simStepQURes, QBFResStep.clause, r]
                rw [List.getElem?_eq_getElem hiL_lt_tr, List.getElem?_eq_getElem hiR_lt_tr]
                dsimp only
                obtain ⟨hL_sub, hL_nd, hL_nt, hL_vars, hL_idx, hL_eq⟩ := htr iL hiL_lt_tr
                obtain ⟨hR_sub, hR_nd, hR_nt, hR_vars, hR_idx, hR_eq⟩ := htr iR hiR_lt_tr
                have hcL_eq : prevClauses[iL] = cL := by
                  have hg : prevClauses[iL]? = some prevClauses[iL] := List.getElem?_eq_getElem hiL_lt_p
                  rw [hg] at hiL; cases hiL; rfl
                have hcR_eq : prevClauses[iR] = cR := by
                  have hg : prevClauses[iR]? = some prevClauses[iR] := List.getElem?_eq_getElem hiR_lt_p
                  rw [hg] at hiR; cases hiR; rfl
                by_cases hmemL : ({ var := piv, sign := true } : QLit) ∈ tr[iL].sub
                · by_cases hmemR : ({ var := piv, sign := false } : QLit) ∈ tr[iR].sub
                  · have hpiv_lt : piv < m :=
                      Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hpiv_mem) hm
                    simp only [hmemL, hmemR, hpiv_lt, ↓reduceDIte]
                    let d := dedupQClause
                      ((tr[iL].sub.filter (· != { var := piv, sign := true })) ++
                       (tr[iR].sub.filter (· != { var := piv, sign := false })))
                    let DL := clauseOBDD π (qClauseToClause m tr[iL].sub)
                    let DR := clauseOBDD π (qClauseToClause m tr[iR].sub)
                    let D := clauseOBDD π (qClauseToClause m d)
                    have hsub_c : ∀ l ∈ d, l ∈ c := by
                      intro l hl
                      rw [mem_dedupQClause, List.mem_append] at hl
                      rcases hl with hl1 | hl2
                      · obtain ⟨hl_L, hne⟩ := List.mem_filter.mp hl1
                        have hne' : l ≠ { var := piv, sign := true } := by simpa using hne
                        rcases hcL_sub l (hcL_eq ▸ hL_sub l hl_L) with heq | hmem
                        · exact False.elim (hne' heq)
                        · exact hmem
                      · obtain ⟨hl_R, hne⟩ := List.mem_filter.mp hl2
                        have hne' : l ≠ { var := piv, sign := false } := by simpa using hne
                        rcases hcR_sub l (hcR_eq ▸ hR_sub l hl_R) with heq | hmem
                        · exact False.elim (hne' heq)
                        · exact hmem
                    have hL_lt_m : ∀ l ∈ tr[iL].sub, l.var < m := fun l hl =>
                      Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (hL_vars l hl)) hm
                    have hR_lt_m : ∀ l ∈ tr[iR].sub, l.var < m := fun l hl =>
                      Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (hR_vars l hl)) hm
                    have hd_vars : ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := fun l hl => by
                      rw [mem_dedupQClause, List.mem_append] at hl
                      rcases hl with hl1 | hl2
                      · exact hL_vars l (List.mem_filter.mp hl1).1
                      · exact hR_vars l (List.mem_filter.mp hl2).1
                    have hd_lt_m : ∀ l ∈ d, l.var < m := fun l hl =>
                      Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (hd_vars l hl)) hm
                    have hsubL : ∀ l ∈ tr[iL].sub, l ≠ { var := piv, sign := true } → l ∈ d := by
                      intro l hl hne
                      rw [mem_dedupQClause, List.mem_append]
                      left; exact List.mem_filter.mpr ⟨hl, by simpa using hne⟩
                    have hsubR : ∀ l ∈ tr[iR].sub, l ≠ { var := piv, sign := false } → l ∈ d := by
                      intro l hl hne
                      rw [mem_dedupQClause, List.mem_append]
                      right; exact List.mem_filter.mpr ⟨hl, by simpa using hne⟩
                    have hordL := wellOrdered_clauseOBDD π (qClauseToClause m tr[iL].sub)
                    have hordR := wellOrdered_clauseOBDD π (qClauseToClause m tr[iR].sub)
                    obtain ⟨hordAnd, hszAnd, hevAnd⟩ := obddAnd_spec hordL hordR
                    let s1 : QOBDDProjStep m := .conjImplies tr[iL].idx tr[iR].idx (obddAnd π DL DR)
                    let s2 : QOBDDProjStep m := .projImplies em.length ⟨piv, hpiv_lt⟩ D
                    have hs1_val : s1.isValid Φ m π (em.map QOBDDProjStep.obdd) = true := by
                      dsimp only [QOBDDProjStep.isValid, s1]
                      let emOb := em.map QOBDDProjStep.obdd
                      have hL_ob : emOb[tr[iL].idx]? = some DL := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL_idx,
                          Option.getD_some] at hL_eq
                        dsimp only [emOb]
                        rw [List.getElem?_map, List.getElem?_eq_getElem hL_idx, Option.map_some, hL_eq]
                      have hR_ob : emOb[tr[iR].idx]? = some DR := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hR_idx,
                          Option.getD_some] at hR_eq
                        dsimp only [emOb]
                        rw [List.getElem?_map, List.getElem?_eq_getElem hR_idx, Option.map_some, hR_eq]
                      change (match emOb[tr[iL].idx]?, emOb[tr[iR].idx]? with
                        | some _, some _ => _ | _, _ => false) = true
                      rw [hL_ob, hR_ob]
                      simp only [Bool.and_eq_true]
                      exact ⟨hordAnd, (obddImpliesPair_iff hordL hordR hordAnd).2.mpr
                        fun x h1 h2 => by rw [hevAnd x, h1, h2]; rfl⟩
                    have hs2_val : s2.isValid Φ m π (em.map QOBDDProjStep.obdd ++ [s1.obdd]) = true := by
                      dsimp only [QOBDDProjStep.isValid, s2]
                      have hlen_m : (em.map QOBDDProjStep.obdd).length = em.length := List.length_map _
                      rw [← hlen_m, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                      simp only [List.getElem?_cons_zero, Bool.and_eq_true, wellOrdered_clauseOBDD, D,
                        true_and, s1, QOBDDProjStep.obdd, DL, DR]
                      exact obddImplies_clause_resolve π piv hpiv_lt tr[iL].sub tr[iR].sub d
                        hL_nt hR_nt hmemL hmemR hL_lt_m hR_lt_m hd_lt_m hsubL hsubR
                    have hsteps_val : qobddProjStepsValid Φ m π (em.map QOBDDProjStep.obdd) [s1, s2] = true := by
                      simp [qobddProjStepsValid, hs1_val, hs2_val]
                    have hidx_lt : em.length + 1 < (em ++ [s1, s2]).length := by
                      rw [List.length_append]; simp
                    have hget_em : ((em ++ [s1, s2]).getD (em.length + 1)
                        (.axiomClause [] (OBDD.falseConst m))).obdd = D := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                      have : em.length + 1 - em.length = 1 := by omega
                      simp [this, s2, QOBDDProjStep.obdd]
                    have hsz : ([s1, s2]).foldl (fun a st => a + st.obdd.size) 0 ≤ 6 * (m + 1) ^ 2 := by
                      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, QOBDDProjStep.obdd,
                        s1, s2, hszAnd, D, DL, DR, clauseOBDD_size]
                      nlinarith
                    exact ⟨hsteps_val, hsub_c, nodup_dedupQClause _, isNonTaut_of_subset hsub_c hc_nt,
                      hd_vars, hidx_lt, hget_em, by simp, hsz⟩
                  · simp only [hmemL, hmemR]
                    have hsub_c : ∀ l ∈ tr[iR].sub, l ∈ c := fun l hl => by
                      have hne : l ≠ { var := piv, sign := false } := fun h => hmemR (h ▸ hl)
                      rcases hcR_sub l (hcR_eq ▸ hR_sub l hl) with heq | hmem
                      · exact False.elim (hne heq)
                      · exact hmem
                    exact ⟨rfl, hsub_c, hR_nd, hR_nt, hR_vars,
                      by simpa using hR_idx, by simpa using hR_eq, by simp, by simp⟩
                · simp only [hmemL]
                  have hsub_c : ∀ l ∈ tr[iL].sub, l ∈ c := fun l hl => by
                    have hne : l ≠ { var := piv, sign := true } := fun h => hmemL (h ▸ hl)
                    rcases hcL_sub l (hcL_eq ▸ hL_sub l hl) with heq | hmem
                    · exact False.elim (hne heq)
                    · exact hmem
                  exact ⟨rfl, hsub_c, hL_nd, hL_nt, hL_vars,
                    by simpa using hL_idx, by simpa using hL_eq, by simp, by simp⟩
      obtain ⟨hstep_val, hr_sub, hr_nd, hr_nt, hr_vars, hr_idx, hr_eq, hr_len, hr_sz⟩ := hstep
      have hvalid' : qobddProjStepsValid Φ m π [] (em ++ r.2) = true :=
        qobddProjStepsValid_append [] em r.2 hvalid (by simpa using hstep_val)
      have hlen' : (tr ++ [r.1]).length = (prevClauses ++ [s.clause]).length := by
        simp [hlen]
      let tr' := tr ++ [r.1]
      let pc' := prevClauses ++ [s.clause]
      let em' := em ++ r.2
      have htr' : ∀ (k : Nat) (hk : k < tr'.length),
          let ent := tr'[k]
          let c₀ := pc'[k]'(hlen' ▸ hk)
          (∀ l ∈ ent.sub, l ∈ c₀) ∧ ent.sub.Nodup ∧ isNonTaut ent.sub = true ∧
          (∀ l ∈ ent.sub, l.var ∈ prefixVars Φ.qprefix) ∧ ent.idx < em'.length ∧
          (em'.getD ent.idx (.axiomClause [] (OBDD.falseConst m))).obdd =
            clauseOBDD π (qClauseToClause m ent.sub) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_old | hk_new
        · have hk_p : k < prevClauses.length := hlen ▸ hk_old
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := htr k hk_old
          have a5' : tr[k].idx < (em ++ r.2).length := Nat.lt_of_lt_of_le a5 (by simp)
          have h3 : ((em ++ r.2).getD tr[k].idx (.axiomClause [] (OBDD.falseConst m))).obdd =
              (em.getD tr[k].idx (.axiomClause [] (OBDD.falseConst m))).obdd := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left a5, ← List.getD_eq_getElem?_getD]
          dsimp only [tr', pc', em']
          simp only [List.getElem_append_left hk_old, List.getElem_append_left hk_p, h3]
          exact ⟨a1, a2, a3, a4, a5', a6⟩
        · subst hk_new
          have htr_eq : tr'[tr.length]'(by simp [tr']) = r.1 := by simp [tr']
          have hpc_eq : pc'[tr.length]'(by simp [pc', hlen]) = s.clause := by simp [pc', hlen]
          dsimp only
          rw [htr_eq, hpc_eq]
          exact ⟨hr_sub, hr_nd, hr_nt, hr_vars, hr_idx, hr_eq⟩
      obtain ⟨ih_val, ih_len, ih_tr, ih_llen, ih_sz⟩ :=
        ih pc' tr' em' hlen' hss_val hvalid' htr'
      dsimp only [tr', pc', em', r] at ih_val ih_len ih_tr ih_llen ih_sz
      dsimp only [buildSimQURes] at ⊢
      refine ⟨ih_val, by rw [ih_len]; simp; omega, fun k hk => ?_, ?_, ?_⟩
      · simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using
          ih_tr k hk
      · calc (buildSimQURes Φ m π tr' em' ss).2.length
            ≤ em'.length + (m + 2) * ss.length := ih_llen
          _ = em.length + r.2.length + (m + 2) * ss.length := by rw [List.length_append]
          _ ≤ em.length + (m + 2) + (m + 2) * ss.length := by omega
          _ = em.length + (m + 2) * (ss.length + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
      · calc (buildSimQURes Φ m π tr' em' ss).2.foldl (fun a st => a + st.obdd.size) 0
            ≤ em'.foldl (fun a st => a + st.obdd.size) 0 + 6 * (m + 1) ^ 2 * ss.length := ih_sz
          _ = em.foldl (fun a st => a + st.obdd.size) 0 +
                r.2.foldl (fun a st => a + st.obdd.size) 0 + 6 * (m + 1) ^ 2 * ss.length := by
                rw [foldl_add_append]
          _ ≤ em.foldl (fun a st => a + st.obdd.size) 0 + 6 * (m + 1) ^ 2 +
                6 * (m + 1) ^ 2 * ss.length := by omega
          _ = em.foldl (fun a st => a + st.obdd.size) 0 + 6 * (m + 1) ^ 2 * (ss.length + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega

/-- **Proposition 3 (`obddProj_p_simulates_quRes`, all fixed variable orders `π`):**
For every `PCNF` formula `Φ`, bound `m ≥ pcnfVarBound Φ`, and variable order
`π : Equiv.Perm (Fin m)`, every `QUResProof Φ` compiles polynomially into a `QOBDDProjProof Φ m hm π`
(`OBDD(∧, ∃, ∀)`) with `totalSize ≤ 6 * (m + 1)^2 * P.size + 1` and `lineCount ≤ (m + 2) * P.size + 1`. -/
def obddProj_p_simulates_quRes (Φ : PCNF) {m : Nat} (hm : pcnfVarBound Φ ≤ m)
    (π : Equiv.Perm (Fin m)) (P : QUResProof Φ) :
    { Q : QOBDDProjProof Φ m hm π //
      Q.totalSize ≤ 6 * (m + 1) ^ 2 * P.size + 1 ∧ Q.lineCount ≤ (m + 2) * P.size + 1 } := by
  let out := buildSimQURes Φ m π [] [] P.steps
  have hin := simQURes_inv Φ hm π [] [] [] P.steps rfl P.valid rfl (fun k hk => by cases hk)
  rcases hin with ⟨hval, hlen, htr, hllen, hsz⟩
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.foldl_nil] at hval hlen htr hllen hsz
  have hlast_idx_lt : P.steps.length - 1 < out.1.length := by
    rw [hlen]; exact Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
  let lastPtr := (out.1[P.steps.length - 1]'hlast_idx_lt).idx
  let finalStep : QOBDDProjStep m := .conjImplies lastPtr lastPtr (OBDD.falseConst m)
  obtain ⟨hsub_last, _, _, _, hptr_lt, hget_last⟩ := htr (P.steps.length - 1) hlast_idx_lt
  have hlast_clause : (out.1[P.steps.length - 1]'hlast_idx_lt).sub = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have hmem_c := hsub_last l hl
    let clsMap := P.steps.map QBFResStep.clause
    have hcl_lt : P.steps.length - 1 < clsMap.length := by
      dsimp only [clsMap]; rw [List.length_map]
      exact Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
    have hmap : clsMap[P.steps.length - 1]? = some [] := by
      dsimp only [clsMap]
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos)]
      have hgl : P.steps[P.steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos) =
          P.steps.getLast P.nonempty := by
        rw [List.getLast_eq_getElem]
      rw [Option.map_some, hgl, P.last_nil]
    have hmap_get : clsMap[P.steps.length - 1]'hcl_lt = [] := by
      have hg : clsMap[P.steps.length - 1]? = some (clsMap[P.steps.length - 1]'hcl_lt) :=
        List.getElem?_eq_getElem hcl_lt
      exact Option.some.inj (hg.symm.trans hmap)
    change l ∈ clsMap[P.steps.length - 1]'hcl_lt at hmem_c
    rw [hmap_get] at hmem_c
    cases hmem_c
  rw [hlast_clause] at hget_last
  have hfin_valid : finalStep.isValid Φ m π (out.2.map QOBDDProjStep.obdd) = true := by
    dsimp only [QOBDDProjStep.isValid, finalStep]
    let outOb := out.2.map QOBDDProjStep.obdd
    have hptr_ob : outOb[lastPtr]? =
        some (clauseOBDD π (qClauseToClause m [])) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hptr_lt,
        Option.getD_some] at hget_last
      dsimp only [outOb]
      rw [List.getElem?_map, List.getElem?_eq_getElem hptr_lt, Option.map_some, hget_last]
    change (match outOb[lastPtr]?, outOb[lastPtr]? with
      | some _, some _ => _ | _, _ => false) = true
    rw [hptr_ob]
    have hord0 : WellOrderedOBDD π (OBDD.falseConst m) = true := by
      rw [wellOrderedOBDD_iff]
      refine ⟨by simp [OBDD.falseConst], fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rfl
    have hordC := wellOrdered_clauseOBDD π (qClauseToClause m [])
    simp only [Bool.and_eq_true, hord0, true_and]
    refine (obddImpliesPair_iff hordC hordC hord0).2.mpr fun x hx _ => ?_
    rw [clauseOBDD_empty_false] at hx; cases hx
  let stepsFinal := out.2 ++ [finalStep]
  have hval_final : qobddProjStepsValid Φ m π [] stepsFinal = true :=
    qobddProjStepsValid_append [] out.2 [finalStep] hval
      (qobddProjStepsValid_single _ finalStep hfin_valid)
  have hne_final : stepsFinal ≠ [] := by simp [stepsFinal]
  have hlast_final : (stepsFinal.getLast hne_final).obdd = OBDD.falseConst m := by
    simp [stepsFinal, finalStep, QOBDDProjStep.obdd]
  let Q : QOBDDProjProof Φ m hm π :=
    { steps := stepsFinal, valid := hval_final, nonempty := hne_final, last_false := hlast_final }
  refine ⟨Q, ?_, ?_⟩
  · dsimp only [Q, QOBDDProjProof.totalSize, stepsFinal]
    rw [foldl_add_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, finalStep, QOBDDProjStep.obdd]
    have hsz_false : (OBDD.falseConst m).size = 1 := rfl
    rw [hsz_false]
    exact Nat.add_le_add_right hsz 1
  · dsimp only [Q, QOBDDProjProof.lineCount, stepsFinal]
    rw [List.length_append, List.length_singleton]
    exact Nat.add_le_add_right hllen 1

/-! ## Section 4: `OBDD` & Rectangle Decision Lists, Strategy Extraction (`Theorem 6` & `Lemma 7`) -/

/-- Single rule `(L_j, c_j)` in a `π`-OBDD decision list. -/
structure OBDDDLRule (m : Nat) where
  test : OBDD m
  val : Bool
  deriving DecidableEq, Repr

/-- `(w, π)`-OBDD decision list `(L₁, c₁), ..., (L_{s-1}, c_{s-1}), (1, defaultVal)` of length
`rules.length + 1`. -/
structure OBDDDecisionList (m : Nat) where
  rules : List (OBDDDLRule m)
  defaultVal : Bool
  deriving DecidableEq, Repr

/-- Total length `s := rules.length + 1 ≥ 1` of an `OBDDDecisionList`. -/
def OBDDDecisionList.length {m : Nat} (dl : OBDDDecisionList m) : Nat :=
  dl.rules.length + 1

/-- Evaluate an `OBDDDecisionList` on `x : Assignment m` via the first matching rule. -/
def OBDDDecisionList.eval {m : Nat} (dl : OBDDDecisionList m) (x : Assignment m) : Bool :=
  match dl.rules.find? (fun r => evalOBDD r.test x) with
  | some r => r.val
  | none => dl.defaultVal

/-- Extract the `(w, π)`-OBDD decision list for universal variable `u` in linear forward pass over
`P : QOBDDProof Φ m hm π` by collecting `(obddNot L_i, c)` for each `univRed _ u c L_i`. -/
def extractQOBDDDecisionList {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) (u : Nat) : OBDDDecisionList m where
  rules := P.steps.filterMap fun s =>
    match s with
    | .univRed _ u' cVal D => if u' = u then some ⟨obddNot D, cVal⟩ else none
    | _ => none
  defaultVal := true

private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).length ≤ l.length
  | [] => Nat.zero_le _
  | x :: xs => by
      dsimp only [List.filterMap]
      have ih := length_filterMap_le f xs
      cases f x <;> dsimp only [List.length_cons] <;> omega

/-- Extracted OBDD decision list for any universal variable has length `≤ P.lineCount + 1`. -/
theorem extractQOBDDDecisionList_length_le {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) (u : Nat) :
    (extractQOBDDDecisionList P u).length ≤ P.lineCount + 1 :=
  Nat.succ_le_succ (length_filterMap_le _ P.steps)

private theorem qobddSteps_extract_meta {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)}
    (P_maxW : Nat) :
    ∀ (prev : List (OBDD m)) (ss : List (QOBDDStep m)),
      qobddStepsValid Φ m π prev ss →
      (∀ s ∈ ss, WellOrderedOBDD π s.obdd = true ∧ obddWidth π s.obdd ≤ P_maxW) →
      ∀ (u : Nat) (s : QOBDDStep m), s ∈ ss → ∀ i cVal D,
        s = .univRed i u cVal D →
        WellOrderedOBDD π (obddNot D) = true ∧
        obddWidth π (obddNot D) ≤ P_maxW ∧
        quantOf Φ.qprefix u = some .univ ∧
        OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u false w.val) (obddNot D)
  | _, [], _, _, _, _, hs, _, _, _, _ => by cases hs
  | prev, s :: ss, hv, hwm, u, t, ht, i, cVal, D, heq => by
      rcases List.mem_cons.mp ht with rfl | hrest
      · subst heq
        obtain ⟨hwo, hw⟩ := hwm (.univRed i u cVal D) List.mem_cons_self
        dsimp only [QOBDDStep.obdd] at hwo hw
        rcases hv.1 with ⟨D₁, hu, _, hqu, _, hind₁, heqD⟩
        refine ⟨wellOrdered_obddNot hwo, by simpa [obddWidth_obddNot] using hw, hqu, ?_⟩
        intro w hw_f x b
        rw [evalOBDD_obddNot (WellOrderedOBDD.wellFormed hwo).1,
          evalOBDD_obddNot (WellOrderedOBDD.wellFormed hwo).1]
        congr 1
        exact obddOnlyDepsIn_univ_elim hqu hu hind₁ heqD w hw_f x b
      · exact qobddSteps_extract_meta P_maxW (prev ++ [s.obdd]) ss hv.2
          (fun x hx => hwm x (List.mem_cons_of_mem _ hx)) u t hrest i cVal D heq

/-- Every rule `(D', c)` in `extractQOBDDDecisionList P u` is well-ordered, has width
`≤ P.maxWidth`, and semantically depends only on variables strictly preceding `u` in `Φ.qprefix`. -/
theorem extractQOBDDDecisionList_rules_spec {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) (u : Nat) :
    ∀ r ∈ (extractQOBDDDecisionList P u).rules,
      WellOrderedOBDD π r.test = true ∧
      obddWidth π r.test ≤ P.maxWidth ∧
      OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u false w.val) r.test := by
  have hwm : ∀ s ∈ P.steps, WellOrderedOBDD π s.obdd = true ∧ obddWidth π s.obdd ≤ P.maxWidth := by
    have hwo_all : ∀ (prev : List (OBDD m)) (ss : List (QOBDDStep m)),
        qobddStepsValid Φ m π prev ss → ∀ s ∈ ss, WellOrderedOBDD π s.obdd = true := by
      intro prev ss hv
      induction ss generalizing prev with
      | nil => intro _ hs; cases hs
      | cons st sts ih =>
          intro t ht
          have hst_wo : WellOrderedOBDD π st.obdd = true := by
            cases st with
            | axiomClause => exact hv.1.2.1
            | conjImplies => obtain ⟨_, _, _, _, hwo, _⟩ := hv.1; exact hwo
            | projImplies => obtain ⟨_, _, hwo, _⟩ := hv.1; exact hwo
            | entails => exact hv.1.1
            | univRed => obtain ⟨_, _, _, _, hwo, _⟩ := hv.1; exact hwo
          rcases List.mem_cons.mp ht with rfl | hrest
          · exact hst_wo
          · exact ih (prev ++ [st.obdd]) hv.2 t hrest
    intro s hs
    refine ⟨hwo_all [] P.steps P.valid s hs, ?_⟩
    exact le_foldr_max _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  intro r hr
  simp only [extractQOBDDDecisionList, List.mem_filterMap] at hr
  obtain ⟨s, hs, hfm⟩ := hr
  cases s with
  | axiomClause => cases hfm
  | conjImplies => cases hfm
  | projImplies => cases hfm
  | entails => cases hfm
  | univRed i u' cVal D =>
      dsimp only at hfm
      by_cases heq : u' = u
      · subst u'
        simp only [↓reduceIte, Option.some.injEq] at hfm
        subst hfm
        obtain ⟨a1, a2, _, a4⟩ := qobddSteps_extract_meta P.maxWidth [] P.steps P.valid hwm u
          (.univRed i u cVal D) hs i cVal D rfl
        exact ⟨a1, a2, a4⟩
      · simp [heq] at hfm

/-- Evaluate a family of local universal response functions `rawEval u a` sequentially along prefix
`P'`, passing already computed universal choices forward to deeper variables. -/
def evalUnivSequence (rawEval : Nat → QAssign → Bool) : Prefix → QAssign → QAssign
  | [], e => e
  | (.exist, _) :: rest, e => evalUnivSequence rawEval rest e
  | (.univ, u) :: rest, e =>
      evalUnivSequence rawEval rest (updateAssign e u (rawEval u e))

private theorem evalUnivSequence_not_mem (rawEval : Nat → QAssign → Bool) :
    ∀ (P' : Prefix) (e : QAssign) {v : Nat},
      v ∉ prefixVars P' → evalUnivSequence rawEval P' e v = e v
  | [], _, _, _ => rfl
  | (.exist, _) :: rest, e, v, hv =>
      evalUnivSequence_not_mem rawEval rest e fun h => hv (List.mem_cons_of_mem _ h)
  | (.univ, u) :: rest, e, v, hv => by
      have hne : v ≠ u := fun heq => hv (heq ▸ List.mem_cons_self)
      have hv_rest : v ∉ prefixVars rest := fun h => hv (List.mem_cons_of_mem _ h)
      rw [evalUnivSequence, evalUnivSequence_not_mem rawEval rest _ hv_rest]
      simp [hne]

private theorem evalUnivSequence_exist (rawEval : Nat → QAssign → Bool) :
    ∀ (P' : Prefix) (e : QAssign) {x : Nat},
      (prefixVars P').Nodup → quantOf P' x = some .exist →
      evalUnivSequence rawEval P' e x = e x
  | [], _, _, _, h => by cases h
  | (.exist, y) :: rest, e, x, hnd, hq => by
      have hrest_nd := (List.nodup_cons.mp hnd).2
      by_cases hxy : x = y
      · subst hxy
        exact evalUnivSequence_not_mem rawEval rest e (List.nodup_cons.mp hnd).1
      · have hq' : quantOf rest x = some .exist := by
          simp only [quantOf, hxy, ↓reduceIte] at hq
          exact hq
        exact evalUnivSequence_exist rawEval rest e hrest_nd hq'
  | (.univ, u) :: rest, e, x, hnd, hq => by
      have hrest_nd := (List.nodup_cons.mp hnd).2
      have hxu : x ≠ u := by
        intro heq; subst heq; simp [quantOf] at hq
      have hq' : quantOf rest x = some .exist := by
        simp only [quantOf, hxu, ↓reduceIte] at hq
        exact hq
      rw [evalUnivSequence, evalUnivSequence_exist rawEval rest _ hrest_nd hq']
      simp [hxu]

private theorem levelOf_prefix_append_lt {P₁ P₂ : Prefix} {w y : Nat}
    (_hnd : (prefixVars (P₁ ++ P₂)).Nodup) (hw : w ∈ prefixVars P₁) (hy : y ∉ prefixVars P₁) :
    levelOf (P₁ ++ P₂) w < levelOf (P₁ ++ P₂) y := by
  have h1 := levelOf_append_left (P₁ := P₁) (P₂ := P₂) hw
  have h2 := levelOf_append_right (P₁ := P₁) (P₂ := P₂) hy
  have hlen_p : (prefixVars P₁).length = P₁.length := List.length_map _
  have hlt : levelOf P₁ w < (prefixVars P₁).length := by
    simpa [hlen_p] using levelOf_lt_length_iff_mem_vars.mpr hw
  omega

private theorem levelOf_split_lt_of_not_mem_pref {pref rest : Prefix} {q : Quant} {y w : Nat}
    (hnd : (prefixVars (pref ++ (q, y) :: rest)).Nodup)
    (hw_mem : w ∈ prefixVars (pref ++ (q, y) :: rest))
    (hw_lt : levelOf (pref ++ (q, y) :: rest) w < levelOf (pref ++ (q, y) :: rest) y) :
    w ∈ prefixVars pref := by
  have hy_npref : y ∉ prefixVars pref := by
    intro hm
    simp only [prefixVars, List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 y hm y List.mem_cons_self rfl
  have hy_lvl : levelOf (pref ++ (q, y) :: rest) y = (prefixVars pref).length := by
    rw [levelOf_append_right hy_npref]
    simp [levelOf, prefixVars]
  have hw_pref : w ∈ prefixVars pref ∨ w = y ∨ w ∈ prefixVars rest := by
    simpa [prefixVars, List.mem_append, List.mem_cons] using hw_mem
  rcases hw_pref with hw1 | rfl | hw2
  · exact hw1
  · exact False.elim (Nat.lt_irrefl _ hw_lt)
  · exfalso
    have hw_npref : w ∉ prefixVars pref := by
      intro hm
      simp only [prefixVars, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 w hm w (List.mem_cons_of_mem _ hw2) rfl
    have hwy : w ≠ y := by
      intro heq
      simp only [prefixVars, List.map_append, List.map_cons, List.nodup_append,
        List.nodup_cons] at hnd
      exact hnd.2.1.1 (heq ▸ hw2)
    have hw_lvl : levelOf (pref ++ (q, y) :: rest) w =
        (prefixVars pref).length + (levelOf rest w + 1) := by
      rw [levelOf_append_right hw_npref]
      simp [levelOf, hwy]
      omega
    omega

private theorem evalUnivSequence_split_agree {Φ : PCNF} (rawEval : Nat → QAssign → Bool)
    (hcaus : ∀ u : Nat, quantOf Φ.qprefix u = some .univ → ∀ a₁ a₂ : QAssign,
      (∀ w : Nat, w ∈ prefixVars Φ.qprefix →
        levelOf Φ.qprefix w < levelOf Φ.qprefix u → a₁ w = a₂ w) →
      rawEval u a₁ = rawEval u a₂) :
    ∀ (pref suf : Prefix), Φ.qprefix = pref ++ suf → ∀ (a₁ a₂ : QAssign),
      (∀ w ∈ prefixVars pref, a₁ w = a₂ w) →
      ∀ u ∈ prefixVars suf, quantOf Φ.qprefix u = some .univ →
        AgreeBeforeExist Φ.qprefix u a₁ a₂ →
        ∀ w : Nat, w ∈ prefixVars Φ.qprefix → levelOf Φ.qprefix w ≤ levelOf Φ.qprefix u →
          evalUnivSequence rawEval suf a₁ w = evalUnivSequence rawEval suf a₂ w
  | _, [], _, _, _, _, _, hu, _, _, _, _, _ => by cases hu
  | pref, (q, y) :: rest, hspl, a₁, a₂, hpref_ag, u, hu_mem, hu_univ, hagree, w, hw_mem, hw_le => by
      have hnd_all := Φ.wf_prefix
      rw [hspl] at hnd_all
      have hnd_split : (prefixVars pref).Nodup ∧ (y ∉ prefixVars rest ∧ (prefixVars rest).Nodup) ∧
          (∀ z ∈ prefixVars pref, z ≠ y ∧ z ∉ prefixVars rest) := by
        have h := hnd_all
        simp only [List.map_append, List.map_cons, List.nodup_append,
          List.nodup_cons, List.mem_cons] at h
        refine ⟨h.1, h.2.1, fun z hz => ⟨fun heq => h.2.2 z hz y (Or.inl rfl) heq,
          fun hzr => h.2.2 z hz z (Or.inr hzr) rfl⟩⟩
      have hy_npref : y ∉ prefixVars pref := fun hm => (hnd_split.2.2 y hm).1 rfl
      have hy_nrest : y ∉ prefixVars rest := hnd_split.2.1.1
      have hqu_y : quantOf Φ.qprefix y = some q := by
        rw [hspl, quantOf_append_right hy_npref]
        simp [quantOf]
      have hspl' : Φ.qprefix = (pref ++ [(q, y)]) ++ rest := by simpa [List.append_assoc] using hspl
      by_cases huy : u = y
      · subst huy
        have hqy : q = .univ := by rw [hu_univ] at hqu_y; cases hqu_y; rfl
        subst hqy
        dsimp only [evalUnivSequence]
        have hraw : rawEval u a₁ = rawEval u a₂ := by
          apply hcaus u hu_univ a₁ a₂
          intro z hz_mem hz_lt
          rw [hspl] at hz_mem hz_lt
          exact hpref_ag z (levelOf_split_lt_of_not_mem_pref hnd_all hz_mem hz_lt)
        by_cases hwu : w = u
        · subst hwu
          rw [evalUnivSequence_not_mem rawEval rest _ hy_nrest,
            evalUnivSequence_not_mem rawEval rest _ hy_nrest]
          simp [hraw]
        · have hw_pref : w ∈ prefixVars pref := by
            have hlt_w : levelOf (pref ++ (.univ, u) :: rest) w <
                levelOf (pref ++ (.univ, u) :: rest) u := by
              rw [← hspl]
              refine Nat.lt_of_le_of_ne hw_le fun heq => hwu ?_
              exact levelOf_inj_of_nodup Φ.wf_prefix hw_mem (mem_vars_of_quantOf_eq_some hu_univ) heq
            exact levelOf_split_lt_of_not_mem_pref hnd_all (hspl ▸ hw_mem) hlt_w
          have hw_nrest : w ∉ prefixVars rest := (hnd_split.2.2 w hw_pref).2
          rw [evalUnivSequence_not_mem rawEval rest _ hw_nrest,
            evalUnivSequence_not_mem rawEval rest _ hw_nrest]
          simp [hwu, hpref_ag w hw_pref]
      · have hu_rest : u ∈ prefixVars rest := by
          rcases List.mem_cons.mp (show u ∈ y :: prefixVars rest from hu_mem) with rfl | hrest
          · exact False.elim (huy rfl)
          · exact hrest
        have hy_lt_u : levelOf Φ.qprefix y < levelOf Φ.qprefix u := by
          rw [hspl]
          have hy_mem_p : y ∈ prefixVars (pref ++ [(q, y)]) := by simp [prefixVars]
          have hu_np : u ∉ prefixVars (pref ++ [(q, y)]) := by
            intro hm
            simp only [prefixVars, List.map_append, List.map_cons, List.map_nil,
              List.mem_append, List.mem_cons] at hm
            rcases hm with hup | rfl | hnil
            · exact (hnd_split.2.2 u hup).2 hu_rest
            · exact huy rfl
            · cases hnil
          have hnd' : (prefixVars ((pref ++ [(q, y)]) ++ rest)).Nodup := by
            simpa [List.append_assoc] using hnd_all
          simpa [List.append_assoc] using levelOf_prefix_append_lt hnd' hy_mem_p hu_np
        cases q with
        | exist =>
            have hay : a₁ y = a₂ y := hagree y hqu_y hy_lt_u
            have hpref_ag' : ∀ z ∈ prefixVars (pref ++ [(.exist, y)]), a₁ z = a₂ z := by
              intro z hz
              simp only [prefixVars, List.map_append, List.map_cons, List.map_nil,
                List.mem_append, List.mem_singleton] at hz
              rcases hz with hzp | rfl
              · exact hpref_ag z hzp
              · exact hay
            exact evalUnivSequence_split_agree rawEval hcaus (pref ++ [(.exist, y)]) rest hspl'
              a₁ a₂ hpref_ag' u hu_rest hu_univ hagree w hw_mem hw_le
        | univ =>
            have hraw_y : rawEval y a₁ = rawEval y a₂ := by
              apply hcaus y hqu_y a₁ a₂
              intro z hz_mem hz_lt
              rw [hspl] at hz_mem hz_lt
              exact hpref_ag z (levelOf_split_lt_of_not_mem_pref hnd_all hz_mem hz_lt)
            let b₁ := updateAssign a₁ y (rawEval y a₁)
            let b₂ := updateAssign a₂ y (rawEval y a₂)
            have hpref_ag' : ∀ z ∈ prefixVars (pref ++ [(.univ, y)]), b₁ z = b₂ z := by
              intro z hz
              simp only [prefixVars, List.map_append, List.map_cons, List.map_nil,
                List.mem_append, List.mem_singleton] at hz
              rcases hz with hzp | rfl
              · have hzy : z ≠ y := (hnd_split.2.2 z hzp).1
                simp [b₁, b₂, hzy, hpref_ag z hzp]
              · simp [b₁, b₂, hraw_y]
            have hagree' : AgreeBeforeExist Φ.qprefix u b₁ b₂ := by
              intro x hqx hx_lt
              have hxy : x ≠ y := fun heq => by subst heq; rw [hqu_y] at hqx; cases hqx
              simpa [b₁, b₂, hxy] using hagree x hqx hx_lt
            exact evalUnivSequence_split_agree rawEval hcaus (pref ++ [(.univ, y)]) rest hspl'
              b₁ b₂ hpref_ag' u hu_rest hu_univ hagree' w hw_mem hw_le

private theorem evalUnivSequence_split_self {Φ : PCNF} (rawEval : Nat → QAssign → Bool)
    (hcaus : ∀ u : Nat, quantOf Φ.qprefix u = some .univ → ∀ a₁ a₂ : QAssign,
      (∀ w : Nat, w ∈ prefixVars Φ.qprefix →
        levelOf Φ.qprefix w < levelOf Φ.qprefix u → a₁ w = a₂ w) →
      rawEval u a₁ = rawEval u a₂) :
    ∀ (pref suf : Prefix), Φ.qprefix = pref ++ suf → ∀ (acc : QAssign),
      ∀ u ∈ prefixVars suf, quantOf Φ.qprefix u = some .univ →
        evalUnivSequence rawEval suf acc u = rawEval u (evalUnivSequence rawEval suf acc)
  | _, [], _, _, _, hu, _ => by cases hu
  | pref, (q, y) :: rest, hspl, acc, u, hu_mem, hu_univ => by
      have hnd_all := Φ.wf_prefix
      rw [hspl] at hnd_all
      have hy_nrest : y ∉ prefixVars rest := by
        have h := hnd_all
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
        exact h.2.1.1
      have hspl' : Φ.qprefix = (pref ++ [(q, y)]) ++ rest := by simpa [List.append_assoc] using hspl
      by_cases huy : u = y
      · have huy_eq : u = y := huy
        subst huy_eq
        have hy_npref : u ∉ prefixVars pref := by
          intro hm
          simp only [List.map_append, List.map_cons, List.nodup_append] at hnd_all
          exact hnd_all.2.2 u hm u List.mem_cons_self rfl
        have hqu_y : quantOf Φ.qprefix u = some q := by
          rw [hspl, quantOf_append_right hy_npref]; simp [quantOf]
        have hqy : q = .univ := by rw [hu_univ] at hqu_y; cases hqu_y; rfl
        subst hqy
        dsimp only [evalUnivSequence]
        rw [evalUnivSequence_not_mem rawEval rest _ hy_nrest]
        simp only [updateAssign, ↓reduceIte]
        symm
        apply hcaus u hu_univ _ acc
        intro w hw_mem hw_lt
        rw [hspl] at hw_mem hw_lt
        have hw_pref : w ∈ prefixVars pref := levelOf_split_lt_of_not_mem_pref hnd_all hw_mem hw_lt
        have hw_ne : w ≠ u := fun heq => hy_npref (heq ▸ hw_pref)
        have hw_nrest : w ∉ prefixVars rest := by
          intro hm
          simp only [List.map_append, List.map_cons, List.nodup_append] at hnd_all
          exact hnd_all.2.2 w hw_pref w (List.mem_cons_of_mem _ hm) rfl
        rw [evalUnivSequence_not_mem rawEval rest _ hw_nrest]
        simp [hw_ne]
      · have hu_rest : u ∈ prefixVars rest := by
          rcases List.mem_cons.mp (show u ∈ y :: prefixVars rest from hu_mem) with rfl | hrest
          · exact False.elim (huy rfl)
          · exact hrest
        cases q with
        | exist =>
            exact evalUnivSequence_split_self rawEval hcaus (pref ++ [(.exist, y)]) rest hspl'
              acc u hu_rest hu_univ
        | univ =>
            exact evalUnivSequence_split_self rawEval hcaus (pref ++ [(.univ, y)]) rest hspl'
              (updateAssign acc y (rawEval y acc)) u hu_rest hu_univ

private theorem find?_rules_congr {Φ : PCNF} {m : Nat} {u : Nat}
    (rs : List (OBDDDLRule m))
    (hrules : ∀ r ∈ rs, OBDDOnlyDepsIn (fun w : Fin m => isAllowedVarBefore Φ u false w.val) r.test)
    {b₁ b₂ : QAssign}
    (hbg : ∀ w : Nat, w ∈ prefixVars Φ.qprefix →
      levelOf Φ.qprefix w < levelOf Φ.qprefix u → b₁ w = b₂ w) :
    rs.find? (fun r => evalOBDD r.test (qAssignToFin b₁)) =
      rs.find? (fun r => evalOBDD r.test (qAssignToFin b₂)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      dsimp only [List.find?]
      have hind := hrules r List.mem_cons_self
      have hev_r : evalOBDD r.test (qAssignToFin b₁) = evalOBDD r.test (qAssignToFin b₂) := by
        refine evalOBDD_eq_of_indep_outside _ hind fun z hz => ?_
        simp only [isAllowedVarBefore, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hz
        exact hbg z.val hz.1 hz.2
      rw [hev_r]
      cases evalOBDD r.test (qAssignToFin b₂)
      · exact ih fun r' hr' => hrules r' (List.mem_cons_of_mem _ hr')
      · rfl

/-- Linear-time extracted causal universal strategy for `Φ` from `P : QOBDDProof Φ m hm π`. -/
def extractQOBDDUnivStrategy {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) : UnivStrategy Φ where
  resp u e :=
    evalUnivSequence (fun v a => (extractQOBDDDecisionList P v).eval (qAssignToFin a)) Φ.qprefix e u
  respects_prefix u hu a₁ a₂ hagree := by
    let rawEval : Nat → QAssign → Bool := fun v a =>
      (extractQOBDDDecisionList P v).eval (qAssignToFin a)
    have hcaus : ∀ v : Nat, quantOf Φ.qprefix v = some .univ → ∀ b₁ b₂ : QAssign,
        (∀ w : Nat, w ∈ prefixVars Φ.qprefix →
          levelOf Φ.qprefix w < levelOf Φ.qprefix v → b₁ w = b₂ w) →
        rawEval v b₁ = rawEval v b₂ := by
      intro v _ b₁ b₂ hbg
      dsimp only [rawEval, OBDDDecisionList.eval]
      rw [find?_rules_congr (extractQOBDDDecisionList P v).rules
        (fun r hr => (extractQOBDDDecisionList_rules_spec P v r hr).2.2) hbg]
    exact evalUnivSequence_split_agree rawEval hcaus [] Φ.qprefix rfl a₁ a₂ (fun _ h => by cases h)
      u (mem_vars_of_quantOf_eq_some hu) hu hagree u (mem_vars_of_quantOf_eq_some hu) (Nat.le_refl _)

/-- When no universal variable precedes `u` in `Φ.qprefix`, `extractQOBDDUnivStrategy P` evaluates
the OBDD decision list `extractQOBDDDecisionList P u` directly on `e` without recursion. -/
theorem extractQOBDDUnivStrategy_outermost {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) {u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ)
    (hfirst : ∀ u' : Nat, quantOf Φ.qprefix u' = some .univ → levelOf Φ.qprefix u ≤ levelOf Φ.qprefix u')
    (e : QAssign) :
    (extractQOBDDUnivStrategy P).resp u e =
      (extractQOBDDDecisionList P u).eval (qAssignToFin e) := by
  let rawEval : Nat → QAssign → Bool := fun v a =>
    (extractQOBDDDecisionList P v).eval (qAssignToFin a)
  have hcaus : ∀ v : Nat, quantOf Φ.qprefix v = some .univ → ∀ b₁ b₂ : QAssign,
      (∀ w : Nat, w ∈ prefixVars Φ.qprefix →
        levelOf Φ.qprefix w < levelOf Φ.qprefix v → b₁ w = b₂ w) →
      rawEval v b₁ = rawEval v b₂ := by
    intro v _ b₁ b₂ hbg
    dsimp only [rawEval, OBDDDecisionList.eval]
    rw [find?_rules_congr (extractQOBDDDecisionList P v).rules
      (fun r hr => (extractQOBDDDecisionList_rules_spec P v r hr).2.2) hbg]
  have hself := evalUnivSequence_split_self rawEval hcaus [] Φ.qprefix rfl e u
    (mem_vars_of_quantOf_eq_some hu) hu
  dsimp only [extractQOBDDUnivStrategy]
  rw [hself]
  apply hcaus u hu _ e
  intro w hw_mem hw_lt
  cases hqw : quantOf Φ.qprefix w with
  | none =>
      exfalso
      have his := quantOf_isSome_iff_mem_vars.mpr hw_mem
      rw [hqw] at his
      cases his
  | some q =>
      cases q with
      | univ =>
          exfalso; have := hfirst w hqw; omega
      | exist =>
          exact evalUnivSequence_exist rawEval Φ.qprefix e Φ.wf_prefix hqw

private theorem qobddStep_prev_all_valid {Φ : PCNF} {m : Nat} {π : Equiv.Perm (Fin m)} :
    ∀ (prev : List (OBDD m)) (ss : List (QOBDDStep m)),
      qobddStepsValid Φ m π prev ss →
      ∀ (k : Nat) (hk : k < ss.length),
        ss[k].IsValid Φ m π (prev ++ (ss.take k).map QOBDDStep.obdd)
  | _, [], _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | prev, s :: ss, hv, 0, _ => by simpa using hv.1
  | prev, s :: ss, hv, k + 1, hk => by
      have hk' : k < ss.length := Nat.lt_of_succ_lt_succ hk
      have ih := qobddStep_prev_all_valid (prev ++ [s.obdd]) ss hv.2 k hk'
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

private theorem find?_filterMap_obddDL {m : Nat} {π : Equiv.Perm (Fin m)} (u : Nat)
    (x : Assignment m) (steps : List (QOBDDStep m)) (idx : Nat) (hidx : idx < steps.length)
    (i : Nat) (cVal : Bool) (D : OBDD m)
    (hstep : steps[idx] = .univRed i u cVal D)
    (hfals : evalOBDD D x = false)
    (hwo_steps : ∀ s ∈ steps, WellOrderedOBDD π s.obdd = true)
    (hearlier : ∀ j (hj : j < idx), evalOBDD (steps[j]'(Nat.lt_trans hj hidx)).obdd x = true) :
    (steps.filterMap fun s =>
      match s with
      | .univRed _ u' c' D' =>
          if u' = u then some ({ test := obddNot D', val := c' } : OBDDDLRule m) else none
      | _ => none).find? (fun r => evalOBDD r.test x) =
        some ({ test := obddNot D, val := cVal } : OBDDDLRule m) := by
  induction steps generalizing idx with
  | nil => exact False.elim (Nat.not_lt_zero idx hidx)
  | cons st sts ih =>
      dsimp only [List.filterMap]
      have hwo_tail : ∀ s ∈ sts, WellOrderedOBDD π s.obdd = true := fun s hs =>
        hwo_steps s (List.mem_cons_of_mem _ hs)
      cases idx with
      | zero =>
          dsimp only [List.getElem_cons_zero] at hstep
          subst hstep
          simp only [↓reduceIte, List.find?_cons]
          have hwoD := hwo_steps (.univRed i u cVal D) List.mem_cons_self
          dsimp only [QOBDDStep.obdd] at hwoD
          have hnot : evalOBDD (obddNot D) x = true := by
            rw [evalOBDD_obddNot (WellOrderedOBDD.wellFormed hwoD).1, hfals]; rfl
          rw [hnot]
      | succ idx' =>
          have hidx' : idx' < sts.length := Nat.lt_of_succ_lt_succ hidx
          have hearlier' : ∀ j (hj : j < idx'),
              evalOBDD (sts[j]'(Nat.lt_trans hj hidx')).obdd x = true := fun j hj =>
            hearlier (j + 1) (Nat.succ_lt_succ hj)
          have ih' := ih idx' hidx' (by simpa using hstep) hwo_tail hearlier'
          cases st with
          | axiomClause => exact ih'
          | conjImplies => exact ih'
          | projImplies => exact ih'
          | entails => exact ih'
          | univRed i₀ u₀ c₀ D₀ =>
              dsimp only
              by_cases hu0 : u₀ = u
              · subst hu0
                simp only [↓reduceIte, List.find?_cons]
                have htr : evalOBDD D₀ x = true := hearlier 0 (Nat.succ_pos idx')
                have hwoD0 := hwo_steps (.univRed i₀ u₀ c₀ D₀) List.mem_cons_self
                dsimp only [QOBDDStep.obdd] at hwoD0
                have hnot : evalOBDD (obddNot D₀) x = false := by
                  rw [evalOBDD_obddNot (WellOrderedOBDD.wellFormed hwoD0).1, htr]; rfl
                rw [hnot]; exact ih'
              · simp [hu0, ih']

/-- **Theorem 6 (`qobdd_extracts_winning_strategy`, Mengel–Slivovsky *SAT* 2021):**
Every `QOBDDProof Φ m hm π` (`OBDD(∧, ∃, |=, ∀)`) yields in linear time a causal winning universal
countermodel strategy `S := extractQOBDDUnivStrategy P` (`S.falsifies`), built from `(w, π)`-OBDD
decision lists `extractQOBDDDecisionList P u` of width `w ≤ P.maxWidth` and length `≤ P.lineCount + 1`. -/
theorem qobdd_extracts_winning_strategy {Φ : PCNF} {m : Nat} {hm : pcnfVarBound Φ ≤ m}
    {π : Equiv.Perm (Fin m)} (P : QOBDDProof Φ m hm π) :
    (extractQOBDDUnivStrategy P).falsifies ∧
    (∀ u : Nat, (extractQOBDDDecisionList P u).length ≤ P.lineCount + 1 ∧
      ∀ r ∈ (extractQOBDDDecisionList P u).rules,
        WellOrderedOBDD π r.test = true ∧ obddWidth π r.test ≤ P.maxWidth) := by
  refine ⟨?_, fun u => ⟨extractQOBDDDecisionList_length_le P u, fun r hr =>
    let ⟨h1, h2, _⟩ := extractQOBDDDecisionList_rules_spec P u r hr; ⟨h1, h2⟩⟩⟩
  intro e
  let S := extractQOBDDUnivStrategy P
  let τ : QAssign := S.playAssign e
  let x : Assignment m := qAssignToFin τ
  cases hm_ev : evalMatrix Φ.matrix τ with
  | false => rfl
  | true =>
      exfalso
      have hlast_idx : P.steps.length - 1 < P.steps.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
      have hp_last : (!evalOBDD (P.steps[P.steps.length - 1]'hlast_idx).obdd x) = true := by
        have hgl : P.steps[P.steps.length - 1]'hlast_idx = P.steps.getLast P.nonempty := by
          rw [List.getLast_eq_getElem]
        rw [hgl, P.last_false]
        rfl
      let p : Nat → Bool := fun k =>
        if hk : k < P.steps.length then !evalOBDD (P.steps[k]'hk).obdd x else false
      obtain ⟨i, hi_le, hi_p, hi_min⟩ := exists_min_true_nat (P.steps.length - 1) p (by
        simp [p, hlast_idx, hp_last])
      have hi_lt : i < P.steps.length := Nat.lt_of_le_of_lt hi_le hlast_idx
      have hi_fals : evalOBDD (P.steps[i]'hi_lt).obdd x = false := by
        simp only [p, hi_lt, ↓reduceDIte, Bool.not_eq_true'] at hi_p
        exact hi_p
      have hbefore : ∀ j : Nat, (hj : j < i) → evalOBDD (P.steps[j]'(Nat.lt_trans hj hi_lt)).obdd x = true := by
        intro j hj
        have hjf := hi_min j hj
        simp only [p, Nat.lt_trans hj hi_lt, ↓reduceDIte, Bool.not_eq_false'] at hjf
        exact hjf
      have hstep_val := qobddStep_prev_all_valid [] P.steps P.valid i hi_lt
      simp only [List.nil_append] at hstep_val
      have hget_take : ∀ {k : Nat} (hk : k < i),
          let pref := (P.steps.take i).map QOBDDStep.obdd
          pref[k]? = some (P.steps[k]'(Nat.lt_trans hk hi_lt)).obdd := by
        intro k hk
        dsimp only
        rw [List.getElem?_map, List.getElem?_take_of_lt hk,
          List.getElem?_eq_getElem (Nat.lt_trans hk hi_lt), Option.map_some]
      have hwo_all : ∀ s ∈ P.steps, WellOrderedOBDD π s.obdd = true := by
        have hgo : ∀ (prev : List (OBDD m)) (ss : List (QOBDDStep m)),
            qobddStepsValid Φ m π prev ss → ∀ s ∈ ss, WellOrderedOBDD π s.obdd = true := by
          intro prev ss hv
          induction ss generalizing prev with
          | nil => intro _ hs; cases hs
          | cons st sts ih =>
              intro t ht
              have hst_wo : WellOrderedOBDD π st.obdd = true := by
                cases st with
                | axiomClause => exact hv.1.2.1
                | conjImplies => obtain ⟨_, _, _, _, hwo, _⟩ := hv.1; exact hwo
                | projImplies => obtain ⟨_, _, hwo, _⟩ := hv.1; exact hwo
                | entails => exact hv.1.1
                | univRed => obtain ⟨_, _, _, _, hwo, _⟩ := hv.1; exact hwo
              rcases List.mem_cons.mp ht with rfl | hrest
              · exact hst_wo
              · exact ih (prev ++ [st.obdd]) hv.2 t hrest
        exact hgo [] P.steps P.valid
      cases hst : P.steps[i]'hi_lt with
      | axiomClause c D =>
          rw [hst] at hstep_val hi_fals
          dsimp only [QOBDDStep.obdd] at hi_fals
          rcases hstep_val with ⟨hc_mem, _, himp⟩
          have hc_ev : evalOBDD (clauseOBDD π (qClauseToClause m c)) x = true := by
            rw [evalOBDD_clauseOBDD]
            have hvars : ∀ l ∈ c, l.var < m := fun l hl =>
              Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hc_mem hl) hm
            rw [eval_qClauseToClause τ c hvars]
            exact (evalMatrix_eq_true_iff Φ.matrix τ).mp hm_ev c hc_mem
          have hD := himp x hc_ev
          rw [hD] at hi_fals; cases hi_fals
      | conjImplies j₁ j₂ D =>
          rw [hst] at hstep_val hi_fals
          dsimp only [QOBDDStep.obdd] at hi_fals
          rcases hstep_val with ⟨D₁, D₂, hj1, hj2, _, himp⟩
          have hj1_lt : j₁ < i := by
            have := lt_len_of_getElem? hj1
            rw [List.length_map, List.length_take] at this; omega
          have hj2_lt : j₂ < i := by
            have := lt_len_of_getElem? hj2
            rw [List.length_map, List.length_take] at this; omega
          rw [hget_take hj1_lt] at hj1; cases hj1
          rw [hget_take hj2_lt] at hj2; cases hj2
          have hD := himp x (hbefore j₁ hj1_lt) (hbefore j₂ hj2_lt)
          rw [hD] at hi_fals; cases hi_fals
      | projImplies j v D =>
          rw [hst] at hstep_val hi_fals
          dsimp only [QOBDDStep.obdd] at hi_fals
          rcases hstep_val with ⟨D₁, hj, _, himp⟩
          have hj_lt : j < i := by
            have := lt_len_of_getElem? hj
            rw [List.length_map, List.length_take] at this; omega
          rw [hget_take hj_lt] at hj; cases hj
          have hdisj : evalOBDD (P.steps[j]'(Nat.lt_trans hj_lt hi_lt)).obdd (Function.update x v false) = true ∨
              evalOBDD (P.steps[j]'(Nat.lt_trans hj_lt hi_lt)).obdd (Function.update x v true) = true := by
            cases hxv : x v with
            | false =>
                left
                have hself : Function.update x v false = x := by
                  funext w; by_cases hw : w = v
                  · subst hw; rw [Function.update_self, hxv]
                  · exact Function.update_of_ne hw _ _
                rw [hself]; exact hbefore j hj_lt
            | true =>
                right
                have hself : Function.update x v true = x := by
                  funext w; by_cases hw : w = v
                  · subst hw; rw [Function.update_self, hxv]
                  · exact Function.update_of_ne hw _ _
                rw [hself]; exact hbefore j hj_lt
          have hD := himp x hdisj
          rw [hD] at hi_fals; cases hi_fals
      | entails idxs D =>
          rw [hst] at hstep_val hi_fals
          dsimp only [QOBDDStep.obdd] at hi_fals
          rcases hstep_val with ⟨_, hlt_all, himp⟩
          have hD := himp x fun idx hidx => by
            have hidx_lt : idx < i := by
              have := hlt_all idx hidx
              rw [List.length_map, List.length_take] at this; omega
            have hget_d : ((P.steps.take i).map QOBDDStep.obdd).getD idx (OBDD.falseConst m) =
                (P.steps[idx]'(Nat.lt_trans hidx_lt hi_lt)).obdd := by
              rw [List.getD_eq_getElem?_getD, hget_take hidx_lt]; rfl
            rw [hget_d]
            exact hbefore idx hidx_lt
          rw [hD] at hi_fals; cases hi_fals
      | univRed j u cVal D =>
          rw [hst] at hstep_val hi_fals
          dsimp only [QOBDDStep.obdd] at hi_fals
          rcases hstep_val with ⟨D₁, hu_lt, hj, hqu, hwoD, _, heqD⟩
          have hj_lt : j < i := by
            have := lt_len_of_getElem? hj
            rw [List.length_map, List.length_take] at this; omega
          rw [hget_take hj_lt] at hj; cases hj
          let rawEval : Nat → QAssign → Bool := fun v a =>
            (extractQOBDDDecisionList P v).eval (qAssignToFin a)
          have hcaus : ∀ v : Nat, quantOf Φ.qprefix v = some .univ → ∀ b₁ b₂ : QAssign,
              (∀ w : Nat, w ∈ prefixVars Φ.qprefix →
                levelOf Φ.qprefix w < levelOf Φ.qprefix v → b₁ w = b₂ w) →
              rawEval v b₁ = rawEval v b₂ := by
            intro v _ b₁ b₂ hbg
            dsimp only [rawEval, OBDDDecisionList.eval]
            rw [find?_rules_congr (extractQOBDDDecisionList P v).rules
              (fun r hr => (extractQOBDDDecisionList_rules_spec P v r hr).2.2) hbg]
          have htau_u : τ u = rawEval u τ := by
            have hseq : ∀ w ∈ prefixVars Φ.qprefix, τ w = evalUnivSequence rawEval Φ.qprefix e w := by
              intro w hw
              cases hq : quantOf Φ.qprefix w with
              | none =>
                  exfalso
                  have his := quantOf_isSome_iff_mem_vars.mpr hw
                  rw [hq] at his
                  cases his
              | some q =>
                  cases q with
                  | exist =>
                      dsimp only [τ, UnivStrategy.playAssign]
                      rw [hq]
                      change e w = _
                      exact (evalUnivSequence_exist rawEval Φ.qprefix e Φ.wf_prefix hq).symm
                  | univ =>
                      dsimp only [τ, UnivStrategy.playAssign, S, extractQOBDDUnivStrategy]
                      rw [hq]
                      rfl
            have hseq_agree : rawEval u τ = rawEval u (evalUnivSequence rawEval Φ.qprefix e) :=
              hcaus u hqu τ _ fun w hw _ => hseq w hw
            rw [hseq u (mem_vars_of_quantOf_eq_some hqu), hseq_agree]
            exact evalUnivSequence_split_self rawEval hcaus [] Φ.qprefix rfl e u
              (mem_vars_of_quantOf_eq_some hqu) hqu
          have hx_u : x ⟨u, hu_lt⟩ = cVal := by
            have heval_dl : rawEval u τ = cVal := by
              dsimp only [rawEval, OBDDDecisionList.eval]
              have hf : (extractQOBDDDecisionList P u).rules.find? (fun r => evalOBDD r.test x) =
                  some ({ test := obddNot D, val := cVal } : OBDDDLRule m) :=
                find?_filterMap_obddDL u x P.steps i hi_lt j cVal D hst hi_fals hwo_all hbefore
              dsimp only [extractQOBDDDecisionList] at hf ⊢
              rw [hf]
            change τ u = cVal
            rw [htau_u, heval_dl]
          have hupd : Function.update x ⟨u, hu_lt⟩ cVal = x := by
            funext w; by_cases hw : w = ⟨u, hu_lt⟩
            · subst hw; rw [Function.update_self, hx_u]
            · exact Function.update_of_ne hw _ _
          have h1 := hbefore j hj_lt
          rw [← hupd, ← heqD] at h1
          rw [h1] at hi_fals
          cases hi_fals

/-- Single rule `(A, B, c)` in a combinatorial `(α × β)`-rectangle decision list, matching
`(a, b)` iff `leftPred a = true ∧ rightPred b = true`. -/
structure RectDLRule (α β : Type) where
  leftPred : α → Bool
  rightPred : β → Bool
  val : Bool

/-- Combinatorial `(α, β)`-rectangle decision list `(R₁, c₁), ..., (R_{s-1}, c_{s-1}),
(α × β, defaultVal)` of length `rules.length + 1`. -/
structure RectDecisionList (α β : Type) where
  rules : List (RectDLRule α β)
  defaultVal : Bool

/-- Total length `s := rules.length + 1 ≥ 1` of a `RectDecisionList`. -/
def RectDecisionList.length {α β : Type} (dl : RectDecisionList α β) : Nat :=
  dl.rules.length + 1

/-- Evaluate a `RectDecisionList` on `(a, b) : α × β` via the first matching rectangle. -/
def RectDecisionList.eval {α β : Type} (dl : RectDecisionList α β) (a : α) (b : β) : Bool :=
  match dl.rules.find? (fun r => r.leftPred a && r.rightPred b) with
  | some r => r.val
  | none => dl.defaultVal

private theorem find?_flatMap_rect {α β γ : Type} {l : List α} (f : α → List β)
    (p : α → Bool) (q : β → Bool) (v_a : α → γ) (v_b : β → γ)
    (hmatch : ∀ x ∈ l, (p x = true ↔ ∃ y ∈ f x, q y = true))
    (hval : ∀ x ∈ l, ∀ y ∈ f x, v_b y = v_a x) :
    ((l.flatMap f).find? q).map v_b = (l.find? p).map v_a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hmx := hmatch x List.mem_cons_self
      rw [List.flatMap_cons, List.find?_cons]
      have hfx : ((f x).find? q).isSome = p x := by
        cases hpx : p x
        · have hmx' : ¬ ∃ y ∈ f x, q y = true := fun hex =>
            Bool.false_ne_true (hpx.symm.trans (hmx.mpr hex))
          cases hfxq : (f x).find? q with
          | none => rfl
          | some y =>
              exfalso; apply hmx'
              have hy := List.find?_some hfxq
              have hym := List.mem_of_find?_eq_some hfxq
              exact ⟨y, hym, hy⟩
        · obtain ⟨y, hy, hqy⟩ := hmx.mp hpx
          cases hfxq : (f x).find? q with
          | none =>
              exfalso
              exact False.elim ((List.find?_eq_none.mp hfxq y hy) hqy)
          | some _ => rfl
      rw [List.find?_append]
      cases hfxq : (f x).find? q with
      | none =>
          have hpx : p x = false := by rw [← hfx, hfxq]; rfl
          rw [hpx]
          exact ih (fun a ha => hmatch a (List.mem_cons_of_mem _ ha))
            (fun a ha => hval a (List.mem_cons_of_mem _ ha))
      | some y =>
          have hpx : p x = true := by rw [← hfx, hfxq]; rfl
          rw [hpx]
          dsimp only [Option.or, Option.map]
          rw [hval x List.mem_cons_self y (List.mem_of_find?_eq_some hfxq)]

/-- **Lemma 7 (`obddDecisionList_to_rectDecisionList`, Mengel–Slivovsky *SAT* 2021):**
Every `(w, π)`-OBDD decision list `dl` of length `s` compiles across any rank cut `k ≤ m` into
an `(α, β)`-rectangle decision list `rdl` of length `≤ w * (dl.length - 1) + 1` satisfying
`rdl.eval a b = dl.eval (splitAssign π k (toLeft a) (toRight b))`. -/
def obddDecisionList_to_rectDecisionList {α β : Type} {m : Nat} {π : Equiv.Perm (Fin m)} {w : Nat}
    (dl : OBDDDecisionList m)
    (hw : ∀ r ∈ dl.rules, WellOrderedOBDD π r.test = true ∧ obddWidth π r.test ≤ w)
    {k : Nat} (hk : k ≤ m) (toLeft : α → Assignment m) (toRight : β → Assignment m) :
    { rdl : RectDecisionList α β //
      rdl.length ≤ w * (dl.length - 1) + 1 ∧
      ∀ a b, rdl.eval a b = dl.eval (splitAssign π k (toLeft a) (toRight b)) } := by
  let expandRule : OBDDDLRule m → List (RectDLRule α β) := fun r =>
    (obddCutNodes π r.test k).map fun node =>
      { leftPred := fun a => walkToCut π r.test k (toLeft a) == node
        rightPred := fun b => (evalOBDDNodes (toRight b) r.test.nodes []).getD node false
        val := r.val }
  let rdl : RectDecisionList α β :=
    { rules := dl.rules.flatMap expandRule, defaultVal := dl.defaultVal }
  refine ⟨rdl, ?_, fun a b => ?_⟩
  · have hflat_len : ∀ (rs : List (OBDDDLRule m)),
        (∀ r ∈ rs, obddWidth π r.test ≤ w) →
        (rs.flatMap expandRule).length ≤ w * rs.length := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
          have h1 : (expandRule r).length ≤ w := by
            dsimp only [expandRule]
            rw [List.length_map]
            exact Nat.le_trans (obddCutWidth_le_obddWidth π r.test hk)
              (hrs r List.mem_cons_self)
          have h2 := ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
          omega
    dsimp only [RectDecisionList.length, OBDDDecisionList.length, rdl]
    rw [Nat.add_sub_cancel]
    exact Nat.succ_le_succ (hflat_len dl.rules fun r hr => (hw r hr).2)
  · dsimp only [RectDecisionList.eval, OBDDDecisionList.eval, rdl]
    have hm_eq := find?_flatMap_rect expandRule
      (fun r => evalOBDD r.test (splitAssign π k (toLeft a) (toRight b)))
      (fun r => r.leftPred a && r.rightPred b)
      (fun r => r.val) (fun r => r.val)
      (fun r hr => by
        rw [obdd_cut_rectangle_decomp (hw r hr).1 hk (toLeft a) (toRight b)]
        dsimp only [expandRule]
        constructor
        · rintro ⟨node, hmem, hwalk, hsuf⟩
          refine ⟨_, List.mem_map.mpr ⟨node, hmem, rfl⟩, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hwalk, hsuf⟩
        · rintro ⟨rr, hrr, hmatch⟩
          obtain ⟨node, hmem, rfl⟩ := List.mem_map.mp hrr
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          exact ⟨node, hmem, hmatch.1, hmatch.2⟩)
      (fun r _ rr hrr => by
        obtain ⟨node, _, rfl⟩ := List.mem_map.mp hrr
        rfl)
    cases hleft : (dl.rules.flatMap expandRule).find? (fun rr => rr.leftPred a && rr.rightPred b) <;>
      cases hright : dl.rules.find? (fun r => evalOBDD r.test (splitAssign π k (toLeft a) (toRight b))) <;>
      simp_all

end PNP.MS21SymbolicQBFProofCore



