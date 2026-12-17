/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.ArenasBBL23SHAPdDNNFCore

/-!
# SHAP-Score `#P`-Hardness & Non-Approximability Core (Sections 5–6)

This module formalizes Sections 5 and 6 of Marcelo Arenas, Pablo Barceló, Leopoldo Bertossi, and
Mikaël Monet, *"On the Complexity of SHAP-Score-Based Explanations: Tractability via Knowledge
Compilation and Non-Approximability Results"* (*Journal of Machine Learning Research*
**24**(63):1–58, 2023; `arXiv:2104.08015v2`), over exact rational (`ℚ`) uniform and product
distributions.

## Main Components

1. **Efficiency Property & `#SAT` Reduction (`Lemma 7`, `Theorem 6`):**
   - `shap_efficiency_general`, `shapUnif_efficiency`, and `lemma7_satCount_eq` expressing
     `#SAT(M) = 2^n * (M(e) - ∑_x SHAP_U(M, e, x))` via permutation telescoping.
   - `demorganCircuit (elimAnd : Bool) C` eliminating either all `.andGate`s (producing a
     vacuously decomposable circuit) or all `.orGate`s (producing a vacuously deterministic
     circuit) in linear size `3 * C.size` and `edgeSize ≤ C.edgeSize + 2 * C.size`.
2. **DNF-Validity Equivalence (`Proposition 8`, `Fact 26`):**
   - `prop8_dnf_valid_iff_shap_eq_zero` over `DM02.DNF` (`φ` is valid iff
     `SHAP_U(φ ∨ x, e, x) = 0`), plus the relative-error zero-recognition theorem `fact26_zero_iff`.
3. **Monotone `2-POS-DNF` Non-Approximability (`Theorem 9`, `Corollary 10`):**
   - `UGraph`, `thetaDNF G`, `lemma11_shap_or_lastVar`, `lemma12_thetaDNF_shap`,
     Sinclair blowup `blowupGraph G r`, `lemma13a_upper` & `lemma13b_lower`, constructive
     rational threshold `lemma14_threshold`, `theorem9_gapClique_to_pra`, `lemma15_invPol`,
     `shapUnif_not` (Eq. 18), and `corollary10_four_classes`.
-/

set_option autoImplicit false

namespace PNP.ArenasBBL23SHAPNonApproxCore

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.ArenasBBL23SHAPdDNNFCore

/-! ## Section 1: Efficiency Property (`Equation 15`) & `Lemma 7` -/

/-- Exact number of satisfying Boolean entities `#SAT(M)` over `Entity n`. -/
def satCount {n : Nat} (M : Entity n → Bool) : Nat :=
  (Finset.univ.filter fun e : Entity n => M e = true).card

/-- Number of satisfying entities `#SAT(M, S)` agreeing with `true` on every feature in `S`. -/
def satCountAt {n : Nat} (M : Entity n → Bool) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun e : Entity n => M e = true ∧ ∀ y ∈ S, e y = true).card

/-- `condExpUnif M e ∅` equals `#SAT(M) / 2^n`. -/
theorem condExpUnif_empty {n : Nat} (M : Entity n → Bool) (e : Entity n) :
    condExpUnif M e ∅ = (satCount M : ℚ) / (2 : ℚ) ^ n := by
  unfold condExpUnif satCount
  have hcw : cw e ∅ = Finset.univ := by ext e'; simp
  rw [Finset.card_empty, Nat.sub_zero, hcw, Finset.card_filter]
  push_cast
  refine congrArg (· / (2 : ℚ) ^ n) (Finset.sum_congr rfl fun e' _ => ?_)
  cases M e' <;> simp

/-- `condExpUnif M e Finset.univ` equals `if M e then 1 else 0`. -/
theorem condExpUnif_univ {n : Nat} (M : Entity n → Bool) (e : Entity n) :
    condExpUnif M e Finset.univ = if M e then 1 else 0 := by
  unfold condExpUnif
  have hcw : cw e Finset.univ = {e} := by
    ext e'
    simp only [mem_cw, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h x => by subst h; rfl⟩
  rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, div_one, hcw, Finset.sum_singleton]

/-- General Shapley efficiency identity (`Equation 15`) for any expectation `φ : Finset (Fin n) → ℚ`. -/
theorem shap_efficiency_general {n : Nat} (φ : Finset (Fin n) → ℚ) :
    ∑ x : Fin n,
      (∑ S ∈ (Finset.univ.erase x).powerset,
        shapWeight n S.card * (φ (insert x S) - φ S)) =
      φ Finset.univ - φ ∅ := by
  simp_rw [shap_eq_perm_avg_general φ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  let pref (π : Equiv.Perm (Fin n)) (k : Nat) : Finset (Fin n) :=
    Finset.univ.filter fun y => (π y).val < k
  have hpref0 : ∀ π : Equiv.Perm (Fin n), pref π 0 = ∅ := fun π => by
    ext y; simp [pref]
  have hprefn : ∀ π : Equiv.Perm (Fin n), pref π n = Finset.univ := fun π => by
    ext y; simp [pref]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      ∑ x : Fin n, (φ (insert x (beforeInPerm π x)) - φ (beforeInPerm π x)) =
        φ Finset.univ - φ ∅ := fun π => by
    have hre : ∑ x : Fin n, (φ (insert x (beforeInPerm π x)) - φ (beforeInPerm π x)) =
        ∑ k : Fin n, (φ (pref π (k.val + 1)) - φ (pref π k.val)) := by
      refine (Fintype.sum_equiv π.symm _ _ fun k => ?_).symm
      have hb : beforeInPerm π (π.symm k) = pref π k.val := by
        ext y
        simp only [beforeInPerm, pref, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply]
        rfl
      have hi : insert (π.symm k) (pref π k.val) = pref π (k.val + 1) := by
        ext y
        simp only [Finset.mem_insert, pref, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hy)
          · simp
          · omega
        · intro hy
          by_cases hyk : (π y).val = k.val
          · left; exact π.injective (Fin.ext (by simpa using hyk))
          · right; omega
      rw [hb, hi]
    rw [hre, Fin.sum_univ_eq_sum_range (fun k => φ (pref π (k + 1)) - φ (pref π k))]
    have htele : ∀ m : Nat,
        ∑ k ∈ Finset.range m, (φ (pref π (k + 1)) - φ (pref π k)) =
          φ (pref π m) - φ (pref π 0) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele n, hprefn π, hpref0 π]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : ((Nat.factorial n : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp [hfac]

/-- Efficiency property (`Equation 15`) for `shapUnif`: the sum of SHAP scores equals
`M(e) - #SAT(M) / 2^n`. -/
theorem shapUnif_efficiency {n : Nat} (M : Entity n → Bool) (e : Entity n) :
    ∑ x : Fin n, shapUnif M e x = (if M e then 1 else 0) - (satCount M : ℚ) / (2 : ℚ) ^ n := by
  have h := shap_efficiency_general (condExpUnif M e)
  have hsum : ∑ x : Fin n, shapUnif M e x =
      ∑ x : Fin n, ∑ S ∈ (Finset.univ.erase x).powerset,
        shapWeight n S.card * (condExpUnif M e (insert x S) - condExpUnif M e S) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold shapUnif shapProd
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [condExpProd_unif_eq, condExpProd_unif_eq]
  rw [hsum, h, condExpUnif_univ, condExpUnif_empty]

/-- Efficiency property for general product distributions `shapProd`. -/
theorem shapProd_efficiency {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n) :
    ∑ x : Fin n, shapProd p M e x =
      (if M e then 1 else 0) - ∑ e' : Entity n, prodWeight p e' * (if M e' then 1 else 0) := by
  have h := shap_efficiency_general (condExpProd p M e)
  change ∑ x : Fin n, shapProd p M e x = condExpProd p M e Finset.univ - condExpProd p M e ∅ at h
  rw [h]
  have huniv : condExpProd p M e Finset.univ = if M e then 1 else 0 := by
    unfold condExpProd
    have hcw : cw e Finset.univ = {e} := by
      ext e'
      simp only [mem_cw, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
      exact ⟨fun h' => funext h', fun h' x => by subst h'; rfl⟩
    have hoff : prodWeightOff Finset.univ p e = 1 := by
      unfold prodWeightOff
      simp
    rw [hcw, Finset.sum_singleton, hoff, one_mul]
  have hempty : condExpProd p M e ∅ =
      ∑ e' : Entity n, prodWeight p e' * (if M e' then 1 else 0) := by
    unfold condExpProd prodWeightOff prodWeight
    have hcw : cw e ∅ = Finset.univ := by ext e'; simp
    rw [hcw]
    simp
  rw [huniv, hempty]

/-- **Lemma 7**: `#SAT(M)` is recovered directly from any entity `e` and the sum of its
uniform SHAP scores. -/
theorem lemma7_satCount_eq {n : Nat} (M : Entity n → Bool) (e : Entity n) :
    (satCount M : ℚ) = (2 : ℚ) ^ n * ((if M e then 1 else 0) - ∑ x : Fin n, shapUnif M e x) := by
  rw [shapUnif_efficiency]
  have hpow : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hpow]
  ring

/-! ## Section 2: `Theorem 6` De Morgan Gate-Elimination Reductions -/

/-- Three-gate block representing original gate `i` (`3 * i + 1` computes `C_i`,
`3 * i + 2` computes `¬ C_i`) while eliminating `.andGate` (when `elimAnd = true`)
or `.orGate` (when `elimAnd = false`) via De Morgan's laws. -/
def demorganBlock {n : Nat} (elimAnd : Bool) (i : Nat) : CircuitNode n → List (CircuitNode n)
  | .const b => [.const b, .const b, .notGate (3 * i + 1)]
  | .var v => [.var v, .var v, .notGate (3 * i + 1)]
  | .notGate c => [.const true, .notGate (3 * c + 1), .notGate (3 * i + 1)]
  | .andGate kids =>
      if elimAnd then
        [.orGate (kids.map fun c => 3 * c + 2), .notGate (3 * i), .notGate (3 * i + 1)]
      else
        [.const true, .andGate (kids.map fun c => 3 * c + 1), .notGate (3 * i + 1)]
  | .orGate kids =>
      if !elimAnd then
        [.andGate (kids.map fun c => 3 * c + 2), .notGate (3 * i), .notGate (3 * i + 1)]
      else
        [.const false, .orGate (kids.map fun c => 3 * c + 1), .notGate (3 * i + 1)]

/-- Auxiliary fold expanding a list of circuit gates into 3-slot De Morgan blocks. -/
def demorganNodesAux {n : Nat} (elimAnd : Bool) : Nat → List (CircuitNode n) → List (CircuitNode n)
  | _, [] => []
  | i, nd :: rest => demorganBlock elimAnd i nd ++ demorganNodesAux elimAnd (i + 1) rest

/-- Linear-time De Morgan gate-elimination circuit (`elimAnd = true` yields a vacuously
decomposable circuit; `elimAnd = false` yields a vacuously deterministic circuit). -/
def demorganCircuit {n : Nat} (elimAnd : Bool) (C : Circuit n) : Circuit n :=
  ⟨demorganNodesAux elimAnd 0 C.nodes, 3 * C.root + 1⟩

@[simp] private theorem demorganBlock_length {n : Nat} (elimAnd : Bool) (i : Nat)
    (nd : CircuitNode n) : (demorganBlock elimAnd i nd).length = 3 := by
  cases nd <;> simp [demorganBlock] <;> split_ifs <;> rfl

private theorem demorganNodesAux_length {n : Nat} (elimAnd : Bool) (base : Nat)
    (l : List (CircuitNode n)) : (demorganNodesAux elimAnd base l).length = 3 * l.length := by
  induction l generalizing base with
  | nil => rfl
  | cons nd rest ih =>
    simp [demorganNodesAux, List.length_append, demorganBlock_length, ih (base + 1)]
    omega

private theorem demorganNodesAux_getElem? {n : Nat} (elimAnd : Bool) (base : Nat)
    (l : List (CircuitNode n)) {k r : Nat} (hk : k < l.length) (hr : r < 3) :
    (demorganNodesAux elimAnd base l)[3 * k + r]? =
      (demorganBlock elimAnd (base + k) (l[k]'hk))[r]? := by
  induction l generalizing base k with
  | nil => simp at hk
  | cons nd rest ih =>
    cases k with
    | zero =>
      simp only [demorganNodesAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simp [demorganBlock_length]; exact hr)]
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have hge : 3 ≤ 3 * (k' + 1) + r := by omega
      simp only [demorganNodesAux, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [demorganBlock_length]; exact hge),
        demorganBlock_length, show 3 * (k' + 1) + r - 3 = 3 * k' + r by omega,
        ih (base + 1) hk', Nat.add_assoc, Nat.add_comm 1 k']

private theorem demorganBlock_arity_sum {n : Nat} (elimAnd : Bool) (i : Nat) (nd : CircuitNode n) :
    ((demorganBlock elimAnd i nd).map CircuitNode.arity).sum ≤ nd.arity + 2 := by
  cases nd <;> simp [demorganBlock, CircuitNode.arity] <;> split_ifs <;>
    simp [CircuitNode.arity]

private theorem demorganNodesAux_arity_sum {n : Nat} (elimAnd : Bool) (base : Nat)
    (l : List (CircuitNode n)) :
    ((demorganNodesAux elimAnd base l).map CircuitNode.arity).sum ≤
      (l.map CircuitNode.arity).sum + 2 * l.length := by
  induction l generalizing base with
  | nil => simp [demorganNodesAux]
  | cons nd rest ih =>
    simp only [demorganNodesAux, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_cons]
    have hb := demorganBlock_arity_sum elimAnd base nd
    have hr := ih (base + 1)
    omega

/-- Exact gate-count identity for `demorganCircuit`. -/
theorem demorganCircuit_size {n : Nat} (elimAnd : Bool) (C : Circuit n) :
    (demorganCircuit elimAnd C).size = 3 * C.size :=
  demorganNodesAux_length elimAnd 0 C.nodes

/-- Linear edge-count upper bound for `demorganCircuit`. -/
theorem demorganCircuit_edgeSize_le {n : Nat} (elimAnd : Bool) (C : Circuit n) :
    (demorganCircuit elimAnd C).edgeSize ≤ C.edgeSize + 2 * C.size :=
  demorganNodesAux_arity_sum elimAnd 0 C.nodes

/-- `demorganCircuit` preserves topological well-formedness. -/
theorem demorganCircuit_wellFormed {n : Nat} (elimAnd : Bool) {C : Circuit n}
    (hwf : C.WellFormed) : (demorganCircuit elimAnd C).WellFormed := by
  refine ⟨?_, ?_⟩
  · dsimp only [demorganCircuit]
    rw [demorganNodesAux_length]
    have hr := hwf.1
    omega
  · intro idx nd hidx c hc
    dsimp only [demorganCircuit] at hidx
    have hidx_lt : idx < (demorganNodesAux elimAnd 0 C.nodes).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx
      cases hidx
    rw [demorganNodesAux_length] at hidx_lt
    let k := idx / 3
    let r := idx % 3
    have hkr : 3 * k + r = idx := by omega
    have hk : k < C.nodes.length := by omega
    have hr : r < 3 := Nat.mod_lt idx (by omega)
    rw [← hkr, demorganNodesAux_getElem? elimAnd 0 C.nodes hk hr, Nat.zero_add] at hidx
    have hparent : C.nodes[k]? = some (C.nodes[k]'hk) := List.getElem?_eq_getElem hk
    have hkids := hwf.2 k (C.nodes[k]'hk) hparent
    have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    cases hnd : C.nodes[k]'hk with
    | const b =>
      rw [hnd] at hidx
      rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
        (subst hidx; simp [CircuitNode.children] at hc; try omega)
    | var v =>
      rw [hnd] at hidx
      rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
        (subst hidx; simp [CircuitNode.children] at hc; try omega)
    | notGate c₀ =>
      rw [hnd] at hidx
      have hc₀ : c₀ < k := hkids c₀ (by simp [hnd, CircuitNode.children])
      rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
        subst hidx <;> simp [CircuitNode.children] at hc <;> omega
    | andGate kids =>
      rw [hnd] at hidx
      have hkid : ∀ d ∈ kids, d < k := fun d hd => hkids d (by simp [hnd, CircuitNode.children, hd])
      cases elimAnd with
      | false =>
        rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
          subst hidx <;> simp [CircuitNode.children] at hc
        · rcases hc with ⟨d, hd, rfl⟩; have := hkid d hd; omega
        · subst hc; omega
      | true =>
        rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
          subst hidx <;> simp [CircuitNode.children] at hc
        · rcases hc with ⟨d, hd, rfl⟩; have := hkid d hd; omega
        · subst hc; omega
        · subst hc; omega
    | orGate kids =>
      rw [hnd] at hidx
      have hkid : ∀ d ∈ kids, d < k := fun d hd => hkids d (by simp [hnd, CircuitNode.children, hd])
      cases elimAnd with
      | false =>
        rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
          subst hidx <;> simp [CircuitNode.children] at hc
        · rcases hc with ⟨d, hd, rfl⟩; have := hkid d hd; omega
        · subst hc; omega
        · subst hc; omega
      | true =>
        rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx <;>
          subst hidx <;> simp [CircuitNode.children] at hc
        · rcases hc with ⟨d, hd, rfl⟩; have := hkid d hd; omega
        · subst hc; omega

/-- Eliminating `.andGate` produces a vacuously decomposable circuit. -/
theorem demorganCircuit_true_isDecomposable {n : Nat} (C : Circuit n) :
    (demorganCircuit true C).IsDecomposable := by
  intro idx kids hidx
  dsimp only [demorganCircuit] at hidx
  have hidx_lt : idx < (demorganNodesAux true 0 C.nodes).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx
    cases hidx
  rw [demorganNodesAux_length] at hidx_lt
  let k := idx / 3
  let r := idx % 3
  have hkr : 3 * k + r = idx := by omega
  have hk : k < C.nodes.length := by omega
  have hr : r < 3 := Nat.mod_lt idx (by omega)
  rw [← hkr, demorganNodesAux_getElem? true 0 C.nodes hk hr, Nat.zero_add] at hidx
  have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  cases hnd : C.nodes[k]'hk <;> rw [hnd] at hidx <;>
    rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx

/-- Eliminating `.orGate` produces a vacuously deterministic circuit. -/
theorem demorganCircuit_false_isDeterministic {n : Nat} (C : Circuit n) :
    (demorganCircuit false C).IsDeterministic := by
  intro idx kids hidx
  dsimp only [demorganCircuit] at hidx
  have hidx_lt : idx < (demorganNodesAux false 0 C.nodes).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx
    cases hidx
  rw [demorganNodesAux_length] at hidx_lt
  let k := idx / 3
  let r := idx % 3
  have hkr : 3 * k + r = idx := by omega
  have hk : k < C.nodes.length := by omega
  have hr : r < 3 := Nat.mod_lt idx (by omega)
  rw [← hkr, demorganNodesAux_getElem? false 0 C.nodes hk hr, Nat.zero_add] at hidx
  have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  cases hnd : C.nodes[k]'hk <;> rw [hnd] at hidx <;>
    rcases hr012 with hr' | hr' | hr' <;> simp [demorganBlock, hr'] at hidx

private theorem bool_not_any_not {α : Type} (l : List α) (p : α → Bool) :
    (!(l.any fun a => !p a)) = l.all p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem bool_not_all_not {α : Type} (l : List α) (p : α → Bool) :
    (!(l.all fun a => !p a)) = l.any p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Evaluation correctness of `demorganCircuit`: gate `3 * i + 1` matches `C` at gate `i`,
and gate `3 * i + 2` matches its negation. -/
theorem demorganCircuit_evalAt {n : Nat} (elimAnd : Bool) {C : Circuit n}
    (hwf : C.WellFormed) (e : Entity n) :
    ∀ i < C.nodes.length,
      Circuit.evalAt (demorganCircuit elimAnd C).nodes e (3 * i + 1) =
        Circuit.evalAt C.nodes e i ∧
      Circuit.evalAt (demorganCircuit elimAnd C).nodes e (3 * i + 2) =
        !Circuit.evalAt C.nodes e i := by
  have hdwf := demorganCircuit_wellFormed elimAnd hwf
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hpos : C.nodes[i]? = some (C.nodes[i]'hi) := List.getElem?_eq_getElem hi
    have hkids := hwf.2 i (C.nodes[i]'hi) hpos
    have hpos_val : ∀ (nd : CircuitNode n), C.nodes[i]'hi = nd →
        Circuit.evalAt (demorganCircuit elimAnd C).nodes e (3 * i + 1) =
          Circuit.evalAt C.nodes e i := by
      intro nd hnd
      dsimp only [demorganCircuit]
      cases elimAnd
      · have h0 := demorganNodesAux_getElem? false 0 C.nodes hi (by omega : 0 < 3)
        have h1 := demorganNodesAux_getElem? false 0 C.nodes hi (by omega : 1 < 3)
        rw [Nat.zero_add, hnd] at h0 h1
        cases nd with
        | const b =>
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_const _ e h1, Circuit.evalAt_const _ e (hnd ▸ hpos)]
        | var v =>
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_var _ e h1, Circuit.evalAt_var _ e (hnd ▸ hpos)]
        | notGate c =>
          have hci : c < i := hkids c (by simp [hnd, CircuitNode.children])
          simp [demorganBlock] at h1
          have ih1 : Circuit.evalAt (demorganNodesAux false 0 C.nodes) e (3 * c + 1) =
              Circuit.evalAt C.nodes e c := (ih c hci (Nat.lt_trans hci hi)).1
          rw [Circuit.evalAt_notGate _ e h1 (by omega),
            Circuit.evalAt_notGate _ e (hnd ▸ hpos) hci, ih1]
        | andGate kids =>
          have hkid : ∀ c ∈ kids, c < i := fun c hc => hkids c (by simp [hnd, CircuitNode.children, hc])
          rw [Circuit.evalAt_andGate (hnd ▸ hpos) hkid]
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_andGate h1 (fun d hd => by
            simp at hd; rcases hd with ⟨c, hc, rfl⟩; have := hkid c hc; omega), List.all_map]
          exact circList_all_congr fun c hc =>
            (ih c (hkid c hc) (Nat.lt_trans (hkid c hc) hi)).1
        | orGate kids =>
          have hkid : ∀ c ∈ kids, c < i := fun c hc => hkids c (by simp [hnd, CircuitNode.children, hc])
          rw [Circuit.evalAt_orGate (hnd ▸ hpos) hkid]
          simp [demorganBlock] at h0 h1
          rw [Circuit.evalAt_notGate _ e h1 (by omega),
            Circuit.evalAt_andGate h0 (fun d hd => by
              simp at hd; rcases hd with ⟨c, hc, rfl⟩; have := hkid c hc; omega),
            List.all_map]
          have hcong : (kids.all fun c => Circuit.evalAt (demorganNodesAux false 0 C.nodes) e (3 * c + 2)) =
              (kids.all fun c => !Circuit.evalAt C.nodes e c) :=
            circList_all_congr fun c hc => (ih c (hkid c hc) (Nat.lt_trans (hkid c hc) hi)).2
          change (!(kids.all fun c => Circuit.evalAt (demorganNodesAux false 0 C.nodes) e (3 * c + 2))) = _
          rw [hcong, bool_not_all_not]
      · have h0 := demorganNodesAux_getElem? true 0 C.nodes hi (by omega : 0 < 3)
        have h1 := demorganNodesAux_getElem? true 0 C.nodes hi (by omega : 1 < 3)
        rw [Nat.zero_add, hnd] at h0 h1
        cases nd with
        | const b =>
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_const _ e h1, Circuit.evalAt_const _ e (hnd ▸ hpos)]
        | var v =>
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_var _ e h1, Circuit.evalAt_var _ e (hnd ▸ hpos)]
        | notGate c =>
          have hci : c < i := hkids c (by simp [hnd, CircuitNode.children])
          simp [demorganBlock] at h1
          have ih1 : Circuit.evalAt (demorganNodesAux true 0 C.nodes) e (3 * c + 1) =
              Circuit.evalAt C.nodes e c := (ih c hci (Nat.lt_trans hci hi)).1
          rw [Circuit.evalAt_notGate _ e h1 (by omega),
            Circuit.evalAt_notGate _ e (hnd ▸ hpos) hci, ih1]
        | andGate kids =>
          have hkid : ∀ c ∈ kids, c < i := fun c hc => hkids c (by simp [hnd, CircuitNode.children, hc])
          rw [Circuit.evalAt_andGate (hnd ▸ hpos) hkid]
          simp [demorganBlock] at h0 h1
          rw [Circuit.evalAt_notGate _ e h1 (by omega),
            Circuit.evalAt_orGate h0 (fun d hd => by
              simp at hd; rcases hd with ⟨c, hc, rfl⟩; have := hkid c hc; omega),
            List.any_map]
          have hcong : (kids.any fun c => Circuit.evalAt (demorganNodesAux true 0 C.nodes) e (3 * c + 2)) =
              (kids.any fun c => !Circuit.evalAt C.nodes e c) :=
            circList_any_congr fun c hc => (ih c (hkid c hc) (Nat.lt_trans (hkid c hc) hi)).2
          change (!(kids.any fun c => Circuit.evalAt (demorganNodesAux true 0 C.nodes) e (3 * c + 2))) = _
          rw [hcong, bool_not_any_not]
        | orGate kids =>
          have hkid : ∀ c ∈ kids, c < i := fun c hc => hkids c (by simp [hnd, CircuitNode.children, hc])
          rw [Circuit.evalAt_orGate (hnd ▸ hpos) hkid]
          simp [demorganBlock] at h1
          rw [Circuit.evalAt_orGate h1 (fun d hd => by
            simp at hd; rcases hd with ⟨c, hc, rfl⟩; have := hkid c hc; omega), List.any_map]
          exact circList_any_congr fun c hc => (ih c (hkid c hc) (Nat.lt_trans (hkid c hc) hi)).1
    have hev1 : Circuit.evalAt (demorganCircuit elimAnd C).nodes e (3 * i + 1) =
        Circuit.evalAt C.nodes e i := hpos_val (C.nodes[i]'hi) rfl
    have h2 := demorganNodesAux_getElem? elimAnd 0 C.nodes hi (by omega : 2 < 3)
    rw [Nat.zero_add] at h2
    have h2' : (demorganCircuit elimAnd C).nodes[3 * i + 2]? = some (.notGate (3 * i + 1)) := by
      dsimp only [demorganCircuit]; rw [h2]
      cases C.nodes[i]'hi <;> simp [demorganBlock] <;> split_ifs <;> rfl
    have hev2 : Circuit.evalAt (demorganCircuit elimAnd C).nodes e (3 * i + 2) =
        !Circuit.evalAt C.nodes e i := by
      rw [Circuit.evalAt_notGate _ e h2' (by omega), hev1]
    exact ⟨hev1, hev2⟩

/-- `demorganCircuit` computes the same Boolean function as `C`. -/
theorem demorganCircuit_eval {n : Nat} (elimAnd : Bool) {C : Circuit n}
    (hwf : C.WellFormed) (e : Entity n) :
    (demorganCircuit elimAnd C).eval e = C.eval e :=
  (demorganCircuit_evalAt elimAnd hwf e C.root hwf.1).1

/-- **Theorem 6 (Decomposable Part)**: Every well-formed Boolean circuit compiles in linear time
to an equivalent well-formed decomposable circuit whose uniform SHAP scores determine `#SAT(C)`. -/
theorem theorem6_decomposable_reduction {n : Nat} {C : Circuit n} (hwf : C.WellFormed)
    (e : Entity n) :
    let C' := demorganCircuit true C
    C'.WellFormed ∧ C'.IsDecomposable ∧ C'.size = 3 * C.size ∧
      C'.edgeSize ≤ C.edgeSize + 2 * C.size ∧
      (∀ e' : Entity n, C'.eval e' = C.eval e') ∧
      (satCount C.eval : ℚ) =
        (2 : ℚ) ^ n * ((if C'.eval e then 1 else 0) - ∑ x : Fin n, shapUnif C'.eval e x) := by
  intro C'
  have hev : ∀ e' : Entity n, C'.eval e' = C.eval e' := fun e' => demorganCircuit_eval true hwf e'
  have hsat : satCount C.eval = satCount C'.eval := by
    unfold satCount; exact congrArg Finset.card (by ext e'; simp [hev e'])
  refine ⟨demorganCircuit_wellFormed true hwf, demorganCircuit_true_isDecomposable C,
    demorganCircuit_size true C, demorganCircuit_edgeSize_le true C, hev, ?_⟩
  rw [hsat]
  exact lemma7_satCount_eq C'.eval e

/-- **Theorem 6 (Deterministic Part)**: Every well-formed Boolean circuit compiles in linear time
to an equivalent well-formed deterministic circuit whose uniform SHAP scores determine `#SAT(C)`. -/
theorem theorem6_deterministic_reduction {n : Nat} {C : Circuit n} (hwf : C.WellFormed)
    (e : Entity n) :
    let C' := demorganCircuit false C
    C'.WellFormed ∧ C'.IsDeterministic ∧ C'.size = 3 * C.size ∧
      C'.edgeSize ≤ C.edgeSize + 2 * C.size ∧
      (∀ e' : Entity n, C'.eval e' = C.eval e') ∧
      (satCount C.eval : ℚ) =
        (2 : ℚ) ^ n * ((if C'.eval e then 1 else 0) - ∑ x : Fin n, shapUnif C'.eval e x) := by
  intro C'
  have hev : ∀ e' : Entity n, C'.eval e' = C.eval e' := fun e' => demorganCircuit_eval false hwf e'
  have hsat : satCount C.eval = satCount C'.eval := by
    unfold satCount; exact congrArg Finset.card (by ext e'; simp [hev e'])
  refine ⟨demorganCircuit_wellFormed false hwf, demorganCircuit_false_isDeterministic C,
    demorganCircuit_size false C, demorganCircuit_edgeSize_le false C, hev, ?_⟩
  rw [hsat]
  exact lemma7_satCount_eq C'.eval e

/-! ## Section 3: DNF Validity Reduction (`Proposition 8` & `Fact 26`) -/

/-- Lift a `DM02` literal from `Fin n` to `Fin (n + 1)` via `Fin.castSucc`. -/
def liftLit {n : Nat} : Lit n → Lit (n + 1)
  | (v, b) => (v.castSucc, b)

/-- Lift a `DM02` term from `Fin n` to `Fin (n + 1)`. -/
def liftTerm {n : Nat} (t : Term n) : Term (n + 1) :=
  t.map liftLit

/-- Lift a `DM02` DNF formula from `Fin n` to `Fin (n + 1)`. -/
def liftDNF {n : Nat} (φ : DNF n) : DNF (n + 1) :=
  φ.map liftTerm

/-- Append the unit positive term `x_{n}` (`Fin.last n`) to `φ`, forming `φ ∨ x`. -/
def dnfOrLastVar {n : Nat} (φ : DNF n) : DNF (n + 1) :=
  [(Fin.last n, true)] :: liftDNF φ

/-- Restrict an entity on `Fin (n + 1)` to its first `n` coordinates. -/
def restrictInit {n : Nat} (e : Entity (n + 1)) : Entity n :=
  fun v => e v.castSucc

/-- Extend an entity on `Fin n` with value `b` at coordinate `Fin.last n`. -/
def extendLast {n : Nat} (e₀ : Entity n) (b : Bool) : Entity (n + 1) :=
  fun i => if h : i.val < n then e₀ ⟨i.val, h⟩ else b

/-- Restricting `extendLast e₀ b` drops the last coordinate and recovers `e₀`. -/
@[simp] theorem restrictInit_extendLast {n : Nat} (e₀ : Entity n) (b : Bool) :
    restrictInit (extendLast e₀ b) = e₀ := by
  funext v
  simp [restrictInit, extendLast, v.isLt]

/-- Evaluating `extendLast e₀ b` at `Fin.last n` returns `b`. -/
@[simp] theorem extendLast_last {n : Nat} (e₀ : Entity n) (b : Bool) :
    extendLast e₀ b (Fin.last n) = b := by
  simp [extendLast]

/-- Evaluating `extendLast e₀ b` at `v.castSucc` returns `e₀ v`. -/
@[simp] theorem extendLast_castSucc {n : Nat} (e₀ : Entity n) (b : Bool) (v : Fin n) :
    extendLast e₀ b v.castSucc = e₀ v := by
  simp [extendLast, v.isLt]

/-- Extending `restrictInit e` with `e (Fin.last n)` reconstructs `e`. -/
theorem extendLast_restrictInit {n : Nat} (e : Entity (n + 1)) :
    extendLast (restrictInit e) (e (Fin.last n)) = e := by
  funext i
  by_cases hi : i.val < n
  · simp [extendLast, restrictInit, hi]
  · have hil : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    subst hil
    simp [extendLast]

private theorem evalTerm_liftTerm {n : Nat} (t : Term n) (e : Entity (n + 1)) :
    evalTerm (liftTerm t) e = evalTerm t (restrictInit e) := by
  induction t with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    simp [liftTerm, liftLit, evalTerm, evalLit, restrictInit] at ih ⊢
    exact congrArg (_ && ·) ih

private theorem evalDNF_liftDNF {n : Nat} (φ : DNF n) (e : Entity (n + 1)) :
    evalDNF (liftDNF φ) e = evalDNF φ (restrictInit e) := by
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [liftDNF, List.map_cons, evalDNF, List.any_cons]
    rw [evalTerm_liftTerm]
    exact congrArg (_ || ·) ih

/-- Evaluation of `dnfOrLastVar φ`: `e (Fin.last n) || evalDNF φ (restrictInit e)`. -/
theorem evalDNF_dnfOrLastVar {n : Nat} (φ : DNF n) (e : Entity (n + 1)) :
    evalDNF (dnfOrLastVar φ) e = (e (Fin.last n) || evalDNF φ (restrictInit e)) := by
  change (evalTerm [(Fin.last n, true)] e || evalDNF (liftDNF φ) e) = _
  rw [evalDNF_liftDNF]
  simp [evalTerm, evalLit]

/-- Conditional expectation `condExpUnif` always lies in `[0, 1]`. -/
theorem condExpUnif_bounds {n : Nat} (M : Entity n → Bool) (e : Entity n) (S : Finset (Fin n)) :
    0 ≤ condExpUnif M e S ∧ condExpUnif M e S ≤ 1 := by
  unfold condExpUnif
  have hden : (0 : ℚ) < (2 : ℚ) ^ (n - S.card) := by positivity
  have hnonneg : 0 ≤ ∑ e' ∈ cw e S, (if M e' then (1 : ℚ) else 0) :=
    Finset.sum_nonneg fun e' _ => by cases M e' <;> norm_num
  have hle : ∑ e' ∈ cw e S, (if M e' then (1 : ℚ) else 0) ≤ (2 : ℚ) ^ (n - S.card) := by
    calc ∑ e' ∈ cw e S, (if M e' then (1 : ℚ) else 0)
        ≤ ∑ _e' ∈ cw e S, (1 : ℚ) :=
          Finset.sum_le_sum fun e' _ => by cases M e' <;> norm_num
      _ = (2 : ℚ) ^ (n - S.card) := by
          rw [Finset.sum_const, card_cw, nsmul_eq_mul, mul_one]; push_cast; rfl
  exact ⟨div_nonneg hnonneg hden.le, (div_le_one hden).2 hle⟩

/-- **Proposition 8**: A `DM02.DNF` formula `φ` is valid iff `shapUnif (evalDNF (dnfOrLastVar φ)) e (Fin.last n) = 0`
for any entity `e` with `e (Fin.last n) = true`. -/
theorem prop8_dnf_valid_iff_shap_eq_zero {n : Nat} (φ : DNF n) (e : Entity (n + 1))
    (he : e (Fin.last n) = true) :
    (∀ e₀ : Entity n, evalDNF φ e₀ = true) ↔
      shapUnif (evalDNF (dnfOrLastVar φ)) e (Fin.last n) = 0 := by
  have hins : ∀ S ∈ (Finset.univ.erase (Fin.last n)).powerset,
      condExpUnif (evalDNF (dnfOrLastVar φ)) e (insert (Fin.last n) S) = 1 := fun S _ => by
    unfold condExpUnif
    have hsum : ∑ e' ∈ cw e (insert (Fin.last n) S),
        (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) =
        (2 : ℚ) ^ (n + 1 - (insert (Fin.last n) S).card) := by
      have h1 : ∀ e' ∈ cw e (insert (Fin.last n) S),
          (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) = 1 := fun e' he' => by
        rw [evalDNF_dnfOrLastVar, (mem_cw.1 he') (Fin.last n) (Finset.mem_insert_self ..), he]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_cw, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum, div_self (by positivity)]
  have hshap : shapUnif (evalDNF (dnfOrLastVar φ)) e (Fin.last n) =
      ∑ S ∈ (Finset.univ.erase (Fin.last n)).powerset,
        shapWeight (n + 1) S.card * (1 - condExpUnif (evalDNF (dnfOrLastVar φ)) e S) := by
    unfold shapUnif shapProd
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [condExpProd_unif_eq, condExpProd_unif_eq, hins S hS]
  have hterm_nonneg : ∀ S ∈ (Finset.univ.erase (Fin.last n)).powerset,
      0 ≤ shapWeight (n + 1) S.card * (1 - condExpUnif (evalDNF (dnfOrLastVar φ)) e S) :=
    fun S _ => by
      have hw : 0 ≤ shapWeight (n + 1) S.card := by unfold shapWeight; positivity
      have hb := (condExpUnif_bounds (evalDNF (dnfOrLastVar φ)) e S).2
      exact mul_nonneg hw (sub_nonneg.2 hb)
  rw [hshap]
  constructor
  · intro hvalid
    refine Finset.sum_eq_zero fun S _ => ?_
    have hce1 : condExpUnif (evalDNF (dnfOrLastVar φ)) e S = 1 := by
      unfold condExpUnif
      have h1 : ∀ e' ∈ cw e S, (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) = 1 :=
        fun e' _ => by rw [evalDNF_dnfOrLastVar, hvalid (restrictInit e')]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_cw, nsmul_eq_mul, mul_one]
      push_cast; rw [div_self (by positivity)]
    rw [hce1, sub_self, mul_zero]
  · intro hzero e₀
    have hempty_mem : (∅ : Finset (Fin (n + 1))) ∈ (Finset.univ.erase (Fin.last n)).powerset :=
      Finset.mem_powerset.2 (Finset.empty_subset _)
    have hle := Finset.single_le_sum hterm_nonneg hempty_mem
    rw [hzero] at hle
    have hge := hterm_nonneg ∅ hempty_mem
    have hprod0 : shapWeight (n + 1) 0 * (1 - condExpUnif (evalDNF (dnfOrLastVar φ)) e ∅) = 0 :=
      le_antisymm hle hge
    have hwpos : (0 : ℚ) < shapWeight (n + 1) 0 := by
      unfold shapWeight; positivity
    rcases mul_eq_zero.1 hprod0 with hw0 | hce0
    · linarith
    · have hce1 : condExpUnif (evalDNF (dnfOrLastVar φ)) e ∅ = 1 := by linarith
      by_contra hfalse
      have hev_false : evalDNF φ e₀ = false := by cases h : evalDNF φ e₀ <;> simp_all
      let e_bad := extendLast e₀ false
      have hbad_cw : e_bad ∈ cw e ∅ := by simp
      have hbad_eval : evalDNF (dnfOrLastVar φ) e_bad = false := by
        rw [evalDNF_dnfOrLastVar]; simp [e_bad, hev_false]
      have hsum_lt : ∑ e' ∈ cw e ∅, (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) <
          (2 : ℚ) ^ (n + 1) := by
        have hlt_pt : (if evalDNF (dnfOrLastVar φ) e_bad then (1 : ℚ) else 0) < 1 := by
          simp [hbad_eval]
        have hle_pt : ∀ e' ∈ cw e ∅,
            (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) ≤ (1 : ℚ) :=
          fun e' _ => by cases evalDNF (dnfOrLastVar φ) e' <;> norm_num
        have hcard_one : (cw e ∅).card = 2 ^ (n + 1) := by
          rw [card_cw, Finset.card_empty, Nat.sub_zero]
        have hsum_lt' := Finset.sum_lt_sum hle_pt ⟨e_bad, hbad_cw, hlt_pt⟩
        rw [Finset.sum_const, hcard_one, nsmul_eq_mul, mul_one] at hsum_lt'
        exact_mod_cast hsum_lt'
      have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
      have hsum_eq : ∑ e' ∈ cw e ∅, (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0) =
          (2 : ℚ) ^ (n + 1) := by
        calc ∑ e' ∈ cw e ∅, (if evalDNF (dnfOrLastVar φ) e' then (1 : ℚ) else 0)
            = condExpUnif (evalDNF (dnfOrLastVar φ)) e ∅ * (2 : ℚ) ^ (n + 1) := by
              unfold condExpUnif; rw [Finset.card_empty, Nat.sub_zero, div_mul_cancel₀ _ hden_pos.ne']
          _ = (2 : ℚ) ^ (n + 1) := by rw [hce1, one_mul]
      linarith

/-- **Fact 26 (Appendix B)**: Any `ε`-accurate relative approximation (`ε < 1`) recognizes `v = 0`
exactly via `est = 0 ↔ v = 0`. -/
theorem fact26_zero_iff {ε v est : ℚ} (hε : ε < 1) (herr : |est - v| ≤ ε * |v|) :
    est = 0 ↔ v = 0 := by
  constructor
  · intro hest
    by_contra hv
    have hv_pos : 0 < |v| := abs_pos.2 hv
    have hlt : ε * |v| < |v| := mul_lt_of_lt_one_left hv_pos hε
    rw [hest, zero_sub, abs_neg] at herr
    linarith
  · intro hv
    rw [hv, sub_zero, abs_zero, mul_zero] at herr
    exact abs_nonpos_iff.1 herr

/-! ## Section 4: Positive `2-POS-DNF` Clique Encoding & `Lemmas 11–12` -/

/-- Syntactic `k-POS-DNF` predicate: every term has length `≤ k` and positive literals only. -/
def IsKPosDNF (k : Nat) {n : Nat} (φ : DNF n) : Prop :=
  ∀ t ∈ φ, t.length ≤ k ∧ ∀ l ∈ t, l.2 = true

/-- Syntactic `k-NEG-DNF` predicate: every term has length `≤ k` and negative literals only. -/
def IsKNegDNF (k : Nat) {n : Nat} (φ : DNF n) : Prop :=
  ∀ t ∈ φ, t.length ≤ k ∧ ∀ l ∈ t, l.2 = false

/-- Syntactic `k-POS-CNF` predicate: every clause has length `≤ k` and positive literals only. -/
def IsKPosCNF (k : Nat) {n : Nat} (ψ : CNF n) : Prop :=
  ∀ c ∈ ψ, c.length ≤ k ∧ ∀ l ∈ c, l.2 = true

/-- Syntactic `k-NEG-CNF` predicate: every clause has length `≤ k` and negative literals only. -/
def IsKNegCNF (k : Nat) {n : Nat} (ψ : CNF n) : Prop :=
  ∀ c ∈ ψ, c.length ≤ k ∧ ∀ l ∈ c, l.2 = false

/-- Syntactic Horn-CNF predicate: every clause contains at most one positive literal. -/
def IsHornCNF {n : Nat} (ψ : CNF n) : Prop :=
  ∀ c ∈ ψ, (c.filter fun l => l.2).length ≤ 1

/-- Every `k-NEG-CNF` formula is a `Horn-CNF` formula. -/
theorem isKNegCNF_isHornCNF {k n : Nat} {ψ : CNF n} (h : IsKNegCNF k ψ) : IsHornCNF ψ := by
  intro c hc
  have hflt : c.filter (fun l => l.2) = [] :=
    List.filter_eq_nil_iff.2 fun l hl => by simp [(h c hc).2 l hl]
  simp [hflt]

/-- Embed a subset `S : Finset (Fin n)` into `Finset (Fin (n + 1))` via `Fin.castSucc`. -/
def liftSub {n : Nat} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.image Fin.castSucc

/-- Membership characterization for `liftSub S`. -/
@[simp] theorem mem_liftSub {n : Nat} {S : Finset (Fin n)} {x : Fin n} :
    x.castSucc ∈ liftSub S ↔ x ∈ S := by
  simp [liftSub, Fin.castSucc_inj]

/-- `liftSub` preserves subset cardinality. -/
@[simp] theorem card_liftSub {n : Nat} (S : Finset (Fin n)) : (liftSub S).card = S.card :=
  Finset.card_image_of_injective S (Fin.castSucc_injective n)

/-- `Fin.last n` never lies in `liftSub S`. -/
theorem last_notMem_liftSub {n : Nat} (S : Finset (Fin n)) : Fin.last n ∉ liftSub S := by
  intro h
  simp only [liftSub, Finset.mem_image] at h
  rcases h with ⟨v, _, hv⟩
  have hlt := v.isLt
  have hval := congrArg Fin.val hv
  simp at hval
  omega

/-- Every lifted subset `liftSub S` is disjoint from `{Fin.last n}`. -/
theorem liftSub_subset_erase {n : Nat} (S : Finset (Fin n)) :
    liftSub S ⊆ Finset.univ.erase (Fin.last n) := by
  intro z hz
  simp only [liftSub, Finset.mem_image] at hz
  rcases hz with ⟨v, hv, rfl⟩
  exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last v, Finset.mem_univ _⟩

/-- **Lemma 11**: Exact formula for `SHAP(M ∨ x, 1, x)` in terms of `#SAT(¬M, S)`. -/
theorem lemma11_shap_or_lastVar {n : Nat} (M : Entity n → Bool) :
    let M' : Entity (n + 1) → Bool := fun e => M (restrictInit e) || e (Fin.last n)
    let e₁ : Entity (n + 1) := fun _ => true
    shapUnif M' e₁ (Fin.last n) =
      ∑ k ∈ Finset.range (n + 1),
        (shapWeight (n + 1) k / (2 : ℚ) ^ (n + 1 - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (satCountAt (fun e₀ => !M e₀) S : ℚ) := by
  intro M' e₁
  have hcw_sat : ∀ S : Finset (Fin n),
      condExpUnif M' e₁ (insert (Fin.last n) (liftSub S)) - condExpUnif M' e₁ (liftSub S) =
        (satCountAt (fun e₀ => !M e₀) S : ℚ) / (2 : ℚ) ^ (n + 1 - S.card) := by
    intro S
    have h1 : condExpUnif M' e₁ (insert (Fin.last n) (liftSub S)) = 1 := by
      unfold condExpUnif
      have hall : ∀ e' ∈ cw e₁ (insert (Fin.last n) (liftSub S)),
          (if M' e' then (1 : ℚ) else 0) = 1 := fun e' he' => by
        have hlast := (mem_cw.1 he') (Fin.last n) (Finset.mem_insert_self ..)
        simp [M', hlast, e₁]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, card_cw, nsmul_eq_mul, mul_one]
      push_cast; rw [div_self (by positivity)]
    have hdiff : 1 - condExpUnif M' e₁ (liftSub S) =
        ((cw e₁ (liftSub S)).filter (fun e' => !M' e' = true)).card / (2 : ℚ) ^ (n + 1 - S.card) := by
      unfold condExpUnif
      rw [card_liftSub]
      have hpow : (2 : ℚ) ^ (n + 1 - S.card) ≠ 0 := by positivity
      have hcw_sum : (∑ _e' ∈ cw e₁ (liftSub S), (1 : ℚ)) = (2 : ℚ) ^ (n + 1 - S.card) := by
        rw [Finset.sum_const, card_cw, card_liftSub, nsmul_eq_mul, mul_one]; push_cast; rfl
      conv_lhs =>
        rw [one_sub_div hpow]
        lhs
        rw [← hcw_sum, ← Finset.sum_sub_distrib]
      rw [Finset.card_filter]
      push_cast
      refine congrArg (· / (2 : ℚ) ^ (n + 1 - S.card)) (Finset.sum_congr rfl fun e' _ => ?_)
      cases M' e' <;> simp
    have hbij : ((cw e₁ (liftSub S)).filter (fun e' => !M' e' = true)).card =
        satCountAt (fun e₀ => !M e₀) S := by
      unfold satCountAt
      refine Finset.card_bij (fun e' _ => restrictInit e') ?_ ?_ ?_
      · intro e' he'
        simp only [Finset.mem_filter, mem_cw, Bool.not_eq_true'] at he'
        have hm : M (restrictInit e') = false ∧ e' (Fin.last n) = false := by
          simpa [M', Bool.or_eq_false_iff] using he'.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hm.1], fun y hy => ?_⟩
        have h' := he'.1 y.castSucc (mem_liftSub.2 hy)
        simpa [restrictInit, e₁] using h'
      · intro e'₁ he'₁ e'₂ he'₂ hreq
        simp only [Finset.mem_filter, Bool.not_eq_true'] at he'₁ he'₂
        have hm1' : M (restrictInit e'₁) = false ∧ e'₁ (Fin.last n) = false := by
          simpa [M', Bool.or_eq_false_iff] using he'₁.2
        have hm2' : M (restrictInit e'₂) = false ∧ e'₂ (Fin.last n) = false := by
          simpa [M', Bool.or_eq_false_iff] using he'₂.2
        rw [← extendLast_restrictInit e'₁, ← extendLast_restrictInit e'₂, hreq, hm1'.2, hm2'.2]
      · intro e₀ he₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at he₀
        refine ⟨extendLast e₀ false, Finset.mem_filter.2 ⟨mem_cw.2 fun z hz => ?_, ?_⟩,
          restrictInit_extendLast e₀ false⟩
        · simp only [liftSub, Finset.mem_image] at hz
          rcases hz with ⟨y, hy, rfl⟩
          simp [e₁, he₀.2 y hy]
        · simp [M', he₀.1]
    rw [h1, hdiff, hbij]
  have hsum_bij : shapUnif M' e₁ (Fin.last n) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) *
          (satCountAt (fun e₀ => !M e₀) S : ℚ) := by
    unfold shapUnif shapProd
    symm
    refine Finset.sum_bij (fun S _ => liftSub S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.2 (liftSub_subset_erase S)
    · intro S₁ _ S₂ _ h
      ext v
      have := congrArg (fun T => v.castSucc ∈ T) h
      simpa [mem_liftSub] using this
    · intro T hT
      have hTsub := Finset.mem_powerset.1 hT
      let S : Finset (Fin n) := Finset.univ.filter fun v => v.castSucc ∈ T
      refine ⟨S, Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
      ext z
      constructor
      · intro hz
        simp only [liftSub, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨v, hv, rfl⟩; exact hv
      · intro hz
        have hzne : z ≠ Fin.last n := (Finset.mem_erase.1 (hTsub hz)).1
        have hzlt : z.val < n := by
          have := z.isLt
          have : z.val ≠ n := fun h => hzne (Fin.ext h)
          omega
        refine Finset.mem_image.2 ⟨⟨z.val, hzlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext rfl⟩
        exact (show (⟨z.val, hzlt⟩ : Fin n).castSucc = z from Fin.ext rfl).symm ▸ hz
    · intro S _
      rw [condExpProd_unif_eq, condExpProd_unif_eq, hcw_sat S, card_liftSub]
      ring
  rw [hsum_bij]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powerset)
    (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S)))
    (fun S => (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) *
      (satCountAt (fun e₀ => !M e₀) S : ℚ))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.1 hS).2]

/-- Loop-free undirected simple graph over `n` vertices `Fin n`. -/
structure UGraph (n : Nat) where
  -- Symmetric boolean adjacency predicate.
  adj : Fin n → Fin n → Bool
  -- Symmetry of edges.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- No self-loops.
  loopless : ∀ u : Fin n, adj u u = false

/-- Clique predicate for a vertex subset `Y : Finset (Fin n)` in `G`. -/
def UGraph.IsClique {n : Nat} (G : UGraph n) (Y : Finset (Fin n)) : Prop :=
  ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → G.adj u v = true

instance {n : Nat} (G : UGraph n) : DecidablePred G.IsClique := fun Y => by
  unfold UGraph.IsClique
  infer_instance

/-- Finset of all cliques of `G`. -/
def cliqueFinset {n : Nat} (G : UGraph n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun Y => G.IsClique Y

/-- Number `#CLIQUE(G, S)` of cliques of `G` containing `S`. -/
def cliqueCountAt {n : Nat} (G : UGraph n) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun Y : Finset (Fin n) => G.IsClique Y ∧ S ⊆ Y).card

/-- Number `#CLIQUE(G, ℓ)` of cliques of `G` of exact cardinality `ℓ`. -/
def cliqueCountOfCard {n : Nat} (G : UGraph n) (ℓ : Nat) : Nat :=
  (Finset.univ.filter fun Y : Finset (Fin n) => G.IsClique Y ∧ Y.card = ℓ).card

/-- Condition (A): `G` contains at least two distinct isolated vertices. -/
def UGraph.HasIsolatedPair {n : Nat} (G : UGraph n) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ (∀ c : Fin n, G.adj a c = false) ∧ (∀ c : Fin n, G.adj b c = false)

/-- Ordered list of non-edges `(a, b)` (`a ≠ b`, `G.adj a b = false`) of `G`. -/
def nonEdgesList {n : Nat} (G : UGraph n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)).filter
    fun p => decide (p.1 ≠ p.2) && !G.adj p.1 p.2

/-- Equation (16): the `2-POS-DNF` formula `θ(G)` encoding non-edges of `G`. -/
def thetaDNF {n : Nat} (G : UGraph n) : DNF n :=
  (nonEdgesList G).map fun p => [(p.1, true), (p.2, true)]

/-- `thetaDNF G` is syntactically in `2-POS-DNF`. -/
theorem thetaDNF_is2PosDNF {n : Nat} (G : UGraph n) : IsKPosDNF 2 (thetaDNF G) := by
  intro t ht
  simp only [thetaDNF, List.mem_map] at ht
  rcases ht with ⟨p, _, rfl⟩
  refine ⟨by simp, ?_⟩
  intro l hl
  simp at hl
  rcases hl with rfl | rfl <;> rfl

/-- `dnfOrLastVar (thetaDNF G)` is syntactically in `2-POS-DNF`. -/
theorem dnfOrLastVar_thetaDNF_is2PosDNF {n : Nat} (G : UGraph n) :
    IsKPosDNF 2 (dnfOrLastVar (thetaDNF G)) := by
  intro t ht
  simp only [dnfOrLastVar, List.mem_cons] at ht
  rcases ht with rfl | ht
  · refine ⟨by simp, ?_⟩
    intro l hl; simp at hl; subst hl; rfl
  · simp only [liftDNF, List.mem_map] at ht
    rcases ht with ⟨t₀, ht₀, rfl⟩
    have h0 := thetaDNF_is2PosDNF G t₀ ht₀
    refine ⟨by simpa [liftTerm] using h0.1, ?_⟩
    intro l hl
    simp only [liftTerm, List.mem_map] at hl
    rcases hl with ⟨l₀, hl₀, rfl⟩
    cases l₀ with
    | mk v b => simp [liftLit, h0.2 (v, b) hl₀]

/-- `¬θ(G)` accepts an entity `ν` iff `{a | ν a = true}` is a clique of `G`. -/
theorem evalDNF_thetaDNF_eq_false_iff {n : Nat} (G : UGraph n) (ν : Entity n) :
    evalDNF (thetaDNF G) ν = false ↔ G.IsClique (Finset.univ.filter fun a => ν a = true) := by
  have hmem : ∀ p : Fin n × Fin n,
      p ∈ nonEdgesList G ↔ p.1 ≠ p.2 ∧ G.adj p.1 p.2 = false := by
    intro ⟨a, b⟩
    simp [nonEdgesList, List.mem_flatMap, List.mem_map, List.mem_finRange]
  constructor
  · intro hfalse u hu v hv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    by_contra hadj
    have hadj_f : G.adj u v = false := by cases h' : G.adj u v <;> simp_all
    have hp : (u, v) ∈ nonEdgesList G := (hmem (u, v)).2 ⟨huv, hadj_f⟩
    have ht : [(u, true), (v, true)] ∈ thetaDNF G :=
      List.mem_map.2 ⟨(u, v), hp, rfl⟩
    have htrue : evalDNF (thetaDNF G) ν = true := by
      unfold evalDNF
      exact List.any_eq_true.2 ⟨[(u, true), (v, true)], ht, by simp [evalTerm, evalLit, hu, hv]⟩
    simp [hfalse] at htrue
  · intro hcl
    unfold evalDNF
    by_contra hnt
    have htrue : (thetaDNF G).any (fun t => evalTerm t ν) = true := by
      cases h' : (thetaDNF G).any (fun t => evalTerm t ν) <;> simp_all
    rcases List.any_eq_true.1 htrue with ⟨t, ht, htv⟩
    rcases List.mem_map.1 ht with ⟨⟨a, b⟩, hp, rfl⟩
    have hne := (hmem (a, b)).1 hp
    simp [evalTerm, evalLit] at htv
    have hadj := hcl a (Finset.mem_filter.2 ⟨Finset.mem_univ _, htv.1⟩)
      b (Finset.mem_filter.2 ⟨Finset.mem_univ _, htv.2⟩) hne.1
    simp [hne.2] at hadj

/-- Exact bijection between cliques containing `S` and satisfying assignments of `¬θ(G)` with `S` true. -/
theorem cliqueCountAt_eq_satCountAt {n : Nat} (G : UGraph n) (S : Finset (Fin n)) :
    cliqueCountAt G S = satCountAt (fun e₀ => !evalDNF (thetaDNF G) e₀) S := by
  unfold cliqueCountAt satCountAt
  refine Finset.card_bij (fun Y _ a => decide (a ∈ Y)) ?_ ?_ ?_
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun y hy => by simp [hY.2 hy]⟩
    have hflt : Finset.univ.filter (fun a => decide (a ∈ Y) = true) = Y := by
      ext a; simp
    have hcl : evalDNF (thetaDNF G) (fun a => decide (a ∈ Y)) = false :=
      (evalDNF_thetaDNF_eq_false_iff G _).2 (hflt.symm ▸ hY.1)
    simp [hcl]
  · intro Y₁ _ Y₂ _ h
    ext a
    have ha := congrFun h a
    simpa using ha
  · intro e₀ he₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at he₀
    let Y : Finset (Fin n) := Finset.univ.filter fun a => e₀ a = true
    refine ⟨Y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (evalDNF_thetaDNF_eq_false_iff G e₀).1 he₀.1,
      fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀.2 y hy⟩⟩, ?_⟩
    funext a
    simp [Y]

/-- **Lemma 12**: Exact SHAP score of `θ(G) ∨ x` at `(1, x)` as a weighted sum of `#CLIQUE(G, S)`. -/
theorem lemma12_thetaDNF_shap {n : Nat} (G : UGraph n) :
    shapUnif (evalDNF (dnfOrLastVar (thetaDNF G))) (fun _ => true) (Fin.last n) =
      ∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (cliqueCountAt G S : ℚ) := by
  have hev : evalDNF (dnfOrLastVar (thetaDNF G)) =
      fun e : Entity (n + 1) => evalDNF (thetaDNF G) (restrictInit e) || e (Fin.last n) :=
    funext fun e => by rw [evalDNF_dnfOrLastVar, Bool.or_comm]
  rw [hev, lemma11_shap_or_lastVar (evalDNF (thetaDNF G))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hwt : shapWeight (n + 1) k / (2 : ℚ) ^ (n + 1 - k) =
      (1 / (2 * ((n + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
        (1 / (2 : ℚ) ^ (n - k)) := by
    unfold shapWeight
    have hn1k : n + 1 - k - 1 = n - k := by omega
    have hpow_exp : n + 1 - k = (n - k) + 1 := by omega
    rw [hn1k, hpow_exp, pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h3 : (2 : ℚ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [hwt]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  rw [cliqueCountAt_eq_satCountAt]

/-! ## Section 5: Sinclair Amplification, `Lemmas 13–15`, `Theorem 9` & `Corollary 10` -/

/-- Sinclair graph amplification `G^r`: each vertex `a ∈ Fin n` expands to an `r`-clique,
and `(a, i)` connects to `(b, j)` (`a ≠ b`) iff `G.adj a b = true`. -/
def blowupGraph {n : Nat} (G : UGraph n) (r : Nat) : UGraph (n * r) where
  adj u v :=
    let p := finProdFinEquiv.symm u
    let q := finProdFinEquiv.symm v
    (decide (p.1 = q.1) && decide (p.2 ≠ q.2)) || (decide (p.1 ≠ q.1) && G.adj p.1 q.1)
  symm u v := by
    dsimp only
    rcases finProdFinEquiv.symm u with ⟨a, i⟩
    rcases finProdFinEquiv.symm v with ⟨b, j⟩
    have h1 : decide (a = b) = decide (b = a) := by by_cases h : a = b <;> simp [h, eq_comm]
    have h2 : decide (i ≠ j) = decide (j ≠ i) := by by_cases h : i = j <;> simp [h, ne_comm]
    have h3 : decide (a ≠ b) = decide (b ≠ a) := by by_cases h : a = b <;> simp [h, ne_comm]
    rw [h1, h2, h3, G.symm a b]
  loopless u := by
    dsimp only
    simp

/-- Base vertex projection of a subset `T` of `G^r` back to `Fin n`. -/
def witnessBase {n r : Nat} (T : Finset (Fin (n * r))) : Finset (Fin n) :=
  T.image fun u => (finProdFinEquiv.symm u).1

/-- Set `Wit(G^r, S)` of cliques of `G^r` projecting onto `S`. -/
def blowupWit {n : Nat} (G : UGraph n) (r : Nat) (S : Finset (Fin n)) :
    Finset (Finset (Fin (n * r))) :=
  Finset.univ.filter fun T => (blowupGraph G r).IsClique T ∧ witnessBase T = S

/-- Every clique `T` of `G^r` projects to a clique `witnessBase T` of `G`. -/
theorem blowup_witnessBase_isClique {n r : Nat} {G : UGraph n} {T : Finset (Fin (n * r))}
    (hT : (blowupGraph G r).IsClique T) : G.IsClique (witnessBase T) := by
  intro a ha b hb hab
  simp only [witnessBase, Finset.mem_image] at ha hb
  rcases ha with ⟨u, hu, rfl⟩
  rcases hb with ⟨v, hv, rfl⟩
  have huv : u ≠ v := fun h => hab (by subst h; rfl)
  have hadj := hT u hu v hv huv
  dsimp only [blowupGraph] at hadj
  have h1 : decide ((finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1) = false :=
    decide_eq_false hab
  have h2 : decide ((finProdFinEquiv.symm u).1 ≠ (finProdFinEquiv.symm v).1) = true :=
    decide_eq_true hab
  rw [h1, h2] at hadj
  simpa using hadj

/-- **Property (i)**: Distinct cliques `S₁ ≠ S₂` of `G` have disjoint witness sets in `G^r`. -/
theorem blowupWit_disjoint {n : Nat} (G : UGraph n) (r : Nat) {S₁ S₂ : Finset (Fin n)}
    (hne : S₁ ≠ S₂) : Disjoint (blowupWit G r S₁) (blowupWit G r S₂) :=
  Finset.disjoint_left.2 fun _ h1 h2 =>
    hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)

private theorem card_nonempty_finset (r : Nat) :
    Fintype.card {A : Finset (Fin r) // A.Nonempty} = 2 ^ r - 1 := by
  have heq : Fintype.card {A : Finset (Fin r) // A.Nonempty} =
      (Finset.univ.erase (∅ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun A => ⟨A.1, Finset.mem_erase.2 ⟨A.2.ne_empty, Finset.mem_univ _⟩⟩
        invFun := fun A => ⟨A.1, Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 A.2).1⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- **Property (ii)**: If `S` is a clique of `G` and `r ≥ 1`, `|Wit(G^r, S)| = (2^r - 1)^|S|`. -/
theorem blowupWit_card {n : Nat} (G : UGraph n) (r : Nat) (_hr : 1 ≤ r) {S : Finset (Fin n)}
    (hS : G.IsClique S) : (blowupWit G r S).card = (2 ^ r - 1) ^ S.card := by
  let E : {T : Finset (Fin (n * r)) // T ∈ blowupWit G r S} ≃
      ((a : ↥S) → {A : Finset (Fin r) // A.Nonempty}) :=
    { toFun := fun ⟨T, hT⟩ ⟨a, ha⟩ =>
        ⟨Finset.univ.filter fun i : Fin r => finProdFinEquiv (a, i) ∈ T, by
          have hmem : a ∈ witnessBase T := (Finset.mem_filter.1 hT).2.2 ▸ ha
          rcases Finset.mem_image.1 hmem with ⟨u, hu, hua⟩
          refine ⟨(finProdFinEquiv.symm u).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          have hu_eq : finProdFinEquiv (a, (finProdFinEquiv.symm u).2) = u := by
            rw [← hua]
            exact Equiv.apply_symm_apply finProdFinEquiv u
          rwa [hu_eq]⟩
      invFun := fun f =>
        ⟨Finset.univ.filter fun u : Fin (n * r) =>
          ∃ h : (finProdFinEquiv.symm u).1 ∈ S,
            (finProdFinEquiv.symm u).2 ∈ (f ⟨(finProdFinEquiv.symm u).1, h⟩).1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            rcases hu with ⟨hau, _⟩
            rcases hv with ⟨hbv, _⟩
            dsimp only [blowupGraph]
            by_cases hab : (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1
            · have hij : (finProdFinEquiv.symm u).2 ≠ (finProdFinEquiv.symm v).2 := fun h =>
                huv (finProdFinEquiv.symm.injective (Prod.ext hab h))
              rw [decide_eq_true hab, decide_eq_true hij]
              simp
            · have hadj := hS _ hau _ hbv hab
              rw [decide_eq_false hab, decide_eq_true hab, hadj]
              simp
          · ext a
            simp only [witnessBase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, ⟨ha, _⟩, rfl⟩; exact ha
            · intro ha
              rcases (f ⟨a, ha⟩).2 with ⟨i, hi⟩
              refine ⟨finProdFinEquiv (a, i), ⟨?_, ?_⟩, ?_⟩ <;> simp [ha, hi]⟩⟩
      left_inv := fun ⟨T, hT⟩ => by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hbase : witnessBase T = S := (Finset.mem_filter.1 hT).2.2
        constructor
        · rintro ⟨_, hu⟩
          have hu_eq : finProdFinEquiv ((finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2) = u :=
            Equiv.apply_symm_apply finProdFinEquiv u
          rwa [hu_eq] at hu
        · intro hu
          have hmem : (finProdFinEquiv.symm u).1 ∈ S := hbase ▸ Finset.mem_image.2 ⟨u, hu, rfl⟩
          refine ⟨hmem, ?_⟩
          have hu_eq : finProdFinEquiv ((finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2) = u :=
            Equiv.apply_symm_apply finProdFinEquiv u
          rwa [hu_eq]
      right_inv := fun f => by
        funext ⟨a, ha⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact ⟨fun h => h.2, fun hi => ⟨ha, hi⟩⟩ }
  rw [← Fintype.card_coe (blowupWit G r S), Fintype.card_congr E, Fintype.card_fun,
    Fintype.card_coe S, card_nonempty_finset r]

/-- **Property (iii)**: If every clique of `G` has size `≤ ℓ`, every clique of `G^r` has size `≤ ℓ * r`. -/
theorem blowup_clique_card_le {n r ℓ : Nat} {G : UGraph n}
    (hmax : ∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ ℓ)
    {T : Finset (Fin (n * r))} (hT : (blowupGraph G r).IsClique T) :
    T.card ≤ ℓ * r := by
  have hsub : T ⊆ ((witnessBase T) ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv := by
    intro u hu
    refine Finset.mem_image.2 ⟨finProdFinEquiv.symm u, Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨u, hu, rfl⟩, Finset.mem_univ _⟩, Equiv.apply_symm_apply _ u⟩
  have h1 : T.card ≤ (((witnessBase T) ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv).card :=
    Finset.card_le_card hsub
  have h2 : (((witnessBase T) ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv).card ≤
      (witnessBase T).card * r := by
    rw [Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
  have h3 := hmax (witnessBase T) (blowup_witnessBase_isClique hT)
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_right r h3))

private theorem double_count_cliqueCountAt {m : Nat} (G : UGraph m) (k M : Nat)
    (hM : ∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ M) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, cliqueCountAt G S =
      ∑ ℓ ∈ Finset.range (M + 1), Nat.choose ℓ k * cliqueCountOfCard G ℓ := by
  have hLHS : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, cliqueCountAt G S =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ Y ∈ cliqueFinset G, (if S ⊆ Y then 1 else 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold cliqueCountAt cliqueFinset
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => by by_cases h1 : G.IsClique Y <;> by_cases h2 : S ⊆ Y <;> simp [h1, h2]
  rw [hLHS, Finset.sum_comm]
  have hYterm : ∀ Y ∈ cliqueFinset G,
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, if S ⊆ Y then 1 else 0) =
        Nat.choose Y.card k := fun Y _ => by
    rw [← Finset.card_filter]
    have hflt : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => S ⊆ Y) =
        Y.powersetCard k := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.2⟩, h.1⟩⟩
    rw [hflt, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl hYterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := cliqueFinset G)
    (t := Finset.range (M + 1))
    (g := Finset.card)
    (fun Y hY => Finset.mem_range.2 (Nat.lt_succ_of_le (hM Y (Finset.mem_filter.1 hY).2)))
    (fun Y => Nat.choose Y.card k)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hcong : ∀ Y ∈ (cliqueFinset G).filter (fun Y => Y.card = ℓ), Nat.choose Y.card k = Nat.choose ℓ k :=
    fun Y hY => by rw [(Finset.mem_filter.1 hY).2]
  rw [Finset.sum_congr rfl hcong, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hflt2 : (cliqueFinset G).filter (fun Y => Y.card = ℓ) =
      Finset.univ.filter (fun Y : Finset (Fin m) => G.IsClique Y ∧ Y.card = ℓ) := by
    ext Y; simp [cliqueFinset]
  rw [hflt2]; rfl

private theorem sum_cliqueCountOfCard_eq_card {m : Nat} (G : UGraph m) (M : Nat)
    (hM : ∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ M) :
    ∑ ℓ ∈ Finset.range (M + 1), cliqueCountOfCard G ℓ = (cliqueFinset G).card := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := cliqueFinset G)
    (t := Finset.range (M + 1))
    (g := Finset.card)
    (fun Y hY => Finset.mem_range.2 (Nat.lt_succ_of_le (hM Y (Finset.mem_filter.1 hY).2)))
    (fun _ => (1 : Nat))
  have hcard : (cliqueFinset G).card = ∑ _Y ∈ cliqueFinset G, (1 : Nat) := by simp
  rw [hcard, ← hfib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hflt : (cliqueFinset G).filter (fun Y => Y.card = ℓ) =
      Finset.univ.filter (fun Y : Finset (Fin m) => G.IsClique Y ∧ Y.card = ℓ) := by
    ext Y; simp [cliqueFinset]
  rw [hflt]; rfl

/-- **Lemma 13(a)**: Upper bound on `SHAP(θ(G^r) ∨ x, 1, x)` when every clique of `G` has size `≤ ⌊m/3⌋`. -/
theorem lemma13a_upper {n m r : Nat} (G : UGraph n) (_hm1 : 1 ≤ m) (hmn : m ≤ n) (hr : 1 ≤ r)
    (hno : ∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) :
    shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G r)))) (fun _ => true)
        (Fin.last (n * r)) ≤
      (2 : ℚ) ^ (2 * (m / 3) * r + n) / (2 : ℚ) ^ (n * r + 1) := by
  let M : Nat := (m / 3) * r
  have hm3 : m / 3 ≤ n := le_trans (Nat.div_le_self m 3) hmn
  have hMle : M ≤ n * r := Nat.mul_le_mul_right r hm3
  have hmaxGr : ∀ T : Finset (Fin (n * r)), (blowupGraph G r).IsClique T → T.card ≤ M :=
    fun T hT => blowup_clique_card_le hno hT
  have hcl_card : (cliqueFinset (blowupGraph G r)).card ≤ 2 ^ (n + M) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := cliqueFinset (blowupGraph G r))
      (t := (cliqueFinset G).filter fun S => S.card ≤ m / 3)
      (g := witnessBase)
      (fun T hT => by
        have hTc := (Finset.mem_filter.1 hT).2
        have hBc := blowup_witnessBase_isClique hTc
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hBc⟩, hno _ hBc⟩)
      (fun _ => (1 : Nat))
    have hcard : (cliqueFinset (blowupGraph G r)).card =
        ∑ _T ∈ cliqueFinset (blowupGraph G r), (1 : Nat) := by simp
    have hwit_sum : (cliqueFinset (blowupGraph G r)).card =
        ∑ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), (blowupWit G r S).card := by
      rw [hcard, ← hfib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact congrArg Finset.card (by
        unfold blowupWit cliqueFinset
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    rw [hwit_sum]
    have hterm_le : ∀ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3),
        (blowupWit G r S).card ≤ 2 ^ M := fun S hS => by
      have hSc := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2
      have hSlen := (Finset.mem_filter.1 hS).2
      rw [blowupWit_card G r hr hSc]
      have h1 : 2 ^ r - 1 ≤ 2 ^ r := Nat.sub_le _ _
      calc (2 ^ r - 1) ^ S.card ≤ (2 ^ r) ^ S.card := Nat.pow_le_pow_left h1 _
        _ ≤ (2 ^ r) ^ (m / 3) := Nat.pow_le_pow_right (Nat.one_le_pow r 2 (by omega)) hSlen
        _ = 2 ^ M := by rw [← pow_mul, mul_comm]
    calc ∑ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), (blowupWit G r S).card
        ≤ ∑ _S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), 2 ^ M :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ M :=
          Finset.sum_le_sum_of_subset (fun S _ => Finset.mem_powerset.2 (Finset.subset_univ _))
      _ = 2 ^ (n + M) := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, pow_add]
  rw [lemma12_thetaDNF_shap]
  have htrunc : ∀ k ∈ Finset.range (n * r + 1), M < k →
      (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r - k)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
          (cliqueCountAt (blowupGraph G r) S : ℚ) = 0 := by
    intro k _ hMk
    have hzero : ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
        (cliqueCountAt (blowupGraph G r) S : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S.card = k := (Finset.mem_powersetCard.1 hS).2
      have hcnt : cliqueCountAt (blowupGraph G r) S = 0 := by
        rw [cliqueCountAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Y _ hY
        have hYle := hmaxGr Y hY.1
        have hSY := Finset.card_le_card hY.2
        omega
      simp [hcnt]
    rw [hzero, mul_zero]
  have hsplit_sum :
      (∑ k ∈ Finset.range (n * r + 1),
        (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
            (cliqueCountAt (blowupGraph G r) S : ℚ)) =
      ∑ k ∈ Finset.range (M + 1),
        (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
            (cliqueCountAt (blowupGraph G r) S : ℚ) := by
    symm
    refine Finset.sum_subset (fun k hk => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ hMle))) ?_
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    exact htrunc k (Finset.mem_range.2 hk) (by omega)
  rw [hsplit_sum]
  have hterm_le_card : ∀ k ∈ Finset.range (M + 1),
      (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r - k)) *
        (∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
          (cliqueCountAt (blowupGraph G r) S : ℚ)) ≤
      (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - M)) *
        ((cliqueFinset (blowupGraph G r)).card : ℚ) := by
    intro k hk
    have hk_le_M : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hk_le_nr : k ≤ n * r := le_trans hk_le_M hMle
    have hpow_le : (1 / (2 : ℚ) ^ (n * r - k)) ≤ 1 / (2 : ℚ) ^ (n * r - M) := by
      have hpow_nat : (2 : ℚ) ^ (n * r - M) ≤ (2 : ℚ) ^ (n * r - k) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n * r - M ≤ n * r - k)
      exact one_div_le_one_div_of_le (by positivity) hpow_nat
    have hdc : ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
        (cliqueCountAt (blowupGraph G r) S : ℚ) =
        ∑ ℓ ∈ Finset.range (M + 1),
          ((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ) := by
      exact_mod_cast double_count_cliqueCountAt (blowupGraph G r) k M hmaxGr
    have hchoose_id : ((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) /
        (Nat.factorial (n * r) : ℚ) = 1 / ((Nat.choose (n * r) k : Nat) : ℚ) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial hk_le_nr
      have hmulq : ((Nat.choose (n * r) k : Nat) : ℚ) *
          ((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) =
          (Nat.factorial (n * r) : ℚ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact hmul)
      have hch_pos : ((Nat.choose (n * r) k : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hk_le_nr).ne'
      have hfac_pos : (Nat.factorial (n * r) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n * r)).ne'
      rw [div_eq_div_iff hfac_pos hch_pos, one_mul, mul_comm, hmulq]
    have hsum_dc_le : (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) /
        (Nat.factorial (n * r) : ℚ)) *
        (∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
          (cliqueCountAt (blowupGraph G r) S : ℚ)) ≤
        ((cliqueFinset (blowupGraph G r)).card : ℚ) := by
      rw [hdc, hchoose_id, Finset.mul_sum]
      calc ∑ ℓ ∈ Finset.range (M + 1),
            (1 / ((Nat.choose (n * r) k : Nat) : ℚ)) *
              (((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ))
          ≤ ∑ ℓ ∈ Finset.range (M + 1), (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓM : ℓ ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
            have hch_le : ((Nat.choose ℓ k : Nat) : ℚ) ≤ ((Nat.choose (n * r) k : Nat) : ℚ) := by
              exact_mod_cast Nat.choose_le_choose k (le_trans hℓM hMle)
            have hch_pos : (0 : ℚ) < ((Nat.choose (n * r) k : Nat) : ℚ) := by
              exact_mod_cast Nat.choose_pos hk_le_nr
            have hratio : (1 / ((Nat.choose (n * r) k : Nat) : ℚ)) * ((Nat.choose ℓ k : Nat) : ℚ) ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one hch_pos]; exact hch_le
            calc (1 / ((Nat.choose (n * r) k : Nat) : ℚ)) *
                  (((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ))
                = ((1 / ((Nat.choose (n * r) k : Nat) : ℚ)) * ((Nat.choose ℓ k : Nat) : ℚ)) *
                    (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ) := by ring
              _ ≤ 1 * (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ) := by
                  exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
              _ = (cliqueCountOfCard (blowupGraph G r) ℓ : ℚ) := one_mul _
        _ = ((cliqueFinset (blowupGraph G r)).card : ℚ) := by
            exact_mod_cast sum_cliqueCountOfCard_eq_card (blowupGraph G r) M hmaxGr
    have hcoeff_nonneg : 0 ≤ (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - k)) := by
      positivity
    have hdc_nonneg : 0 ≤ (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) /
        (Nat.factorial (n * r) : ℚ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
          (cliqueCountAt (blowupGraph G r) S : ℚ) := by positivity
    calc (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r - k)) *
          (∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
            (cliqueCountAt (blowupGraph G r) S : ℚ))
        = (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - k)) *
            ((((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) /
              (Nat.factorial (n * r) : ℚ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
                (cliqueCountAt (blowupGraph G r) S : ℚ)) := by ring
      _ ≤ (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - k)) *
            ((cliqueFinset (blowupGraph G r)).card : ℚ) :=
          mul_le_mul_of_nonneg_left hsum_dc_le hcoeff_nonneg
      _ ≤ (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - M)) *
            ((cliqueFinset (blowupGraph G r)).card : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hM_le_nr_q : ((M + 1 : Nat) : ℚ) ≤ ((n * r + 1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_le_succ hMle
  have hnr1_pos : ((n * r + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have hpowM : (2 : ℚ) ^ (n * r - M) * (2 : ℚ) ^ M = (2 : ℚ) ^ (n * r) := by
    rw [← pow_add, Nat.sub_add_cancel hMle]
  calc ∑ k ∈ Finset.range (M + 1),
        (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
            (cliqueCountAt (blowupGraph G r) S : ℚ)
      ≤ ∑ _k ∈ Finset.range (M + 1),
          (1 / (2 * ((n * r + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r - M)) *
            ((cliqueFinset (blowupGraph G r)).card : ℚ) := Finset.sum_le_sum hterm_le_card
    _ = ((M + 1 : Nat) : ℚ) * ((1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (1 / (2 : ℚ) ^ (n * r - M)) * ((cliqueFinset (blowupGraph G r)).card : ℚ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((n * r + 1 : Nat) : ℚ) * ((1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
          (1 / (2 : ℚ) ^ (n * r - M)) * ((cliqueFinset (blowupGraph G r)).card : ℚ)) := by
        exact mul_le_mul_of_nonneg_right hM_le_nr_q (by positivity)
    _ = (1 / (2 * (2 : ℚ) ^ (n * r - M))) * ((cliqueFinset (blowupGraph G r)).card : ℚ) := by
        field_simp [hnr1_pos]
    _ ≤ (1 / (2 * (2 : ℚ) ^ (n * r - M))) * (2 : ℚ) ^ (n + M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hcl_card
    _ = (2 : ℚ) ^ (2 * (m / 3) * r + n) / (2 : ℚ) ^ (n * r + 1) := by
        have h2M : 2 * (m / 3) * r + n = M + (n + M) := by dsimp only [M]; ring
        conv_rhs => rw [h2M, pow_add, pow_succ']
        rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
        calc (2 : ℚ) ^ (n + M) * (2 * (2 : ℚ) ^ (n * r))
            = (2 : ℚ) ^ (n + M) * (2 * ((2 : ℚ) ^ (n * r - M) * (2 : ℚ) ^ M)) := by rw [hpowM]
          _ = (2 : ℚ) ^ M * (2 : ℚ) ^ (n + M) * (2 * (2 : ℚ) ^ (n * r - M)) := by ring

/-- **Lemma 13(b)**: Lower bound on `SHAP(θ(G^r) ∨ x, 1, x)` when `G` has an `m`-clique. -/
theorem lemma13b_lower {n m r : Nat} (G : UGraph n) (_hm1 : 1 ≤ m) (_hmn : m ≤ n) (hr : 1 ≤ r)
    (hyes : ∃ S : Finset (Fin n), G.IsClique S ∧ S.card = m) :
    (2 : ℚ) ^ (m * r) / (((n * r + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n * r + 1)) ≤
      shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G r)))) (fun _ => true)
        (Fin.last (n * r)) := by
  rcases hyes with ⟨S, hS_cl, hS_card⟩
  have hsub_cl : ∀ S' ∈ S.powerset, G.IsClique S' := fun S' hS' u hu v hv huv =>
    hS_cl u (Finset.mem_powerset.1 hS' hu) v (Finset.mem_powerset.1 hS' hv) huv
  have hcl_ge : 2 ^ (m * r) ≤ cliqueCountAt (blowupGraph G r) ∅ := by
    have hdisj : (S.powerset : Set (Finset (Fin n))).PairwiseDisjoint (blowupWit G r) :=
      fun S₁ _ S₂ _ hne => blowupWit_disjoint G r hne
    have hbi_sub : S.powerset.biUnion (blowupWit G r) ⊆
        Finset.univ.filter fun Y : Finset (Fin (n * r)) =>
          (blowupGraph G r).IsClique Y ∧ ∅ ⊆ Y := by
      intro T hT
      rcases Finset.mem_biUnion.1 hT with ⟨S', _, hTS'⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hTS').2.1, Finset.empty_subset _⟩
    have hcard_le : (S.powerset.biUnion (blowupWit G r)).card ≤ cliqueCountAt (blowupGraph G r) ∅ :=
      Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hdisj] at hcard_le
    have hsum_eq : ∑ S' ∈ S.powerset, (blowupWit G r S').card =
        ∑ S' ∈ S.powerset, (2 ^ r - 1) ^ S'.card := by
      refine Finset.sum_congr rfl fun S' hS' => blowupWit_card G r hr (hsub_cl S' hS')
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S.powerset)
      (t := Finset.range (m + 1))
      (g := Finset.card)
      (fun S' hS' => Finset.mem_range.2 (Nat.lt_succ_of_le (hS_card ▸ Finset.card_le_card (Finset.mem_powerset.1 hS'))))
      (fun S' => (2 ^ r - 1) ^ S'.card)
    have hsum_range : ∑ S' ∈ S.powerset, (2 ^ r - 1) ^ S'.card =
        ∑ ℓ ∈ Finset.range (m + 1), Nat.choose m ℓ * (2 ^ r - 1) ^ ℓ * 1 ^ (m - ℓ) := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hflt : S.powerset.filter (fun S' => S'.card = ℓ) = S.powersetCard ℓ := by
        ext S'; simp [Finset.mem_powersetCard]
      have hcong : ∀ S' ∈ S.powersetCard ℓ, (2 ^ r - 1) ^ S'.card = (2 ^ r - 1) ^ ℓ :=
        fun S' hS' => by rw [(Finset.mem_powersetCard.1 hS').2]
      rw [hflt, Finset.sum_congr rfl hcong, Finset.sum_const, Finset.card_powersetCard, hS_card,
        smul_eq_mul, one_pow, mul_one]
    have hpow_bin : ∑ ℓ ∈ Finset.range (m + 1), Nat.choose m ℓ * (2 ^ r - 1) ^ ℓ * 1 ^ (m - ℓ) =
        2 ^ (m * r) := by
      have hb := add_pow (2 ^ r - 1) 1 m
      have h1 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel (Nat.one_le_pow r 2 (by omega))
      rw [h1, ← pow_mul, mul_comm r m] at hb
      rw [hb]
      simp only [Nat.cast_id]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    omega
  rw [lemma12_thetaDNF_shap]
  have hnonneg : ∀ k ∈ Finset.range (n * r + 1),
      0 ≤ (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r - k) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r - k)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard k,
          (cliqueCountAt (blowupGraph G r) S : ℚ) := fun k _ => by positivity
  have hk0 := Finset.single_le_sum hnonneg (Finset.mem_range.2 (Nat.zero_lt_succ (n * r)))
  have hterm0 : (1 / (2 * ((n * r + 1 : Nat) : ℚ))) *
      (((Nat.factorial 0 * Nat.factorial (n * r - 0) : Nat) : ℚ) / (Nat.factorial (n * r) : ℚ)) *
      (1 / (2 : ℚ) ^ (n * r - 0)) *
      ∑ S ∈ (Finset.univ : Finset (Fin (n * r))).powersetCard 0,
        (cliqueCountAt (blowupGraph G r) S : ℚ) =
      (cliqueCountAt (blowupGraph G r) ∅ : ℚ) / (((n * r + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n * r + 1)) := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.sub_zero, Nat.factorial_zero, one_mul]
    have hfac : (Nat.factorial (n * r) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n * r)).ne'
    rw [div_self hfac, mul_one, pow_succ']
    ring
  rw [hterm0] at hk0
  have hcl_q : (2 : ℚ) ^ (m * r) ≤ (cliqueCountAt (blowupGraph G r) ∅ : ℚ) := by exact_mod_cast hcl_ge
  exact le_trans (div_le_div_of_nonneg_right hcl_q (by positivity)) hk0

/-- Explicit constructive `0`-BB threshold `n_ε` for **Lemma 14**. -/
def gapThreshold (ε : ℚ) : Nat :=
  max 10 (((1 + ε) / (1 - ε)).num.toNat + 1)

private theorem cube_add_one_le_two_pow {n : Nat} (hn : 10 ≤ n) : n ^ 3 + 1 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h10 : 10 ≤ k + 10 := by omega
    have hpow : (k + 10) ^ 3 + 1 ≤ 2 ^ (k + 10) := ih h10
    have hm2 : 10 * (k + 10) ^ 2 ≤ (k + 10) ^ 3 := by
      rw [show (k + 10) ^ 3 = (k + 10) * (k + 10) ^ 2 by ring]
      exact Nat.mul_le_mul_right ((k + 10) ^ 2) h10
    have halg : (k + 1 + 10) ^ 3 + 1 ≤ 2 * ((k + 10) ^ 3 + 1) := by nlinarith
    have h2 : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by rw [Nat.add_right_comm, pow_succ']
    linarith

/-- **Lemma 14 (Appendix C.1)**: Constructive pure-`ℚ` separation gap for `n ≥ gapThreshold ε` and `m ≥ 1`. -/
theorem lemma14_threshold {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {n m : Nat}
    (hn : gapThreshold ε ≤ n) (hm : 1 ≤ m) :
    (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1)) <
      (1 - ε) * ((2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 1))) := by
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have h1mε : 0 < 1 - ε := sub_pos.2 hε1
  let q : ℚ := (1 + ε) / (1 - ε)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1mε.le
  have hqnum0 : (0 : Int) ≤ q.num := Rat.num_nonneg.2 hq0
  have hq_le_num : q ≤ (q.num.toNat : ℚ) := by
    have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
    have hnum_eq : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hqnum0
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ ≤ (q.num : ℚ) := div_le_self (by exact_mod_cast hqnum0) hden
      _ = (q.num.toNat : ℚ) := hnum_eq.symm
  have hq_lt_n : q < (n : ℚ) := by
    have hnK : q.num.toNat + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hlt1 : (q.num.toNat : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : q.num.toNat < n)
    exact lt_of_le_of_lt hq_le_num hlt1
  have hn_lt_pow : (n : ℚ) < (2 : ℚ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hcube_le_pow : ((n ^ 3 + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ n := by
    exact_mod_cast cube_add_one_le_two_pow hn10
  have h3n_le_n2 : 3 * n ≤ n ^ 2 := by nlinarith
  have hm_gap : 2 * (m / 3) * n ^ 2 + n ^ 2 ≤ m * n ^ 2 := by
    have hm3 : 2 * (m / 3) + 1 ≤ m := by omega
    calc 2 * (m / 3) * n ^ 2 + n ^ 2 = (2 * (m / 3) + 1) * n ^ 2 := by ring
      _ ≤ m * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hm3
  have hcore : q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n) < (2 : ℚ) ^ (n ^ 2) := by
    have hq_lt_pow : q < (2 : ℚ) ^ n := lt_trans hq_lt_n hn_lt_pow
    have hprod1 : q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n) < (2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) := by
      have h1 : q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n) < (2 : ℚ) ^ n * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n) :=
        mul_lt_mul_of_pos_right hq_lt_pow (by positivity)
      have h2 : (2 : ℚ) ^ n * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n) ≤
          (2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube_le_pow (by positivity)) (by positivity)
      exact lt_of_lt_of_le h1 h2
    have h23 : (2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) = (2 : ℚ) ^ (3 * n) := by
      rw [show 3 * n = n + (n + n) by ring, pow_add, pow_add]
    have h2n2 : (2 : ℚ) ^ (3 * n) ≤ (2 : ℚ) ^ (n ^ 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) h3n_le_n2
    exact lt_of_lt_of_le (h23 ▸ hprod1) h2n2
  have hscaled : q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n)) <
      (2 : ℚ) ^ (m * n ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hcore (by positivity : (0 : ℚ) < (2 : ℚ) ^ (2 * (m / 3) * n ^ 2))
    have hlhs : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2) * (q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ n)) =
        q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n)) := by
      rw [pow_add]; ring
    have hrhs : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2) * (2 : ℚ) ^ (n ^ 2) ≤ (2 : ℚ) ^ (m * n ^ 2) := by
      rw [← pow_add]
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm_gap
    exact lt_of_lt_of_le (hlhs ▸ hmul) hrhs
  have hden : (0 : ℚ) < (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 1)) := by positivity
  have h1 : (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1)) <
      (1 - ε) * ((2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 1))) ↔
      q * (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n)) < (2 : ℚ) ^ (m * n ^ 2) := by
    have hp2 : (2 : ℚ) ^ (n ^ 3 + 1) ≠ 0 := by positivity
    have hnp : ((n ^ 3 + 1 : Nat) : ℚ) ≠ 0 := by positivity
    dsimp only [q]
    field_simp [h1mε.ne', hp2, hnp]
  exact h1.2 hscaled

private theorem lemma12_thetaDNF_shap_nonneg {n : Nat} (G : UGraph n) :
    0 ≤ shapUnif (evalDNF (dnfOrLastVar (thetaDNF G))) (fun _ => true) (Fin.last n) := by
  rw [lemma12_thetaDNF_shap]
  exact Finset.sum_nonneg fun k _ => by positivity

private theorem theorem9_arith_upper {ε s v upper : ℚ} (hε0 : 0 ≤ ε) (hv0 : 0 ≤ v)
    (herr : |s - v| ≤ ε * |v|) (hv : v ≤ upper) : s ≤ (1 + ε) * upper := by
  rw [abs_of_nonneg hv0] at herr
  have hs : s ≤ (1 + ε) * v := by linarith [(abs_le.1 herr).2]
  exact le_trans hs (mul_le_mul_of_nonneg_left hv (by linarith))

private theorem theorem9_arith_lower {ε s v lower τ : ℚ} (hε1 : ε < 1) (hv0 : 0 ≤ v)
    (herr : |s - v| ≤ ε * |v|) (hv : lower ≤ v) (hgap : τ < (1 - ε) * lower) : τ < s := by
  rw [abs_of_nonneg hv0] at herr
  have hs : (1 - ε) * v ≤ s := by linarith [(abs_le.1 herr).1]
  exact lt_of_lt_of_le hgap (le_trans (mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hε1.le)) hs)

/-- **Theorem 9 (Unconditional GapClique-to-`ε`-PRA Reduction on `2-POS-DNF`)**:
For any graph `G : UGraph n`, `1 ≤ m ≤ n`, `n ≥ gapThreshold ε`, and any `ε`-relative approximation
`s` of the `2-POS-DNF` formula `θ(G^{n^2}) ∨ x` at `(1, x)`:
thresholding `s > (1 + ε) * 2^{2 ⌊m/3⌋ n^2 + n} / 2^{n^3 + 1}` separates `yes` (`clique ≥ m`) from
`no` (`all cliques ≤ ⌊m/3⌋`), boosting any `≥ 3/4`-probability `ε`-PRA to a `≥ 3/4`-probability
decider for `GapClique`. -/
theorem theorem9_gapClique_to_pra {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {n m : Nat}
    (G : UGraph n) (hn : gapThreshold ε ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (s : ℚ)
    (herr : |s - shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
        (fun _ => true) (Fin.last (n * n ^ 2))| ≤
      ε * |shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
        (fun _ => true) (Fin.last (n * n ^ 2))|) :
    let τ : ℚ := (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1))
    IsKPosDNF 2 (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))) ∧
    ((∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) → s ≤ τ) ∧
    ((∃ Y : Finset (Fin n), G.IsClique Y ∧ Y.card = m) → τ < s) := by
  intro τ
  have hr1 : 1 ≤ n ^ 2 := by
    have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
    exact Nat.one_le_pow 2 n (by omega)
  have hpow_eq : n * n ^ 2 = n ^ 3 := by ring
  refine ⟨dnfOrLastVar_thetaDNF_is2PosDNF (blowupGraph G (n ^ 2)), ?_, ?_⟩
  · intro hno
    have h13a := lemma13a_upper G hm1 hmn hr1 hno
    have hupper_eq : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n * n ^ 2 + 1) =
        (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1) := by rw [hpow_eq]
    exact theorem9_arith_upper hε0 (lemma12_thetaDNF_shap_nonneg _) herr (hupper_eq ▸ h13a)
  · intro hyes
    have h13b := lemma13b_lower G hm1 hmn hr1 hyes
    have hlower_eq : (2 : ℚ) ^ (m * n ^ 2) / (((n * n ^ 2 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n * n ^ 2 + 1)) =
        (2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 1)) := by rw [hpow_eq]
    exact theorem9_arith_lower hε1 (lemma12_thetaDNF_shap_nonneg _) herr (hlower_eq ▸ h13b)
      (lemma14_threshold hε0 hε1 hn hm1)

/-- Discrete probability boosting corollary for `Theorem 9`: over any finite sample space `Ω`
with rational weights `D` summing to `1`, if `A : Ω → ℚ` lies within relative error `ε` of `v`
with weight `≥ 3/4`, the `GapClique` threshold decision succeeds with weight `≥ 3/4`. -/
theorem theorem9_prob_bound {Ω : Type*} [Fintype Ω] (D : Ω → ℚ)
    (hD_nonneg : ∀ ω, 0 ≤ D ω)
    (A : Ω → ℚ) {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {n m : Nat}
    (G : UGraph n) (hn : gapThreshold ε ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hacc : (3 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
      |A ω - shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
          (fun _ => true) (Fin.last (n * n ^ 2))| ≤
        ε * |shapUnif (evalDNF (dnfOrLastVar (thetaDNF (blowupGraph G (n ^ 2)))))
          (fun _ => true) (Fin.last (n * n ^ 2))|), D ω) :
    let τ : ℚ := (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1))
    ((∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) →
      (3 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => A ω ≤ τ), D ω) ∧
    ((∃ Y : Finset (Fin n), G.IsClique Y ∧ Y.card = m) →
      (3 / 4 : ℚ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => τ < A ω), D ω) := by
  intro τ
  constructor
  · intro hno
    refine le_trans hacc (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hD_nonneg ω)
    intro ω hω
    have herr := (Finset.mem_filter.1 hω).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (theorem9_gapClique_to_pra hε0 hε1 G hn hm1 hmn (A ω) herr).2.1 hno⟩
  · intro hyes
    refine le_trans hacc (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hD_nonneg ω)
    intro ω hω
    have herr := (Finset.mem_filter.1 hω).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (theorem9_gapClique_to_pra hε0 hε1 G hn hm1 hmn (A ω) herr).2.2 hyes⟩

/-- Invert polarity of all features of an entity (`InvPol(e)`). -/
def invPolEntity {n : Nat} (e : Entity n) : Entity n :=
  fun x => !e x

/-- Feature-polarity inversion `invPolEntity` is an involution. -/
@[simp] theorem invPolEntity_invPolEntity {n : Nat} (e : Entity n) :
    invPolEntity (invPolEntity e) = e := by
  funext x; simp [invPolEntity]

/-- Invert polarity of all inputs of a classifier (`InvPol(M)`). -/
def invPolPred {n : Nat} (M : Entity n → Bool) : Entity n → Bool :=
  fun e => M (invPolEntity e)

/-- **Lemma 15**: Inverting feature polarity leaves uniform SHAP scores invariant. -/
theorem lemma15_invPol {n : Nat} (M : Entity n → Bool) (e : Entity n) (x : Fin n) :
    shapUnif (invPolPred M) (invPolEntity e) x = shapUnif M e x := by
  have hce : ∀ S : Finset (Fin n),
      condExpUnif (invPolPred M) (invPolEntity e) S = condExpUnif M e S := fun S => by
    unfold condExpUnif
    refine congrArg (· / (2 : ℚ) ^ (n - S.card)) ?_
    refine Finset.sum_bij (fun e' _ => invPolEntity e') ?_ ?_ ?_ ?_
    · intro e' he'
      refine mem_cw.2 fun y hy => ?_
      simp [invPolEntity, (mem_cw.1 he') y hy]
    · intro e₁ _ e₂ _ h
      have := congrArg invPolEntity h
      simpa using this
    · intro e₀ he₀
      refine ⟨invPolEntity e₀, mem_cw.2 fun y hy => ?_, invPolEntity_invPolEntity e₀⟩
      dsimp only [invPolEntity]
      rw [(mem_cw.1 he₀) y hy]
    · intro e' _
      rfl
  unfold shapUnif shapProd
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [condExpProd_unif_eq, condExpProd_unif_eq, condExpProd_unif_eq, condExpProd_unif_eq, hce, hce]

/-- **Equation (18)**: Negating a Boolean classifier flips the sign of its SHAP score. -/
theorem shapProd_not {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n) (x : Fin n) :
    shapProd p (fun e' => !M e') e x = -shapProd p M e x := by
  unfold shapProd
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [condExpProd_not, condExpProd_not]
  ring

/-- **Equation (18) (Uniform Case)**: `SHAP_U(¬M, e, x) = -SHAP_U(M, e, x)`. -/
theorem shapUnif_not {n : Nat} (M : Entity n → Bool) (e : Entity n) (x : Fin n) :
    shapUnif (fun e' => !M e') e x = -shapUnif M e x :=
  shapProd_not _ M e x

/-- Flip polarity of every literal in a `DM02` DNF formula (preserving `evalDNF` under `invPolEntity`). -/
def invPolDNF {n : Nat} (φ : DNF n) : DNF n :=
  φ.map (List.map fun (v, b) => (v, !b))

/-- Negate a `DM02` DNF formula into a `DM02` CNF formula via De Morgan's law. -/
def negateDNFToCNF {n : Nat} (φ : DNF n) : CNF n :=
  φ.map (List.map fun (v, b) => (v, !b))

/-- Flip polarity of every literal in a `DM02` CNF formula. -/
def invPolCNF {n : Nat} (ψ : CNF n) : CNF n :=
  ψ.map (List.map fun (v, b) => (v, !b))

/-- `evalDNF (invPolDNF φ) e` equals `evalDNF φ (invPolEntity e)`. -/
theorem evalDNF_invPolDNF {n : Nat} (φ : DNF n) (e : Entity n) :
    evalDNF (invPolDNF φ) e = evalDNF φ (invPolEntity e) := by
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [invPolDNF, List.map_cons, evalDNF, List.any_cons] at ih ⊢
    have ht : evalTerm (t.map fun (v, b) => (v, !b)) e = evalTerm t (invPolEntity e) := by
      induction t with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, b⟩
        simp only [List.map_cons, evalTerm, List.all_cons, evalLit, invPolEntity] at ihr ⊢
        cases b <;> simp [ihr]
    rw [ht, ih]

/-- `evalCNF (negateDNFToCNF φ) e` equals `!evalDNF φ e`. -/
theorem evalCNF_negateDNFToCNF {n : Nat} (φ : DNF n) (e : Entity n) :
    evalCNF (negateDNFToCNF φ) e = !evalDNF φ e := by
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [negateDNFToCNF, List.map_cons, evalCNF, List.all_cons, evalDNF, List.any_cons] at ih ⊢
    have ht : evalClause (t.map fun (v, b) => (v, !b)) e = !evalTerm t e := by
      induction t with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, b⟩
        simp only [List.map_cons, evalClause, List.any_cons, evalTerm, List.all_cons, evalLit] at ihr ⊢
        cases b <;> cases e v <;> simp [ihr]
    rw [ht, ih, Bool.not_or]

/-- `evalCNF (invPolCNF ψ) e` equals `evalCNF ψ (invPolEntity e)`. -/
theorem evalCNF_invPolCNF {n : Nat} (ψ : CNF n) (e : Entity n) :
    evalCNF (invPolCNF ψ) e = evalCNF ψ (invPolEntity e) := by
  induction ψ with
  | nil => rfl
  | cons c rest ih =>
    simp only [invPolCNF, List.map_cons, evalCNF, List.all_cons] at ih ⊢
    have hc : evalClause (c.map fun (v, b) => (v, !b)) e = evalClause c (invPolEntity e) := by
      induction c with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, b⟩
        simp only [List.map_cons, evalClause, List.any_cons, evalLit, invPolEntity] at ihr ⊢
        cases b <;> simp [ihr]
    rw [hc, ih]

/-- **Corollary 10**: The `2-POS-DNF` non-approximability witness `φ` transforms in linear time
to `2-NEG-DNF`, `2-NEG-CNF` (Horn), and `2-POS-CNF` with identical relative accuracy. -/
theorem corollary10_four_classes {n : Nat} (φ : DNF n) (hφ : IsKPosDNF 2 φ) (e : Entity n)
    (x : Fin n) :
    let φ_negDNF := invPolDNF φ
    let ψ_negCNF := negateDNFToCNF φ
    let ψ_posCNF := invPolCNF ψ_negCNF
    IsKNegDNF 2 φ_negDNF ∧ IsKNegCNF 2 ψ_negCNF ∧ IsHornCNF ψ_negCNF ∧ IsKPosCNF 2 ψ_posCNF ∧
    shapUnif (evalDNF φ_negDNF) (invPolEntity e) x = shapUnif (evalDNF φ) e x ∧
    shapUnif (evalCNF ψ_negCNF) e x = -shapUnif (evalDNF φ) e x ∧
    shapUnif (evalCNF ψ_posCNF) (invPolEntity e) x = -shapUnif (evalDNF φ) e x := by
  intro φ_negDNF ψ_negCNF ψ_posCNF
  have h1 : IsKNegDNF 2 φ_negDNF := by
    intro t ht
    rcases List.mem_map.1 ht with ⟨t₀, ht₀, rfl⟩
    refine ⟨by simpa using (hφ t₀ ht₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = true := (hφ t₀ ht₀).2 (v, b) hvb
    simp [hb]
  have h2 : IsKNegCNF 2 ψ_negCNF := by
    intro c hc
    rcases List.mem_map.1 hc with ⟨t₀, ht₀, rfl⟩
    refine ⟨by simpa using (hφ t₀ ht₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = true := (hφ t₀ ht₀).2 (v, b) hvb
    simp [hb]
  have h3 : IsHornCNF ψ_negCNF := isKNegCNF_isHornCNF h2
  have h4 : IsKPosCNF 2 ψ_posCNF := by
    intro c hc
    rcases List.mem_map.1 hc with ⟨c₀, hc₀, rfl⟩
    refine ⟨by simpa using (h2 c₀ hc₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = false := (h2 c₀ hc₀).2 (v, b) hvb
    simp [hb]
  have hs1 : shapUnif (evalDNF φ_negDNF) (invPolEntity e) x = shapUnif (evalDNF φ) e x := by
    rw [show evalDNF φ_negDNF = invPolPred (evalDNF φ) from funext (evalDNF_invPolDNF φ)]
    exact lemma15_invPol (evalDNF φ) e x
  have hs2 : shapUnif (evalCNF ψ_negCNF) e x = -shapUnif (evalDNF φ) e x := by
    rw [show evalCNF ψ_negCNF = fun e' => !evalDNF φ e' from funext (evalCNF_negateDNFToCNF φ)]
    exact shapUnif_not (evalDNF φ) e x
  have hs3 : shapUnif (evalCNF ψ_posCNF) (invPolEntity e) x = -shapUnif (evalDNF φ) e x := by
    rw [show evalCNF ψ_posCNF = invPolPred (evalCNF ψ_negCNF) from funext (evalCNF_invPolCNF ψ_negCNF),
      lemma15_invPol (evalCNF ψ_negCNF) e x, hs2]
  exact ⟨h1, h2, h3, h4, hs1, hs2, hs3⟩

end PNP.ArenasBBL23SHAPNonApproxCore
