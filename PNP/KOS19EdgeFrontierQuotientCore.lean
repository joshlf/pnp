/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS19EdgeFrontierBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Frontier Quotients, Proof-Trees, & Repaired `Lemma 4.1` (`KOS '19` §2–§4)

This module builds the proof-tree semantics, structural `Var` calculus, and repaired
edge-frontier quotient decompositions on top of `PNP.KOS19EdgeFrontierBase`, following Mrinal Kumar,
Rafael Oliveira, and Ramprasad Saptharishi (*Towards Optimal Depth Reductions for Syntactically
Multilinear Circuits*, *ICALP 2019*, LIPIcs Vol. 132, Art. 78,
`https://doi.org/10.4230/LIPIcs.ICALP.2019.78`; OA `arXiv:1902.07063`):

1. **Proof-Trees, `v`-Snipped Proof-Trees, & Gate Quotients (`Section 1`, `Lemma 2.5`, `Obs. 2.6–2.7`):**
   - Defines explicit proof-trees (`PTree`), `v`-snipped proof-trees (`SnippedTree`), and gate
     quotients `[u : v]` (`gateQuot`), proves `Lemma 2.5` (`[u]` and `[u : v]` equal sums of
     proof-tree values), identifies `Var(u)` / `Var(u : v)` with coordinatewise suprema over
     proof-trees, and proves `Observation 2.6` and `Observation 2.7` via explicit tree grafting.
2. **Repaired Edge-Frontiers & Decomposition (`Section 2`, `Def. 3.1`, `Lemma 4.1`):**
   - Implements the repaired edge-frontier definitions (`[KOS19-E6]`): `frontierMul` (`F_m^×`)
     uses exclusively right edges `(w, w_R)`, `frontierAdd` (`F_m^+`) is port-indexed by
     `(w, side ∈ {L, R})` so repeated children are never undercounted, and sums are restricted to
     rightmost-path reachable gates.
   - Proves `(4.2)` for `m ≥ 2` and `(4.3)` for `1 ≤ m ≤ |Var(u : v)|` without the redundant
     `|Var(v)| < m` restriction (`[KOS19-E5]`), together with kernel-checked witnesses showing
     where the unoriented `(4.2)`/`m = 1` formulations fail.
-/

set_option autoImplicit false

namespace PNP.KOS19EdgeFrontierQuotientCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.KOS19EdgeFrontierBase

/-! ## Section 1: Proof-Trees, `v`-Snipped Proof-Trees, & Gate Quotients (`Lemma 2.5`, `Obs. 2.6–2.7`) -/

/-- Explicit proof-tree rooted at a gate `u` of a binary circuit (`Definition 2.1`).
At `+` gates, exactly one branch is taken; at `×` gates, both children are included. -/
inductive PTree (F : Type) (n : Nat) where
  | const : Nat → F → PTree F n
  | var   : Nat → Fin n → PTree F n
  | addL  : Nat → PTree F n → PTree F n
  | addR  : Nat → PTree F n → PTree F n
  | mul   : Nat → PTree F n → PTree F n → PTree F n

/-- Explicit `v`-snipped proof-tree (`Definition 2.1`): a proof-tree whose rightmost path stops
at gate `v`, replacing `v` by a leaf labeled `1`. -/
inductive SnippedTree (F : Type) (n : Nat) where
  | stop : Nat → SnippedTree F n
  | addL : Nat → SnippedTree F n → SnippedTree F n
  | addR : Nat → SnippedTree F n → SnippedTree F n
  | mul  : Nat → PTree F n → SnippedTree F n → SnippedTree F n

/-- Root gate index of a `PTree`. -/
def PTree.root {F : Type} {n : Nat} : PTree F n → Nat
  | .const u _ => u
  | .var u _   => u
  | .addL u _  => u
  | .addR u _  => u
  | .mul u _ _ => u

/-- Root gate index of a `SnippedTree`. -/
def SnippedTree.root {F : Type} {n : Nat} : SnippedTree F n → Nat
  | .stop v    => v
  | .addL u _  => u
  | .addR u _  => u
  | .mul u _ _ => u

/-- Monomial value computed by a `PTree` (`Definition 2.1`). -/
noncomputable def PTree.eval {F : Type} [CommSemiring F] {n : Nat} :
    PTree F n → MvPolynomial (Fin n) F
  | .const _ c  => MvPolynomial.C c
  | .var _ i    => MvPolynomial.X i
  | .addL _ t   => t.eval
  | .addR _ t   => t.eval
  | .mul _ l r  => l.eval * r.eval

/-- Monomial value computed by a `SnippedTree` (replacing the snipped stop node `v` with `1`). -/
noncomputable def SnippedTree.eval {F : Type} [CommSemiring F] {n : Nat} :
    SnippedTree F n → MvPolynomial (Fin n) F
  | .stop _     => 1
  | .addL _ t   => t.eval
  | .addR _ t   => t.eval
  | .mul _ l r  => l.eval * r.eval

/-- Coordinatewise `x_i`-degree vector of a `PTree`. -/
def PTree.exp {F : Type} {n : Nat} : PTree F n → (Fin n → Nat)
  | .const _ _  => fun _ => 0
  | .var _ i    => varSingle i
  | .addL _ t   => t.exp
  | .addR _ t   => t.exp
  | .mul _ l r  => varAdd l.exp r.exp

/-- Coordinatewise `x_i`-degree vector of a `SnippedTree`. -/
def SnippedTree.exp {F : Type} {n : Nat} : SnippedTree F n → (Fin n → Nat)
  | .stop _     => fun _ => 0
  | .addL _ t   => t.exp
  | .addR _ t   => t.exp
  | .mul _ l r  => varAdd l.exp r.exp

/-- Whether gate `w` appears on the rightmost path of a `PTree`. -/
def PTree.onRightPath {F : Type} {n : Nat} (w : Nat) : PTree F n → Bool
  | .const u _  => decide (u = w)
  | .var u _    => decide (u = w)
  | .addL u t   => decide (u = w) || t.onRightPath w
  | .addR u t   => decide (u = w) || t.onRightPath w
  | .mul u _ r  => decide (u = w) || r.onRightPath w

/-- Whether gate `w` appears on the rightmost path of a `SnippedTree`. -/
def SnippedTree.onRightPath {F : Type} {n : Nat} (w : Nat) : SnippedTree F n → Bool
  | .stop u     => decide (u = w)
  | .addL u t   => decide (u = w) || t.onRightPath w
  | .addR u t   => decide (u = w) || t.onRightPath w
  | .mul u _ r  => decide (u = w) || r.onRightPath w

/-- Graft a `PTree` onto the snipped stop leaf of a `SnippedTree` (`Observation 2.7`). -/
def graftSnippedPTree {F : Type} {n : Nat} : SnippedTree F n → PTree F n → PTree F n
  | .stop _, t     => t
  | .addL u s, t   => .addL u (graftSnippedPTree s t)
  | .addR u s, t   => .addR u (graftSnippedPTree s t)
  | .mul u l s, t  => .mul u l (graftSnippedPTree s t)

/-- Graft a `SnippedTree` onto the snipped stop leaf of an upper `SnippedTree`. -/
def graftSnippedSnipped {F : Type} {n : Nat} :
    SnippedTree F n → SnippedTree F n → SnippedTree F n
  | .stop _, s₂    => s₂
  | .addL u s₁, s₂ => .addL u (graftSnippedSnipped s₁ s₂)
  | .addR u s₁, s₂ => .addR u (graftSnippedSnipped s₁ s₂)
  | .mul u l s₁, s₂ => .mul u l (graftSnippedSnipped s₁ s₂)

/-- Exponent additivity under `graftSnippedPTree`. -/
theorem graftSnippedPTree_exp {F : Type} {n : Nat} (s : SnippedTree F n) (t : PTree F n) :
    (graftSnippedPTree s t).exp = varAdd s.exp t.exp := by
  induction s with
  | stop _ => funext i; simp [graftSnippedPTree, SnippedTree.exp, varAdd]
  | addL _ s ih => simp [graftSnippedPTree, PTree.exp, SnippedTree.exp, ih]
  | addR _ s ih => simp [graftSnippedPTree, PTree.exp, SnippedTree.exp, ih]
  | mul _ l s ih =>
      funext i
      simp only [graftSnippedPTree, PTree.exp, SnippedTree.exp, varAdd, ih]
      omega

/-- Exponent additivity under `graftSnippedSnipped`. -/
theorem graftSnippedSnipped_exp {F : Type} {n : Nat} (s₁ s₂ : SnippedTree F n) :
    (graftSnippedSnipped s₁ s₂).exp = varAdd s₁.exp s₂.exp := by
  induction s₁ with
  | stop _ => funext i; simp [graftSnippedSnipped, SnippedTree.exp, varAdd]
  | addL _ s ih => simp [graftSnippedSnipped, SnippedTree.exp, ih]
  | addR _ s ih => simp [graftSnippedSnipped, SnippedTree.exp, ih]
  | mul _ l s ih =>
      funext i
      simp only [graftSnippedSnipped, SnippedTree.exp, varAdd, ih]
      omega

/-- Enumerate all proof-trees rooted at gate `u` in `gs : List (ArithGate F n)`. -/
def allPTrees {F : Type} {n : Nat} (gs : List (ArithGate F n)) (u : Nat) : List (PTree F n) :=
  match gs[u]? with
  | some (.const c) => [.const u c]
  | some (.var i)   => [.var u i]
  | some (.add l r) =>
      (if _ : l < u then (allPTrees gs l).map (.addL u) else []) ++
      (if _ : r < u then (allPTrees gs r).map (.addR u) else [])
  | some (.mul l r) =>
      if _ : l < u ∧ r < u then
        (allPTrees gs l).flatMap fun tl => (allPTrees gs r).map fun tr => .mul u tl tr
      else []
  | none => []
termination_by u

/-- Enumerate all `v`-snipped proof-trees rooted at gate `u` in `gs : List (ArithGate F n)`. -/
def allSnippedTrees {F : Type} {n : Nat} (gs : List (ArithGate F n)) (v u : Nat) :
    List (SnippedTree F n) :=
  if u = v then
    if u < gs.length then [.stop v] else []
  else
    match gs[u]? with
    | some (.const _) => []
    | some (.var _)   => []
    | some (.add l r) =>
        (if _ : l < u then (allSnippedTrees gs v l).map (.addL u) else []) ++
        (if _ : r < u then (allSnippedTrees gs v r).map (.addR u) else [])
    | some (.mul l r) =>
        if _ : l < u ∧ r < u then
          (allPTrees gs l).flatMap fun tl =>
            (allSnippedTrees gs v r).map fun tr => .mul u tl tr
        else []
    | none => []
termination_by u

/-- Recursive polynomial evaluation at gate `u` (`[u]`). -/
noncomputable def wirePolyRec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (u : Nat) : MvPolynomial (Fin n) F :=
  match gs[u]? with
  | some (.const c) => MvPolynomial.C c
  | some (.var i)   => MvPolynomial.X i
  | some (.add l r) =>
      (if _ : l < u then wirePolyRec gs l else 0) +
      (if _ : r < u then wirePolyRec gs r else 0)
  | some (.mul l r) =>
      (if _ : l < u then wirePolyRec gs l else 0) *
      (if _ : r < u then wirePolyRec gs r else 0)
  | none => 0
termination_by u

/-- Gate quotient `[u : v]` (`Definition 2.4`) on `gs : List (ArithGate F n)`. -/
noncomputable def gateQuot {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (u v : Nat) : MvPolynomial (Fin n) F :=
  if u = v then
    if u < gs.length then 1 else 0
  else
    match gs[u]? with
    | some (.const _) => 0
    | some (.var _)   => 0
    | some (.add l r) =>
        (if _ : l < u then gateQuot gs l v else 0) +
        (if _ : r < u then gateQuot gs r v else 0)
    | some (.mul l r) =>
        if _ : l < u ∧ r < u then wirePolyRec gs l * gateQuot gs r v else 0
    | none => 0
termination_by u

/-- Decidable check whether gate `v` lies on the rightmost path of at least one proof-tree
rooted at `u` (`[KOS19-E6]`). -/
def rightmostReachable {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (u v : Nat) : Bool :=
  if u = v then decide (u < gs.length)
  else
    match gs[u]? with
    | some (.const _) => false
    | some (.var _)   => false
    | some (.add l r) =>
        (if _ : l < u then rightmostReachable gs l v else false) ||
        (if _ : r < u then rightmostReachable gs r v else false)
    | some (.mul _ r) =>
        if _ : r < u then rightmostReachable gs r v else false
    | none => false
termination_by u

/-- Structural `Var(u)` operator (`Definition 2.2` / `Observation 2.6`) computed directly by
recursion on `u`. -/
def varVecAt {F : Type} {n : Nat} (gs : List (ArithGate F n)) (u : Nat) : Fin n → Nat :=
  match gs[u]? with
  | some (.const _) => fun _ => 0
  | some (.var i)   => varSingle i
  | some (.add l r) =>
      varMax (if _ : l < u then varVecAt gs l else fun _ => 0)
             (if _ : r < u then varVecAt gs r else fun _ => 0)
  | some (.mul l r) =>
      if _ : l < u ∧ r < u then varAdd (varVecAt gs l) (varVecAt gs r) else fun _ => 0
  | none => fun _ => 0
termination_by u

/-- Structural `Var(u : v)` operator (`Definition 2.2` / `Observation 2.6`): `0` whenever `u = v`
or `v` is not rightmost-reachable from `u`, `max` across `+`, and `Var(u_L) + Var(u_R : v)` across
`×` whenever `v` is rightmost-reachable from `u_R`. -/
def quotVarVecAt {F : Type} {n : Nat} (gs : List (ArithGate F n)) (u v : Nat) : Fin n → Nat :=
  if u = v then fun _ => 0
  else
    match gs[u]? with
    | some (.const _) => fun _ => 0
    | some (.var _)   => fun _ => 0
    | some (.add l r) =>
        varMax (if _ : l < u then quotVarVecAt gs l v else fun _ => 0)
               (if _ : r < u then quotVarVecAt gs r v else fun _ => 0)
    | some (.mul l r) =>
        if _ : l < u ∧ r < u then
          if rightmostReachable gs r v then varAdd (varVecAt gs l) (quotVarVecAt gs r v)
          else fun _ => 0
        else fun _ => 0
    | none => fun _ => 0
termination_by u

private theorem evalWires_take_getD {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (u : Nat) (hu : u < gs.length) :
    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0 =
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
        (gs.take (u + 1))).getD u 0 := by
  have hsp : gs = gs.take (u + 1) ++ gs.drop (u + 1) := (List.take_append_drop (u + 1) gs).symm
  conv_lhs => rw [hsp]
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  have hlen : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
      (gs.take (u + 1))).length = u + 1 := by
    rw [ArithDAG.evalWires_length, List.length_take_of_le (by omega)]
  unfold ArithDAG.evalWires at hlen
  exact foldl_snoc_getD_prefix_gen
    (ArithGate.evalStep (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X) 0
    (gs.drop (u + 1)) _ (by omega)

/-- For every well-formed `ArithDAG`, recursive evaluation `wirePolyRec C.gates u` agrees with
`(evalWires ...).getD u 0` at every gate `u < C.gates.length`. -/
theorem wirePolyRec_eq_evalWires {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length →
      wirePolyRec gs u =
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
      have htake : gs.take (u + 1) = gs.take u ++ [gs[u]] := list_take_succ_getElem gs hu
      have hlen_u : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (gs.take u)).length = u := by
        rw [ArithDAG.evalWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
      have heval_u :
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0 =
            gs[u].evalStep MvPolynomial.C MvPolynomial.X
              (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X (gs.take u)) := by
        rw [evalWires_take_getD gs u hu, htake]
        unfold ArithDAG.evalWires
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold ArithDAG.evalWires at hlen_u
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_u, Nat.sub_self]
        simp
      have hpre : ∀ x : Nat, x < u →
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X (gs.take u)).getD x 0 =
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD x 0 := by
        intro x hx
        have hsp : gs = gs.take u ++ gs.drop u := (List.take_append_drop u gs).symm
        conv_rhs => rw [hsp]
        unfold ArithDAG.evalWires
        rw [List.foldl_append]
        unfold ArithDAG.evalWires at hlen_u
        exact (foldl_snoc_getD_prefix_gen _ 0 (gs.drop u) _ (by omega)).symm
      rw [heval_u, wirePolyRec, List.getElem?_eq_getElem hu]
      cases hg : gs[u] with
      | const c => rfl
      | var i => rfl
      | add l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          simp only [hgate_valid.1, hgate_valid.2, ↓reduceDIte, ArithGate.evalStep,
            hpre l hgate_valid.1, hpre r hgate_valid.2]
          rw [ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu),
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)]
      | mul l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          simp only [hgate_valid.1, hgate_valid.2, ↓reduceDIte, ArithGate.evalStep,
            hpre l hgate_valid.1, hpre r hgate_valid.2]
          rw [ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu),
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)]

/-- Sequential `arithDAGVarWires` equals recursive `varVecAt` at every valid gate `u`. -/
theorem varVecAt_eq_arithDAGVarWires {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length →
      varVecAt gs u = (arithDAGVarWires gs).getD u (fun _ => 0) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
      have htake : gs.take (u + 1) = gs.take u ++ [gs[u]] := list_take_succ_getElem gs hu
      have hlen_u : (arithDAGVarWires (gs.take u)).length = u := by
        rw [arithDAGVarWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
      have hvar_u : (arithDAGVarWires gs).getD u (fun _ => 0) =
          arithGateVarStep (arithDAGVarWires (gs.take u)) gs[u] := by
        have hsp : gs = gs.take (u + 1) ++ gs.drop (u + 1) := (List.take_append_drop (u + 1) gs).symm
        conv_lhs => rw [hsp, arithDAGVarWires_prefix_getD (gs.take (u + 1)) (gs.drop (u + 1))
          (by rw [List.length_take_of_le (by omega)]; omega)]
        rw [htake]
        unfold arithDAGVarWires
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold arithDAGVarWires at hlen_u
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_u, Nat.sub_self]
        simp
      have hpre : ∀ x : Nat, x < u →
          (arithDAGVarWires (gs.take u)).getD x (fun _ => 0) =
            (arithDAGVarWires gs).getD x (fun _ => 0) := by
        intro x hx
        have hsp : gs = gs.take u ++ gs.drop u := (List.take_append_drop u gs).symm
        conv_rhs => rw [hsp]
        exact (arithDAGVarWires_prefix_getD (gs.take u) (gs.drop u)
          (by rw [List.length_take_of_le (Nat.le_of_lt hu)]; exact hx)).symm
      rw [hvar_u, varVecAt, List.getElem?_eq_getElem hu]
      cases hg : gs[u] with
      | const _ => rfl
      | var _ => rfl
      | add l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          simp only [hgate_valid.1, hgate_valid.2, ↓reduceDIte, arithGateVarStep,
            hpre l hgate_valid.1, hpre r hgate_valid.2]
          rw [ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu),
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)]
      | mul l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          simp only [hgate_valid.1, hgate_valid.2, and_self, ↓reduceDIte, arithGateVarStep,
            hpre l hgate_valid.1, hpre r hgate_valid.2]
          rw [ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu),
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)]

private theorem list_sum_flatMap_mul {α β γ R : Type} [CommSemiring R]
    (xs : List α) (ys : List β) (pair : α → β → γ)
    (eval : γ → R) (f : α → R) (g : β → R) (hh : ∀ a b, eval (pair a b) = f a * g b) :
    ((xs.flatMap fun a => ys.map fun b => pair a b).map eval).sum =
      (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      have hinner : ((ys.map fun b => pair a b).map eval).sum = f a * (ys.map g).sum := by
        clear ih
        induction ys with
        | nil => simp
        | cons b bl ihb =>
            have hhead : eval (pair a b) = f a * g b := hh a b
            simp only [List.map_cons, List.sum_cons, hhead, mul_add, ihb]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        add_mul, hinner, ih]

private theorem allPTrees_const {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u : Nat} {c : F}
    (hg : gs[u]? = some (.const c)) :
    allPTrees gs u = [.const u c] := by
  rw [allPTrees, hg]

private theorem allPTrees_var {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u : Nat} {i : Fin n}
    (hg : gs[u]? = some (.var i)) :
    allPTrees gs u = [.var u i] := by
  rw [allPTrees, hg]

private theorem allPTrees_add {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u l r : Nat}
    (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    allPTrees gs u = (allPTrees gs l).map (.addL u) ++ (allPTrees gs r).map (.addR u) := by
  rw [allPTrees, hg]; simp only [hl, hr, ↓reduceDIte]

private theorem allPTrees_mul {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u l r : Nat}
    (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    allPTrees gs u = (allPTrees gs l).flatMap fun tl => (allPTrees gs r).map fun tr => .mul u tl tr := by
  rw [allPTrees, hg]; simp only [hl, hr, and_self, ↓reduceDIte]

private theorem allSnippedTrees_self {F : Type} {n : Nat} (gs : List (ArithGate F n)) (v : Nat) :
    allSnippedTrees gs v v = if v < gs.length then [.stop v] else [] := by
  rw [allSnippedTrees]; simp

private theorem allSnippedTrees_add {F : Type} {n : Nat} (gs : List (ArithGate F n)) {v u l r : Nat}
    (huv : u ≠ v) (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    allSnippedTrees gs v u =
      (allSnippedTrees gs v l).map (.addL u) ++ (allSnippedTrees gs v r).map (.addR u) := by
  rw [allSnippedTrees]; simp only [huv, ↓reduceIte, hg, hl, hr, ↓reduceDIte]

private theorem allSnippedTrees_mul {F : Type} {n : Nat} (gs : List (ArithGate F n)) {v u l r : Nat}
    (huv : u ≠ v) (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    allSnippedTrees gs v u =
      (allPTrees gs l).flatMap fun tl => (allSnippedTrees gs v r).map fun tr => .mul u tl tr := by
  rw [allSnippedTrees]; simp only [huv, ↓reduceIte, hg, hl, hr, and_self, ↓reduceDIte]

private theorem wirePolyRec_add {F : Type} [CommSemiring F] {n : Nat} (gs : List (ArithGate F n))
    {u l r : Nat} (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    wirePolyRec gs u = wirePolyRec gs l + wirePolyRec gs r := by
  rw [wirePolyRec, hg]; simp only [hl, hr, ↓reduceDIte]

private theorem wirePolyRec_mul {F : Type} [CommSemiring F] {n : Nat} (gs : List (ArithGate F n))
    {u l r : Nat} (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    wirePolyRec gs u = wirePolyRec gs l * wirePolyRec gs r := by
  rw [wirePolyRec, hg]; simp only [hl, hr, ↓reduceDIte]

private theorem gateQuot_self {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) {u : Nat} (hu : u < gs.length) :
    gateQuot gs u u = 1 := by
  rw [gateQuot]; simp [hu]

private theorem gateQuot_add {F : Type} [CommSemiring F] {n : Nat} (gs : List (ArithGate F n))
    {u v l r : Nat} (huv : u ≠ v) (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    gateQuot gs u v = gateQuot gs l v + gateQuot gs r v := by
  rw [gateQuot]; simp only [huv, ↓reduceIte, hg, hl, hr, ↓reduceDIte]

private theorem gateQuot_mul {F : Type} [CommSemiring F] {n : Nat} (gs : List (ArithGate F n))
    {u v l r : Nat} (huv : u ≠ v) (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    gateQuot gs u v = wirePolyRec gs l * gateQuot gs r v := by
  rw [gateQuot]; simp only [huv, ↓reduceIte, hg, hl, hr, and_self, ↓reduceDIte]

private theorem rightmostReachable_self {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {u : Nat} (hu : u < gs.length) :
    rightmostReachable gs u u = true := by
  rw [rightmostReachable]; simp [hu]

private theorem rightmostReachable_add {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {u v l r : Nat} (huv : u ≠ v) (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    rightmostReachable gs u v = (rightmostReachable gs l v || rightmostReachable gs r v) := by
  rw [rightmostReachable]; simp only [huv, ↓reduceIte, hg, hl, hr, ↓reduceDIte]

private theorem rightmostReachable_mul {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {u v l r : Nat} (huv : u ≠ v) (hg : gs[u]? = some (.mul l r)) (hr : r < u) :
    rightmostReachable gs u v = rightmostReachable gs r v := by
  rw [rightmostReachable]; simp only [huv, ↓reduceIte, hg, hr, ↓reduceDIte]

private theorem varVecAt_add {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u l r : Nat}
    (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    varVecAt gs u = varMax (varVecAt gs l) (varVecAt gs r) := by
  rw [varVecAt, hg]; simp only [hl, hr, ↓reduceDIte]

private theorem varVecAt_mul {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u l r : Nat}
    (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    varVecAt gs u = varAdd (varVecAt gs l) (varVecAt gs r) := by
  rw [varVecAt, hg]; simp only [hl, hr, and_self, ↓reduceDIte]

private theorem quotVarVecAt_self {F : Type} {n : Nat} (gs : List (ArithGate F n)) (u : Nat) :
    quotVarVecAt gs u u = fun _ => 0 := by
  rw [quotVarVecAt]; simp

private theorem quotVarVecAt_add {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u v l r : Nat}
    (huv : u ≠ v) (hg : gs[u]? = some (.add l r)) (hl : l < u) (hr : r < u) :
    quotVarVecAt gs u v = varMax (quotVarVecAt gs l v) (quotVarVecAt gs r v) := by
  rw [quotVarVecAt]; simp only [huv, ↓reduceIte, hg, hl, hr, ↓reduceDIte]

private theorem quotVarVecAt_mul {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u v l r : Nat}
    (huv : u ≠ v) (hg : gs[u]? = some (.mul l r)) (hl : l < u) (hr : r < u) :
    quotVarVecAt gs u v =
      if rightmostReachable gs r v then varAdd (varVecAt gs l) (quotVarVecAt gs r v)
      else fun _ => 0 := by
  rw [quotVarVecAt]; simp only [huv, ↓reduceIte, hg, hl, hr, and_self, ↓reduceDIte]

private theorem polyDegLeVec_zero {F : Type} [CommSemiring F] {n : Nat} (v : Fin n → Nat) :
    PolyDegLeVec (0 : MvPolynomial (Fin n) F) v := by
  simpa using polyDegLeVec_C (0 : F) v

private theorem rightmostReachable_var {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {u v : Nat} {i : Fin n} (huv : u ≠ v) (hg : gs[u]? = some (.var i)) :
    rightmostReachable gs u v = false := by
  rw [rightmostReachable]; simp [huv, hg]

private theorem varVecAt_var {F : Type} {n : Nat} (gs : List (ArithGate F n)) {u : Nat} {i : Fin n}
    (hg : gs[u]? = some (.var i)) :
    varVecAt gs u = varSingle i := by
  rw [varVecAt, hg]

/-- Every gate `u` of a well-formed `ArithDAG` has at least one proof-tree in `allPTrees`. -/
theorem allPTrees_nonempty {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length → allPTrees gs u ≠ [] := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const c => rw [allPTrees_const gs (by rwa [hg] at hget)]; simp
      | var i => rw [allPTrees_var gs (by rwa [hg] at hget)]; simp
      | add l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [allPTrees_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          have hne := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
          intro hemp
          rcases List.append_eq_nil_iff.mp hemp with ⟨h1, _⟩
          exact hne (by simpa using h1)
      | mul l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [allPTrees_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
          have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
          obtain ⟨tl, htl⟩ := List.exists_mem_of_ne_nil _ hl
          obtain ⟨tr, htr⟩ := List.exists_mem_of_ne_nil _ hr
          exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨tl, htl, List.mem_map.mpr ⟨tr, htr, rfl⟩⟩)

/-- **Lemma 2.5 (Part 1, `[AJMV98]` / `KOS '19`):** for every well-formed binary `ArithDAG`,
the polynomial `[u]` equals the sum of values of all proof-trees rooted at `u`. -/
theorem kos19_lemma25_ptree_sum {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length →
      ((allPTrees gs u).map PTree.eval).sum = wirePolyRec gs u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const c => rw [allPTrees_const gs (by rwa [hg] at hget), wirePolyRec]; simp [hget, hg, PTree.eval]
      | var i => rw [allPTrees_var gs (by rwa [hg] at hget), wirePolyRec]; simp [hget, hg, PTree.eval]
      | add l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [allPTrees_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
              wirePolyRec_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, PTree.eval]
          have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
          have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
          rw [hl, hr]
      | mul l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [allPTrees_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
              wirePolyRec_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
          have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
          rw [← hl, ← hr]
          exact list_sum_flatMap_mul _ _ (PTree.mul u) PTree.eval PTree.eval PTree.eval
            (fun _ _ => rfl)

/-- **Lemma 2.5 (Part 2, `[AJMV98]` / `KOS '19`):** for every well-formed binary `ArithDAG`
and every `u, v`, the gate quotient `[u : v]` equals the sum of values of all `v`-snipped
proof-trees rooted at `u`. -/
theorem kos19_lemma25_snipped_sum {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v : Nat) :
    ∀ u : Nat, u < gs.length →
      ((allSnippedTrees gs v u).map SnippedTree.eval).sum = gateQuot gs u v := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      by_cases huv : u = v
      · subst huv
        rw [allSnippedTrees_self, gateQuot_self gs hu]
        simp [hu, SnippedTree.eval]
      · have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ => rw [allSnippedTrees, gateQuot]; simp [huv, hget, hg]
        | var _ => rw [allSnippedTrees, gateQuot]; simp [huv, hget, hg]
        | add l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
                gateQuot_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
              SnippedTree.eval]
            have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
            have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
            rw [hl, hr]
        | mul l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
                gateQuot_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            rw [← kos19_lemma25_ptree_sum gs hval l (Nat.lt_trans hgate_valid.1 hu)]
            rw [← ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)]
            exact list_sum_flatMap_mul _ _ (SnippedTree.mul u) SnippedTree.eval
              PTree.eval SnippedTree.eval (fun _ _ => rfl)

/-- `rightmostReachable gs u v = true` iff `allSnippedTrees gs v u` is nonempty. -/
theorem rightmostReachable_iff_snipped_nonempty {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v : Nat) :
    ∀ u : Nat, u < gs.length →
      (rightmostReachable gs u v = true ↔ allSnippedTrees gs v u ≠ []) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      by_cases huv : u = v
      · subst huv
        rw [rightmostReachable_self gs hu, allSnippedTrees_self]
        simp [hu]
      · have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ => rw [rightmostReachable, allSnippedTrees]; simp [huv, hget, hg]
        | var _ => rw [rightmostReachable, allSnippedTrees]; simp [huv, hget, hg]
        | add l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [rightmostReachable_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
                allSnippedTrees_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [Bool.or_eq_true, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
            have ihl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
            have ihr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
            tauto
        | mul l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [rightmostReachable_mul gs huv (by rwa [hg] at hget) hgate_valid.2,
                allSnippedTrees_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            have ihr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
            have hpl := allPTrees_nonempty gs hval l (Nat.lt_trans hgate_valid.1 hu)
            rw [ihr]
            constructor
            · intro hr hemp
              obtain ⟨tl, htl⟩ := List.exists_mem_of_ne_nil _ hpl
              obtain ⟨tr, htr⟩ := List.exists_mem_of_ne_nil _ hr
              have hmem : SnippedTree.mul u tl tr ∈
                  (allPTrees gs l).flatMap fun tl =>
                    (allSnippedTrees gs v r).map fun tr => SnippedTree.mul u tl tr :=
                List.mem_flatMap.mpr ⟨tl, htl, List.mem_map.mpr ⟨tr, htr, rfl⟩⟩
              rw [hemp] at hmem; simp at hmem
            · intro hne hr_nil; apply hne; simp [hr_nil]

/-- If `v` is not rightmost-reachable from `u`, then `[u : v] = 0`. -/
theorem gateQuot_eq_zero_of_not_reachable {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) {u v : Nat}
    (hu : u < gs.length) (hnot : rightmostReachable gs u v = false) :
    gateQuot gs u v = 0 := by
  have hemp : allSnippedTrees gs v u = [] := by
    by_contra hne
    have h1 := (rightmostReachable_iff_snipped_nonempty gs hval v u hu).mpr hne
    rw [h1] at hnot; cases hnot
  rw [← kos19_lemma25_snipped_sum gs hval v u hu, hemp]; simp

private theorem foldr_max_zero_append (xs ys : List Nat) :
    (xs ++ ys).foldr max 0 = max (xs.foldr max 0) (ys.foldr max 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, max_assoc]

private theorem foldr_max_zero_map_add {α β : Type} (xs : List α) (ys : List β)
    (hx : xs ≠ []) (hy : ys ≠ []) (f : α → Nat) (g : β → Nat) :
    ((xs.flatMap fun a => ys.map fun b => f a + g b)).foldr max 0 =
      (xs.map f).foldr max 0 + (ys.map g).foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x tl ih =>
      have hinner : ∀ (ys' : List β), ys' ≠ [] →
          (ys'.map fun b => f x + g b).foldr max 0 = f x + (ys'.map g).foldr max 0 := by
        intro ys' hys'
        induction ys' with
        | nil => contradiction
        | cons y ys'' ihy =>
            cases ys'' with
            | nil => simp
            | cons y2 ys''' =>
                change max (f x + g y) (((y2 :: ys''').map fun b => f x + g b).foldr max 0) =
                  f x + max (g y) (((y2 :: ys''').map g).foldr max 0)
                rw [ihy (by simp), ← Nat.add_max_add_left]
      simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
      cases tl with
      | nil => simpa using hinner ys hy
      | cons x2 tl2 =>
          rw [foldr_max_zero_append, hinner ys hy, ih (by simp)]
          omega

/-- **`Definition 2.2` Equivalence for `Var(u)`:** `varVecAt gs u i` equals the maximum
`x_i`-degree over all proof-trees rooted at `u`. -/
theorem kos19_varVec_eq_sup_ptree {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length → ∀ i : Fin n,
      varVecAt gs u i = ((allPTrees gs u).map fun T => T.exp i).foldr max 0 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu i
      have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const _ => rw [varVecAt, allPTrees_const gs (by rwa [hg] at hget)]; simp [hget, hg, PTree.exp]
      | var j => rw [varVecAt, allPTrees_var gs (by rwa [hg] at hget)]; simp [hget, hg, PTree.exp]
      | add l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [varVecAt_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
              allPTrees_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          simp only [varMax, List.map_append, foldr_max_zero_append, List.map_map]
          have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu) i
          have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) i
          simpa [Function.comp_def, PTree.exp] using congrArg₂ max hl hr
      | mul l r =>
          rw [hg] at hgate_valid
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
          rw [varVecAt_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
              allPTrees_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
          simp only [varAdd]
          have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu)
          have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
          have hne_l := allPTrees_nonempty gs hval l (Nat.lt_trans hgate_valid.1 hu)
          have hne_r := allPTrees_nonempty gs hval r (Nat.lt_trans hgate_valid.2 hu)
          rw [hl, hr]
          have hfm : ((allPTrees gs l).flatMap fun tl =>
                (allPTrees gs r).map fun tr => PTree.mul u tl tr).map (fun T => T.exp i) =
              (allPTrees gs l).flatMap fun tl =>
                (allPTrees gs r).map fun tr => tl.exp i + tr.exp i := by
            induction (allPTrees gs l) with
            | nil => simp
            | cons a as iha => simp [List.flatMap_cons, List.map_append, List.map_map, PTree.exp,
                varAdd, iha]
          rw [hfm, foldr_max_zero_map_add _ _ hne_l hne_r]

/-- **`Definition 2.2` Equivalence for `Var(u : v)`:** `quotVarVecAt gs u v i` equals the maximum
`x_i`-degree over all `v`-snipped proof-trees rooted at `u` (and `0` when none exist). -/
theorem kos19_quotVarVec_eq_sup_snipped {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v : Nat) :
    ∀ u : Nat, u < gs.length → ∀ i : Fin n,
      quotVarVecAt gs u v i = ((allSnippedTrees gs v u).map fun T => T.exp i).foldr max 0 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu i
      by_cases huv : u = v
      · subst huv
        rw [quotVarVecAt_self, allSnippedTrees_self]
        simp [hu, SnippedTree.exp]
      · have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ => rw [quotVarVecAt, allSnippedTrees]; simp [huv, hget, hg]
        | var _ => rw [quotVarVecAt, allSnippedTrees]; simp [huv, hget, hg]
        | add l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [quotVarVecAt_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
                allSnippedTrees_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [varMax, List.map_append, foldr_max_zero_append, List.map_map]
            have hl := ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu) i
            have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) i
            simpa [Function.comp_def, SnippedTree.exp] using congrArg₂ max hl hr
        | mul l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [quotVarVecAt_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2,
                allSnippedTrees_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            by_cases hreach : rightmostReachable gs r v = true
            · simp only [hreach, ↓reduceIte, varAdd]
              have hl := kos19_varVec_eq_sup_ptree gs hval l (Nat.lt_trans hgate_valid.1 hu) i
              have hr := ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu)
              have hne_l := allPTrees_nonempty gs hval l (Nat.lt_trans hgate_valid.1 hu)
              have hne_r := (rightmostReachable_iff_snipped_nonempty gs hval v r
                (Nat.lt_trans hgate_valid.2 hu)).mp hreach
              rw [hl, hr]
              have hfm : ((allPTrees gs l).flatMap fun tl =>
                    (allSnippedTrees gs v r).map fun tr => SnippedTree.mul u tl tr).map
                      (fun T => T.exp i) =
                  (allPTrees gs l).flatMap fun tl =>
                    (allSnippedTrees gs v r).map fun tr => tl.exp i + tr.exp i := by
                induction (allPTrees gs l) with
                | nil => simp
                | cons a as iha => simp [List.flatMap_cons, List.map_append, List.map_map,
                    SnippedTree.exp, varAdd, iha]
              rw [hfm, foldr_max_zero_map_add _ _ hne_l hne_r]
            · have hr_false : rightmostReachable gs r v = false := Bool.eq_false_iff.mpr hreach
              have hemp : allSnippedTrees gs v r = [] := by
                by_contra hne
                exact hreach ((rightmostReachable_iff_snipped_nonempty gs hval v r
                  (Nat.lt_trans hgate_valid.2 hu)).mpr hne)
              have hnil : (allPTrees gs l).flatMap (fun _ => ([] : List (SnippedTree F n))) = [] := by
                induction (allPTrees gs l) <;> simp [*]
              simp [hr_false, hemp, hnil]

private theorem foldr_max_zero_mem_le (xs : List Nat) {x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)

private theorem foldr_max_zero_mem_self (xs : List Nat) (hxs : xs ≠ []) :
    xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a tl ih =>
      cases tl with
      | nil => simp
      | cons b tl2 =>
          have heq : (a :: b :: tl2).foldr max 0 = max a ((b :: tl2).foldr max 0) := rfl
          rw [heq]
          rcases max_choice a ((b :: tl2).foldr max 0) with hm | hm
          · rw [hm]; exact List.mem_cons_self
          · rw [hm]; exact List.mem_cons_of_mem _ (ih (by simp))

private theorem graftSnippedPTree_mem {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (w : Nat) :
    ∀ u : Nat, u < gs.length →
      ∀ (s : SnippedTree F n) (t : PTree F n),
        s ∈ allSnippedTrees gs w u → t ∈ allPTrees gs w →
        graftSnippedPTree s t ∈ allPTrees gs u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu s t hs ht
      by_cases huw : u = w
      · subst huw
        rw [allSnippedTrees_self] at hs
        simp [hu] at hs
        subst hs; exact ht
      · have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ => rw [allSnippedTrees] at hs; simp [huw, hget, hg] at hs
        | var _ => rw [allSnippedTrees] at hs; simp [huw, hget, hg] at hs
        | add l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_add gs huw (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2] at hs
            rw [allPTrees_add gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [List.mem_append, List.mem_map] at hs ⊢
            rcases hs with ⟨sl, hsl, rfl⟩ | ⟨sr, hsr, rfl⟩
            · exact Or.inl ⟨graftSnippedPTree sl t,
                ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu) sl t hsl ht, rfl⟩
            · exact Or.inr ⟨graftSnippedPTree sr t,
                ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) sr t hsr ht, rfl⟩
        | mul l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_mul gs huw (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2] at hs
            rw [allPTrees_mul gs (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [List.mem_flatMap, List.mem_map] at hs ⊢
            obtain ⟨tl, htl, sr, hsr, rfl⟩ := hs
            exact ⟨tl, htl, graftSnippedPTree sr t,
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) sr t hsr ht, rfl⟩

private theorem snipped_le_root {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (w : Nat) :
    ∀ x : Nat, x < gs.length → ∀ y ∈ allSnippedTrees gs w x, w ≤ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ihx =>
      intro hx y hy
      by_cases hxw : x = w
      · omega
      · have hxv := arithDAG_gatesValidFrom_zero gs hval hx
        have hget : gs[x]? = some gs[x] := List.getElem?_eq_getElem hx
        cases hxg : gs[x] with
        | const _ => rw [allSnippedTrees] at hy; simp [hxw, hget, hxg] at hy
        | var _ => rw [allSnippedTrees] at hy; simp [hxw, hget, hxg] at hy
        | add l r =>
            rw [hxg] at hxv
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hxv
            rw [allSnippedTrees_add gs hxw (by rwa [hxg] at hget) hxv.1 hxv.2] at hy
            simp only [List.mem_append, List.mem_map] at hy
            rcases hy with ⟨yl, hyl, _⟩ | ⟨yr, hyr, _⟩
            · exact (ihx l hxv.1 (Nat.lt_trans hxv.1 hx) yl hyl).trans (Nat.le_of_lt hxv.1)
            · exact (ihx r hxv.2 (Nat.lt_trans hxv.2 hx) yr hyr).trans (Nat.le_of_lt hxv.2)
        | mul l r =>
            rw [hxg] at hxv
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hxv
            rw [allSnippedTrees_mul gs hxw (by rwa [hxg] at hget) hxv.1 hxv.2] at hy
            simp only [List.mem_flatMap, List.mem_map] at hy
            obtain ⟨_, _, yr, hyr, _⟩ := hy
            exact (ihx r hxv.2 (Nat.lt_trans hxv.2 hx) yr hyr).trans (Nat.le_of_lt hxv.2)

private theorem graftSnippedSnipped_mem {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v w : Nat) :
    ∀ u : Nat, u < gs.length →
      ∀ (s₁ s₂ : SnippedTree F n),
        s₁ ∈ allSnippedTrees gs w u → s₂ ∈ allSnippedTrees gs v w →
        graftSnippedSnipped s₁ s₂ ∈ allSnippedTrees gs v u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu s₁ s₂ hs₁ hs₂
      by_cases huw : u = w
      · subst huw
        rw [allSnippedTrees_self] at hs₁
        simp [hu] at hs₁
        subst hs₁; exact hs₂
      · have hgate_valid := arithDAG_gatesValidFrom_zero gs hval hu
        have hw_lt : w < gs.length := by
          by_contra hnot
          have hemp : allSnippedTrees gs v w = [] := by
            by_cases hvw : w = v
            · subst hvw; rw [allSnippedTrees_self]; simp [hnot]
            · rw [allSnippedTrees]; simp [hvw, List.getElem?_eq_none (Nat.le_of_not_lt hnot)]
          rw [hemp] at hs₂; simp at hs₂
        have huv : u ≠ v := by
          intro heq
          have h1 := snipped_le_root gs hval w u hu s₁ hs₁
          have h2 := snipped_le_root gs hval v w hw_lt s₂ hs₂
          rw [heq] at h1; omega
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ => rw [allSnippedTrees] at hs₁; simp [huw, hget, hg] at hs₁
        | var _ => rw [allSnippedTrees] at hs₁; simp [huw, hget, hg] at hs₁
        | add l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_add gs huw (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2] at hs₁
            rw [allSnippedTrees_add gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [List.mem_append, List.mem_map] at hs₁ ⊢
            rcases hs₁ with ⟨sl, hsl, rfl⟩ | ⟨sr, hsr, rfl⟩
            · exact Or.inl ⟨graftSnippedSnipped sl s₂,
                ih l hgate_valid.1 (Nat.lt_trans hgate_valid.1 hu) sl s₂ hsl hs₂, rfl⟩
            · exact Or.inr ⟨graftSnippedSnipped sr s₂,
                ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) sr s₂ hsr hs₂, rfl⟩
        | mul l r =>
            rw [hg] at hgate_valid
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgate_valid
            rw [allSnippedTrees_mul gs huw (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2] at hs₁
            rw [allSnippedTrees_mul gs huv (by rwa [hg] at hget) hgate_valid.1 hgate_valid.2]
            simp only [List.mem_flatMap, List.mem_map] at hs₁ ⊢
            obtain ⟨tl, htl, sr, hsr, rfl⟩ := hs₁
            exact ⟨tl, htl, graftSnippedSnipped sr s₂,
              ih r hgate_valid.2 (Nat.lt_trans hgate_valid.2 hu) sr s₂ hsr hs₂, rfl⟩

/-- **`Observation 2.7` (Part 1, `Var(u : w) + Var(w) ≤ Var(u)`):** whenever `w` is rightmost-path
reachable from `u`, `quotVarVecAt gs u w + varVecAt gs w ≤ varVecAt gs u` coordinatewise. -/
theorem kos19_obs27_ptree {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {u w : Nat} (hu : u < gs.length) (hw : w < gs.length)
    (hreach : rightmostReachable gs u w = true) :
    varLe (varAdd (quotVarVecAt gs u w) (varVecAt gs w)) (varVecAt gs u) := by
  intro i
  dsimp only [varAdd]
  rw [kos19_quotVarVec_eq_sup_snipped gs hval w u hu i, kos19_varVec_eq_sup_ptree gs hval w hw i,
    kos19_varVec_eq_sup_ptree gs hval u hu i]
  have hs_ne := (rightmostReachable_iff_snipped_nonempty gs hval w u hu).mp hreach
  have ht_ne := allPTrees_nonempty gs hval w hw
  have h1 := foldr_max_zero_mem_self ((allSnippedTrees gs w u).map fun s => s.exp i)
    (by simp [hs_ne])
  have h2 := foldr_max_zero_mem_self ((allPTrees gs w).map fun t => t.exp i)
    (by simp [ht_ne])
  obtain ⟨s0, hs0, heq1⟩ := List.mem_map.mp h1
  obtain ⟨t0, ht0, heq2⟩ := List.mem_map.mp h2
  rw [← heq1, ← heq2]
  have hm := graftSnippedPTree_mem gs hval w u hu s0 t0 hs0 ht0
  have hle := foldr_max_zero_mem_le ((allPTrees gs u).map fun T => T.exp i)
    (List.mem_map.mpr ⟨graftSnippedPTree s0 t0, hm, rfl⟩)
  simpa [graftSnippedPTree_exp, varAdd] using hle

/-- **`Observation 2.7` (Part 2, `Var(u : w) + Var(w : v) ≤ Var(u : v)`):** whenever `w` is
rightmost-reachable from `u` and `v` is rightmost-reachable from `w`,
`quotVarVecAt gs u w + quotVarVecAt gs w v ≤ quotVarVecAt gs u v` coordinatewise. -/
theorem kos19_obs27_snipped {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {u w v : Nat} (hu : u < gs.length) (hw : w < gs.length)
    (hreach_uw : rightmostReachable gs u w = true)
    (hreach_wv : rightmostReachable gs w v = true) :
    varLe (varAdd (quotVarVecAt gs u w) (quotVarVecAt gs w v)) (quotVarVecAt gs u v) := by
  intro i
  dsimp only [varAdd]
  rw [kos19_quotVarVec_eq_sup_snipped gs hval w u hu i,
    kos19_quotVarVec_eq_sup_snipped gs hval v w hw i,
    kos19_quotVarVec_eq_sup_snipped gs hval v u hu i]
  have hs1_ne := (rightmostReachable_iff_snipped_nonempty gs hval w u hu).mp hreach_uw
  have hs2_ne := (rightmostReachable_iff_snipped_nonempty gs hval v w hw).mp hreach_wv
  have h1 := foldr_max_zero_mem_self ((allSnippedTrees gs w u).map fun s => s.exp i)
    (by simp [hs1_ne])
  have h2 := foldr_max_zero_mem_self ((allSnippedTrees gs v w).map fun s => s.exp i)
    (by simp [hs2_ne])
  obtain ⟨s1, hs1, heq1⟩ := List.mem_map.mp h1
  obtain ⟨s2, hs2, heq2⟩ := List.mem_map.mp h2
  rw [← heq1, ← heq2]
  have hm := graftSnippedSnipped_mem gs hval v w u hu s1 s2 hs1 hs2
  have hle := foldr_max_zero_mem_le ((allSnippedTrees gs v u).map fun T => T.exp i)
    (List.mem_map.mpr ⟨graftSnippedSnipped s1 s2, hm, rfl⟩)
  simpa [graftSnippedSnipped_exp, varAdd] using hle

/-- Every gate polynomial `wirePolyRec gs u` has monomial degrees bounded by `varVecAt gs u`. -/
theorem wirePolyRec_polyDegLeVec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∀ u : Nat, u < gs.length → PolyDegLeVec (wirePolyRec gs u) (varVecAt gs u) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have hgv := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const c =>
          rw [wirePolyRec, varVecAt, hget, hg]
          exact polyDegLeVec_C c _
      | var i =>
          rw [wirePolyRec, varVecAt, hget, hg]
          exact polyDegLeVec_X i
      | add l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          rw [wirePolyRec_add gs (by rwa [hg] at hget) hgv.1 hgv.2,
              varVecAt_add gs (by rwa [hg] at hget) hgv.1 hgv.2]
          exact polyDegLeVec_add (ih l hgv.1 (Nat.lt_trans hgv.1 hu))
            (ih r hgv.2 (Nat.lt_trans hgv.2 hu))
      | mul l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          rw [wirePolyRec_mul gs (by rwa [hg] at hget) hgv.1 hgv.2,
              varVecAt_mul gs (by rwa [hg] at hget) hgv.1 hgv.2]
          exact polyDegLeVec_mul (ih l hgv.1 (Nat.lt_trans hgv.1 hu))
            (ih r hgv.2 (Nat.lt_trans hgv.2 hu))

/-- Every gate quotient `gateQuot gs u v` has monomial degrees bounded by `quotVarVecAt gs u v`. -/
theorem gateQuot_polyDegLeVec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v : Nat) :
    ∀ u : Nat, u < gs.length → PolyDegLeVec (gateQuot gs u v) (quotVarVecAt gs u v) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      by_cases huv : u = v
      · subst huv
        rw [gateQuot_self gs hu, quotVarVecAt_self]
        exact polyDegLeVec_C 1 _
      · have hgv := arithDAG_gatesValidFrom_zero gs hval hu
        have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
        cases hg : gs[u] with
        | const _ =>
            rw [gateQuot, quotVarVecAt]; simp [huv, hget, hg]; exact polyDegLeVec_zero _
        | var _ =>
            rw [gateQuot, quotVarVecAt]; simp [huv, hget, hg]; exact polyDegLeVec_zero _
        | add l r =>
            rw [hg] at hgv
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            rw [gateQuot_add gs huv (by rwa [hg] at hget) hgv.1 hgv.2,
                quotVarVecAt_add gs huv (by rwa [hg] at hget) hgv.1 hgv.2]
            exact polyDegLeVec_add (ih l hgv.1 (Nat.lt_trans hgv.1 hu))
              (ih r hgv.2 (Nat.lt_trans hgv.2 hu))
        | mul l r =>
            rw [hg] at hgv
            simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            rw [gateQuot_mul gs huv (by rwa [hg] at hget) hgv.1 hgv.2,
                quotVarVecAt_mul gs huv (by rwa [hg] at hget) hgv.1 hgv.2]
            by_cases hr : rightmostReachable gs r v = true
            · simp only [hr, ↓reduceIte]
              exact polyDegLeVec_mul (wirePolyRec_polyDegLeVec gs hval l (Nat.lt_trans hgv.1 hu))
                (ih r hgv.2 (Nat.lt_trans hgv.2 hu))
            · have hrf : rightmostReachable gs r v = false := Bool.eq_false_iff.mpr hr
              rw [gateQuot_eq_zero_of_not_reachable gs hval (Nat.lt_trans hgv.2 hu) hrf, mul_zero]
              exact polyDegLeVec_zero _

/-! ## Section 2: Directed Edge-Frontiers `F_m^×`, Port-Indexed `F_m^+`, & Repaired `Lemma 4.1` -/

/-- Port side of a binary gate (`L` = left child, `R` = right child). Used to port-index
`F_m^+` (`[KOS19-E6]`) so repeated children of an addition gate are never collapsed. -/
inductive PortSide where
  | L : PortSide
  | R : PortSide
  deriving DecidableEq, Repr

/-- Select the left or right child of a binary `ArithGate` at `w` according to `PortSide`. -/
def portChild {F : Type} {n : Nat} (gs : List (ArithGate F n)) (w : Nat) (s : PortSide) : Nat :=
  match gs[w]? with
  | some (.add l r) => match s with | .L => l | .R => r
  | some (.mul l r) => match s with | .L => l | .R => r
  | _ => 0

/-- Repaired multiplicative edge frontier `F_m^×(u)` (`[KOS19-E6]`): gates `w` reachable on the
rightmost path from `u` such that `w = w_L × w_R`, `|Var(w)| ≥ m`, and `|Var(w_R)| < m`
(exclusively testing the right edge `(w, w_R)`). -/
def frontierMul {F : Type} {n : Nat} (gs : List (ArithGate F n)) (m u : Nat) : List Nat :=
  (List.range gs.length).filter fun w =>
    rightmostReachable gs u w &&
    match gs[w]? with
    | some (.mul _ r) => decide (m ≤ varCard (varVecAt gs w)) && decide (varCard (varVecAt gs r) < m)
    | _ => false

/-- Repaired port-indexed additive edge frontier `F_m^+(u)` (`[KOS19-E6]`): ports `(w, side)`
with `w` rightmost-path reachable from `u`, `w = w_L + w_R`, `|Var(w)| ≥ m`, and
`|Var(child(w, side))| < m`. -/
def frontierAdd {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u : Nat) : List (Nat × PortSide) :=
  (List.range gs.length).flatMap fun w =>
    if rightmostReachable gs u w then
      match gs[w]? with
      | some (.add l r) =>
          if m ≤ varCard (varVecAt gs w) then
            (if varCard (varVecAt gs l) < m then [(w, .L)] else []) ++
            (if varCard (varVecAt gs r) < m then [(w, .R)] else [])
          else []
      | _ => []
    else []

/-- Repaired `v`-relative multiplicative edge frontier `F_{m, v}^×(u)` (`[KOS19-E6]`):
rightmost-reachable `w` reaching `v` with `w = w_L × w_R`, `|Var(w : v)| ≥ m`, and
`|Var(w_R : v)| < m`. -/
def frontierQuotMul {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u v : Nat) : List Nat :=
  (List.range gs.length).filter fun w =>
    rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v) &&
    match gs[w]? with
    | some (.mul _ r) =>
        decide (m ≤ varCard (quotVarVecAt gs w v)) && decide (varCard (quotVarVecAt gs r v) < m)
    | _ => false

/-- Repaired `v`-relative port-indexed additive edge frontier `F_{m, v}^+(u)` (`[KOS19-E6]`):
ports `(w, side)` with `w` rightmost-reachable from `u`, `w = w_L + w_R`, `w ≠ v`,
`|Var(w : v)| ≥ m`, child `z` rightmost-reaching `v`, and `|Var(z : v)| < m`. -/
def frontierQuotAdd {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u v : Nat) : List (Nat × PortSide) :=
  (List.range gs.length).flatMap fun w =>
    if rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v) then
      match gs[w]? with
      | some (.add l r) =>
          if m ≤ varCard (quotVarVecAt gs w v) then
            (if rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)
              then [(w, .L)] else []) ++
            (if rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)
              then [(w, .R)] else [])
          else []
      | _ => []
    else []

private theorem rightmostReachable_le {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v : Nat) :
    ∀ u : Nat, u < gs.length → rightmostReachable gs u v = true → v ≤ u := by
  intro u hu hr
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _
    ((rightmostReachable_iff_snipped_nonempty gs hval v u hu).mp hr)
  exact snipped_le_root gs hval v u hu s hs

private theorem rightmostReachable_trans {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true) (v w : Nat) :
    ∀ u : Nat, u < gs.length →
      rightmostReachable gs u w = true → rightmostReachable gs w v = true →
      rightmostReachable gs u v = true := by
  intro u hu h1 h2
  have hw_lt : w < gs.length := by
    by_contra hnot
    rw [rightmostReachable] at h2
    split_ifs at h2
    · simp [hnot] at h2
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at h2
  obtain ⟨s1, hs1⟩ := List.exists_mem_of_ne_nil _
    ((rightmostReachable_iff_snipped_nonempty gs hval w u hu).mp h1)
  obtain ⟨s2, hs2⟩ := List.exists_mem_of_ne_nil _
    ((rightmostReachable_iff_snipped_nonempty gs hval v w hw_lt).mp h2)
  exact (rightmostReachable_iff_snipped_nonempty gs hval v u hu).mpr
    (List.ne_nil_of_mem (graftSnippedSnipped_mem gs hval v w u hu s1 s2 hs1 hs2))

private theorem list_sum_filter_ite {α M : Type} [AddCommMonoid M]
    (xs : List α) (p : α → Bool) (f : α → M) :
    ((xs.filter p).map f).sum = (xs.map fun w => if p w = true then f w else 0).sum := by
  induction xs with
  | nil => simp
  | cons x tl ihx =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hpx : p x <;> simp [ihx]

private theorem list_sum_single_nodup {α M : Type} [AddCommMonoid M]
    (xs : List α) (u : α) (f : α → M) (hnd : xs.Nodup) (hmem : u ∈ xs)
    (hz : ∀ x ∈ xs, x ≠ u → f x = 0) :
    (xs.map f).sum = f u := by
  induction xs with
  | nil => simp at hmem
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hrest : (tl.map f).sum = 0 :=
          List.sum_eq_zero fun y hy => by
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hy
            exact hz x' (List.mem_cons_of_mem _ hx') (fun h => hnd.1 (h ▸ hx'))
        rw [hrest, add_zero]
      · rw [hz x List.mem_cons_self (fun h => hnd.1 (h ▸ htl)), zero_add]
        exact ih hnd.2 htl fun y hy hne => hz y (List.mem_cons_of_mem x hy) hne

private theorem list_sum_split_nodup {α M : Type} [DecidableEq α] [AddCommMonoid M]
    (xs : List α) (u : α) (f : α → M) (hnd : xs.Nodup) (hmem : u ∈ xs) :
    (xs.map f).sum = f u + (xs.map fun w => if w = u then 0 else f w).sum := by
  induction xs with
  | nil => simp at hmem
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hrest : (tl.map fun w => if w = u then 0 else f w).sum = (tl.map f).sum := by
          refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
          have hne : w ≠ u := fun h => hnd.1 (h ▸ hw)
          simp [hne]
        simp [hrest]
      · have hxne : x ≠ u := fun h => hnd.1 (h ▸ htl)
        simp only [hxne, ↓reduceIte, ih hnd.2 htl]
        ac_rfl

private theorem list_sum_add_pointwise {α M : Type} [AddCommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem list_sum_flatMap_eq {α β M : Type} [AddCommMonoid M]
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_mul_left {α R : Type} [CommSemiring R] (c : R) (l : List α) (f : α → R) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

private theorem frontier_val_sums_zero_of_lt {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {m c : Nat} (hc : c < gs.length) (hlt : varCard (varVecAt gs c) < m) :
    ((frontierMul gs m c).map fun w =>
        gateQuot gs c w * wirePolyRec gs (portChild gs w .L) *
          wirePolyRec gs (portChild gs w .R)).sum = 0 ∧
    ((frontierAdd gs m c).map fun p =>
        gateQuot gs c p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum = 0 := by
  constructor
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    unfold frontierMul at hw
    rw [List.mem_filter, Bool.and_eq_true] at hw
    have hw_lt : w < gs.length := List.mem_range.mp hw.1
    have hobs := varCard_le_of_varLe (kos19_obs27_ptree gs hval hc hw_lt hw.2.1)
    rw [varCard_add] at hobs
    cases hgw : gs[w]? with
    | none => rw [hgw] at hw; simp at hw
    | some g' => cases g' with
      | const _ | var _ | add _ _ => rw [hgw] at hw; simp at hw
      | mul _ _ =>
          rw [hgw] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          omega
  · unfold frontierAdd
    rw [list_sum_flatMap_eq]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    by_cases hrc : rightmostReachable gs c w = true
    · have hw_lt : w < gs.length := List.mem_range.mp hw
      have hobs := varCard_le_of_varLe (kos19_obs27_ptree gs hval hc hw_lt hrc)
      rw [varCard_add] at hobs
      cases hgw : gs[w]? with
      | none => simp [hrc]
      | some g' => cases g' with
        | const _ | var _ | mul _ _ => simp [hrc]
        | add _ _ =>
            have hnot : ¬ m ≤ varCard (varVecAt gs w) := by omega
            simp [hrc, hnot]
    · simp [Bool.eq_false_iff.mpr hrc]

private theorem frontier_quot_sums_zero_of_lt_or_unreach {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {m c v : Nat} (hc : c < gs.length)
    (hor : rightmostReachable gs c v = false ∨ varCard (quotVarVecAt gs c v) < m) :
    ((frontierQuotMul gs m c v).map fun w =>
        gateQuot gs c w * wirePolyRec gs (portChild gs w .L) *
          gateQuot gs (portChild gs w .R) v).sum = 0 ∧
    ((frontierQuotAdd gs m c v).map fun p =>
        gateQuot gs c p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum = 0 := by
  rcases hor with hrf | hlt
  · constructor
    · refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      unfold frontierQuotMul at hw
      rw [List.mem_filter] at hw
      have hhw := hw.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw
      rcases hhw with ⟨⟨⟨hreach_cw, hreach_wv⟩, _⟩, _⟩
      exfalso
      have htr := rightmostReachable_trans gs hval v w c hc hreach_cw hreach_wv
      rw [htr] at hrf; cases hrf
    · unfold frontierQuotAdd
      rw [list_sum_flatMap_eq]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      by_cases hreach : rightmostReachable gs c w = true ∧ rightmostReachable gs w v = true
      · exfalso
        have htr := rightmostReachable_trans gs hval v w c hc hreach.1 hreach.2
        rw [htr] at hrf; cases hrf
      · rw [not_and_or] at hreach
        rcases hreach with h1 | h2
        · simp [Bool.eq_false_iff.mpr h1]
        · simp [Bool.eq_false_iff.mpr h2]
  · constructor
    · refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      unfold frontierQuotMul at hw
      rw [List.mem_filter] at hw
      have hw_lt : w < gs.length := List.mem_range.mp hw.1
      have hhw := hw.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw
      rcases hhw with ⟨⟨⟨hreach_cw, hreach_wv⟩, _⟩, hmatch⟩
      have hobs := varCard_le_of_varLe
        (kos19_obs27_snipped gs hval hc hw_lt hreach_cw hreach_wv)
      rw [varCard_add] at hobs
      cases hgw : gs[w]? with
      | none => rw [hgw] at hmatch; simp at hmatch
      | some g' => cases g' with
        | const _ | var _ | add _ _ => rw [hgw] at hmatch; simp at hmatch
        | mul _ _ =>
            rw [hgw] at hmatch
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
            omega
    · unfold frontierQuotAdd
      rw [list_sum_flatMap_eq]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      by_cases hrw : rightmostReachable gs c w = true ∧ rightmostReachable gs w v = true ∧ w ≠ v
      · have hw_lt : w < gs.length := List.mem_range.mp hw
        have hobs := varCard_le_of_varLe
          (kos19_obs27_snipped gs hval hc hw_lt hrw.1 hrw.2.1)
        rw [varCard_add] at hobs
        cases hgw : gs[w]? with
        | none => simp [hrw.1, hrw.2.1, hrw.2.2]
        | some g' => cases g' with
          | const _ | var _ | mul _ _ => simp [hrw.1, hrw.2.1, hrw.2.2]
          | add _ _ =>
              have hnot : ¬ m ≤ varCard (quotVarVecAt gs w v) := by omega
              simp [hrw.1, hrw.2.1, hrw.2.2, hnot]
      · simp only [not_and_or, ne_eq, not_not] at hrw
        rcases hrw with h1 | h2 | h3
        · simp [Bool.eq_false_iff.mpr h1]
        · simp [Bool.eq_false_iff.mpr h2]
        · simp [h3]

/-- **Repaired `Lemma 4.1 (4.2)` (`[KOS19-E5, E6]`):** for every well-formed binary circuit
`C`, threshold `m ≥ 2`, and gate `u` with `|Var(u)| ≥ m`, `[u]` decomposes over the right-edge
multiplicative frontier `frontierMul` and port-indexed additive frontier `frontierAdd`. -/
theorem kos19_lemma41_val_decomp {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {m : Nat} (hm : 2 ≤ m) :
    ∀ u : Nat, u < gs.length → m ≤ varCard (varVecAt gs u) →
      wirePolyRec gs u =
        ((frontierMul gs m u).map fun w =>
          gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
            wirePolyRec gs (portChild gs w .R)).sum +
        ((frontierAdd gs m u).map fun p =>
          gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu hum
      have hgv := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const _ =>
          exfalso
          have hvu : varVecAt gs u = fun _ => 0 := by rw [varVecAt, hget, hg]
          rw [hvu, varCard_zero] at hum; omega
      | var i =>
          exfalso
          have hvu : varVecAt gs u = varSingle i := by rw [varVecAt, hget, hg]
          rw [hvu, varCard_single] at hum; omega
      | mul l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have hr_lt : r < gs.length := Nat.lt_trans hgv.2 hu
          have hLHS : wirePolyRec gs u = wirePolyRec gs l * wirePolyRec gs r :=
            wirePolyRec_mul gs (by rwa [hg] at hget) hgv.1 hgv.2
          by_cases hrm : m ≤ varCard (varVecAt gs r)
          · have hih := ih r hgv.2 hr_lt hrm
            rw [hLHS, hih, mul_add]
            have hmul_eq :
                wirePolyRec gs l * ((frontierMul gs m r).map fun w =>
                    gateQuot gs r w * wirePolyRec gs (portChild gs w .L) *
                      wirePolyRec gs (portChild gs w .R)).sum =
                  ((frontierMul gs m u).map fun w =>
                    gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                      wirePolyRec gs (portChild gs w .R)).sum := by
              rw [list_sum_mul_left]
              unfold frontierMul
              rw [list_sum_filter_ite, list_sum_filter_ite]
              congr 1; refine List.map_congr_left fun w _ => ?_
              by_cases hwu : w = u
              · rw [hwu]
                have hr_not : rightmostReachable gs r u = false := by
                  by_contra hne
                  have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                  omega
                have hcond_f : (rightmostReachable gs u u &&
                    match gs[u]? with
                    | some (.mul _ r') => decide (m ≤ varCard (varVecAt gs u)) &&
                        decide (varCard (varVecAt gs r') < m)
                    | _ => false) = false := by
                  rw [hget, hg]; simp [Nat.not_lt.mpr hrm]
                rw [hr_not, hcond_f]; simp
              · have hquot_eq : gateQuot gs u w = wirePolyRec gs l * gateQuot gs r w :=
                  gateQuot_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_eq : rightmostReachable gs u w = rightmostReachable gs r w :=
                  rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2
                rw [hreach_eq]
                by_cases hc : (rightmostReachable gs r w &&
                    match gs[w]? with
                    | some (.mul _ r') => decide (m ≤ varCard (varVecAt gs w)) &&
                        decide (varCard (varVecAt gs r') < m)
                    | _ => false) = true
                · simp only [hc, ↓reduceIte, hquot_eq]; ring
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hadd_eq :
                wirePolyRec gs l * ((frontierAdd gs m r).map fun p =>
                    gateQuot gs r p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum =
                  ((frontierAdd gs m u).map fun p =>
                    gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum := by
              rw [list_sum_mul_left]
              unfold frontierAdd
              rw [list_sum_flatMap_eq, list_sum_flatMap_eq]
              congr 1; refine List.map_congr_left fun w _ => ?_
              rw [← list_sum_mul_left]
              by_cases hwu : w = u
              · rw [hwu]
                have hr_not : rightmostReachable gs r u = false := by
                  by_contra hne
                  have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                  omega
                rw [hr_not, hget, hg]; simp
              · have hquot_eq : gateQuot gs u w = wirePolyRec gs l * gateQuot gs r w :=
                  gateQuot_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_eq : rightmostReachable gs u w = rightmostReachable gs r w :=
                  rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2
                rw [hreach_eq]
                by_cases hrc : rightmostReachable gs r w = true
                · simp only [hrc, ↓reduceIte]
                  cases gs[w]? with
                  | none => simp
                  | some g' => cases g' with
                    | const _ | var _ | mul _ _ => simp
                    | add la ra =>
                        rw [list_sum_mul_left]
                        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                        have hp1 : p.1 = w := by
                          by_cases hmw : m ≤ varCard (varVecAt gs w)
                          · simp only [hmw, ↓reduceIte, List.mem_append] at hp
                            rcases hp with hL | hR
                            · by_cases h1 : varCard (varVecAt gs la) < m
                              · simp [h1] at hL; rw [hL]
                              · simp [h1] at hL
                            · by_cases h2 : varCard (varVecAt gs ra) < m
                              · simp [h2] at hR; rw [hR]
                              · simp [h2] at hR
                          · simp [hmw] at hp
                        rw [hp1, hquot_eq, mul_assoc]
                · simp only [Bool.eq_false_iff.mpr hrc, Bool.false_eq_true, ↓reduceIte,
                    List.map_nil, List.sum_nil, mul_zero]
            rw [hmul_eq, hadd_eq]
          · have hrl : varCard (varVecAt gs r) < m := Nat.lt_of_not_le hrm
            have hno_below : ∀ w ∈ List.range gs.length, w ≠ u →
                rightmostReachable gs u w = true → varCard (varVecAt gs w) < m := by
              intro w hw hwu hreach
              have hw_lt : w < gs.length := List.mem_range.mp hw
              have hr_reach : rightmostReachable gs r w = true := by
                rwa [rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2] at hreach
              have hobs := varCard_le_of_varLe (kos19_obs27_ptree gs hval hr_lt hw_lt hr_reach)
              rw [varCard_add] at hobs
              omega
            have hmul_sum :
                ((frontierMul gs m u).map fun w =>
                  gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                    wirePolyRec gs (portChild gs w .R)).sum =
                  wirePolyRec gs l * wirePolyRec gs r := by
              unfold frontierMul
              rw [list_sum_filter_ite]
              rw [list_sum_single_nodup (List.range gs.length) u _ List.nodup_range
                (List.mem_range.mpr hu) fun w hw hwu => by
                  by_cases hrw : rightmostReachable gs u w = true
                  · have hlt := hno_below w hw hwu hrw
                    cases hgw : gs[w]? with
                    | none => simp [hrw]
                    | some g' => cases g' with
                      | const _ | var _ | add _ _ => simp [hrw]
                      | mul _ _ => simp [hrw, Nat.not_le.mpr hlt]
                  · simp [Bool.eq_false_iff.mpr hrw]]
              have hu_cond : (rightmostReachable gs u u &&
                  match gs[u]? with
                  | some (.mul _ r') =>
                      decide (m ≤ varCard (varVecAt gs u)) &&
                        decide (varCard (varVecAt gs r') < m)
                  | _ => false) = true := by
                rw [rightmostReachable_self gs hu, hget, hg]; simp [hum, hrl]
              have hquu : gateQuot gs u u = 1 := gateQuot_self gs hu
              have hL : portChild gs u .L = l := by rw [portChild, hget, hg]
              have hR : portChild gs u .R = r := by rw [portChild, hget, hg]
              simp only [hu_cond, ↓reduceIte, hquu, hL, hR, one_mul]
            have hadd_zero :
                ((frontierAdd gs m u).map fun p =>
                  gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum = 0 := by
              unfold frontierAdd
              rw [list_sum_flatMap_eq]
              refine List.sum_eq_zero fun y hy => ?_
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
              by_cases hwu : w = u
              · rw [hwu, hget, hg]; simp
              · by_cases hrw : rightmostReachable gs u w = true
                · have hlt := hno_below w hw hwu hrw
                  cases hgw : gs[w]? with
                  | none => simp [hrw]
                  | some g' => cases g' with
                    | const _ | var _ | mul _ _ => simp [hrw]
                    | add _ _ => simp [hrw, Nat.not_le.mpr hlt]
                · simp [Bool.eq_false_iff.mpr hrw]
            rw [hLHS, hmul_sum, hadd_zero, add_zero]
      | add l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have hl_lt : l < gs.length := Nat.lt_trans hgv.1 hu
          have hr_lt : r < gs.length := Nat.lt_trans hgv.2 hu
          have hLHS : wirePolyRec gs u = wirePolyRec gs l + wirePolyRec gs r :=
            wirePolyRec_add gs (by rwa [hg] at hget) hgv.1 hgv.2
          have hmul_split :
              ((frontierMul gs m u).map fun w =>
                gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                  wirePolyRec gs (portChild gs w .R)).sum =
              ((frontierMul gs m l).map fun w =>
                gateQuot gs l w * wirePolyRec gs (portChild gs w .L) *
                  wirePolyRec gs (portChild gs w .R)).sum +
              ((frontierMul gs m r).map fun w =>
                gateQuot gs r w * wirePolyRec gs (portChild gs w .L) *
                  wirePolyRec gs (portChild gs w .R)).sum := by
            unfold frontierMul
            rw [list_sum_filter_ite, list_sum_filter_ite, list_sum_filter_ite, ← list_sum_add_pointwise]
            congr 1; refine List.map_congr_left fun w _ => ?_
            by_cases hwu : w = u
            · rw [hwu]
              have hl_not : rightmostReachable gs l u = false := by
                by_contra hne
                have hle := rightmostReachable_le gs hval u l hl_lt (Bool.eq_true_of_not_eq_false hne)
                omega
              have hr_not : rightmostReachable gs r u = false := by
                by_contra hne
                have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                omega
              simp [hget, hg, hl_not, hr_not]
            · have hquw : gateQuot gs u w = gateQuot gs l w + gateQuot gs r w :=
                gateQuot_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
              have hreach_uw : rightmostReachable gs u w =
                  (rightmostReachable gs l w || rightmostReachable gs r w) :=
                rightmostReachable_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
              rw [hreach_uw]
              cases hM : (match gs[w]? with
                | some (.mul _ r') => decide (m ≤ varCard (varVecAt gs w)) &&
                    decide (varCard (varVecAt gs r') < m)
                | _ => false)
              · simp
              · cases hrl : rightmostReachable gs l w <;> cases hrr : rightmostReachable gs r w
                · simp
                · have hzl := gateQuot_eq_zero_of_not_reachable gs hval hl_lt hrl
                  simp [hquw, hzl]
                · have hzr := gateQuot_eq_zero_of_not_reachable gs hval hr_lt hrr
                  simp [hquw, hzr]
                · simp [hquw, add_mul]
          have hadd_split :
              ((frontierAdd gs m u).map fun p =>
                gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum =
              (((frontierAdd gs m l).map fun p =>
                gateQuot gs l p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum +
                if varCard (varVecAt gs l) < m then wirePolyRec gs l else 0) +
              (((frontierAdd gs m r).map fun p =>
                gateQuot gs r p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum +
                if varCard (varVecAt gs r) < m then wirePolyRec gs r else 0) := by
            unfold frontierAdd
            rw [list_sum_flatMap_eq, list_sum_flatMap_eq, list_sum_flatMap_eq]
            have hu_in : u ∈ List.range gs.length := List.mem_range.mpr hu
            conv_lhs => rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            conv_rhs =>
              lhs; lhs; rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            conv_rhs =>
              rhs; lhs; rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            let ports (w : Nat) : List (Nat × PortSide) :=
              match gs[w]? with
              | some (.add l r) =>
                  if m ≤ varCard (varVecAt gs w) then
                    (if varCard (varVecAt gs l) < m then [(w, .L)] else []) ++
                    (if varCard (varVecAt gs r) < m then [(w, .R)] else [])
                  else []
              | _ => []
            have hports_mem : ∀ w p, p ∈ ports w → p.1 = w := by
              intro w p hp
              dsimp only [ports] at hp
              cases hgw : gs[w]? with
              | none => rw [hgw] at hp; simp at hp
              | some g' => cases g' with
                | const _ | var _ | mul _ _ => rw [hgw] at hp; simp at hp
                | add la ra =>
                    rw [hgw] at hp; dsimp only at hp
                    by_cases hmw : m ≤ varCard (varVecAt gs w)
                    · simp only [hmw, ↓reduceIte, List.mem_append] at hp
                      rcases hp with hL | hR
                      · by_cases h1 : varCard (varVecAt gs la) < m
                        · simp [h1] at hL; rw [hL]
                        · simp [h1] at hL
                      · by_cases h2 : varCard (varVecAt gs ra) < m
                        · simp [h2] at hR; rw [hR]
                        · simp [h2] at hR
                    · simp [hmw] at hp
            have hrest_eq :
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else ((if rightmostReachable gs u w = true then ports w else []).map
                    fun p => gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum).sum =
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else ((if rightmostReachable gs l w = true then ports w else []).map
                    fun p => gateQuot gs l p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum).sum +
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else ((if rightmostReachable gs r w = true then ports w else []).map
                    fun p => gateQuot gs r p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum).sum := by
              rw [← list_sum_add_pointwise]
              congr 1; refine List.map_congr_left fun w _ => ?_
              by_cases hwu : w = u
              · simp [hwu]
              · simp only [hwu, ↓reduceIte]
                have hquw : gateQuot gs u w = gateQuot gs l w + gateQuot gs r w :=
                  gateQuot_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_uw : rightmostReachable gs u w =
                    (rightmostReachable gs l w || rightmostReachable gs r w) :=
                  rightmostReachable_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                rw [hreach_uw]
                cases hrl : rightmostReachable gs l w <;> cases hrr : rightmostReachable gs r w
                · simp
                · have hzl := gateQuot_eq_zero_of_not_reachable gs hval hl_lt hrl
                  simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.map_nil,
                    List.sum_nil, zero_add]
                  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                  rw [hports_mem w p hp, hquw, hzl, zero_add]
                · have hzr := gateQuot_eq_zero_of_not_reachable gs hval hr_lt hrr
                  simp only [Bool.or_false, ↓reduceIte, Bool.false_eq_true, List.map_nil,
                    List.sum_nil, add_zero]
                  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                  rw [hports_mem w p hp, hquw, hzr, add_zero]
                · simp only [Bool.or_self, ↓reduceIte]
                  rw [← list_sum_add_pointwise]
                  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                  rw [hports_mem w p hp, hquw, add_mul]
            dsimp only [ports] at hrest_eq
            have hl_not : rightmostReachable gs l u = false := by
              by_contra hne
              have hle := rightmostReachable_le gs hval u l hl_lt (Bool.eq_true_of_not_eq_false hne)
              omega
            have hr_not : rightmostReachable gs r u = false := by
              by_contra hne
              have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
              omega
            have hu_reach : rightmostReachable gs u u = true := rightmostReachable_self gs hu
            have hquu : gateQuot gs u u = 1 := gateQuot_self gs hu
            have hpl : portChild gs u .L = l := by rw [portChild, hget, hg]
            have hpr : portChild gs u .R = r := by rw [portChild, hget, hg]
            have hu_term :
                ((if rightmostReachable gs u u = true then
                  match gs[u]? with
                  | some (.add l r) =>
                      if m ≤ varCard (varVecAt gs u) then
                        (if varCard (varVecAt gs l) < m then [(u, .L)] else []) ++
                        (if varCard (varVecAt gs r) < m then [(u, .R)] else [])
                      else []
                  | _ => []
                 else []).map fun p => gateQuot gs u p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum =
                (if varCard (varVecAt gs l) < m then wirePolyRec gs l else 0) +
                (if varCard (varVecAt gs r) < m then wirePolyRec gs r else 0) := by
              simp only [hu_reach, ↓reduceIte, hget, hg, hum, List.map_append, List.sum_append]
              split_ifs <;> simp [hquu, hpl, hpr]
            rw [hrest_eq, hu_term, hl_not, hr_not]
            simp; ring
          have hbranch : ∀ (c : Nat) (hcu : c < u) (hc : c < gs.length),
              ((frontierMul gs m c).map fun w =>
                  gateQuot gs c w * wirePolyRec gs (portChild gs w .L) *
                    wirePolyRec gs (portChild gs w .R)).sum +
                (((frontierAdd gs m c).map fun p =>
                  gateQuot gs c p.1 * wirePolyRec gs (portChild gs p.1 p.2)).sum +
                  if varCard (varVecAt gs c) < m then wirePolyRec gs c else 0) =
              wirePolyRec gs c := by
            intro c hcu hc
            by_cases hcm : m ≤ varCard (varVecAt gs c)
            · have hnot : ¬ varCard (varVecAt gs c) < m := Nat.not_lt.mpr hcm
              simp only [hnot, ↓reduceIte, add_zero]
              exact (ih c hcu hc hcm).symm
            · have hlt : varCard (varVecAt gs c) < m := Nat.lt_of_not_le hcm
              obtain ⟨hm0, ha0⟩ := frontier_val_sums_zero_of_lt gs hval hc hlt
              rw [hm0, ha0]; simp only [hlt, ↓reduceIte]; ring
          rw [hLHS, hmul_split, hadd_split]
          have hbL := hbranch l hgv.1 hl_lt
          have hbR := hbranch r hgv.2 hr_lt
          conv_lhs => rw [← hbL, ← hbR]
          ring

/-- **Repaired `Lemma 4.1 (4.3)` (`[KOS19-E5, E6]`):** for every well-formed binary circuit
`C`, threshold `m ≥ 1`, and pair `(u, v)` with `|Var(u : v)| ≥ m` (removing the paper's
redundant `|Var(v)| < m` requirement), `[u : v]` decomposes over `frontierQuotMul` and
`frontierQuotAdd`. -/
theorem kos19_lemma41_quot_decomp {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (v : Nat) {m : Nat} (hm : 1 ≤ m) :
    ∀ u : Nat, u < gs.length → m ≤ varCard (quotVarVecAt gs u v) →
      gateQuot gs u v =
        ((frontierQuotMul gs m u v).map fun w =>
          gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
            gateQuot gs (portChild gs w .R) v).sum +
        ((frontierQuotAdd gs m u v).map fun p =>
          gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu hum
      have huv : u ≠ v := by
        intro heq; subst heq
        have hqv : quotVarVecAt gs u u = fun _ => 0 := by rw [quotVarVecAt]; simp
        rw [hqv, varCard_zero] at hum; omega
      have hgv := arithDAG_gatesValidFrom_zero gs hval hu
      have hget : gs[u]? = some gs[u] := List.getElem?_eq_getElem hu
      cases hg : gs[u] with
      | const _ =>
          exfalso
          have hqv : quotVarVecAt gs u v = fun _ => 0 := by rw [quotVarVecAt]; simp [huv, hget, hg]
          rw [hqv, varCard_zero] at hum; omega
      | var _ =>
          exfalso
          have hqv : quotVarVecAt gs u v = fun _ => 0 := by rw [quotVarVecAt]; simp [huv, hget, hg]
          rw [hqv, varCard_zero] at hum; omega
      | mul l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have hr_lt : r < gs.length := Nat.lt_trans hgv.2 hu
          have hreach_rv : rightmostReachable gs r v = true := by
            by_contra hnot
            have hrf : rightmostReachable gs r v = false := Bool.eq_false_iff.mpr hnot
            have hqv : quotVarVecAt gs u v = fun _ => 0 := by
              rw [quotVarVecAt_mul gs huv (by rwa [hg] at hget) hgv.1 hgv.2, hrf]; simp
            rw [hqv, varCard_zero] at hum; omega
          have hLHS : gateQuot gs u v = wirePolyRec gs l * gateQuot gs r v :=
            gateQuot_mul gs huv (by rwa [hg] at hget) hgv.1 hgv.2
          by_cases hrm : m ≤ varCard (quotVarVecAt gs r v)
          · have hih := ih r hgv.2 hr_lt hrm
            rw [hLHS, hih, mul_add]
            have hmul_eq :
                wirePolyRec gs l * ((frontierQuotMul gs m r v).map fun w =>
                    gateQuot gs r w * wirePolyRec gs (portChild gs w .L) *
                      gateQuot gs (portChild gs w .R) v).sum =
                  ((frontierQuotMul gs m u v).map fun w =>
                    gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                      gateQuot gs (portChild gs w .R) v).sum := by
              rw [list_sum_mul_left]
              unfold frontierQuotMul
              rw [list_sum_filter_ite, list_sum_filter_ite]
              congr 1; refine List.map_congr_left fun w _ => ?_
              by_cases hwu : w = u
              · rw [hwu]
                have hr_not : rightmostReachable gs r u = false := by
                  by_contra hne
                  have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                  omega
                have hcond_f : (rightmostReachable gs u u && rightmostReachable gs u v && decide (u ≠ v) &&
                    match gs[u]? with
                    | some (.mul _ r') => decide (m ≤ varCard (quotVarVecAt gs u v)) &&
                        decide (varCard (quotVarVecAt gs r' v) < m)
                    | _ => false) = false := by
                  rw [hget, hg]; simp [Nat.not_lt.mpr hrm]
                rw [hr_not, hcond_f]; simp
              · have hquot_eq : gateQuot gs u w = wirePolyRec gs l * gateQuot gs r w :=
                  gateQuot_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_eq : rightmostReachable gs u w = rightmostReachable gs r w :=
                  rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2
                rw [hreach_eq]
                by_cases hc : (rightmostReachable gs r w && rightmostReachable gs w v && decide (w ≠ v) &&
                    match gs[w]? with
                    | some (.mul _ r') => decide (m ≤ varCard (quotVarVecAt gs w v)) &&
                        decide (varCard (quotVarVecAt gs r' v) < m)
                    | _ => false) = true
                · simp only [hc, ↓reduceIte, hquot_eq]; ring
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hadd_eq :
                wirePolyRec gs l * ((frontierQuotAdd gs m r v).map fun p =>
                    gateQuot gs r p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum =
                  ((frontierQuotAdd gs m u v).map fun p =>
                    gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum := by
              rw [list_sum_mul_left]
              unfold frontierQuotAdd
              rw [list_sum_flatMap_eq, list_sum_flatMap_eq]
              congr 1; refine List.map_congr_left fun w _ => ?_
              rw [← list_sum_mul_left]
              by_cases hwu : w = u
              · rw [hwu]
                have hr_not : rightmostReachable gs r u = false := by
                  by_contra hne
                  have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                  omega
                rw [hr_not, hget, hg]; simp
              · have hquot_eq : gateQuot gs u w = wirePolyRec gs l * gateQuot gs r w :=
                  gateQuot_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_eq : rightmostReachable gs u w = rightmostReachable gs r w :=
                  rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2
                rw [hreach_eq]
                by_cases hrc : (rightmostReachable gs r w && rightmostReachable gs w v && decide (w ≠ v)) = true
                · simp only [hrc, ↓reduceIte]
                  cases gs[w]? with
                  | none => simp
                  | some g' => cases g' with
                    | const _ | var _ | mul _ _ => simp
                    | add la ra =>
                        rw [list_sum_mul_left]
                        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                        have hp1 : p.1 = w := by
                          by_cases hmw : m ≤ varCard (quotVarVecAt gs w v)
                          · simp only [hmw, ↓reduceIte, List.mem_append] at hp
                            rcases hp with hL | hR
                            · by_cases h1 : (rightmostReachable gs la v &&
                                  decide (varCard (quotVarVecAt gs la v) < m)) = true
                              · simp [h1] at hL; rw [hL]
                              · simp [Bool.eq_false_iff.mpr h1] at hL
                            · by_cases h2 : (rightmostReachable gs ra v &&
                                  decide (varCard (quotVarVecAt gs ra v) < m)) = true
                              · simp [h2] at hR; rw [hR]
                              · simp [Bool.eq_false_iff.mpr h2] at hR
                          · simp [hmw] at hp
                        rw [hp1, hquot_eq, mul_assoc]
                · simp only [Bool.eq_false_iff.mpr hrc, Bool.false_eq_true, ↓reduceIte,
                    List.map_nil, List.sum_nil, mul_zero]
            rw [hmul_eq, hadd_eq]
          · have hrl : varCard (quotVarVecAt gs r v) < m := Nat.lt_of_not_le hrm
            have hno_below : ∀ w ∈ List.range gs.length, w ≠ u →
                rightmostReachable gs u w = true → rightmostReachable gs w v = true →
                varCard (quotVarVecAt gs w v) < m := by
              intro w hw hwu hreach_uw hreach_wv
              have hw_lt : w < gs.length := List.mem_range.mp hw
              have hr_reach : rightmostReachable gs r w = true := by
                rwa [rightmostReachable_mul gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.2] at hreach_uw
              have hobs := varCard_le_of_varLe
                (kos19_obs27_snipped gs hval hr_lt hw_lt hr_reach hreach_wv)
              rw [varCard_add] at hobs
              omega
            have hmul_sum :
                ((frontierQuotMul gs m u v).map fun w =>
                  gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                    gateQuot gs (portChild gs w .R) v).sum =
                  wirePolyRec gs l * gateQuot gs r v := by
              unfold frontierQuotMul
              rw [list_sum_filter_ite]
              rw [list_sum_single_nodup (List.range gs.length) u _ List.nodup_range
                (List.mem_range.mpr hu) fun w hw hwu => by
                  by_cases hrw : rightmostReachable gs u w = true ∧ rightmostReachable gs w v = true
                  · have hlt := hno_below w hw hwu hrw.1 hrw.2
                    cases hgw : gs[w]? with
                    | none => simp [hrw.1, hrw.2]
                    | some g' => cases g' with
                      | const _ | var _ | add _ _ => simp [hrw.1, hrw.2]
                      | mul _ _ => simp [hrw.1, hrw.2, Nat.not_le.mpr hlt]
                  · rw [not_and_or] at hrw
                    rcases hrw with h1 | h2
                    · simp [Bool.eq_false_iff.mpr h1]
                    · simp [Bool.eq_false_iff.mpr h2]]
              have hreach_uv : rightmostReachable gs u v = true := by
                rw [rightmostReachable_mul gs huv (by rwa [hg] at hget) hgv.2]; exact hreach_rv
              have hu_cond : (rightmostReachable gs u u && rightmostReachable gs u v &&
                  decide (u ≠ v) &&
                  match gs[u]? with
                  | some (.mul _ r') =>
                      decide (m ≤ varCard (quotVarVecAt gs u v)) &&
                        decide (varCard (quotVarVecAt gs r' v) < m)
                  | _ => false) = true := by
                rw [rightmostReachable_self gs hu, hreach_uv, hget, hg]
                simp [huv, hum, hrl]
              have hquu : gateQuot gs u u = 1 := gateQuot_self gs hu
              have hL : portChild gs u .L = l := by rw [portChild, hget, hg]
              have hR : portChild gs u .R = r := by rw [portChild, hget, hg]
              simp only [hu_cond, ↓reduceIte, hquu, hL, hR, one_mul]
            have hadd_zero :
                ((frontierQuotAdd gs m u v).map fun p =>
                  gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum = 0 := by
              unfold frontierQuotAdd
              rw [list_sum_flatMap_eq]
              refine List.sum_eq_zero fun y hy => ?_
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
              by_cases hwu : w = u
              · rw [hwu, hget, hg]; simp
              · by_cases hrw : rightmostReachable gs u w = true ∧ rightmostReachable gs w v = true
                · have hlt := hno_below w hw hwu hrw.1 hrw.2
                  cases hgw : gs[w]? with
                  | none => simp [hrw.1, hrw.2]
                  | some g' => cases g' with
                    | const _ | var _ | mul _ _ => simp [hrw.1, hrw.2]
                    | add _ _ => simp [hrw.1, hrw.2, Nat.not_le.mpr hlt]
                · rw [not_and_or] at hrw
                  rcases hrw with h1 | h2
                  · simp [Bool.eq_false_iff.mpr h1]
                  · simp [Bool.eq_false_iff.mpr h2]
            rw [hLHS, hmul_sum, hadd_zero, add_zero]
      | add l r =>
          rw [hg] at hgv
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have hl_lt : l < gs.length := Nat.lt_trans hgv.1 hu
          have hr_lt : r < gs.length := Nat.lt_trans hgv.2 hu
          have hLHS : gateQuot gs u v = gateQuot gs l v + gateQuot gs r v :=
            gateQuot_add gs huv (by rwa [hg] at hget) hgv.1 hgv.2
          have hmul_split :
              ((frontierQuotMul gs m u v).map fun w =>
                gateQuot gs u w * wirePolyRec gs (portChild gs w .L) *
                  gateQuot gs (portChild gs w .R) v).sum =
              ((frontierQuotMul gs m l v).map fun w =>
                gateQuot gs l w * wirePolyRec gs (portChild gs w .L) *
                  gateQuot gs (portChild gs w .R) v).sum +
              ((frontierQuotMul gs m r v).map fun w =>
                gateQuot gs r w * wirePolyRec gs (portChild gs w .L) *
                  gateQuot gs (portChild gs w .R) v).sum := by
            unfold frontierQuotMul
            rw [list_sum_filter_ite, list_sum_filter_ite, list_sum_filter_ite, ← list_sum_add_pointwise]
            congr 1; refine List.map_congr_left fun w _ => ?_
            by_cases hwu : w = u
            · rw [hwu]
              have hl_not : rightmostReachable gs l u = false := by
                by_contra hne
                have hle := rightmostReachable_le gs hval u l hl_lt (Bool.eq_true_of_not_eq_false hne)
                omega
              have hr_not : rightmostReachable gs r u = false := by
                by_contra hne
                have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
                omega
              simp [hget, hg, hl_not, hr_not]
            · have hquw : gateQuot gs u w = gateQuot gs l w + gateQuot gs r w :=
                gateQuot_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
              have hreach_uw : rightmostReachable gs u w =
                  (rightmostReachable gs l w || rightmostReachable gs r w) :=
                rightmostReachable_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
              rw [hreach_uw]
              cases hM : (rightmostReachable gs w v && decide (w ≠ v) &&
                  match gs[w]? with
                  | some (.mul _ r') => decide (m ≤ varCard (quotVarVecAt gs w v)) &&
                      decide (varCard (quotVarVecAt gs r' v) < m)
                  | _ => false)
              · have hzero : ∀ b : Bool, (b && rightmostReachable gs w v && decide (w ≠ v) &&
                    match gs[w]? with
                    | some (.mul _ r') => decide (m ≤ varCard (quotVarVecAt gs w v)) &&
                        decide (varCard (quotVarVecAt gs r' v) < m)
                    | _ => false) = false := by
                  intro b; simp only [Bool.and_assoc] at hM ⊢; rw [hM, Bool.and_false]
                simp only [hzero, Bool.false_eq_true, ↓reduceIte, add_zero]
              · have hM' : ∀ b : Bool, (b && rightmostReachable gs w v && decide (w ≠ v) &&
                    match gs[w]? with
                    | some (.mul _ r') => decide (m ≤ varCard (quotVarVecAt gs w v)) &&
                        decide (varCard (quotVarVecAt gs r' v) < m)
                    | _ => false) = b := by
                  intro b; simp only [Bool.and_assoc] at hM ⊢; rw [hM, Bool.and_true]
                simp only [hM']
                cases hrl : rightmostReachable gs l w <;> cases hrr : rightmostReachable gs r w
                · simp
                · have hzl := gateQuot_eq_zero_of_not_reachable gs hval hl_lt hrl
                  simp [hquw, hzl]
                · have hzr := gateQuot_eq_zero_of_not_reachable gs hval hr_lt hrr
                  simp [hquw, hzr]
                · simp [hquw, add_mul]
          have hadd_split :
              ((frontierQuotAdd gs m u v).map fun p =>
                gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum =
              (((frontierQuotAdd gs m l v).map fun p =>
                gateQuot gs l p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum +
                if rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)
                then gateQuot gs l v else 0) +
              (((frontierQuotAdd gs m r v).map fun p =>
                gateQuot gs r p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum +
                if rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)
                then gateQuot gs r v else 0) := by
            unfold frontierQuotAdd
            rw [list_sum_flatMap_eq, list_sum_flatMap_eq, list_sum_flatMap_eq]
            have hu_in : u ∈ List.range gs.length := List.mem_range.mpr hu
            conv_lhs => rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            conv_rhs =>
              lhs; lhs; rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            conv_rhs =>
              rhs; lhs; rw [list_sum_split_nodup (List.range gs.length) u _ List.nodup_range hu_in]
            let ports (w : Nat) : List (Nat × PortSide) :=
              match gs[w]? with
              | some (.add l r) =>
                  if m ≤ varCard (quotVarVecAt gs w v) then
                    (if rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)
                      then [(w, .L)] else []) ++
                    (if rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)
                      then [(w, .R)] else [])
                  else []
              | _ => []
            have hports_mem : ∀ w p, p ∈ ports w → p.1 = w := by
              intro w p hp
              dsimp only [ports] at hp
              cases hgw : gs[w]? with
              | none => rw [hgw] at hp; simp at hp
              | some g' => cases g' with
                | const _ | var _ | mul _ _ => rw [hgw] at hp; simp at hp
                | add la ra =>
                    rw [hgw] at hp; dsimp only at hp
                    by_cases hmw : m ≤ varCard (quotVarVecAt gs w v)
                    · simp only [hmw, ↓reduceIte, List.mem_append] at hp
                      rcases hp with hL | hR
                      · by_cases h1 : (rightmostReachable gs la v &&
                              decide (varCard (quotVarVecAt gs la v) < m)) = true
                        · simp [h1] at hL; rw [hL]
                        · simp [Bool.eq_false_iff.mpr h1] at hL
                      · by_cases h2 : (rightmostReachable gs ra v &&
                              decide (varCard (quotVarVecAt gs ra v) < m)) = true
                        · simp [h2] at hR; rw [hR]
                        · simp [Bool.eq_false_iff.mpr h2] at hR
                    · simp [hmw] at hp
            have hrest_eq :
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else
                    ((if rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v)
                      then ports w else []).map
                      fun p => gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum).sum =
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else
                    ((if rightmostReachable gs l w && rightmostReachable gs w v && decide (w ≠ v)
                      then ports w else []).map
                      fun p => gateQuot gs l p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum).sum +
                ((List.range gs.length).map fun w =>
                  if w = u then 0 else
                    ((if rightmostReachable gs r w && rightmostReachable gs w v && decide (w ≠ v)
                      then ports w else []).map
                      fun p => gateQuot gs r p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum).sum := by
              rw [← list_sum_add_pointwise]
              congr 1; refine List.map_congr_left fun w _ => ?_
              by_cases hwu : w = u
              · simp [hwu]
              · simp only [hwu, ↓reduceIte]
                have hquw : gateQuot gs u w = gateQuot gs l w + gateQuot gs r w :=
                  gateQuot_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                have hreach_uw : rightmostReachable gs u w =
                    (rightmostReachable gs l w || rightmostReachable gs r w) :=
                  rightmostReachable_add gs (Ne.symm hwu) (by rwa [hg] at hget) hgv.1 hgv.2
                rw [hreach_uw]
                simp only [Bool.and_assoc]
                cases hwv : rightmostReachable gs w v && decide (w ≠ v)
                · simp
                · simp only [Bool.and_true]
                  cases hrl : rightmostReachable gs l w <;> cases hrr : rightmostReachable gs r w
                  · simp
                  · have hzl := gateQuot_eq_zero_of_not_reachable gs hval hl_lt hrl
                    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.map_nil,
                      List.sum_nil, zero_add]
                    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                    rw [hports_mem w p hp, hquw, hzl, zero_add]
                  · have hzr := gateQuot_eq_zero_of_not_reachable gs hval hr_lt hrr
                    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
                      List.sum_nil, add_zero]
                    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                    rw [hports_mem w p hp, hquw, hzr, add_zero]
                  · simp only [Bool.or_self, ↓reduceIte]
                    rw [← list_sum_add_pointwise]
                    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
                    rw [hports_mem w p hp, hquw, add_mul]
            dsimp only [ports] at hrest_eq
            have hl_not : rightmostReachable gs l u = false := by
              by_contra hne
              have hle := rightmostReachable_le gs hval u l hl_lt (Bool.eq_true_of_not_eq_false hne)
              omega
            have hr_not : rightmostReachable gs r u = false := by
              by_contra hne
              have hle := rightmostReachable_le gs hval u r hr_lt (Bool.eq_true_of_not_eq_false hne)
              omega
            have hreach_uv : rightmostReachable gs u v = true := by
              by_contra hnot
              have hne : allSnippedTrees gs v u = [] := by
                by_contra hne'
                exact hnot ((rightmostReachable_iff_snipped_nonempty gs hval v u hu).mpr hne')
              have hqv : quotVarVecAt gs u v = fun _ => 0 := by
                funext i; rw [kos19_quotVarVec_eq_sup_snipped gs hval v u hu i, hne]; simp
              rw [hqv, varCard_zero] at hum; omega
            have hu_reach : rightmostReachable gs u u = true := rightmostReachable_self gs hu
            have hquu : gateQuot gs u u = 1 := gateQuot_self gs hu
            have hpl : portChild gs u .L = l := by rw [portChild, hget, hg]
            have hpr : portChild gs u .R = r := by rw [portChild, hget, hg]
            have hcond_u : (rightmostReachable gs u u && rightmostReachable gs u v && decide (u ≠ v)) = true := by
              rw [hu_reach, hreach_uv]; simp [huv]
            have hu_term :
                ((if rightmostReachable gs u u && rightmostReachable gs u v && decide (u ≠ v) then
                  match gs[u]? with
                  | some (.add l r) =>
                      if m ≤ varCard (quotVarVecAt gs u v) then
                        (if rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)
                          then [(u, .L)] else []) ++
                        (if rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)
                          then [(u, .R)] else [])
                      else []
                  | _ => []
                 else []).map fun p => gateQuot gs u p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum =
                (if rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)
                  then gateQuot gs l v else 0) +
                (if rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)
                  then gateQuot gs r v else 0) := by
              simp only [hcond_u, ↓reduceIte, hget, hg, hum, List.map_append, List.sum_append]
              split_ifs <;> simp [hquu, hpl, hpr]
            rw [hrest_eq, hu_term, hl_not, hr_not]
            simp; ring
          have hbranch : ∀ (c : Nat) (hcu : c < u) (hc : c < gs.length),
              ((frontierQuotMul gs m c v).map fun w =>
                  gateQuot gs c w * wirePolyRec gs (portChild gs w .L) *
                    gateQuot gs (portChild gs w .R) v).sum +
                (((frontierQuotAdd gs m c v).map fun p =>
                  gateQuot gs c p.1 * gateQuot gs (portChild gs p.1 p.2) v).sum +
                  if rightmostReachable gs c v && decide (varCard (quotVarVecAt gs c v) < m)
                  then gateQuot gs c v else 0) =
              gateQuot gs c v := by
            intro c hcu hc
            by_cases hrcv : rightmostReachable gs c v = true
            · by_cases hcm : m ≤ varCard (quotVarVecAt gs c v)
              · have hnot : ¬ varCard (quotVarVecAt gs c v) < m := Nat.not_lt.mpr hcm
                simp only [hrcv, Bool.true_and, decide_eq_true_eq, hnot, ↓reduceIte, add_zero]
                exact (ih c hcu hc hcm).symm
              · have hlt : varCard (quotVarVecAt gs c v) < m := Nat.lt_of_not_le hcm
                obtain ⟨hm0, ha0⟩ := frontier_quot_sums_zero_of_lt_or_unreach gs hval hc (Or.inr hlt)
                rw [hm0, ha0]; simp [hrcv, hlt]
            · have hrf : rightmostReachable gs c v = false := Bool.eq_false_iff.mpr hrcv
              have hz := gateQuot_eq_zero_of_not_reachable gs hval hc hrf
              obtain ⟨hm0, ha0⟩ := frontier_quot_sums_zero_of_lt_or_unreach gs hval hc (Or.inl hrf)
              rw [hm0, ha0, hrf, hz]; simp
          rw [hLHS, hmul_split, hadd_split]
          have hbL := hbranch l hgv.1 hl_lt
          have hbR := hbranch r hgv.2 hr_lt
          conv_lhs => rw [← hbL, ← hbR]
          ring

/-! ## Section 3: Kernel-Checked Witnesses for `[KOS19-E5]` and `[KOS19-E6]` -/

/-- Literal unoriented `F_m^×` (scanning both `.L` and `.R` ports of multiplication gates)
used exclusively to exhibit the `[KOS19-E6]` failure witness. -/
def literalUnorientedFrontierMul {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u : Nat) : List (Nat × PortSide) :=
  (List.range gs.length).flatMap fun w =>
    if rightmostReachable gs u w then
      match gs[w]? with
      | some (.mul l r) =>
          if m ≤ varCard (varVecAt gs w) then
            (if varCard (varVecAt gs l) < m then [(w, .L)] else []) ++
            (if varCard (varVecAt gs r) < m then [(w, .R)] else [])
          else []
      | _ => []
    else []

private def e5MulGates : List (ArithGate ℚ 2) := [.var 0, .var 1, .mul 0 1]
private def e5AddGates : List (ArithGate ℚ 2) := [.var 0, .var 1, .add 0 1]

private theorem varCard_varSingle {n : Nat} (i : Fin n) : varCard (varSingle i) = 1 := by
  rw [varCard_single]

private theorem e5Mul_var0 : varCard (varVecAt e5MulGates 0) = 1 := by
  rw [varVecAt_var e5MulGates (i := 0) rfl, varCard_varSingle]

private theorem e5Mul_var1 : varCard (varVecAt e5MulGates 1) = 1 := by
  rw [varVecAt_var e5MulGates (i := 1) rfl, varCard_varSingle]

private theorem e5Mul_var2 : varCard (varVecAt e5MulGates 2) = 2 := by
  rw [varVecAt_mul e5MulGates (l := 0) (r := 1) rfl (by decide) (by decide), varCard_add,
      e5Mul_var0, e5Mul_var1]

private theorem e5Mul_r22 : rightmostReachable e5MulGates 2 2 = true :=
  rightmostReachable_self e5MulGates (by decide)

private theorem e5Mul_r21 : rightmostReachable e5MulGates 2 1 = true := by
  rw [rightmostReachable_mul e5MulGates (l := 0) (r := 1) (by decide) rfl (by decide),
      rightmostReachable_self e5MulGates (by decide)]

private theorem e5Mul_r20 : rightmostReachable e5MulGates 2 0 = false := by
  rw [rightmostReachable_mul e5MulGates (l := 0) (r := 1) (by decide) rfl (by decide),
      rightmostReachable_var e5MulGates (i := 1) (by decide) rfl]

private theorem e5Add_var0 : varCard (varVecAt e5AddGates 0) = 1 := by
  rw [varVecAt_var e5AddGates (i := 0) rfl, varCard_varSingle]

private theorem e5Add_var1 : varCard (varVecAt e5AddGates 1) = 1 := by
  rw [varVecAt_var e5AddGates (i := 1) rfl, varCard_varSingle]

private theorem e5Add_var2 : varCard (varVecAt e5AddGates 2) = 2 := by
  have h0 : varVecAt e5AddGates 0 = varSingle (0 : Fin 2) :=
    varVecAt_var e5AddGates (i := 0) rfl
  have h1 : varVecAt e5AddGates 1 = varSingle (1 : Fin 2) :=
    varVecAt_var e5AddGates (i := 1) rfl
  rw [varVecAt_add e5AddGates (l := 0) (r := 1) rfl (by decide) (by decide), h0, h1, varCard]
  simp only [Fin.sum_univ_two, varMax, varSingle]; decide

private theorem e5Add_r22 : rightmostReachable e5AddGates 2 2 = true :=
  rightmostReachable_self e5AddGates (by decide)

/-- **`[KOS19-E5]` Kernel-Checked Witness:** at `t = 2, m = 1`, on `u = X 0 * X 1` and
`u = X 0 + X 1`, both `frontierMul` and `frontierAdd` are empty so `(4.2)` evaluates to `0 ≠ [u]`,
whereas `m = 2` on a `|Var| ≥ 2` circuit succeeds. -/
theorem kos19_erratum_e5_t2_m1_counterexample :
    (frontierMul e5MulGates 1 2 = [] ∧ frontierAdd e5MulGates 1 2 = [] ∧
      wirePolyRec e5MulGates 2 ≠ (0 : MvPolynomial (Fin 2) ℚ)) ∧
    (frontierMul e5AddGates 1 2 = [] ∧ frontierAdd e5AddGates 1 2 = [] ∧
      wirePolyRec e5AddGates 2 ≠ (0 : MvPolynomial (Fin 2) ℚ)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold frontierMul
    rw [show e5MulGates.length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
    have hg1 : e5MulGates[1]? = some (.var 1) := rfl
    have hg2 : e5MulGates[2]? = some (.mul 0 1) := rfl
    simp [e5Mul_r20, e5Mul_r21, e5Mul_r22, hg1, hg2, e5Mul_var1, e5Mul_var2]
  · unfold frontierAdd
    rw [show e5MulGates.length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
    have hg1 : e5MulGates[1]? = some (.var 1) := rfl
    have hg2 : e5MulGates[2]? = some (.mul 0 1) := rfl
    simp [e5Mul_r20, e5Mul_r21, e5Mul_r22, hg1, hg2]
  · intro heq
    have h1 := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : ℚ)) heq
    simp [wirePolyRec, e5MulGates] at h1
  · unfold frontierMul
    rw [show e5AddGates.length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
    have hg0 : e5AddGates[0]? = some (.var 0) := rfl
    have hg1 : e5AddGates[1]? = some (.var 1) := rfl
    have hg2 : e5AddGates[2]? = some (.add 0 1) := rfl
    have hr20 : rightmostReachable e5AddGates 2 0 = true := by
      rw [rightmostReachable_add e5AddGates (l := 0) (r := 1) (by decide) rfl
            (by decide) (by decide),
          rightmostReachable_self e5AddGates (by decide), Bool.true_or]
    have hr21 : rightmostReachable e5AddGates 2 1 = true := by
      rw [rightmostReachable_add e5AddGates (l := 0) (r := 1) (by decide) rfl
            (by decide) (by decide),
          rightmostReachable_self e5AddGates (by decide), Bool.or_true]
    simp [hr20, hr21, e5Add_r22, hg0, hg1, hg2]
  · unfold frontierAdd
    rw [show e5AddGates.length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
    have hg0 : e5AddGates[0]? = some (.var 0) := rfl
    have hg1 : e5AddGates[1]? = some (.var 1) := rfl
    have hg2 : e5AddGates[2]? = some (.add 0 1) := rfl
    have hr20 : rightmostReachable e5AddGates 2 0 = true := by
      rw [rightmostReachable_add e5AddGates (l := 0) (r := 1) (by decide) rfl
            (by decide) (by decide),
          rightmostReachable_self e5AddGates (by decide), Bool.true_or]
    have hr21 : rightmostReachable e5AddGates 2 1 = true := by
      rw [rightmostReachable_add e5AddGates (l := 0) (r := 1) (by decide) rfl
            (by decide) (by decide),
          rightmostReachable_self e5AddGates (by decide), Bool.or_true]
    simp [hr20, hr21, e5Add_r22, hg0, hg1, hg2, e5Add_var0, e5Add_var1, e5Add_var2]
  · intro heq
    have h1 := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : ℚ)) heq
    simp [wirePolyRec, e5AddGates] at h1

private def e6Gates : List (ArithGate ℚ 5) :=
  [.var 0, .var 1, .var 2, .var 3, .var 4,
   .mul 0 1, .mul 2 3, .mul 5 6, .add 7 4]

private def e6RepGates : List (ArithGate ℚ 3) :=
  [.var 0, .var 1, .var 2, .mul 0 1, .add 3 2, .add 4 2]

private theorem e6_vc0 : varCard (varVecAt e6Gates 0) = 1 := by
  rw [varVecAt_var e6Gates (i := 0) rfl, varCard_varSingle]
private theorem e6_vc1 : varCard (varVecAt e6Gates 1) = 1 := by
  rw [varVecAt_var e6Gates (i := 1) rfl, varCard_varSingle]
private theorem e6_vc2 : varCard (varVecAt e6Gates 2) = 1 := by
  rw [varVecAt_var e6Gates (i := 2) rfl, varCard_varSingle]
private theorem e6_vc3 : varCard (varVecAt e6Gates 3) = 1 := by
  rw [varVecAt_var e6Gates (i := 3) rfl, varCard_varSingle]
private theorem e6_vc4 : varCard (varVecAt e6Gates 4) = 1 := by
  rw [varVecAt_var e6Gates (i := 4) rfl, varCard_varSingle]
private theorem e6_vc5 : varCard (varVecAt e6Gates 5) = 2 := by
  rw [varVecAt_mul e6Gates (l := 0) (r := 1) rfl (by decide) (by decide),
      varCard_add, e6_vc0, e6_vc1]
private theorem e6_vc6 : varCard (varVecAt e6Gates 6) = 2 := by
  rw [varVecAt_mul e6Gates (l := 2) (r := 3) rfl (by decide) (by decide),
      varCard_add, e6_vc2, e6_vc3]
private theorem e6_vc7 : varCard (varVecAt e6Gates 7) = 4 := by
  rw [varVecAt_mul e6Gates (l := 5) (r := 6) rfl (by decide) (by decide),
      varCard_add, e6_vc5, e6_vc6]
private theorem e6_vc8 : varCard (varVecAt e6Gates 8) = 5 := by
  have hv0 := varVecAt_var e6Gates (u := 0) (i := 0) rfl
  have hv1 := varVecAt_var e6Gates (u := 1) (i := 1) rfl
  have hv2 := varVecAt_var e6Gates (u := 2) (i := 2) rfl
  have hv3 := varVecAt_var e6Gates (u := 3) (i := 3) rfl
  have hv4 := varVecAt_var e6Gates (u := 4) (i := 4) rfl
  have hv5 := varVecAt_mul e6Gates (u := 5) (l := 0) (r := 1) rfl (by decide) (by decide)
  have hv6 := varVecAt_mul e6Gates (u := 6) (l := 2) (r := 3) rfl (by decide) (by decide)
  have hv7 := varVecAt_mul e6Gates (u := 7) (l := 5) (r := 6) rfl (by decide) (by decide)
  have hv8 := varVecAt_add e6Gates (u := 8) (l := 7) (r := 4) rfl (by decide) (by decide)
  rw [hv8, hv7, hv5, hv6, hv0, hv1, hv2, hv3, hv4, varCard]
  simp only [Fin.sum_univ_five, varMax, varAdd, varSingle]; decide

private theorem e6_r88 : rightmostReachable e6Gates 8 8 = true :=
  rightmostReachable_self e6Gates (by decide)
private theorem e6_r87 : rightmostReachable e6Gates 8 7 = true := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_self e6Gates (by decide), Bool.true_or]
private theorem e6_r86 : rightmostReachable e6Gates 8 6 = true := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_self e6Gates (by decide), Bool.true_or]
private theorem e6_r85 : rightmostReachable e6Gates 8 5 = false := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_mul e6Gates (l := 2) (r := 3) (by decide) rfl (by decide),
      rightmostReachable_var e6Gates (i := 3) (by decide) rfl,
      rightmostReachable_var e6Gates (i := 4) (by decide) rfl]; rfl
private theorem e6_r84 : rightmostReachable e6Gates 8 4 = true := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_self e6Gates (by decide), Bool.or_true]
private theorem e6_r83 : rightmostReachable e6Gates 8 3 = true := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_mul e6Gates (l := 2) (r := 3) (by decide) rfl (by decide),
      rightmostReachable_self e6Gates (by decide), Bool.true_or]
private theorem e6_r82 : rightmostReachable e6Gates 8 2 = false := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_mul e6Gates (l := 2) (r := 3) (by decide) rfl (by decide),
      rightmostReachable_var e6Gates (i := 3) (by decide) rfl,
      rightmostReachable_var e6Gates (i := 4) (by decide) rfl]; rfl
private theorem e6_r81 : rightmostReachable e6Gates 8 1 = false := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_mul e6Gates (l := 2) (r := 3) (by decide) rfl (by decide),
      rightmostReachable_var e6Gates (i := 3) (by decide) rfl,
      rightmostReachable_var e6Gates (i := 4) (by decide) rfl]; rfl
private theorem e6_r80 : rightmostReachable e6Gates 8 0 = false := by
  rw [rightmostReachable_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
      rightmostReachable_mul e6Gates (l := 5) (r := 6) (by decide) rfl (by decide),
      rightmostReachable_mul e6Gates (l := 2) (r := 3) (by decide) rfl (by decide),
      rightmostReachable_var e6Gates (i := 3) (by decide) rfl,
      rightmostReachable_var e6Gates (i := 4) (by decide) rfl]; rfl

private theorem e6Rep_vc0 : varCard (varVecAt e6RepGates 0) = 1 := by
  rw [varVecAt_var e6RepGates (i := 0) rfl, varCard_varSingle]
private theorem e6Rep_vc1 : varCard (varVecAt e6RepGates 1) = 1 := by
  rw [varVecAt_var e6RepGates (i := 1) rfl, varCard_varSingle]
private theorem e6Rep_vc2 : varCard (varVecAt e6RepGates 2) = 1 := by
  rw [varVecAt_var e6RepGates (i := 2) rfl, varCard_varSingle]
private theorem e6Rep_vc3 : varCard (varVecAt e6RepGates 3) = 2 := by
  rw [varVecAt_mul e6RepGates (l := 0) (r := 1) rfl (by decide) (by decide), varCard_add,
      e6Rep_vc0, e6Rep_vc1]
private theorem e6Rep_vc4 : varCard (varVecAt e6RepGates 4) = 3 := by
  have hv0 := varVecAt_var e6RepGates (u := 0) (i := 0) rfl
  have hv1 := varVecAt_var e6RepGates (u := 1) (i := 1) rfl
  have hv2 := varVecAt_var e6RepGates (u := 2) (i := 2) rfl
  have hv3 := varVecAt_mul e6RepGates (u := 3) (l := 0) (r := 1) rfl (by decide) (by decide)
  have hv4 := varVecAt_add e6RepGates (u := 4) (l := 3) (r := 2) rfl (by decide) (by decide)
  rw [hv4, hv3, hv0, hv1, hv2, varCard]
  simp only [Fin.sum_univ_three, varMax, varAdd, varSingle]; decide
private theorem e6Rep_vc5 : varCard (varVecAt e6RepGates 5) = 3 := by
  have hv0 := varVecAt_var e6RepGates (u := 0) (i := 0) rfl
  have hv1 := varVecAt_var e6RepGates (u := 1) (i := 1) rfl
  have hv2 := varVecAt_var e6RepGates (u := 2) (i := 2) rfl
  have hv3 := varVecAt_mul e6RepGates (u := 3) (l := 0) (r := 1) rfl (by decide) (by decide)
  have hv4 := varVecAt_add e6RepGates (u := 4) (l := 3) (r := 2) rfl (by decide) (by decide)
  have hv5 := varVecAt_add e6RepGates (u := 5) (l := 4) (r := 2) rfl (by decide) (by decide)
  rw [hv5, hv4, hv3, hv0, hv1, hv2, varCard]
  simp only [Fin.sum_univ_three, varMax, varAdd, varSingle]; decide

private theorem e6Rep_r55 : rightmostReachable e6RepGates 5 5 = true :=
  rightmostReachable_self e6RepGates (by decide)
private theorem e6Rep_r54 : rightmostReachable e6RepGates 5 4 = true := by
  rw [rightmostReachable_add e6RepGates (u := 5) (l := 4) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_self e6RepGates (by decide), Bool.true_or]
private theorem e6Rep_r53 : rightmostReachable e6RepGates 5 3 = true := by
  rw [rightmostReachable_add e6RepGates (u := 5) (l := 4) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_add e6RepGates (u := 4) (l := 3) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_self e6RepGates (by decide)]; rfl
private theorem e6Rep_r52 : rightmostReachable e6RepGates 5 2 = true := by
  rw [rightmostReachable_add e6RepGates (u := 5) (l := 4) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_self e6RepGates (by decide), Bool.or_true]
private theorem e6Rep_r51 : rightmostReachable e6RepGates 5 1 = true := by
  rw [rightmostReachable_add e6RepGates (u := 5) (l := 4) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_add e6RepGates (u := 4) (l := 3) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_mul e6RepGates (u := 3) (l := 0) (r := 1) (by decide) rfl (by decide),
      rightmostReachable_self e6RepGates (by decide)]; rfl
private theorem e6Rep_r50 : rightmostReachable e6RepGates 5 0 = false := by
  rw [rightmostReachable_add e6RepGates (u := 5) (l := 4) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_add e6RepGates (u := 4) (l := 3) (r := 2) (by decide) rfl
        (by decide) (by decide),
      rightmostReachable_mul e6RepGates (u := 3) (l := 0) (r := 1) (by decide) rfl (by decide),
      rightmostReachable_var e6RepGates (u := 1) (i := 1) (by decide) rfl,
      rightmostReachable_var e6RepGates (u := 2) (i := 2) (by decide) rfl]; rfl

/-- **`[KOS19-E6]` Kernel-Checked Witness (Right-Edge Orientation & Port-Indexing):**
On the right-heavy circuit `u = (X 0 * X 1) * (X 2 * X 3) + X 4` at `m = 3`:
1. literal unoriented `F_3^×` includes BOTH `(w, L)` and `(w, R)` on `w = (X 0 * X 1) * (X 2 * X 3)`
   and evaluates `(4.2)` to `X 0^2 * X 1^2 + X 0 * X 1 * X 2 * X 3 + X 4 ≠ [u]`;
2. repaired right-edge `frontierMul` + port-indexed `frontierAdd` evaluates to exact `[u]`;
3. on repeated-child `(x_0 * x_1 + x_2) + x_2` at `m = 3`, port-indexed `frontierAdd` retains
   all `3` ports `[(4, .L), (4, .R), (5, .R)]` without collapsing `(4, .R)` and `(5, .R)`
   targeting `x_2` (`length = 3`). -/
theorem kos19_erratum_e6_right_edge_and_port_witness :
    (literalUnorientedFrontierMul e6Gates 3 8 = [(7, .L), (7, .R)]) ∧
    (((literalUnorientedFrontierMul e6Gates 3 8).map fun p =>
        gateQuot e6Gates 8 p.1 * wirePolyRec e6Gates (portChild e6Gates p.1 p.2) *
          wirePolyRec e6Gates (portChild e6Gates p.1 p.2)).sum +
      ((frontierAdd e6Gates 3 8).map fun p =>
        gateQuot e6Gates 8 p.1 * wirePolyRec e6Gates (portChild e6Gates p.1 p.2)).sum ≠
      wirePolyRec e6Gates 8) ∧
    (frontierMul e6Gates 3 8 = [7] ∧ frontierAdd e6Gates 3 8 = [(8, .R)]) ∧
    ((frontierAdd e6RepGates 3 5).length = 3 ∧
      frontierAdd e6RepGates 3 5 = [(4, .L), (4, .R), (5, .R)]) := by
  have hM : literalUnorientedFrontierMul e6Gates 3 8 = [(7, .L), (7, .R)] := by
    unfold literalUnorientedFrontierMul
    rw [show e6Gates.length = 9 from rfl, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    have hg3 : e6Gates[3]? = some (.var 3) := rfl
    have hg4 : e6Gates[4]? = some (.var 4) := rfl
    have hg6 : e6Gates[6]? = some (.mul 2 3) := rfl
    have hg7 : e6Gates[7]? = some (.mul 5 6) := rfl
    have hg8 : e6Gates[8]? = some (.add 7 4) := rfl
    simp [e6_r80, e6_r81, e6_r82, e6_r83, e6_r84, e6_r85, e6_r86, e6_r87, e6_r88,
      hg3, hg4, hg6, hg7, hg8, e6_vc5, e6_vc6, e6_vc7]
  have hF : frontierMul e6Gates 3 8 = [7] := by
    unfold frontierMul
    rw [show e6Gates.length = 9 from rfl, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    have hg3 : e6Gates[3]? = some (.var 3) := rfl
    have hg4 : e6Gates[4]? = some (.var 4) := rfl
    have hg6 : e6Gates[6]? = some (.mul 2 3) := rfl
    have hg7 : e6Gates[7]? = some (.mul 5 6) := rfl
    have hg8 : e6Gates[8]? = some (.add 7 4) := rfl
    simp [e6_r80, e6_r81, e6_r82, e6_r83, e6_r84, e6_r85, e6_r86, e6_r87, e6_r88,
      hg3, hg4, hg6, hg7, hg8, e6_vc6, e6_vc7]
  have hA : frontierAdd e6Gates 3 8 = [(8, .R)] := by
    unfold frontierAdd
    rw [show e6Gates.length = 9 from rfl, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    have hg3 : e6Gates[3]? = some (.var 3) := rfl
    have hg4 : e6Gates[4]? = some (.var 4) := rfl
    have hg6 : e6Gates[6]? = some (.mul 2 3) := rfl
    have hg7 : e6Gates[7]? = some (.mul 5 6) := rfl
    have hg8 : e6Gates[8]? = some (.add 7 4) := rfl
    simp [e6_r80, e6_r81, e6_r82, e6_r83, e6_r84, e6_r85, e6_r86, e6_r87, e6_r88,
      hg3, hg4, hg6, hg7, hg8, e6_vc4, e6_vc7, e6_vc8]
  have hRepA : frontierAdd e6RepGates 3 5 = [(4, .L), (4, .R), (5, .R)] := by
    unfold frontierAdd
    rw [show e6RepGates.length = 6 from rfl, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
    have hg1 : e6RepGates[1]? = some (.var 1) := rfl
    have hg2 : e6RepGates[2]? = some (.var 2) := rfl
    have hg3 : e6RepGates[3]? = some (.mul 0 1) := rfl
    have hg4 : e6RepGates[4]? = some (.add 3 2) := rfl
    have hg5 : e6RepGates[5]? = some (.add 4 2) := rfl
    simp [e6Rep_r50, e6Rep_r51, e6Rep_r52, e6Rep_r53, e6Rep_r54, e6Rep_r55,
      hg1, hg2, hg3, hg4, hg5, e6Rep_vc2, e6Rep_vc3, e6Rep_vc4, e6Rep_vc5]
  refine ⟨hM, ?_, ⟨hF, hA⟩, ⟨by simp [hRepA], hRepA⟩⟩
  intro heq
  rw [hM, hA] at heq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hp7L : portChild e6Gates 7 .L = 5 := by decide
  have hp7R : portChild e6Gates 7 .R = 6 := by decide
  have hp8R : portChild e6Gates 8 .R = 4 := by decide
  rw [hp7L, hp7R, hp8R] at heq
  have hwfE6 : ArithDAG.gatesValidFrom 0 e6Gates = true := by decide
  have hq87 : gateQuot e6Gates 8 7 = 1 := by
    rw [gateQuot_add e6Gates (l := 7) (r := 4) (by decide) rfl (by decide) (by decide),
        gateQuot_self e6Gates (by decide),
        gateQuot_eq_zero_of_not_reachable e6Gates hwfE6 (by decide)
          (rightmostReachable_var e6Gates (i := 4) (by decide) rfl),
        add_zero]
  have hq88 : gateQuot e6Gates 8 8 = 1 := gateQuot_self e6Gates (by decide)
  rw [hq87, hq88] at heq
  have h0 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 0) = 1 := by
    rw [wirePolyRec]; simp [e6Gates]
  have h1 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 1) = 1 := by
    rw [wirePolyRec]; simp [e6Gates]
  have h2 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 2) = 1 := by
    rw [wirePolyRec]; simp [e6Gates]
  have h3 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 3) = 1 := by
    rw [wirePolyRec]; simp [e6Gates]
  have h4 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 4) = 1 := by
    rw [wirePolyRec]; simp [e6Gates]
  have h5 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 5) = 1 := by
    rw [wirePolyRec_mul e6Gates (l := 0) (r := 1) rfl (by decide) (by decide), map_mul, h0, h1,
        mul_one]
  have h6 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 6) = 1 := by
    rw [wirePolyRec_mul e6Gates (l := 2) (r := 3) rfl (by decide) (by decide), map_mul, h2, h3,
        mul_one]
  have h7 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 7) = 1 := by
    rw [wirePolyRec_mul e6Gates (l := 5) (r := 6) rfl (by decide) (by decide), map_mul, h5, h6,
        mul_one]
  have h8 : MvPolynomial.eval (fun _ : Fin 5 => (1 : ℚ)) (wirePolyRec e6Gates 8) = 2 := by
    rw [wirePolyRec_add e6Gates (l := 7) (r := 4) rfl (by decide) (by decide), map_add, h7, h4]
    norm_num
  have hval := congrArg (MvPolynomial.eval fun _ : Fin 5 => (1 : ℚ)) heq
  simp only [map_add, map_mul, map_one, h4, h5, h6, h8] at hval
  norm_num at hval

end PNP.KOS19EdgeFrontierQuotientCore
