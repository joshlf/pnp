/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.VSBRFrontierDecomp

/-!
# VSBR (1983) Balanced Compilation Primitives & Linear Extraction

This module provides the degree-halving balanced homogeneous DAG IR (`BalancedHomogDAG F n`),
its binary `ArithDAG F n` lowering (`balancedHomogToArithDAG`), and computable constant and
degree-`1` wire/quotient coefficient extractors (`constWire`, `rVecWire`, `quot0Wire`, `quot1Wire`).

## Main Results

1. **`BalancedHomogDAG` & Binary `ArithDAG` Lowering (`Section 1`):**
   - `BalNode`, `BalancedHomogDAG`, `balWire_isHomogeneous`, `balWire_multDepth_le_ceilLog2`,
   - `emitBalancedProd`, `emitBalancedProd_spec`,
   - `balancedHomogToArithDAG`, `balancedHomogToArithDAG_spec`.
2. **Computable Constant & Linear Extraction (`Section 2`):**
   - `constWire`, `rVecWire`, `quot0Wire`, `quot1Wire`, and exact correspondence with
     `C.wirePoly` and `quotPoly C v w` at degree gap `≤ 1` with `O(s)` linear gate fan-in.
-/

namespace PNP.VSBRBalancedCompilation

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRFrontierDecomp

/-! ## Section 1: Balanced Homogeneous DAGs (`BalancedHomogDAG`) & Lowering to `ArithDAG` -/

/-- Node in a degree-halving balanced homogeneous DAG `BalancedHomogDAG F n`:
- `const c`: degree-`0` scalar `c`,
- `linear terms`: degree-`1` explicit sum `∑ (c, i) ∈ terms, c * X_i`,
- `sumProds deg terms`: degree-`deg` (`deg ≥ 2`) sum of scalar-weighted products of at most
  `7` prior wires each of syntactic degree at most `deg / 2`. -/
inductive BalNode (F : Type) (n : Nat) where
  | const (c : F)
  | linear (terms : List (F × Fin n))
  | sumProds (deg : Nat) (terms : List (F × List Nat))

namespace BalNode

/-- Syntactic homogeneous degree of a `BalNode`. -/
def deg {F : Type} {n : Nat} : BalNode F n → Nat
  | .const _       => 0
  | .linear _      => 1
  | .sumProds d _  => d

/-- Maximum summand fan-in of a single `BalNode`. -/
def fanin {F : Type} {n : Nat} : BalNode F n → Nat
  | .const _          => 1
  | .linear terms     => terms.length
  | .sumProds _ terms => terms.length

/-- Acyclicity, degree-halving (`≤ d / 2`), arity (`≤ 7`), and degree-sum validity check for a
`BalNode` given prior node degrees `degs`. -/
def valid {F : Type} {n : Nat} (degs : List Nat) : BalNode F n → Bool
  | .const _           => true
  | .linear _          => true
  | .sumProds d terms  =>
      decide (2 ≤ d) &&
      terms.all fun t =>
        decide (t.2.length ≤ 7) &&
        t.2.all (fun c => decide (c < degs.length) && decide (degs.getD c 0 ≤ d / 2)) &&
        decide ((t.2.map fun c => degs.getD c 0).sum = d)

/-- Formal polynomial `MvPolynomial (Fin n) F` denoted by a `BalNode` given prior wire
polynomials `vals`. -/
noncomputable def evalPolyStep {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) : BalNode F n → MvPolynomial (Fin n) F
  | .const c          => MvPolynomial.C c
  | .linear terms     => (terms.map fun (c, i) => MvPolynomial.C c * MvPolynomial.X i).sum
  | .sumProds _ terms =>
      (terms.map fun (c, cs) => MvPolynomial.C c * (cs.map fun w => vals.getD w 0).prod).sum

/-- `Π`-layer depth step of a `BalNode` given prior wire depths `depths`. -/
def multDepthStep {F : Type} {n : Nat} (depths : List Nat) : BalNode F n → Nat
  | .const _          => 0
  | .linear _         => 0
  | .sumProds _ terms =>
      1 + (terms.map fun t => (t.2.map fun c => depths.getD c 0).foldr max 0).foldr max 0

end BalNode

/-- Degree-halving balanced homogeneous arithmetic DAG over coefficient type `F` and `n`
variables. -/
structure BalancedHomogDAG (F : Type) (n : Nat) where
  nodes : List (BalNode F n)
  output : Nat

namespace BalancedHomogDAG

/-- Number of balanced nodes in `B`. -/
def size {F : Type} {n : Nat} (B : BalancedHomogDAG F n) : Nat :=
  B.nodes.length

/-- Sequential degree assignment of all nodes in `ns` starting from prefix `degs`. -/
def degWiresFrom {F : Type} {n : Nat} (degs : List Nat) (ns : List (BalNode F n)) : List Nat :=
  ns.foldl (fun ds g => ds ++ [g.deg]) degs

/-- Sequential syntactic degrees of all nodes in `ns`. -/
def degWires {F : Type} {n : Nat} (ns : List (BalNode F n)) : List Nat :=
  degWiresFrom [] ns

/-- Sequential validity check of `ns` starting from prefix degree list `degs`. -/
def nodesValidFrom {F : Type} {n : Nat} : List Nat → List (BalNode F n) → Bool
  | _, []      => true
  | degs, g :: ns => g.valid degs && nodesValidFrom (degs ++ [g.deg]) ns

/-- Well-formedness of a `BalancedHomogDAG`. -/
def WellFormed {F : Type} {n : Nat} (B : BalancedHomogDAG F n) : Bool :=
  nodesValidFrom [] B.nodes && decide (B.output < B.nodes.length)

/-- Syntactic degree of wire `u` in `B`. -/
def nodeDeg {F : Type} {n : Nat} (B : BalancedHomogDAG F n) (u : Nat) : Nat :=
  (degWires B.nodes).getD u 0

/-- Syntactic degree of `B.output`. -/
def degree {F : Type} {n : Nat} (B : BalancedHomogDAG F n) : Nat :=
  B.nodeDeg B.output

/-- Maximum summand fan-in across all nodes in `B`. -/
def faninBound {F : Type} {n : Nat} (B : BalancedHomogDAG F n) : Nat :=
  (B.nodes.map BalNode.fanin).foldr max 0

/-- Sequential `Π`-depth of all nodes in `ns`. -/
def multDepthWires {F : Type} {n : Nat} (ns : List (BalNode F n)) : List Nat :=
  ns.foldl (fun ds g => ds ++ [g.multDepthStep ds]) []

/-- `Π`-layer multiplicative depth of `B`. -/
def multDepth {F : Type} {n : Nat} (B : BalancedHomogDAG F n) : Nat :=
  (multDepthWires B.nodes).getD B.output 0

/-- Sequential formal polynomials computed by all nodes in `ns` starting from `vals`. -/
noncomputable def polyWiresFrom {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (ns : List (BalNode F n)) :
    List (MvPolynomial (Fin n) F) :=
  ns.foldl (fun vs g => vs ++ [g.evalPolyStep vs]) vals

/-- Sequential formal polynomials computed by all nodes in `ns`. -/
noncomputable def polyWires {F : Type} [CommSemiring F] {n : Nat} (ns : List (BalNode F n)) :
    List (MvPolynomial (Fin n) F) :=
  polyWiresFrom [] ns

/-- Formal polynomial denoted by wire `u` in `B`. -/
noncomputable def wirePoly {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (u : Nat) : MvPolynomial (Fin n) F :=
  (polyWires B.nodes).getD u 0

/-- Formal polynomial denoted by `B.output`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) : MvPolynomial (Fin n) F :=
  B.wirePoly B.output

private theorem foldl_snoc_prefix {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      ∃ ext : List β, xs.foldl (fun ds x => ds ++ [step ds x]) acc = acc ++ ext
  | [], _      => ⟨[], by simp⟩
  | x :: xs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix step xs (acc ++ [step acc x])
      exact ⟨step acc x :: ext, by simpa [List.foldl_cons, List.append_assoc] using hext⟩

private theorem foldl_snoc_len {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      (xs.foldl (fun ds x => ds ++ [step ds x]) acc).length = acc.length + xs.length
  | [], _      => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_snoc_len step xs (acc ++ [step acc x]), List.length_append, List.length_singleton]
      omega

/-- Length of `degWires ns` equals `ns.length`. -/
theorem degWires_length {F : Type} {n : Nat} (ns : List (BalNode F n)) :
    (degWires ns).length = ns.length := by
  simpa [degWires, degWiresFrom] using foldl_snoc_len (fun _ (g : BalNode F n) => g.deg) ns []

/-- Length of `multDepthWires ns` equals `ns.length`. -/
theorem multDepthWires_length {F : Type} {n : Nat} (ns : List (BalNode F n)) :
    (multDepthWires ns).length = ns.length := by
  simpa [multDepthWires] using foldl_snoc_len BalNode.multDepthStep ns []

/-- Length of `polyWires ns` equals `ns.length`. -/
theorem polyWires_length {F : Type} [CommSemiring F] {n : Nat} (ns : List (BalNode F n)) :
    (polyWires ns).length = ns.length := by
  simpa [polyWires, polyWiresFrom] using foldl_snoc_len BalNode.evalPolyStep ns []

/-- `degWires` agrees on prefixes `ns₁` of `ns₁ ++ ns₂`. -/
theorem degWires_getD_append_left {F : Type} {n : Nat} (ns₁ ns₂ : List (BalNode F n)) {u : Nat}
    (hu : u < ns₁.length) :
    (degWires (ns₁ ++ ns₂)).getD u 0 = (degWires ns₁).getD u 0 := by
  unfold degWires degWiresFrom
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix (fun _ (g : BalNode F n) => g.deg) ns₂
    (ns₁.foldl (fun ds g => ds ++ [g.deg]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left, ← List.getD_eq_getElem?_getD]
  rw [foldl_snoc_len (fun _ (g : BalNode F n) => g.deg) ns₁ []]
  simpa using hu

/-- `multDepthWires` agrees on prefixes `ns₁` of `ns₁ ++ ns₂`. -/
theorem multDepthWires_getD_append_left {F : Type} {n : Nat}
    (ns₁ ns₂ : List (BalNode F n)) {u : Nat} (hu : u < ns₁.length) :
    (multDepthWires (ns₁ ++ ns₂)).getD u 0 = (multDepthWires ns₁).getD u 0 := by
  unfold multDepthWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix BalNode.multDepthStep ns₂
    (ns₁.foldl (fun ds g => ds ++ [g.multDepthStep ds]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left, ← List.getD_eq_getElem?_getD]
  rw [foldl_snoc_len BalNode.multDepthStep ns₁ []]
  simpa using hu

/-- `polyWires` agrees on prefixes `ns₁` of `ns₁ ++ ns₂`. -/
theorem polyWires_getD_append_left {F : Type} [CommSemiring F] {n : Nat}
    (ns₁ ns₂ : List (BalNode F n)) {u : Nat} (hu : u < ns₁.length) :
    (polyWires (ns₁ ++ ns₂)).getD u 0 = (polyWires ns₁).getD u 0 := by
  unfold polyWires polyWiresFrom
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix BalNode.evalPolyStep ns₂
    (ns₁.foldl (fun ds g => ds ++ [g.evalPolyStep ds]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left, ← List.getD_eq_getElem?_getD]
  rw [foldl_snoc_len BalNode.evalPolyStep ns₁ []]
  simpa using hu

/-- `nodesValidFrom` splits over list concatenation. -/
theorem nodesValidFrom_append {F : Type} {n : Nat} :
    ∀ (ns₁ ns₂ : List (BalNode F n)) (degs : List Nat),
      nodesValidFrom degs (ns₁ ++ ns₂) =
        (nodesValidFrom degs ns₁ && nodesValidFrom (degWiresFrom degs ns₁) ns₂)
  | [], ns₂, degs => by simp [nodesValidFrom, degWiresFrom]
  | g :: ns₁, ns₂, degs => by
      simp only [List.cons_append, nodesValidFrom, Bool.and_assoc]
      rw [nodesValidFrom_append ns₁ ns₂ (degs ++ [g.deg])]
      rfl

private theorem node_at_take {F : Type} [CommSemiring F] {n : Nat}
    (ns : List (BalNode F n)) (hval : nodesValidFrom [] ns = true)
    (u : Nat) (hu : u < ns.length) :
    ns[u].valid (degWires (ns.take u)) = true ∧
    (degWires ns).getD u 0 = ns[u].deg ∧
    (polyWires ns).getD u 0 = ns[u].evalPolyStep (polyWires (ns.take u)) ∧
    (multDepthWires ns).getD u 0 = ns[u].multDepthStep (multDepthWires (ns.take u)) := by
  have hsp : ns = ns.take u ++ ns[u] :: ns.drop (u + 1) := by
    have h1 := List.take_append_drop u ns
    have h2 : ns.drop u = ns[u] :: ns.drop (u + 1) := List.drop_eq_getElem_cons hu
    rw [← h2]; exact h1.symm
  have hv := hval
  rw [hsp, nodesValidFrom_append, Bool.and_eq_true] at hv
  have hv2 := hv.2
  simp only [nodesValidFrom, Bool.and_eq_true] at hv2
  have hdg : degWiresFrom [] (ns.take u) = degWires (ns.take u) := rfl
  rw [hdg] at hv2
  have htk_len : (ns.take u).length = u := by simp [List.length_take]; omega
  have htake1 : ns.take (u + 1) = ns.take u ++ [ns[u]] := by
    have h1 : ns.take (u + 1) = ns.take u ++ (ns.drop u).take 1 := by
      rw [← List.take_append_drop u (ns.take (u + 1)), List.take_take, Nat.min_eq_left (by omega)]
      congr 1
      have hdrop : (ns.take (u + 1)).drop u = (ns.drop u).take 1 := by
        rw [List.drop_take]; congr 1; omega
      exact hdrop
    have h2 : (ns.drop u).take 1 = [ns[u]] := by
      rw [List.drop_eq_getElem_cons hu]; rfl
    rw [h1, h2]
  have hlt1 : u < (ns.take (u + 1)).length := by simp [List.length_take]; omega
  have htake_eq_left : ∀ {α : Type} (step : List α → BalNode F n → α) (acc : List α),
      (ns.take (u + 1)).foldl (fun ds g => ds ++ [step ds g]) acc =
      (ns.take u).foldl (fun ds g => ds ++ [step ds g]) acc ++
        [step ((ns.take u).foldl (fun ds g => ds ++ [step ds g]) acc) ns[u]] := by
    intro α step acc
    rw [htake1, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have htake_getD : ∀ {α : Type} [Inhabited α] (step : List α → BalNode F n → α),
      (ns.foldl (fun ds g => ds ++ [step ds g]) []).getD u default =
        step ((ns.take u).foldl (fun ds g => ds ++ [step ds g]) []) ns[u] := by
    intro α _ step
    have hsplit_u1 := List.take_append_drop (u + 1) ns
    conv_lhs => rw [← hsplit_u1, List.foldl_append]
    obtain ⟨ext, hext⟩ := foldl_snoc_prefix step (ns.drop (u + 1))
      ((ns.take (u + 1)).foldl (fun ds g => ds ++ [step ds g]) [])
    rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    · rw [htake_eq_left step []]
      have hlen : ((ns.take u).foldl (fun ds g => ds ++ [step ds g]) []).length = u := by
        rw [foldl_snoc_len, List.length_nil, Nat.zero_add, htk_len]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    · rw [foldl_snoc_len, List.length_nil, Nat.zero_add]
      exact hlt1
  refine ⟨hv2.1, ?_, ?_, ?_⟩
  · exact htake_getD (fun _ (g : BalNode F n) => g.deg)
  · exact htake_getD BalNode.evalPolyStep
  · exact htake_getD BalNode.multDepthStep

/-- Every wire `u < B.nodes.length` of a well-formed `BalancedHomogDAG F n` denotes a
homogeneous polynomial of syntactic degree `B.nodeDeg u`. -/
theorem balWire_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hval : nodesValidFrom [] B.nodes = true) :
    ∀ u < B.nodes.length, (B.wirePoly u).IsHomogeneous (B.nodeDeg u) := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      obtain ⟨hgu, hdeg, hpol, _⟩ := node_at_take B.nodes hval u hu
      change ((polyWires B.nodes).getD u 0).IsHomogeneous ((degWires B.nodes).getD u 0)
      rw [hpol, hdeg]
      cases hg : B.nodes[u] with
      | const c =>
          simp only [BalNode.evalPolyStep, BalNode.deg]
          exact MvPolynomial.isHomogeneous_C _ c
      | linear terms =>
          simp only [BalNode.evalPolyStep, BalNode.deg]
          clear hgu hdeg hpol hg
          induction terms with
          | nil => exact MvPolynomial.isHomogeneous_zero _ _ 1
          | cons p rest ih_t =>
              simp only [List.map_cons, List.sum_cons]
              have hp : (MvPolynomial.C p.1 * MvPolynomial.X p.2).IsHomogeneous (0 + 1) :=
                (MvPolynomial.isHomogeneous_C _ p.1).mul (MvPolynomial.isHomogeneous_X _ p.2)
              rw [Nat.zero_add] at hp
              exact hp.add ih_t
      | sumProds d terms =>
          rw [hg] at hgu
          simp only [BalNode.evalPolyStep, BalNode.deg]
          simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgu
          have hterms := hgu.2
          clear hgu hdeg hpol hg
          induction terms with
          | nil => exact MvPolynomial.isHomogeneous_zero _ _ d
          | cons t rest ih_t =>
              simp only [List.map_cons, List.sum_cons]
              have ht_mem := hterms t (by simp)
              have ht_all := ht_mem.1.2
              have ht_sum : (t.2.map fun c => (degWires (B.nodes.take u)).getD c 0).sum = d :=
                ht_mem.2
              have hprod : ((t.2.map fun w => (polyWires (B.nodes.take u)).getD w 0).prod).IsHomogeneous
                  (t.2.map fun c => (degWires (B.nodes.take u)).getD c 0).sum := by
                have hgen : ∀ (cs : List Nat),
                    (∀ c ∈ cs, c < (degWires (B.nodes.take u)).length ∧
                      (degWires (B.nodes.take u)).getD c 0 ≤ d / 2) →
                    ((cs.map fun w => (polyWires (B.nodes.take u)).getD w 0).prod).IsHomogeneous
                      (cs.map fun c => (degWires (B.nodes.take u)).getD c 0).sum := by
                  intro cs hcs
                  induction cs with
                  | nil =>
                      simp only [List.map_nil, List.prod_nil, List.sum_nil]
                      exact MvPolynomial.isHomogeneous_one (Fin n) F
                  | cons c cs' ih_c =>
                      simp only [List.map_cons, List.prod_cons, List.sum_cons]
                      have hc := hcs c (by simp)
                      have hcu : c < u := by
                        rw [degWires_length, List.length_take] at hc; omega
                      have htk_c : c < (B.nodes.take u).length := by rw [List.length_take]; omega
                      have hd_eq : (degWires (B.nodes.take u)).getD c 0 = B.nodeDeg c := by
                        have := degWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) htk_c
                        rw [List.take_append_drop] at this
                        exact this.symm
                      have hp_eq : (polyWires (B.nodes.take u)).getD c 0 = B.wirePoly c := by
                        have := polyWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) htk_c
                        rw [List.take_append_drop] at this
                        exact this.symm
                      rw [hp_eq, hd_eq]
                      exact (ih c hcu (lt_trans hcu hu)).mul
                        (ih_c fun c' hc' => hcs c' (by simp [hc']))
                exact hgen t.2 ht_all
              rw [ht_sum] at hprod
              have hterm_hom : (MvPolynomial.C t.1 *
                  (t.2.map fun w => (polyWires (B.nodes.take u)).getD w 0).prod).IsHomogeneous
                  (0 + d) := (MvPolynomial.isHomogeneous_C _ t.1).mul hprod
              rw [Nat.zero_add] at hterm_hom
              exact hterm_hom.add (ih_t fun t' ht' => hterms t' (by simp [ht']))

/-- Every wire `u < B.nodes.length` of a well-formed `BalancedHomogDAG F n` has `Π`-layer
multiplicative depth at most `ceilLog2 (B.nodeDeg u)`. -/
theorem balWire_multDepth_le_ceilLog2 {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hval : nodesValidFrom [] B.nodes = true) :
    ∀ u < B.nodes.length, (multDepthWires B.nodes).getD u 0 ≤ ceilLog2 (B.nodeDeg u) := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      obtain ⟨hgu, hdeg, _, hmdep⟩ := node_at_take B.nodes hval u hu
      rw [hmdep]
      change _ ≤ ceilLog2 ((degWires B.nodes).getD u 0)
      rw [hdeg]
      cases hg : B.nodes[u] with
      | const _ => simp [BalNode.multDepthStep]
      | linear _ => simp [BalNode.multDepthStep]
      | sumProds d terms =>
          rw [hg] at hgu
          simp only [BalNode.multDepthStep, BalNode.deg]
          simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgu
          have hd2 : 2 ≤ d := hgu.1
          have hterms := hgu.2
          have hmax_fold : ∀ (ts : List (F × List Nat)),
              (∀ t ∈ ts, ∀ c ∈ t.2,
                c < (degWires (B.nodes.take u)).length ∧
                (degWires (B.nodes.take u)).getD c 0 ≤ d / 2) →
              (ts.map fun t => (t.2.map fun c =>
                (multDepthWires (B.nodes.take u)).getD c 0).foldr max 0).foldr max 0 ≤
                ceilLog2 (d / 2) := by
            intro ts hts
            induction ts with
            | nil => simp
            | cons t rest ih_t =>
                simp only [List.map_cons, List.foldr_cons]
                refine max_le ?_ (ih_t fun t' ht' => hts t' (by simp [ht']))
                have ht_c := hts t (by simp)
                have hgen_c : ∀ (cs : List Nat),
                    (∀ c ∈ cs, c < (degWires (B.nodes.take u)).length ∧
                      (degWires (B.nodes.take u)).getD c 0 ≤ d / 2) →
                    (cs.map fun c => (multDepthWires (B.nodes.take u)).getD c 0).foldr max 0 ≤
                      ceilLog2 (d / 2) := by
                  intro cs hcs
                  induction cs with
                  | nil => simp
                  | cons c cs' ih_c =>
                      simp only [List.map_cons, List.foldr_cons]
                      refine max_le ?_ (ih_c fun c' hc' => hcs c' (by simp [hc']))
                      have hc := hcs c (by simp)
                      have hcu : c < u := by
                        rw [degWires_length, List.length_take] at hc; omega
                      have htk_c : c < (B.nodes.take u).length := by rw [List.length_take]; omega
                      have hm_eq : (multDepthWires (B.nodes.take u)).getD c 0 =
                          (multDepthWires B.nodes).getD c 0 := by
                        have := multDepthWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) htk_c
                        rw [List.take_append_drop] at this
                        exact this.symm
                      have hd_eq : (degWires (B.nodes.take u)).getD c 0 = B.nodeDeg c := by
                        have := degWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) htk_c
                        rw [List.take_append_drop] at this
                        exact this.symm
                      rw [hm_eq]
                      exact (ih c hcu (lt_trans hcu hu)).trans (ceilLog2_mono (hd_eq ▸ hc.2))
                exact hgen_c t.2 ht_c
          have hsub := hmax_fold terms (fun t ht c hc => (hterms t ht).1.2 c hc)
          have hlog : ceilLog2 (d / 2) + 1 ≤ ceilLog2 d :=
            (Nat.add_le_add_right (ceilLog2_mono (by omega : d / 2 ≤ (d + 1) / 2)) 1).trans
              (ceilLog2_half_add_one_le hd2)
          omega

end BalancedHomogDAG

open BalancedHomogDAG (degWires polyWires nodesValidFrom
  degWires_length polyWires_length degWires_getD_append_left polyWires_getD_append_left
  nodesValidFrom_append foldl_snoc_prefix foldl_snoc_len)

/-- Balanced binary product tree over a list of existing `ArithGate` wires `ws`, adding `1` gate
when empty and at most `ws.length - 1` gates otherwise, increasing multiplicative and binary depths
by at most `ceilLog2 ws.length`. -/
def emitBalancedProd {F : Type} [One F] {n : Nat} :
    List (ArithGate F n) → List Nat → List (ArithGate F n) × Nat
  | gs, [] => emitArithGate gs (.const 1)
  | gs, [w] => (gs, w)
  | gs, a :: b :: rest =>
      let ws := a :: b :: rest
      let mid := ws.length / 2
      let (gs₁, l) := emitBalancedProd gs (ws.take mid)
      let (gs₂, r) := emitBalancedProd gs₁ (ws.drop mid)
      emitArithGate gs₂ (.mul l r)
termination_by _ ws => ws.length
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

/-- Tight specification of `emitBalancedProd`: exact polynomial product, tight gate overhead,
and `ceilLog2 ws.length` multiplicative and binary depth overhead. -/
theorem emitBalancedProd_spec {F : Type} [CommSemiring F] {n : Nat}
    (ws : List Nat) (M B : Nat) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ w ∈ ws, w < gs.length ∧
        (multDepthWires gs).getD w 0 ≤ M ∧
        (binDepthWires gs).getD w 0 ≤ B) →
      ∃ ext : List (ArithGate F n),
        (emitBalancedProd gs ws).1 = gs ++ ext ∧
        ext.length ≤ (if ws.isEmpty then 1 else ws.length - 1) ∧
        (emitBalancedProd gs ws).2 < (emitBalancedProd gs ws).1.length ∧
        ArithDAG.gatesValidFrom 0 (emitBalancedProd gs ws).1 = true ∧
        (multDepthWires (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 ≤
          M + ceilLog2 ws.length ∧
        (binDepthWires (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 ≤
          B + ceilLog2 ws.length ∧
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 =
          (ws.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
            MvPolynomial.C MvPolynomial.X gs).getD w 0).prod := by
  suffices hgen : ∀ (len : Nat) (ws : List Nat), ws.length = len →
      ∀ (gs : List (ArithGate F n)),
        ArithDAG.gatesValidFrom 0 gs = true →
        (∀ w ∈ ws, w < gs.length ∧
          (multDepthWires gs).getD w 0 ≤ M ∧
          (binDepthWires gs).getD w 0 ≤ B) →
        ∃ ext : List (ArithGate F n),
          (emitBalancedProd gs ws).1 = gs ++ ext ∧
          ext.length ≤ (if ws.isEmpty then 1 else ws.length - 1) ∧
          (emitBalancedProd gs ws).2 < (emitBalancedProd gs ws).1.length ∧
          ArithDAG.gatesValidFrom 0 (emitBalancedProd gs ws).1 = true ∧
          (multDepthWires (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 ≤
            M + ceilLog2 ws.length ∧
          (binDepthWires (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 ≤
            B + ceilLog2 ws.length ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitBalancedProd gs ws).1).getD (emitBalancedProd gs ws).2 0 =
            (ws.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X gs).getD w 0).prod from
    hgen ws.length ws rfl
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro ws hlen gs hval hws
      cases ws with
      | nil =>
          have hs := emitArithGate_spec gs (.const (1 : F)) hval rfl
          simp only [emitBalancedProd]
          refine ⟨[ArithGate.const 1], hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_, ?_⟩
          · rw [hs.mdep_out]; simp [arithGateMultDepthStep]
          · rw [hs.bdep_out]; simp [arithGateBinDepthStep]
          · rw [hs.eval_out]; simp [ArithGate.evalStep]
      | cons a rest =>
          cases rest with
          | nil =>
              have ha := hws a (by simp)
              simp only [emitBalancedProd]
              refine ⟨[], (List.append_nil gs).symm, by simp, ha.1, hval, by omega, by omega, by simp⟩
          | cons b rest' =>
              set ws := a :: b :: rest'
              set mid := ws.length / 2
              have h2 : 2 ≤ ws.length := by simp [ws]
              have hmid1 : (ws.take mid).length < len := by
                simp only [List.length_take, ← hlen]; omega
              have hmid2 : (ws.drop mid).length < len := by
                simp only [List.length_drop, ← hlen]; omega
              have hws1 : ∀ w ∈ ws.take mid, w < gs.length ∧
                  (multDepthWires gs).getD w 0 ≤ M ∧ (binDepthWires gs).getD w 0 ≤ B :=
                fun w hw => hws w (List.mem_of_mem_take hw)
              obtain ⟨ext1, heq1, hex1, hout1, hval1, hm1, hb1, hev1⟩ :=
                ih (ws.take mid).length hmid1 (ws.take mid) rfl gs hval hws1
              set gs1 := (emitBalancedProd gs (ws.take mid)).1
              set l := (emitBalancedProd gs (ws.take mid)).2
              have hws2 : ∀ w ∈ ws.drop mid, w < gs1.length ∧
                  (multDepthWires gs1).getD w 0 ≤ M ∧ (binDepthWires gs1).getD w 0 ≤ B := by
                intro w hw
                have hw0 := hws w (List.mem_of_mem_drop hw)
                refine ⟨by rw [heq1, List.length_append]; omega, ?_, ?_⟩
                · rw [heq1, multDepthWires_getD_append_left gs ext1 hw0.1]; exact hw0.2.1
                · rw [heq1, binDepthWires_getD_append_left gs ext1 hw0.1]; exact hw0.2.2
              obtain ⟨ext2, heq2, hex2, hout2, hval2, hm2, hb2, hev2⟩ :=
                ih (ws.drop mid).length hmid2 (ws.drop mid) rfl gs1 hval1 hws2
              set gs2 := (emitBalancedProd gs1 (ws.drop mid)).1
              set r := (emitBalancedProd gs1 (ws.drop mid)).2
              have hl_lt : l < gs2.length := by rw [heq2, List.length_append]; omega
              have hgmul : (ArithGate.mul l r : ArithGate F n).valid gs2.length = true := by
                simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hl_lt, hout2⟩
              have hsm := emitArithGate_spec gs2 (.mul l r) hval2 hgmul
              have hunf : emitBalancedProd gs ws = emitArithGate gs2 (.mul l r) := by
                conv_lhs => unfold emitBalancedProd
              rw [hunf]
              have hex_eq : (emitArithGate gs2 (.mul l r)).1 = gs ++ (ext1 ++ ext2 ++ [.mul l r]) := by
                rw [hsm.eq_snoc, heq2, heq1]; simp only [List.append_assoc]
              have hm_l2 : (multDepthWires gs2).getD l 0 ≤ M + ceilLog2 (ws.take mid).length := by
                rw [heq2, multDepthWires_getD_append_left gs1 ext2 hout1]; exact hm1
              have hb_l2 : (binDepthWires gs2).getD l 0 ≤ B + ceilLog2 (ws.take mid).length := by
                rw [heq2, binDepthWires_getD_append_left gs1 ext2 hout1]; exact hb1
              have hlog_l : ceilLog2 (ws.take mid).length + 1 ≤ ceilLog2 ws.length := by
                have htl : (ws.take mid).length = ws.length / 2 := by
                  simp only [List.length_take]; omega
                rw [htl]
                exact (Nat.add_le_add_right
                  (ceilLog2_mono (by omega : ws.length / 2 ≤ (ws.length + 1) / 2)) 1).trans
                  (ceilLog2_half_add_one_le h2)
              have hlog_r : ceilLog2 (ws.drop mid).length + 1 ≤ ceilLog2 ws.length := by
                have hdl : (ws.drop mid).length = ws.length - ws.length / 2 := by
                  simp [List.length_drop, mid]
                have hdl_le : (ws.drop mid).length ≤ (ws.length + 1) / 2 := by omega
                have hceil_half : ceilLog2 ((ws.length + 1) / 2) + 1 ≤ ceilLog2 ws.length := by
                  have hle : ws.length ≤ 2 ^ ceilLog2 ws.length := le_pow_ceilLog2 ws.length
                  rcases hk_eq : ceilLog2 ws.length with _ | k
                  · rw [hk_eq, Nat.pow_zero] at hle; omega
                  · refine Nat.succ_le_succ (ceilLog2_le_of_le_pow ?_)
                    rw [hk_eq, Nat.pow_succ] at hle; omega
                exact (Nat.add_le_add_right (ceilLog2_mono hdl_le) 1).trans hceil_half
              refine ⟨ext1 ++ ext2 ++ [.mul l r], hex_eq, ?_, hsm.out_lt, hsm.valid, ?_, ?_, ?_⟩
              · have hne1 : (ws.take mid).isEmpty = false := by
                  by_contra h
                  simp only [Bool.not_eq_false, List.isEmpty_iff] at h
                  have := congr_arg List.length h
                  simp only [List.length_take, List.length_nil] at this; omega
                have hne2 : (ws.drop mid).isEmpty = false := by
                  by_contra h
                  simp only [Bool.not_eq_false, List.isEmpty_iff] at h
                  have := congr_arg List.length h
                  simp only [List.length_drop, List.length_nil] at this; omega
                have hne0 : ws.isEmpty = false := by simp [ws]
                simp only [hne1, hne2, hne0, Bool.false_eq_true, ↓reduceIte, List.length_take,
                  List.length_drop] at hex1 hex2 ⊢
                simp only [List.length_append, List.length_singleton]
                omega
              · rw [hsm.mdep_out]; simp only [arithGateMultDepthStep]
                have h_le1 := hm_l2
                have h_le2 := hm2
                omega
              · rw [hsm.bdep_out]; simp only [arithGateBinDepthStep]
                have h_le1 := hb_l2
                have h_le2 := hb2
                omega
              · rw [hsm.eval_out]; simp only [ArithGate.evalStep]
                have hev_l2 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                    MvPolynomial.C MvPolynomial.X gs2).getD l 0 =
                    ((ws.take mid).map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                      MvPolynomial.C MvPolynomial.X gs).getD w 0).prod := by
                  rw [heq2, evalWires_getD_append_left _ _ _ _ hout1, hev1]
                have hev_r2 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                    MvPolynomial.C MvPolynomial.X gs2).getD r 0 =
                    ((ws.drop mid).map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                      MvPolynomial.C MvPolynomial.X gs).getD w 0).prod := by
                  rw [hev2]
                  congr 1
                  refine List.map_congr_left fun w hw => ?_
                  have hw0 := (hws w (List.mem_of_mem_drop hw)).1
                  rw [heq1, evalWires_getD_append_left _ _ _ _ hw0]
                rw [hev_l2, hev_r2, ← List.prod_append, ← List.map_append, List.take_append_drop]

private def emitLinearTerms {F : Type} {n : Nat} :
    List (ArithGate F n) → List (F × Fin n) → List (ArithGate F n) × List Nat
  | gs, [] => (gs, [])
  | gs, (c, i) :: rest =>
      let (gs1, cw) := emitArithGate gs (.const c)
      let (gs2, xw) := emitArithGate gs1 (.var i)
      let (gs3, mw) := emitArithGate gs2 (.mul cw xw)
      let (gs4, ws) := emitLinearTerms gs3 rest
      (gs4, mw :: ws)

private theorem emitLinearTerms_spec {F : Type} [CommSemiring F] {n : Nat}
    (terms : List (F × Fin n)) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      ∃ ext : List (ArithGate F n),
        (emitLinearTerms gs terms).1 = gs ++ ext ∧
        ext.length = 3 * terms.length ∧
        (emitLinearTerms gs terms).2.length = terms.length ∧
        ArithDAG.gatesValidFrom 0 (emitLinearTerms gs terms).1 = true ∧
        (∀ w ∈ (emitLinearTerms gs terms).2,
          w < (emitLinearTerms gs terms).1.length ∧
          (multDepthWires (emitLinearTerms gs terms).1).getD w 0 = 1 ∧
          (binDepthWires (emitLinearTerms gs terms).1).getD w 0 = 1) ∧
        ((emitLinearTerms gs terms).2.map fun w =>
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitLinearTerms gs terms).1).getD w 0) =
          terms.map fun (c, i) => MvPolynomial.C c * MvPolynomial.X i := by
  induction terms with
  | nil =>
      intro gs hval
      exact ⟨[], by simp [emitLinearTerms], rfl, rfl, hval, by simp [emitLinearTerms], rfl⟩
  | cons p rest ih =>
      intro gs hval
      rcases p with ⟨c, i⟩
      have s1 := emitArithGate_spec gs (.const c) hval rfl
      set gs1 := (emitArithGate gs (.const c)).1
      set cw := (emitArithGate gs (.const c)).2
      have s2 := emitArithGate_spec gs1 (.var i) s1.valid rfl
      set gs2 := (emitArithGate gs1 (.var i)).1
      set xw := (emitArithGate gs1 (.var i)).2
      have hcw2 : cw < gs2.length := by rw [s2.len_eq]; exact Nat.lt_succ_of_lt s1.out_lt
      have hgm : (ArithGate.mul cw xw : ArithGate F n).valid gs2.length = true := by
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hcw2, s2.out_lt⟩
      have s3 := emitArithGate_spec gs2 (.mul cw xw) s2.valid hgm
      set gs3 := (emitArithGate gs2 (.mul cw xw)).1
      set mw := (emitArithGate gs2 (.mul cw xw)).2
      obtain ⟨ext4, heq4, hlen4, hwlen4, hval4, hmem4, hmap4⟩ := ih gs3 s3.valid
      have hmw3 : mw < gs3.length := s3.out_lt
      have hmdep3 : (multDepthWires gs3).getD mw 0 = 1 := by
        rw [s3.mdep_out]; simp only [arithGateMultDepthStep]
        have h1 : (multDepthWires gs2).getD cw 0 = 0 := by
          rw [s2.mdep_old _ s1.out_lt, s1.mdep_out]; rfl
        have h2 : (multDepthWires gs2).getD xw 0 = 0 := by
          rw [s2.mdep_out]; rfl
        rw [h1, h2]; rfl
      have hbdep3 : (binDepthWires gs3).getD mw 0 = 1 := by
        rw [s3.bdep_out]; simp only [arithGateBinDepthStep]
        have h1 : (binDepthWires gs2).getD cw 0 = 0 := by
          rw [s2.bdep_old _ s1.out_lt, s1.bdep_out]; rfl
        have h2 : (binDepthWires gs2).getD xw 0 = 0 := by
          rw [s2.bdep_out]; rfl
        rw [h1, h2]; rfl
      have h1_cw : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          gs1).getD cw 0 = MvPolynomial.C c := by
        dsimp only [gs1, cw]; rw [s1.eval_out]; rfl
      have hev3 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          gs3).getD mw 0 = MvPolynomial.C c * MvPolynomial.X i := by
        have hm := s3.eval_out MvPolynomial.C MvPolynomial.X
        have hgs3' : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            gs3).getD mw 0 =
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs2).getD cw 0 *
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs2).getD xw 0 := by
          change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs2 (.mul cw xw)).1).getD (emitArithGate gs2 (.mul cw xw)).2 0 = _
          rw [hm]; rfl
        have h1 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            gs2).getD cw 0 = MvPolynomial.C c := by
          change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs1 (.var i)).1).getD cw 0 = _
          rw [s2.eval_old _ _ _ s1.out_lt]; exact h1_cw
        have h2 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            gs2).getD xw 0 = MvPolynomial.X i := by
          change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs1 (.var i)).1).getD (emitArithGate gs1 (.var i)).2 0 = _
          rw [s2.eval_out]; rfl
        rw [hgs3', h1, h2]
      have hgs3_eq : gs3 = gs ++ [ArithGate.const c, ArithGate.var i, ArithGate.mul cw xw] := by
        rw [show gs3 = gs2 ++ [.mul cw xw] from s3.eq_snoc,
          show gs2 = gs1 ++ [.var i] from s2.eq_snoc,
          show gs1 = gs ++ [.const c] from s1.eq_snoc]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hgs3_len : gs3.length = gs.length + 3 := by
        rw [hgs3_eq, List.length_append]; rfl
      refine ⟨[ArithGate.const c, ArithGate.var i, ArithGate.mul cw xw] ++ ext4, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (emitLinearTerms gs3 rest).1 = _
        rw [heq4, hgs3_eq, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · change ((emitLinearTerms gs3 rest).2).length + 1 = rest.length + 1
        rw [hwlen4]
      · change ArithDAG.gatesValidFrom 0 (emitLinearTerms gs3 rest).1 = true
        exact hval4
      · intro w hw
        change w ∈ mw :: (emitLinearTerms gs3 rest).2 at hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · refine ⟨?_, ?_, ?_⟩
          · change mw < (emitLinearTerms gs3 rest).1.length
            rw [heq4, List.length_append]; omega
          · change (multDepthWires (emitLinearTerms gs3 rest).1).getD mw 0 = 1
            rw [heq4, multDepthWires_getD_append_left gs3 ext4 hmw3]
            exact hmdep3
          · change (binDepthWires (emitLinearTerms gs3 rest).1).getD mw 0 = 1
            rw [heq4, binDepthWires_getD_append_left gs3 ext4 hmw3]
            exact hbdep3
        · exact hmem4 w hw
      · change (mw :: (emitLinearTerms gs3 rest).2).map
            (fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              (emitLinearTerms gs3 rest).1).getD w 0) = _
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨by rw [heq4, evalWires_getD_append_left _ _ _ _ hmw3, hev3], hmap4⟩

private def emitProdTerms {F : Type} [One F] {n : Nat} (wmap : List Nat) :
    List (ArithGate F n) → List (F × List Nat) → List (ArithGate F n) × List Nat
  | gs, [] => (gs, [])
  | gs, (c, cs) :: rest =>
      let (gs1, cw) := emitArithGate gs (.const c)
      let (gs2, pw) := emitBalancedProd gs1 (cw :: cs.map fun u => wmap.getD u 0)
      let (gs3, ws) := emitProdTerms wmap gs2 rest
      (gs3, pw :: ws)

private theorem emitProdTerms_spec {F : Type} [CommSemiring F] {n : Nat}
    (wmap : List Nat) (vals : List (MvPolynomial (Fin n) F)) (M B : Nat)
    (terms : List (F × List Nat)) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ t ∈ terms, t.2.length ≤ 7 ∧
        ∀ u ∈ t.2,
          wmap.getD u 0 < gs.length ∧
          (multDepthWires gs).getD (wmap.getD u 0) 0 ≤ M ∧
          (binDepthWires gs).getD (wmap.getD u 0) 0 ≤ B ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            gs).getD (wmap.getD u 0) 0 = vals.getD u 0) →
      ∃ ext : List (ArithGate F n),
        (emitProdTerms wmap gs terms).1 = gs ++ ext ∧
        ext.length ≤ 8 * terms.length ∧
        (emitProdTerms wmap gs terms).2.length = terms.length ∧
        ArithDAG.gatesValidFrom 0 (emitProdTerms wmap gs terms).1 = true ∧
        (∀ w ∈ (emitProdTerms wmap gs terms).2,
          w < (emitProdTerms wmap gs terms).1.length ∧
          (multDepthWires (emitProdTerms wmap gs terms).1).getD w 0 ≤ M + 3 ∧
          (binDepthWires (emitProdTerms wmap gs terms).1).getD w 0 ≤ B + 3) ∧
        ((emitProdTerms wmap gs terms).2.map fun w =>
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitProdTerms wmap gs terms).1).getD w 0) =
          terms.map fun (c, cs) => MvPolynomial.C c * (cs.map fun u => vals.getD u 0).prod := by
  induction terms with
  | nil =>
      intro gs hval _
      exact ⟨[], by simp [emitProdTerms], by simp, rfl, hval, by simp [emitProdTerms], rfl⟩
  | cons t rest ih =>
      intro gs hval hts
      rcases t with ⟨c, cs⟩
      have ht := hts (c, cs) (by simp)
      have s1 := emitArithGate_spec gs (.const c) hval rfl
      set gs1 := (emitArithGate gs (.const c)).1
      set cw := (emitArithGate gs (.const c)).2
      have hs1_len : gs1.length = gs.length + 1 := s1.len_eq
      have hs1_eq : gs1 = gs ++ [ArithGate.const c] := s1.eq_snoc
      have hcs_len : cs.length ≤ 7 := ht.1
      set argWires := cw :: cs.map fun u => wmap.getD u 0
      have harg_len : argWires.length ≤ 8 := by
        simp only [argWires, List.length_cons, List.length_map]; omega
      have harg_log : ceilLog2 argWires.length ≤ 3 :=
        ceilLog2_le_of_le_pow (by omega : argWires.length ≤ 2 ^ 3)
      have harg_mem : ∀ w ∈ argWires, w < gs1.length ∧
          (multDepthWires gs1).getD w 0 ≤ M ∧ (binDepthWires gs1).getD w 0 ≤ B := by
        intro w hw
        simp only [argWires, List.mem_cons, List.mem_map] at hw
        rcases hw with rfl | ⟨u, hu, rfl⟩
        · refine ⟨s1.out_lt, ?_, ?_⟩
          · change (multDepthWires (emitArithGate gs (.const c)).1).getD
                (emitArithGate gs (.const c)).2 0 ≤ M
            rw [s1.mdep_out]; simp [arithGateMultDepthStep]
          · change (binDepthWires (emitArithGate gs (.const c)).1).getD
                (emitArithGate gs (.const c)).2 0 ≤ B
            rw [s1.bdep_out]; simp [arithGateBinDepthStep]
        · have hu_ok := ht.2 u hu
          refine ⟨by omega, ?_, ?_⟩
          · change (multDepthWires (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 ≤ M
            rw [s1.mdep_old _ hu_ok.1]; exact hu_ok.2.1
          · change (binDepthWires (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 ≤ B
            rw [s1.bdep_old _ hu_ok.1]; exact hu_ok.2.2.1
      obtain ⟨ext2, heq2, hex2, hout2, hval2, hm2, hb2, hev2⟩ :=
        emitBalancedProd_spec argWires M B gs1 s1.valid harg_mem
      set gs2 := (emitBalancedProd gs1 argWires).1
      set pw := (emitBalancedProd gs1 argWires).2
      have hgs2_eq : gs2 = gs1 ++ ext2 := heq2
      have hgs2_len : gs2.length = gs1.length + ext2.length := by rw [hgs2_eq, List.length_append]
      have hrest : ∀ t' ∈ rest, t'.2.length ≤ 7 ∧
          ∀ u ∈ t'.2,
            wmap.getD u 0 < gs2.length ∧
            (multDepthWires gs2).getD (wmap.getD u 0) 0 ≤ M ∧
            (binDepthWires gs2).getD (wmap.getD u 0) 0 ≤ B ∧
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              gs2).getD (wmap.getD u 0) 0 = vals.getD u 0 := by
        intro t' ht'
        have ht'_0 := hts t' (by simp [ht'])
        refine ⟨ht'_0.1, fun u hu => ?_⟩
        have hu_0 := ht'_0.2 u hu
        have hu_gs1 : wmap.getD u 0 < gs1.length := by omega
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hgs2_eq, multDepthWires_getD_append_left gs1 ext2 hu_gs1]
          change (multDepthWires (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 ≤ M
          rw [s1.mdep_old _ hu_0.1]; exact hu_0.2.1
        · rw [hgs2_eq, binDepthWires_getD_append_left gs1 ext2 hu_gs1]
          change (binDepthWires (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 ≤ B
          rw [s1.bdep_old _ hu_0.1]; exact hu_0.2.2.1
        · rw [hgs2_eq, evalWires_getD_append_left _ _ _ _ hu_gs1]
          change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 = vals.getD u 0
          rw [s1.eval_old _ _ _ hu_0.1]; exact hu_0.2.2.2
      obtain ⟨ext3, heq3, hex3, hwlen3, hval3, hmem3, hmap3⟩ := ih gs2 hval2 hrest
      have hex_eq : (emitProdTerms wmap gs ((c, cs) :: rest)).1 =
          gs ++ ([ArithGate.const c] ++ ext2 ++ ext3) := by
        change (emitProdTerms wmap gs2 rest).1 = _
        rw [heq3, hgs2_eq, hs1_eq]; simp only [List.append_assoc]
      have hev_pw2 : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          gs2).getD pw 0 = MvPolynomial.C c * (cs.map fun u => vals.getD u 0).prod := by
        change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (emitBalancedProd gs1 argWires).1).getD (emitBalancedProd gs1 argWires).2 0 = _
        rw [hev2]
        simp only [argWires, List.map_cons, List.prod_cons, List.map_map]
        congr 1
        · change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs (.const c)).1).getD (emitArithGate gs (.const c)).2 0 = _
          rw [s1.eval_out]; rfl
        · congr 1
          refine List.map_congr_left fun u hu => ?_
          change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitArithGate gs (.const c)).1).getD (wmap.getD u 0) 0 = _
          exact (s1.eval_old _ _ _ (ht.2 u hu).1).trans (ht.2 u hu).2.2.2
      refine ⟨[ArithGate.const c] ++ ext2 ++ ext3, hex_eq, ?_, ?_, ?_, ?_, ?_⟩
      · have hne : argWires.isEmpty = false := by simp [argWires]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hex2
        have hext2 : ext2.length ≤ 7 := by omega
        simp only [List.length_append, List.length_cons, List.length_nil,
          Nat.mul_add, Nat.mul_one]
        omega
      · change ((emitProdTerms wmap gs2 rest).2).length + 1 = rest.length + 1
        rw [hwlen3]
      · change ArithDAG.gatesValidFrom 0 (emitProdTerms wmap gs2 rest).1 = true
        exact hval3
      · intro w hw
        change w ∈ pw :: (emitProdTerms wmap gs2 rest).2 at hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · refine ⟨?_, ?_, ?_⟩
          · change pw < (emitProdTerms wmap gs2 rest).1.length
            rw [heq3, List.length_append]; omega
          · change (multDepthWires (emitProdTerms wmap gs2 rest).1).getD pw 0 ≤ M + 3
            rw [heq3, multDepthWires_getD_append_left gs2 ext3 hout2]; omega
          · change (binDepthWires (emitProdTerms wmap gs2 rest).1).getD pw 0 ≤ B + 3
            rw [heq3, binDepthWires_getD_append_left gs2 ext3 hout2]; omega
        · exact hmem3 w hw
      · change (pw :: (emitProdTerms wmap gs2 rest).2).map
            (fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              (emitProdTerms wmap gs2 rest).1).getD w 0) = _
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨by rw [heq3, evalWires_getD_append_left _ _ _ _ hout2, hev_pw2], hmap3⟩

private def compileBalNodesLoop {F : Type} [CommSemiring F] {n : Nat} :
    List (BalNode F n) → List Nat → List (ArithGate F n) → List Nat × List (ArithGate F n)
  | [], wmap, gs => (wmap, gs)
  | b :: rest, wmap, gs =>
      let (gs', w') := match b with
        | .const c => emitArithGate gs (.const c)
        | .linear terms =>
            let (gs1, ws) := emitLinearTerms gs terms
            emitBalancedSum gs1 ws
        | .sumProds _ terms =>
            let (gs1, ws) := emitProdTerms wmap gs terms
            emitBalancedSum gs1 ws
      compileBalNodesLoop rest (wmap ++ [w']) gs'

/-- Lower a `BalancedHomogDAG F n` to an equivalent binary `ArithDAG F n`. -/
def balancedHomogToArithDAG {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) : ArithDAG F n :=
  let (wmap, gs) := compileBalNodesLoop B.nodes [] []
  { gates := gs, output := wmap.getD B.output 0 }

private theorem compileBalNodesLoop_spec {F : Type} [CommSemiring F] {n : Nat} (F_max : Nat) :
    ∀ (ns : List (BalNode F n)) (pref : List (BalNode F n))
      (wmap : List Nat) (gs : List (ArithGate F n)),
      nodesValidFrom (degWires pref) ns = true →
      nodesValidFrom [] pref = true →
      wmap.length = pref.length →
      (ns.map BalNode.fanin).foldr max 0 ≤ F_max →
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ u < pref.length,
        wmap.getD u 0 < gs.length ∧
        (multDepthWires gs).getD (wmap.getD u 0) 0 ≤ 3 * ceilLog2 ((degWires pref).getD u 0) + 1 ∧
        (binDepthWires gs).getD (wmap.getD u 0) 0 ≤
          (3 + ceilLog2 (F_max + 1)) * ceilLog2 ((degWires pref).getD u 0) +
            ceilLog2 (F_max + 1) + 1 ∧
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          gs).getD (wmap.getD u 0) 0 = (polyWires pref).getD u 0) →
      ∃ (wext : List Nat) (gext : List (ArithGate F n)),
        (compileBalNodesLoop ns wmap gs).1 = wmap ++ wext ∧
        wext.length = ns.length ∧
        (compileBalNodesLoop ns wmap gs).2 = gs ++ gext ∧
        gext.length ≤ ns.length * (9 * F_max + 9) ∧
        ArithDAG.gatesValidFrom 0 (compileBalNodesLoop ns wmap gs).2 = true ∧
        ∀ u < (pref ++ ns).length,
          (compileBalNodesLoop ns wmap gs).1.getD u 0 <
            (compileBalNodesLoop ns wmap gs).2.length ∧
          (multDepthWires (compileBalNodesLoop ns wmap gs).2).getD
            ((compileBalNodesLoop ns wmap gs).1.getD u 0) 0 ≤
            3 * ceilLog2 ((degWires (pref ++ ns)).getD u 0) + 1 ∧
          (binDepthWires (compileBalNodesLoop ns wmap gs).2).getD
            ((compileBalNodesLoop ns wmap gs).1.getD u 0) 0 ≤
            (3 + ceilLog2 (F_max + 1)) * ceilLog2 ((degWires (pref ++ ns)).getD u 0) +
              ceilLog2 (F_max + 1) + 1 ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (compileBalNodesLoop ns wmap gs).2).getD
            ((compileBalNodesLoop ns wmap gs).1.getD u 0) 0 =
            (polyWires (pref ++ ns)).getD u 0
  | [], pref, wmap, gs, _, _, hwlen, _, hval, hinv => by
      refine ⟨[], [], by simp [compileBalNodesLoop], rfl, by simp [compileBalNodesLoop], by simp,
        hval, ?_⟩
      intro u hu
      simp only [List.append_nil] at hu ⊢
      exact hinv u hu
  | b :: rest, pref, wmap, gs, hns_val, hpref_val, hwlen, hmax, hval, hinv => by
      simp only [nodesValidFrom, Bool.and_eq_true] at hns_val
      simp only [List.map_cons, List.foldr_cons] at hmax
      have hb_val : b.valid (degWires pref) = true := hns_val.1
      have hbf_le : b.fanin ≤ F_max := le_trans (le_max_left _ _) hmax
      have hrest_max : (rest.map BalNode.fanin).foldr max 0 ≤ F_max :=
        le_trans (le_max_right _ _) hmax
      have hdeg_snoc : degWires (pref ++ [b]) = degWires pref ++ [b.deg] := by
        unfold degWires BalancedHomogDAG.degWiresFrom
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpol_snoc : polyWires (pref ++ [b]) =
          polyWires pref ++ [b.evalPolyStep (polyWires pref)] := by
        unfold polyWires BalancedHomogDAG.polyWiresFrom
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep : ∃ (gext1 : List (ArithGate F n)),
          let res := match b with
            | .const c => emitArithGate gs (.const c)
            | .linear terms =>
                let (gs1, ws) := emitLinearTerms gs terms
                emitBalancedSum gs1 ws
            | .sumProds _ terms =>
                let (gs1, ws) := emitProdTerms wmap gs terms
                emitBalancedSum gs1 ws
          res.1 = gs ++ gext1 ∧
          gext1.length ≤ 9 * F_max + 9 ∧
          res.2 < res.1.length ∧
          ArithDAG.gatesValidFrom 0 res.1 = true ∧
          (multDepthWires res.1).getD res.2 0 ≤ 3 * ceilLog2 b.deg + 1 ∧
          (binDepthWires res.1).getD res.2 0 ≤
            (3 + ceilLog2 (F_max + 1)) * ceilLog2 b.deg + ceilLog2 (F_max + 1) + 1 ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            res.1).getD res.2 0 = b.evalPolyStep (polyWires pref) := by
        cases hb_eq : b with
        | const c =>
            have hs := emitArithGate_spec gs (.const c) hval rfl
            refine ⟨[.const c], hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_, ?_⟩
            · rw [hs.mdep_out]; simp [arithGateMultDepthStep]
            · rw [hs.bdep_out]; simp [arithGateBinDepthStep]
            · rw [hs.eval_out]; simp [ArithGate.evalStep, BalNode.evalPolyStep]
        | linear terms =>
            rw [hb_eq] at hbf_le
            simp only [BalNode.fanin] at hbf_le
            obtain ⟨ext1, heq1, hlen1, hwlen1, hval1, hmem1, hmap1⟩ := emitLinearTerms_spec terms gs hval
            set gs1 := (emitLinearTerms gs terms).1
            set ws := (emitLinearTerms gs terms).2
            obtain ⟨ext2, heq2, hlen2, hout2, hval2, hm2, hb2, hev2⟩ :=
              emitBalancedSum_spec ws 1 1 gs1 hval1
                (fun w hw => ⟨(hmem1 w hw).1, le_of_eq (hmem1 w hw).2.1, le_of_eq (hmem1 w hw).2.2⟩)
            refine ⟨ext1 ++ ext2, by rw [heq2, heq1, List.append_assoc], ?_, hout2, hval2, hm2, ?_, ?_⟩
            · rw [List.length_append, hlen1]
              have hne : (if ws.isEmpty then 1 else ws.length - 1) ≤ terms.length + 1 := by
                split_ifs <;> omega
              omega
            · have hceil : ceilLog2 ws.length ≤ ceilLog2 (F_max + 1) := by
                rw [hwlen1]; exact ceilLog2_mono (by omega)
              have hc1 : ceilLog2 1 = 0 := rfl
              simp only [BalNode.deg]
              rw [hc1, Nat.mul_zero, Nat.zero_add]
              exact hb2.trans (by omega)
            · rw [hev2, hmap1]; rfl
        | sumProds d terms =>
            rw [hb_eq] at hbf_le hb_val
            simp only [BalNode.fanin] at hbf_le
            simp only [BalNode.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb_val
            have hd2 : 2 ≤ d := hb_val.1
            have hterms := hb_val.2
            set M_c := 3 * ceilLog2 (d / 2) + 1
            set B_c := (3 + ceilLog2 (F_max + 1)) * ceilLog2 (d / 2) + ceilLog2 (F_max + 1) + 1
            have hpt : ∀ t ∈ terms, t.2.length ≤ 7 ∧
                ∀ u ∈ t.2,
                  wmap.getD u 0 < gs.length ∧
                  (multDepthWires gs).getD (wmap.getD u 0) 0 ≤ M_c ∧
                  (binDepthWires gs).getD (wmap.getD u 0) 0 ≤ B_c ∧
                  (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    gs).getD (wmap.getD u 0) 0 = (polyWires pref).getD u 0 := by
              intro t ht
              refine ⟨(hterms t ht).1.1, fun u hu => ?_⟩
              have huc := (hterms t ht).1.2 u hu
              have hu_pref : u < pref.length := by rw [degWires_length] at huc; exact huc.1
              have hok := hinv u hu_pref
              refine ⟨hok.1, ?_, ?_, hok.2.2.2⟩
              · exact hok.2.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (ceilLog2_mono huc.2)) 1)
              · exact hok.2.2.1.trans (Nat.add_le_add_right
                  (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ceilLog2_mono huc.2)) _) 1)
            obtain ⟨ext1, heq1, hlen1, hwlen1, hval1, hmem1, hmap1⟩ :=
              emitProdTerms_spec wmap (polyWires pref) M_c B_c terms gs hval hpt
            set gs1 := (emitProdTerms wmap gs terms).1
            set ws := (emitProdTerms wmap gs terms).2
            obtain ⟨ext2, heq2, hlen2, hout2, hval2, hm2, hb2, hev2⟩ :=
              emitBalancedSum_spec ws (M_c + 3) (B_c + 3) gs1 hval1 hmem1
            have hlog : ceilLog2 (d / 2) + 1 ≤ ceilLog2 d :=
              (Nat.add_le_add_right (ceilLog2_mono (by omega : d / 2 ≤ (d + 1) / 2)) 1).trans
                (ceilLog2_half_add_one_le hd2)
            refine ⟨ext1 ++ ext2, by rw [heq2, heq1, List.append_assoc], ?_, hout2, hval2, ?_, ?_, ?_⟩
            · rw [List.length_append]
              have hne : (if ws.isEmpty then 1 else ws.length - 1) ≤ terms.length + 1 := by
                split_ifs <;> omega
              omega
            · simp only [BalNode.deg]
              have h1 : M_c + 3 ≤ 3 * ceilLog2 d + 1 := by
                dsimp only [M_c]; omega
              exact hm2.trans h1
            · simp only [BalNode.deg]
              have hceil : ceilLog2 ws.length ≤ ceilLog2 (F_max + 1) := by
                rw [hwlen1]; exact ceilLog2_mono (by omega)
              have h1 : B_c + 3 + ceilLog2 ws.length ≤
                  (3 + ceilLog2 (F_max + 1)) * ceilLog2 d + ceilLog2 (F_max + 1) + 1 := by
                dsimp only [B_c]
                calc (3 + ceilLog2 (F_max + 1)) * ceilLog2 (d / 2) + ceilLog2 (F_max + 1) + 1 + 3 +
                      ceilLog2 ws.length
                    ≤ (3 + ceilLog2 (F_max + 1)) * ceilLog2 (d / 2) + ceilLog2 (F_max + 1) + 1 + 3 +
                        ceilLog2 (F_max + 1) := by omega
                  _ = (3 + ceilLog2 (F_max + 1)) * (ceilLog2 (d / 2) + 1) +
                        ceilLog2 (F_max + 1) + 1 := by ring
                  _ ≤ (3 + ceilLog2 (F_max + 1)) * ceilLog2 d + ceilLog2 (F_max + 1) + 1 := by
                        gcongr
              exact hb2.trans h1
            · rw [hev2, hmap1]; rfl
      obtain ⟨gext1, hgeq1, hglen1, hwlt1, hval1, hm1, hb1, hev1⟩ := hstep
      set res := match b with
        | .const c => emitArithGate gs (.const c)
        | .linear terms =>
            let (gs1, ws) := emitLinearTerms gs terms
            emitBalancedSum gs1 ws
        | .sumProds _ terms =>
            let (gs1, ws) := emitProdTerms wmap gs terms
            emitBalancedSum gs1 ws
      have hpref1_val : nodesValidFrom [] (pref ++ [b]) = true := by
        rw [nodesValidFrom_append, hpref_val, Bool.true_and]
        simp only [nodesValidFrom, Bool.and_true]
        exact hb_val
      have hrest_val : nodesValidFrom (degWires (pref ++ [b])) rest = true := by
        rw [hdeg_snoc]; exact hns_val.2
      have hpref1_inv : ∀ u < (pref ++ [b]).length,
          (wmap ++ [res.2]).getD u 0 < res.1.length ∧
          (multDepthWires res.1).getD ((wmap ++ [res.2]).getD u 0) 0 ≤
            3 * ceilLog2 ((degWires (pref ++ [b])).getD u 0) + 1 ∧
          (binDepthWires res.1).getD ((wmap ++ [res.2]).getD u 0) 0 ≤
            (3 + ceilLog2 (F_max + 1)) * ceilLog2 ((degWires (pref ++ [b])).getD u 0) +
              ceilLog2 (F_max + 1) + 1 ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            res.1).getD ((wmap ++ [res.2]).getD u 0) 0 = (polyWires (pref ++ [b])).getD u 0 := by
        intro u hu
        simp only [List.length_append, List.length_singleton] at hu
        by_cases hlt : u < pref.length
        · have hok := hinv u hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          rw [degWires_getD_append_left pref [b] hlt, polyWires_getD_append_left pref [b] hlt]
          refine ⟨by rw [hgeq1, List.length_append]; omega, ?_, ?_, ?_⟩
          · rw [hgeq1, multDepthWires_getD_append_left gs gext1 hok.1]; exact hok.2.1
          · rw [hgeq1, binDepthWires_getD_append_left gs gext1 hok.1]; exact hok.2.2.1
          · rw [hgeq1, evalWires_getD_append_left _ _ _ _ hok.1]; exact hok.2.2.2
        · have heq_u : u = pref.length := by omega
          subst heq_u
          have hwm_u : (wmap ++ [res.2]).getD pref.length 0 = res.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hwlen, Nat.sub_self]
            rfl
          have hdw_u : (degWires (pref ++ [b])).getD pref.length 0 = b.deg := by
            rw [hdeg_snoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (degWires_length pref).le,
              degWires_length, Nat.sub_self]
            rfl
          have hpw_u : (polyWires (pref ++ [b])).getD pref.length 0 = b.evalPolyStep (polyWires pref) := by
            rw [hpol_snoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (polyWires_length pref).le,
              polyWires_length, Nat.sub_self]
            rfl
          rw [hwm_u, hdw_u, hpw_u]
          exact ⟨hwlt1, hm1, hb1, hev1⟩
      obtain ⟨wext2, gext2, hw_eq2, hw_len2, hg_eq2, hg_len2, hg_val2, hinv2⟩ :=
        compileBalNodesLoop_spec F_max rest (pref ++ [b]) (wmap ++ [res.2]) res.1
          hrest_val hpref1_val (by simp [hwlen]) hrest_max hval1 hpref1_inv
      refine ⟨res.2 :: wext2, gext1 ++ gext2, ?_, by simp [hw_len2], ?_, ?_, hg_val2, ?_⟩
      · change (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).1 = _
        rw [hw_eq2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      · change (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).2 = _
        rw [hg_eq2, hgeq1]; simp only [List.append_assoc]
      · have hmul : (b :: rest).length * (9 * F_max + 9) =
            rest.length * (9 * F_max + 9) + (9 * F_max + 9) := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        simp only [List.length_append]; omega
      · change ∀ u < (pref ++ b :: rest).length,
            (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).1.getD u 0 <
              (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).2.length ∧
            (multDepthWires (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).2).getD
                ((compileBalNodesLoop rest (wmap ++ [res.2]) res.1).1.getD u 0) 0 ≤
              3 * ceilLog2 ((degWires (pref ++ b :: rest)).getD u 0) + 1 ∧
            (binDepthWires (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).2).getD
                ((compileBalNodesLoop rest (wmap ++ [res.2]) res.1).1.getD u 0) 0 ≤
              (3 + ceilLog2 (F_max + 1)) * ceilLog2 ((degWires (pref ++ b :: rest)).getD u 0) +
                ceilLog2 (F_max + 1) + 1 ∧
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                (compileBalNodesLoop rest (wmap ++ [res.2]) res.1).2).getD
                ((compileBalNodesLoop rest (wmap ++ [res.2]) res.1).1.getD u 0) 0 =
              (polyWires (pref ++ b :: rest)).getD u 0
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hinv2

/-- Exact specification of `balancedHomogToArithDAG`: preserves polynomial semantics and
well-formedness while achieving `3 * ceilLog2 B.degree + 1` multiplicative depth,
`(3 + ceilLog2 (B.faninBound + 1)) * ceilLog2 B.degree + ceilLog2 (B.faninBound + 1) + 1`
binary depth, and size `≤ B.size * (9 * B.faninBound + 9)`. -/
theorem balancedHomogToArithDAG_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) :
    (balancedHomogToArithDAG B).WellFormed ∧
    (balancedHomogToArithDAG B).size ≤ B.size * (9 * B.faninBound + 9) ∧
    arithDAGMultDepth (balancedHomogToArithDAG B) ≤ 3 * ceilLog2 B.degree + 1 ∧
    arithDAGBinaryDepth (balancedHomogToArithDAG B) ≤
      (3 + ceilLog2 (B.faninBound + 1)) * ceilLog2 B.degree +
        ceilLog2 (B.faninBound + 1) + 1 ∧
    (balancedHomogToArithDAG B).toMvPoly = B.toMvPoly := by
  simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨wext, gext, hw_eq, hw_len, hg_eq, hg_len, hg_val, hinv⟩ :=
    compileBalNodesLoop_spec B.faninBound B.nodes [] [] [] hWF.1 rfl rfl (le_refl _) rfl
      (fun u hu => by simp at hu)
  have hok := hinv B.output hWF.2
  simp only [List.nil_append] at hok
  dsimp only [balancedHomogToArithDAG]
  refine ⟨⟨hg_val, hok.1⟩, ?_, hok.2.1, hok.2.2.1, ?_⟩
  · change (compileBalNodesLoop B.nodes [] []).2.length ≤ B.nodes.length * (9 * B.faninBound + 9)
    rw [hg_eq, List.nil_append]; exact hg_len
  · exact hok.2.2.2

/-! ## Section 2: Computable Constant & Degree-`1` Vector Extraction -/

/-- Evaluates a wire-indexed vector `vec : List F` (`length ≤ C.gates.length`) as a linear form
over the `.var i` gates of `C`. -/
noncomputable def varVecToPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (vec : List F) : MvPolynomial (Fin n) F :=
  ∑ k ∈ Finset.range C.gates.length,
    match C.gates[k]? with
    | some (.var i) => MvPolynomial.C (vec.getD k 0) * MvPolynomial.X i
    | _             => 0

/-- Extracts explicit `(F × Fin n)` linear terms from a wire-indexed vector `vec` (having length
at most `C.gates.length`). -/
def varTermsOfVec {F : Type} [Zero F] {n : Nat} (C : HomogArithDAG F n) (vec : List F) :
    List (F × Fin n) :=
  (List.range C.gates.length).filterMap fun k =>
    match (C.gates[k]? : Option (HomogGate F n)) with
    | some (.var i) => some (vec.getD k 0, i)
    | _             => none

/-- Length bound on `varTermsOfVec`: at most `C.gates.length` linear terms. -/
theorem varTermsOfVec_length_le {F : Type} [Zero F] {n : Nat}
    (C : HomogArithDAG F n) (vec : List F) :
    (varTermsOfVec C vec).length ≤ C.gates.length := by
  unfold varTermsOfVec
  calc ((List.range C.gates.length).filterMap _).length
      ≤ (List.range C.gates.length).length := List.length_filterMap_le _ _
    _ = C.gates.length := List.length_range

private theorem list_range_map_sum {α : Type} [AddCommMonoid α] (s : Nat) (f : Nat → α) :
    ((List.range s).map f).sum = ∑ k ∈ Finset.range s, f k := by
  induction s with
  | zero => simp
  | succ s ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Exact linear-form semantics of `varTermsOfVec`. -/
theorem varTermsOfVec_eval {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (vec : List F) :
    ((varTermsOfVec C vec).map fun (c, i) => MvPolynomial.C c * MvPolynomial.X i).sum =
      varVecToPoly C vec := by
  unfold varTermsOfVec varVecToPoly
  have hfm : (((List.range C.gates.length).filterMap fun k =>
        match (C.gates[k]? : Option (HomogGate F n)) with
        | some (.var i) => some (vec.getD k 0, i)
        | _             => none).map fun (c, i) => MvPolynomial.C c * MvPolynomial.X i).sum =
      ((List.range C.gates.length).map fun k =>
        match (C.gates[k]? : Option (HomogGate F n)) with
        | some (.var i) => MvPolynomial.C (vec.getD k 0) * MvPolynomial.X i
        | _             => 0).sum := by
    induction (List.range C.gates.length) with
    | nil => simp
    | cons k ks ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases (C.gates[k]? : Option (HomogGate F n)) with
        | none => simp only [zero_add, ih]
        | some g => cases g <;> simp only [List.map_cons, List.sum_cons, zero_add, ih]
  rw [hfm, list_range_map_sum]

private def zeroFVec {F : Type} [Zero F] (len : Nat) : List F :=
  List.replicate len 0

private def unitFVec {F : Type} [Zero F] [One F] (len idx : Nat) : List F :=
  (List.range len).map fun k => if k == idx then 1 else 0

private def scaleFVec {F : Type} [Mul F] (c : F) (v : List F) : List F :=
  v.map (c * ·)

private def addFVec {F : Type} [Add F] (v₁ v₂ : List F) : List F :=
  List.zipWith (· + ·) v₁ v₂

private theorem zeroFVec_getD {F : Type} [Zero F] (len k : Nat) :
    (zeroFVec len : List F).getD k 0 = 0 := by
  by_cases h : k < len
  · simp [zeroFVec, List.getD_eq_getElem?_getD, h]
  · simp [zeroFVec, List.getD_eq_getElem?_getD, h]

private theorem unitFVec_getD {F : Type} [Zero F] [One F] {len idx : Nat}
    (hidx : idx < len) (k : Nat) :
    (unitFVec len idx : List F).getD k 0 = if k = idx then 1 else 0 := by
  by_cases hk : k < len
  · simp [unitFVec, List.getD_eq_getElem?_getD, hk, beq_iff_eq]
  · have hne : k ≠ idx := by omega
    simp [unitFVec, List.getD_eq_getElem?_getD, hk, hne]

private theorem scaleFVec_getD {F : Type} [CommSemiring F] (c : F) (v : List F) (k : Nat) :
    (scaleFVec c v).getD k 0 = c * v.getD k 0 := by
  by_cases hk : k < v.length
  · simp [scaleFVec, List.getD_eq_getElem?_getD, hk]
  · simp [scaleFVec, List.getD_eq_getElem?_getD, hk]

private theorem addFVec_getD {F : Type} [AddZeroClass F] (v₁ v₂ : List F)
    (h1 : v₁.length = v₂.length) (k : Nat) :
    (addFVec v₁ v₂).getD k 0 = v₁.getD k 0 + v₂.getD k 0 := by
  by_cases hk : k < v₁.length
  · have hk2 : k < v₂.length := by omega
    simp [addFVec, List.getD_eq_getElem?_getD, hk, hk2]
  · have hk2 : ¬ (k < v₂.length) := by omega
    simp [addFVec, List.getD_eq_getElem?_getD, hk, hk2]

private theorem varVecToPoly_zero {F : Type} [CommSemiring F] {n : Nat} (C : HomogArithDAG F n) :
    varVecToPoly C (zeroFVec C.gates.length) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [zeroFVec_getD]
  cases C.gates[k]? with
  | none => rfl
  | some g => cases g <;> simp

private theorem varVecToPoly_unit {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) {z : Nat} {i : Fin n} (hz : z < C.gates.length)
    (hg : C.gates[z] = .var i) :
    varVecToPoly C (unitFVec C.gates.length z) = MvPolynomial.X i := by
  unfold varVecToPoly
  rw [Finset.sum_eq_single z]
  · rw [List.getElem?_eq_getElem hz, hg, unitFVec_getD hz z]
    simp
  · intro k _ hne
    rw [unitFVec_getD hz k]
    simp only [hne, ↓reduceIte]
    cases C.gates[k]? with
    | none => rfl
    | some g => cases g <;> simp
  · intro hnot; exact absurd (Finset.mem_range.mpr hz) hnot

private theorem varVecToPoly_scale {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (c : F) (v : List F) :
    varVecToPoly C (scaleFVec c v) = MvPolynomial.C c * varVecToPoly C v := by
  unfold varVecToPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaleFVec_getD]
  cases C.gates[k]? with
  | none => simp
  | some g => cases g <;> simp [mul_assoc]

private theorem varVecToPoly_add {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (v₁ v₂ : List F) (h12 : v₁.length = v₂.length) :
    varVecToPoly C (addFVec v₁ v₂) = varVecToPoly C v₁ + varVecToPoly C v₂ := by
  unfold varVecToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [addFVec_getD v₁ v₂ h12 k]
  cases C.gates[k]? with
  | none => simp
  | some g => cases g <;> simp [add_mul]

private def constWireStep {F : Type} [Zero F] [Add F] [Mul F] {n : Nat}
    (acc : List F) : HomogGate F n → F
  | .zero _   => 0
  | .const c  => c
  | .var _    => 0
  | .smul c a => c * acc.getD a 0
  | .add a b  => acc.getD a 0 + acc.getD b 0
  | .mul a b  => acc.getD a 0 * acc.getD b 0

/-- Computes scalar values for all degree-`0` gates of `C`. -/
def constWires {F : Type} [Zero F] [Add F] [Mul F] {n : Nat} (C : HomogArithDAG F n) : List F :=
  C.gates.foldl (fun acc g => acc ++ [constWireStep acc g]) []

/-- Scalar value extracted for gate `v` (sound when `C.gateDeg v = 0`). -/
def constWire {F : Type} [Zero F] [Add F] [Mul F] {n : Nat} (C : HomogArithDAG F n) (v : Nat) :
    F :=
  (constWires C).getD v 0

private theorem constWires_step_at {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) (v : Nat) (hv : v < gs.length) :
    ((gs.foldl (fun acc g => acc ++ [constWireStep acc g]) []).getD v 0) =
      constWireStep ((gs.take v).foldl (fun acc g => acc ++ [constWireStep acc g]) []) gs[v] := by
  have hsp := List.take_append_drop (v + 1) gs
  have htake1 : gs.take (v + 1) = gs.take v ++ [gs[v]] := by
    have h1 : gs.take (v + 1) = gs.take v ++ (gs.drop v).take 1 := by
      rw [← List.take_append_drop v (gs.take (v + 1)), List.take_take, Nat.min_eq_left (by omega)]
      congr 1; rw [List.drop_take]; congr 1; omega
    have h2 : (gs.drop v).take 1 = [gs[v]] := by rw [List.drop_eq_getElem_cons hv]; rfl
    rw [h1, h2]
  have hlen : (gs.take v).length = v := by simp [List.length_take]; omega
  conv_lhs => rw [← hsp, List.foldl_append]
  obtain ⟨ext, hext⟩ := BalancedHomogDAG.foldl_snoc_prefix constWireStep (gs.drop (v + 1))
    ((gs.take (v + 1)).foldl (fun acc g => acc ++ [constWireStep acc g]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [htake1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl : ((gs.take v).foldl (fun acc g => acc ++ [constWireStep acc g]) []).length = v := by
      rw [BalancedHomogDAG.foldl_snoc_len, List.length_nil, Nat.zero_add, hlen]
    rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
  · rw [BalancedHomogDAG.foldl_snoc_len, List.length_nil, Nat.zero_add, List.length_take]
    omega

private theorem constWires_take_getD {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (v a : Nat) (ha : a < (C.gates.take v).length) :
    ((C.gates.take v).foldl (fun acc g => acc ++ [constWireStep acc g]) []).getD a 0 =
      constWire C a := by
  have hsp := List.take_append_drop v C.gates
  conv_rhs => unfold constWire constWires; rw [← hsp, List.foldl_append]
  obtain ⟨ext, hext⟩ := BalancedHomogDAG.foldl_snoc_prefix constWireStep (C.gates.drop v)
    ((C.gates.take v).foldl (fun acc g => acc ++ [constWireStep acc g]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  rw [BalancedHomogDAG.foldl_snoc_len, List.length_nil, Nat.zero_add]; exact ha

/-- Exact semantics of `constWire`: if `C.gateDeg v = 0`, then `C.wirePoly v = MvPolynomial.C (constWire C v)`. -/
theorem wirePoly_eq_C_constWire {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    ∀ v < C.gates.length, C.gateDeg v = 0 → C.wirePoly v = MvPolynomial.C (constWire C v) := by
  have hWF' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro v hv hdv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, hdeg, hpol⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 v hv
      have hcw := constWires_step_at C.gates v hv
      change _ = MvPolynomial.C (constWires C |>.getD v 0)
      change (HomogArithDAG.polyWires C.gates).getD v 0 = _
      rw [hpol]
      unfold constWires
      rw [hcw]
      cases hg : C.gates[v] with
      | zero _ => simp [HomogGate.evalPolyStep, constWireStep]
      | const c => simp [HomogGate.evalPolyStep, constWireStep]
      | var i =>
          rw [hg] at hdeg
          change (HomogArithDAG.degWires C.gates).getD v 0 = 0 at hdv
          rw [hdeg] at hdv; cases hdv
      | smul c a =>
          rw [hg] at hgv hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
          have hda : C.gateDeg a = 0 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 = 0
            rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 = 0 at hdv
            rw [hdeg] at hdv; exact hdv
          have hca := constWires_take_getD C v a (by simp [List.length_take]; omega)
          have hwa : (HomogArithDAG.polyWires C.gates).getD a 0 = MvPolynomial.C (constWire C a) :=
            ih a ha (lt_trans ha hv) hda
          change HomogGate.evalPolyStep (HomogArithDAG.polyWires (C.gates.take v)) (.smul c a) =
            MvPolynomial.C (c * ((C.gates.take v).foldl
              (fun acc g => acc ++ [constWireStep acc g]) []).getD a 0)
          rw [hca, HomogGate.evalPolyStep, ha_eq.2, hwa, map_mul]
      | add a b =>
          rw [hg] at hgv hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have hb : b < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
          have hda : C.gateDeg a = 0 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 = 0
            rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 = 0 at hdv
            rw [hdeg] at hdv; exact hdv
          have hdb : C.gateDeg b = 0 := by
            change (HomogArithDAG.degWires C.gates).getD b 0 = 0
            rw [← hb_eq.1]
            have hab : (HomogArithDAG.degWires (C.gates.take v)).getD a 0 =
                (HomogArithDAG.degWires (C.gates.take v)).getD b 0 := hgv.2
            rw [← hab, ha_eq.1]; exact hda
          have hca := constWires_take_getD C v a (by simp [List.length_take]; omega)
          have hcb := constWires_take_getD C v b (by simp [List.length_take]; omega)
          have hwa : (HomogArithDAG.polyWires C.gates).getD a 0 = MvPolynomial.C (constWire C a) :=
            ih a ha (lt_trans ha hv) hda
          have hwb : (HomogArithDAG.polyWires C.gates).getD b 0 = MvPolynomial.C (constWire C b) :=
            ih b hb (lt_trans hb hv) hdb
          change HomogGate.evalPolyStep (HomogArithDAG.polyWires (C.gates.take v)) (.add a b) =
            MvPolynomial.C (((C.gates.take v).foldl
                (fun acc g => acc ++ [constWireStep acc g]) []).getD a 0 +
              ((C.gates.take v).foldl
                (fun acc g => acc ++ [constWireStep acc g]) []).getD b 0)
          rw [hca, hcb, HomogGate.evalPolyStep, ha_eq.2, hb_eq.2, hwa, hwb, map_add]
      | mul a b =>
          rw [hg] at hgv hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have hb : b < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
          have hda_sum : C.gateDeg a + C.gateDeg b = 0 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 +
              (HomogArithDAG.degWires C.gates).getD b 0 = 0
            rw [← ha_eq.1, ← hb_eq.1]
            change (HomogArithDAG.degWires C.gates).getD v 0 = 0 at hdv
            rw [hdeg] at hdv; exact hdv
          have hca := constWires_take_getD C v a (by simp [List.length_take]; omega)
          have hcb := constWires_take_getD C v b (by simp [List.length_take]; omega)
          have hwa : (HomogArithDAG.polyWires C.gates).getD a 0 = MvPolynomial.C (constWire C a) :=
            ih a ha (lt_trans ha hv) (by omega)
          have hwb : (HomogArithDAG.polyWires C.gates).getD b 0 = MvPolynomial.C (constWire C b) :=
            ih b hb (lt_trans hb hv) (by omega)
          change HomogGate.evalPolyStep (HomogArithDAG.polyWires (C.gates.take v)) (.mul a b) =
            MvPolynomial.C (((C.gates.take v).foldl
                (fun acc g => acc ++ [constWireStep acc g]) []).getD a 0 *
              ((C.gates.take v).foldl
                (fun acc g => acc ++ [constWireStep acc g]) []).getD b 0)
          rw [hca, hcb, HomogGate.evalPolyStep, ha_eq.2, hb_eq.2, hwa, hwb, map_mul]

/-- Computes wire-indexed `X none`-free degree-`1` coefficient vectors `rVec` for `wOpt`. -/
def rVecWires {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) : List (List F) :=
  let s := C.gates.length
  let cw := constWires C
  (List.range s).foldl (fun acc z =>
    acc ++ [if wOpt == some z then zeroFVec s
      else match C.gates[z]? with
      | some (.var _)    => unitFVec s z
      | some (.smul c a) => scaleFVec c (acc.getD a (zeroFVec s))
      | some (.add a b)  => addFVec (acc.getD a (zeroFVec s)) (acc.getD b (zeroFVec s))
      | some (.mul a b)  =>
          if C.gateDeg a == 0 then scaleFVec (cw.getD a 0) (acc.getD b (zeroFVec s))
          else if C.gateDeg b == 0 then scaleFVec (cw.getD b 0) (acc.getD a (zeroFVec s))
          else zeroFVec s
      | _ => zeroFVec s]) []

/-- Extracts the `X none`-free degree-`1` vector for gate `z` under substitution `wOpt`. -/
def rVecWire {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) (z : Nat) : List F :=
  (rVecWires C wOpt).getD z (zeroFVec C.gates.length)

/-- Computes scalar coefficients `quot0` for `quotPoly C z w` whenever `C.gateDeg z = C.gateDeg w`. -/
def quot0Wires {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) : List F :=
  let cw := constWires C
  (List.range C.gates.length).foldl (fun acc z =>
    acc ++ [if z == w then 1
      else match C.gates[z]? with
      | some (.smul c a) => c * acc.getD a 0
      | some (.add a b)  => acc.getD a 0 + acc.getD b 0
      | some (.mul a b)  =>
          if C.gateDeg a == 0 then cw.getD a 0 * acc.getD b 0
          else if C.gateDeg b == 0 then cw.getD b 0 * acc.getD a 0
          else 0
      | _ => 0]) []

/-- Extracted scalar coefficient of `quotPoly C z w` when `C.gateDeg z = C.gateDeg w`. -/
def quot0Wire {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w z : Nat) : F :=
  (quot0Wires C w).getD z 0

/-- Computes wire-indexed linear coefficient vectors for `quotPoly C z w` whenever
`C.gateDeg z = C.gateDeg w + 1`. -/
def quot1Wires {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) : List (List F) :=
  let s := C.gates.length
  let cw := constWires C
  let rv := rVecWires C (some w)
  let q0 := quot0Wires C w
  let wd := C.gateDeg w
  (List.range s).foldl (fun acc z =>
    acc ++ [match C.gates[z]? with
      | some (.smul c a) => scaleFVec c (acc.getD a (zeroFVec s))
      | some (.add a b)  => addFVec (acc.getD a (zeroFVec s)) (acc.getD b (zeroFVec s))
      | some (.mul a b)  =>
          if C.gateDeg a == 0 then scaleFVec (cw.getD a 0) (acc.getD b (zeroFVec s))
          else if C.gateDeg b == 0 then scaleFVec (cw.getD b 0) (acc.getD a (zeroFVec s))
          else
            let t1 := if C.gateDeg a == wd then
              scaleFVec (q0.getD a 0) (rv.getD b (zeroFVec s)) else zeroFVec s
            let t2 := if C.gateDeg b == wd then
              scaleFVec (q0.getD b 0) (rv.getD a (zeroFVec s)) else zeroFVec s
            addFVec t1 t2
      | _ => zeroFVec s]) []

/-- Extracted linear coefficient vector of `quotPoly C z w` when `C.gateDeg z = C.gateDeg w + 1`. -/
def quot1Wire {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w z : Nat) : List F :=
  (quot1Wires C w).getD z (zeroFVec C.gates.length)

private theorem foldl_snoc_prefix_gen {α β : Type} (step : List α → β → α) :
    ∀ (xs : List β) (acc : List α),
      ∃ ext : List α,
        xs.foldl (fun vs b => vs ++ [step vs b]) acc = acc ++ ext ∧ ext.length = xs.length
  | [], acc => ⟨[], by simp, rfl⟩
  | x :: xs, acc => by
      obtain ⟨ext, heq, hlen⟩ := foldl_snoc_prefix_gen step xs (acc ++ [step acc x])
      exact ⟨step acc x :: ext, by simpa [List.foldl_cons, List.append_assoc] using heq,
        by simp [hlen]⟩

private theorem rangeSnoc_length {α : Type} (step : List α → Nat → α) (m : Nat) :
    ((List.range m).foldl (fun acc z => acc ++ [step acc z]) []).length = m := by
  obtain ⟨ext, heq, hlen⟩ := foldl_snoc_prefix_gen step (List.range m) []
  rw [heq, List.nil_append, hlen, List.length_range]

private theorem rangeSnoc_prefix_getD {α : Type} (step : List α → Nat → α) (d0 : α)
    {a k m : Nat} (ha : a < k) (hk : k ≤ m) :
    ((List.range m).foldl (fun acc z => acc ++ [step acc z]) []).getD a d0 =
      ((List.range k).foldl (fun acc z => acc ++ [step acc z]) []).getD a d0 := by
  have hr : List.range m = List.range k ++ (List.range (m - k)).map (k + ·) := by
    have hsum : k + (m - k) = m := Nat.add_sub_of_le hk
    conv_lhs => rw [← hsum, List.range_add]
  rw [hr, List.foldl_append]
  obtain ⟨ext, heq, _⟩ := foldl_snoc_prefix_gen step ((List.range (m - k)).map (k + ·))
    ((List.range k).foldl (fun acc z => acc ++ [step acc z]) [])
  rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rfl
  · rw [rangeSnoc_length]; exact ha

private theorem rangeSnoc_at {α : Type} (step : List α → Nat → α) (d0 : α)
    {z m : Nat} (hz : z < m) :
    ((List.range m).foldl (fun acc z => acc ++ [step acc z]) []).getD z d0 =
      step ((List.range z).foldl (fun acc k => acc ++ [step acc k]) []) z := by
  rw [rangeSnoc_prefix_getD step d0 (Nat.lt_succ_self z) hz]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [rangeSnoc_length]),
    rangeSnoc_length, Nat.sub_self]
  rfl

private def rVecStep {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) (acc : List (List F)) (z : Nat) : List F :=
  if wOpt == some z then zeroFVec C.gates.length
  else match C.gates[z]? with
  | some (.var _)    => unitFVec C.gates.length z
  | some (.smul c a) => scaleFVec c (acc.getD a (zeroFVec C.gates.length))
  | some (.add a b)  =>
      addFVec (acc.getD a (zeroFVec C.gates.length)) (acc.getD b (zeroFVec C.gates.length))
  | some (.mul a b)  =>
      if C.gateDeg a == 0 then
        scaleFVec ((constWires C).getD a 0) (acc.getD b (zeroFVec C.gates.length))
      else if C.gateDeg b == 0 then
        scaleFVec ((constWires C).getD b 0) (acc.getD a (zeroFVec C.gates.length))
      else zeroFVec C.gates.length
  | _ => zeroFVec C.gates.length

private theorem rVecWires_eq_step {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) :
    rVecWires C wOpt =
      (List.range C.gates.length).foldl (fun acc z => acc ++ [rVecStep C wOpt acc z]) [] :=
  rfl

private theorem rVecWires_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) :
    (rVecWires C wOpt).length = C.gates.length := by
  rw [rVecWires_eq_step]
  exact rangeSnoc_length _ C.gates.length

private theorem rVecWire_at {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) {z : Nat} (hz : z < C.gates.length) :
    rVecWire C wOpt z =
      rVecStep C wOpt ((List.range z).foldl (fun acc k => acc ++ [rVecStep C wOpt acc k]) []) z := by
  unfold rVecWire
  rw [rVecWires_eq_step]
  exact rangeSnoc_at (rVecStep C wOpt) (zeroFVec C.gates.length) hz

private theorem rVecWire_prefix_getD {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) {a z : Nat} (ha : a < z) (hz : z ≤ C.gates.length) :
    ((List.range z).foldl (fun acc k => acc ++ [rVecStep C wOpt acc k]) []).getD a
        (zeroFVec C.gates.length) =
      rVecWire C wOpt a := by
  unfold rVecWire
  rw [rVecWires_eq_step]
  exact (rangeSnoc_prefix_getD (rVecStep C wOpt) (zeroFVec C.gates.length) ha hz).symm

private theorem rVecStep_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) (acc : List (List F)) (z : Nat)
    (hacc : ∀ u, (acc.getD u (zeroFVec C.gates.length)).length = C.gates.length) :
    (rVecStep C wOpt acc z).length = C.gates.length := by
  unfold rVecStep
  split_ifs with hw
  · simp [zeroFVec]
  · cases C.gates[z]? with
    | none => simp [zeroFVec]
    | some g => cases g with
      | zero _ => simp [zeroFVec]
      | const _ => simp [zeroFVec]
      | var _ => simp [unitFVec]
      | smul _ a => simp only [scaleFVec, List.length_map]; exact hacc a
      | add a b => simp only [addFVec, List.length_zipWith]; rw [hacc a, hacc b, min_self]
      | mul a b =>
          dsimp only
          split_ifs
          · simp only [scaleFVec, List.length_map]; exact hacc b
          · simp only [scaleFVec, List.length_map]; exact hacc a
          · simp [zeroFVec]

private theorem rVecWire_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) (z : Nat) :
    (rVecWire C wOpt z).length = C.gates.length := by
  by_cases hz : z < C.gates.length
  · induction z using Nat.strongRecOn with
    | ind z ih =>
        rw [rVecWire_at C wOpt hz]
        refine rVecStep_length C wOpt _ z fun u => ?_
        by_cases hu : u < z
        · rw [rVecWire_prefix_getD C wOpt hu (le_of_lt hz)]
          exact ih u hu (lt_trans hu hz)
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [rangeSnoc_length]; omega)]
          simp [zeroFVec]
  · unfold rVecWire
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [rVecWires_length]; omega)]
    simp [zeroFVec]

private noncomputable def localSubstStep1 {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (vals : List (MvPolynomial (Option (Fin n)) F)) (g : HomogGate F n) :
    MvPolynomial (Option (Fin n)) F :=
  if vals.length = w then MvPolynomial.X none
  else match g with
    | .zero _   => 0
    | .const c  => MvPolynomial.C c
    | .var i    => MvPolynomial.X (some i)
    | .smul c a => MvPolynomial.C c * vals.getD a 0
    | .add a b  => vals.getD a 0 + vals.getD b 0
    | .mul a b  => vals.getD a 0 * vals.getD b 0

private theorem substSingleWires_eq_local {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) :
    substSingleWires w gs = gs.foldl (fun vs g => vs ++ [localSubstStep1 w vs g]) [] := by
  rfl

private theorem substSingleWires_len_local {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) :
    (substSingleWires w gs).length = gs.length := by
  rw [substSingleWires_eq_local]
  obtain ⟨ext, heq, hlen⟩ := foldl_snoc_prefix_gen (localSubstStep1 w) gs []
  rw [heq, List.nil_append, hlen]

private theorem substSingleWires_take_local {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) (k a : Nat) (ha : a < (gs.take k).length) :
    (substSingleWires w (gs.take k)).getD a 0 = (substSingleWires w gs).getD a 0 := by
  have hsp := List.take_append_drop k gs
  conv_rhs => rw [← hsp, substSingleWires_eq_local, List.foldl_append]
  obtain ⟨ext, heq, _⟩ := foldl_snoc_prefix_gen (localSubstStep1 w) (gs.drop k)
    ((gs.take k).foldl (fun vs g => vs ++ [localSubstStep1 w vs g]) [])
  rw [heq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rfl
  · rw [← substSingleWires_eq_local, substSingleWires_len_local]; exact ha

private theorem substSingle_at_gate {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (w z : Nat) (hz : z < C.gates.length) :
    substSingle C w z =
      if z = w then MvPolynomial.X none
      else match C.gates[z] with
      | .zero _   => 0
      | .const c  => MvPolynomial.C c
      | .var i    => MvPolynomial.X (some i)
      | .smul c a => MvPolynomial.C c * substSingle C w a
      | .add a b  => substSingle C w a + substSingle C w b
      | .mul a b  => substSingle C w a * substSingle C w b := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨hgz, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 z hz
  have htake1 : C.gates.take (z + 1) = C.gates.take z ++ [C.gates[z]] := by
    have h1 : C.gates.take (z + 1) = C.gates.take z ++ (C.gates.drop z).take 1 := by
      rw [← List.take_append_drop z (C.gates.take (z + 1)), List.take_take,
        Nat.min_eq_left (by omega)]
      congr 1; rw [List.drop_take]; congr 1; omega
    have h2 : (C.gates.drop z).take 1 = [C.gates[z]] := by
      rw [List.drop_eq_getElem_cons hz]; rfl
    rw [h1, h2]
  have hlt1 : z < (C.gates.take (z + 1)).length := by simp [List.length_take]; omega
  have heq_t : substSingle C w z = (substSingleWires w (C.gates.take (z + 1))).getD z 0 := by
    exact (substSingleWires_take_local w C.gates (z + 1) z hlt1).symm
  have hsnoc : substSingleWires w (C.gates.take (z + 1)) =
      substSingleWires w (C.gates.take z) ++
        [localSubstStep1 w (substSingleWires w (C.gates.take z)) C.gates[z]] := by
    rw [htake1, substSingleWires_eq_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hlen : (substSingleWires w (C.gates.take z)).length = z := by
    rw [substSingleWires_len_local, List.length_take]; omega
  rw [heq_t, hsnoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, localSubstStep1, hlen]
  split_ifs with hzw
  · rfl
  · cases hg : C.gates[z] with
    | zero _ => rfl
    | const c => rfl
    | var i => rfl
    | smul c a =>
        dsimp only; rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          decide_eq_true_eq] at hgz
        have ha : a < (C.gates.take z).length := by simp [List.length_take]; omega
        rw [substSingleWires_take_local w C.gates z a ha]; rfl
    | add a b =>
        dsimp only; rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have ha : a < (C.gates.take z).length := by simp [List.length_take]; omega
        have hb : b < (C.gates.take z).length := by simp [List.length_take]; omega
        rw [substSingleWires_take_local w C.gates z a ha,
          substSingleWires_take_local w C.gates z b hb]; rfl
    | mul a b =>
        dsimp only; rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have ha : a < (C.gates.take z).length := by simp [List.length_take]; omega
        have hb : b < (C.gates.take z).length := by simp [List.length_take]; omega
        rw [substSingleWires_take_local w C.gates z a ha,
          substSingleWires_take_local w C.gates z b hb]; rfl

private theorem optionEquivLeft_coeff_zero {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Option (Fin n)) F) :
    (MvPolynomial.optionEquivLeft F (Fin n) P).coeff 0 =
      MvPolynomial.aeval (fun o => Option.elim o (0 : MvPolynomial (Fin n) F) MvPolynomial.X) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C_zero, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
  | mul_X p o hp =>
      cases o with
      | none =>
          rw [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.coeff_mul_X_zero,
            map_mul, MvPolynomial.aeval_X, Option.elim_none, mul_zero]
      | some i =>
          rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hp,
            map_mul, MvPolynomial.aeval_X]
          rfl

/-- Formal evaluation of gate `z` under optional substitution `wOpt ↦ 0`. -/
noncomputable def evalZeroSingle {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (wOpt : Option Nat) (z : Nat) : MvPolynomial (Fin n) F :=
  match wOpt with
  | none   => C.wirePoly z
  | some w =>
      MvPolynomial.aeval (fun o => Option.elim o (0 : MvPolynomial (Fin n) F) MvPolynomial.X)
        (substSingle C w z)

/-- Exact specification of `rVecWire`: if `C.gateDeg z = 1`, then `varVecToPoly C (rVecWire C none z) = C.wirePoly z`
and `varVecToPoly C (rVecWire C (some w) z) = (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w z)).coeff 0`. -/
theorem rVecWire_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (wOpt : Option Nat) :
    ∀ z < C.gates.length, C.gateDeg z = 1 →
      varVecToPoly C (rVecWire C wOpt z) = evalZeroSingle C wOpt z := by
  have hWF' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro z hz hdz
  induction z using Nat.strongRecOn with
  | ind z ih =>
      obtain ⟨hgz, hdeg, hpol⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 z hz
      rw [rVecWire_at C wOpt hz]
      set racc := (List.range z).foldl (fun acc k => acc ++ [rVecStep C wOpt acc k]) []
      unfold rVecStep
      by_cases hw : wOpt = some z
      · have hbq : (wOpt == some z) = true := beq_iff_eq.mpr hw
        simp only [hbq, ↓reduceIte, varVecToPoly_zero]
        rcases hw with rfl
        simp only [evalZeroSingle, substSingle_at_gate C hWF z z hz, ↓reduceIte,
          MvPolynomial.aeval_X, Option.elim_none]
      · have hbq : (wOpt == some z) = false := beq_false_of_ne hw
        simp only [hbq, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hz]
        have hev_neq : evalZeroSingle C wOpt z = match C.gates[z] with
            | .zero _   => 0
            | .const c  => MvPolynomial.C c
            | .var i    => MvPolynomial.X i
            | .smul c a => MvPolynomial.C c * evalZeroSingle C wOpt a
            | .add a b  => evalZeroSingle C wOpt a + evalZeroSingle C wOpt b
            | .mul a b  => evalZeroSingle C wOpt a * evalZeroSingle C wOpt b := by
          cases wOpt with
          | none =>
              change (HomogArithDAG.polyWires C.gates).getD z 0 = _
              rw [hpol]
              cases hg : C.gates[z] with
              | zero _ => rfl
              | const _ => rfl
              | var _ => rfl
              | smul c a =>
                  rw [hg] at hgz
                  simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                    decide_eq_true_eq] at hgz
                  have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
                    (by simp [List.length_take]; omega)
                  exact congrArg (MvPolynomial.C c * ·) ha_eq.2
              | add a b =>
                  rw [hg] at hgz
                  simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                    Bool.and_eq_true, decide_eq_true_eq] at hgz
                  have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
                    (by simp [List.length_take]; omega)
                  have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b
                    (by simp [List.length_take]; omega)
                  exact congrArg₂ (· + ·) ha_eq.2 hb_eq.2
              | mul a b =>
                  rw [hg] at hgz
                  simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                    Bool.and_eq_true, decide_eq_true_eq] at hgz
                  have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
                    (by simp [List.length_take]; omega)
                  have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b
                    (by simp [List.length_take]; omega)
                  exact congrArg₂ (· * ·) ha_eq.2 hb_eq.2
          | some w =>
              have hzw : z ≠ w := fun he => hw (by rw [he])
              simp only [evalZeroSingle, substSingle_at_gate C hWF w z hz, hzw, ↓reduceIte]
              cases C.gates[z] <;> simp [MvPolynomial.algebraMap_eq]
        rw [hev_neq]
        cases hg : C.gates[z] with
        | zero _ => rw [varVecToPoly_zero]
        | const _ =>
            rw [hg] at hdeg
            change (HomogArithDAG.degWires C.gates).getD z 0 = 1 at hdz
            rw [hdeg] at hdz; cases hdz
        | var i =>
            exact varVecToPoly_unit C hz hg
        | smul c a =>
            dsimp only
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hda : C.gateDeg a = 1 := by
              change (HomogArithDAG.degWires C.gates).getD a 0 = 1
              rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD z 0 = 1 at hdz
              rw [hdeg] at hdz; exact hdz
            rw [rVecWire_prefix_getD C wOpt ha (le_of_lt hz), varVecToPoly_scale,
              ih a ha (lt_trans ha hz) hda]
        | add a b =>
            dsimp only
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have hb : b < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
            have hda : C.gateDeg a = 1 := by
              change (HomogArithDAG.degWires C.gates).getD a 0 = 1
              rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD z 0 = 1 at hdz
              rw [hdeg] at hdz; exact hdz
            have hdb : C.gateDeg b = 1 := by
              change (HomogArithDAG.degWires C.gates).getD b 0 = 1
              rw [← hb_eq.1]
              have hab : (HomogArithDAG.degWires (C.gates.take z)).getD a 0 =
                  (HomogArithDAG.degWires (C.gates.take z)).getD b 0 := hgz.2
              rw [← hab, ha_eq.1]; exact hda
            rw [rVecWire_prefix_getD C wOpt ha (le_of_lt hz),
              rVecWire_prefix_getD C wOpt hb (le_of_lt hz),
              varVecToPoly_add C _ _ (by rw [rVecWire_length, rVecWire_length]),
              ih a ha (lt_trans ha hz) hda, ih b hb (lt_trans hb hz) hdb]
        | mul a b =>
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have hb : b < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
            have hda_ge : 1 ≤ C.gateDeg a := by
              change 1 ≤ (HomogArithDAG.degWires C.gates).getD a 0
              rw [← ha_eq.1]; exact hgz.1.2
            have hdb_ge : 1 ≤ C.gateDeg b := by
              change 1 ≤ (HomogArithDAG.degWires C.gates).getD b 0
              rw [← hb_eq.1]; exact hgz.2
            have hdsum : C.gateDeg a + C.gateDeg b = 1 := by
              change (HomogArithDAG.degWires C.gates).getD a 0 +
                (HomogArithDAG.degWires C.gates).getD b 0 = 1
              rw [← ha_eq.1, ← hb_eq.1]
              change (HomogArithDAG.degWires C.gates).getD z 0 = 1 at hdz
              rw [hdeg] at hdz; exact hdz
            omega

/-- Evaluation of `rVecWire` at wire `z` when `C.gateDeg z = 1` and `wOpt = none`. -/
theorem rVecWire_none_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    ∀ z < C.gates.length, C.gateDeg z = 1 →
      varVecToPoly C (rVecWire C none z) = C.wirePoly z :=
  fun z hz hdz => rVecWire_spec C hWF none z hz hdz

private def quot0Step {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) (acc : List F) (z : Nat) : F :=
  if z == w then 1
  else match C.gates[z]? with
  | some (.smul c a) => c * acc.getD a 0
  | some (.add a b)  => acc.getD a 0 + acc.getD b 0
  | some (.mul a b)  =>
      if C.gateDeg a == 0 then (constWires C).getD a 0 * acc.getD b 0
      else if C.gateDeg b == 0 then (constWires C).getD b 0 * acc.getD a 0
      else 0
  | _ => 0

private theorem quot0Wires_eq_step {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) :
    quot0Wires C w =
      (List.range C.gates.length).foldl (fun acc z => acc ++ [quot0Step C w acc z]) [] :=
  rfl

private theorem quot0Wire_at {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) {z : Nat} (hz : z < C.gates.length) :
    quot0Wire C w z =
      quot0Step C w ((List.range z).foldl (fun acc k => acc ++ [quot0Step C w acc k]) []) z := by
  unfold quot0Wire
  rw [quot0Wires_eq_step]
  exact rangeSnoc_at (quot0Step C w) 0 hz

private theorem quot0Wire_prefix_getD {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) {a z : Nat} (ha : a < z) (hz : z ≤ C.gates.length) :
    ((List.range z).foldl (fun acc k => acc ++ [quot0Step C w acc k]) []).getD a 0 =
      quot0Wire C w a := by
  unfold quot0Wire
  rw [quot0Wires_eq_step]
  exact (rangeSnoc_prefix_getD (quot0Step C w) 0 ha hz).symm

/-- Exact specification of `quot0Wire`: when `1 ≤ C.gateDeg w` and `C.gateDeg z = C.gateDeg w`,
`MvPolynomial.C (quot0Wire C w z) = quotPoly C z w`. -/
theorem quot0Wire_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {w : Nat} (hw1 : 1 ≤ C.gateDeg w) :
    ∀ z < C.gates.length, C.gateDeg z = C.gateDeg w →
      MvPolynomial.C (quot0Wire C w z) = quotPoly C z w := by
  have hWF' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro z hz hdz
  induction z using Nat.strongRecOn with
  | ind z ih =>
      obtain ⟨hgz, hdeg, _⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 z hz
      rw [quot0Wire_at C w hz]
      set q0acc := (List.range z).foldl (fun acc k => acc ++ [quot0Step C w acc k]) []
      unfold quot0Step
      by_cases hzw : z = w
      · simp only [beq_iff_eq.mpr hzw, ↓reduceIte]
        unfold quotPoly
        rw [substSingle_at_gate C hWF w z hz]
        simp only [hzw, ↓reduceIte, MvPolynomial.optionEquivLeft_X_none,
          Polynomial.coeff_X_one, map_one]
      · simp only [beq_false_of_ne hzw, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hz]
        have hqp : quotPoly C z w = match C.gates[z] with
            | .zero _   => 0
            | .const _  => 0
            | .var _    => 0
            | .smul c a => MvPolynomial.C c * quotPoly C a w
            | .add a b  => quotPoly C a w + quotPoly C b w
            | .mul a b  =>
                (MvPolynomial.optionEquivLeft F (Fin n)
                  (substSingle C w a * substSingle C w b)).coeff 1 := by
          unfold quotPoly
          rw [substSingle_at_gate C hWF w z hz]
          simp only [hzw, ↓reduceIte]
          cases C.gates[z] with
          | zero _ => simp
          | const c => simp [MvPolynomial.optionEquivLeft_C]
          | var i => simp [MvPolynomial.optionEquivLeft_X_some]
          | smul c a =>
              rw [map_mul, MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C_mul]
          | add a b => rw [map_add, Polynomial.coeff_add]
          | mul a b => rfl
        rw [hqp]
        cases hg : C.gates[z] with
        | zero _ => simp
        | const _ =>
            rw [hg] at hdeg
            change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w at hdz
            rw [hdeg] at hdz; simp only [HomogGate.degStep] at hdz; omega
        | var i => simp
        | smul c a =>
            dsimp only
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hda : C.gateDeg a = C.gateDeg w := by
              change (HomogArithDAG.degWires C.gates).getD a 0 = C.gateDeg w
              rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w at hdz
              rw [hdeg] at hdz; exact hdz
            rw [quot0Wire_prefix_getD C w ha (le_of_lt hz), map_mul,
              ih a ha (lt_trans ha hz) hda]
        | add a b =>
            dsimp only
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have hb : b < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
            have hda : C.gateDeg a = C.gateDeg w := by
              change (HomogArithDAG.degWires C.gates).getD a 0 = C.gateDeg w
              rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w at hdz
              rw [hdeg] at hdz; exact hdz
            have hdb : C.gateDeg b = C.gateDeg w := by
              change (HomogArithDAG.degWires C.gates).getD b 0 = C.gateDeg w
              rw [← hb_eq.1]
              have hab : (HomogArithDAG.degWires (C.gates.take z)).getD a 0 =
                  (HomogArithDAG.degWires (C.gates.take z)).getD b 0 := hgz.2
              rw [← hab, ha_eq.1]; exact hda
            rw [quot0Wire_prefix_getD C w ha (le_of_lt hz),
              quot0Wire_prefix_getD C w hb (le_of_lt hz),
              map_add, ih a ha (lt_trans ha hz) hda, ih b hb (lt_trans hb hz) hdb]
        | mul a b =>
            dsimp only
            rw [hg] at hgz hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have ha : a < z := by omega
            have hb : b < z := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
            have hda_ge : 1 ≤ C.gateDeg a := by
              change 1 ≤ (HomogArithDAG.degWires C.gates).getD a 0
              rw [← ha_eq.1]; exact hgz.1.2
            have hdb_ge : 1 ≤ C.gateDeg b := by
              change 1 ≤ (HomogArithDAG.degWires C.gates).getD b 0
              rw [← hb_eq.1]; exact hgz.2
            have hdsum : C.gateDeg a + C.gateDeg b = C.gateDeg w := by
              change (HomogArithDAG.degWires C.gates).getD a 0 +
                (HomogArithDAG.degWires C.gates).getD b 0 = C.gateDeg w
              rw [← ha_eq.1, ← hb_eq.1]
              change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w at hdz
              rw [hdeg] at hdz; exact hdz
            have hda_ne : (C.gateDeg a == 0) = false := beq_false_of_ne (by omega)
            have hdb_ne : (C.gateDeg b == 0) = false := beq_false_of_ne (by omega)
            simp only [hda_ne, hdb_ne, Bool.false_eq_true, ↓reduceIte, map_zero]
            have hlt_a : C.gateDeg a < C.gateDeg w := by omega
            have hlt_b : C.gateDeg b < C.gateDeg w := by omega
            rw [substSingle_eq_rename_of_deg_lt C hWF (lt_trans ha hz) hlt_a,
              substSingle_eq_rename_of_deg_lt C hWF (lt_trans hb hz) hlt_b,
              ← map_mul (MvPolynomial.rename (some : Fin n → Option (Fin n)))]
            have hcoeff : ∀ P : MvPolynomial (Fin n) F,
                (MvPolynomial.optionEquivLeft F (Fin n) (MvPolynomial.rename some P)).coeff 1 = 0 := by
              intro P
              induction P using MvPolynomial.induction_on with
              | C c => simp
              | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
              | mul_X p i hp =>
                  rw [map_mul, MvPolynomial.rename_X, map_mul,
                    MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hp, zero_mul]
            exact (hcoeff _).symm

private def quot1Step {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) (acc : List (List F)) (z : Nat) : List F :=
  let s := C.gates.length
  let cw := constWires C
  let rv := rVecWires C (some w)
  let q0 := quot0Wires C w
  let wd := C.gateDeg w
  match C.gates[z]? with
  | some (.smul c a) => scaleFVec c (acc.getD a (zeroFVec s))
  | some (.add a b)  => addFVec (acc.getD a (zeroFVec s)) (acc.getD b (zeroFVec s))
  | some (.mul a b)  =>
      if C.gateDeg a == 0 then scaleFVec (cw.getD a 0) (acc.getD b (zeroFVec s))
      else if C.gateDeg b == 0 then scaleFVec (cw.getD b 0) (acc.getD a (zeroFVec s))
      else
        let t1 := if C.gateDeg a == wd then
          scaleFVec (q0.getD a 0) (rv.getD b (zeroFVec s)) else zeroFVec s
        let t2 := if C.gateDeg b == wd then
          scaleFVec (q0.getD b 0) (rv.getD a (zeroFVec s)) else zeroFVec s
        addFVec t1 t2
  | _ => zeroFVec s

private theorem quot1Wires_eq_step {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) :
    quot1Wires C w =
      (List.range C.gates.length).foldl (fun acc z => acc ++ [quot1Step C w acc z]) [] :=
  rfl

private theorem quot1Wire_at {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) {z : Nat} (hz : z < C.gates.length) :
    quot1Wire C w z =
      quot1Step C w ((List.range z).foldl (fun acc k => acc ++ [quot1Step C w acc k]) []) z := by
  unfold quot1Wire
  rw [quot1Wires_eq_step]
  exact rangeSnoc_at (quot1Step C w) (zeroFVec C.gates.length) hz

private theorem quot1Wire_prefix_getD {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) {a z : Nat} (ha : a < z) (hz : z ≤ C.gates.length) :
    ((List.range z).foldl (fun acc k => acc ++ [quot1Step C w acc k]) []).getD a
        (zeroFVec C.gates.length) =
      quot1Wire C w a := by
  unfold quot1Wire
  rw [quot1Wires_eq_step]
  exact (rangeSnoc_prefix_getD (quot1Step C w) (zeroFVec C.gates.length) ha hz).symm

private theorem quot1Wires_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) :
    (quot1Wires C w).length = C.gates.length := by
  rw [quot1Wires_eq_step]
  exact rangeSnoc_length _ C.gates.length

private theorem quot1Step_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w : Nat) (acc : List (List F)) (z : Nat)
    (hacc : ∀ u, (acc.getD u (zeroFVec C.gates.length)).length = C.gates.length) :
    (quot1Step C w acc z).length = C.gates.length := by
  unfold quot1Step
  cases C.gates[z]? with
  | none => simp [zeroFVec]
  | some g => cases g with
    | zero _ => simp [zeroFVec]
    | const _ => simp [zeroFVec]
    | var _ => simp [zeroFVec]
    | smul _ a => simp only [scaleFVec, List.length_map]; exact hacc a
    | add a b => simp only [addFVec, List.length_zipWith]; rw [hacc a, hacc b, min_self]
    | mul a b =>
        dsimp only
        have hrv_len : ∀ u, ((rVecWires C (some w)).getD u (zeroFVec C.gates.length)).length =
            C.gates.length := fun u => rVecWire_length C (some w) u
        by_cases ha : C.gateDeg a = 0
        · simp only [beq_iff_eq.mpr ha, ↓reduceIte, scaleFVec, List.length_map]; exact hacc b
        · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
          by_cases hb : C.gateDeg b = 0
          · simp only [beq_iff_eq.mpr hb, ↓reduceIte, scaleFVec, List.length_map]; exact hacc a
          · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte, addFVec, List.length_zipWith]
            have h1 : (if (C.gateDeg a == C.gateDeg w) then
                scaleFVec ((quot0Wires C w).getD a 0) ((rVecWires C (some w)).getD b
                  (zeroFVec C.gates.length)) else zeroFVec C.gates.length).length =
                C.gates.length := by
              split_ifs
              · simp only [scaleFVec, List.length_map]; exact hrv_len b
              · simp [zeroFVec]
            have h2 : (if (C.gateDeg b == C.gateDeg w) then
                scaleFVec ((quot0Wires C w).getD b 0) ((rVecWires C (some w)).getD a
                  (zeroFVec C.gates.length)) else zeroFVec C.gates.length).length =
                C.gates.length := by
              split_ifs
              · simp only [scaleFVec, List.length_map]; exact hrv_len a
              · simp [zeroFVec]
            rw [h1, h2, min_self]

private theorem quot1Wire_length {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (w z : Nat) :
    (quot1Wire C w z).length = C.gates.length := by
  by_cases hz : z < C.gates.length
  · induction z using Nat.strongRecOn with
    | ind z ih =>
        rw [quot1Wire_at C w hz]
        refine quot1Step_length C w _ z fun u => ?_
        by_cases hu : u < z
        · rw [quot1Wire_prefix_getD C w hu (le_of_lt hz)]
          exact ih u hu (lt_trans hu hz)
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [rangeSnoc_length]; omega)]
          simp [zeroFVec]
  · unfold quot1Wire
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [quot1Wires_length]; omega)]
    simp [zeroFVec]

/-- Exact specification of `quot1Wire`: when `1 ≤ C.gateDeg w` and `C.gateDeg z = C.gateDeg w + 1`,
`varVecToPoly C (quot1Wire C w z) = quotPoly C z w`. -/
theorem quot1Wire_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {w : Nat} (hw1 : 1 ≤ C.gateDeg w) :
    ∀ z < C.gates.length, C.gateDeg z = C.gateDeg w + 1 →
      varVecToPoly C (quot1Wire C w z) = quotPoly C z w := by
  have hWF' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro z hz hdz
  induction z using Nat.strongRecOn with
  | ind z ih =>
      obtain ⟨hgz, hdeg, _⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 z hz
      rw [quot1Wire_at C w hz]
      set q1acc := (List.range z).foldl (fun acc k => acc ++ [quot1Step C w acc k]) []
      unfold quot1Step
      have hzw : z ≠ w := fun he => by rw [he] at hdz; omega
      have hqp : quotPoly C z w = match C.gates[z] with
          | .zero _   => 0
          | .const _  => 0
          | .var _    => 0
          | .smul c a => MvPolynomial.C c * quotPoly C a w
          | .add a b  => quotPoly C a w + quotPoly C b w
          | .mul a b  =>
              (MvPolynomial.optionEquivLeft F (Fin n)
                (substSingle C w a * substSingle C w b)).coeff 1 := by
        unfold quotPoly
        rw [substSingle_at_gate C hWF w z hz]
        simp only [hzw, ↓reduceIte]
        cases C.gates[z] with
        | zero _ => simp
        | const c => simp [MvPolynomial.optionEquivLeft_C]
        | var i => simp [MvPolynomial.optionEquivLeft_X_some]
        | smul c a =>
            rw [map_mul, MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C_mul]
        | add a b => rw [map_add, Polynomial.coeff_add]
        | mul a b => rfl
      rw [List.getElem?_eq_getElem hz, hqp]
      cases hg : C.gates[z] with
      | zero _ => rw [varVecToPoly_zero]
      | const _ =>
          rw [hg] at hdeg
          change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w + 1 at hdz
          rw [hdeg] at hdz; simp only [HomogGate.degStep] at hdz; omega
      | var _ =>
          rw [hg] at hdeg
          change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w + 1 at hdz
          rw [hdeg] at hdz; simp only [HomogGate.degStep] at hdz; omega
      | smul c a =>
          dsimp only
          rw [hg] at hgz hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            decide_eq_true_eq] at hgz
          have ha : a < z := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
          have hda : C.gateDeg a = C.gateDeg w + 1 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 = C.gateDeg w + 1
            rw [← ha_eq.1]
            change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w + 1 at hdz
            rw [hdeg] at hdz; exact hdz
          rw [quot1Wire_prefix_getD C w ha (le_of_lt hz), varVecToPoly_scale,
            ih a ha (lt_trans ha hz) hda]
      | add a b =>
          dsimp only
          rw [hg] at hgz hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgz
          have ha : a < z := by omega
          have hb : b < z := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
          have hda : C.gateDeg a = C.gateDeg w + 1 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 = C.gateDeg w + 1
            rw [← ha_eq.1]
            change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w + 1 at hdz
            rw [hdeg] at hdz; exact hdz
          have hdb : C.gateDeg b = C.gateDeg w + 1 := by
            change (HomogArithDAG.degWires C.gates).getD b 0 = C.gateDeg w + 1
            rw [← hb_eq.1]
            have hab : (HomogArithDAG.degWires (C.gates.take z)).getD a 0 =
                (HomogArithDAG.degWires (C.gates.take z)).getD b 0 := hgz.2
            rw [← hab, ha_eq.1]; exact hda
          rw [quot1Wire_prefix_getD C w ha (le_of_lt hz),
            quot1Wire_prefix_getD C w hb (le_of_lt hz),
            varVecToPoly_add C _ _ (by rw [quot1Wire_length, quot1Wire_length]),
            ih a ha (lt_trans ha hz) hda, ih b hb (lt_trans hb hz) hdb]
      | mul a b =>
          dsimp only
          rw [hg] at hgz hdeg
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgz
          have ha : a < z := by omega
          have hb : b < z := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b (by simp [List.length_take]; omega)
          have hda_ge : 1 ≤ C.gateDeg a := by
            change 1 ≤ (HomogArithDAG.degWires C.gates).getD a 0
            rw [← ha_eq.1]; exact hgz.1.2
          have hdb_ge : 1 ≤ C.gateDeg b := by
            change 1 ≤ (HomogArithDAG.degWires C.gates).getD b 0
            rw [← hb_eq.1]; exact hgz.2
          have hdsum : C.gateDeg a + C.gateDeg b = C.gateDeg w + 1 := by
            change (HomogArithDAG.degWires C.gates).getD a 0 +
              (HomogArithDAG.degWires C.gates).getD b 0 = C.gateDeg w + 1
            rw [← ha_eq.1, ← hb_eq.1]
            change (HomogArithDAG.degWires C.gates).getD z 0 = C.gateDeg w + 1 at hdz
            rw [hdeg] at hdz; exact hdz
          have hda_ne : (C.gateDeg a == 0) = false := beq_false_of_ne (by omega)
          have hdb_ne : (C.gateDeg b == 0) = false := beq_false_of_ne (by omega)
          simp only [hda_ne, hdb_ne, Bool.false_eq_true, ↓reduceIte]
          have ht1_len : (if (C.gateDeg a == C.gateDeg w) then
              scaleFVec ((quot0Wires C w).getD a 0) ((rVecWires C (some w)).getD b
                (zeroFVec C.gates.length)) else zeroFVec C.gates.length).length =
              C.gates.length := by
            split_ifs
            · simp only [scaleFVec, List.length_map]
              exact rVecWire_length C (some w) b
            · simp [zeroFVec]
          have ht2_len : (if (C.gateDeg b == C.gateDeg w) then
              scaleFVec ((quot0Wires C w).getD b 0) ((rVecWires C (some w)).getD a
                (zeroFVec C.gates.length)) else zeroFVec C.gates.length).length =
              C.gates.length := by
            split_ifs
            · simp only [scaleFVec, List.length_map]
              exact rVecWire_length C (some w) a
            · simp [zeroFVec]
          have hcoeff_mul :
              (MvPolynomial.optionEquivLeft F (Fin n)
                (substSingle C w a * substSingle C w b)).coeff 1 =
              (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 1 *
                (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 0 +
              (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 1 *
                (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 0 := by
            rw [map_mul (MvPolynomial.optionEquivLeft F (Fin n)), Polynomial.coeff_mul,
              Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
              Finset.sum_singleton]
            simp only [Nat.zero_add]; ring
          have ht1_val :
              varVecToPoly C (if (C.gateDeg a == C.gateDeg w) then
                  scaleFVec ((quot0Wires C w).getD a 0) ((rVecWires C (some w)).getD b
                    (zeroFVec C.gates.length))
                else zeroFVec C.gates.length) =
              (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 1 *
                (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 0 := by
            by_cases haw : C.gateDeg a = C.gateDeg w
            · have hbw : C.gateDeg b = 1 := by omega
              simp only [beq_iff_eq.mpr haw, ↓reduceIte, varVecToPoly_scale]
              have hq : MvPolynomial.C ((quot0Wires C w).getD a 0) = quotPoly C a w :=
                quot0Wire_spec C hWF hw1 a (lt_trans ha hz) haw
              have hr : varVecToPoly C ((rVecWires C (some w)).getD b (zeroFVec C.gates.length)) =
                  (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 0 := by
                rw [optionEquivLeft_coeff_zero]
                exact rVecWire_spec C hWF (some w) b (lt_trans hb hz) hbw
              rw [hq, hr]; rfl
            · have hlt_a : C.gateDeg a < C.gateDeg w := by omega
              simp only [beq_false_of_ne haw, Bool.false_eq_true, ↓reduceIte, varVecToPoly_zero]
              have hq0 : (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 1 = 0 := by
                rw [substSingle_eq_rename_of_deg_lt C hWF (lt_trans ha hz) hlt_a]
                have hren : ∀ P : MvPolynomial (Fin n) F,
                    (MvPolynomial.optionEquivLeft F (Fin n) (MvPolynomial.rename some P)).coeff 1 =
                      0 := fun P => by
                  induction P using MvPolynomial.induction_on with
                  | C c => simp
                  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
                  | mul_X p i hp =>
                      rw [map_mul, MvPolynomial.rename_X, map_mul,
                        MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hp, zero_mul]
                exact hren _
              rw [hq0, zero_mul]
          have ht2_val :
              varVecToPoly C (if (C.gateDeg b == C.gateDeg w) then
                  scaleFVec ((quot0Wires C w).getD b 0) ((rVecWires C (some w)).getD a
                    (zeroFVec C.gates.length))
                else zeroFVec C.gates.length) =
              (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 1 *
                (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 0 := by
            by_cases hbw : C.gateDeg b = C.gateDeg w
            · have haw : C.gateDeg a = 1 := by omega
              simp only [beq_iff_eq.mpr hbw, ↓reduceIte, varVecToPoly_scale]
              have hq : MvPolynomial.C ((quot0Wires C w).getD b 0) = quotPoly C b w :=
                quot0Wire_spec C hWF hw1 b (lt_trans hb hz) hbw
              have hr : varVecToPoly C ((rVecWires C (some w)).getD a (zeroFVec C.gates.length)) =
                  (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w a)).coeff 0 := by
                rw [optionEquivLeft_coeff_zero]
                exact rVecWire_spec C hWF (some w) a (lt_trans ha hz) haw
              rw [hq, hr]; rfl
            · have hlt_b : C.gateDeg b < C.gateDeg w := by omega
              simp only [beq_false_of_ne hbw, Bool.false_eq_true, ↓reduceIte, varVecToPoly_zero]
              have hq0 : (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w b)).coeff 1 = 0 := by
                rw [substSingle_eq_rename_of_deg_lt C hWF (lt_trans hb hz) hlt_b]
                have hren : ∀ P : MvPolynomial (Fin n) F,
                    (MvPolynomial.optionEquivLeft F (Fin n) (MvPolynomial.rename some P)).coeff 1 =
                      0 := fun P => by
                  induction P using MvPolynomial.induction_on with
                  | C c => simp
                  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
                  | mul_X p i hp =>
                      rw [map_mul, MvPolynomial.rename_X, map_mul,
                        MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hp, zero_mul]
                exact hren _
              rw [hq0, zero_mul]
          rw [varVecToPoly_add C _ _ (ht1_len.trans ht2_len.symm), hcoeff_mul, ht1_val, ht2_val]

end PNP.VSBRBalancedCompilation
