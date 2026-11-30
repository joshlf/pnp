/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VSBRMainTheorem
import PNP.IdealProofSystemAndValiant

/-!
# Agrawal–Vinay / Koiran / Tavenas Depth-4 (`ΣΠΣΠ`) Algebraic Chasm

This module formalizes **Agrawal–Vinay** (*FOCS 2008*), **Koiran** (*TCS* 448:56–65, 2012), and
**Tavenas** (*MFCS 2013* / *Information & Computation* 240:2–11, 2015) **Chasm at Depth 4**,
collapsing any degree-`d`, size-`s` arithmetic circuit into an equivalent homogeneous depth-4
`ΣΠΣΠ^{[t]}` formula of size `s^{O(d/t + t)}` (and `2^{O(√d · log(s + d))}` at `t = ⌈√d⌉`):

1. **Depth-4 `ΣΠΣΠ` Arithmetic Circuits (`Section 1`):**
   - Formalizes `Depth4Monom`, `Depth4BotSum`, `Depth4TopGate`, and `Depth4SPSP` over any
     commutative semiring `F` and `n` variables `Fin n`, with explicit `topProdFanin`,
     `botProdFanin`, syntactic `size`, and homogeneous degree `IsHomogeneous d`.
2. **Parse-Tree Unrolling & Monomial Leaf Expansion (`Section 2`):**
   - Given a well-formed `BalancedHomogDAG F n` `B` (as produced by `vsbrCompile` in
     `PNP.VSBRMainTheorem`) and leaf threshold `t ≥ 1`, unrolls `B` down to wires of degree `≤ t`
     in `expandNodeToLeaves`, bounding the number of top-level summands by `(B.faninBound + 1) ^ (2 * d / t)`
     via the tree-branching potential `(e + 1) * (t + 1) ≤ max (t + 1) (2 * D)`, and expands
     degree-`≤ t` wires to homogeneous monomials (`expandNodeToMonoms`) of count `≤ (B.faninBound + 1) ^ (2 * t)`.
3. **Greedy Factor Grouping & Tavenas `ΣΠΣΠ^{[t]}` Compilation (`Section 3`):**
   - Merges adjacent small-degree leaves via `greedyGroupNodes` so every merged factor still has
     degree `≤ t` while adjacent pairs sum to `≥ t + 1`, yielding `topProdFanin ≤ 2 * d / t + 2`
     and `botProdFanin ≤ t` (`balancedHomog_to_depth4_chasm`).
4. **Main Depth-4 Chasm & Conditional `VP ≠ VNP` (`Section 4`):**
   - `tavenas_depth4_chasm`: homogeneous `Depth4SPSP` collapse for `ArithDAG F n` at arbitrary `t ≥ 1`.
   - `agrawal_vinay_tavenas_sqrt_chasm`: `t = max 1 (Nat.sqrt d)` yields `2^{O(√d · log(s + d))}` size.
   - `tavenas_nonhomog_depth4_chasm`: sums Strassen homogeneous components (`0 ≤ j ≤ d`) for
     arbitrary (possibly non-homogeneous) `ArithDAG`s of `totalDegree ≤ d`.
   - `chasm_at_depth4_implies_vp_ne_vnp`: any `2^{ω(√d · log d)}` homogeneous `ΣΠΣΠ^{[√d]}` lower
     bound for a homogeneous family in `InVNP F` implies `¬ InVP F P` and hence `VPNeVNP F`.
-/

namespace PNP.AgrawalVinayDepth4Chasm

open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem

/-! ## Section 1: Depth-4 `ΣΠΣΠ` Arithmetic Formulas -/

/-- A single bottom-layer product monomial `coeff * ∏_{v ∈ vars} X_v` in a `Depth4SPSP` formula. -/
structure Depth4Monom (F : Type) (n : Nat) where
  coeff : F
  vars : List (Fin n)

namespace Depth4Monom

/-- Formal polynomial `MvPolynomial (Fin n) F` represented by a `Depth4Monom`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (m : Depth4Monom F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C m.coeff * (m.vars.map MvPolynomial.X).prod

/-- Product fan-in (syntactic degree) `m.vars.length` of a `Depth4Monom`. -/
def deg {F : Type} {n : Nat} (m : Depth4Monom F n) : Nat :=
  m.vars.length

/-- Every `Depth4Monom` denotes a homogeneous polynomial of degree `m.vars.length`. -/
theorem toMvPoly_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (m : Depth4Monom F n) : m.toMvPoly.IsHomogeneous m.vars.length := by
  unfold toMvPoly
  have hprod : ∀ (vs : List (Fin n)),
      ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) F).IsHomogeneous vs.length := by
    intro vs
    induction vs with
    | nil => simpa using MvPolynomial.isHomogeneous_one (Fin n) F
    | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [Nat.add_comm]
        exact (MvPolynomial.isHomogeneous_X F v).mul ih
  simpa using (MvPolynomial.isHomogeneous_C _ m.coeff).mul (hprod m.vars)

end Depth4Monom

/-- A bottom `ΣΠ` subformula of syntactic degree `deg`: sum of `Depth4Monom`s. -/
structure Depth4BotSum (F : Type) (n : Nat) where
  deg : Nat
  terms : List (Depth4Monom F n)

namespace Depth4BotSum

/-- Formal polynomial `MvPolynomial (Fin n) F` denoted by a `Depth4BotSum`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (S : Depth4BotSum F n) : MvPolynomial (Fin n) F :=
  (S.terms.map Depth4Monom.toMvPoly).sum

/-- Maximum bottom product fan-in inside a single `Depth4BotSum`. -/
def botProdFanin {F : Type} {n : Nat} (S : Depth4BotSum F n) : Nat :=
  (S.terms.map (fun m => m.vars.length)).foldr max 0

/-- Homogeneity check for a `Depth4BotSum`: every monomial has exact degree `S.deg`. -/
def IsHomogeneous {F : Type} {n : Nat} (S : Depth4BotSum F n) : Prop :=
  ∀ m ∈ S.terms, m.vars.length = S.deg

/-- Every homogeneous `Depth4BotSum` denotes a homogeneous polynomial of degree `S.deg`. -/
theorem toMvPoly_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (S : Depth4BotSum F n) (hh : S.IsHomogeneous) :
    S.toMvPoly.IsHomogeneous S.deg := by
  unfold toMvPoly
  rcases S with ⟨d, ts⟩
  dsimp only [IsHomogeneous] at hh ⊢
  induction ts with
  | nil => exact MvPolynomial.isHomogeneous_zero _ _ d
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons]
      have hm : m.vars.length = d := hh m (by simp)
      have hms : ∀ m' ∈ ms, m'.vars.length = d := fun m' hm' => hh m' (by simp [hm'])
      exact (hm ▸ m.toMvPoly_isHomogeneous).add (ih hms)

end Depth4BotSum

/-- A single middle-layer product gate `coeff * ∏_{S ∈ factors} S` in a `Depth4SPSP` formula. -/
structure Depth4TopGate (F : Type) (n : Nat) where
  coeff : F
  factors : List (Depth4BotSum F n)

namespace Depth4TopGate

/-- Formal polynomial `MvPolynomial (Fin n) F` denoted by a `Depth4TopGate`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (g : Depth4TopGate F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C g.coeff * (g.factors.map Depth4BotSum.toMvPoly).prod

/-- Maximum bottom product fan-in across all factors of a `Depth4TopGate`. -/
def botProdFanin {F : Type} {n : Nat} (g : Depth4TopGate F n) : Nat :=
  (g.factors.map Depth4BotSum.botProdFanin).foldr max 0

/-- Syntactic homogeneity of a `Depth4TopGate` at degree `d`. -/
def IsHomogeneous {F : Type} {n : Nat} (g : Depth4TopGate F n) (d : Nat) : Prop :=
  (g.factors.map Depth4BotSum.deg).sum = d ∧ ∀ S ∈ g.factors, S.IsHomogeneous

end Depth4TopGate

/-- Depth-4 `ΣΠΣΠ` arithmetic circuit (`Depth4SPSP F n`): top sum of `Depth4TopGate`s. -/
structure Depth4SPSP (F : Type) (n : Nat) where
  gates : List (Depth4TopGate F n)

namespace Depth4SPSP

/-- Formal polynomial `MvPolynomial (Fin n) F` computed by a `Depth4SPSP` circuit. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : Depth4SPSP F n) : MvPolynomial (Fin n) F :=
  (C.gates.map Depth4TopGate.toMvPoly).sum

/-- Maximum top product fan-in (`Π`-arity below the root `Σ`) in `C`. -/
def topProdFanin {F : Type} {n : Nat} (C : Depth4SPSP F n) : Nat :=
  (C.gates.map fun g => g.factors.length).foldr max 0

/-- Maximum bottom product fan-in (`Π`-arity at the leaf layer) in `C`. -/
def botProdFanin {F : Type} {n : Nat} (C : Depth4SPSP F n) : Nat :=
  (C.gates.map Depth4TopGate.botProdFanin).foldr max 0

/-- Syntactic circuit size of `C`, counting root sum, top product gates, bottom sums, and
bottom monomial leaves. -/
def size {F : Type} {n : Nat} (C : Depth4SPSP F n) : Nat :=
  1 + C.gates.length +
    (C.gates.map fun g =>
      1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum

/-- Every `Depth4SPSP` has positive syntactic size (`1 ≤ C.size`). -/
theorem one_le_size {F : Type} {n : Nat} (C : Depth4SPSP F n) : 1 ≤ C.size := by
  unfold size; omega

/-- Syntactic homogeneity of `C : Depth4SPSP F n` at degree `d`. -/
def IsHomogeneous {F : Type} {n : Nat} (C : Depth4SPSP F n) (d : Nat) : Prop :=
  ∀ g ∈ C.gates, g.IsHomogeneous d

/-- Fan-in bound predicate asserting `C.topProdFanin ≤ a` and `C.botProdFanin ≤ b`. -/
def HasFaninBounds {F : Type} {n : Nat} (C : Depth4SPSP F n) (a b : Nat) : Prop :=
  C.topProdFanin ≤ a ∧ C.botProdFanin ≤ b

/-- Top-level sum (`Σ` concatenation) of two `Depth4SPSP` circuits. -/
def add {F : Type} {n : Nat} (A B : Depth4SPSP F n) : Depth4SPSP F n :=
  ⟨A.gates ++ B.gates⟩

/-- Formal polynomial of `A.add B` equals `A.toMvPoly + B.toMvPoly`. -/
theorem toMvPoly_add {F : Type} [CommSemiring F] {n : Nat} (A B : Depth4SPSP F n) :
    (A.add B).toMvPoly = A.toMvPoly + B.toMvPoly := by
  simp [add, toMvPoly, List.map_append, List.sum_append]

/-- Syntactic size of `A.add B` satisfies `(A.add B).size ≤ A.size + B.size`. -/
theorem size_add_le {F : Type} {n : Nat} (A B : Depth4SPSP F n) :
    (A.add B).size ≤ A.size + B.size := by
  simp only [add, size, List.length_append, List.map_append, List.sum_append]
  omega

private theorem foldr_max_append (xs ys : List Nat) :
    (xs ++ ys).foldr max 0 = max (xs.foldr max 0) (ys.foldr max 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons, ih, max_assoc]

/-- Top product fan-in of `A.add B` is `max A.topProdFanin B.topProdFanin`. -/
theorem topProdFanin_add {F : Type} {n : Nat} (A B : Depth4SPSP F n) :
    (A.add B).topProdFanin = max A.topProdFanin B.topProdFanin := by
  simp only [add, topProdFanin, List.map_append]
  exact foldr_max_append _ _

/-- Bottom product fan-in of `A.add B` is `max A.botProdFanin B.botProdFanin`. -/
theorem botProdFanin_add {F : Type} {n : Nat} (A B : Depth4SPSP F n) :
    (A.add B).botProdFanin = max A.botProdFanin B.botProdFanin := by
  simp only [add, botProdFanin, List.map_append]
  exact foldr_max_append _ _

/-- Top-level sum of a list of `Depth4SPSP` circuits. -/
def sumList {F : Type} {n : Nat} (cs : List (Depth4SPSP F n)) : Depth4SPSP F n :=
  ⟨cs.flatMap fun C => C.gates⟩

/-- Formal polynomial of `sumList cs` equals `(cs.map toMvPoly).sum`. -/
theorem toMvPoly_sumList {F : Type} [CommSemiring F] {n : Nat} (cs : List (Depth4SPSP F n)) :
    (sumList cs).toMvPoly = (cs.map toMvPoly).sum := by
  induction cs with
  | nil => simp [sumList, toMvPoly]
  | cons C cs ih =>
      simp only [sumList, List.flatMap_cons, toMvPoly, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- Size of `sumList cs` is bounded by `1 + (cs.map Depth4SPSP.size).sum`. -/
theorem size_sumList_le {F : Type} {n : Nat} (cs : List (Depth4SPSP F n)) :
    (sumList cs).size ≤ 1 + (cs.map size).sum := by
  induction cs with
  | nil => simp [sumList, size]
  | cons C cs ih =>
      simp only [sumList, size, List.flatMap_cons, List.length_append, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Top product fan-in of `sumList cs` is bounded by any upper bound on each element. -/
theorem topProdFanin_sumList_le {F : Type} {n : Nat} (cs : List (Depth4SPSP F n)) (a : Nat)
    (h : ∀ C ∈ cs, C.topProdFanin ≤ a) : (sumList cs).topProdFanin ≤ a := by
  induction cs with
  | nil => simp [sumList, topProdFanin]
  | cons C cs ih =>
      have hc := h C (by simp)
      have hcs := ih (fun C' hC' => h C' (by simp [hC']))
      simp only [sumList, topProdFanin, List.flatMap_cons, List.map_append, foldr_max_append] at hc hcs ⊢
      exact max_le hc hcs

/-- Bottom product fan-in of `sumList cs` is bounded by any upper bound on each element. -/
theorem botProdFanin_sumList_le {F : Type} {n : Nat} (cs : List (Depth4SPSP F n)) (b : Nat)
    (h : ∀ C ∈ cs, C.botProdFanin ≤ b) : (sumList cs).botProdFanin ≤ b := by
  induction cs with
  | nil => simp [sumList, botProdFanin]
  | cons C cs ih =>
      have hc := h C (by simp)
      have hcs := ih (fun C' hC' => h C' (by simp [hC']))
      simp only [sumList, botProdFanin, List.flatMap_cons, List.map_append, foldr_max_append] at hc hcs ⊢
      exact max_le hc hcs

end Depth4SPSP

/-! ## Section 2: `BalancedHomogDAG` Structural Inspection & Monomial Leaf Expansion -/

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
      rw [List.foldl_cons, foldl_snoc_len step xs (acc ++ [step acc x]), List.length_append,
        List.length_singleton, List.length_cons]
      omega

private theorem balNode_at_take {F : Type} [CommSemiring F] {n : Nat}
    (ns : List (BalNode F n)) (hval : BalancedHomogDAG.nodesValidFrom [] ns = true)
    (u : Nat) (hu : u < ns.length) :
    ns[u].valid (BalancedHomogDAG.degWires (ns.take u)) = true ∧
    (BalancedHomogDAG.degWires ns).getD u 0 = ns[u].deg ∧
    (BalancedHomogDAG.polyWires ns).getD u 0 =
      ns[u].evalPolyStep (BalancedHomogDAG.polyWires (ns.take u)) := by
  have hsp : ns = ns.take u ++ ns[u] :: ns.drop (u + 1) := by
    have h1 := List.take_append_drop u ns
    have h2 : ns.drop u = ns[u] :: ns.drop (u + 1) := List.drop_eq_getElem_cons hu
    rw [← h2]; exact h1.symm
  have hv := hval
  rw [hsp, BalancedHomogDAG.nodesValidFrom_append, Bool.and_eq_true] at hv
  have hv2 := hv.2
  simp only [BalancedHomogDAG.nodesValidFrom, Bool.and_eq_true] at hv2
  have hdg : BalancedHomogDAG.degWiresFrom [] (ns.take u) =
      BalancedHomogDAG.degWires (ns.take u) := rfl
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
  refine ⟨hv2.1, ?_, ?_⟩
  · exact htake_getD (fun _ (g : BalNode F n) => g.deg)
  · exact htake_getD BalNode.evalPolyStep

private theorem balNode_fanin_le_faninBound {F : Type} {n : Nat}
    (B : BalancedHomogDAG F n) {u : Nat} (hu : u < B.nodes.length) :
    B.nodes[u].fanin ≤ B.faninBound := by
  unfold BalancedHomogDAG.faninBound
  have hmem : B.nodes[u].fanin ∈ B.nodes.map BalNode.fanin := List.mem_map_of_mem (List.getElem_mem hu)
  have hle : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs x hx
    induction xs with
    | nil => cases hx
    | cons a as ih =>
        simp only [List.mem_cons, List.foldr_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (ih hx) (le_max_right _ _)
  exact hle _ _ hmem

private theorem balNode_getD_eq {F : Type} [Zero F] {n : Nat}
    (B : BalancedHomogDAG F n) {u : Nat} (hu : u < B.nodes.length) :
    B.nodes.getD u (.const 0) = B.nodes[u] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]

private theorem balNode_sumProds_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true)
    {u D : Nat} {ts : List (F × List Nat)}
    (hu : u < B.nodes.length) (hnode : B.nodes[u] = .sumProds D ts) :
    2 ≤ D ∧
    B.nodeDeg u = D ∧
    ts.length ≤ B.faninBound ∧
    (∀ t ∈ ts, t.2.length ≤ 7 ∧
      (∀ w ∈ t.2, w < u ∧ B.nodeDeg w ≤ D / 2) ∧
      (t.2.map B.nodeDeg).sum = D) ∧
    B.wirePoly u =
      (ts.map fun (c, cs) => MvPolynomial.C c * (cs.map B.wirePoly).prod).sum := by
  have hwf := hWF
  simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨hval, hdeg, hpol⟩ := balNode_at_take B.nodes hwf.1 u hu
  rw [hnode] at hval hdeg hpol
  simp only [BalNode.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    BalancedHomogDAG.degWires_length] at hval
  have htk_len : (B.nodes.take u).length = u := by simp [List.length_take]; omega
  rw [htk_len] at hval
  have hfan := balNode_fanin_le_faninBound B hu
  rw [hnode] at hfan
  simp only [BalNode.fanin] at hfan
  have htake_deg : ∀ w, w < u →
      (BalancedHomogDAG.degWires (B.nodes.take u)).getD w 0 = B.nodeDeg w := by
    intro w hw
    have hsp : B.nodes = B.nodes.take u ++ B.nodes.drop u := (List.take_append_drop u B.nodes).symm
    have hlt : w < (B.nodes.take u).length := by rw [htk_len]; exact hw
    change (BalancedHomogDAG.degWires (B.nodes.take u)).getD w 0 =
      (BalancedHomogDAG.degWires B.nodes).getD w 0
    conv_rhs => rw [hsp]
    exact (BalancedHomogDAG.degWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) hlt).symm
  have htake_pol : ∀ w, w < u →
      (BalancedHomogDAG.polyWires (B.nodes.take u)).getD w 0 = B.wirePoly w := by
    intro w hw
    have hsp : B.nodes = B.nodes.take u ++ B.nodes.drop u := (List.take_append_drop u B.nodes).symm
    have hlt : w < (B.nodes.take u).length := by rw [htk_len]; exact hw
    change (BalancedHomogDAG.polyWires (B.nodes.take u)).getD w 0 =
      (BalancedHomogDAG.polyWires B.nodes).getD w 0
    conv_rhs => rw [hsp]
    exact (BalancedHomogDAG.polyWires_getD_append_left (B.nodes.take u) (B.nodes.drop u) hlt).symm
  refine ⟨hval.1, hdeg, hfan, ?_, ?_⟩
  · intro t ht
    have ht_ok := hval.2 t ht
    refine ⟨ht_ok.1.1, fun w hw => ?_, ?_⟩
    · have hw_ok := ht_ok.1.2 w hw
      exact ⟨hw_ok.1, (htake_deg w hw_ok.1) ▸ hw_ok.2⟩
    · rw [← ht_ok.2]
      refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
      exact (htake_deg w (ht_ok.1.2 w hw).1).symm
  · change (BalancedHomogDAG.polyWires B.nodes).getD u 0 = _
    rw [hpol]
    simp only [BalNode.evalPolyStep]
    refine congrArg List.sum (List.map_congr_left fun (c, cs) hc => ?_)
    have hcs_ok := (hval.2 (c, cs) hc).1.2
    congr 2
    exact List.map_congr_left fun w hw => htake_pol w (hcs_ok w hw).1

/-- Product of two monomial term lists via Cartesian distribution. -/
def mulBotTermLists {F : Type} [Mul F] {n : Nat}
    (ts₁ ts₂ : List (Depth4Monom F n)) : List (Depth4Monom F n) :=
  ts₁.flatMap fun m₁ => ts₂.map fun m₂ => ⟨m₁.coeff * m₂.coeff, m₁.vars ++ m₂.vars⟩

/-- Product of a list of bottom monomial term lists. -/
def prodBotTermLists {F : Type} [One F] [Mul F] {n : Nat} :
    List (List (Depth4Monom F n)) → List (Depth4Monom F n)
  | [] => [⟨1, []⟩]
  | ts :: rest => mulBotTermLists ts (prodBotTermLists rest)

private theorem list_length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := hf x (by simp)
      have hxs := ih (fun y hy => hf y (by simp [hy]))
      omega

private theorem list_sum_flatten_map {α β : Type} [AddCommMonoid β]
    (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem mulBotTermLists_spec {F : Type} [CommSemiring F] {n : Nat}
    (ts₁ ts₂ : List (Depth4Monom F n)) (d₁ d₂ : Nat)
    (hd₁ : ∀ m ∈ ts₁, m.vars.length = d₁) (hd₂ : ∀ m ∈ ts₂, m.vars.length = d₂) :
    (mulBotTermLists ts₁ ts₂).length ≤ ts₁.length * ts₂.length ∧
    (∀ m ∈ mulBotTermLists ts₁ ts₂, m.vars.length = d₁ + d₂) ∧
    ((mulBotTermLists ts₁ ts₂).map Depth4Monom.toMvPoly).sum =
      (ts₁.map Depth4Monom.toMvPoly).sum * (ts₂.map Depth4Monom.toMvPoly).sum := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mulBotTermLists
    refine (list_length_flatMap_le ts₁ _ ts₂.length fun m₁ _ => ?_)
    simp
  · intro m hm
    simp only [mulBotTermLists, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hm
    simp only [List.length_append]
    rw [hd₁ m₁ hm₁, hd₂ m₂ hm₂]
  · unfold mulBotTermLists
    have hmap : ∀ (xs : List (Depth4Monom F n)),
        ((xs.flatMap fun m₁ => ts₂.map fun m₂ =>
            ({ coeff := m₁.coeff * m₂.coeff, vars := m₁.vars ++ m₂.vars } : Depth4Monom F n)).map
          Depth4Monom.toMvPoly).sum =
        (xs.map Depth4Monom.toMvPoly).sum * (ts₂.map Depth4Monom.toMvPoly).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons m₁ xs ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih, add_mul]
          congr 1
          clear ih hd₁ hd₂
          induction ts₂ with
          | nil => simp
          | cons m₂ ms ih2 =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              rw [ih2]
              congr 1
              simp only [Depth4Monom.toMvPoly, List.map_append, List.prod_append, map_mul]
              ring
    exact hmap ts₁

private theorem prodBotTermLists_spec {F : Type} [CommSemiring F] {n : Nat}
    (tss : List (List (Depth4Monom F n))) (ds : List Nat)
    (hlen : tss.length = ds.length)
    (hd : ∀ i, (hi : i < tss.length) → ∀ m ∈ tss[i], m.vars.length = ds.getD i 0) :
    (prodBotTermLists tss).length ≤ (tss.map List.length).prod ∧
    (∀ m ∈ prodBotTermLists tss, m.vars.length = ds.sum) ∧
    ((prodBotTermLists tss).map Depth4Monom.toMvPoly).sum =
      (tss.map fun ts => (ts.map Depth4Monom.toMvPoly).sum).prod := by
  induction tss generalizing ds with
  | nil =>
      cases ds with
      | nil => simp [prodBotTermLists, Depth4Monom.toMvPoly]
      | cons _ _ => simp at hlen
  | cons ts tss ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hhd : ∀ m ∈ ts, m.vars.length = d := hd 0 (by simp)
          have htl : ∀ i, (hi : i < tss.length) → ∀ m ∈ tss[i], m.vars.length = ds.getD i 0 := by
            intro i hi m hm
            exact hd (i + 1) (Nat.succ_lt_succ hi) m hm
          obtain ⟨ih_len, ih_deg, ih_pol⟩ := ih ds hlen htl
          obtain ⟨hm_len, hm_deg, hm_pol⟩ := mulBotTermLists_spec ts (prodBotTermLists tss) d ds.sum
            hhd ih_deg
          refine ⟨?_, hm_deg, ?_⟩
          · simp only [prodBotTermLists, List.map_cons, List.prod_cons]
            exact hm_len.trans (Nat.mul_le_mul_left _ ih_len)
          · simp only [prodBotTermLists, List.map_cons, List.prod_cons]
            rw [hm_pol, ih_pol]

/-- Expand a wire `u` of a `BalancedHomogDAG` into an explicit homogeneous list of `Depth4Monom`s
using recursion budget `fuel` (`B.nodeDeg u < fuel`). -/
def expandNodeToMonoms {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (B : BalancedHomogDAG F n) : Nat → Nat → List (Depth4Monom F n)
  | 0, _ => []
  | fuel + 1, u =>
      match B.nodes.getD u (.const 0) with
      | .const c => [⟨c, []⟩]
      | .linear terms => terms.map fun (c, i) => ⟨c, [i]⟩
      | .sumProds _ ts =>
          ts.flatMap fun (c, cs) =>
            (prodBotTermLists (cs.map (expandNodeToMonoms B fuel))).map fun m =>
              ⟨c * m.coeff, m.vars⟩

private def monomCountBound (Fb D : Nat) : Nat :=
  if D = 0 then 1 else Fb ^ (2 * D - 1)

private theorem monomCountBound_le_pow (Fb D : Nat) (hFb : 1 ≤ Fb) :
    monomCountBound Fb D ≤ Fb ^ (2 * D) := by
  unfold monomCountBound
  split_ifs with h0
  · subst h0; simp
  · exact Nat.pow_le_pow_right hFb (by omega)

private theorem monomCountBound_prod_le {Fb : Nat} (hFb : 1 ≤ Fb) :
    ∀ (ds : List Nat) (D : Nat),
      2 ≤ D →
      (∀ d ∈ ds, d ≤ D / 2) →
      ds.sum = D →
      (ds.map (monomCountBound Fb)).prod ≤ Fb ^ (2 * D - 2) := by
  have hgen : ∀ (ds : List Nat) (k : Nat),
      (ds.filter fun d => decide (1 ≤ d)).length = k →
      (ds.map (monomCountBound Fb)).prod ≤ Fb ^ (2 * ds.sum - k) := by
    intro ds
    induction ds with
    | nil =>
        intro k hk
        simp only [List.filter_nil, List.length_nil] at hk
        subst hk; simp
    | cons d ds ih =>
        intro k hk
        by_cases hd0 : d = 0
        · subst hd0
          simp only [List.filter_cons, decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true,
            ↓reduceIte] at hk
          have hih := ih k hk
          simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.zero_add]
          have h0 : monomCountBound Fb 0 = 1 := rfl
          rw [h0, Nat.one_mul]
          exact hih
        · have hk1 : 1 ≤ k := by
            have hd1 : 1 ≤ d := by omega
            simp only [List.filter_cons, decide_eq_true hd1, ↓reduceIte, List.length_cons] at hk
            omega
          have hk' : (ds.filter fun d => decide (1 ≤ d)).length = k - 1 := by
            have hd1 : 1 ≤ d := by omega
            simp only [List.filter_cons, decide_eq_true hd1, ↓reduceIte, List.length_cons] at hk
            omega
          have hih := ih (k - 1) hk'
          have hm : monomCountBound Fb d = Fb ^ (2 * d - 1) := by
            simp [monomCountBound, hd0]
          simp only [List.map_cons, List.prod_cons, List.sum_cons, hm]
          have hsub : k - 1 ≤ 2 * ds.sum := by
            have hsum : (ds.filter fun d => decide (1 ≤ d)).length ≤ ds.sum := by
              clear ih hih hm hk hk'
              induction ds with
              | nil => simp
              | cons a as iha =>
                  simp only [List.filter_cons, List.sum_cons]
                  split_ifs with ha
                  · simp only [decide_eq_true_eq] at ha; simp only [List.length_cons]; omega
                  · simp only [decide_eq_true_eq] at ha; omega
            omega
          calc Fb ^ (2 * d - 1) * (ds.map (monomCountBound Fb)).prod
              ≤ Fb ^ (2 * d - 1) * Fb ^ (2 * ds.sum - (k - 1)) := Nat.mul_le_mul_left _ hih
            _ = Fb ^ ((2 * d - 1) + (2 * ds.sum - (k - 1))) := (Nat.pow_add _ _ _).symm
            _ = Fb ^ (2 * (d + ds.sum) - k) := by
                congr 1; omega
  intro ds D hD2 hhalf hsum
  set k := (ds.filter fun d => decide (1 ≤ d)).length
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_le : k ≤ 1 := by omega
    have hsum_le : ds.sum ≤ D / 2 := by
      clear hgen hD2 hsum
      have hcount : ∀ (xs : List Nat),
          (∀ x ∈ xs, x ≤ D / 2) →
          (xs.filter fun d => decide (1 ≤ d)).length ≤ 1 →
          xs.sum ≤ D / 2 := by
        intro xs hxh hxk
        induction xs with
        | nil => simp
        | cons x xs ihx =>
            by_cases hx0 : x = 0
            · subst hx0
              simp only [List.filter_cons, decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true,
                ↓reduceIte] at hxk
              simp only [List.sum_cons, Nat.zero_add]
              exact ihx (fun y hy => hxh y (by simp [hy])) hxk
            · have hx1 : 1 ≤ x := by omega
              simp only [List.filter_cons, decide_eq_true hx1, ↓reduceIte,
                List.length_cons] at hxk
              have hrest0 : ∀ y ∈ xs, y = 0 := by
                intro y hy
                by_contra hy0
                have hy1 : 1 ≤ y := by omega
                have hmem : y ∈ xs.filter fun d => decide (1 ≤ d) := by
                  simp [List.mem_filter, hy, hy1]
                have hpos : 0 < (xs.filter fun d => decide (1 ≤ d)).length :=
                  List.length_pos_of_mem hmem
                omega
              have hxs0 : xs.sum = 0 := by
                clear hxh hxk ihx
                induction xs with
                | nil => simp
                | cons y ys ihy =>
                    simp only [List.sum_cons, hrest0 y (by simp), Nat.zero_add]
                    exact ihy (fun z hz => hrest0 z (by simp [hz]))
              simp only [List.sum_cons, hxs0, Nat.add_zero]
              exact hxh x (by simp)
      exact hcount ds hhalf hk_le
    omega
  refine (hgen ds k rfl).trans ?_
  rw [hsum]
  exact Nat.pow_le_pow_right hFb (by omega)

private theorem expandNodeToMonoms_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) :
    ∀ (fuel u : Nat), u < B.nodes.length → B.nodeDeg u < fuel →
      let ms := expandNodeToMonoms B fuel u
      ms.length ≤ monomCountBound (B.faninBound + 1) (B.nodeDeg u) ∧
      (∀ m ∈ ms, m.vars.length = B.nodeDeg u) ∧
      (ms.map Depth4Monom.toMvPoly).sum = B.wirePoly u
  | 0, u, _, hlt => by omega
  | fuel + 1, u, hu, hlt => by
      dsimp only
      unfold expandNodeToMonoms
      rw [balNode_getD_eq B hu]
      have hwf := hWF
      simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨hval, hdeg, hpol⟩ := balNode_at_take B.nodes hwf.1 u hu
      have hfan := balNode_fanin_le_faninBound B hu
      cases hnode : B.nodes[u] with
      | const c =>
          simp only [hnode, BalNode.deg] at hdeg
          simp only [hnode, BalNode.evalPolyStep] at hpol
          change (BalancedHomogDAG.degWires B.nodes).getD u 0 = 0 at hdeg
          change (BalancedHomogDAG.polyWires B.nodes).getD u 0 = MvPolynomial.C c at hpol
          have hdu : B.nodeDeg u = 0 := hdeg
          have hpu : B.wirePoly u = MvPolynomial.C c := hpol
          rw [hdu, hpu]
          refine ⟨by simp [monomCountBound], ?_, ?_⟩
          · intro m hm; simp at hm; subst hm; rfl
          · simp [Depth4Monom.toMvPoly]
      | linear terms =>
          simp only [hnode, BalNode.deg] at hdeg
          simp only [hnode, BalNode.fanin] at hfan
          simp only [hnode, BalNode.evalPolyStep] at hpol
          have hdu : B.nodeDeg u = 1 := hdeg
          have hpu : B.wirePoly u =
              (terms.map fun (c, i) => MvPolynomial.C c * MvPolynomial.X i).sum := hpol
          rw [hdu, hpu]
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_map]
            have hmb1 : monomCountBound (B.faninBound + 1) 1 = B.faninBound + 1 := by
              simp [monomCountBound]
            rw [hmb1]
            omega
          · intro m hm
            simp only [List.mem_map] at hm
            obtain ⟨⟨c, i⟩, _, rfl⟩ := hm
            rfl
          · simp only [List.map_map]
            congr 1
            refine List.map_congr_left fun ⟨c, i⟩ _ => ?_
            simp [Depth4Monom.toMvPoly]
      | sumProds D ts =>
          obtain ⟨hD2, hdu, hts_fan, hts_ok, hpu⟩ := balNode_sumProds_spec B hWF hu hnode
          rw [hdu, hpu]
          have hih_w : ∀ t ∈ ts, ∀ w ∈ t.2,
              let ms := expandNodeToMonoms B fuel w
              ms.length ≤ monomCountBound (B.faninBound + 1) (B.nodeDeg w) ∧
              (∀ m ∈ ms, m.vars.length = B.nodeDeg w) ∧
              (ms.map Depth4Monom.toMvPoly).sum = B.wirePoly w := by
            intro t ht w hw
            have hw_ok := (hts_ok t ht).2.1 w hw
            have hw_lt : w < B.nodes.length := lt_trans hw_ok.1 hu
            have hw_fuel : B.nodeDeg w < fuel := by omega
            exact expandNodeToMonoms_spec B hWF fuel w hw_lt hw_fuel
          refine ⟨?_, ?_, ?_⟩
          · have hper : ∀ t ∈ ts,
                ((prodBotTermLists (t.2.map (expandNodeToMonoms B fuel))).map fun m =>
                    ({ coeff := t.1 * m.coeff, vars := m.vars } : Depth4Monom F n)).length ≤
                  (B.faninBound + 1) ^ (2 * D - 2) := by
              intro ⟨c, cs⟩ hcs
              simp only [List.length_map]
              have hcs_ok := hts_ok (c, cs) hcs
              obtain ⟨hlen_p, _, _⟩ := prodBotTermLists_spec
                (cs.map (expandNodeToMonoms B fuel)) (cs.map B.nodeDeg) (by simp)
                fun i hi m hm => by
                  simp only [List.length_map] at hi
                  rw [List.getElem_map] at hm
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                  exact (hih_w (c, cs) hcs cs[i] (List.getElem_mem hi)).2.1 m hm
              refine hlen_p.trans ?_
              have hprod_le : ((cs.map (expandNodeToMonoms B fuel)).map List.length).prod ≤
                  ((cs.map B.nodeDeg).map (monomCountBound (B.faninBound + 1))).prod := by
                simp only [List.map_map]
                have hpt : ∀ (xs : List Nat), (∀ x ∈ xs, x ∈ cs) →
                    (xs.map fun w => (expandNodeToMonoms B fuel w).length).prod ≤
                    (xs.map fun w => monomCountBound (B.faninBound + 1) (B.nodeDeg w)).prod := by
                  intro xs hxs
                  induction xs with
                  | nil => simp
                  | cons x xs ihx =>
                      simp only [List.map_cons, List.prod_cons]
                      exact Nat.mul_le_mul
                        (hih_w (c, cs) hcs x (hxs x (by simp))).1
                        (ihx fun y hy => hxs y (by simp [hy]))
                exact hpt cs (fun _ hx => hx)
              refine hprod_le.trans ?_
              exact monomCountBound_prod_le (by omega) (cs.map B.nodeDeg) D hD2
                (fun d hd => by
                  simp only [List.mem_map] at hd
                  obtain ⟨w, hw, rfl⟩ := hd
                  exact (hcs_ok.2.1 w hw).2)
                hcs_ok.2.2
            refine (list_length_flatMap_le ts _ ((B.faninBound + 1) ^ (2 * D - 2)) hper).trans ?_
            have hD0 : D ≠ 0 := by omega
            simp only [monomCountBound, hD0, ↓reduceIte]
            calc ts.length * (B.faninBound + 1) ^ (2 * D - 2)
                ≤ (B.faninBound + 1) * (B.faninBound + 1) ^ (2 * D - 2) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = (B.faninBound + 1) ^ (1 + (2 * D - 2)) := by
                  rw [Nat.pow_add, Nat.pow_one]
              _ = (B.faninBound + 1) ^ (2 * D - 1) := by
                  congr 1; omega
          · intro m hm
            simp only [List.mem_flatMap, List.mem_map] at hm
            obtain ⟨⟨c, cs⟩, hcs, m', hm', rfl⟩ := hm
            have hcs_ok := hts_ok (c, cs) hcs
            obtain ⟨_, hdeg_p, _⟩ := prodBotTermLists_spec
              (cs.map (expandNodeToMonoms B fuel)) (cs.map B.nodeDeg) (by simp)
              fun i hi m'' hm'' => by
                simp only [List.length_map] at hi
                rw [List.getElem_map] at hm''
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                exact (hih_w (c, cs) hcs cs[i] (List.getElem_mem hi)).2.1 m'' hm''
            exact (hdeg_p m' hm').trans hcs_ok.2.2
          · dsimp only
            rw [List.map_flatMap, list_sum_flatten_map]
            congr 1
            refine List.map_congr_left fun ⟨c, cs⟩ hcs => ?_
            simp only [List.map_map]
            obtain ⟨_, _, hpol_p⟩ := prodBotTermLists_spec
              (cs.map (expandNodeToMonoms B fuel)) (cs.map B.nodeDeg) (by simp)
              fun i hi m'' hm'' => by
                simp only [List.length_map] at hi
                rw [List.getElem_map] at hm''
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                exact (hih_w (c, cs) hcs cs[i] (List.getElem_mem hi)).2.1 m'' hm''
            have hscale : ∀ (ms : List (Depth4Monom F n)),
                (ms.map (Depth4Monom.toMvPoly ∘ fun m =>
                  ({ coeff := c * m.coeff, vars := m.vars } : Depth4Monom F n))).sum =
                MvPolynomial.C c * (ms.map Depth4Monom.toMvPoly).sum := by
              intro ms
              induction ms with
              | nil => simp
              | cons m ms ihm =>
                  simp only [List.map_cons, List.sum_cons, Function.comp_apply,
                    Depth4Monom.toMvPoly, map_mul, mul_add]
                  rw [ihm]
                  ring
            rw [hscale, hpol_p]
            congr 1
            simp only [List.map_map]
            congr 1
            exact List.map_congr_left fun w hw => (hih_w (c, cs) hcs w hw).2.2

/-! ## Section 3: Unrolled Leaf Parse Trees & Greedy Factor Grouping (`ΣΠΣΠ^{[t]}`) -/

private def constCoeffOfBalNode {F : Type} [Zero F] {n : Nat} : BalNode F n → F
  | .const c => c
  | _ => 0

/-- Cartesian product of two lists of scalar-weighted leaf wire lists. -/
def mulLeafLists {F : Type} [Mul F] (ls₁ ls₂ : List (F × List Nat)) : List (F × List Nat) :=
  ls₁.flatMap fun (c₁, ws₁) => ls₂.map fun (c₂, ws₂) => (c₁ * c₂, ws₁ ++ ws₂)

/-- Cartesian product of a list of scalar-weighted leaf wire lists. -/
def prodLeafLists {F : Type} [One F] [Mul F] : List (List (F × List Nat)) → List (F × List Nat)
  | [] => [(1, [])]
  | ls :: rest => mulLeafLists ls (prodLeafLists rest)

private theorem mulLeafLists_spec {F : Type} [CommSemiring F] {n : Nat}
    (ls₁ ls₂ : List (F × List Nat)) (f : Nat → MvPolynomial (Fin n) F)
    (P₁ : List Nat → Prop) (P₂ : List Nat → Prop)
    (hP₁ : ∀ t ∈ ls₁, P₁ t.2) (hP₂ : ∀ t ∈ ls₂, P₂ t.2) :
    (mulLeafLists ls₁ ls₂).length ≤ ls₁.length * ls₂.length ∧
    (∀ t ∈ mulLeafLists ls₁ ls₂, ∃ a b, t.2 = a ++ b ∧ P₁ a ∧ P₂ b) ∧
    ((mulLeafLists ls₁ ls₂).map fun (c, ws) => MvPolynomial.C c * (ws.map f).prod).sum =
      ((ls₁.map fun (c, ws) => MvPolynomial.C c * (ws.map f).prod).sum) *
      ((ls₂.map fun (c, ws) => MvPolynomial.C c * (ws.map f).prod).sum) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mulLeafLists
    refine list_length_flatMap_le ls₁ _ ls₂.length fun t₁ _ => by simp
  · intro t ht
    simp only [mulLeafLists, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    exact ⟨t₁.2, t₂.2, rfl, hP₁ t₁ ht₁, hP₂ t₂ ht₂⟩
  · unfold mulLeafLists
    clear hP₁ hP₂
    induction ls₁ with
    | nil => simp
    | cons p₁ ls₁ ih =>
        rcases p₁ with ⟨c₁, ws₁⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih, add_mul]
        congr 1
        clear ih
        induction ls₂ with
        | nil => simp
        | cons p₂ ls₂ ih2 =>
            rcases p₂ with ⟨c₂, ws₂⟩
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [ih2]
            congr 1
            simp only [List.map_append, List.prod_append, map_mul]
            ring

private theorem prodLeafLists_eval_and_bounds {F : Type} [CommSemiring F] {n : Nat}
    (lss : List (List (F × List Nat))) (f : Nat → MvPolynomial (Fin n) F)
    (degOf : Nat → Nat) (P_ok : Nat → Prop) (targetDeg : List Nat)
    (hlen : lss.length = targetDeg.length)
    (hitem : ∀ i, (hi : i < lss.length) → ∀ t ∈ lss[i],
      (∀ w ∈ t.2, P_ok w) ∧ (t.2.map degOf).sum = targetDeg.getD i 0) :
    (prodLeafLists lss).length ≤ (lss.map List.length).prod ∧
    (∀ t ∈ prodLeafLists lss, (∀ w ∈ t.2, P_ok w) ∧ (t.2.map degOf).sum = targetDeg.sum) ∧
    ((prodLeafLists lss).map fun (c, ws) => MvPolynomial.C c * (ws.map f).prod).sum =
      (lss.map fun ls => (ls.map fun (c, ws) => MvPolynomial.C c * (ws.map f).prod).sum).prod := by
  induction lss generalizing targetDeg with
  | nil =>
      cases targetDeg with
      | nil => simp [prodLeafLists]
      | cons _ _ => simp at hlen
  | cons ls lss ih =>
      cases targetDeg with
      | nil => simp at hlen
      | cons d ds =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hhd : ∀ t ∈ ls, (∀ w ∈ t.2, P_ok w) ∧ (t.2.map degOf).sum = d := hitem 0 (by simp)
          have htl : ∀ i, (hi : i < lss.length) → ∀ t ∈ lss[i],
              (∀ w ∈ t.2, P_ok w) ∧ (t.2.map degOf).sum = ds.getD i 0 := fun i hi t ht =>
            hitem (i + 1) (Nat.succ_lt_succ hi) t ht
          obtain ⟨ih_len, ih_it, ih_pol⟩ := ih ds hlen htl
          obtain ⟨hm_len, hm_it, hm_pol⟩ := mulLeafLists_spec ls (prodLeafLists lss) f
            (fun ws => (∀ w ∈ ws, P_ok w) ∧ (ws.map degOf).sum = d)
            (fun ws => (∀ w ∈ ws, P_ok w) ∧ (ws.map degOf).sum = ds.sum)
            hhd ih_it
          refine ⟨?_, ?_, ?_⟩
          · simp only [prodLeafLists, List.map_cons, List.prod_cons]
            exact hm_len.trans (Nat.mul_le_mul_left _ ih_len)
          · intro t ht
            obtain ⟨a, b, heq, ha, hb⟩ := hm_it t ht
            rw [heq]
            refine ⟨fun w hw => ?_, ?_⟩
            · simp only [List.mem_append] at hw
              rcases hw with hw | hw
              · exact ha.1 w hw
              · exact hb.1 w hw
            · simp only [List.map_append, List.sum_append, List.sum_cons, ha.2, hb.2]
          · simp only [prodLeafLists, List.map_cons, List.prod_cons]
            rw [hm_pol, ih_pol]

/-- Unroll a `BalancedHomogDAG` node `u` down to leaves of degree `1 ≤ deg ≤ t`, folding degree-`0`
constants directly into the top scalar coefficient. -/
def expandNodeToLeaves {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (B : BalancedHomogDAG F n) (t : Nat) : Nat → Nat → List (F × List Nat)
  | 0, _ => []
  | fuel + 1, u =>
      if B.nodeDeg u = 0 then
        [(constCoeffOfBalNode (B.nodes.getD u (.const 0)), [])]
      else if B.nodeDeg u ≤ t then
        [(1, [u])]
      else
        match B.nodes.getD u (.const 0) with
        | .sumProds _ ts =>
            ts.flatMap fun (c, cs) =>
              (prodLeafLists (cs.map (expandNodeToLeaves B t fuel))).map fun (c', ws) =>
                (c * c', ws)
        | _ => []

private theorem expandNodeToLeaves_count_tree_step {t D : Nat} (ht : 1 ≤ t) (hDt : t < D)
    (ds : List Nat) (es : List Nat) (hlen : es.length = ds.length)
    (hhalf : ∀ d ∈ ds, d ≤ D / 2) (hsum : ds.sum = D)
    (hes : ∀ i, (hi : i < ds.length) →
      (ds[i] ≤ t → es.getD i 0 = 0) ∧
      (t < ds[i] → (es.getD i 0 + 1) * (t + 1) ≤ 2 * ds[i])) :
    (1 + es.sum + 1) * (t + 1) ≤ 2 * D := by
  have hpart : ∀ (xs ys : List Nat), ys.length = xs.length →
      (∀ i, (hi : i < xs.length) →
        (xs[i] ≤ t → ys.getD i 0 = 0) ∧ (t < xs[i] → (ys.getD i 0 + 1) * (t + 1) ≤ 2 * xs[i])) →
      (ys.sum + (xs.filter fun d => decide (t < d)).length) * (t + 1) ≤
        2 * (xs.filter fun d => decide (t < d)).sum := by
    intro xs
    induction xs with
    | nil =>
        intro ys hly _
        cases ys with
        | nil => simp
        | cons _ _ => simp at hly
    | cons x xs ih =>
        intro ys hly hy
        cases ys with
        | nil => simp at hly
        | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hly
            have hy0 := hy 0 (by simp)
            simp only [List.getElem_cons_zero, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, Option.getD_some] at hy0
            have hytl : ∀ i, (hi : i < xs.length) →
                (xs[i] ≤ t → ys.getD i 0 = 0) ∧
                (t < xs[i] → (ys.getD i 0 + 1) * (t + 1) ≤ 2 * xs[i]) := fun i hi =>
              hy (i + 1) (Nat.succ_lt_succ hi)
            have hih := ih ys hly hytl
            by_cases hx : t < x
            · have hyx := hy0.2 hx
              simp only [List.sum_cons, List.filter_cons, decide_eq_true hx, ↓reduceIte,
                List.length_cons]
              nlinarith
            · have hyx : y = 0 := hy0.1 (Nat.le_of_not_lt hx)
              have hfx : decide (t < x) = false := decide_eq_false hx
              simp only [List.sum_cons, List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte,
                hyx, Nat.zero_add]
              exact hih
  have hmain := hpart ds es hlen hes
  set k := (ds.filter fun d => decide (t < d)).length
  by_cases hk0 : k = 0
  · have hes0 : es.sum = 0 := by
      clear hpart hmain hhalf hsum hDt
      have hzero : ∀ (xs ys : List Nat), ys.length = xs.length →
          (∀ i, (hi : i < xs.length) → xs[i] ≤ t → ys.getD i 0 = 0) →
          (xs.filter fun d => decide (t < d)).length = 0 → ys.sum = 0 := by
        intro xs
        induction xs with
        | nil =>
            intro ys hly _ _
            cases ys with
            | nil => simp
            | cons _ _ => simp at hly
        | cons x xs ih =>
            intro ys hly hy hf
            cases ys with
            | nil => simp at hly
            | cons y ys =>
                simp only [List.length_cons, Nat.succ.injEq] at hly
                have hxle : x ≤ t := by
                  by_contra hlt
                  have hlt' : t < x := by omega
                  rw [List.filter_cons, decide_eq_true hlt'] at hf
                  simp at hf
                have hy0 : y = 0 := by
                  have := hy 0 (by simp) hxle
                  simpa using this
                have hfx : decide (t < x) = false := decide_eq_false (by omega)
                simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte] at hf
                have hys := ih ys hly (fun i hi => hy (i + 1) (Nat.succ_lt_succ hi)) hf
                simp [hy0, hys]
      exact hzero ds es hlen (fun i hi hd => (hes i hi).1 hd) hk0
    rw [hes0]
    nlinarith
  · by_cases hk1 : k = 1
    · have hfilt_sum : (ds.filter fun d => decide (t < d)).sum ≤ D / 2 := by
        clear hpart hmain hDt hsum
        have hsum1 : ∀ (xs : List Nat), (∀ x ∈ xs, x ≤ D / 2) →
            (xs.filter fun d => decide (t < d)).length = 1 →
            (xs.filter fun d => decide (t < d)).sum ≤ D / 2 := by
          intro xs hxh hlen1
          induction xs with
          | nil => simp at hlen1
          | cons x xs ihx =>
              by_cases hx : t < x
              · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte,
                  List.length_cons] at hlen1
                have hxs0 : xs.filter (fun d => decide (t < d)) = [] :=
                  List.eq_nil_of_length_eq_zero (by omega)
                simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, hxs0, List.sum_cons,
                  List.sum_nil, Nat.add_zero]
                exact hxh x (by simp)
              · have hfx : decide (t < x) = false := decide_eq_false hx
                simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte] at hlen1 ⊢
                exact ihx (fun y hy => hxh y (by simp [hy])) hlen1
        exact hsum1 ds hhalf hk1
      have hmem : ∃ d₀ ∈ ds, t < d₀ := by
        have hpos : 0 < (ds.filter fun d => decide (t < d)).length := by omega
        obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_length_pos hpos
        simp only [List.mem_filter, decide_eq_true_eq] at hd₀
        exact ⟨d₀, hd₀.1, hd₀.2⟩
      obtain ⟨d₀, hd₀_mem, hd₀_gt⟩ := hmem
      have hd₀_half := hhalf d₀ hd₀_mem
      have hD2 : 2 * (D / 2) ≤ D := by omega
      have h2t : 2 * (t + 1) ≤ D := by omega
      change (es.sum + k) * (t + 1) ≤ 2 * (ds.filter fun d => decide (t < d)).sum at hmain
      rw [hk1] at hmain
      nlinarith
    · have hk2 : 2 ≤ k := by omega
      have hfilt_le : (ds.filter fun d => decide (t < d)).sum ≤ ds.sum := by
        clear hpart hmain hhalf hsum hDt hk0 hk1 hk2 hlen hes
        induction ds with
        | nil => simp
        | cons x xs ihx =>
            by_cases hx : t < x
            · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.sum_cons]
              exact Nat.add_le_add_left ihx x
            · have hfx : decide (t < x) = false := decide_eq_false hx
              simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
              exact ihx.trans (Nat.le_add_left _ _)
      rw [hsum] at hfilt_le
      nlinarith

private theorem expandNodeToLeaves_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) (t : Nat) (ht : 1 ≤ t) :
    ∀ (fuel u : Nat), u < B.nodes.length → B.nodeDeg u < fuel →
      let ls := expandNodeToLeaves B t fuel u
      (∃ e : Nat,
        (B.nodeDeg u ≤ t → e = 0) ∧
        (t < B.nodeDeg u → (e + 1) * (t + 1) ≤ 2 * B.nodeDeg u) ∧
        ls.length ≤ (B.faninBound + 1) ^ e) ∧
      (∀ p ∈ ls,
        (∀ w ∈ p.2, w < B.nodes.length ∧ 1 ≤ B.nodeDeg w ∧ B.nodeDeg w ≤ t) ∧
        (p.2.map B.nodeDeg).sum = B.nodeDeg u) ∧
      (ls.map fun (c, ws) => MvPolynomial.C c * (ws.map B.wirePoly).prod).sum = B.wirePoly u
  | 0, u, _, hlt => by omega
  | fuel + 1, u, hu, hlt => by
      dsimp only
      unfold expandNodeToLeaves
      have hwf := hWF
      simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨hval, hdeg, hpol⟩ := balNode_at_take B.nodes hwf.1 u hu
      by_cases h0 : B.nodeDeg u = 0
      · simp only [h0, ↓reduceIte]
        rw [balNode_getD_eq B hu]
        have hconst : MvPolynomial.C (constCoeffOfBalNode B.nodes[u]) = B.wirePoly u := by
          cases hnode : B.nodes[u] with
          | const c =>
              simp only [hnode, BalNode.evalPolyStep] at hpol
              change B.wirePoly u = MvPolynomial.C c at hpol
              simpa [constCoeffOfBalNode] using hpol.symm
          | linear _ => simp only [hnode, BalNode.deg] at hdeg; change B.nodeDeg u = 1 at hdeg; omega
          | sumProds D ts =>
              obtain ⟨hD2, hdu, _⟩ := balNode_sumProds_spec B hWF hu hnode
              omega
        refine ⟨⟨0, fun _ => rfl, fun h => by omega, by simp⟩, ?_, ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp
          refine ⟨fun _ hw => by simp at hw, by simp⟩
        · simp [hconst]
      · by_cases hle : B.nodeDeg u ≤ t
        · simp only [h0, hle, ↓reduceIte]
          refine ⟨⟨0, fun _ => rfl, fun h => absurd hle (not_le_of_gt h), by simp⟩, ?_, ?_⟩
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp
            refine ⟨fun w hw => ?_, by simp⟩
            simp only [List.mem_singleton] at hw; subst hw
            exact ⟨hu, by omega, hle⟩
          · simp
        · simp only [h0, hle, ↓reduceIte]
          rw [balNode_getD_eq B hu]
          have hgt : t < B.nodeDeg u := by omega
          have hge2 : 2 ≤ B.nodeDeg u := by omega
          cases hnode : B.nodes[u] with
          | const _ => simp only [hnode, BalNode.deg] at hdeg; change B.nodeDeg u = 0 at hdeg; omega
          | linear _ => simp only [hnode, BalNode.deg] at hdeg; change B.nodeDeg u = 1 at hdeg; omega
          | sumProds D ts =>
              obtain ⟨hD2, hdu, hts_fan, hts_ok, hpu⟩ := balNode_sumProds_spec B hWF hu hnode
              have hih_w : ∀ q ∈ ts, ∀ w ∈ q.2,
                  let ls := expandNodeToLeaves B t fuel w
                  (∃ e : Nat,
                    (B.nodeDeg w ≤ t → e = 0) ∧
                    (t < B.nodeDeg w → (e + 1) * (t + 1) ≤ 2 * B.nodeDeg w) ∧
                    ls.length ≤ (B.faninBound + 1) ^ e) ∧
                  (∀ p ∈ ls,
                    (∀ w' ∈ p.2, w' < B.nodes.length ∧ 1 ≤ B.nodeDeg w' ∧ B.nodeDeg w' ≤ t) ∧
                    (p.2.map B.nodeDeg).sum = B.nodeDeg w) ∧
                  (ls.map fun (c, ws) => MvPolynomial.C c * (ws.map B.wirePoly).prod).sum =
                    B.wirePoly w := by
                intro q hq w hw
                have hw_ok := (hts_ok q hq).2.1 w hw
                have hw_lt : w < B.nodes.length := lt_trans hw_ok.1 hu
                have hw_fuel : B.nodeDeg w < fuel := by omega
                exact expandNodeToLeaves_spec B hWF t ht fuel w hw_lt hw_fuel
              have hper : ∀ q ∈ ts, ∃ eq : Nat,
                  (1 + eq + 1) * (t + 1) ≤ 2 * D ∧
                  ((prodLeafLists (q.2.map (expandNodeToLeaves B t fuel))).map fun (c', ws) =>
                      (q.1 * c', ws)).length ≤ (B.faninBound + 1) ^ eq := by
                intro q hq
                have hq_ok := hts_ok q hq
                have hex_e : ∀ w ∈ q.2, ∃ e : Nat,
                    (B.nodeDeg w ≤ t → e = 0) ∧
                    (t < B.nodeDeg w → (e + 1) * (t + 1) ≤ 2 * B.nodeDeg w) ∧
                    (expandNodeToLeaves B t fuel w).length ≤ (B.faninBound + 1) ^ e :=
                  fun w hw => (hih_w q hq w hw).1
                choose ef hef_le hef_gt hef_len using hex_e
                let efn (w : Nat) : Nat :=
                  if hw : w ∈ q.2 then ef w hw else 0
                let es := q.2.map efn
                have hes_bound : (1 + es.sum + 1) * (t + 1) ≤ 2 * D := by
                  refine expandNodeToLeaves_count_tree_step ht (hdu ▸ hgt) (q.2.map B.nodeDeg) es
                    (by simp [es]) (fun d hd => by
                      simp only [List.mem_map] at hd
                      obtain ⟨w, hw, rfl⟩ := hd
                      exact (hq_ok.2.1 w hw).2)
                    hq_ok.2.2 ?_
                  intro i hi
                  simp only [List.length_map] at hi
                  have hw : q.2[i] ∈ q.2 := List.getElem_mem hi
                  simp only [List.getElem_map, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
                    Option.getD_some, es, efn, ↓reduceDIte, hw]
                  exact ⟨hef_le _ hw, hef_gt _ hw⟩
                refine ⟨es.sum, hes_bound, ?_⟩
                simp only [List.length_map]
                obtain ⟨hlen_p, _, _⟩ := prodLeafLists_eval_and_bounds
                  (q.2.map (expandNodeToLeaves B t fuel)) B.wirePoly B.nodeDeg
                  (fun w' => w' < B.nodes.length ∧ 1 ≤ B.nodeDeg w' ∧ B.nodeDeg w' ≤ t)
                  (q.2.map B.nodeDeg) (by simp)
                  fun i hi p hp => by
                    simp only [List.length_map] at hi
                    rw [List.getElem_map] at hp
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                    exact (hih_w q hq q.2[i] (List.getElem_mem hi)).2.1 p hp
                refine hlen_p.trans ?_
                have hprod_le : ((q.2.map (expandNodeToLeaves B t fuel)).map List.length).prod ≤
                    ((q.2.map efn).map fun e => (B.faninBound + 1) ^ e).prod := by
                  simp only [List.map_map]
                  clear hes_bound hle hgt
                  have hpt : ∀ (ws : List Nat) (hws : ∀ w ∈ ws, w ∈ q.2),
                      (ws.map fun w => (expandNodeToLeaves B t fuel w).length).prod ≤
                      (ws.map fun w => (B.faninBound + 1) ^ efn w).prod := by
                    intro ws hws
                    induction ws with
                    | nil => simp
                    | cons w ws ihw =>
                        have hmem : w ∈ q.2 := hws w (by simp)
                        simp only [List.map_cons, List.prod_cons, efn, ↓reduceDIte, hmem]
                        exact Nat.mul_le_mul (hef_len w hmem) (ihw fun y hy => hws y (by simp [hy]))
                  exact hpt q.2 (fun _ hx => hx)
                refine hprod_le.trans ?_
                have hpow_prod : ∀ (ls : List Nat),
                    (ls.map fun e => (B.faninBound + 1) ^ e).prod = (B.faninBound + 1) ^ ls.sum := by
                  intro ls
                  induction ls with
                  | nil => simp
                  | cons e ls ihl => simp [ihl, Nat.pow_add]
                rw [hpow_prod]
              choose e_of he_bound he_len using hper
              let e_max : Nat :=
                ((ts.attach).map fun ⟨q, hq⟩ => e_of q hq).foldr max 0
              have he_max_bound : (1 + e_max + 1) * (t + 1) ≤ 2 * D := by
                have hm : ∀ (qs : List {q : F × List Nat // q ∈ ts}),
                    (∀ x ∈ qs, (1 + e_of x.1 x.2 + 1) * (t + 1) ≤ 2 * D) →
                    (1 + (qs.map fun x => e_of x.1 x.2).foldr max 0 + 1) * (t + 1) ≤ 2 * D := by
                  intro qs hqs
                  induction qs with
                  | nil =>
                      simp only [List.map_nil, List.foldr_nil, Nat.add_zero]
                      have hdt : t + 1 ≤ D := by omega
                      nlinarith
                  | cons x xs ihx =>
                      simp only [List.map_cons, List.foldr_cons]
                      have hx := hqs x (by simp)
                      have hxs := ihx (fun y hy => hqs y (by simp [hy]))
                      by_cases hle_m : e_of x.1 x.2 ≤ (xs.map fun y => e_of y.1 y.2).foldr max 0
                      · rw [max_eq_right hle_m]; exact hxs
                      · rw [max_eq_left (Nat.le_of_not_ge hle_m)]; exact hx
                exact hm ts.attach (fun x _ => he_bound x.1 x.2)
              refine ⟨⟨1 + e_max, fun hle' => False.elim hle',
                  fun _ => by rwa [hdu], ?_⟩, ?_, ?_⟩
              · refine (list_length_flatMap_le ts _ ((B.faninBound + 1) ^ e_max) fun q hq => ?_).trans ?_
                · refine (he_len q hq).trans ?_
                  refine Nat.pow_le_pow_right (by omega) ?_
                  have hle_fold : ∀ (xs : List {q : F × List Nat // q ∈ ts})
                      (x : {q : F × List Nat // q ∈ ts}),
                      x ∈ xs → e_of x.1 x.2 ≤ (xs.map fun y => e_of y.1 y.2).foldr max 0 := by
                    intro xs x hx
                    induction xs with
                    | nil => cases hx
                    | cons y ys ihy =>
                        simp only [List.mem_cons, List.map_cons, List.foldr_cons] at hx ⊢
                        rcases hx with rfl | hx
                        · exact le_max_left _ _
                        · exact le_trans (ihy hx) (le_max_right _ _)
                  exact hle_fold ts.attach ⟨q, hq⟩ (List.mem_attach ts ⟨q, hq⟩)
                · calc ts.length * (B.faninBound + 1) ^ e_max
                      ≤ (B.faninBound + 1) * (B.faninBound + 1) ^ e_max :=
                        Nat.mul_le_mul_right _ (by omega)
                    _ = (B.faninBound + 1) ^ (1 + e_max) := by
                        rw [Nat.pow_add, Nat.pow_one]
              · intro p hp
                simp only [List.mem_flatMap, List.mem_map] at hp
                obtain ⟨⟨c, cs⟩, hcs, p', hp', rfl⟩ := hp
                have hcs_ok := hts_ok (c, cs) hcs
                obtain ⟨_, hitem_p, _⟩ := prodLeafLists_eval_and_bounds
                  (cs.map (expandNodeToLeaves B t fuel)) B.wirePoly B.nodeDeg
                  (fun w' => w' < B.nodes.length ∧ 1 ≤ B.nodeDeg w' ∧ B.nodeDeg w' ≤ t)
                  (cs.map B.nodeDeg) (by simp)
                  fun i hi q' hq' => by
                    simp only [List.length_map] at hi
                    rw [List.getElem_map] at hq'
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                    exact (hih_w (c, cs) hcs cs[i] (List.getElem_mem hi)).2.1 q' hq'
                have hi_p := hitem_p p' hp'
                exact ⟨hi_p.1, hi_p.2.trans (hcs_ok.2.2.trans hdu.symm)⟩
              · dsimp only
                rw [List.map_flatMap, list_sum_flatten_map, hpu]
                congr 1
                refine List.map_congr_left fun ⟨c, cs⟩ hcs => ?_
                simp only [List.map_map]
                obtain ⟨_, _, hpol_p⟩ := prodLeafLists_eval_and_bounds
                  (cs.map (expandNodeToLeaves B t fuel)) B.wirePoly B.nodeDeg
                  (fun w' => w' < B.nodes.length ∧ 1 ≤ B.nodeDeg w' ∧ B.nodeDeg w' ≤ t)
                  (cs.map B.nodeDeg) (by simp)
                  fun i hi q' hq' => by
                    simp only [List.length_map] at hi
                    rw [List.getElem_map] at hq'
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
                    exact (hih_w (c, cs) hcs cs[i] (List.getElem_mem hi)).2.1 q' hq'
                have hscale : ∀ (ps : List (F × List Nat)),
                    (ps.map ((fun (x : F × List Nat) =>
                        MvPolynomial.C x.1 * (x.2.map B.wirePoly).prod) ∘
                      fun (c', ws) => (c * c', ws))).sum =
                    MvPolynomial.C c *
                      (ps.map fun (c', ws) => MvPolynomial.C c' * (ws.map B.wirePoly).prod).sum := by
                  intro ps
                  induction ps with
                  | nil => simp
                  | cons p' ps ihp =>
                      rcases p' with ⟨c', ws⟩
                      simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_mul, mul_add]
                      rw [ihp]; ring
                rw [hscale, hpol_p]
                congr 1
                simp only [List.map_map]
                congr 1
                exact List.map_congr_left fun w hw => (hih_w (c, cs) hcs w hw).2.2

/-- Greedy adjacent grouping of factor indices so every group has degree sum `≤ t` and every
pair of adjacent groups sums to `≥ t + 1`. -/
def greedyGroupAux (degOf : Nat → Nat) (t : Nat) :
    List Nat → Nat → List Nat → List (List Nat)
  | [], _, cur => if cur.isEmpty then [] else [cur]
  | w :: rest, curDeg, cur =>
      if cur.isEmpty then
        greedyGroupAux degOf t rest (degOf w) [w]
      else if curDeg + degOf w ≤ t then
        greedyGroupAux degOf t rest (curDeg + degOf w) (cur ++ [w])
      else
        cur :: greedyGroupAux degOf t rest (degOf w) [w]

/-- Greedy factor grouping entry point for a list of leaf node indices `ws`. -/
def greedyGroupNodes (degOf : Nat → Nat) (t : Nat) (ws : List Nat) : List (List Nat) :=
  greedyGroupAux degOf t ws 0 []

private theorem greedyGroupAux_spec {R : Type} [CommSemiring R]
    (degOf : Nat → Nat) (f : Nat → R) (t : Nat) (ht : 1 ≤ t) :
    ∀ (ws : List Nat) (curDeg : Nat) (cur : List Nat),
      (∀ w ∈ ws, 1 ≤ degOf w ∧ degOf w ≤ t) →
      ((cur = [] ∧ curDeg = 0) ∨
        (cur ≠ [] ∧ 1 ≤ curDeg ∧ curDeg ≤ t ∧ curDeg = (cur.map degOf).sum)) →
      let gs := greedyGroupAux degOf t ws curDeg cur
      (∀ grp ∈ gs, grp ≠ [] ∧ 1 ≤ (grp.map degOf).sum ∧ (grp.map degOf).sum ≤ t) ∧
      (∀ grp ∈ gs, ∀ w ∈ grp, w ∈ cur ++ ws) ∧
      (gs.map fun grp => (grp.map f).prod).prod =
        (cur.map f).prod * (ws.map f).prod ∧
      (gs.map fun grp => (grp.map degOf).sum).sum = curDeg + (ws.map degOf).sum ∧
      (∀ i, (hi : i + 1 < gs.length) →
        t + 1 ≤ (gs[i].map degOf).sum + (gs[i + 1].map degOf).sum)
  | [], curDeg, cur, _, hcur => by
      dsimp only [greedyGroupAux]
      rcases hcur with ⟨rfl, rfl⟩ | ⟨hne, h1, hle, hsum⟩
      · simp
      · have hne' : cur.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro grp hg; simp at hg; subst hg; exact ⟨hne, hsum ▸ h1, hsum ▸ hle⟩
        · intro grp hg w hw; simp at hg; subst hg; simpa using hw
        · simp
        · simp [hsum]
        · intro i hi; simp at hi
  | w :: rest, curDeg, cur, hws, hcur => by
      have hw := hws w (by simp)
      have hrest : ∀ u ∈ rest, 1 ≤ degOf u ∧ degOf u ≤ t := fun u hu => hws u (by simp [hu])
      dsimp only [greedyGroupAux]
      rcases hcur with ⟨rfl, rfl⟩ | ⟨hne, h1, hle, hsum⟩
      · simp only [List.isEmpty_nil, ↓reduceIte]
        have hrec := greedyGroupAux_spec degOf f t ht rest (degOf w) [w] hrest
          (Or.inr ⟨by simp, hw.1, hw.2, by simp⟩)
        refine ⟨hrec.1, ?_, ?_, ?_, hrec.2.2.2.2⟩
        · intro grp hg u hu
          have := hrec.2.1 grp hg u hu
          simpa using this
        · simpa [mul_assoc] using hrec.2.2.1
        · simpa [Nat.add_assoc] using hrec.2.2.2.1
      · have hne' : cur.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        by_cases hfit : curDeg + degOf w ≤ t
        · simp only [hfit, ↓reduceIte]
          have hrec := greedyGroupAux_spec degOf f t ht rest (curDeg + degOf w) (cur ++ [w]) hrest
            (Or.inr ⟨by simp, by omega, hfit, by simp [hsum]⟩)
          refine ⟨hrec.1, ?_, ?_, ?_, hrec.2.2.2.2⟩
          · intro grp hg u hu
            have := hrec.2.1 grp hg u hu
            simpa [List.append_assoc] using this
          · simpa [List.map_append, List.prod_append, mul_assoc] using hrec.2.2.1
          · simpa [Nat.add_assoc] using hrec.2.2.2.1
        · simp only [hfit, ↓reduceIte]
          have hrec := greedyGroupAux_spec degOf f t ht rest (degOf w) [w] hrest
            (Or.inr ⟨by simp, hw.1, hw.2, by simp⟩)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro grp hg
            simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · exact ⟨hne, hsum ▸ h1, hsum ▸ hle⟩
            · exact hrec.1 grp hg
          · intro grp hg u hu
            simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · simp [hu]
            · have := hrec.2.1 grp hg u hu
              simp only [List.singleton_append, List.mem_cons] at this
              simp only [List.mem_cons, List.mem_append]
              rcases this with rfl | hu'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hu')
          · simp only [List.map_cons, List.prod_cons]
            rw [hrec.2.2.1]
            simp
          · simp only [List.map_cons, List.sum_cons]
            rw [hrec.2.2.2.1, hsum]
          · intro i hi
            cases i with
            | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                cases rest with
                | nil =>
                    simp [greedyGroupAux, hsum] at hfit ⊢; omega
                | cons w' rest' =>
                    have hw' := hrest w' (by simp)
                    dsimp only [greedyGroupAux]
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                      List.singleton_append]
                    by_cases hfit2 : degOf w + degOf w' ≤ t
                    · simp only [hfit2, ↓reduceIte]
                      have hfirst_ge : ∀ (rs : List Nat) (d₀ : Nat) (c₀ : List Nat),
                          (c₀ ≠ [] ∧ d₀ = (c₀.map degOf).sum) →
                          (∀ u ∈ rs, 1 ≤ degOf u ∧ degOf u ≤ t) →
                          (greedyGroupAux degOf t rs d₀ c₀) ≠ [] ∧
                          d₀ ≤ (((greedyGroupAux degOf t rs d₀ c₀).headD []).map degOf).sum := by
                        intro rs
                        induction rs with
                        | nil =>
                            intro d₀ c₀ hc₀ _
                            have hc0' : c₀.isEmpty = false := List.isEmpty_eq_false_iff.mpr hc₀.1
                            simp [greedyGroupAux, hc0', hc₀.2]
                        | cons u us ihu =>
                            intro d₀ c₀ hc₀ hrs
                            have hu' := hrs u (by simp)
                            have hc0' : c₀.isEmpty = false := List.isEmpty_eq_false_iff.mpr hc₀.1
                            dsimp only [greedyGroupAux]
                            simp only [hc0', Bool.false_eq_true, ↓reduceIte]
                            by_cases huf : d₀ + degOf u ≤ t
                            · simp only [huf, ↓reduceIte]
                              have := ihu (d₀ + degOf u) (c₀ ++ [u])
                                ⟨by simp, by simp [hc₀.2]⟩ (fun z hz => hrs z (by simp [hz]))
                              exact ⟨this.1, Nat.le_trans (Nat.le_add_right d₀ _) this.2⟩
                            · simp only [huf, ↓reduceIte]
                              exact ⟨by simp, by simp [hc₀.2]⟩
                      have hne_rec : greedyGroupAux degOf t rest' (degOf w + degOf w') [w, w'] ≠ [] :=
                        (hfirst_ge rest' (degOf w + degOf w') [w, w']
                          ⟨by simp, by simp⟩ (fun u hu => hrest u (by simp [hu]))).1
                      have hhead_ge := (hfirst_ge rest' (degOf w + degOf w') [w, w']
                        ⟨by simp, by simp⟩ (fun u hu => hrest u (by simp [hu]))).2
                      set xs := greedyGroupAux degOf t rest' (degOf w + degOf w') [w, w']
                      have hpos_rec : 0 < xs.length := List.length_pos_of_ne_nil hne_rec
                      have hhead_eq : ∀ (ls : List (List Nat)) (hne : ls ≠ []),
                          ls[0]'(List.length_pos_of_ne_nil hne) = ls.headD [] := fun ls hne => by
                        cases ls with
                        | nil => exact absurd rfl hne
                        | cons y ys => rfl
                      change t + 1 ≤ (List.map degOf cur).sum + (List.map degOf (xs[0]'hpos_rec)).sum
                      rw [hhead_eq xs hne_rec, ← hsum]
                      omega
                    · simp only [hfit2, ↓reduceIte, List.getElem_cons_zero, List.map_singleton,
                        List.sum_singleton]
                      rw [← hsum]; omega
            | succ j =>
                simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
                exact hrec.2.2.2.2 j hi

private theorem list_adj_pair_sum_bound (xs : List Nat) (B : Nat)
    (hB : ∀ i, i + 1 < xs.length → B ≤ xs[i]! + xs[i + 1]!) :
    (xs.length / 2) * B ≤ xs.sum := by
  match xs with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
      have h0 : B ≤ x + y := by simpa using hB 0 (by simp)
      have hrest : ∀ i, i + 1 < rest.length → B ≤ rest[i]! + rest[i + 1]! := by
        intro i hi
        have := hB (i + 2) (by simp; omega)
        simpa [Nat.add_assoc] using this
      have ih := list_adj_pair_sum_bound rest B hrest
      simp only [List.length_cons, List.sum_cons]
      have hdiv : (rest.length + 2) / 2 = rest.length / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, Nat.one_mul]
      omega

private theorem greedyGroupNodes_length_le (degOf : Nat → Nat) (t : Nat) (ht : 1 ≤ t)
    (ws : List Nat) (hws : ∀ w ∈ ws, 1 ≤ degOf w ∧ degOf w ≤ t) :
    let gs := greedyGroupNodes degOf t ws
    gs.length ≤ 2 * (ws.map degOf).sum / t + 2 := by
  have hspec := greedyGroupAux_spec degOf (fun _ => (1 : Nat)) t ht ws 0 [] hws (Or.inl ⟨rfl, rfl⟩)
  dsimp only at hspec
  set gs := greedyGroupNodes degOf t ws
  have hds := hspec.2.2.2.1
  have hadj := hspec.2.2.2.2
  have hpair : (gs.length / 2) * (t + 1) ≤ (ws.map degOf).sum := by
    rw [Nat.zero_add] at hds
    dsimp only [gs, greedyGroupNodes] at hds hadj ⊢
    rw [← hds]
    let gs0 := greedyGroupAux degOf t ws 0 []
    let sums := gs0.map fun grp => (grp.map degOf).sum
    have hbd := list_adj_pair_sum_bound sums (t + 1) fun i hi => by
      have hi' : i + 1 < gs0.length := by simpa [sums] using hi
      have hi0 : i < gs0.length := by omega
      have hget0 : sums[i]! = (gs0[i].map degOf).sum := by
        simp [sums, hi0]
      have hget1 : sums[i + 1]! = (gs0[i + 1].map degOf).sum := by
        simp [sums, hi']
      rw [hget0, hget1]
      exact hadj i hi'
    have hlen_sums : sums.length = gs0.length := by simp [sums]
    change gs0.length / 2 * (t + 1) ≤ sums.sum
    rw [← hlen_sums]
    exact hbd
  have hdiv : gs.length / 2 ≤ (ws.map degOf).sum / (t + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hpair
  have hmono : (ws.map degOf).sum / (t + 1) ≤ (ws.map degOf).sum / t :=
    Nat.div_le_div_left (by omega) ht
  have h2div : 2 * ((ws.map degOf).sum / t) ≤ 2 * (ws.map degOf).sum / t := by
    refine (Nat.le_div_iff_mul_le ht).mpr ?_
    have hdm : t * ((ws.map degOf).sum / t) ≤ (ws.map degOf).sum := Nat.mul_div_le _ t
    nlinarith
  omega

/-- Convert a grouped list of leaf wire indices into a homogeneous `Depth4BotSum F n`. -/
def leafGroupToBotSum {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (B : BalancedHomogDAG F n) (t : Nat) (grp : List Nat) : Depth4BotSum F n :=
  ⟨(grp.map B.nodeDeg).sum, prodBotTermLists (grp.map (expandNodeToMonoms B (t + 1)))⟩

private theorem leafGroupToBotSum_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) (t : Nat) (_ht : 1 ≤ t)
    (grp : List Nat) (hgrp : ∀ w ∈ grp, w < B.nodes.length ∧ 1 ≤ B.nodeDeg w ∧ B.nodeDeg w ≤ t)
    (hsum_le : (grp.map B.nodeDeg).sum ≤ t) :
    let S := leafGroupToBotSum B t grp
    S.deg ≤ t ∧
    S.IsHomogeneous ∧
    S.botProdFanin ≤ t ∧
    S.terms.length ≤ (B.faninBound + 1) ^ (2 * S.deg) ∧
    S.toMvPoly = (grp.map B.wirePoly).prod := by
  dsimp only
  unfold leafGroupToBotSum
  set ts := grp.map (expandNodeToMonoms B (t + 1))
  have hitem : ∀ i, (hi : i < ts.length) →
      ∀ m ∈ ts[i], m.vars.length = (grp.map B.nodeDeg).getD i 0 := by
    intro i hi m hm
    have hi' : i < grp.length := by simpa [ts] using hi
    have hm' : m ∈ expandNodeToMonoms B (t + 1) grp[i] := by
      simpa [ts] using hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
    have hw := hgrp grp[i] (List.getElem_mem hi')
    exact (expandNodeToMonoms_spec B hWF (t + 1) grp[i] hw.1 (by omega)).2.1 m hm'
  obtain ⟨hlen_p, hdeg_p, hpol_p⟩ := prodBotTermLists_spec
    (grp.map (expandNodeToMonoms B (t + 1))) (grp.map B.nodeDeg) (by simp) hitem
  refine ⟨hsum_le, hdeg_p, ?_, ?_, ?_⟩
  · unfold Depth4BotSum.botProdFanin
    have hfold : ∀ (ms : List (Depth4Monom F n)),
        (∀ m ∈ ms, m.vars.length = (grp.map B.nodeDeg).sum) →
        (ms.map fun m => m.vars.length).foldr max 0 ≤ t := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons m ms ihm =>
          simp only [List.map_cons, List.foldr_cons]
          have hm := hms m (by simp)
          exact max_le (by omega) (ihm fun m' hm' => hms m' (by simp [hm']))
    exact hfold _ hdeg_p
  · refine hlen_p.trans ?_
    have hprod_le : ((grp.map (expandNodeToMonoms B (t + 1))).map List.length).prod ≤
        ((grp.map B.nodeDeg).map fun d => (B.faninBound + 1) ^ (2 * d)).prod := by
      simp only [List.map_map]
      clear hlen_p hdeg_p hpol_p hitem hsum_le
      induction grp with
      | nil => simp
      | cons w ws ih =>
          have hw := hgrp w (by simp)
          have hm := (expandNodeToMonoms_spec B hWF (t + 1) w hw.1 (by omega)).1
          have hmb := hm.trans (monomCountBound_le_pow (B.faninBound + 1) (B.nodeDeg w) (by omega))
          simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_le_mul hmb (ih fun u hu => hgrp u (by simp [hu]))
    refine hprod_le.trans ?_
    have hpow_list : ∀ (ds : List Nat),
        (ds.map fun d => (B.faninBound + 1) ^ (2 * d)).prod ≤
          (B.faninBound + 1) ^ (2 * ds.sum) := by
      intro ds
      induction ds with
      | nil => simp
      | cons d ds ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add, Nat.pow_add]
          exact Nat.mul_le_mul_left _ ih
    exact hpow_list (grp.map B.nodeDeg)
  · unfold Depth4BotSum.toMvPoly
    rw [hpol_p]
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hwk := hgrp w hw
    exact (expandNodeToMonoms_spec B hWF (t + 1) w hwk.1 (by omega)).2.2

/-- Compile a well-formed `BalancedHomogDAG F n` with threshold `t ≥ 1` into an equivalent
homogeneous `Depth4SPSP F n` formula with `topProdFanin ≤ 2 * B.degree / t + 2` and
`botProdFanin ≤ t`. -/
def balancedHomogToDepth4 {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (B : BalancedHomogDAG F n) (t : Nat) : Depth4SPSP F n :=
  ⟨(expandNodeToLeaves B t (B.degree + 1) B.output).map fun (c, ws) =>
    ⟨c, (greedyGroupNodes B.nodeDeg t ws).map (leafGroupToBotSum B t)⟩⟩

private theorem balancedHomogToDepth4_size_bound {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) (t : Nat) (ht : 1 ≤ t) :
    let D4 := balancedHomogToDepth4 B t
    D4.IsHomogeneous B.degree ∧
    D4.topProdFanin ≤ 2 * B.degree / t + 2 ∧
    D4.botProdFanin ≤ t ∧
    D4.size ≤ 1 + (B.faninBound + 1) ^ (2 * B.degree / t) *
      (2 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) ∧
    D4.toMvPoly = B.toMvPoly := by
  have hwf := hWF
  simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨e, he_le, he_gt, hlen⟩, hleaves, heval⟩ :=
    expandNodeToLeaves_spec B hWF t ht (B.degree + 1) B.output hwf.2 (Nat.lt_succ_self _)
  have he_bound : e ≤ 2 * B.degree / t := by
    dsimp only [BalancedHomogDAG.degree] at *
    by_cases hdt : B.nodeDeg B.output ≤ t
    · rw [he_le hdt]; exact Nat.zero_le _
    · have hgt : t < B.nodeDeg B.output := Nat.lt_of_not_ge hdt
      have hmul := he_gt hgt
      have hlt : e ≤ 2 * B.nodeDeg B.output / (t + 1) := by
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      exact hlt.trans (Nat.div_le_div_left (by omega) ht)
  have hper_gate : ∀ p ∈ expandNodeToLeaves B t (B.degree + 1) B.output,
      let gs := greedyGroupNodes B.nodeDeg t p.2
      let factors := gs.map (leafGroupToBotSum B t)
      Depth4TopGate.IsHomogeneous ⟨p.1, factors⟩ B.degree ∧
      factors.length ≤ 2 * B.degree / t + 2 ∧
      (∀ S ∈ factors, S.botProdFanin ≤ t ∧ S.terms.length ≤ (B.faninBound + 1) ^ (2 * t)) ∧
      Depth4TopGate.toMvPoly ⟨p.1, factors⟩ =
        MvPolynomial.C p.1 * (p.2.map B.wirePoly).prod := by
    intro ⟨c, ws⟩ hp
    have hws_ok := hleaves (c, ws) hp
    have hws1 : ∀ w ∈ ws, 1 ≤ B.nodeDeg w ∧ B.nodeDeg w ≤ t := fun w hw => (hws_ok.1 w hw).2
    have hgr := greedyGroupAux_spec B.nodeDeg B.wirePoly t ht ws 0 [] hws1 (Or.inl ⟨rfl, rfl⟩)
    dsimp only at hgr
    have hglen := greedyGroupNodes_length_le B.nodeDeg t ht ws hws1
    dsimp only at hglen
    rw [hws_ok.2] at hglen
    have hgrp_ok : ∀ grp ∈ greedyGroupNodes B.nodeDeg t ws,
        (leafGroupToBotSum B t grp).deg ≤ t ∧
        (leafGroupToBotSum B t grp).IsHomogeneous ∧
        (leafGroupToBotSum B t grp).botProdFanin ≤ t ∧
        (leafGroupToBotSum B t grp).terms.length ≤ (B.faninBound + 1) ^ (2 * t) ∧
        (leafGroupToBotSum B t grp).toMvPoly = (grp.map B.wirePoly).prod := by
      intro grp hgrp
      have hmem : ∀ w ∈ grp, w < B.nodes.length ∧ 1 ≤ B.nodeDeg w ∧ B.nodeDeg w ≤ t := by
        intro w hw
        have hw' := hgr.2.1 grp hgrp w hw
        simp only [List.nil_append] at hw'
        exact hws_ok.1 w hw'
      have hsle : (grp.map B.nodeDeg).sum ≤ t := (hgr.1 grp hgrp).2.2
      have hbot := leafGroupToBotSum_spec B hWF t ht grp hmem hsle
      refine ⟨hbot.1, hbot.2.1, hbot.2.2.1, ?_, hbot.2.2.2.2⟩
      exact hbot.2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [List.map_map]
        have hdeg_eq : ((greedyGroupNodes B.nodeDeg t ws).map
            (Depth4BotSum.deg ∘ leafGroupToBotSum B t)).sum =
            ((greedyGroupNodes B.nodeDeg t ws).map fun grp => (grp.map B.nodeDeg).sum).sum := by
          congr 1
        rw [hdeg_eq]
        dsimp only [greedyGroupNodes, BalancedHomogDAG.degree]
        rw [hgr.2.2.2.1, Nat.zero_add, hws_ok.2]
      · intro S hS
        simp only [List.mem_map] at hS
        obtain ⟨grp, hgrp, rfl⟩ := hS
        exact (hgrp_ok grp hgrp).2.1
    · simpa [BalancedHomogDAG.degree] using hglen
    · intro S hS
      simp only [List.mem_map] at hS
      obtain ⟨grp, hgrp, rfl⟩ := hS
      exact ⟨(hgrp_ok grp hgrp).2.2.1, (hgrp_ok grp hgrp).2.2.2.1⟩
    · unfold Depth4TopGate.toMvPoly
      congr 1
      simp only [List.map_map]
      have heq_p : ((greedyGroupNodes B.nodeDeg t ws).map
          (Depth4BotSum.toMvPoly ∘ leafGroupToBotSum B t)).prod =
          ((greedyGroupNodes B.nodeDeg t ws).map fun grp => (grp.map B.wirePoly).prod).prod := by
        congr 1
        exact List.map_congr_left fun grp hgrp => (hgrp_ok grp hgrp).2.2.2.2
      rw [heq_p]
      dsimp only [greedyGroupNodes]
      rw [hgr.2.2.1]
      simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [balancedHomogToDepth4, List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    exact (hper_gate p hp).1
  · unfold balancedHomogToDepth4 Depth4SPSP.topProdFanin
    have hfold : ∀ (gs : List (Depth4TopGate F n)),
        (∀ g ∈ gs, g.factors.length ≤ 2 * B.degree / t + 2) →
        (gs.map fun g => g.factors.length).foldr max 0 ≤ 2 * B.degree / t + 2 := by
      intro gs hgs
      induction gs with
      | nil => simp
      | cons g gs ih =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le (hgs g (by simp)) (ih fun g' hg' => hgs g' (by simp [hg']))
    exact hfold _ fun g hg => by
      simp only [List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact (hper_gate p hp).2.1
  · unfold balancedHomogToDepth4 Depth4SPSP.botProdFanin
    have hfold_top : ∀ (gs : List (Depth4TopGate F n)),
        (∀ g ∈ gs, ∀ S ∈ g.factors, S.botProdFanin ≤ t) →
        (gs.map Depth4TopGate.botProdFanin).foldr max 0 ≤ t := by
      intro gs hgs
      induction gs with
      | nil => simp
      | cons g gs ih =>
          simp only [List.map_cons, List.foldr_cons]
          have hg1 : g.botProdFanin ≤ t := by
            unfold Depth4TopGate.botProdFanin
            have hlist : ∀ (fs : List (Depth4BotSum F n)),
                (∀ S ∈ fs, S.botProdFanin ≤ t) →
                (fs.map Depth4BotSum.botProdFanin).foldr max 0 ≤ t := by
              intro fs hfs
              induction fs with
              | nil => simp
              | cons S Ss ihs =>
                  simp only [List.map_cons, List.foldr_cons]
                  exact max_le (hfs S (by simp)) (ihs fun S' hS' => hfs S' (by simp [hS']))
            exact hlist g.factors (hgs g (by simp))
          exact max_le hg1 (ih fun g' hg' => hgs g' (by simp [hg']))
    exact hfold_top _ fun g hg S hS => by
      simp only [List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact ((hper_gate p hp).2.2.1 S hS).1
  · unfold balancedHomogToDepth4 Depth4SPSP.size
    set ls := expandNodeToLeaves B t (B.degree + 1) B.output
    have hgate_size : ∀ (factors : List (Depth4BotSum F n)),
        factors.length ≤ 2 * B.degree / t + 2 →
        (∀ S ∈ factors, S.terms.length ≤ (B.faninBound + 1) ^ (2 * t)) →
        1 + factors.length + (factors.map fun S => S.terms.length).sum ≤
          1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t)) := by
      intro factors hfl hS
      have hlist : ∀ (fs : List (Depth4BotSum F n)),
          (∀ S ∈ fs, S.terms.length ≤ (B.faninBound + 1) ^ (2 * t)) →
          (fs.map fun S => S.terms.length).sum ≤ fs.length * (B.faninBound + 1) ^ (2 * t) := by
        intro fs hfs
        induction fs with
        | nil => simp
        | cons S Ss ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hfs S (by simp)
            have h2 := ih fun S' hS' => hfs S' (by simp [hS'])
            nlinarith
      have hsum_s := hlist factors hS
      calc 1 + factors.length + (factors.map fun S => S.terms.length).sum
          ≤ 1 + factors.length + factors.length * (B.faninBound + 1) ^ (2 * t) := by omega
        _ = 1 + factors.length * (1 + (B.faninBound + 1) ^ (2 * t)) := by ring
        _ ≤ 1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t)) := by gcongr
    have hlen_le : ls.length ≤ (B.faninBound + 1) ^ (2 * B.degree / t) :=
      hlen.trans (Nat.pow_le_pow_right (by omega) he_bound)
    have hper_s : ∀ p ∈ ls,
        1 + ((greedyGroupNodes B.nodeDeg t p.2).map (leafGroupToBotSum B t)).length +
          (((greedyGroupNodes B.nodeDeg t p.2).map (leafGroupToBotSum B t)).map
            fun S => S.terms.length).sum ≤
        1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t)) := by
      intro p hp
      have hpg := hper_gate p hp
      exact hgate_size _ hpg.2.1 fun S hS => (hpg.2.2.1 S hS).2
    have hsum_le : ((ls.map fun (c, ws) =>
        (⟨c, (greedyGroupNodes B.nodeDeg t ws).map (leafGroupToBotSum B t)⟩ :
          Depth4TopGate F n)).map fun g =>
          1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum ≤
        ls.length * (1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) := by
      have hlist : ∀ (xs : List (F × List Nat)),
          (∀ p ∈ xs,
            1 + ((greedyGroupNodes B.nodeDeg t p.2).map (leafGroupToBotSum B t)).length +
              (((greedyGroupNodes B.nodeDeg t p.2).map (leafGroupToBotSum B t)).map
                fun S => S.terms.length).sum ≤
            1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) →
          ((xs.map fun (c, ws) =>
            (⟨c, (greedyGroupNodes B.nodeDeg t ws).map (leafGroupToBotSum B t)⟩ :
              Depth4TopGate F n)).map fun g =>
              1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum ≤
            xs.length * (1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons p xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hxs p (by simp)
            have h2 := ih fun q hq => hxs q (by simp [hq])
            nlinarith
      exact hlist ls hper_s
    have hmap_len : (ls.map fun (c, ws) =>
        (⟨c, (greedyGroupNodes B.nodeDeg t ws).map (leafGroupToBotSum B t)⟩ :
          Depth4TopGate F n)).length = ls.length := by simp
    rw [hmap_len]
    calc 1 + ls.length +
          ((ls.map fun (c, ws) =>
              (⟨c, (greedyGroupNodes B.nodeDeg t ws).map (leafGroupToBotSum B t)⟩ :
                Depth4TopGate F n)).map fun g =>
              1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum
        ≤ 1 + ls.length +
            ls.length * (1 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) := by
            omega
      _ = 1 + ls.length * (2 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) := by
            ring
      _ ≤ 1 + (B.faninBound + 1) ^ (2 * B.degree / t) *
            (2 + (2 * B.degree / t + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) := by
            gcongr
  · unfold balancedHomogToDepth4 Depth4SPSP.toMvPoly BalancedHomogDAG.toMvPoly
    rw [← heval]
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => (hper_gate p hp).2.2.2

/-! ## Section 4: Agrawal–Vinay / Koiran / Tavenas Depth-4 Chasm & `VP ≠ VNP` -/

private theorem nat_add_four_le_two_pow (A : Nat) : A + 4 ≤ 2 ^ (A + 2) := by
  induction A with
  | zero => decide
  | succ k ih =>
      rw [Nat.add_right_comm, Nat.pow_succ]
      omega

private theorem pow_pred_add_one_le {M : Nat} (hM : 2 ≤ M) :
    ∀ k : Nat, 1 ≤ k → 1 + (M - 1) ^ k ≤ M ^ k
  | 0, hk => by omega
  | 1, _ => by simp; omega
  | k + 2, _ => by
      have ih := pow_pred_add_one_le hM (k + 1) (by omega)
      have h1 : (M - 1) ^ (k + 2) ≤ (M - 1) * M ^ (k + 1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (k + 1))
      have h2 : M ^ (k + 1) ≥ 1 := Nat.one_le_pow (k + 1) M (by omega)
      have h3 : (M - 1) * M ^ (k + 1) + M ^ (k + 1) = M ^ (k + 2) := by
        have hMadd : (M - 1) + 1 = M := by omega
        calc (M - 1) * M ^ (k + 1) + M ^ (k + 1)
            = (M - 1) * M ^ (k + 1) + 1 * M ^ (k + 1) := by rw [Nat.one_mul]
          _ = ((M - 1) + 1) * M ^ (k + 1) := (Nat.add_mul _ _ _).symm
          _ = M * M ^ (k + 1) := by rw [hMadd]
          _ = M ^ (k + 2) := (Nat.pow_succ').symm
      omega

/-- **Balanced-DAG to Depth-4 Collapse (`balancedHomog_to_depth4_chasm`):**
Any well-formed `BalancedHomogDAG F n` `B` of degree `d` and fan-in bound `F_b` compiles at
threshold `t ≥ 1` into a homogeneous `Depth4SPSP F n` with `topProdFanin ≤ 2 * d / t + 2`,
`botProdFanin ≤ t`, and size `≤ (F_b + 2) ^ (4 * (d / t) + 2 * t + 5)`. -/
theorem balancedHomog_to_depth4_chasm {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedHomogDAG F n) (hWF : B.WellFormed = true) (t : Nat) (ht : 1 ≤ t) :
    let D4 := balancedHomogToDepth4 B t
    D4.IsHomogeneous B.degree ∧
    D4.HasFaninBounds (2 * B.degree / t + 2) t ∧
    D4.size ≤ (B.faninBound + 2) ^ (4 * (B.degree / t) + 2 * t + 5) ∧
    D4.toMvPoly = B.toMvPoly := by
  obtain ⟨hhom, htop, hbot, hsz, hpol⟩ := balancedHomogToDepth4_size_bound B hWF t ht
  refine ⟨hhom, ⟨htop, hbot⟩, ?_, hpol⟩
  set M := B.faninBound + 2
  set A := 2 * B.degree / t
  have hM2 : 2 ≤ M := by omega
  have hbot_pow : 1 + (M - 1) ^ (2 * t) ≤ M ^ (2 * t) := pow_pred_add_one_le hM2 (2 * t) (by omega)
  have htop_pow : (B.faninBound + 1) ^ A ≤ M ^ A := Nat.pow_le_pow_left (by omega) A
  have hlin : 2 + (A + 2) * M ^ (2 * t) ≤ M ^ (A + 2) * M ^ (2 * t) := by
    have h1 : 1 ≤ M ^ (2 * t) := Nat.one_le_pow _ _ (by omega)
    have h2 : A + 4 ≤ M ^ (A + 2) :=
      (nat_add_four_le_two_pow A).trans (Nat.pow_le_pow_left hM2 _)
    calc 2 + (A + 2) * M ^ (2 * t)
        ≤ 2 * M ^ (2 * t) + (A + 2) * M ^ (2 * t) := by nlinarith
      _ = (A + 4) * M ^ (2 * t) := by ring
      _ ≤ M ^ (A + 2) * M ^ (2 * t) := Nat.mul_le_mul_right _ h2
  have hprod : 1 + (B.faninBound + 1) ^ A * (2 + (A + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) ≤
      M ^ (2 * A + 2 * t + 3) := by
    have hstep : (B.faninBound + 1) ^ A * (2 + (A + 2) * (1 + (B.faninBound + 1) ^ (2 * t))) ≤
        M ^ (2 * A + 2 * t + 2) := by
      calc (B.faninBound + 1) ^ A * (2 + (A + 2) * (1 + (B.faninBound + 1) ^ (2 * t)))
          ≤ M ^ A * (2 + (A + 2) * M ^ (2 * t)) := by
            have hmb : (B.faninBound + 1) ^ (2 * t) = (M - 1) ^ (2 * t) := rfl
            rw [hmb]
            exact Nat.mul_le_mul htop_pow (by gcongr)
        _ ≤ M ^ A * (M ^ (A + 2) * M ^ (2 * t)) := Nat.mul_le_mul_left _ hlin
        _ = M ^ (2 * A + 2 * t + 2) := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hpow1 : 1 + M ^ (2 * A + 2 * t + 2) ≤ M ^ (2 * A + 2 * t + 3) := by
      have h1 : 1 ≤ M ^ (2 * A + 2 * t + 2) := Nat.one_le_pow _ _ (by omega)
      have h2pow : M ^ (2 * A + 2 * t + 3) = M ^ (2 * A + 2 * t + 2) * M := by
        rw [← Nat.pow_succ]
      rw [h2pow]
      nlinarith
    exact (Nat.add_le_add_left hstep 1).trans hpow1
  have hexp : 2 * A + 2 * t + 3 ≤ 4 * (B.degree / t) + 2 * t + 5 := by
    have hdiv : 2 * B.degree / t ≤ 2 * (B.degree / t) + 1 := by
      have hq := Nat.div_add_mod B.degree t
      have hr : B.degree % t < t := Nat.mod_lt B.degree ht
      have h2d : 2 * B.degree = (2 * (B.degree / t)) * t + 2 * (B.degree % t) := by linarith
      have hlt : 2 * B.degree < (2 * (B.degree / t) + 2) * t := by nlinarith
      have hdiv_lt : 2 * B.degree / t < 2 * (B.degree / t) + 2 :=
        (Nat.div_lt_iff_lt_mul ht).mpr hlt
      omega
    omega
  exact hsz.trans (hprod.trans (Nat.pow_le_pow_right (by omega) hexp))

private theorem strassen_size_add_two_le (s d : Nat) :
    s * (d + 1) ^ 2 + 3 ≤ (s + d + 2) ^ 3 := by
  have hsq : (d + 1) ^ 2 ≤ (s + d + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha : (s + 1) * (s + d + 2) ^ 2 ≤ (s + d + 2) * (s + d + 2) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 3 ≤ (s + d + 2) ^ 2 := by
    have : 2 ≤ s + d + 2 := by omega
    nlinarith
  have hpow : (s + d + 2) * (s + d + 2) ^ 2 = (s + d + 2) ^ 3 := by ring
  nlinarith

private theorem vsbr_fanin_le_pow12 (sH N : Nat) (hH : sH + 2 ≤ N ^ 3) :
    sH ^ 4 + sH ^ 2 + sH + 3 ≤ N ^ 12 := by
  have h4 : sH ^ 4 + sH ^ 2 + sH + 3 ≤ (sH + 2) ^ 4 := by
    have : (sH + 2) ^ 4 = sH ^ 4 + 8 * sH ^ 3 + 24 * sH ^ 2 + 32 * sH + 16 := by ring
    nlinarith
  have h12 : (sH + 2) ^ 4 ≤ (N ^ 3) ^ 4 := Nat.pow_le_pow_left hH 4
  have hpow12 : (N ^ 3) ^ 4 = N ^ 12 := by ring
  omega

/-- **Tavenas Homogeneous Depth-4 `ΣΠΣΠ^{[t]}` Chasm (`tavenas_depth4_chasm`):**
Every well-formed `ArithDAG F n` `C` computing a degree-`d` homogeneous polynomial compiles at any
threshold `t ≥ 1` into an equivalent homogeneous `Depth4SPSP F n` formula with
`topProdFanin ≤ 2 * d / t + 2`, `botProdFanin ≤ t`, and size
`≤ (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60)`. -/
theorem tavenas_depth4_chasm {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d)
    (t : Nat) (ht : 1 ≤ t) :
    let H := strassenHomogenizeAt C d d
    let D4 := balancedHomogToDepth4 (vsbrCompile H) t
    D4.IsHomogeneous d ∧
    D4.HasFaninBounds (2 * d / t + 2) t ∧
    D4.size ≤ (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60) ∧
    D4.toMvPoly = C.toMvPoly := by
  obtain ⟨hpart1, _, hhom_eq⟩ := strassen_homogenization C hWF d
  obtain ⟨hH_wf, hH_sz, hH_deg, _⟩ := hpart1 d (le_refl d)
  obtain ⟨hB_wf, _, hB_fan, hB_deg, hB_pol⟩ := vsbrCompile_spec (strassenHomogenizeAt C d d) hH_wf
  obtain ⟨hD4_hom, hD4_fan, hD4_sz, hD4_pol⟩ :=
    balancedHomog_to_depth4_chasm (vsbrCompile (strassenHomogenizeAt C d d)) hB_wf t ht
  rw [hB_deg, hH_deg] at hD4_hom hD4_fan hD4_sz
  refine ⟨hD4_hom, hD4_fan, ?_, hD4_pol.trans (hB_pol.trans (hhom_eq hhom))⟩
  set N := C.size + d + 2
  have hH2 : (strassenHomogenizeAt C d d).size + 2 ≤ N ^ 3 :=
    le_trans (Nat.add_le_add_right hH_sz 2) (strassen_size_add_two_le C.size d)
  have hfan2 : (vsbrCompile (strassenHomogenizeAt C d d)).faninBound + 2 ≤ N ^ 12 :=
    le_trans (Nat.add_le_add_right hB_fan 2) (vsbr_fanin_le_pow12 _ N hH2)
  refine hD4_sz.trans ?_
  calc ((vsbrCompile (strassenHomogenizeAt C d d)).faninBound + 2) ^ (4 * (d / t) + 2 * t + 5)
      ≤ (N ^ 12) ^ (4 * (d / t) + 2 * t + 5) := Nat.pow_le_pow_left hfan2 _
    _ = N ^ (48 * (d / t) + 24 * t + 60) := by
        rw [← Nat.pow_mul]; congr 1; ring

private theorem div_max_one_sqrt_le (d : Nat) : d / max 1 (Nat.sqrt d) ≤ Nat.sqrt d + 2 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hr1 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hd)
    have hmax : max 1 (Nat.sqrt d) = Nat.sqrt d := max_eq_right hr1
    rw [hmax]
    have hlt : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
    have hlt2 : d < Nat.sqrt d * (Nat.sqrt d + 3) := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr1).mpr (by nlinarith))

private theorem two_mul_div_max_one_sqrt_le (d : Nat) :
    2 * d / max 1 (Nat.sqrt d) ≤ 2 * Nat.sqrt d + 4 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hr1 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hd)
    have hmax : max 1 (Nat.sqrt d) = Nat.sqrt d := max_eq_right hr1
    rw [hmax]
    have hlt : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
    have hlt2 : 2 * d < (2 * Nat.sqrt d + 4).succ * Nat.sqrt d := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr1).mpr hlt2)

/-- **Agrawal–Vinay / Koiran / Tavenas `√d`-Chasm at Depth 4 (`agrawal_vinay_tavenas_sqrt_chasm`):**
Taking `t = max 1 (Nat.sqrt d)` compiles any size-`s`, degree-`d` homogeneous `ArithDAG F n` into
a homogeneous `Depth4SPSP F n` with `topProdFanin ≤ 2 * Nat.sqrt d + 6`,
`botProdFanin ≤ Nat.sqrt d + 1`, and size
`≤ (C.size + d + 2) ^ (180 * (Nat.sqrt d + 1))` (`≤ 2 ^ (180 * (Nat.sqrt d + 1) * ceilLog2 (C.size + d + 2))`). -/
theorem agrawal_vinay_tavenas_sqrt_chasm {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let t := max 1 (Nat.sqrt d)
    let D4 := balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d d)) t
    D4.IsHomogeneous d ∧
    D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
    D4.size ≤ (C.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
    D4.size ≤ 2 ^ (180 * (Nat.sqrt d + 1) * ceilLog2 (C.size + d + 2)) ∧
    D4.toMvPoly = C.toMvPoly := by
  set t := max 1 (Nat.sqrt d)
  have ht1 : 1 ≤ t := le_max_left 1 _
  obtain ⟨hhom4, hfan4, hsz4, hpol4⟩ := tavenas_depth4_chasm C hWF d hhom t ht1
  have hdiv : d / t ≤ Nat.sqrt d + 2 := div_max_one_sqrt_le d
  have h2d : 2 * d / t ≤ 2 * Nat.sqrt d + 4 := two_mul_div_max_one_sqrt_le d
  have htm : t ≤ Nat.sqrt d + 1 := by omega
  refine ⟨hhom4, ?_, ?_, ?_, hpol4⟩
  · exact ⟨hfan4.1.trans (by omega), hfan4.2.trans htm⟩
  · have hexp : 48 * (d / t) + 24 * t + 60 ≤ 180 * (Nat.sqrt d + 1) := by omega
    exact hsz4.trans (Nat.pow_le_pow_right (by omega) hexp)
  · have hexp : 48 * (d / t) + 24 * t + 60 ≤ 180 * (Nat.sqrt d + 1) := by omega
    have hsz' : (balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d d)) t).size ≤
        (C.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) :=
      hsz4.trans (Nat.pow_le_pow_right (by omega) hexp)
    have hbase : C.size + d + 2 ≤ 2 ^ ceilLog2 (C.size + d + 2) := le_pow_ceilLog2 _
    calc (balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d d)) t).size
        ≤ (C.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) := hsz'
      _ ≤ (2 ^ ceilLog2 (C.size + d + 2)) ^ (180 * (Nat.sqrt d + 1)) :=
          Nat.pow_le_pow_left hbase _
      _ = 2 ^ (180 * (Nat.sqrt d + 1) * ceilLog2 (C.size + d + 2)) := by
          rw [← Nat.pow_mul]; congr 1; ring

/-- Compile any (possibly non-homogeneous) `ArithDAG F n` of `totalDegree ≤ d` into a `Depth4SPSP F n`
circuit by summing the `d + 1` homogeneous Tavenas components from `strassenHomogenizeAt`. -/
def nonhomogArithDAGToDepth4 {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (d t : Nat) : Depth4SPSP F n :=
  Depth4SPSP.sumList ((List.range (d + 1)).map fun j =>
    balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d j)) t)

/-- **Non-Homogeneous Tavenas Depth-4 Chasm (`tavenas_nonhomog_depth4_chasm`):**
Any well-formed `ArithDAG F n` `C` computing a polynomial of total degree `≤ d` compiles at
threshold `t ≥ 1` into an equivalent `Depth4SPSP F n` formula with `topProdFanin ≤ 2 * d / t + 2`,
`botProdFanin ≤ t`, and size `≤ (d + 1) * (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60) + 1`. -/
theorem tavenas_nonhomog_depth4_chasm {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) (d : Nat) (hdeg : C.toMvPoly.totalDegree ≤ d)
    (t : Nat) (ht : 1 ≤ t) :
    let D4 := nonhomogArithDAGToDepth4 C d t
    D4.HasFaninBounds (2 * d / t + 2) t ∧
    D4.size ≤ (d + 1) * (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60) + 1 ∧
    D4.toMvPoly = C.toMvPoly := by
  obtain ⟨hpart1, hsum_eq, _⟩ := strassen_homogenization C hWF d
  set N := C.size + d + 2
  have hper_j : ∀ j ≤ d,
      let H := strassenHomogenizeAt C d j
      let D4j := balancedHomogToDepth4 (vsbrCompile H) t
      D4j.topProdFanin ≤ 2 * d / t + 2 ∧
      D4j.botProdFanin ≤ t ∧
      D4j.size ≤ N ^ (48 * (d / t) + 24 * t + 60) ∧
      D4j.toMvPoly = H.toMvPoly := by
    intro j hj
    obtain ⟨hH_wf, hH_sz, hH_deg, _⟩ := hpart1 j hj
    obtain ⟨hB_wf, _, hB_fan, hB_deg, hB_pol⟩ := vsbrCompile_spec (strassenHomogenizeAt C d j) hH_wf
    obtain ⟨_, hD4_fan, hD4_sz, hD4_pol⟩ :=
      balancedHomog_to_depth4_chasm (vsbrCompile (strassenHomogenizeAt C d j)) hB_wf t ht
    rw [hB_deg, hH_deg] at hD4_fan hD4_sz
    have hH2 : (strassenHomogenizeAt C d j).size + 2 ≤ N ^ 3 :=
      le_trans (Nat.add_le_add_right hH_sz 2) (strassen_size_add_two_le C.size d)
    have hfan2 : (vsbrCompile (strassenHomogenizeAt C d j)).faninBound + 2 ≤ N ^ 12 :=
      le_trans (Nat.add_le_add_right hB_fan 2) (vsbr_fanin_le_pow12 _ N hH2)
    have hdiv_j : 2 * j / t + 2 ≤ 2 * d / t + 2 := by
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
    have hexp_j : 4 * (j / t) + 2 * t + 5 ≤ 48 * (d / t) + 24 * t + 60 := by
      have hjd : j / t ≤ d / t := Nat.div_le_div_right hj
      omega
    refine ⟨hD4_fan.1.trans hdiv_j, hD4_fan.2, ?_, hD4_pol.trans hB_pol⟩
    calc (balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d j)) t).size
        ≤ ((vsbrCompile (strassenHomogenizeAt C d j)).faninBound + 2) ^ (4 * (j / t) + 2 * t + 5) :=
          hD4_sz
      _ ≤ (N ^ 12) ^ (4 * (j / t) + 2 * t + 5) := Nat.pow_le_pow_left hfan2 _
      _ = N ^ (12 * (4 * (j / t) + 2 * t + 5)) := (Nat.pow_mul _ _ _).symm
      _ ≤ N ^ (48 * (d / t) + 24 * t + 60) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hjd : j / t ≤ d / t := Nat.div_le_div_right hj
          omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine Depth4SPSP.topProdFanin_sumList_le _ _ fun D4j hmem => ?_
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact (hper_j j (by omega)).1
  · refine Depth4SPSP.botProdFanin_sumList_le _ _ fun D4j hmem => ?_
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact (hper_j j (by omega)).2.1
  · refine (Depth4SPSP.size_sumList_le _).trans ?_
    have hsum_le :
        (((List.range (d + 1)).map fun j =>
            balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d j)) t).map
          Depth4SPSP.size).sum ≤ (d + 1) * N ^ (48 * (d / t) + 24 * t + 60) := by
      have hlist : ∀ (js : List Nat), (∀ j ∈ js, j ≤ d) →
          ((js.map fun j =>
            balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d j)) t).map
            Depth4SPSP.size).sum ≤
          js.length * N ^ (48 * (d / t) + 24 * t + 60) := by
        intro js hjs
        induction js with
        | nil => simp
        | cons j js ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := (hper_j j (hjs j (by simp))).2.2.1
            have h2 := ih fun j' hj' => hjs j' (by simp [hj'])
            nlinarith
      simpa [List.length_range] using hlist (List.range (d + 1)) (fun j hj => by
        simp only [List.mem_range] at hj; omega)
    omega
  · unfold nonhomogArithDAGToDepth4
    rw [Depth4SPSP.toMvPoly_sumList]
    simp only [List.map_map]
    have hlist_eq : ((List.range (d + 1)).map
        (Depth4SPSP.toMvPoly ∘ fun j =>
          balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d j)) t)).sum =
        ((List.range (d + 1)).map fun j => (strassenHomogenizeAt C d j).toMvPoly).sum := by
      congr 1
      refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_range] at hj
      exact (hper_j j (by omega)).2.2.2
    rw [hlist_eq]
    have hfinset : ((List.range (d + 1)).map fun j => (strassenHomogenizeAt C d j).toMvPoly).sum =
        ∑ j ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent j C.toMvPoly := by
      have hnodup : (List.range (d + 1)).Nodup := List.nodup_range
      have hl2f : ∀ (ls : List Nat) (f : Nat → MvPolynomial (Fin n) F), ls.Nodup →
          (ls.map f).sum = ∑ x ∈ ls.toFinset, f x := by
        intro ls f hnd
        induction ls with
        | nil => simp
        | cons a as ih =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
            rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
      rw [hl2f (List.range (d + 1)) _ hnodup]
      simp only [List.toFinset_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (hpart1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2.2.2
    rw [hfinset]
    calc ∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i C.toMvPoly
        = ∑ i ∈ Finset.range (C.toMvPoly.totalDegree + 1),
            MvPolynomial.homogeneousComponent i C.toMvPoly := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro i _ hi_not
          simp only [Finset.mem_range, not_lt] at hi_not
          refine MvPolynomial.homogeneousComponent_eq_zero i C.toMvPoly ?_
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hi_not
      _ = C.toMvPoly := MvPolynomial.sum_homogeneousComponent C.toMvPoly

private def sanitizeAlgGate {R : Type} [Zero R] {n : Nat} (idx : Nat) :
    PNP.IdealProofSystem.AlgGate R n → PNP.IdealProofSystem.AlgGate R n
  | .const c => .const c
  | .var v => .var v
  | .add i j => .add (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)
  | .mul i j => .mul (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)

private def sanitizeAlgGatesLoop {R : Type} [Zero R] {n : Nat} :
    Nat → List (PNP.IdealProofSystem.AlgGate R n) → List (PNP.IdealProofSystem.AlgGate R n)
  | _, [] => []
  | idx, g :: gs => sanitizeAlgGate idx g :: sanitizeAlgGatesLoop (idx + 1) gs

/-- Sanitize any `AlgCircuit R n` by prepending a zero gate at index `0` and clamping out-of-range
wire references to `0`, preserving semantics while guaranteeing `WellFormed = true` and size `C.size`. -/
def sanitizeAlgCircuit {R : Type} [Zero R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) : PNP.IdealProofSystem.AlgCircuit R n :=
  ⟨.const 0 :: sanitizeAlgGatesLoop 0 C.gates, if C.out < C.gates.length then C.out + 1 else 0⟩

private theorem algGatesValid_sanitize_loop {R : Type} [Zero R] {n : Nat} :
    ∀ (idx : Nat) (gs : List (PNP.IdealProofSystem.AlgGate R n)),
      PNP.IdealProofSystem.algGatesValid (idx + 1) (sanitizeAlgGatesLoop idx gs) = true
  | _, [] => rfl
  | idx, g :: gs => by
      simp only [sanitizeAlgGatesLoop, PNP.IdealProofSystem.algGatesValid, Bool.and_eq_true]
      refine ⟨?_, algGatesValid_sanitize_loop (idx + 1) gs⟩
      cases g with
      | const _ => rfl
      | var _ => rfl
      | add i j =>
          simp only [sanitizeAlgGate, PNP.IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          split_ifs <;> omega
      | mul i j =>
          simp only [sanitizeAlgGate, PNP.IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          split_ifs <;> omega

private theorem sanitizeAlgGatesLoop_length {R : Type} [Zero R] {n : Nat} :
    ∀ (idx : Nat) (gs : List (PNP.IdealProofSystem.AlgGate R n)),
      (sanitizeAlgGatesLoop idx gs).length = gs.length
  | _, [] => rfl
  | idx, _ :: gs => by simp [sanitizeAlgGatesLoop, sanitizeAlgGatesLoop_length]

/-- Exact correctness and well-formedness specification of `sanitizeAlgCircuit`. -/
theorem sanitizeAlgCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (sanitizeAlgCircuit C).WellFormed = true ∧
    (sanitizeAlgCircuit C).numGates = C.size ∧
    (sanitizeAlgCircuit C).toMvPoly = C.toMvPoly := by
  have hwf : (sanitizeAlgCircuit C).WellFormed = true := by
    simp only [sanitizeAlgCircuit, PNP.IdealProofSystem.AlgCircuit.WellFormed,
      PNP.IdealProofSystem.algGatesValid, PNP.IdealProofSystem.AlgGate.valid, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, List.length_cons, sanitizeAlgGatesLoop_length]
    refine ⟨algGatesValid_sanitize_loop 0 C.gates, ?_⟩
    split_ifs <;> omega
  have hsz : (sanitizeAlgCircuit C).numGates = C.size := by
    simp [sanitizeAlgCircuit, PNP.IdealProofSystem.AlgCircuit.numGates,
      PNP.IdealProofSystem.AlgCircuit.size, sanitizeAlgGatesLoop_length]
  have heval : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (sanitizeAlgCircuit C).evalHom ι x = C.evalHom ι x := by
    intro S _ ι x
    have hloop : ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S),
        (PNP.IdealProofSystem.evalAlgGates ι x (0 :: acc)
          (sanitizeAlgGatesLoop acc.length gs)) =
        0 :: PNP.IdealProofSystem.evalAlgGates ι x acc gs := by
      intro gs
      induction gs with
      | nil => intro acc; rfl
      | cons g gs ih =>
          intro acc
          simp only [sanitizeAlgGatesLoop, PNP.IdealProofSystem.evalAlgGates]
          have hg : PNP.IdealProofSystem.evalAlgGate ι x (0 :: acc)
              (sanitizeAlgGate acc.length g) =
              PNP.IdealProofSystem.evalAlgGate ι x acc g := by
            cases g with
            | const c => rfl
            | var v => rfl
            | add i j =>
                simp only [sanitizeAlgGate, PNP.IdealProofSystem.evalAlgGate]
                have hget : ∀ k, (0 :: acc).getD (if k < acc.length then k + 1 else 0) 0 =
                    acc.getD k 0 := by
                  intro k
                  by_cases hk : k < acc.length
                  · simp [hk]
                  · simp only [hk, ↓reduceIte, List.getD_cons_zero]
                    symm
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                rw [hget i, hget j]
            | mul i j =>
                simp only [sanitizeAlgGate, PNP.IdealProofSystem.evalAlgGate]
                have hget : ∀ k, (0 :: acc).getD (if k < acc.length then k + 1 else 0) 0 =
                    acc.getD k 0 := by
                  intro k
                  by_cases hk : k < acc.length
                  · simp [hk]
                  · simp only [hk, ↓reduceIte, List.getD_cons_zero]
                    symm
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                rw [hget i, hget j]
          rw [hg]
          have hcons : (0 :: acc) ++ [PNP.IdealProofSystem.evalAlgGate ι x acc g] =
              0 :: (acc ++ [PNP.IdealProofSystem.evalAlgGate ι x acc g]) := rfl
          have hlen1 : (acc ++ [PNP.IdealProofSystem.evalAlgGate ι x acc g]).length =
              acc.length + 1 := by simp
          rw [hcons, ← hlen1]
          exact ih (acc ++ [PNP.IdealProofSystem.evalAlgGate ι x acc g])
    have h0 : PNP.IdealProofSystem.evalAlgGates ι x [] (sanitizeAlgCircuit C).gates =
        0 :: PNP.IdealProofSystem.evalAlgGates ι x [] C.gates := by
      simp only [sanitizeAlgCircuit, PNP.IdealProofSystem.evalAlgGates,
        PNP.IdealProofSystem.evalAlgGate, map_zero, List.nil_append]
      exact hloop C.gates []
    have hlen_eval : ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S),
        (PNP.IdealProofSystem.evalAlgGates ι x acc gs).length = acc.length + gs.length := by
      intro gs
      induction gs with
      | nil => intro acc; simp [PNP.IdealProofSystem.evalAlgGates]
      | cons g gs ih =>
          intro acc
          simp only [PNP.IdealProofSystem.evalAlgGates, ih, List.length_cons]
          rw [List.length_append, List.length_singleton]
          omega
    unfold PNP.IdealProofSystem.AlgCircuit.evalHom
    rw [h0]
    dsimp only [sanitizeAlgCircuit]
    by_cases hout : C.out < C.gates.length
    · simp [hout]
    · simp only [hout, ↓reduceIte, List.getD_cons_zero]
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none, Option.getD_none]
      rw [hlen_eval, List.length_nil, Nat.zero_add]
      omega
  refine ⟨hwf, hsz, ?_⟩
  exact heval MvPolynomial.C MvPolynomial.X

private theorem chasm_depth4_nat_bound (N d s cs ks : Nat) (hs : s ≤ cs * (N + 2) ^ ks) :
    (s + d + 2) ^ (180 * (Nat.sqrt d + 1)) ≤
      (N + d + 2) ^ (180 * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
  set M := N + d + 2
  have hM2 : 2 ≤ M := by omega
  have hcs_pow : cs ≤ M ^ ceilLog2 cs :=
    (le_pow_ceilLog2 cs).trans (Nat.pow_le_pow_left hM2 _)
  have hN2_pow : (N + 2) ^ ks ≤ M ^ ks := Nat.pow_le_pow_left (by omega) ks
  have hMpos : 1 ≤ M ^ (ceilLog2 cs + ks) := Nat.one_le_pow _ _ (by omega)
  have hs_pow : s ≤ M ^ (ceilLog2 cs + ks) := by
    calc s ≤ cs * (N + 2) ^ ks := hs
      _ ≤ M ^ ceilLog2 cs * M ^ ks := Nat.mul_le_mul hcs_pow hN2_pow
      _ = M ^ (ceilLog2 cs + ks) := (Nat.pow_add _ _ _).symm
  have hbase : s + d + 2 ≤ M ^ (ceilLog2 cs + ks + 2) := by
    have hdM : d + 2 ≤ M := by omega
    have hM_mul : M ≤ M ^ (ceilLog2 cs + ks) * M := Nat.le_mul_of_pos_left M hMpos
    calc s + d + 2
        = s + (d + 2) := Nat.add_assoc _ _ _
      _ ≤ M ^ (ceilLog2 cs + ks) + M := Nat.add_le_add hs_pow hdM
      _ ≤ M ^ (ceilLog2 cs + ks) * M + M ^ (ceilLog2 cs + ks) * M :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) hM_mul
      _ = 2 * (M ^ (ceilLog2 cs + ks) * M) := by omega
      _ ≤ M * (M ^ (ceilLog2 cs + ks) * M) := Nat.mul_le_mul_right _ hM2
      _ = M ^ (ceilLog2 cs + ks + 2) := by
          have h2p : M ^ (ceilLog2 cs + ks + 2) = M ^ ceilLog2 cs * M ^ ks * M * M := by
            rw [Nat.pow_add, Nat.pow_add]; ring
          rw [h2p]; ring
  calc (s + d + 2) ^ (180 * (Nat.sqrt d + 1))
      ≤ (M ^ (ceilLog2 cs + ks + 2)) ^ (180 * (Nat.sqrt d + 1)) := Nat.pow_le_pow_left hbase _
    _ = M ^ (180 * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
        rw [← Nat.pow_mul]; congr 1; ring

/-- **Conditional `VP ≠ VNP` via the Depth-4 Chasm (`chasm_at_depth4_implies_vp_ne_vnp`):**
If a polynomial family `P ∈ InVNP F` is homogeneous of degree `d N` and every homogeneous
`Depth4SPSP F (P.numVars N)` formula of top fan-in `≤ 2 * √(d N) + 6` and bottom fan-in
`≤ √(d N) + 1` computing `P` at index `N` requires size strictly larger than
`(N + d N + 2) ^ (c * (√(d N) + 1))` for every constant `c`, then `¬ InVP F P` and hence
`VPNeVNP F`. -/
theorem chasm_at_depth4_implies_vp_ne_vnp {F : Type} [CommRing F]
    (P : PNP.IdealProofSystem.PolyFamily F) (hVNP : PNP.IdealProofSystem.InVNP F P)
    (d : Nat → Nat)
    (hhom : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N))
    (hlb : ∀ c : Nat, ∃ N : Nat, ∀ D4 : Depth4SPSP F (P.numVars N),
      D4.IsHomogeneous (d N) →
      D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
      D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
      (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) :
    ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F := by
  have hnot : ¬ PNP.IdealProofSystem.InVP F P := by
    intro hVP
    obtain ⟨_, C, cs, ks, _, _, hsize, _, hcomp⟩ := hVP
    let c := 180 * (ceilLog2 cs + ks + 2)
    obtain ⟨N, hN⟩ := hlb c
    have hCs := sanitizeAlgCircuit_spec (C N)
    have hA := algCircuitToArithDAG_spec (sanitizeAlgCircuit (C N))
    have hP_eq : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly =
        P.evalHom MvPolynomial.C N MvPolynomial.X :=
      hA.2.2.2.2.trans (hCs.2.2.trans ((PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq P N (C N)).mp
        (hcomp N)))
    have hhomA : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly.IsHomogeneous (d N) :=
      hP_eq ▸ hhom N
    obtain ⟨h4_hom, h4_fan, h4_sz, _, h4_pol⟩ :=
      agrawal_vinay_tavenas_sqrt_chasm (algCircuitToArithDAG (sanitizeAlgCircuit (C N)))
        (hA.1 hCs.1) (d N) hhomA
    have h4_P : (balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt
        (algCircuitToArithDAG (sanitizeAlgCircuit (C N))) (d N) (d N)))
        (max 1 (Nat.sqrt (d N)))).toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X :=
      h4_pol.trans hP_eq
    have hstrict := hN _ h4_hom h4_fan h4_P
    have hAsz : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size ≤ cs * (N + 2) ^ ks := by
      rw [hA.2.1, hCs.2.1]
      exact hsize N
    have hfin := chasm_depth4_nat_bound N (d N)
      (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size cs ks hAsz
    exact absurd (lt_of_le_of_lt (h4_sz.trans hfin) hstrict) (lt_irrefl _)
  exact ⟨hnot, P, hVNP, hnot⟩

end PNP.AgrawalVinayDepth4Chasm