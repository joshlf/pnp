/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VSBRDepthReductionCore
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# VSBR Frontier-Polynomial Decomposition (`[v : w]`)

This module formalizes the Valiant–Skyum–Berkowitz–Rackoff (`VSBR`, *SICOMP* 1983)
frontier-polynomial decomposition for homogeneous arithmetic DAGs (`HomogArithDAG`):

1. **Multiplicative Frontier & Child Splitting:**
   - Defines `isFrontierGate C m u` and `frontierList C m` (`u = a × b` with `deg(u) > m` and
     `deg(a), deg(b) ≤ m`), plus `heavyChild C u` and `lightChild C u`.
2. **Formal Substitution & Gate-Quotient Polynomial (`[v : w]`):**
   - Defines `substSingle` and `quotPoly C v w` via `MvPolynomial.optionEquivLeft`, proves
     weighted homogeneity (`substSingle_isWeightedHomogeneous`) and homogeneity of `[v : w]`
     (`quotPoly_isHomogeneous`), and proves vanishing of `Y`-dependence below `deg(w)`.
3. **VSBR Frontier Identities:**
   - Defines multi-wire frontier substitution `substFrontier` and proves `vsbr_gate_decomp` and
     `vsbr_quotient_decomp`, preparing `×`-balanced logarithmic-depth compilation in
     `PNP.VSBRBalancedCompilation`.
-/

namespace PNP.VSBRFrontierDecomp

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction

private theorem foldl_snoc_len {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_len step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem getD_append_left' {α : Type} (xs ys : List α) (d : α) {u : Nat} (hu : u < xs.length) :
    (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self' {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem foldl_snoc_prefix_ext {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      ∃ ext : List β, gs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext step gs (acc ++ [step acc g])
      exact ⟨step acc g :: ext, by simpa [List.append_assoc] using hext⟩

/-! ## Section 4: VSBR Frontier-Polynomial Decomposition (`[v : w]`) -/

section VSBRDecomposition

private theorem take_add_one_of_lt {α : Type} :
    ∀ (xs : List α) (u : Nat) (hu : u < xs.length), xs.take (u + 1) = xs.take u ++ [xs[u]]
  | [], _, hu => absurd hu (Nat.not_lt_zero _)
  | _ :: xs, 0, _ => by simp
  | x :: xs, u + 1, hu => by
      simp only [List.length_cons] at hu
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact take_add_one_of_lt xs u (Nat.lt_of_succ_lt_succ hu)

private theorem split_at_lt {α : Type} :
    ∀ (xs : List α) (u : Nat) (hu : u < xs.length), xs = xs.take u ++ (xs[u] :: xs.drop (u + 1))
  | [], _, hu => absurd hu (Nat.not_lt_zero _)
  | _ :: xs, 0, _ => by simp
  | x :: xs, u + 1, hu => by
      simp only [List.length_cons] at hu
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact split_at_lt xs u (Nat.lt_of_succ_lt_succ hu)

/-- Prefix characterization of every wire `u < C.gates.length` in a well-formed
`HomogArithDAG`: `C.gates.take k` is valid for every `k ≤ C.gates.length`, agrees with `C`
on `gateDeg` and `wirePoly`, and gate `u` satisfies `valid`, `degStep`, and `evalPolyStep`
against `C.gates.take u`. -/
theorem HomogArithDAG.gatesValidFrom_take {F : Type} {n : Nat}
    (gs : List (HomogGate F n)) (hval : HomogArithDAG.gatesValidFrom [] gs = true) (k : Nat) :
    HomogArithDAG.gatesValidFrom [] (gs.take k) = true := by
  have hsp := List.take_append_drop k gs
  have hv := hval
  rw [← hsp, HomogArithDAG.gatesValidFrom_append, Bool.and_eq_true] at hv
  exact hv.1

/-- `gateDeg` and `wirePoly` of `gs.take k` match `gs` on all wires `< k`. -/
theorem HomogArithDAG.take_deg_poly_eq {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) (k u : Nat) (hu : u < (gs.take k).length) :
    (HomogArithDAG.degWires (gs.take k)).getD u 0 = (HomogArithDAG.degWires gs).getD u 0 ∧
    (HomogArithDAG.polyWires (gs.take k)).getD u 0 = (HomogArithDAG.polyWires gs).getD u 0 := by
  have hsp := List.take_append_drop k gs
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← hsp]
    exact (HomogArithDAG.degWires_getD_append_left (gs.take k) (gs.drop k) hu).symm
  · conv_rhs => rw [← hsp]
    exact (HomogArithDAG.polyWires_getD_append_left (gs.take k) (gs.drop k) hu).symm

/-- Local step characterization at wire `u < gs.length` under `gatesValidFrom [] gs = true`. -/
theorem HomogArithDAG.wire_at_take {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) (hval : HomogArithDAG.gatesValidFrom [] gs = true)
    (u : Nat) (hu : u < gs.length) :
    gs[u].valid (HomogArithDAG.degWires (gs.take u)) = true ∧
    (HomogArithDAG.degWires gs).getD u 0 =
      gs[u].degStep (HomogArithDAG.degWires (gs.take u)) ∧
    (HomogArithDAG.polyWires gs).getD u 0 =
      gs[u].evalPolyStep (HomogArithDAG.polyWires (gs.take u)) := by
  have hsp := split_at_lt gs u hu
  have hv := hval
  rw [hsp, HomogArithDAG.gatesValidFrom_append, Bool.and_eq_true] at hv
  have hv2 := hv.2
  simp only [HomogArithDAG.gatesValidFrom, Bool.and_eq_true] at hv2
  have hdg : HomogArithDAG.degWiresFrom [] (gs.take u) = HomogArithDAG.degWires (gs.take u) := rfl
  rw [hdg] at hv2
  have htk_len : (gs.take u).length = u := by simp [List.length_take]; omega
  have htake1 : gs.take (u + 1) = gs.take u ++ [gs[u]] := take_add_one_of_lt gs u hu
  have hlt1 : u < (gs.take (u + 1)).length := by simp [List.length_take]; omega
  have heq := HomogArithDAG.take_deg_poly_eq gs (u + 1) u hlt1
  have hdg_snoc : HomogArithDAG.degWires (gs.take u ++ [gs[u]]) =
      HomogArithDAG.degWires (gs.take u) ++ [gs[u].degStep (HomogArithDAG.degWires (gs.take u))] := by
    simp only [HomogArithDAG.degWires, HomogArithDAG.degWiresFrom, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have hpl_snoc : HomogArithDAG.polyWires (gs.take u ++ [gs[u]]) =
      HomogArithDAG.polyWires (gs.take u) ++
        [gs[u].evalPolyStep (HomogArithDAG.polyWires (gs.take u))] := by
    simp only [HomogArithDAG.polyWires, HomogArithDAG.polyWiresFrom, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  refine ⟨hv2.1, ?_, ?_⟩
  · have hdg_len : (HomogArithDAG.degWires (gs.take u)).length = u := by
      rw [HomogArithDAG.degWires_length, htk_len]
    rw [← heq.1, htake1, hdg_snoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hdg_len, Nat.sub_self]
    rfl
  · have hpl_len : (HomogArithDAG.polyWires (gs.take u)).length = u := by
      rw [HomogArithDAG.polyWires_length, htk_len]
    rw [← heq.2, htake1, hpl_snoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hpl_len, Nat.sub_self]
    rfl

/-- Predicate deciding whether gate `u` in `C : HomogArithDAG F n` is a multiplicative frontier
gate for threshold `m`: `u < C.gates.length`, gate `u` is `.mul a b`, `m < C.gateDeg u`,
`C.gateDeg a ≤ m`, and `C.gateDeg b ≤ m`. -/
def isFrontierGate {F : Type} {n : Nat} (C : HomogArithDAG F n) (m u : Nat) : Bool :=
  match C.gates[u]? with
  | some (.mul a b) => decide (m < C.gateDeg u ∧ C.gateDeg a ≤ m ∧ C.gateDeg b ≤ m)
  | _               => false

/-- Ordered duplicate-free list of all multiplicative frontier gates in `C` for threshold `m`. -/
def frontierList {F : Type} {n : Nat} (C : HomogArithDAG F n) (m : Nat) : List Nat :=
  (List.range C.gates.length).filter (isFrontierGate C m)

/-- For a multiplication gate `u = .mul a b` in `C`, returns the child wire with larger
syntactic degree (breaking ties to `b`). -/
def heavyChild {F : Type} {n : Nat} (C : HomogArithDAG F n) (u : Nat) : Nat :=
  match C.gates.getD u (.zero 0) with
  | .mul a b => if C.gateDeg a ≤ C.gateDeg b then b else a
  | _        => 0

/-- For a multiplication gate `u = .mul a b` in `C`, returns the child wire with smaller
syntactic degree (breaking ties to `a`). -/
def lightChild {F : Type} {n : Nat} (C : HomogArithDAG F n) (u : Nat) : Nat :=
  match C.gates.getD u (.zero 0) with
  | .mul a b => if C.gateDeg a ≤ C.gateDeg b then a else b
  | _        => 0

/-- `frontierList C m` has no duplicates. -/
theorem frontierList_nodup {F : Type} {n : Nat} (C : HomogArithDAG F n) (m : Nat) :
    (frontierList C m).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Membership characterization for `frontierList C m`. -/
theorem frontierList_mem_iff {F : Type} {n : Nat} (C : HomogArithDAG F n) (m u : Nat) :
    u ∈ frontierList C m ↔ u < C.gates.length ∧ isFrontierGate C m u = true := by
  simp [frontierList, List.mem_filter, List.mem_range]

/-- Children `heavyChild` and `lightChild` specification at any `.mul a b` gate `u`. -/
theorem heavy_light_mul_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {u a b : Nat}
    (hu : u < C.gates.length) (hg : C.gates[u] = .mul a b) :
    heavyChild C u < u ∧
    lightChild C u < u ∧
    C.gateDeg (lightChild C u) ≤ C.gateDeg (heavyChild C u) ∧
    1 ≤ C.gateDeg (lightChild C u) ∧
    1 ≤ C.gateDeg (heavyChild C u) ∧
    C.gateDeg u = C.gateDeg (heavyChild C u) + C.gateDeg (lightChild C u) ∧
    2 * C.gateDeg (lightChild C u) ≤ C.gateDeg u ∧
    C.wirePoly u = C.wirePoly (heavyChild C u) * C.wirePoly (lightChild C u) := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨hv, hdeg, hpol⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 u hu
  rw [hg] at hv hdeg hpol
  simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq,
    HomogArithDAG.degWires_length] at hv
  have htk_len : (C.gates.take u).length = u := by simp [List.length_take]; omega
  have ha_lt : a < u := by omega
  have hb_lt : b < u := by omega
  have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates u a (by omega)
  have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates u b (by omega)
  have hdu : C.gateDeg u = C.gateDeg a + C.gateDeg b := by
    change (HomogArithDAG.degWires C.gates).getD u 0 =
      (HomogArithDAG.degWires C.gates).getD a 0 + (HomogArithDAG.degWires C.gates).getD b 0
    rw [hdeg]; simp only [HomogGate.degStep, ha_eq.1, hb_eq.1]
  have hda1 : 1 ≤ C.gateDeg a := by
    change 1 ≤ (HomogArithDAG.degWires C.gates).getD a 0
    rw [← ha_eq.1]; exact hv.1.2
  have hdb1 : 1 ≤ C.gateDeg b := by
    change 1 ≤ (HomogArithDAG.degWires C.gates).getD b 0
    rw [← hb_eq.1]; exact hv.2
  have hpu : C.wirePoly u = C.wirePoly a * C.wirePoly b := by
    change (HomogArithDAG.polyWires C.gates).getD u 0 =
      (HomogArithDAG.polyWires C.gates).getD a 0 * (HomogArithDAG.polyWires C.gates).getD b 0
    rw [hpol]; simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2]
  have hgd : C.gates.getD u (.zero 0) = .mul a b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hg]
  dsimp only [heavyChild, lightChild]
  rw [hgd]
  by_cases hle : C.gateDeg a ≤ C.gateDeg b
  · simp only [hle, ↓reduceIte]
    refine ⟨hb_lt, ha_lt, trivial, hda1, hdb1, by omega, by omega, ?_⟩
    rw [hpu, mul_comm]
  · simp only [hle, ↓reduceIte]
    refine ⟨ha_lt, hb_lt, by omega, hdb1, hda1, hdu, by omega, hpu⟩

/-- Frontier gate specification: every `u ∈ frontierList C m` is a `.mul` gate with
`m < C.gateDeg u ≤ 2 * m` and both children (and `heavyChild`/`lightChild`) having degree `≤ m`. -/
theorem frontierList_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m u : Nat}
    (hm : u ∈ frontierList C m) :
    ∃ a b : Nat,
      ∃ hu : u < C.gates.length,
        C.gates[u] = .mul a b ∧
        m < C.gateDeg u ∧
        C.gateDeg u ≤ 2 * m ∧
        C.gateDeg (heavyChild C u) ≤ m ∧
        C.gateDeg (lightChild C u) ≤ m ∧
        heavyChild C u < u ∧
        lightChild C u < u ∧
        C.gateDeg u = C.gateDeg (heavyChild C u) + C.gateDeg (lightChild C u) ∧
        C.wirePoly u = C.wirePoly (heavyChild C u) * C.wirePoly (lightChild C u) := by
  rw [frontierList_mem_iff] at hm
  obtain ⟨hu, hfr⟩ := hm
  unfold isFrontierGate at hfr
  rw [List.getElem?_eq_getElem hu] at hfr
  cases hg : C.gates[u] with
  | zero _   => simp [hg] at hfr
  | const _  => simp [hg] at hfr
  | var _    => simp [hg] at hfr
  | smul _ _ => simp [hg] at hfr
  | add _ _  => simp [hg] at hfr
  | mul a b  =>
      simp only [hg, decide_eq_true_eq] at hfr
      have hhl := heavy_light_mul_spec C hWF hu hg
      have hgd : C.gates.getD u (.zero 0) = .mul a b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hg]
      have hdeg_hc : C.gateDeg (heavyChild C u) ≤ m := by
        dsimp only [heavyChild]; rw [hgd]; dsimp only
        split_ifs <;> omega
      have hdeg_lc : C.gateDeg (lightChild C u) ≤ m := by
        dsimp only [lightChild]; rw [hgd]; dsimp only
        split_ifs <;> omega
      exact ⟨a, b, hu, hg, hfr.1, by omega, hdeg_hc, hdeg_lc, hhl.1, hhl.2.1,
        hhl.2.2.2.2.2.1, hhl.2.2.2.2.2.2.2⟩

private noncomputable def substStep1 {F : Type} [CommSemiring F] {n : Nat}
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

/-- Formal single-wire substitution along `gs`: replaces wire `w` with fresh formal variable
`MvPolynomial.X none` (`Y`) and input variables `i` with `MvPolynomial.X (some i)`. -/
noncomputable def substSingleWires {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) : List (MvPolynomial (Option (Fin n)) F) :=
  gs.foldl (fun vs g => vs ++ [substStep1 w vs g]) []

/-- Formal polynomial at wire `v` of `C` with wire `w` substituted by `MvPolynomial.X none`. -/
noncomputable def substSingle {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (w v : Nat) : MvPolynomial (Option (Fin n)) F :=
  (substSingleWires w C.gates).getD v 0

/-- **VSBR Gate-Quotient Polynomial (`[v : w]`):** coefficient of linear `Y` (`none`) in
`substSingle C w v` under `MvPolynomial.optionEquivLeft`. -/
noncomputable def quotPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (v w : Nat) : MvPolynomial (Fin n) F :=
  (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w v)).coeff 1

private theorem substSingleWires_length {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) :
    (substSingleWires w gs).length = gs.length := by
  unfold substSingleWires
  rw [foldl_snoc_len _ gs []]
  simp

private theorem substSingleWires_getD_append_left {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs₁ gs₂ : List (HomogGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (substSingleWires w (gs₁ ++ gs₂)).getD u 0 = (substSingleWires w gs₁).getD u 0 := by
  unfold substSingleWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext (substStep1 w) gs₂
    (gs₁.foldl (fun vs g => vs ++ [substStep1 w vs g]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun vs g => vs ++ [substStep1 w vs g]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

private theorem substSingleWires_at_take {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) (u : Nat) (hu : u < gs.length) :
    (substSingleWires w gs).getD u 0 =
      substStep1 w (substSingleWires w (gs.take u)) gs[u] := by
  have htake1 : gs.take (u + 1) = gs.take u ++ [gs[u]] := take_add_one_of_lt gs u hu
  have hlt1 : u < (gs.take (u + 1)).length := by simp [List.length_take]; omega
  have heq : (substSingleWires w (gs.take (u + 1))).getD u 0 = (substSingleWires w gs).getD u 0 := by
    have hsp := List.take_append_drop (u + 1) gs
    conv_rhs => rw [← hsp]
    exact (substSingleWires_getD_append_left w (gs.take (u + 1)) (gs.drop (u + 1)) hlt1).symm
  have hsnoc : substSingleWires w (gs.take u ++ [gs[u]]) =
      substSingleWires w (gs.take u) ++ [substStep1 w (substSingleWires w (gs.take u)) gs[u]] := by
    simp only [substSingleWires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have htk_len : (substSingleWires w (gs.take u)).length = u := by
    rw [substSingleWires_length, List.length_take]; omega
  rw [← heq, htake1, hsnoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), htk_len, Nat.sub_self]
  rfl

private theorem substSingleWires_take_getD {F : Type} [CommSemiring F] {n : Nat}
    (w : Nat) (gs : List (HomogGate F n)) (k u : Nat) (hu : u < (gs.take k).length) :
    (substSingleWires w (gs.take k)).getD u 0 = (substSingleWires w gs).getD u 0 := by
  have hsp := List.take_append_drop k gs
  conv_rhs => rw [← hsp]
  exact (substSingleWires_getD_append_left w (gs.take k) (gs.drop k) hu).symm

/-- Weight assignment on `Option (Fin n)` giving `none` weight `wDeg` and each `some i` weight `1`. -/
private def wtSingle {n : Nat} (wDeg : Nat) : Option (Fin n) → Nat
  | none   => wDeg
  | some _ => 1

/-- Every wire `v < C.gates.length` in `substSingle C w v` is `(wtSingle (C.gateDeg w))`-weighted
homogeneous of exact degree `C.gateDeg v`. -/
theorem substSingle_isWeightedHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (w : Nat) :
    ∀ v < C.gates.length,
      (substSingle C w v).IsWeightedHomogeneous (wtSingle (C.gateDeg w)) (C.gateDeg v) := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, hdeg, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
      have hss := substSingleWires_at_take w C.gates v hv
      have hlen : (substSingleWires w (C.gates.take v)).length = v := by
        rw [substSingleWires_length, List.length_take]; omega
      change ((substSingleWires w C.gates).getD v 0).IsWeightedHomogeneous
        (wtSingle (C.gateDeg w)) ((HomogArithDAG.degWires C.gates).getD v 0)
      rw [hss]
      unfold substStep1
      rw [hlen]
      split_ifs with heq
      · rw [heq]
        exact MvPolynomial.isWeightedHomogeneous_X F (wtSingle (C.gateDeg w)) none
      · cases hg : C.gates[v] with
        | zero d =>
            dsimp only
            rw [hdeg, hg]; simp only [HomogGate.degStep]
            exact MvPolynomial.isWeightedHomogeneous_zero (R := F) (wtSingle (C.gateDeg w)) _
        | const c =>
            dsimp only
            rw [hdeg, hg]; simp only [HomogGate.degStep]
            exact MvPolynomial.isWeightedHomogeneous_C (wtSingle (C.gateDeg w)) c
        | var i =>
            dsimp only
            rw [hdeg, hg]; simp only [HomogGate.degStep]
            simpa [wtSingle] using
              (MvPolynomial.isWeightedHomogeneous_X F (wtSingle (C.gateDeg w)) (some i))
        | smul c a =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            rw [hdeg, hss_a]; simp only [HomogGate.degStep, ha_eq.1]
            exact (ih a ha (lt_trans ha hv)).C_mul c
        | add a b =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            have hss_b : (substSingleWires w (C.gates.take v)).getD b 0 = substSingle C w b :=
              substSingleWires_take_getD w C.gates v b (by simp [List.length_take]; omega)
            rw [hdeg, hss_a, hss_b]; simp only [HomogGate.degStep, ha_eq.1]
            have hab : C.gateDeg a = C.gateDeg b := by
              change (HomogArithDAG.degWires C.gates).getD a 0 =
                (HomogArithDAG.degWires C.gates).getD b 0
              rw [← ha_eq.1, ← hb_eq.1]; exact hgv.2
            exact (ih a ha (lt_trans ha hv)).add (hab ▸ ih b hb (lt_trans hb hv))
        | mul a b =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            have hss_b : (substSingleWires w (C.gates.take v)).getD b 0 = substSingle C w b :=
              substSingleWires_take_getD w C.gates v b (by simp [List.length_take]; omega)
            rw [hdeg, hss_a, hss_b]; simp only [HomogGate.degStep, ha_eq.1, hb_eq.1]
            exact (ih a ha (lt_trans ha hv)).mul (ih b hb (lt_trans hb hv))

/-- Evaluating `substSingle C w v` at `none := C.wirePoly w` and `some i := MvPolynomial.X i`
recovers `C.wirePoly v`. -/
theorem substSingle_eval_self {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (w : Nat) :
    ∀ v < C.gates.length,
      MvPolynomial.aeval (fun o => Option.elim o (C.wirePoly w) MvPolynomial.X)
        (substSingle C w v) = C.wirePoly v := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, _, hpol⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
      have hss := substSingleWires_at_take w C.gates v hv
      have hlen : (substSingleWires w (C.gates.take v)).length = v := by
        rw [substSingleWires_length, List.length_take]; omega
      change MvPolynomial.aeval (fun o => Option.elim o (C.wirePoly w) MvPolynomial.X)
        ((substSingleWires w C.gates).getD v 0) = C.wirePoly v
      rw [hss]; unfold substStep1; rw [hlen]
      split_ifs with heq
      · rw [heq]; simp
      · cases hg : C.gates[v] with
        | zero _ =>
            change MvPolynomial.aeval _ 0 = (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hpol, hg]; simp [HomogGate.evalPolyStep]
        | const c =>
            change MvPolynomial.aeval _ (MvPolynomial.C c) =
              (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hpol, hg]; simp [HomogGate.evalPolyStep]
        | var i =>
            change MvPolynomial.aeval _ (MvPolynomial.X (some i)) =
              (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hpol, hg]; simp [HomogGate.evalPolyStep]
        | smul c a =>
            rw [hg] at hgv hpol
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            change MvPolynomial.aeval _ (MvPolynomial.C c * _) =
              (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hss_a, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
              ih a ha (lt_trans ha hv), hpol]
            simp only [HomogGate.evalPolyStep, ha_eq.2]; rfl
        | add a b =>
            rw [hg] at hgv hpol
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            have hss_b : (substSingleWires w (C.gates.take v)).getD b 0 = substSingle C w b :=
              substSingleWires_take_getD w C.gates v b (by simp [List.length_take]; omega)
            change MvPolynomial.aeval _ (_ + _) = (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hss_a, hss_b, map_add, ih a ha (lt_trans ha hv), ih b hb (lt_trans hb hv), hpol]
            simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2]; rfl
        | mul a b =>
            rw [hg] at hgv hpol
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hss_a : (substSingleWires w (C.gates.take v)).getD a 0 = substSingle C w a :=
              substSingleWires_take_getD w C.gates v a (by simp [List.length_take]; omega)
            have hss_b : (substSingleWires w (C.gates.take v)).getD b 0 = substSingle C w b :=
              substSingleWires_take_getD w C.gates v b (by simp [List.length_take]; omega)
            change MvPolynomial.aeval _ (_ * _) = (HomogArithDAG.polyWires C.gates).getD v 0
            rw [hss_a, hss_b, map_mul, ih a ha (lt_trans ha hv), ih b hb (lt_trans hb hv), hpol]
            simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2]; rfl

private theorem option_monomial_split {F S : Type} [CommSemiring F] (d : Option S →₀ Nat) (c : F) :
    MvPolynomial.monomial d c =
      MvPolynomial.rename some (MvPolynomial.monomial
        (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h)) c) *
      MvPolynomial.X none ^ d none := by
  rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  refine congr_arg (fun e => MvPolynomial.monomial e c) ?_
  refine Finsupp.ext fun (x : Option S) => ?_
  cases x with
  | none =>
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      have hnot : (none : Option S) ∉ Set.range (some : S → Option S) := by simp
      have h0 : (Finsupp.mapDomain some
          (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h))) none = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
      rw [h0, Nat.zero_add]
  | some i =>
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective S),
        Finsupp.single_eq_of_ne (by simp), Nat.add_zero]
      rfl

private theorem optionEquivLeft_rename_some {F S : Type} [CommSemiring F]
    (Q : MvPolynomial S F) :
    MvPolynomial.optionEquivLeft F S (MvPolynomial.rename some Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some,
        map_mul]

private theorem optionEquivLeft_monomial_split {F S : Type} [CommSemiring F]
    (d : Option S →₀ Nat) (c : F) :
    MvPolynomial.optionEquivLeft F S (MvPolynomial.monomial d c) =
      Polynomial.C (MvPolynomial.monomial
        (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h)) c) * Polynomial.X ^ d none := by
  conv_lhs => rw [option_monomial_split d c]
  rw [map_mul, map_pow, optionEquivLeft_rename_some, MvPolynomial.optionEquivLeft_X_none]

private theorem weight_single_eval {n : Nat} (wDeg : Nat) (d : Option (Fin n) →₀ Nat) :
    Finsupp.weight (wtSingle wDeg) d =
      d none * wDeg +
        (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h)).degree := by
  have hsp := congr_arg (Finsupp.weight (wtSingle (n := n) wDeg)) (by
    refine Finsupp.ext fun (x : Option (Fin n)) => ?_
    cases x with
    | none =>
        have hnot : (none : Option (Fin n)) ∉ Set.range (some : Fin n → Option (Fin n)) := by simp
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Nat.add_zero]
    | some i =>
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (by simp), Nat.zero_add,
          Finsupp.mapDomain_apply_of_injective (Option.some_injective (Fin n))]
        rfl :
    d = Finsupp.single none (d none) +
      Finsupp.mapDomain some (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h)))
  have hl : (Finsupp.weight (wtSingle (n := n) wDeg))
      (Finsupp.single none (d none) +
        Finsupp.mapDomain some (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h))) =
      d none * wDeg + (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h)).degree := by
    rw [map_add, Finsupp.weight_single, smul_eq_mul, wtSingle]
    congr 1
    change (Finsupp.linearCombination Nat (wtSingle (n := n) wDeg))
      (Finsupp.mapDomain some (d.comapDomain some (fun _ _ _ _ h => Option.some.inj h))) = _
    rw [Finsupp.linearCombination_mapDomain]
    change Finsupp.weight (wtSingle (n := n) wDeg ∘ some) _ = _
    have hwt : wtSingle (n := n) wDeg ∘ some = (fun _ : Fin n => 1) := by funext i; rfl
    rw [hwt, ← Finsupp.degree_eq_weight_one]
  exact hsp.trans hl

/-- `quotPoly C v w` (`[v : w]`) is homogeneous of degree `C.gateDeg v - C.gateDeg w` whenever
`C.gateDeg w ≤ C.gateDeg v`. -/
theorem quotPoly_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {v w : Nat}
    (hv : v < C.gates.length) (hle : C.gateDeg w ≤ C.gateDeg v) :
    (quotPoly C v w).IsHomogeneous (C.gateDeg v - C.gateDeg w) := by
  have hwh := substSingle_isWeightedHomogeneous C hWF w v hv
  unfold quotPoly
  rw [MvPolynomial.as_sum (p := substSingle C w v), map_sum, Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [optionEquivLeft_monomial_split, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1
  · have hnz : (substSingle C w v).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hwh hnz
    rw [weight_single_eval, h1.symm, Nat.one_mul] at hw
    intro e he
    rw [MvPolynomial.coeff_monomial] at he
    split_ifs at he with heq
    · rw [← heq]
      change (Finsupp.weight (fun _ : Fin n => 1)) _ = _
      rw [← Finsupp.degree_eq_weight_one]
      omega
    · exact absurd rfl he
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- If `C.gateDeg v < C.gateDeg w`, then wire `w` cannot appear in `substSingle C w v`, so
`substSingle C w v` equals `MvPolynomial.rename some (C.wirePoly v)`. -/
theorem substSingle_eq_rename_of_deg_lt {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {v w : Nat}
    (hv : v < C.gates.length) (hlt : C.gateDeg v < C.gateDeg w) :
    substSingle C w v = MvPolynomial.rename some (C.wirePoly v) := by
  have hwh := substSingle_isWeightedHomogeneous C hWF w v hv
  have h0 : ∀ d ∈ (substSingle C w v).support, d none = 0 := by
    intro d hd
    have hw := hwh (MvPolynomial.mem_support_iff.mp hd)
    rw [weight_single_eval] at hw
    by_contra hne
    have h1 : 1 ≤ d none := Nat.pos_of_ne_zero hne
    have hm : C.gateDeg w ≤ d none * C.gateDeg w := Nat.le_mul_of_pos_left _ h1
    omega
  let Q : MvPolynomial (Fin n) F :=
    (MvPolynomial.optionEquivLeft F (Fin n) (substSingle C w v)).coeff 0
  have hren : substSingle C w v = MvPolynomial.rename some Q := by
    apply (MvPolynomial.optionEquivLeft F (Fin n)).injective
    rw [optionEquivLeft_rename_some]
    dsimp only [Q]
    rw [MvPolynomial.as_sum (p := substSingle C w v), map_sum, Polynomial.finsetSum_coeff,
      map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [optionEquivLeft_monomial_split, h0 d hd, pow_zero, mul_one, Polynomial.coeff_C_zero]
  have hev := substSingle_eval_self C hWF w v hv
  rw [hren] at hev
  have hq : MvPolynomial.aeval (fun o => Option.elim o (C.wirePoly w) MvPolynomial.X)
      (MvPolynomial.rename some Q) = Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => simp [hp]
  rw [hq] at hev
  rw [hren, hev]

private theorem quotPoly_mul_of_deg_lt {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {a b w : Nat}
    (ha : a < C.gates.length) (_hb : b < C.gates.length)
    (hlta : C.gateDeg a < C.gateDeg w) :
    (MvPolynomial.optionEquivLeft F (Fin n)
      (substSingle C w b * substSingle C w a)).coeff 1 =
      quotPoly C b w * C.wirePoly a := by
  rw [substSingle_eq_rename_of_deg_lt C hWF ha hlta, map_mul, optionEquivLeft_rename_some,
    mul_comm _ (Polynomial.C (C.wirePoly a)), Polynomial.coeff_C_mul, mul_comm]
  rfl

private noncomputable def substFrontierStep {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat)
    (vals : List (MvPolynomial (Option (Nat ⊕ Fin n)) F)) (g : HomogGate F n) :
    MvPolynomial (Option (Nat ⊕ Fin n)) F :=
  if wOpt = some vals.length then MvPolynomial.X none
  else if isFrontierGate C m vals.length then MvPolynomial.X (some (Sum.inl vals.length))
  else match g with
    | .zero _   => 0
    | .const c  => MvPolynomial.C c
    | .var i    => MvPolynomial.X (some (Sum.inr i))
    | .smul c a => MvPolynomial.C c * vals.getD a 0
    | .add a b  => vals.getD a 0 + vals.getD b 0
    | .mul a b  => vals.getD a 0 * vals.getD b 0

/-- Multi-wire frontier substitution along `gs`: replaces an optional target wire `wOpt` with
`none` (`Y`) and every frontier gate `u ∈ Frontier(C, m)` (other than `wOpt`) with `some (inl u)`
(`Z_u`). -/
noncomputable def substFrontierWires {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (gs : List (HomogGate F n)) :
    List (MvPolynomial (Option (Nat ⊕ Fin n)) F) :=
  gs.foldl (fun vs g => vs ++ [substFrontierStep C m wOpt vs g]) []

/-- Formal frontier-substituted polynomial at wire `v` of `C`. -/
noncomputable def substFrontier {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (v : Nat) :
    MvPolynomial (Option (Nat ⊕ Fin n)) F :=
  (substFrontierWires C m wOpt C.gates).getD v 0

private theorem substFrontierWires_length {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (gs : List (HomogGate F n)) :
    (substFrontierWires C m wOpt gs).length = gs.length := by
  unfold substFrontierWires
  rw [foldl_snoc_len _ gs []]
  simp

private theorem substFrontierWires_getD_append_left {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (gs₁ gs₂ : List (HomogGate F n))
    {u : Nat} (hu : u < gs₁.length) :
    (substFrontierWires C m wOpt (gs₁ ++ gs₂)).getD u 0 =
      (substFrontierWires C m wOpt gs₁).getD u 0 := by
  unfold substFrontierWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext (substFrontierStep C m wOpt) gs₂
    (gs₁.foldl (fun vs g => vs ++ [substFrontierStep C m wOpt vs g]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun vs g => vs ++ [substFrontierStep C m wOpt vs g]) []).length =
      gs₁.length by rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

private theorem substFrontierWires_at_take {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (u : Nat) (hu : u < C.gates.length) :
    substFrontier C m wOpt u =
      substFrontierStep C m wOpt (substFrontierWires C m wOpt (C.gates.take u)) C.gates[u] := by
  have htake1 : C.gates.take (u + 1) = C.gates.take u ++ [C.gates[u]] :=
    take_add_one_of_lt C.gates u hu
  have hlt1 : u < (C.gates.take (u + 1)).length := by simp [List.length_take]; omega
  have heq : (substFrontierWires C m wOpt (C.gates.take (u + 1))).getD u 0 =
      substFrontier C m wOpt u := by
    have hsp := List.take_append_drop (u + 1) C.gates
    change (substFrontierWires C m wOpt (C.gates.take (u + 1))).getD u 0 =
      (substFrontierWires C m wOpt C.gates).getD u 0
    conv_rhs => rw [← hsp]
    exact (substFrontierWires_getD_append_left C m wOpt
      (C.gates.take (u + 1)) (C.gates.drop (u + 1)) hlt1).symm
  have hsnoc : substFrontierWires C m wOpt (C.gates.take u ++ [C.gates[u]]) =
      substFrontierWires C m wOpt (C.gates.take u) ++
        [substFrontierStep C m wOpt (substFrontierWires C m wOpt (C.gates.take u)) C.gates[u]] := by
    simp only [substFrontierWires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have htk_len : (substFrontierWires C m wOpt (C.gates.take u)).length = u := by
    rw [substFrontierWires_length, List.length_take]; omega
  rw [← heq, htake1, hsnoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), htk_len, Nat.sub_self]
  rfl

private theorem substFrontierWires_take_getD {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (m : Nat) (wOpt : Option Nat) (k u : Nat)
    (hu : u < (C.gates.take k).length) :
    (substFrontierWires C m wOpt (C.gates.take k)).getD u 0 = substFrontier C m wOpt u := by
  have hsp := List.take_append_drop k C.gates
  change (substFrontierWires C m wOpt (C.gates.take k)).getD u 0 =
    (substFrontierWires C m wOpt C.gates).getD u 0
  conv_rhs => rw [← hsp]
  exact (substFrontierWires_getD_append_left C m wOpt (C.gates.take k) (C.gates.drop k) hu).symm

private def wtFrontier {F : Type} {n : Nat} (C : HomogArithDAG F n) (wDeg : Nat) :
    Option (Nat ⊕ Fin n) → Nat
  | none              => wDeg
  | some (Sum.inl u)  => C.gateDeg u
  | some (Sum.inr _)  => 1

private theorem substFrontier_isWeightedHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (m : Nat) (wOpt : Option Nat) :
    let wDeg := match wOpt with | none => 0 | some w => C.gateDeg w
    ∀ v < C.gates.length,
      (substFrontier C m wOpt v).IsWeightedHomogeneous (wtFrontier C wDeg) (C.gateDeg v) := by
  intro wDeg v hv
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, hdeg, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
      have hsf := substFrontierWires_at_take C m wOpt v hv
      have hlen : (substFrontierWires C m wOpt (C.gates.take v)).length = v := by
        rw [substFrontierWires_length, List.length_take]; omega
      rw [hsf]; unfold substFrontierStep; rw [hlen]
      split_ifs with hw hfr
      · have hweq : wDeg = C.gateDeg v := by dsimp only [wDeg]; rw [hw]
        rw [← hweq]
        simpa [wtFrontier] using (MvPolynomial.isWeightedHomogeneous_X F (wtFrontier C wDeg) none)
      · simpa [wtFrontier] using
          (MvPolynomial.isWeightedHomogeneous_X F (wtFrontier C wDeg) (some (Sum.inl v)))
      · cases hg : C.gates[v] with
        | zero _ =>
            change MvPolynomial.IsWeightedHomogeneous (wtFrontier C wDeg) 0 (C.gateDeg v)
            exact MvPolynomial.isWeightedHomogeneous_zero (R := F) (wtFrontier C wDeg) _
        | const c =>
            change (MvPolynomial.C c).IsWeightedHomogeneous (wtFrontier C wDeg) (C.gateDeg v)
            have hd0 : C.gateDeg v = 0 := by
              change (HomogArithDAG.degWires C.gates).getD v 0 = 0
              rw [hdeg, hg]; rfl
            rw [hd0]; exact MvPolynomial.isWeightedHomogeneous_C (wtFrontier C wDeg) c
        | var i =>
            change (MvPolynomial.X (some (Sum.inr i))).IsWeightedHomogeneous
              (wtFrontier C wDeg) (C.gateDeg v)
            have hd1 : C.gateDeg v = 1 := by
              change (HomogArithDAG.degWires C.gates).getD v 0 = 1
              rw [hdeg, hg]; rfl
            rw [hd1]
            simpa [wtFrontier] using
              (MvPolynomial.isWeightedHomogeneous_X F (wtFrontier C wDeg) (some (Sum.inr i)))
        | smul c a =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            change (MvPolynomial.C c * (substFrontierWires C m wOpt (C.gates.take v)).getD a 0).IsWeightedHomogeneous
              (wtFrontier C wDeg) (C.gateDeg v)
            have hdv : C.gateDeg v = C.gateDeg a := by
              change (HomogArithDAG.degWires C.gates).getD v 0 =
                (HomogArithDAG.degWires C.gates).getD a 0
              rw [hdeg]; simp only [HomogGate.degStep, ha_eq.1]
            rw [hdv, hsf_a]
            exact (ih a ha (lt_trans ha hv)).C_mul c
        | add a b =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            change MvPolynomial.IsWeightedHomogeneous (wtFrontier C wDeg) (_ + _) (C.gateDeg v)
            have hdv : C.gateDeg v = C.gateDeg a := by
              change (HomogArithDAG.degWires C.gates).getD v 0 =
                (HomogArithDAG.degWires C.gates).getD a 0
              rw [hdeg]; simp only [HomogGate.degStep, ha_eq.1]
            have hab : C.gateDeg a = C.gateDeg b := by
              change (HomogArithDAG.degWires C.gates).getD a 0 =
                (HomogArithDAG.degWires C.gates).getD b 0
              rw [← ha_eq.1, ← hb_eq.1]; exact hgv.2
            rw [hdv, hsf_a, hsf_b]
            exact (ih a ha (lt_trans ha hv)).add (hab ▸ ih b hb (lt_trans hb hv))
        | mul a b =>
            dsimp only
            rw [hg] at hgv hdeg
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a (by simp [List.length_take]; omega)
            have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b (by simp [List.length_take]; omega)
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            change MvPolynomial.IsWeightedHomogeneous (wtFrontier C wDeg) (_ * _) (C.gateDeg v)
            have hdv : C.gateDeg v = C.gateDeg a + C.gateDeg b := by
              change (HomogArithDAG.degWires C.gates).getD v 0 =
                (HomogArithDAG.degWires C.gates).getD a 0 + (HomogArithDAG.degWires C.gates).getD b 0
              rw [hdeg]; simp only [HomogGate.degStep, ha_eq.1, hb_eq.1]
            rw [hdv, hsf_a, hsf_b]
            exact (ih a ha (lt_trans ha hv)).mul (ih b hb (lt_trans hb hv))

private theorem substFrontier_eval_gen {F R : Type} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {n : Nat} (C : HomogArithDAG F n) (hWF : C.WellFormed = true)
    (m : Nat) (wOpt : Option Nat) (φ : Option (Nat ⊕ Fin n) → R)
    (target : Nat → R)
    (hw_ok : ∀ w, wOpt = some w → w < C.gates.length → φ none = target w)
    (hfr_ok : ∀ u, u < C.gates.length → isFrontierGate C m u = true →
      φ (some (Sum.inl u)) = target u)
    (hgate_ok : ∀ (v : Nat) (hv : v < C.gates.length), wOpt ≠ some v → isFrontierGate C m v = false →
      match C.gates[v] with
      | .zero _   => target v = 0
      | .const c  => target v = algebraMap F R c
      | .var i    => target v = φ (some (Sum.inr i))
      | .smul c a => target v = algebraMap F R c * target a
      | .add a b  => target v = target a + target b
      | .mul a b  => target v = target a * target b) :
    ∀ v < C.gates.length, MvPolynomial.aeval φ (substFrontier C m wOpt v) = target v := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
      have hsf := substFrontierWires_at_take C m wOpt v hv
      have hlen : (substFrontierWires C m wOpt (C.gates.take v)).length = v := by
        rw [substFrontierWires_length, List.length_take]; omega
      rw [hsf]; unfold substFrontierStep; rw [hlen]
      split_ifs with hw hfr
      · simp only [MvPolynomial.aeval_X]
        exact hw_ok v hw hv
      · simp only [MvPolynomial.aeval_X]
        exact hfr_ok v hv hfr
      · have hfrf : isFrontierGate C m v = false := Bool.eq_false_iff.mpr hfr
        have hg_step := hgate_ok v hv hw hfrf
        cases hg : C.gates[v] with
        | zero d => simp [hg] at hg_step; rw [hg_step]; simp
        | const c => simp [hg] at hg_step; rw [hg_step]; simp
        | var i => simp [hg] at hg_step; rw [hg_step]; simp
        | smul c a =>
            dsimp only
            rw [hg] at hgv hg_step
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            rw [hsf_a, map_mul, MvPolynomial.aeval_C, ih a ha (lt_trans ha hv), hg_step]
        | add a b =>
            dsimp only
            rw [hg] at hgv hg_step
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b, map_add, ih a ha (lt_trans ha hv), ih b hb (lt_trans hb hv), hg_step]
        | mul a b =>
            dsimp only
            rw [hg] at hgv hg_step
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b, map_mul, ih a ha (lt_trans ha hv), ih b hb (lt_trans hb hv), hg_step]

private theorem substFrontier_support_vars {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (m : Nat) (wOpt : Option Nat) :
    ∀ v < C.gates.length, ∀ d ∈ (substFrontier C m wOpt v).support,
      (∀ u, d (some (Sum.inl u)) ≠ 0 → u ∈ frontierList C m) ∧
      (wOpt = none → d none = 0) := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
      have hsf := substFrontierWires_at_take C m wOpt v hv
      have hlen : (substFrontierWires C m wOpt (C.gates.take v)).length = v := by
        rw [substFrontierWires_length, List.length_take]; omega
      rw [hsf]; unfold substFrontierStep; rw [hlen]
      intro d hd
      split_ifs at hd with hw hfr
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
        split_ifs at hd with hdx
        · rw [← hdx]
          refine ⟨fun u hnz => by simp at hnz, fun hnone => by simp [hnone] at hw⟩
        · exact absurd rfl hd
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
        split_ifs at hd with hdx
        · rw [← hdx]
          refine ⟨fun u hnz => ?_, fun _ => by simp⟩
          simp only [Finsupp.single_apply] at hnz
          split_ifs at hnz with hux
          · injection hux with hu
            cases hu
            exact (frontierList_mem_iff C m v).mpr ⟨hv, hfr⟩
          · exact absurd rfl hnz
        · exact absurd rfl hd
      · have hsup_mul_add : ∀ {p q : MvPolynomial (Option (Nat ⊕ Fin n)) F},
            (∀ e ∈ p.support, (∀ u, e (some (Sum.inl u)) ≠ 0 → u ∈ frontierList C m) ∧
              (wOpt = none → e none = 0)) →
            (∀ e ∈ q.support, (∀ u, e (some (Sum.inl u)) ≠ 0 → u ∈ frontierList C m) ∧
              (wOpt = none → e none = 0)) →
            ∀ e ∈ (p * q).support,
              (∀ u, e (some (Sum.inl u)) ≠ 0 → u ∈ frontierList C m) ∧
              (wOpt = none → e none = 0) := by
          intro p q hp hq e he
          have he2 := Finset.mem_of_subset (MvPolynomial.support_mul p q) he
          rw [Finset.mem_add] at he2
          rcases he2 with ⟨e1, he1, e2, he2, rfl⟩
          refine ⟨fun u hu => ?_, fun hnone => by
            simp [(hp e1 he1).2 hnone, (hq e2 he2).2 hnone]⟩
          simp only [Finsupp.coe_add, Pi.add_apply, ne_eq, Nat.add_eq_zero_iff, not_and] at hu
          by_cases h1 : e1 (some (Sum.inl u)) = 0
          · exact (hq e2 he2).1 u (hu h1)
          · exact (hp e1 he1).1 u h1
        cases hg : C.gates[v] with
        | zero _ => simp [hg] at hd
        | const c =>
            classical
            rw [hg] at hd; dsimp only at hd
            rw [MvPolynomial.support_C] at hd
            split_ifs at hd
            · exact absurd hd (Finset.notMem_empty _)
            · rw [Finset.mem_singleton] at hd; rw [hd]; simp
        | var i =>
            rw [hg] at hd; dsimp only at hd
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
            split_ifs at hd with hdx
            · rw [← hdx]; simp
            · exact absurd rfl hd
        | smul c a =>
            classical
            rw [hg] at hgv hd; dsimp only at hd
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            rw [hsf_a] at hd
            have hd2 := Finset.mem_of_subset (MvPolynomial.support_mul (MvPolynomial.C c) _) hd
            rw [Finset.mem_add] at hd2
            rcases hd2 with ⟨e1, he1, e2, he2, rfl⟩
            rw [MvPolynomial.support_C] at he1
            split_ifs at he1
            · exact absurd he1 (Finset.notMem_empty _)
            · rw [Finset.mem_singleton] at he1; rw [he1, zero_add]
              exact ih a ha (lt_trans ha hv) _ he2
        | add a b =>
            rw [hg] at hgv hd; dsimp only at hd
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b] at hd
            have hd2 := Finset.mem_of_subset MvPolynomial.support_add hd
            rw [Finset.mem_union] at hd2
            rcases hd2 with hd1 | hd2
            · exact ih a ha (lt_trans ha hv) _ hd1
            · exact ih b hb (lt_trans hb hv) _ hd2
        | mul a b =>
            rw [hg] at hgv hd; dsimp only at hd
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgv
            have ha : a < v := by omega
            have hb : b < v := by omega
            have hsf_a := substFrontierWires_take_getD C m wOpt v a (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m wOpt v b (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b] at hd
            exact hsup_mul_add (ih a ha (lt_trans ha hv)) (ih b hb (lt_trans hb hv)) _ hd

private theorem substFrontier_eval_zeroZ {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (m : Nat) (hm : 1 ≤ m)
    (wOpt : Option Nat) (hwDeg : ∀ w, wOpt = some w → C.gateDeg w ≤ m)
    (Q : MvPolynomial (Option (Fin n)) F) :
    ∀ v < C.gates.length,
      MvPolynomial.aeval
        (fun o => Option.elim o Q (Sum.elim (fun _ => (0 : MvPolynomial (Option (Fin n)) F))
          (fun i => MvPolynomial.X (some i))))
        (substFrontier C m wOpt v) =
        if m < C.gateDeg v then 0
        else MvPolynomial.aeval
          (fun o => Option.elim o Q (Sum.elim (fun _ => (0 : MvPolynomial (Option (Fin n)) F))
            (fun i => MvPolynomial.X (some i))))
          (substFrontier C m wOpt v) := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro v hv
  split_ifs with hmv
  · induction v using Nat.strongRecOn with
    | ind v ih =>
        obtain ⟨hgv, hdeg, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 v hv
        have hsf := substFrontierWires_at_take C m wOpt v hv
        have hlen : (substFrontierWires C m wOpt (C.gates.take v)).length = v := by
          rw [substFrontierWires_length, List.length_take]; omega
        rw [hsf]; unfold substFrontierStep; rw [hlen]
        split_ifs with hw hfr
        · exfalso; have := hwDeg v hw; omega
        · simp
        · cases hg : C.gates[v] with
          | zero _ => dsimp only; simp
          | const c =>
              dsimp only
              have hd0 : C.gateDeg v = 0 := by
                change (HomogArithDAG.degWires C.gates).getD v 0 = 0
                rw [hdeg, hg]; rfl
              omega
          | var i =>
              dsimp only
              have hd1 : C.gateDeg v = 1 := by
                change (HomogArithDAG.degWires C.gates).getD v 0 = 1
                rw [hdeg, hg]; rfl
              omega
          | smul c a =>
              dsimp only
              rw [hg] at hgv hdeg
              simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                decide_eq_true_eq] at hgv
              have ha : a < v := by omega
              have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
                (by simp [List.length_take]; omega)
              have hda : m < C.gateDeg a := by
                change m < (HomogArithDAG.degWires C.gates).getD a 0
                rw [← ha_eq.1]; change m < (HomogArithDAG.degWires C.gates).getD v 0 at hmv
                rw [hdeg] at hmv; exact hmv
              have hsf_a := substFrontierWires_take_getD C m wOpt v a
                (by simp [List.length_take]; omega)
              rw [hsf_a, map_mul, ih a ha (lt_trans ha hv) hda, mul_zero]
          | add a b =>
              dsimp only
              rw [hg] at hgv hdeg
              simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                Bool.and_eq_true, decide_eq_true_eq] at hgv
              have ha : a < v := by omega
              have hb : b < v := by omega
              have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
                (by simp [List.length_take]; omega)
              have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b
                (by simp [List.length_take]; omega)
              have hda : m < C.gateDeg a := by
                change m < (HomogArithDAG.degWires C.gates).getD a 0
                rw [← ha_eq.1]; change m < (HomogArithDAG.degWires C.gates).getD v 0 at hmv
                rw [hdeg] at hmv; exact hmv
              have hdb : m < C.gateDeg b := by
                change m < (HomogArithDAG.degWires C.gates).getD b 0
                rw [← hb_eq.1]
                have hab : (HomogArithDAG.degWires (C.gates.take v)).getD a 0 =
                    (HomogArithDAG.degWires (C.gates.take v)).getD b 0 := hgv.2
                rw [← hab, ha_eq.1]; exact hda
              have hsf_a := substFrontierWires_take_getD C m wOpt v a
                (by simp [List.length_take]; omega)
              have hsf_b := substFrontierWires_take_getD C m wOpt v b
                (by simp [List.length_take]; omega)
              rw [hsf_a, hsf_b, map_add, ih a ha (lt_trans ha hv) hda,
                ih b hb (lt_trans hb hv) hdb, add_zero]
          | mul a b =>
              dsimp only
              rw [hg] at hgv hdeg
              simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
                Bool.and_eq_true, decide_eq_true_eq] at hgv
              have ha : a < v := by omega
              have hb : b < v := by omega
              have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
                (by simp [List.length_take]; omega)
              have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b
                (by simp [List.length_take]; omega)
              have hfr_false : isFrontierGate C m v = false := by
                cases hfr2 : isFrontierGate C m v
                · rfl
                · exact absurd hfr2 hfr
              unfold isFrontierGate at hfr_false
              rw [List.getElem?_eq_getElem hv, hg] at hfr_false
              simp only [hmv, true_and, decide_eq_false_iff_not, not_and, not_le] at hfr_false
              have hsf_a := substFrontierWires_take_getD C m wOpt v a
                (by simp [List.length_take]; omega)
              have hsf_b := substFrontierWires_take_getD C m wOpt v b
                (by simp [List.length_take]; omega)
              rw [hsf_a, hsf_b, map_mul]
              by_cases hma : m < C.gateDeg a
              · rw [ih a ha (lt_trans ha hv) hma, zero_mul]
              · have hle_a : C.gateDeg a ≤ m := Nat.le_of_not_lt hma
                have hmb : m < C.gateDeg b := hfr_false hle_a
                rw [ih b hb (lt_trans hb hv) hmb, mul_zero]
  · rfl

private theorem substFrontier_support_exists_frontier {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m : Nat} (hm : 1 ≤ m)
    (wOpt : Option Nat) (hwDeg : ∀ w, wOpt = some w → C.gateDeg w ≤ m)
    {v : Nat} (hv : v < C.gates.length) (hmv : m < C.gateDeg v) :
    ∀ d ∈ (substFrontier C m wOpt v).support,
      ∃ u ∈ frontierList C m, 1 ≤ d (some (Sum.inl u)) := by
  intro d hd
  by_contra hno
  push Not at hno
  have hzero_inl : ∀ u, d (some (Sum.inl u)) = 0 := by
    intro u
    by_cases hu : u ∈ frontierList C m
    · have := hno u hu; omega
    · by_contra hnz
      exact hu ((substFrontier_support_vars C hWF m wOpt v hv d hd).1 u hnz)
  let σ : Option (Nat ⊕ Fin n) → MvPolynomial (Option (Fin n)) F := fun o =>
    Option.elim o (MvPolynomial.X none) (Sum.elim (fun _ => 0) (fun i => MvPolynomial.X (some i)))
  let gmap : Option (Fin n) → Option (Nat ⊕ Fin n) := Option.map Sum.inr
  have hgmap_inj : Function.Injective gmap := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [gmap]
  let d0 : Option (Fin n) →₀ Nat := d.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)
  have hev0 := substFrontier_eval_zeroZ C hWF m hm wOpt hwDeg (MvPolynomial.X none) v hv
  simp only [hmv, ↓reduceIte] at hev0
  have hcoeff := congr_arg (fun P : MvPolynomial (Option (Fin n)) F => P.coeff d0) hev0
  change (MvPolynomial.aeval σ (substFrontier C m wOpt v)).coeff d0 = 0 at hcoeff
  rw [MvPolynomial.as_sum (p := substFrontier C m wOpt v), map_sum,
    MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ e ∈ (substFrontier C m wOpt v).support,
      (MvPolynomial.aeval σ (MvPolynomial.monomial e ((substFrontier C m wOpt v).coeff e))).coeff
        d0 =
      if e = d then (substFrontier C m wOpt v).coeff d else 0 := by
    intro e he
    by_cases he_inl : ∃ u, e (some (Sum.inl u)) ≠ 0
    · obtain ⟨u, hu⟩ := he_inl
      have hene : e ≠ d := fun h => hu (h ▸ hzero_inl u)
      simp only [hene, ↓reduceIte]
      have hpos : 0 < e (some (Sum.inl u)) := Nat.pos_of_ne_zero hu
      have hsplit : MvPolynomial.monomial e ((substFrontier C m wOpt v).coeff e) =
          MvPolynomial.monomial (e - Finsupp.single (some (Sum.inl u)) 1)
            ((substFrontier C m wOpt v).coeff e) *
          MvPolynomial.X (some (Sum.inl u)) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congr_arg
          (fun ex => MvPolynomial.monomial ex ((substFrontier C m wOpt v).coeff e))
          (Finsupp.ext fun (x : Option (Nat ⊕ Fin n)) => ?_)
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hx
        · subst hx; omega
        · omega
      rw [hsplit, map_mul]
      simp [σ]
    · push Not at he_inl
      have he_eq : e = d0.mapDomain gmap ↔ e = d := by
        constructor
        · intro hed
          refine Finsupp.ext fun x => ?_
          cases x with
          | none =>
              have h_at : e (gmap none) = (d0.mapDomain gmap) (gmap none) :=
                congr_fun (congr_arg DFunLike.coe hed) (gmap none)
              rw [Finsupp.mapDomain_apply_of_injective hgmap_inj] at h_at
              exact h_at
          | some s =>
              cases s with
              | inl u => simp [he_inl u, hzero_inl u]
              | inr i =>
                  have h_at : e (gmap (some i)) = (d0.mapDomain gmap) (gmap (some i)) :=
                    congr_fun (congr_arg DFunLike.coe hed) (gmap (some i))
                  rw [Finsupp.mapDomain_apply_of_injective hgmap_inj] at h_at
                  exact h_at
        · intro hed
          subst hed
          refine Finsupp.ext fun x => ?_
          cases x with
          | none =>
              change e (gmap none) = (d0.mapDomain gmap) (gmap none)
              rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
          | some s =>
              cases s with
              | inl u =>
                  have hnot : (some (Sum.inl u) : Option (Nat ⊕ Fin n)) ∉ Set.range gmap := by
                    intro ⟨y, hy⟩; cases y <;> simp [gmap] at hy
                  rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, hzero_inl u]
              | inr i =>
                  change e (gmap (some i)) = (d0.mapDomain gmap) (gmap (some i))
                  rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
      have hm_ev : MvPolynomial.aeval σ (MvPolynomial.monomial e
          ((substFrontier C m wOpt v).coeff e)) =
          MvPolynomial.monomial (e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h))
            ((substFrontier C m wOpt v).coeff e) := by
        have hcomp : e = (e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap := by
          refine Finsupp.ext fun x => ?_
          cases x with
          | none =>
              change e (gmap none) =
                ((e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap) (gmap none)
              rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
          | some s =>
              cases s with
              | inl u =>
                  have hnot : (some (Sum.inl u) : Option (Nat ⊕ Fin n)) ∉ Set.range gmap := by
                    intro ⟨y, hy⟩; cases y <;> simp [gmap] at hy
                  rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, he_inl u]
              | inr i =>
                  change e (gmap (some i)) =
                    ((e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap) (gmap (some i))
                  rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
        nth_rw 1 [hcomp]
        rw [← MvPolynomial.rename_monomial]
        have hae :
            (MvPolynomial.aeval σ).comp (MvPolynomial.rename gmap) =
              AlgHom.id F (MvPolynomial (Option (Fin n)) F) :=
          MvPolynomial.algHom_ext fun y => by cases y <;> simp [gmap, σ]
        exact AlgHom.congr_fun hae _
      rw [hm_ev, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [h2]
      · exfalso
        apply h2
        have : e = (e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap := by
          refine Finsupp.ext fun x => ?_
          cases x with
          | none =>
              change e (gmap none) =
                ((e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap) (gmap none)
              rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
          | some s =>
              cases s with
              | inl u =>
                  have hnot : (some (Sum.inl u) : Option (Nat ⊕ Fin n)) ∉ Set.range gmap := by
                    intro ⟨y, hy⟩; cases y <;> simp [gmap] at hy
                  rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, he_inl u]
              | inr i =>
                  change e (gmap (some i)) =
                    ((e.comapDomain gmap (fun _ _ _ _ h => hgmap_inj h)).mapDomain gmap) (gmap (some i))
                  rw [Finsupp.mapDomain_apply_of_injective hgmap_inj]; rfl
        rw [h1] at this
        exact he_eq.mp this
      · exfalso
        apply h1
        rw [h2]
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  simp only [hd, ↓reduceIte] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd hcoeff

private theorem weight_frontier_ge_sum {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (wDeg : Nat) (d : Option (Nat ⊕ Fin n) →₀ Nat) (m : Nat)
    (hfront : ∀ u ∈ frontierList C m, m + 1 ≤ C.gateDeg u) :
    d none * wDeg + (m + 1) * ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u)) ≤
      Finsupp.weight (wtFrontier C wDeg) d := by
  let sF : Finset (Option (Nat ⊕ Fin n)) :=
    (frontierList C m).toFinset.image (fun u => some (Sum.inl u))
  have hsF_disj : none ∉ sF := by simp [sF]
  have hsum_eq : ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u)) * C.gateDeg u =
      ∑ x ∈ sF, d x * wtFrontier C wDeg x := by
    rw [Finset.sum_image]
    · simp [wtFrontier]
    · intro a _ b _ hab; injection hab with hab'; injection hab'
  have hmul_le : (m + 1) * ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u)) ≤
      ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u)) * C.gateDeg u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [List.mem_toFinset] at hu
    calc (m + 1) * d (some (Sum.inl u)) = d (some (Sum.inl u)) * (m + 1) := mul_comm _ _
      _ ≤ d (some (Sum.inl u)) * C.gateDeg u := Nat.mul_le_mul_left _ (hfront u hu)
  have hsub_le : d none * wtFrontier C wDeg none + ∑ x ∈ sF, d x * wtFrontier C wDeg x ≤
      Finsupp.weight (wtFrontier C wDeg) d := by
    have hsplit : Finsupp.weight (wtFrontier C wDeg) d =
        ∑ x ∈ insert none sF, d x * wtFrontier C wDeg x +
          ∑ x ∈ (d.support \ insert none sF), d x * wtFrontier C wDeg x := by
      have hw : Finsupp.weight (wtFrontier C wDeg) d =
          ∑ x ∈ d.support ∪ insert none sF, d x * wtFrontier C wDeg x := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_subset Finset.subset_union_left fun x _ hnx => ?_
        have hx0 : d x = 0 := Finsupp.notMem_support_iff.mp hnx
        simp [hx0]
      rw [hw]
      have hunion : d.support ∪ insert none sF = insert none sF ∪ (d.support \ insert none sF) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (insert none sF) (d.support \ insert none sF) :=
        Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit, Finset.sum_insert hsF_disj]
    exact Nat.le_add_right _ _
  calc d none * wDeg + (m + 1) * ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u))
      ≤ d none * wtFrontier C wDeg none +
          ∑ u ∈ (frontierList C m).toFinset, d (some (Sum.inl u)) * C.gateDeg u :=
        Nat.add_le_add_left hmul_le _
    _ = d none * wtFrontier C wDeg none + ∑ x ∈ sF, d x * wtFrontier C wDeg x := by
        rw [hsum_eq]
    _ ≤ Finsupp.weight (wtFrontier C wDeg) d := hsub_le

private theorem substFrontier_none_eq_sum_quot {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m v : Nat}
    (hv : v < C.gates.length) (hmv : m < C.gateDeg v) (hv2m : C.gateDeg v ≤ 2 * m) :
    substFrontier C m none v =
      ∑ u ∈ (frontierList C m).toFinset,
        MvPolynomial.X (some (Sum.inl u)) *
          MvPolynomial.rename (Option.some ∘ Sum.inr : Fin n → Option (Nat ⊕ Fin n))
            (quotPoly C v u) := by
  have hm : 1 ≤ m := by omega
  have hfront : ∀ u ∈ frontierList C m, m + 1 ≤ C.gateDeg u := fun u hu =>
    (frontierList_spec C hWF hu).choose_spec.choose_spec.2.2.1
  have hwh := substFrontier_isWeightedHomogeneous C hWF m none v hv
  dsimp only at hwh
  have hmon_prop : ∀ d ∈ (substFrontier C m none v).support,
      ∃ u ∈ frontierList C m,
        d (some (Sum.inl u)) = 1 ∧
        (∀ u', u' ≠ u → d (some (Sum.inl u')) = 0) ∧
        d none = 0 := by
    intro d hd
    obtain ⟨u, hu, hu1⟩ :=
      substFrontier_support_exists_frontier C hWF hm none (fun _ h => by cases h) hv hmv d hd
    have hvars := substFrontier_support_vars C hWF m none v hv d hd
    have hw := hwh (MvPolynomial.mem_support_iff.mp hd)
    have hwg := weight_frontier_ge_sum C 0 d m hfront
    rw [hw] at hwg
    have hsum_le1 : ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) := by omega
      have h2m : 2 * (m + 1) ≤ (m + 1) * ∑ u' ∈ (frontierList C m).toFinset,
          d (some (Sum.inl u')) := by
        rw [Nat.mul_comm (m + 1)]; exact Nat.mul_le_mul_right _ h2
      omega
    have hle_sum : d (some (Sum.inl u)) ≤
        ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) :=
      Finset.single_le_sum (f := fun u' => d (some (Sum.inl u')))
        (fun _ _ => Nat.zero_le _) ((List.mem_toFinset).mpr hu)
    have hdu1 : d (some (Sum.inl u)) = 1 := by omega
    have hsum_eq1 : ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) = 1 := by omega
    refine ⟨u, hu, hdu1, fun u' hne => ?_, hvars.2 rfl⟩
    by_cases hu' : u' ∈ frontierList C m
    · have hpair : d (some (Sum.inl u)) + d (some (Sum.inl u')) ≤
          ∑ x ∈ (frontierList C m).toFinset, d (some (Sum.inl x)) := by
        have hs2 : ({u, u'} : Finset Nat) ⊆ (frontierList C m).toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact (List.mem_toFinset).mpr (by assumption)
        have hsum_pair := Finset.sum_le_sum_of_subset (f := fun x => d (some (Sum.inl x))) hs2
        rw [Finset.sum_pair hne.symm] at hsum_pair
        exact hsum_pair
      omega
    · by_contra hnz
      exact hu' (hvars.1 u' hnz)
  let τ : Nat → Option (Nat ⊕ Fin n) → MvPolynomial (Option (Fin n)) F := fun u o =>
    Option.elim o 0 (Sum.elim (fun u' => if u' = u then MvPolynomial.X none
      else MvPolynomial.rename some (C.wirePoly u')) (fun i => MvPolynomial.X (some i)))
  have htau_eval : ∀ u ∈ frontierList C m,
      MvPolynomial.aeval (τ u) (substFrontier C m none v) = substSingle C u v := by
    intro u hu
    have hu_sp := frontierList_spec C hWF hu
    rcases hu_sp with ⟨a, b, hu_lt, _, hmu, _, _, _, _, _, _, _⟩
    have hae := substFrontier_eval_gen C hWF m none (τ u) (substSingle C u)
      (fun _ h => by cases h)
      (fun u' hu' hfr' => by
        by_cases heq : u' = u
        · subst u'
          simp only [τ, Option.elim_some, Sum.elim_inl, ↓reduceIte]
          have hss := substSingleWires_at_take u C.gates u hu_lt
          have hlen : (substSingleWires u (C.gates.take u)).length = u := by
            rw [substSingleWires_length, List.length_take]; omega
          change _ = (substSingleWires u C.gates).getD u 0
          rw [hss]; unfold substStep1; rw [hlen]; simp
        · simp only [τ, Option.elim_some, Sum.elim_inl, heq, ↓reduceIte]
          have hu'_sp := frontierList_spec C hWF ((frontierList_mem_iff C m u').mpr ⟨hu', hfr'⟩)
          rcases hu'_sp with ⟨a', b', _, hgu', _, _, _, _, _, _, _, _⟩
          have hWF' := hWF
          simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
          obtain ⟨hgv', _, hpol'⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 u' hu'
          rw [hgu'] at hgv' hpol'
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgv'
          have ha' : a' < u' := by omega
          have hb' : b' < u' := by omega
          have ha'_eq := HomogArithDAG.take_deg_poly_eq C.gates u' a'
            (by simp [List.length_take]; omega)
          have hb'_eq := HomogArithDAG.take_deg_poly_eq C.gates u' b'
            (by simp [List.length_take]; omega)
          have hfr_deg_a : C.gateDeg a' ≤ m := by
            unfold isFrontierGate at hfr'
            rw [List.getElem?_eq_getElem hu', hgu'] at hfr'
            simp only [decide_eq_true_eq] at hfr'
            exact hfr'.2.1
          have hfr_deg_b : C.gateDeg b' ≤ m := by
            unfold isFrontierGate at hfr'
            rw [List.getElem?_eq_getElem hu', hgu'] at hfr'
            simp only [decide_eq_true_eq] at hfr'
            exact hfr'.2.2
          have hss := substSingleWires_at_take u C.gates u' hu'
          have hlen : (substSingleWires u (C.gates.take u')).length = u' := by
            rw [substSingleWires_length, List.length_take]; omega
          change MvPolynomial.rename some (C.wirePoly u') = (substSingleWires u C.gates).getD u' 0
          rw [hss]; unfold substStep1; rw [hlen]; simp only [heq, ↓reduceIte]; rw [hgu']; dsimp only
          have hss_a := substSingleWires_take_getD u C.gates u' a'
            (by simp [List.length_take]; omega)
          have hss_b := substSingleWires_take_getD u C.gates u' b'
            (by simp [List.length_take]; omega)
          rw [hss_a, hss_b]
          change MvPolynomial.rename some (C.wirePoly u') = substSingle C u a' * substSingle C u b'
          rw [substSingle_eq_rename_of_deg_lt C hWF (lt_trans ha' hu') (by omega),
            substSingle_eq_rename_of_deg_lt C hWF (lt_trans hb' hu') (by omega),
            ← map_mul]
          congr 1
          change (HomogArithDAG.polyWires C.gates).getD u' 0 =
            C.wirePoly a' * C.wirePoly b'
          rw [hpol']; simp only [HomogGate.evalPolyStep, ha'_eq.2, hb'_eq.2]; rfl)
      (fun z hz _ hfrz => by
        have hzu : z ≠ u := by
          intro h_eq
          have hu_fr : isFrontierGate C m u = true := ((frontierList_mem_iff C m u).mp hu).2
          rw [h_eq, hu_fr] at hfrz
          cases hfrz
        have hss := substSingleWires_at_take u C.gates z hz
        have hlen : (substSingleWires u (C.gates.take z)).length = z := by
          rw [substSingleWires_length, List.length_take]; omega
        have hWF' := hWF
        simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
        obtain ⟨hgz, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 z hz
        cases hg : C.gates[z] with
        | zero _   =>
            dsimp only; change (substSingleWires u C.gates).getD z 0 = 0
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
        | const c  =>
            dsimp only; change (substSingleWires u C.gates).getD z 0 = algebraMap F _ c
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
            simp [MvPolynomial.algebraMap_eq]
        | var i    =>
            dsimp only; change (substSingleWires u C.gates).getD z 0 = τ u (some (Sum.inr i))
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
            simp [τ]
        | smul c a =>
            dsimp only
            change (substSingleWires u C.gates).getD z 0 =
              algebraMap F _ c * (substSingleWires u C.gates).getD a 0
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgz
            have hss_a := substSingleWires_take_getD u C.gates z a
              (by simp [List.length_take]; omega)
            rw [hss_a, MvPolynomial.algebraMap_eq]
        | add a b  =>
            dsimp only
            change (substSingleWires u C.gates).getD z 0 =
              (substSingleWires u C.gates).getD a 0 + (substSingleWires u C.gates).getD b 0
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have hss_a := substSingleWires_take_getD u C.gates z a
              (by simp [List.length_take]; omega)
            have hss_b := substSingleWires_take_getD u C.gates z b
              (by simp [List.length_take]; omega)
            rw [hss_a, hss_b]
        | mul a b  =>
            dsimp only
            change (substSingleWires u C.gates).getD z 0 =
              (substSingleWires u C.gates).getD a 0 * (substSingleWires u C.gates).getD b 0
            rw [hss]; unfold substStep1; rw [hlen]; simp only [hzu, ↓reduceIte, hg]
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have hss_a := substSingleWires_take_getD u C.gates z a
              (by simp [List.length_take]; omega)
            have hss_b := substSingleWires_take_getD u C.gates z b
              (by simp [List.length_take]; omega)
            rw [hss_a, hss_b])
    exact hae v hv
  let ρ : Nat → Option (Nat ⊕ Fin n) → MvPolynomial (Option (Fin n)) F := fun u o =>
    Option.elim o 0 (Sum.elim (fun u' => if u' = u then MvPolynomial.X none else 0)
      (fun i => MvPolynomial.X (some i)))
  let ι : Fin n → Option (Nat ⊕ Fin n) := Option.some ∘ Sum.inr
  have hι_inj : Function.Injective ι := by
    intro a b hab
    injection hab with hab'
    injection hab'
  have hsum_terms :
      (∑ d ∈ (substFrontier C m none v).support,
          MvPolynomial.monomial d ((substFrontier C m none v).coeff d)) =
        ∑ u ∈ (frontierList C m).toFinset,
          MvPolynomial.X (some (Sum.inl u)) *
            MvPolynomial.rename ι (quotPoly C v u) := by
    have hcoeff_eq : ∀ u ∈ frontierList C m,
        quotPoly C v u =
          (MvPolynomial.optionEquivLeft F (Fin n)
            (MvPolynomial.aeval (ρ u) (substFrontier C m none v))).coeff 1 := by
      intro u hu
      unfold quotPoly
      rw [← htau_eval u hu]
      rw [MvPolynomial.as_sum (p := substFrontier C m none v), map_sum, map_sum,
        map_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨u0, hu0, hdu0, hdu_other, hdnone⟩ := hmon_prop d hd
      let dX : Fin n →₀ Nat := d.comapDomain ι (fun _ _ _ _ h => hι_inj h)
      have hdecomp : d = Finsupp.single (some (Sum.inl u0)) 1 + dX.mapDomain ι := by
        refine Finsupp.ext fun x => ?_
        cases x with
        | none =>
            have hnot : (none : Option (Nat ⊕ Fin n)) ∉ Set.range ι := by
              intro ⟨_, hy⟩; cases hy
            simp [hdnone, Finsupp.mapDomain_of_notMem_range _ _ hnot]
        | some s =>
            cases s with
            | inl u' =>
                have hnot : (some (Sum.inl u') : Option (Nat ⊕ Fin n)) ∉ Set.range ι := by
                  intro ⟨_, hy⟩; cases hy
                rw [Finsupp.coe_add, Pi.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, Nat.add_zero,
                  Finsupp.single_apply]
                split_ifs with heq
                · injection heq with h1; injection h1 with h2; subst h2; exact hdu0
                · apply hdu_other u'
                  intro rfl; exact heq rfl
            | inr i =>
                have hne : (some (Sum.inr i) : Option (Nat ⊕ Fin n)) ≠ some (Sum.inl u0) := by simp
                rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne, Nat.zero_add]
                change d (ι i) = (dX.mapDomain ι) (ι i)
                rw [Finsupp.mapDomain_apply_of_injective hι_inj]; rfl
      have hmon_split : MvPolynomial.monomial d ((substFrontier C m none v).coeff d) =
          MvPolynomial.X (some (Sum.inl u0)) *
            MvPolynomial.rename ι (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d)) := by
        conv_lhs => arg 1; rw [hdecomp]
        rw [MvPolynomial.X, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmon_split, map_mul, map_mul, map_mul, map_mul]
      have hae_tau_ren : MvPolynomial.aeval (τ u)
          (MvPolynomial.rename ι (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d))) =
          MvPolynomial.rename some (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d)) := by
        rw [MvPolynomial.aeval_rename]
        exact AlgHom.congr_fun
          (MvPolynomial.algHom_ext fun i => by simp [τ, ι] :
            (MvPolynomial.aeval (τ u ∘ ι) :
              MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Option (Fin n)) F) =
              MvPolynomial.rename some) _
      have hae_rho_ren : MvPolynomial.aeval (ρ u)
          (MvPolynomial.rename ι (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d))) =
          MvPolynomial.rename some (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d)) := by
        rw [MvPolynomial.aeval_rename]
        exact AlgHom.congr_fun
          (MvPolynomial.algHom_ext fun i => by simp [ρ, ι] :
            (MvPolynomial.aeval (ρ u ∘ ι) :
              MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Option (Fin n)) F) =
              MvPolynomial.rename some) _
      rw [hae_tau_ren, hae_rho_ren]
      by_cases heq : u0 = u
      · subst heq
        simp only [τ, ρ, MvPolynomial.aeval_X, Option.elim_some, Sum.elim_inl, ↓reduceIte]
      · simp only [τ, ρ, MvPolynomial.aeval_X, Option.elim_some, Sum.elim_inl, heq, ↓reduceIte,
          zero_mul, map_zero, Polynomial.coeff_zero]
        rw [← map_mul, map_mul, optionEquivLeft_rename_some, optionEquivLeft_rename_some,
          ← Polynomial.C_mul, Polynomial.coeff_C_succ]
    have hfin_sum : (∑ d ∈ (substFrontier C m none v).support,
          MvPolynomial.monomial d ((substFrontier C m none v).coeff d)) =
        ∑ d ∈ (substFrontier C m none v).support,
          ∑ u ∈ (frontierList C m).toFinset,
            MvPolynomial.X (some (Sum.inl u)) *
              MvPolynomial.rename ι ((MvPolynomial.optionEquivLeft F (Fin n)
                (MvPolynomial.aeval (ρ u) (MvPolynomial.monomial d
                  ((substFrontier C m none v).coeff d)))).coeff 1) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨u0, hu0, hdu0, hdu_other, hdnone⟩ := hmon_prop d hd
      let dX : Fin n →₀ Nat := d.comapDomain ι (fun _ _ _ _ h => hι_inj h)
      have hdecomp : d = Finsupp.single (some (Sum.inl u0)) 1 + dX.mapDomain ι := by
        refine Finsupp.ext fun x => ?_
        cases x with
        | none =>
            have hnot : (none : Option (Nat ⊕ Fin n)) ∉ Set.range ι := by
              intro ⟨_, hy⟩; cases hy
            simp [hdnone, Finsupp.mapDomain_of_notMem_range _ _ hnot]
        | some s =>
            cases s with
            | inl u' =>
                have hnot : (some (Sum.inl u') : Option (Nat ⊕ Fin n)) ∉ Set.range ι := by
                  intro ⟨_, hy⟩; cases hy
                rw [Finsupp.coe_add, Pi.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, Nat.add_zero,
                  Finsupp.single_apply]
                split_ifs with heq
                · injection heq with h1; injection h1 with h2; subst h2; exact hdu0
                · apply hdu_other u'
                  intro rfl; exact heq rfl
            | inr i =>
                have hne : (some (Sum.inr i) : Option (Nat ⊕ Fin n)) ≠ some (Sum.inl u0) := by simp
                rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne, Nat.zero_add]
                change d (ι i) = (dX.mapDomain ι) (ι i)
                rw [Finsupp.mapDomain_apply_of_injective hι_inj]; rfl
      have hmon_split : MvPolynomial.monomial d ((substFrontier C m none v).coeff d) =
          MvPolynomial.X (some (Sum.inl u0)) *
            MvPolynomial.rename ι (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d)) := by
        conv_lhs => arg 1; rw [hdecomp]
        rw [MvPolynomial.X, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [Finset.sum_eq_single u0]
      · rw [hmon_split, map_mul, MvPolynomial.aeval_X]
        have hae_rho_ren : MvPolynomial.aeval (ρ u0)
            (MvPolynomial.rename ι (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d))) =
            MvPolynomial.rename some (MvPolynomial.monomial dX ((substFrontier C m none v).coeff d)) := by
          rw [MvPolynomial.aeval_rename]
          exact AlgHom.congr_fun
            (MvPolynomial.algHom_ext fun i => by simp [ρ, ι] :
              (MvPolynomial.aeval (ρ u0 ∘ ι) :
                MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Option (Fin n)) F) =
                MvPolynomial.rename some) _
        simp only [ρ, Option.elim_some, Sum.elim_inl, ↓reduceIte]
        rw [hae_rho_ren, map_mul, MvPolynomial.optionEquivLeft_X_none, optionEquivLeft_rename_some,
          Polynomial.X_mul, Polynomial.coeff_C_mul_X]
        simp only [↓reduceIte, ← hmon_split]
      · intro u _ hne
        rw [hmon_split, map_mul, MvPolynomial.aeval_X]
        simp only [ρ, Option.elim_some, Sum.elim_inl, hne.symm, ↓reduceIte, zero_mul, map_zero,
          Polynomial.coeff_zero, mul_zero]
      · intro hnot; exact absurd ((List.mem_toFinset).mpr hu0) hnot
    rw [hfin_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [List.mem_toFinset] at hu
    rw [hcoeff_eq u hu]
    conv_rhs => rw [MvPolynomial.as_sum (p := substFrontier C m none v)]
    simp only [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  rw [MvPolynomial.as_sum (p := substFrontier C m none v)]
  exact hsum_terms

private theorem substFrontier_none_of_deg_le {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (m : Nat) :
    ∀ v < C.gates.length, C.gateDeg v ≤ m →
      substFrontier C m none v =
        MvPolynomial.rename (Option.some ∘ Sum.inr) (C.wirePoly v) := by
  have hWF' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro v hv hdv
  induction v using Nat.strongRecOn with
  | ind v ih =>
      obtain ⟨hgv, hdeg, hpol⟩ := HomogArithDAG.wire_at_take C.gates hWF'.1 v hv
      have hsf := substFrontierWires_at_take C m none v hv
      have hlen : (substFrontierWires C m none (C.gates.take v)).length = v := by
        rw [substFrontierWires_length, List.length_take]; omega
      have hfr_false : isFrontierGate C m v = false := by
        cases hfr : isFrontierGate C m v
        · rfl
        · have hsp := frontierList_spec C hWF
            ((frontierList_mem_iff C m v).mpr ⟨hv, hfr⟩)
          rcases hsp with ⟨_, _, _, _, hlt, _⟩
          omega
      rw [hsf]; unfold substFrontierStep; rw [hlen]; simp only [reduceCtorEq, ↓reduceIte, hfr_false]
      cases hg : C.gates[v] with
      | zero _ =>
          change 0 = MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hpol, hg]; simp [HomogGate.evalPolyStep]
      | const c =>
          change MvPolynomial.C c =
            MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hpol, hg]; simp [HomogGate.evalPolyStep]
      | var i =>
          change MvPolynomial.X (Option.some (Sum.inr i)) =
            MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hpol, hg]; simp [HomogGate.evalPolyStep]
      | smul c a =>
          rw [hg] at hgv hdeg hpol
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
            (by simp [List.length_take]; omega)
          have hda : C.gateDeg a ≤ m := by
            change (HomogArithDAG.degWires C.gates).getD a 0 ≤ m
            rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 ≤ m at hdv
            rw [hdeg] at hdv; exact hdv
          have hsf_a := substFrontierWires_take_getD C m none v a
            (by simp [List.length_take]; omega)
          change MvPolynomial.C c * (substFrontierWires C m none (C.gates.take v)).getD a 0 =
            MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hsf_a, ih a ha (lt_trans ha hv) hda, hpol]
          simp only [HomogGate.evalPolyStep, ha_eq.2, map_mul, MvPolynomial.rename_C]; rfl
      | add a b =>
          rw [hg] at hgv hdeg hpol
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have hb : b < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
            (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b
            (by simp [List.length_take]; omega)
          have hda : C.gateDeg a ≤ m := by
            change (HomogArithDAG.degWires C.gates).getD a 0 ≤ m
            rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 ≤ m at hdv
            rw [hdeg] at hdv; exact hdv
          have hdb : C.gateDeg b ≤ m := by
            change (HomogArithDAG.degWires C.gates).getD b 0 ≤ m
            rw [← hb_eq.1]
            have hab : (HomogArithDAG.degWires (C.gates.take v)).getD a 0 =
                (HomogArithDAG.degWires (C.gates.take v)).getD b 0 := hgv.2
            rw [← hab, ha_eq.1]; exact hda
          have hsf_a := substFrontierWires_take_getD C m none v a
            (by simp [List.length_take]; omega)
          have hsf_b := substFrontierWires_take_getD C m none v b
            (by simp [List.length_take]; omega)
          change (substFrontierWires C m none (C.gates.take v)).getD a 0 +
              (substFrontierWires C m none (C.gates.take v)).getD b 0 =
            MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hsf_a, hsf_b, ih a ha (lt_trans ha hv) hda, ih b hb (lt_trans hb hv) hdb, hpol]
          simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2, map_add]; rfl
      | mul a b =>
          rw [hg] at hgv hdeg hpol
          simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
            Bool.and_eq_true, decide_eq_true_eq] at hgv
          have ha : a < v := by omega
          have hb : b < v := by omega
          have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates v a
            (by simp [List.length_take]; omega)
          have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates v b
            (by simp [List.length_take]; omega)
          have hda : C.gateDeg a ≤ m := by
            change (HomogArithDAG.degWires C.gates).getD a 0 ≤ m
            rw [← ha_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 ≤ m at hdv
            rw [hdeg] at hdv; simp only [HomogGate.degStep, ha_eq.1, hb_eq.1] at hdv; omega
          have hdb : C.gateDeg b ≤ m := by
            change (HomogArithDAG.degWires C.gates).getD b 0 ≤ m
            rw [← hb_eq.1]; change (HomogArithDAG.degWires C.gates).getD v 0 ≤ m at hdv
            rw [hdeg] at hdv; simp only [HomogGate.degStep, ha_eq.1, hb_eq.1] at hdv; omega
          have hsf_a := substFrontierWires_take_getD C m none v a
            (by simp [List.length_take]; omega)
          have hsf_b := substFrontierWires_take_getD C m none v b
            (by simp [List.length_take]; omega)
          change (substFrontierWires C m none (C.gates.take v)).getD a 0 *
              (substFrontierWires C m none (C.gates.take v)).getD b 0 =
            MvPolynomial.rename _ ((HomogArithDAG.polyWires C.gates).getD v 0)
          rw [hsf_a, hsf_b, ih a ha (lt_trans ha hv) hda, ih b hb (lt_trans hb hv) hdb, hpol]
          simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2, map_mul]; rfl

private theorem substFrontier_some_eq_none {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m w v : Nat}
    (hw : w < C.gates.length) (hv : v < C.gates.length)
    (hwm : C.gateDeg w ≤ m) (hmv : m < C.gateDeg v) (hv2w : C.gateDeg v < 2 * C.gateDeg w) :
    substFrontier C m (some w) v = substFrontier C m none v := by
  have hm : 1 ≤ m := by omega
  have hfront : ∀ u ∈ frontierList C m, m + 1 ≤ C.gateDeg u := fun u hu =>
    (frontierList_spec C hWF hu).choose_spec.choose_spec.2.2.1
  have hwh := substFrontier_isWeightedHomogeneous C hWF m (some w) v hv
  dsimp only at hwh
  have hd_none0 : ∀ d ∈ (substFrontier C m (some w) v).support, d none = 0 := by
    intro d hd
    obtain ⟨u, hu, hu1⟩ := substFrontier_support_exists_frontier C hWF hm (some w)
      (fun w' hw' => by injection hw' with heqw; subst heqw; exact hwm) hv hmv d hd
    have hw_eq := hwh (MvPolynomial.mem_support_iff.mp hd)
    have hwg := weight_frontier_ge_sum C (C.gateDeg w) d m hfront
    rw [hw_eq] at hwg
    have hle_sum : d (some (Sum.inl u)) ≤
        ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) :=
      Finset.single_le_sum (f := fun u' => d (some (Sum.inl u')))
        (fun _ _ => Nat.zero_le _) ((List.mem_toFinset).mpr hu)
    have h1m : m + 1 ≤ (m + 1) * ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) := by
      calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) * ∑ u' ∈ (frontierList C m).toFinset, d (some (Sum.inl u')) :=
          Nat.mul_le_mul_left _ (by omega)
    by_contra hnz
    have h1 : 1 ≤ d none := Nat.pos_of_ne_zero hnz
    have hdw : C.gateDeg w ≤ d none * C.gateDeg w := Nat.le_mul_of_pos_left _ h1
    omega
  let η : Option (Nat ⊕ Fin n) → MvPolynomial (Option (Nat ⊕ Fin n)) F := fun o =>
    Option.elim o (MvPolynomial.rename (Option.some ∘ Sum.inr) (C.wirePoly w))
      (fun x => MvPolynomial.X (some x))
  have heq_id : MvPolynomial.aeval η (substFrontier C m (some w) v) =
      substFrontier C m (some w) v := by
    rw [MvPolynomial.as_sum (p := substFrontier C m (some w) v), map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := hd_none0 d hd
    have hcomp : d = (d.comapDomain Option.some (fun _ _ _ _ h => Option.some.inj h)).mapDomain
        Option.some := by
      refine Finsupp.ext fun x => ?_
      cases x with
      | none =>
          have hnot : (none : Option (Nat ⊕ Fin n)) ∉ Set.range Option.some := by simp
          rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, hdn]
      | some s =>
          change d (Option.some s) =
            ((d.comapDomain Option.some (fun _ _ _ _ h => Option.some.inj h)).mapDomain Option.some)
              (Option.some s)
          rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]; rfl
    conv_lhs => rw [hcomp, ← MvPolynomial.rename_monomial]
    rw [MvPolynomial.aeval_rename]
    have hae_eq :
        (MvPolynomial.aeval (η ∘ Option.some) :
          MvPolynomial (Nat ⊕ Fin n) F →ₐ[F] MvPolynomial (Option (Nat ⊕ Fin n)) F) =
          MvPolynomial.rename Option.some :=
      MvPolynomial.algHom_ext fun s => by simp [η]
    rw [hae_eq, MvPolynomial.rename_monomial, ← hcomp]
  have heq_none : MvPolynomial.aeval η (substFrontier C m (some w) v) =
      substFrontier C m none v := by
    have hae := substFrontier_eval_gen C hWF m (some w) η (substFrontier C m none)
      (fun w' hw' hw'_lt => by
        injection hw' with heqw
        subst heqw
        simp only [η, Option.elim_none]
        exact (substFrontier_none_of_deg_le C hWF m w hw hwm).symm)
      (fun u hu hfr => by
        have hne_w : some w ≠ some u := by
          intro h; injection h with heqw; subst heqw
          have hsp := frontierList_spec C hWF ((frontierList_mem_iff C m w).mpr ⟨hu, hfr⟩)
          rcases hsp with ⟨_, _, _, _, hlt, _⟩
          omega
        simp only [η, Option.elim_some]
        have hsf := substFrontierWires_at_take C m none u hu
        have hlen : (substFrontierWires C m none (C.gates.take u)).length = u := by
          rw [substFrontierWires_length, List.length_take]; omega
        rw [hsf]; unfold substFrontierStep; rw [hlen]
        simp only [reduceCtorEq, ↓reduceIte, hfr])
      (fun z hz hzw hfrz => by
        have hsf := substFrontierWires_at_take C m none z hz
        have hlen : (substFrontierWires C m none (C.gates.take z)).length = z := by
          rw [substFrontierWires_length, List.length_take]; omega
        rw [hsf]; unfold substFrontierStep; rw [hlen]
        simp only [reduceCtorEq, ↓reduceIte, hfrz, Bool.false_eq_true]
        simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
        obtain ⟨hgz, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 z hz
        cases hg : C.gates[z] with
        | zero _ => rfl
        | const c => simp [MvPolynomial.algebraMap_eq]
        | var i => simp [η]
        | smul c a =>
            dsimp only
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              decide_eq_true_eq] at hgz
            have hsf_a := substFrontierWires_take_getD C m none z a
              (by simp [List.length_take]; omega)
            rw [hsf_a, MvPolynomial.algebraMap_eq]
        | add a b =>
            dsimp only
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have hsf_a := substFrontierWires_take_getD C m none z a
              (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m none z b
              (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b]
        | mul a b =>
            dsimp only
            rw [hg] at hgz
            simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
              Bool.and_eq_true, decide_eq_true_eq] at hgz
            have hsf_a := substFrontierWires_take_getD C m none z a
              (by simp [List.length_take]; omega)
            have hsf_b := substFrontierWires_take_getD C m none z b
              (by simp [List.length_take]; omega)
            rw [hsf_a, hsf_b])
    exact hae v hv
  exact heq_id.symm.trans heq_none

private theorem quotPoly_eq_zero_of_lt {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {v u : Nat}
    (hv : v < C.gates.length) (hlt : C.gateDeg v < C.gateDeg u) :
    quotPoly C v u = 0 := by
  have hwh := substSingle_isWeightedHomogeneous C hWF u v hv
  unfold quotPoly
  rw [MvPolynomial.as_sum (p := substSingle C u v), map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hw := hwh (MvPolynomial.mem_support_iff.mp hd)
  rw [weight_single_eval] at hw
  have hdn : d none = 0 := by
    by_contra hnz
    have h1 : 1 ≤ d none := Nat.pos_of_ne_zero hnz
    have hmul := Nat.le_mul_of_pos_left (C.gateDeg u) h1
    omega
  rw [optionEquivLeft_monomial_split, hdn, pow_zero, mul_one, Polynomial.coeff_C_succ]

/-- **First VSBR Frontier Identity (`vsbr_gate_decomp`):**
For any well-formed `HomogArithDAG F n` `C`, threshold `m`, and gate `v` with
`m < C.gateDeg v ≤ 2 * m`,
`C.wirePoly v` equals `∑ u ∈ (frontierList C m).toFinset, [v : u] * [u_H] * [u_L]`. -/
theorem vsbr_gate_decomp {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m v : Nat}
    (hv : v < C.gates.length) (hmv : m < C.gateDeg v) (hv2m : C.gateDeg v ≤ 2 * m) :
    C.wirePoly v =
      ∑ u ∈ (frontierList C m).toFinset,
        quotPoly C v u * C.wirePoly (heavyChild C u) * C.wirePoly (lightChild C u) := by
  have hsum := substFrontier_none_eq_sum_quot C hWF hv hmv hv2m
  let σ₀ : Option (Nat ⊕ Fin n) → MvPolynomial (Fin n) F := fun o =>
    Option.elim o 0 (Sum.elim C.wirePoly MvPolynomial.X)
  have hlhs : MvPolynomial.aeval σ₀ (substFrontier C m none v) = C.wirePoly v := by
    refine substFrontier_eval_gen C hWF m none σ₀ C.wirePoly
      (fun _ h => by cases h) (fun u _ _ => rfl) ?_ v hv
    intro z hz _ _
    simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
    obtain ⟨hgz, _, hpolz⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 z hz
    cases hg : C.gates[z] with
    | zero _ =>
        change (HomogArithDAG.polyWires C.gates).getD z 0 = 0
        rw [hpolz, hg]; rfl
    | const c =>
        change (HomogArithDAG.polyWires C.gates).getD z 0 = algebraMap F _ c
        rw [hpolz, hg]; simp [HomogGate.evalPolyStep, MvPolynomial.algebraMap_eq]
    | var i =>
        change (HomogArithDAG.polyWires C.gates).getD z 0 = MvPolynomial.X i
        rw [hpolz, hg]; rfl
    | smul c a =>
        rw [hg] at hgz hpolz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          decide_eq_true_eq] at hgz
        have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
          (by simp [List.length_take]; omega)
        change (HomogArithDAG.polyWires C.gates).getD z 0 = algebraMap F _ c * C.wirePoly a
        rw [hpolz]; simp only [HomogGate.evalPolyStep, ha_eq.2, MvPolynomial.algebraMap_eq]; rfl
    | add a b =>
        rw [hg] at hgz hpolz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
          (by simp [List.length_take]; omega)
        have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b
          (by simp [List.length_take]; omega)
        change (HomogArithDAG.polyWires C.gates).getD z 0 = C.wirePoly a + C.wirePoly b
        rw [hpolz]; simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2]; rfl
    | mul a b =>
        rw [hg] at hgz hpolz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have ha_eq := HomogArithDAG.take_deg_poly_eq C.gates z a
          (by simp [List.length_take]; omega)
        have hb_eq := HomogArithDAG.take_deg_poly_eq C.gates z b
          (by simp [List.length_take]; omega)
        change (HomogArithDAG.polyWires C.gates).getD z 0 = C.wirePoly a * C.wirePoly b
        rw [hpolz]; simp only [HomogGate.evalPolyStep, ha_eq.2, hb_eq.2]; rfl
  rw [← hlhs, hsum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [List.mem_toFinset] at hu
  have hsp := frontierList_spec C hWF hu
  rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, hpu⟩
  rw [map_mul, MvPolynomial.aeval_X]
  have hren : MvPolynomial.aeval σ₀
      (MvPolynomial.rename (Option.some ∘ Sum.inr) (quotPoly C v u)) = quotPoly C v u := by
    rw [MvPolynomial.aeval_rename]
    have hcomp : σ₀ ∘ (Option.some ∘ Sum.inr) = MvPolynomial.X := by
      funext i; rfl
    rw [hcomp, MvPolynomial.aeval_X_left_apply]
  rw [hren]
  simp only [σ₀, Option.elim_some, Sum.elim_inl]
  rw [hpu]
  ring

/-- **Second VSBR Frontier Identity (`vsbr_quotient_decomp`):**
For any well-formed `HomogArithDAG F n` `C`, threshold `m`, and gates `w, v` with
`C.gateDeg w ≤ m < C.gateDeg v < 2 * C.gateDeg w`,
`quotPoly C v w` equals `∑ u ∈ (frontierList C m).toFinset, [v : u] * [u_H : w] * [u_L]`. -/
theorem vsbr_quotient_decomp {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {m w v : Nat}
    (hw : w < C.gates.length) (hv : v < C.gates.length)
    (hwm : C.gateDeg w ≤ m) (hmv : m < C.gateDeg v) (hv2w : C.gateDeg v < 2 * C.gateDeg w) :
    quotPoly C v w =
      ∑ u ∈ (frontierList C m).toFinset,
        quotPoly C v u * quotPoly C (heavyChild C u) w * C.wirePoly (lightChild C u) := by
  have hv2m : C.gateDeg v ≤ 2 * m := by omega
  have hsm := substFrontier_some_eq_none C hWF hw hv hwm hmv hv2w
  have hsum := substFrontier_none_eq_sum_quot C hWF hv hmv hv2m
  rw [← hsm] at hsum
  let σ : Option (Nat ⊕ Fin n) → MvPolynomial (Option (Fin n)) F := fun o =>
    Option.elim o (MvPolynomial.X none)
      (Sum.elim (substSingle C w) (fun i => MvPolynomial.X (some i)))
  have hlhs : MvPolynomial.aeval σ (substFrontier C m (some w) v) = substSingle C w v := by
    refine substFrontier_eval_gen C hWF m (some w) σ (substSingle C w)
      (fun w' hw' _ => by
        injection hw' with heqw
        subst heqw
        have hss := substSingleWires_at_take w C.gates w hw
        have hlen : (substSingleWires w (C.gates.take w)).length = w := by
          rw [substSingleWires_length, List.length_take]; omega
        change σ none = (substSingleWires w C.gates).getD w 0
        rw [hss]; unfold substStep1; rw [hlen]; simp [σ])
      (fun u _ _ => rfl) ?_ v hv
    intro z hz hzw _
    have hss := substSingleWires_at_take w C.gates z hz
    have hlen : (substSingleWires w (C.gates.take z)).length = z := by
      rw [substSingleWires_length, List.length_take]; omega
    have hne : z ≠ w := fun h => hzw (congrArg some h.symm)
    simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
    obtain ⟨hgz, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 z hz
    cases hg : C.gates[z] with
    | zero _ =>
        dsimp only; change (substSingleWires w C.gates).getD z 0 = 0
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
    | const c =>
        dsimp only; change (substSingleWires w C.gates).getD z 0 = algebraMap F _ c
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
        simp [MvPolynomial.algebraMap_eq]
    | var i =>
        dsimp only; change (substSingleWires w C.gates).getD z 0 = σ (some (Sum.inr i))
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
        simp [σ]
    | smul c a =>
        dsimp only
        change (substSingleWires w C.gates).getD z 0 =
          algebraMap F _ c * (substSingleWires w C.gates).getD a 0
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
        rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          decide_eq_true_eq] at hgz
        have hss_a := substSingleWires_take_getD w C.gates z a (by simp [List.length_take]; omega)
        rw [hss_a, MvPolynomial.algebraMap_eq]
    | add a b =>
        dsimp only
        change (substSingleWires w C.gates).getD z 0 =
          (substSingleWires w C.gates).getD a 0 + (substSingleWires w C.gates).getD b 0
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
        rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have hss_a := substSingleWires_take_getD w C.gates z a (by simp [List.length_take]; omega)
        have hss_b := substSingleWires_take_getD w C.gates z b (by simp [List.length_take]; omega)
        rw [hss_a, hss_b]
    | mul a b =>
        dsimp only
        change (substSingleWires w C.gates).getD z 0 =
          (substSingleWires w C.gates).getD a 0 * (substSingleWires w C.gates).getD b 0
        rw [hss]; unfold substStep1; rw [hlen]; simp only [hne, ↓reduceIte, hg]
        rw [hg] at hgz
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgz
        have hss_a := substSingleWires_take_getD w C.gates z a (by simp [List.length_take]; omega)
        have hss_b := substSingleWires_take_getD w C.gates z b (by simp [List.length_take]; omega)
        rw [hss_a, hss_b]
  have hsub := congr_arg (fun P => (MvPolynomial.optionEquivLeft F (Fin n)
      (MvPolynomial.aeval σ P)).coeff 1) hsum
  rw [hlhs] at hsub
  change quotPoly C v w = _ at hsub
  rw [hsub]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [List.mem_toFinset] at hu
  have hsp := frontierList_spec C hWF hu
  rcases hsp with ⟨a, b, hu_lt, hgu, hmu, _, _, _, hhc_lt, hlc_lt, hdu_sum, _⟩
  rw [map_mul, MvPolynomial.aeval_X]
  have hren : MvPolynomial.aeval σ
      (MvPolynomial.rename (Option.some ∘ Sum.inr) (quotPoly C v u)) =
      MvPolynomial.rename some (quotPoly C v u) := by
    rw [MvPolynomial.aeval_rename]
    have hcomp : σ ∘ (Option.some ∘ Sum.inr : Fin n → Option (Nat ⊕ Fin n)) =
        (fun i : Fin n => MvPolynomial.X (Option.some i)) := by
      funext i; rfl
    rw [hcomp]
    exact AlgHom.congr_fun
      (MvPolynomial.algHom_ext fun _ => by simp :
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X (Option.some i)) :
          MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Option (Fin n)) F) =
          MvPolynomial.rename Option.some) _
  rw [hren, map_mul, optionEquivLeft_rename_some, mul_comm _ (Polynomial.C (quotPoly C v u)),
    Polynomial.coeff_C_mul]
  by_cases hdu : C.gateDeg u ≤ C.gateDeg v
  · have hdl : C.gateDeg (lightChild C u) < C.gateDeg w := by
      have hhl := heavy_light_mul_spec C hWF hu_lt hgu
      omega
    have hss_u : substSingle C w u =
        substSingle C w (heavyChild C u) * substSingle C w (lightChild C u) := by
      have hnew : u ≠ w := by intro h; subst h; omega
      have hss := substSingleWires_at_take w C.gates u hu_lt
      have hlen : (substSingleWires w (C.gates.take u)).length = u := by
        rw [substSingleWires_length, List.length_take]; omega
      have ha_lt : a < u := by
        simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
        obtain ⟨hgu_val, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 u hu_lt
        rw [hgu] at hgu_val
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgu_val
        omega
      have hb_lt : b < u := by
        simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
        obtain ⟨hgu_val, _, _⟩ := HomogArithDAG.wire_at_take C.gates hWF.1 u hu_lt
        rw [hgu] at hgu_val
        simp only [HomogGate.valid, HomogArithDAG.degWires_length, List.length_take,
          Bool.and_eq_true, decide_eq_true_eq] at hgu_val
        omega
      have hss_a := substSingleWires_take_getD w C.gates u a (by simp [List.length_take]; omega)
      have hss_b := substSingleWires_take_getD w C.gates u b (by simp [List.length_take]; omega)
      change (substSingleWires w C.gates).getD u 0 = _
      rw [hss]; unfold substStep1; rw [hlen]; simp only [hnew, ↓reduceIte]; rw [hgu]; dsimp only
      rw [hss_a, hss_b]
      have hgd : C.gates.getD u (.zero 0) = .mul a b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some, hgu]
      dsimp only [heavyChild, lightChild]
      rw [hgd]
      dsimp only
      split_ifs
      · change substSingle C w a * substSingle C w b = substSingle C w b * substSingle C w a
        ring
      · rfl
    simp only [σ, Option.elim_some, Sum.elim_inl]
    rw [hss_u, quotPoly_mul_of_deg_lt C hWF (lt_trans hlc_lt hu_lt) (lt_trans hhc_lt hu_lt) hdl]
    ring
  · have hlt_vu : C.gateDeg v < C.gateDeg u := by omega
    rw [quotPoly_eq_zero_of_lt C hWF hv hlt_vu, zero_mul, zero_mul, zero_mul]

end VSBRDecomposition

end PNP.VSBRFrontierDecomp
