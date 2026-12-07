/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeaklySkewAndABPEquivCore

/-!
# Multiplicatively Disjoint Algebraic Circuits (`VP_{md} = VP`) & `VSBR` Depth Reduction

This module completes Malod and Portier's (*J. Complexity* 24(1):16–32, 2008,
`doi:10.1016/j.jco.2006.09.006`) equivalence **`VP_{md} = VP`** alongside Strassen homogenization
and the `VSBR` `O(log^2 s)` depth-reduction bridge building on `PNP.WeaklySkewAndABPEquivCore`:

1. **Degree-Interval Homogenization Compilation (`homogSlotGates`, `homogToMultDisjoint`):**
   - Compiles any well-formed `HomogArithDAG` of size `s` and degree `D` into an equivalent
     multiplicatively disjoint `ArithDAG` of size `≤ 2 * s * (D + 1) + 1` via disjoint
     degree-offset slot allocation.
2. **DAG Sanitization, Disjoint Summation, & `VP = VP_{md}` (`inVP_subset_inVPmd`,
   `inVPmd_iff_inVP`):**
   - Normalizes arbitrary `ArithDAG`s into well-formed circuits (`sanitizeArithDAG`), sums
     disjoint homogeneous components (`sumDisjointArithDAGs`), and combines with
     `PNP.VSBRDepthReduction.strassen_homogenization` to establish `InVPmd R P ↔ InVP R P`.
3. **`VSBR` Depth-Reduction Bridge (`vpmd_log_depth_reduction`):**
   - Proves that every homogeneous multiplicatively disjoint circuit compiles to an equivalent
     binary `ArithDAG` of multiplicative depth `≤ 3 * ceilLog2 d + 1` and binary depth
     `O(log d · log(s · d))`.

We credit the public Lean 4 algebraic and non-commutative circuit formalizations in
`https://github.com/cslib-community/cslib-frontier` (`Noncommutative/Nisan.lean`),
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

namespace PNP.MultDisjointCircuitEquivCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem
open PNP.WeaklySkewAndABPEquivCore

private theorem degWires_snoc {F : Type} {n : Nat} (gs : List (ArithGate F n))
    (g : ArithGate F n) :
    ArithDAG.degWires (gs ++ [g]) =
      ArithDAG.degWires gs ++ [g.degStep (ArithDAG.degWires gs)] := by
  simp [ArithDAG.degWires]

private theorem getD_append_left_w {α : Type} (xs ys : List α) (d : α) {u : Nat}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self_w {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getD_snoc_self_len {α : Type} (xs : List α) (v d : α) (k : Nat)
    (hk : k = xs.length) : (xs ++ [v]).getD k d = v := by
  subst hk; exact getD_snoc_self_w xs v d

private theorem getElem_eq_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat}
    (hi : i < xs.length) {v : α} (h : xs[i]? = some v) : xs[i]'hi = v := by
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem list_eq_take_getElem_drop {α : Type} :
    ∀ (xs : List α) {k : Nat} (hk : k < xs.length),
      xs = (xs.take k ++ [xs[k]'hk]) ++ xs.drop (k + 1)
  | [], _, hk => by cases hk
  | x :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
      have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
      have ih := list_eq_take_getElem_drop xs hk'
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (x :: ·) ih

private theorem gatesValidFrom_getElem {F : Type} {n : Nat} :
    ∀ (gs : List (ArithGate F n)) (idx k : Nat) (hk : k < gs.length),
      ArithDAG.gatesValidFrom idx gs = true → gs[k].valid (idx + k) = true
  | g :: gs, idx, 0, _, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h
      simpa using h.1
  | g :: gs, idx, k + 1, hk, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h
      have ih := gatesValidFrom_getElem gs (idx + 1) k (by simp at hk; omega) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

private theorem reachGates_output_irrel {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (o₁ o₂ w : Nat) :
    reachGates ⟨gs, o₁⟩ w = reachGates ⟨gs, o₂⟩ w :=
  rfl

private theorem arithGatesValidFrom_snoc {F : Type} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate F n)) (g : ArithGate F n),
      ArithDAG.gatesValidFrom k (gs ++ [g]) =
        (ArithDAG.gatesValidFrom k gs && g.valid (k + gs.length))
  | k, [], g => by simp [ArithDAG.gatesValidFrom]
  | k, a :: gs, g => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom, Bool.and_assoc, List.length_cons]
      congr 1
      simpa [Nat.add_assoc, Nat.add_comm 1 gs.length] using arithGatesValidFrom_snoc (k + 1) gs g

private theorem evalWires_getElem_step {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) {k : Nat} (hk : k < C.gates.length) :
    (ArithDAG.evalWires φ x C.gates).getD k 0 =
      (C.gates[k]'hk).evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k)) := by
  let gk := C.gates[k]'hk
  have hsplit : C.gates = (C.gates.take k ++ [gk]) ++ C.gates.drop (k + 1) :=
    list_eq_take_getElem_drop C.gates hk
  have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have he1 : ArithDAG.evalWires φ x (C.gates.take k ++ [gk]) =
      ArithDAG.evalWires φ x (C.gates.take k) ++
        [gk.evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k))] := by
    simp [ArithDAG.evalWires]
  have h1 : (ArithDAG.evalWires φ x (C.gates.take k ++ [gk])).getD k 0 =
      gk.evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k)) := by
    rw [he1, getD_snoc_self_len _ _ _ k (by rw [ArithDAG.evalWires_length, hk_take])]
  have h2 : (ArithDAG.evalWires φ x C.gates).getD k 0 =
      (ArithDAG.evalWires φ x (C.gates.take k ++ [gk])).getD k 0 := by
    conv_lhs => rw [hsplit]
    rw [evalWires_getD_append_left φ x (C.gates.take k ++ [gk]) (C.gates.drop (k + 1))
      (by rw [List.length_append, List.length_singleton, hk_take]; omega)]
  exact h2.trans h1

private theorem evalWires_take_getD {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) {k u : Nat}
    (hk : k < C.gates.length) (hu : u < k) :
    (ArithDAG.evalWires φ x (C.gates.take k)).getD u 0 =
      (ArithDAG.evalWires φ x C.gates).getD u 0 := by
  have hsplit : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
  have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  conv_rhs => rw [hsplit]
  rw [evalWires_getD_append_left φ x (C.gates.take k) (C.gates.drop k) (by rw [hk_take]; exact hu)]


private theorem flatMap_const_len {α : Type} (L : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).length = L) : ∀ m, ((List.range m).flatMap f).length = m * L
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, flatMap_const_len L f hf m, hf m, Nat.succ_mul]

private theorem flatMap_const_getElem? {α : Type} (L : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).length = L) :
    ∀ (m : Nat) {i j : Nat}, i < m → j < L →
      let outer := (List.range m).flatMap f
      let inner := f i
      outer[i * L + j]? = inner[j]?
  | 0, _, _, hi, _ => by cases hi
  | m + 1, i, j, hi, hj => by
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen : ((List.range m).flatMap f).length = m * L := flatMap_const_len L f hf m
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hidx : i * L + j < ((List.range m).flatMap f).length := by
          rw [hlen]; calc i * L + j < i * L + L := Nat.add_lt_add_left hj _
            _ = (i + 1) * L := (Nat.succ_mul i L).symm
            _ ≤ m * L := Nat.mul_le_mul_right L hlt
        rw [List.getElem?_append_left hidx]
        exact flatMap_const_getElem? L f hf m hlt hj
      · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

private theorem gatesValidFrom_of_forall {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (ArithGate F n)),
      (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid (idx + k) = true) →
      ArithDAG.gatesValidFrom idx gs = true
  | _, [], _ => rfl
  | idx, _ :: gs, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _),
        gatesValidFrom_of_forall (idx + 1) gs fun k hk => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk)

/-- Two-gate offset slot `(2 * slot, 2 * slot + 1)` emitted for `(u, l)` in
`homogToMultDisjoint`: `2 * slot` holds a private scalar constant (`c` for `.smul`, `0` otherwise)
and `2 * slot + 1` evaluates `H.wirePoly u` on the exclusive offset block `[l, l + deg u)`. -/
def homogSlotGates {F : Type} [Zero F] {n : Nat} (H : HomogArithDAG F n) (D u l : Nat) :
    List (ArithGate F n) :=
  let slot := u * (D + 1) + l
  if H.gateDeg u + l ≤ D then
    match H.gates[u]? with
    | some (.zero _)   => [.const 0, .const 0]
    | some (.const c)  => [.const 0, .const c]
    | some (.var i)    => [.const 0, .var i]
    | some (.smul c a) => [.const c, .mul (2 * slot) (2 * (a * (D + 1) + l) + 1)]
    | some (.add a b)  => [.const 0, .add (2 * (a * (D + 1) + l) + 1) (2 * (b * (D + 1) + l) + 1)]
    | some (.mul a b)  =>
        [.const 0, .mul (2 * (a * (D + 1) + l) + 1) (2 * (b * (D + 1) + (l + H.gateDeg a)) + 1)]
    | none => [.const 0, .const 0]
  else [.const 0, .const 0]

private theorem homogSlotGates_length {F : Type} [Zero F] {n : Nat}
    (H : HomogArithDAG F n) (D u l : Nat) : (homogSlotGates H D u l).length = 2 := by
  dsimp only [homogSlotGates]; split_ifs
  · cases H.gates[u]? with | none => rfl | some g => cases g <;> rfl
  · rfl

/-- **Homogeneous-to-Multiplicatively-Disjoint Compiler (`homogToMultDisjoint`):**
Duplicates each gate `u` of `H : HomogArithDAG F n` at offsets `0 ≤ l ≤ H.degree` into a
multiplicatively disjoint `ArithDAG F n` of size `≤ 2 * H.size * (H.degree + 1) + 1`
computing `H.toMvPoly`. -/
def homogToMultDisjoint {F : Type} [Zero F] {n : Nat} (H : HomogArithDAG F n) :
    ArithDAG F n :=
  if H.output < H.gates.length then
    let D := H.degree
    let gs := (List.range H.gates.length).flatMap fun u =>
      (List.range (D + 1)).flatMap (homogSlotGates H D u)
    ⟨gs, 2 * (H.output * (D + 1)) + 1⟩
  else ⟨[.const 0], 0⟩

private theorem homog_at_step {F : Type} [CommSemiring F] {n : Nat}
    (H : HomogArithDAG F n) (hval : HomogArithDAG.gatesValidFrom [] H.gates = true)
    {u : Nat} (hu : u < H.gates.length) :
    (H.gates[u]'hu).valid (HomogArithDAG.degWires (H.gates.take u)) = true ∧
    (∀ w < u, (HomogArithDAG.degWires (H.gates.take u)).getD w 0 = H.gateDeg w) ∧
    H.gateDeg u = (H.gates[u]'hu).degStep (HomogArithDAG.degWires (H.gates.take u)) ∧
    H.wirePoly u = (H.gates[u]'hu).evalPolyStep (HomogArithDAG.polyWires (H.gates.take u)) ∧
    (∀ w < u, (HomogArithDAG.polyWires (H.gates.take u)).getD w 0 = H.wirePoly w) := by
  let gu := H.gates[u]'hu
  have hsplit : H.gates = (H.gates.take u ++ [gu]) ++ H.gates.drop (u + 1) :=
    list_eq_take_getElem_drop H.gates hu
  have hu_take : (H.gates.take u).length = u := List.length_take_of_le (Nat.le_of_lt hu)
  have hv_all := hval
  conv_lhs at hv_all => rw [hsplit]
  rw [HomogArithDAG.gatesValidFrom_append, HomogArithDAG.gatesValidFrom_append] at hv_all
  simp only [Bool.and_eq_true, HomogArithDAG.gatesValidFrom, Bool.and_true] at hv_all
  have hdg_prefix : HomogArithDAG.degWiresFrom [] (H.gates.take u) =
      HomogArithDAG.degWires (H.gates.take u) := rfl
  rw [hdg_prefix] at hv_all
  have hsplit2 : H.gates = H.gates.take u ++ H.gates.drop u := (List.take_append_drop u H.gates).symm
  have hw_deg : ∀ w < u, (HomogArithDAG.degWires (H.gates.take u)).getD w 0 = H.gateDeg w := fun w hw => by
    unfold HomogArithDAG.gateDeg; conv_rhs => rw [hsplit2]
    exact (HomogArithDAG.degWires_getD_append_left (H.gates.take u) (H.gates.drop u)
      (by rw [hu_take]; exact hw)).symm
  have hw_poly : ∀ w < u, (HomogArithDAG.polyWires (H.gates.take u)).getD w 0 = H.wirePoly w := fun w hw => by
    unfold HomogArithDAG.wirePoly; conv_rhs => rw [hsplit2]
    exact (HomogArithDAG.polyWires_getD_append_left (H.gates.take u) (H.gates.drop u)
      (by rw [hu_take]; exact hw)).symm
  have hdg_u : H.gateDeg u = gu.degStep (HomogArithDAG.degWires (H.gates.take u)) := by
    unfold HomogArithDAG.gateDeg; conv_lhs => rw [hsplit]
    rw [HomogArithDAG.degWires_getD_append_left (H.gates.take u ++ [gu]) (H.gates.drop (u + 1))
      (by rw [List.length_append, List.length_singleton, hu_take]; omega)]
    have hsn : HomogArithDAG.degWires (H.gates.take u ++ [gu]) =
        HomogArithDAG.degWires (H.gates.take u) ++ [gu.degStep (HomogArithDAG.degWires (H.gates.take u))] := by
      simp [HomogArithDAG.degWires, HomogArithDAG.degWiresFrom]
    rw [hsn, getD_snoc_self_len _ _ _ u (by rw [HomogArithDAG.degWires_length, hu_take])]
  have hpl_u : H.wirePoly u = gu.evalPolyStep (HomogArithDAG.polyWires (H.gates.take u)) := by
    unfold HomogArithDAG.wirePoly; conv_lhs => rw [hsplit]
    rw [HomogArithDAG.polyWires_getD_append_left (H.gates.take u ++ [gu]) (H.gates.drop (u + 1))
      (by rw [List.length_append, List.length_singleton, hu_take]; omega)]
    have hsn : HomogArithDAG.polyWires (H.gates.take u ++ [gu]) =
        HomogArithDAG.polyWires (H.gates.take u) ++
          [gu.evalPolyStep (HomogArithDAG.polyWires (H.gates.take u))] := by
      simp [HomogArithDAG.polyWires, HomogArithDAG.polyWiresFrom]
    rw [hsn, getD_snoc_self_len _ _ _ u (by rw [HomogArithDAG.polyWires_length, hu_take])]
  exact ⟨hv_all.1.2, hw_deg, hdg_u, hpl_u, hw_poly⟩

private theorem homogSlotGates_decode {F : Type} [Zero F] {n : Nat}
    (H : HomogArithDAG F n) (D k : Nat)
    (hk : k < ((List.range H.gates.length).flatMap fun u =>
      (List.range (D + 1)).flatMap (homogSlotGates H D u)).length) :
    let u := (k / 2) / (D + 1); let l := (k / 2) % (D + 1); let b := k % 2
    u < H.gates.length ∧ l < D + 1 ∧ b < 2 ∧ 2 * (u * (D + 1) + l) + b = k ∧
    ((List.range H.gates.length).flatMap fun u =>
      (List.range (D + 1)).flatMap (homogSlotGates H D u)).getD k (.const 0) =
      (homogSlotGates H D u l).getD b (.const 0) := by
  let gs := (List.range H.gates.length).flatMap fun u => (List.range (D + 1)).flatMap (homogSlotGates H D u)
  have hrow : ∀ u, ((List.range (D + 1)).flatMap (homogSlotGates H D u)).length = (D + 1) * 2 :=
    fun u => flatMap_const_len 2 (homogSlotGates H D u) (homogSlotGates_length H D u) (D + 1)
  have hgs_len : gs.length = H.gates.length * ((D + 1) * 2) :=
    flatMap_const_len ((D + 1) * 2) _ hrow H.gates.length
  have hq_lt : k / 2 < H.gates.length * (D + 1) := by
    have hlt2 : k < (H.gates.length * (D + 1)) * 2 := by
      rw [Nat.mul_assoc]; change k < gs.length at hk; rw [hgs_len] at hk; exact hk
    omega
  set q := k / 2; set u := q / (D + 1); set l := q % (D + 1); set b := k % 2
  have hu : u < H.gates.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hq_lt; exact hq_lt)
  have hl : l < D + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hb : b < 2 := Nat.mod_lt _ (by omega)
  have hq_eq : u * (D + 1) + l = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q (D + 1)
  have hk_eq : 2 * (u * (D + 1) + l) + b = k := by rw [hq_eq]; exact Nat.div_add_mod k 2
  have hidx : u * ((D + 1) * 2) + (l * 2 + b) = 2 * (u * (D + 1) + l) + b := by ring
  have h1 := flatMap_const_getElem? ((D + 1) * 2)
    (fun r => (List.range (D + 1)).flatMap (homogSlotGates H D r)) hrow H.gates.length hu
    (by omega : l * 2 + b < (D + 1) * 2)
  have h2 := flatMap_const_getElem? 2 (homogSlotGates H D u) (homogSlotGates_length H D u) (D + 1) hl hb
  dsimp only at h1 h2
  let sl := homogSlotGates H D u l
  have hb_sl : b < sl.length := by dsimp only [sl]; rw [homogSlotGates_length]; exact hb
  have hgetD : sl[b]'hb_sl = sl.getD b (.const 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_sl, Option.getD_some]
  have hget : gs.getD k (.const 0) = sl.getD b (.const 0) := by
    rw [List.getD_eq_getElem?_getD, ← hk_eq, ← hidx, (h1.trans h2).trans (List.getElem?_eq_getElem hb_sl),
      Option.getD_some, hgetD]
  exact ⟨hu, hl, hb, hk_eq, hget⟩

/-- **Complete Specification of `homogToMultDisjoint`:**
Compiles any well-formed `HomogArithDAG F n` into a multiplicatively disjoint `ArithDAG F n`
of size `≤ 2 * H.size * (H.degree + 1) + 1` with identical formal polynomial `H.toMvPoly`. -/
theorem homogToMultDisjoint_spec {F : Type} [CommSemiring F] {n : Nat}
    (H : HomogArithDAG F n) (hWF : H.WellFormed = true) :
    dagIsMultDisjoint (homogToMultDisjoint H) = true ∧
    (homogToMultDisjoint H).size ≤ 2 * H.size * (H.degree + 1) + 1 ∧
    (homogToMultDisjoint H).toMvPoly = H.toMvPoly := by
  have hwf' := hWF; simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨hHval, hout⟩ := hwf'
  let D := H.degree; let s := H.gates.length
  let gs := (List.range s).flatMap fun u => (List.range (D + 1)).flatMap (homogSlotGates H D u)
  have hdag_eq : homogToMultDisjoint H = ⟨gs, 2 * (H.output * (D + 1)) + 1⟩ := by
    unfold homogToMultDisjoint; simp [hout, D, s, gs]
  have hrow_len : ∀ u, ((List.range (D + 1)).flatMap (homogSlotGates H D u)).length = (D + 1) * 2 :=
    fun u => flatMap_const_len 2 (homogSlotGates H D u) (homogSlotGates_length H D u) (D + 1)
  have hgs_len : gs.length = s * ((D + 1) * 2) := flatMap_const_len ((D + 1) * 2) _ hrow_len s
  have hidx_lt : ∀ {u l b : Nat}, u < s → l < D + 1 → b < 2 → 2 * (u * (D + 1) + l) + b < gs.length :=
    fun {u l b} hu hl hb => by
      rw [hgs_len]
      have h3 : 2 * (u * (D + 1) + D + 1) = (u + 1) * ((D + 1) * 2) := by ring
      have h4 : (u + 1) * ((D + 1) * 2) ≤ s * ((D + 1) * 2) := Nat.mul_le_mul_right _ hu
      omega
  have hget_slot : ∀ {u l b : Nat} (hu : u < s) (hl : l < D + 1) (hb : b < 2),
      gs[2 * (u * (D + 1) + l) + b]'(hidx_lt hu hl hb) = (homogSlotGates H D u l).getD b (.const 0) := by
    intro u l b hu hl hb
    have hd := homogSlotGates_decode H D (2 * (u * (D + 1) + l) + b) (hidx_lt hu hl hb)
    have hq_eq : (2 * (u * (D + 1) + l) + b) / 2 = u * (D + 1) + l := by omega
    have hu_eq : (u * (D + 1) + l) / (D + 1) = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
    have hl_eq : (u * (D + 1) + l) % (D + 1) = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    have hb_eq : (2 * (u * (D + 1) + l) + b) % 2 = b := by omega
    have hget := hd.2.2.2.2
    rw [hq_eq, hu_eq, hl_eq, hb_eq] at hget
    rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt hu hl hb), Option.getD_some]
  have hval_gs : ArithDAG.gatesValidFrom 0 gs = true := by
    refine gatesValidFrom_of_forall 0 gs fun k hk => ?_
    rw [Nat.zero_add]; obtain ⟨hu, hl, hb, hk_eq, hslot_get⟩ := homogSlotGates_decode H D k hk
    set u := (k / 2) / (D + 1); set l := (k / 2) % (D + 1)
    have hgs_eq : gs[k]'hk = (homogSlotGates H D u l).getD (k % 2) (.const 0) := by
      rw [← hslot_get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hgs_eq]
    have hstep := homog_at_step H hHval hu
    have htake_len : (HomogArithDAG.degWires (H.gates.take u)).length = u := by
      rw [HomogArithDAG.degWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb0 | hb1
    · have hb_eq : k % 2 = 0 := by omega
      rw [hb_eq]; dsimp only [homogSlotGates]; split_ifs
      · cases H.gates[u]? with | none => rfl | some g => cases g <;> rfl
      · rfl
    · rw [hb1]; dsimp only [homogSlotGates]
      by_cases hle : H.gateDeg u + l ≤ D
      · simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hu]; have hv_u := hstep.1
        cases hgu : H.gates[u]'hu with
        | zero _ | const _ | var _ => rfl
        | smul c a =>
            simp only [HomogGate.valid, hgu, htake_len, decide_eq_true_eq] at hv_u
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u (Nat.succ_pos _)
            rw [← hk_eq]; exact ⟨by omega, by omega⟩
        | add a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.1 (Nat.succ_pos _)
            have : b' * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.2 (Nat.succ_pos _)
            rw [← hk_eq]; exact ⟨by omega, by omega⟩
        | mul a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hstep.2.2.1] at hle; simp only [HomogGate.degStep, hgu] at hle
            rw [hstep.2.1 a hv_u.1.1.1, hstep.2.1 b' hv_u.1.1.2] at hle hv_u
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.1.1 (Nat.succ_pos _)
            have hb1_le : (b' + 1) * (D + 1) ≤ u * (D + 1) := Nat.mul_le_mul_right _ hv_u.1.1.2
            rw [Nat.succ_mul] at hb1_le; rw [← hk_eq]; exact ⟨by omega, by omega⟩
      · simp only [hle, ↓reduceIte]; rfl
  have hout_gs : 2 * (H.output * (D + 1)) + 1 < gs.length := hidx_lt hout (Nat.zero_lt_succ D) (by omega)
  have heval_u : ∀ u : Nat, u < s → ∀ l : Nat, H.gateDeg u + l ≤ D →
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
        (2 * (u * (D + 1) + l) + 1) 0 = H.wirePoly u := by
    intro u; induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu l hle; have hl : l < D + 1 := by omega
        have hk_lt := hidx_lt hu hl (by omega : 1 < 2); have hH := homog_at_step H hHval hu
        have htake_len : (HomogArithDAG.degWires (H.gates.take u)).length = u := by
          rw [HomogArithDAG.degWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
        rw [evalWires_getElem_step ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt,
          hget_slot hu hl (by omega : 1 < 2)]
        dsimp only [homogSlotGates]; simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hu, hH.2.2.2.1]
        have hv_u := hH.1; have hdp := hH.2.1; have hpp := hH.2.2.2.2
        cases hgu : H.gates[u]'hu with
        | zero _ | const _ | var _ => simp [ArithGate.evalStep, HomogGate.evalPolyStep]
        | smul c a =>
            simp only [HomogGate.valid, hgu, htake_len, decide_eq_true_eq] at hv_u
            rw [hH.2.2.1, hgu] at hle; simp only [HomogGate.degStep] at hle
            rw [hdp a hv_u] at hle
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u (Nat.succ_pos _)
            have h0_lt : 2 * (u * (D + 1) + l) < gs.length := by
              have := hidx_lt hu hl (by omega : 0 < 2); omega
            have hs0 : gs[2 * (u * (D + 1) + l)]'h0_lt = (homogSlotGates H D u l).getD 0 (.const 0) := by
              simpa only [Nat.add_zero] using hget_slot hu hl (by omega : 0 < 2)
            have h0_step := evalWires_getElem_step ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X h0_lt
            rw [hs0] at h0_step
            have hle_u : H.gateDeg u + l ≤ D := by
              rw [hH.2.2.1, hgu]; simp only [HomogGate.degStep]; rw [hdp a hv_u]; exact hle
            simp only [homogSlotGates, hle_u, ↓reduceIte, List.getElem?_eq_getElem hu, hgu,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, ArithGate.evalStep] at h0_step
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.evalStep, HomogGate.evalPolyStep]
            rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
            rw [evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega),
              evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega)]
            dsimp only
            rw [← List.getD_eq_getElem?_getD] at h0_step
            rw [h0_step, ih a hv_u (Nat.lt_trans hv_u hu) l hle, hpp a hv_u]
        | add a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hH.2.2.1, hgu] at hle; simp only [HomogGate.degStep] at hle
            rw [hdp a hv_u.1.1] at hle hv_u
            rw [hdp b' hv_u.1.2] at hv_u
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.1 (Nat.succ_pos _)
            have : b' * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.2 (Nat.succ_pos _)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.evalStep, HomogGate.evalPolyStep]
            rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega),
              evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega),
              ih a hv_u.1.1 (Nat.lt_trans hv_u.1.1 hu) l (by omega),
              ih b' hv_u.1.2 (Nat.lt_trans hv_u.1.2 hu) l (by omega), hpp a hv_u.1.1, hpp b' hv_u.1.2]
        | mul a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hH.2.2.1, hgu] at hle; simp only [HomogGate.degStep] at hle
            rw [hdp a hv_u.1.1.1, hdp b' hv_u.1.1.2] at hle hv_u
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u.1.1.1 (Nat.succ_pos _)
            have hb1 : (b' + 1) * (D + 1) ≤ u * (D + 1) := Nat.mul_le_mul_right _ hv_u.1.1.2
            rw [Nat.succ_mul] at hb1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, ArithGate.evalStep, HomogGate.evalPolyStep]
            rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega),
              evalWires_take_getD ⟨gs, 0⟩ MvPolynomial.C MvPolynomial.X hk_lt (by omega),
              ih a hv_u.1.1.1 (Nat.lt_trans hv_u.1.1.1 hu) l (by omega),
              ih b' hv_u.1.1.2 (Nat.lt_trans hv_u.1.1.2 hu) (l + H.gateDeg a) (by omega),
              hpp a hv_u.1.1.1, hpp b' hv_u.1.1.2]
  have hreach_ico : ∀ u : Nat, u < s → 1 ≤ H.gateDeg u → ∀ l : Nat, H.gateDeg u + l ≤ D →
      ∀ w ∈ reachGates ⟨gs, 2 * (H.output * (D + 1)) + 1⟩ (2 * (u * (D + 1) + l) + 1),
        l ≤ (w / 2) % (D + 1) ∧ (w / 2) % (D + 1) < l + H.gateDeg u := by
    intro u; induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu hdeg_pos l hle w hw
        have hl : l < D + 1 := by omega
        have hk_lt := hidx_lt hu hl (by omega : 1 < 2); have hH := homog_at_step H hHval hu
        have htake_len : (HomogArithDAG.degWires (H.gates.take u)).length = u := by
          rw [HomogArithDAG.degWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
        have hself_mod : ((2 * (u * (D + 1) + l) + 1) / 2) % (D + 1) = l := by
          rw [show (2 * (u * (D + 1) + l) + 1) / 2 = u * (D + 1) + l by omega,
            Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
        have hhelper_mod : ((2 * (u * (D + 1) + l)) / 2) % (D + 1) = l := by
          rw [show (2 * (u * (D + 1) + l)) / 2 = u * (D + 1) + l by omega,
            Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
        rw [reachGates_eq_of_lt ⟨gs, _⟩ hval_gs hk_lt, hget_slot hu hl (by omega : 1 < 2)] at hw
        dsimp only [homogSlotGates] at hw; simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hu] at hw
        have hv_u := hH.1; have hdp := hH.2.1; have hde := hH.2.2.1
        cases hgu : H.gates[u]'hu with
        | zero _ => simp only [hgu, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.getD_some, Finset.mem_singleton] at hw
                    subst hw; rw [hself_mod]; omega
        | const _ => rw [hde] at hdeg_pos; simp [HomogGate.degStep, hgu] at hdeg_pos
        | var _ => rw [hde] at hdeg_pos; simp only [HomogGate.degStep, hgu] at hdeg_pos
                   simp only [hgu, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                     Option.getD_some, Finset.mem_singleton] at hw
                   subst hw; rw [hself_mod, hde]; simp [HomogGate.degStep, hgu]
        | smul c a =>
            simp only [HomogGate.valid, hgu, htake_len, decide_eq_true_eq] at hv_u
            rw [hde, hgu] at hle hdeg_pos ⊢; simp only [HomogGate.degStep] at hle hdeg_pos ⊢
            rw [hdp a hv_u] at hle hdeg_pos ⊢
            simp only [hgu, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Finset.mem_insert, Finset.mem_union] at hw
            rcases hw with rfl | h0 | ha
            · rw [hself_mod]; omega
            · have h0_lt : 2 * (u * (D + 1) + l) < gs.length := by
                have := hidx_lt hu hl (by omega : 0 < 2); omega
              have hs0 : gs[2 * (u * (D + 1) + l)]'h0_lt = (homogSlotGates H D u l).getD 0 (.const 0) := by
                simpa only [Nat.add_zero] using hget_slot hu hl (by omega : 0 < 2)
              rw [reachGates_eq_of_lt ⟨gs, _⟩ hval_gs h0_lt, hs0] at h0
              have hle_u : H.gateDeg u + l ≤ D := by
                rw [hde, hgu]; simp only [HomogGate.degStep]; rw [hdp a hv_u]; exact hle
              simp only [homogSlotGates, hle_u, ↓reduceIte, List.getElem?_eq_getElem hu, hgu,
                List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Finset.mem_singleton] at h0
              subst h0; rw [hhelper_mod]; omega
            · exact ih a hv_u (Nat.lt_trans hv_u hu) hdeg_pos l hle w ha
        | add a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hde, hgu] at hle hdeg_pos ⊢; simp only [HomogGate.degStep] at hle hdeg_pos ⊢
            rw [hdp a hv_u.1.1] at hle hdeg_pos hv_u ⊢
            rw [hdp b' hv_u.1.2] at hv_u
            simp only [hgu, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Finset.mem_insert, Finset.mem_union] at hw
            rcases hw with rfl | ha | hb
            · rw [hself_mod]; omega
            · exact ih a hv_u.1.1 (Nat.lt_trans hv_u.1.1 hu) hdeg_pos l hle w ha
            · have := ih b' hv_u.1.2 (Nat.lt_trans hv_u.1.2 hu) (by omega) l (by omega) w hb; omega
        | mul a b' =>
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hde, hgu] at hle ⊢; simp only [HomogGate.degStep] at hle ⊢
            simp only [hdp a hv_u.1.1.1, hdp b' hv_u.1.1.2] at hle hv_u ⊢
            simp only [hgu, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Finset.mem_insert, Finset.mem_union] at hw
            rcases hw with rfl | ha | hb
            · rw [hself_mod]; omega
            · have := ih a hv_u.1.1.1 (Nat.lt_trans hv_u.1.1.1 hu) hv_u.1.2 l (by omega) w ha; omega
            · have := ih b' hv_u.1.1.2 (Nat.lt_trans hv_u.1.1.2 hu) hv_u.2 (l + H.gateDeg a) (by omega) w hb; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hdag_eq, isMultDisjoint_iff]
    refine ⟨⟨hval_gs, hout_gs⟩, fun k hk u' v' hmul => ?_⟩
    obtain ⟨hu, hl, hb, _, hslot_get⟩ := homogSlotGates_decode H D k hk
    set u := (k / 2) / (D + 1); set l := (k / 2) % (D + 1)
    have hgs_eq : gs[k]'hk = (homogSlotGates H D u l).getD (k % 2) (.const 0) := by
      rw [← hslot_get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hgs_eq] at hmul
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb0 | hb1
    · have hb_eq : k % 2 = 0 := by omega
      rw [hb_eq] at hmul; dsimp only [homogSlotGates] at hmul
      by_cases hle : H.gateDeg u + l ≤ D
      · simp only [hle, ↓reduceIte] at hmul
        cases hopt : H.gates[u]? with
        | none => simp [hopt] at hmul
        | some g => cases g <;> simp [hopt] at hmul
      · simp only [hle, ↓reduceIte] at hmul; simp at hmul
    · rw [hb1] at hmul; dsimp only [homogSlotGates] at hmul
      by_cases hle : H.gateDeg u + l ≤ D
      · simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hu] at hmul
        have hH := homog_at_step H hHval hu
        have htake_len : (HomogArithDAG.degWires (H.gates.take u)).length = u := by
          rw [HomogArithDAG.degWires_length, List.length_take_of_le (Nat.le_of_lt hu)]
        have hv_u := hH.1; have hdp := hH.2.1; have hde := hH.2.2.1
        cases hgu : H.gates[u]'hu with
        | zero _ | const _ | var _ | add _ _ => simp [hgu] at hmul
        | smul c a =>
            rw [hgu] at hmul
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some] at hmul
            rcases ArithGate.mul.inj hmul with ⟨rfl, rfl⟩
            simp only [HomogGate.valid, hgu, htake_len, decide_eq_true_eq] at hv_u
            have h0_lt : 2 * (u * (D + 1) + l) < gs.length := by
              have := hidx_lt hu hl (by omega : 0 < 2); omega
            have hs0 : gs[2 * (u * (D + 1) + l)]'h0_lt = (homogSlotGates H D u l).getD 0 (.const 0) := by
              simpa only [Nat.add_zero] using hget_slot hu hl (by omega : 0 < 2)
            rw [reachGates_eq_of_lt ⟨gs, _⟩ hval_gs h0_lt, hs0]
            simp only [homogSlotGates, hle, ↓reduceIte, List.getElem?_eq_getElem hu, hgu,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              Finset.disjoint_singleton_left]
            intro hmem
            have : a * (D + 1) < u * (D + 1) := Nat.mul_lt_mul_of_pos_right hv_u (Nat.succ_pos _)
            have := reachGates_le ⟨gs, _⟩ hval_gs (2 * (a * (D + 1) + l) + 1)
              (hidx_lt (Nat.lt_trans hv_u hu) hl (by omega)) _ hmem; omega
        | mul a b' =>
            rw [hgu] at hmul
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some] at hmul
            rcases ArithGate.mul.inj hmul with ⟨rfl, rfl⟩
            simp only [HomogGate.valid, hgu, htake_len, Bool.and_eq_true, decide_eq_true_eq] at hv_u
            rw [hde, hgu] at hle; simp only [HomogGate.degStep] at hle
            rw [hdp a hv_u.1.1.1, hdp b' hv_u.1.1.2] at hle hv_u
            rw [Finset.disjoint_left]; intro w hwa hwb
            have := hreach_ico a (Nat.lt_trans hv_u.1.1.1 hu) hv_u.1.2 l (by omega) w hwa
            have := hreach_ico b' (Nat.lt_trans hv_u.1.1.2 hu) hv_u.2 (l + H.gateDeg a) (by omega) w hwb; omega
      · simp only [hle, ↓reduceIte] at hmul; cases hmul
  · rw [hdag_eq]; change gs.length ≤ 2 * H.gates.length * (H.degree + 1) + 1
    rw [hgs_len]; dsimp only [s, D]; ring_nf; omega
  · rw [hdag_eq]; change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
      (2 * (H.output * (D + 1)) + 1) 0 = H.toMvPoly
    dsimp only [HomogArithDAG.toMvPoly]
    simpa [Nat.add_zero] using heval_u H.output hout 0 (by simp [D, HomogArithDAG.degree])

/-- Remap wire references of a gate at position `k`: out-of-range wires become `0` (`const 0`)
and in-range wires shift upward by `+1`. -/
def sanitizeGate {F : Type} {n : Nat} (k : Nat) : ArithGate F n → ArithGate F n
  | .const c => .const c
  | .var i   => .var i
  | .add u v => .add (if u < k then u + 1 else 0) (if v < k then v + 1 else 0)
  | .mul u v => .mul (if u < k then u + 1 else 0) (if v < k then v + 1 else 0)

/-- Remap a list of `ArithGate`s starting from position `k`. -/
def sanitizeGates {F : Type} {n : Nat} : Nat → List (ArithGate F n) → List (ArithGate F n)
  | _, [] => []
  | k, g :: gs => sanitizeGate k g :: sanitizeGates (k + 1) gs

/-- Normalize an arbitrary `ArithDAG F n` into a `WellFormed` `ArithDAG F n` of size
`≤ C.size + 1` and degree `≤ C.degree` preserving `evalRing` across all commutative rings. -/
def sanitizeArithDAG {F : Type} [Zero F] {n : Nat} (C : ArithDAG F n) : ArithDAG F n :=
  if C.output < C.gates.length then ⟨.const 0 :: sanitizeGates 0 C.gates, C.output + 1⟩
  else ⟨[.const 0], 0⟩

private theorem sanitizeGates_snoc {F : Type} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate F n)) (g : ArithGate F n),
      sanitizeGates k (gs ++ [g]) = sanitizeGates k gs ++ [sanitizeGate (k + gs.length) g]
  | k, [], g => by simp [sanitizeGates]
  | k, a :: gs, g => by
      simp only [List.cons_append, sanitizeGates, sanitizeGates_snoc (k + 1) gs g, List.length_cons]
      rw [show k + 1 + gs.length = k + (gs.length + 1) by omega]

private theorem sanitizeArithDAG_spec {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n) :
    (sanitizeArithDAG C).WellFormed ∧ (sanitizeArithDAG C).size ≤ C.size + 1 ∧
    (sanitizeArithDAG C).degree ≤ C.degree ∧
    ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
      (sanitizeArithDAG C).evalRing φ x = C.evalRing φ x := by
  have hprefix : ∀ (gs : List (ArithGate F n)),
      let sgs : List (ArithGate F n) := .const 0 :: sanitizeGates 0 gs
      sgs.length = gs.length + 1 ∧ ArithDAG.gatesValidFrom 0 sgs = true ∧
      (∀ k < gs.length, (ArithDAG.degWires sgs).getD (k + 1) 0 ≤ (ArithDAG.degWires gs).getD k 0) ∧
      ((ArithDAG.degWires sgs).getD 0 0 = 0) ∧
      (∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
        (ArithDAG.evalWires φ x sgs).getD 0 0 = 0 ∧
        ∀ k < gs.length, (ArithDAG.evalWires φ x sgs).getD (k + 1) 0 = (ArithDAG.evalWires φ x gs).getD k 0) := by
    intro gs; induction gs using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, fun {R} _ φ x =>
          ⟨by simp [sanitizeGates, ArithDAG.evalWires, ArithGate.evalStep], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    | append_singleton gs g ih =>
        obtain ⟨ih_len, ih_val, ih_deg, ih_d0, ih_ev⟩ := ih
        have hsnoc : (.const 0 :: sanitizeGates 0 (gs ++ [g])) =
            (.const 0 :: sanitizeGates 0 gs) ++ [sanitizeGate gs.length g] := by simp [sanitizeGates_snoc]
        have hg_valid : (sanitizeGate gs.length g).valid (.const 0 :: sanitizeGates 0 gs).length = true := by
          rw [ih_len]; cases g with
          | const _ | var _ => rfl
          | add u v | mul u v =>
              simp only [sanitizeGate, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              constructor <;> split_ifs <;> omega
        have hval_snoc : ArithDAG.gatesValidFrom 0 (.const 0 :: sanitizeGates 0 (gs ++ [g])) = true := by
          rw [hsnoc, arithGatesValidFrom_snoc, Nat.zero_add]; exact (Bool.and_eq_true _ _).mpr ⟨ih_val, hg_valid⟩
        refine ⟨(by rw [hsnoc, List.length_append, List.length_singleton, ih_len, List.length_append,
          List.length_singleton]), hval_snoc, ?_, ?_, ?_⟩
        · intro k hk; rw [List.length_append, List.length_singleton] at hk; rw [hsnoc, degWires_snoc, degWires_snoc]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [getD_append_left_w _ _ _ (by rw [ArithDAG.degWires_length, ih_len]; omega),
              getD_append_left_w _ _ _ (by rw [ArithDAG.degWires_length]; exact hlt)]; exact ih_deg k hlt
          · rw [getD_snoc_self_len _ _ _ (gs.length + 1) (by rw [ArithDAG.degWires_length, ih_len]),
              getD_snoc_self_len _ _ _ gs.length (ArithDAG.degWires_length gs).symm]
            have hw_le : ∀ w, (ArithDAG.degWires (.const 0 :: sanitizeGates 0 gs)).getD
                (if w < gs.length then w + 1 else 0) 0 ≤ (ArithDAG.degWires gs).getD w 0 := fun w => by
              split_ifs with hw
              · exact ih_deg w hw
              · rw [ih_d0]; exact Nat.zero_le _
            cases g with
            | const _ | var _ => simp [sanitizeGate, ArithGate.degStep]
            | add u v => exact max_le_max (hw_le u) (hw_le v)
            | mul u v => exact Nat.add_le_add (hw_le u) (hw_le v)
        · rw [hsnoc, degWires_snoc, getD_append_left_w _ _ _ (by rw [ArithDAG.degWires_length, ih_len]; omega)]
          exact ih_d0
        · intro R _ φ x; obtain ⟨ih0, ihk⟩ := ih_ev φ x
          have hev_s1 : ArithDAG.evalWires φ x ((.const 0 :: sanitizeGates 0 gs) ++ [sanitizeGate gs.length g]) =
              ArithDAG.evalWires φ x (.const 0 :: sanitizeGates 0 gs) ++
                [(sanitizeGate gs.length g).evalStep φ x
                  (ArithDAG.evalWires φ x (.const 0 :: sanitizeGates 0 gs))] := by simp [ArithDAG.evalWires]
          have hev_s2 : ArithDAG.evalWires φ x (gs ++ [g]) =
              ArithDAG.evalWires φ x gs ++ [g.evalStep φ x (ArithDAG.evalWires φ x gs)] := by
            simp [ArithDAG.evalWires]
          refine ⟨(by rw [hsnoc, hev_s1,
            getD_append_left_w _ _ _ (by rw [ArithDAG.evalWires_length, ih_len]; omega)]; exact ih0),
            fun k hk => ?_⟩
          rw [List.length_append, List.length_singleton] at hk; rw [hsnoc, hev_s1, hev_s2]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [getD_append_left_w _ _ _ (by rw [ArithDAG.evalWires_length, ih_len]; omega),
              getD_append_left_w _ _ _ (by rw [ArithDAG.evalWires_length]; exact hlt)]; exact ihk k hlt
          · rw [getD_snoc_self_len _ _ _ (gs.length + 1) (by rw [ArithDAG.evalWires_length, ih_len]),
              getD_snoc_self_len _ _ _ gs.length (ArithDAG.evalWires_length φ x gs).symm]
            have hw_eq : ∀ w, (ArithDAG.evalWires φ x (.const 0 :: sanitizeGates 0 gs)).getD
                (if w < gs.length then w + 1 else 0) 0 = (ArithDAG.evalWires φ x gs).getD w 0 := fun w => by
              split_ifs with hw
              · exact ihk w hw
              · rw [ih0, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by rw [ArithDAG.evalWires_length]; omega)]; rfl
            cases g with
            | const _ | var _ => rfl
            | add u v | mul u v => simp only [sanitizeGate, ArithGate.evalStep]; rw [hw_eq u, hw_eq v]
  by_cases hout : C.output < C.gates.length
  · obtain ⟨hlen, hval, hdeg, _, hev⟩ := hprefix C.gates
    have hs_eq : sanitizeArithDAG C = ⟨.const 0 :: sanitizeGates 0 C.gates, C.output + 1⟩ := by
      unfold sanitizeArithDAG; simp [hout]
    rw [hs_eq]
    refine ⟨⟨hval, by change C.output + 1 < (.const 0 :: sanitizeGates 0 C.gates).length; omega⟩,
      (by change (.const 0 :: sanitizeGates 0 C.gates).length ≤ C.gates.length + 1; omega),
      hdeg C.output hout, fun {R} _ φ x => (hev φ x).2 C.output hout⟩
  · have hs_eq : sanitizeArithDAG C = ⟨[.const 0], 0⟩ := by unfold sanitizeArithDAG; simp [hout]
    rw [hs_eq]
    refine ⟨⟨rfl, by simp⟩, (by change 1 ≤ C.gates.length + 1; omega),
      (by simp [ArithDAG.degree, ArithDAG.degWires, ArithGate.degStep]), fun {R} _ φ x => ?_⟩
    have hnone : (ArithDAG.evalWires φ x C.gates).getD C.output 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ArithDAG.evalWires_length]; omega)]; rfl
    simpa [ArithDAG.evalRing, ArithDAG.evalWires, ArithGate.evalStep] using hnone.symm

/-- Shift wire indices of an `ArithGate` upward by `off`. -/
def shiftArithGate {F : Type} {n : Nat} (off : Nat) : ArithGate F n → ArithGate F n
  | .const c => .const c | .var i => .var i
  | .add u v => .add (u + off) (v + off) | .mul u v => .mul (u + off) (v + off)

/-- Combine two multiplicatively disjoint `ArithDAG`s into a single disjoint `ArithDAG`
computing their sum. -/
def appendSumDAG {F : Type} {n : Nat} (acc cur : ArithDAG F n) : ArithDAG F n :=
  let off := acc.gates.length
  ⟨acc.gates ++ cur.gates.map (shiftArithGate off) ++ [.add acc.output (off + cur.output)], off + cur.gates.length⟩

/-- Sum a list of multiplicatively disjoint `ArithDAG`s into a single multiplicatively disjoint
`ArithDAG` of size at most `(ds.map ArithDAG.size).sum + ds.length + 1`. -/
def sumDisjointArithDAGs {F : Type} [Zero F] {n : Nat} : List (ArithDAG F n) → ArithDAG F n
  | [] => ⟨[.const 0], 0⟩ | [d] => d | d :: ds => appendSumDAG d (sumDisjointArithDAGs ds)

private theorem arithGatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs₁ gs₂ : List (ArithGate F n)),
      ArithDAG.gatesValidFrom idx (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom idx gs₁ && ArithDAG.gatesValidFrom (idx + gs₁.length) gs₂)
  | _, [], _ => by simp [ArithDAG.gatesValidFrom]
  | idx, _ :: gs₁, gs₂ => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom, Bool.and_assoc, List.length_cons]
      congr 1; simpa [Nat.add_assoc, Nat.add_comm 1 gs₁.length] using arithGatesValidFrom_append (idx + 1) gs₁ gs₂

private theorem shiftArithGate_valid {F : Type} {n : Nat} (off bound : Nat) (g : ArithGate F n) :
    (shiftArithGate off g).valid (off + bound) = g.valid bound := by
  cases g with
  | const _ | var _ => rfl
  | add u v | mul u v => simp [shiftArithGate, ArithGate.valid, Nat.add_comm off bound]

private theorem gatesValidFrom_map_shift {F : Type} {n : Nat} (off : Nat) :
    ∀ (idx : Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom (off + idx) (gs.map (shiftArithGate off)) = ArithDAG.gatesValidFrom idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      simp only [List.map_cons, ArithDAG.gatesValidFrom, shiftArithGate_valid]
      rw [← gatesValidFrom_map_shift off (idx + 1) gs, Nat.add_assoc]

private theorem appendSumDAG_spec {F : Type} [CommRing F] {n : Nat} (d₁ d₂ : ArithDAG F n)
    (hd₁ : dagIsMultDisjoint d₁ = true) (hd₂ : dagIsMultDisjoint d₂ = true) :
    dagIsMultDisjoint (appendSumDAG d₁ d₂) = true ∧ (appendSumDAG d₁ d₂).size = d₁.size + d₂.size + 1 ∧
    (appendSumDAG d₁ d₂).toMvPoly = d₁.toMvPoly + d₂.toMvPoly := by
  obtain ⟨⟨hv1, ho1⟩, hmd1⟩ := (isMultDisjoint_iff d₁).mp hd₁
  obtain ⟨⟨hv2, ho2⟩, hmd2⟩ := (isMultDisjoint_iff d₂).mp hd₂
  let off := d₁.gates.length; let sh := d₂.gates.map (shiftArithGate off)
  let top : ArithGate F n := .add d₁.output (off + d₂.output); let total := (d₁.gates ++ sh) ++ [top]
  have hsh_len : sh.length = d₂.gates.length := List.length_map _
  have hpref_val : ArithDAG.gatesValidFrom 0 (d₁.gates ++ sh) = true := by
    rw [arithGatesValidFrom_append, Nat.zero_add]
    have hshv := gatesValidFrom_map_shift off 0 d₂.gates
    rw [Nat.add_zero] at hshv
    exact (Bool.and_eq_true _ _).mpr ⟨hv1, hshv.trans hv2⟩
  have htop_val : top.valid (d₁.gates ++ sh).length = true := by
    rw [List.length_append, hsh_len]
    simp only [top, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have hall_val : ArithDAG.gatesValidFrom 0 total = true := by
    rw [arithGatesValidFrom_snoc, Nat.zero_add]; exact (Bool.and_eq_true _ _).mpr ⟨hpref_val, htop_val⟩
  have hsum_eq : appendSumDAG d₁ d₂ = ⟨total, off + d₂.gates.length⟩ := rfl
  have hsum_len : total.length = off + d₂.gates.length + 1 := by
    rw [List.length_append, List.length_singleton, List.length_append, hsh_len]
  have hget_sh : ∀ {j} (hj : j < d₂.gates.length) (hlt : off + j < total.length),
      total[off + j]'hlt = shiftArithGate off (d₂.gates[j]'hj) := fun hj hlt =>
    getElem_eq_of_getElem?_eq_some hlt (by
      rw [List.getElem?_append_left (by rw [List.length_append, hsh_len]; omega),
        List.getElem?_append_right (Nat.le_add_right _ _)]
      rw [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl)
  have hreach_shift : ∀ j, j < d₂.gates.length →
      reachGates ⟨total, 0⟩ (off + j) = (reachGates d₂ j).image (· + off) := by
    intro j; induction j using Nat.strong_induction_on with | h j ih =>
      intro hj; have hlt_all : off + j < total.length := by rw [hsum_len]; omega
      rw [reachGates_eq_of_lt ⟨total, 0⟩ hall_val hlt_all, reachGates_eq_of_lt d₂ hv2 hj]
      rw [hget_sh hj hlt_all]
      have hgv2 := gatesValidFrom_getElem d₂.gates 0 j hj hv2
      cases hg2 : d₂.gates[j]'hj with
      | const _ | var _ => simp [shiftArithGate, Nat.add_comm]
      | add u v | mul u v =>
          simp only [ArithGate.valid, hg2, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv2
          have ihu := ih u hgv2.1 (Nat.lt_trans hgv2.1 hj); have ihv := ih v hgv2.2 (Nat.lt_trans hgv2.2 hj)
          simp only [shiftArithGate, Nat.add_comm u off, Nat.add_comm v off] at ihu ihv ⊢
          rw [ihu, ihv, Finset.image_insert, Finset.image_union, Nat.add_comm j off]
  have heval_shift : ∀ j, j < d₂.gates.length →
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X total).getD (off + j) 0 =
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X d₂.gates).getD j 0 := by
    intro j; induction j using Nat.strong_induction_on with | h j ih =>
      intro hj; have hlt_all : off + j < total.length := by rw [hsum_len]; omega
      rw [evalWires_getElem_step ⟨total, 0⟩ MvPolynomial.C MvPolynomial.X hlt_all,
        evalWires_getElem_step d₂ MvPolynomial.C MvPolynomial.X hj, hget_sh hj hlt_all]
      have hgv2 := gatesValidFrom_getElem d₂.gates 0 j hj hv2
      cases hg2 : d₂.gates[j]'hj with
      | const _ | var _ => rfl
      | add u v | mul u v =>
          simp only [ArithGate.valid, hg2, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv2
          simp only [shiftArithGate, ArithGate.evalStep]
          rw [evalWires_take_getD ⟨total, 0⟩ MvPolynomial.C MvPolynomial.X hlt_all (by omega),
            evalWires_take_getD ⟨total, 0⟩ MvPolynomial.C MvPolynomial.X hlt_all (by omega),
            evalWires_take_getD d₂ MvPolynomial.C MvPolynomial.X hj hgv2.1,
            evalWires_take_getD d₂ MvPolynomial.C MvPolynomial.X hj hgv2.2,
            Nat.add_comm u off, Nat.add_comm v off, ih u hgv2.1 (Nat.lt_trans hgv2.1 hj),
            ih v hgv2.2 (Nat.lt_trans hgv2.2 hj)]
  refine ⟨?_, (by rw [hsum_eq]; dsimp only [ArithDAG.size]; rw [hsum_len]), ?_⟩
  · rw [hsum_eq, isMultDisjoint_iff]
    refine ⟨⟨hall_val, (by dsimp only; rw [hsum_len]; omega)⟩,
      fun k hk u v hmul => ?_⟩
    have hk_len : k < off + d₂.gates.length + 1 := hsum_len ▸ hk
    by_cases hk1 : k < off
    · have hk1' : k < d₁.gates.length := hk1
      have hget : total[k]'hk = d₁.gates[k]'hk1' := getElem_eq_of_getElem?_eq_some hk (by
        rw [List.getElem?_append_left (by rw [List.length_append, hsh_len]; omega),
          List.getElem?_append_left hk1', List.getElem?_eq_getElem hk1'])
      rw [hget] at hmul; have hgv1 := gatesValidFrom_getElem d₁.gates 0 k hk1' hv1
      simp only [ArithGate.valid, hmul, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv1
      have hru : reachGates ⟨total, off + d₂.gates.length⟩ u = reachGates d₁ u := by
        unfold reachGates; dsimp only [total]; rw [List.append_assoc]
        exact reachTable_getD_append_left d₁.gates _ (Nat.lt_trans hgv1.1 hk1')
      have hrv : reachGates ⟨total, off + d₂.gates.length⟩ v = reachGates d₁ v := by
        unfold reachGates; dsimp only [total]; rw [List.append_assoc]
        exact reachTable_getD_append_left d₁.gates _ (Nat.lt_trans hgv1.2 hk1')
      rw [hru, hrv]; exact hmd1 k hk1' u v hmul
    · by_cases hk2 : k < off + d₂.gates.length
      · have hj : k - off < d₂.gates.length := by omega
        have hget : total[k]'hk = shiftArithGate off (d₂.gates[k - off]'hj) :=
          getElem_eq_of_getElem?_eq_some hk (by
            rw [List.getElem?_append_left (by rw [List.length_append, hsh_len]; omega),
              List.getElem?_append_right (Nat.le_of_not_lt hk1)]
            simp [sh, off, List.getElem?_eq_getElem hj])
        rw [hget] at hmul
        cases hg2 : d₂.gates[k - off]'hj with
        | const _ | var _ | add _ _ => simp [hg2, shiftArithGate] at hmul
        | mul a b =>
            simp only [hg2, shiftArithGate, ArithGate.mul.injEq] at hmul; rcases hmul with ⟨rfl, rfl⟩
            have hgv2 := gatesValidFrom_getElem d₂.gates 0 (k - off) hj hv2
            simp only [ArithGate.valid, hg2, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv2
            have hru : reachGates ⟨total, off + d₂.gates.length⟩ (a + off) = (reachGates d₂ a).image (· + off) := by
              rw [reachGates_output_irrel total _ 0, Nat.add_comm]
              exact hreach_shift a (Nat.lt_trans hgv2.1 hj)
            have hrv : reachGates ⟨total, off + d₂.gates.length⟩ (b + off) = (reachGates d₂ b).image (· + off) := by
              rw [reachGates_output_irrel total _ 0, Nat.add_comm]
              exact hreach_shift b (Nat.lt_trans hgv2.2 hj)
            rw [hru, hrv, Finset.disjoint_left]
            intro z hz1 hz2
            rw [Finset.mem_image] at hz1 hz2
            rcases hz1 with ⟨x₁, hx₁, rfl⟩; rcases hz2 with ⟨x₂, hx₂, heq⟩
            exact Finset.disjoint_left.mp (hmd2 (k - off) hj a b hg2) hx₁ ((Nat.add_right_cancel heq) ▸ hx₂)
      · have hkeq : k = off + d₂.gates.length := by omega
        have hget : total[k]'hk = top := getElem_eq_of_getElem?_eq_some hk (by
          rw [List.getElem?_append_right (by rw [List.length_append, hsh_len]; omega),
            hkeq, List.length_append, hsh_len, Nat.sub_self]; rfl)
        rw [hget] at hmul; dsimp only [top] at hmul; cases hmul
  · rw [hsum_eq]; dsimp only [ArithDAG.toMvPoly, ArithDAG.evalRing]
    have hlt_top : off + d₂.gates.length < total.length := by rw [hsum_len]; omega
    have hget : total[off + d₂.gates.length]'hlt_top = top := getElem_eq_of_getElem?_eq_some hlt_top (by
      rw [List.getElem?_append_right (by rw [List.length_append, hsh_len]),
        List.length_append, hsh_len, Nat.sub_self]; rfl)
    rw [evalWires_getElem_step ⟨total, off + d₂.gates.length⟩ MvPolynomial.C MvPolynomial.X hlt_top, hget]
    simp only [top, ArithGate.evalStep]
    rw [evalWires_take_getD ⟨total, 0⟩ MvPolynomial.C MvPolynomial.X hlt_top (by omega),
      evalWires_take_getD ⟨total, 0⟩ MvPolynomial.C MvPolynomial.X hlt_top (by omega), heval_shift d₂.output ho2]
    dsimp only [ArithDAG.toMvPoly, ArithDAG.evalRing, total]
    rw [List.append_assoc, evalWires_getD_append_left _ _ d₁.gates _ ho1]

private theorem sumDisjointArithDAGs_spec {F : Type} [CommRing F] {n : Nat} :
    ∀ (ds : List (ArithDAG F n)),
      (∀ d ∈ ds, dagIsMultDisjoint d = true) →
      dagIsMultDisjoint (sumDisjointArithDAGs ds) = true ∧
      (sumDisjointArithDAGs ds).size ≤ (ds.map ArithDAG.size).sum + ds.length + 1 ∧
      (sumDisjointArithDAGs ds).toMvPoly = (ds.map ArithDAG.toMvPoly).sum
  | [], _ => by
      refine ⟨?_, (by simp [sumDisjointArithDAGs, ArithDAG.size]),
        (by simp [sumDisjointArithDAGs, ArithDAG.toMvPoly, ArithDAG.evalRing, ArithDAG.evalWires, ArithGate.evalStep])⟩
      rw [isMultDisjoint_iff]; refine ⟨⟨rfl, by simp [sumDisjointArithDAGs]⟩, fun k hk _ _ hmul => by
        have hk0 : k = 0 := by simpa [sumDisjointArithDAGs] using hk
        subst hk0; cases hmul⟩
  | [d], hd => ⟨hd d List.mem_cons_self, by simp [sumDisjointArithDAGs]; omega, by simp [sumDisjointArithDAGs]⟩
  | d :: e :: ds, hd => by
      have htail := sumDisjointArithDAGs_spec (e :: ds) fun x hx => hd x (List.mem_cons_of_mem _ hx)
      have happ := appendSumDAG_spec d (sumDisjointArithDAGs (e :: ds)) (hd d List.mem_cons_self) htail.1
      dsimp only [sumDisjointArithDAGs] at htail happ ⊢
      refine ⟨happ.1, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.length_cons] at htail ⊢; omega
      · simp only [List.map_cons, List.sum_cons] at htail ⊢; rw [happ.2.2, htail.2.2]

private theorem list_range_sum_map_le {f : Nat → Nat} {B : Nat} (m : Nat)
    (hf : ∀ k < m, f k ≤ B) : ((List.range m).map f).sum ≤ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Nat.succ_mul]
      have h1 := ih fun k hk => hf k (Nat.lt_succ_of_lt hk); have h2 := hf m (Nat.lt_succ_self m); omega

private theorem list_map_range_sum_finset {M : Type} [AddCommMonoid M] (f : Nat → M) :
    ∀ m : Nat, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, list_map_range_sum_finset f m]

private theorem arithDAG_evalRing_of_toMvPoly_eq {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} {n : Nat} (D : ArithDAG R (P.numVars n))
    (htomv : D.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X) :
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
      D.evalRing ι x = P.evalHom ι n x := by
  intro S _ ι x
  have h1 := D.map_evalRing (MvPolynomial.eval₂Hom ι x) MvPolynomial.C MvPolynomial.X
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by ext r; simp
  have hx : ⇑(MvPolynomial.eval₂Hom ι x) ∘ MvPolynomial.X = x := by funext v; simp
  have hx' : (fun v => MvPolynomial.eval₂Hom ι x (MvPolynomial.X v)) = x := by funext v; simp
  have hD : (MvPolynomial.eval₂Hom ι x) D.toMvPoly = D.evalRing ι x := by
    dsimp only [ArithDAG.toMvPoly]; rw [h1, hc, hx]
  have h2 := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
  rw [hc, hx'] at h2; rw [← hD, htomv, ← h2]

/-- **`VP ⊆ VP_{md}` (`inVP_subset_inVPmd`):**
Every polynomial family in Valiant's class `InVP R` is computed by polynomial-size
multiplicatively disjoint circuits (`InVPmd R`), proved constructively via
`algCircuitToArithDAG`, `sanitizeArithDAG`, `strassen_homogenization`, `homogToMultDisjoint`,
and `sumDisjointArithDAGs`. -/
theorem inVP_subset_inVPmd {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : PNP.IdealProofSystem.InVP R P) : InVPmd R P := by
  obtain ⟨hv, C, cs, ks, cd, kd, hsz, hdeg, hcomp⟩ := h
  let A : (n : Nat) → ArithDAG R (P.numVars n) := fun n => sanitizeArithDAG (algCircuitToArithDAG (C n))
  let Ddeg : Nat → Nat := fun n => cd * (n + 2) ^ kd
  let mkPart : (n : Nat) → Nat → ArithDAG R (P.numVars n) := fun n k =>
    homogToMultDisjoint (strassenHomogenizeAt (A n) (Ddeg n) k)
  let M : (n : Nat) → ArithDAG R (P.numVars n) := fun n =>
    sumDisjointArithDAGs ((List.range (Ddeg n + 1)).map (mkPart n))
  have hM_spec : ∀ n, dagIsMultDisjoint (M n) = true ∧
      (M n).size ≤ 4 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) + 1 ∧
      (M n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := by
    intro n
    have hA_alg := algCircuitToArithDAG_spec (C n)
    have hA_san := sanitizeArithDAG_spec (algCircuitToArithDAG (C n))
    have hA_wf : (A n).WellFormed := hA_san.1
    have hA_sz : (A n).size ≤ cs * (n + 2) ^ ks + 1 := by
      have hsz_n := hsz n
      change (C n).gates.length + 1 ≤ cs * (n + 2) ^ ks at hsz_n
      have h1 := hA_alg.2.1; change (algCircuitToArithDAG (C n)).size = (C n).gates.length at h1
      have h2 := hA_san.2.1; change (A n).size ≤ (algCircuitToArithDAG (C n)).size + 1 at h2
      omega
    have hA_deg : (A n).degree ≤ Ddeg n := by
      have hd_n := hdeg n; rw [← hA_alg.2.2.1] at hd_n; exact hA_san.2.2.1.trans hd_n
    have hA_mv : (A n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := by
      dsimp only [ArithDAG.toMvPoly]
      rw [hA_san.2.2.2 MvPolynomial.C MvPolynomial.X, hA_alg.2.2.2.1 MvPolynomial.C MvPolynomial.X]
      exact (hcomp n) MvPolynomial.C MvPolynomial.X
    have htot : (A n).toMvPoly.totalDegree ≤ Ddeg n := (A n).totalDegree_toMvPoly_le.trans hA_deg
    have hstr := (strassen_homogenization (A n) hA_wf (Ddeg n)).1
    have hparts_md : ∀ d ∈ (List.range (Ddeg n + 1)).map (mkPart n), dagIsMultDisjoint d = true := by
      intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨k, hk, rfl⟩
      exact (homogToMultDisjoint_spec _ (hstr k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))).1).1
    have hsum := sumDisjointArithDAGs_spec ((List.range (Ddeg n + 1)).map (mkPart n)) hparts_md
    refine ⟨hsum.1, ?_, ?_⟩
    · have hpow_ks : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      have hpow_kd : 1 ≤ (n + 2) ^ kd := Nat.one_le_pow _ _ (by omega)
      have hAsz_p : (A n).size ≤ (cs + 1) * (n + 2) ^ ks := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hD1 : Ddeg n + 1 ≤ (cd + 1) * (n + 2) ^ kd := by dsimp only [Ddeg]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hitem : ∀ k < Ddeg n + 1,
          (mkPart n k).size ≤ 3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd) := by
        intro k hk
        have hst_k := hstr k (Nat.lt_succ_iff.mp hk)
        have hmd_k := homogToMultDisjoint_spec (strassenHomogenizeAt (A n) (Ddeg n) k) hst_k.1
        have hst_deg : (strassenHomogenizeAt (A n) (Ddeg n) k).degree ≤ Ddeg n := by
          rw [hst_k.2.2.1]; exact Nat.lt_succ_iff.mp hk
        have h1p : 1 ≤ (n + 2) ^ (ks + 2 * kd) := Nat.one_le_pow _ _ (by omega)
        have hcd2 : 1 ≤ (cd + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hprod1 : (A n).size * (Ddeg n + 1) ^ 2 + 1 ≤
            (cs + 2) * (cd + 1) ^ 2 * (n + 2) ^ (ks + 2 * kd) := calc
          (A n).size * (Ddeg n + 1) ^ 2 + 1
              ≤ ((cs + 1) * (n + 2) ^ ks) * ((cd + 1) * (n + 2) ^ kd) ^ 2 + (n + 2) ^ (ks + 2 * kd) :=
            Nat.add_le_add (Nat.mul_le_mul hAsz_p (Nat.pow_le_pow_left hD1 2)) h1p
          _ = ((cs + 1) * (cd + 1) ^ 2 + 1) * (n + 2) ^ (ks + 2 * kd) := by rw [mul_pow, ← pow_mul, pow_add]; ring
          _ ≤ (cs + 2) * (cd + 1) ^ 2 * (n + 2) ^ (ks + 2 * kd) := by gcongr; nlinarith
        have hprod2 : 2 * (strassenHomogenizeAt (A n) (Ddeg n) k).size *
            ((strassenHomogenizeAt (A n) (Ddeg n) k).degree + 1) + 1 ≤
            3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd) := calc
          2 * (strassenHomogenizeAt (A n) (Ddeg n) k).size *
              ((strassenHomogenizeAt (A n) (Ddeg n) k).degree + 1) + 1
              ≤ 2 * ((cs + 2) * (cd + 1) ^ 2 * (n + 2) ^ (ks + 2 * kd)) * ((cd + 1) * (n + 2) ^ kd) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul
              ((Nat.mul_le_mul_left 2 hst_k.2.1).trans (Nat.mul_le_mul_left 2 hprod1)) (by omega)) 1
          _ = 2 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd) + 1 := by
            rw [pow_add (n + 2) ks (3 * kd), pow_add (n + 2) ks (2 * kd)]; ring
          _ ≤ 3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd) := by
            have hB : 1 ≤ (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd) :=
              Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega)))
                (Nat.one_le_pow _ _ (by omega))
            nlinarith
        exact hmd_k.2.1.trans hprod2
      have hmap_sum := list_range_sum_map_le (Ddeg n + 1) hitem
      have hlen_map : ((List.range (Ddeg n + 1)).map (mkPart n)).length = Ddeg n + 1 := by simp
      have hmap_sz : (((List.range (Ddeg n + 1)).map (mkPart n)).map ArithDAG.size).sum =
          ((List.range (Ddeg n + 1)).map fun k => (mkPart n k).size).sum := by
        rw [List.map_map]; rfl
      rw [hmap_sz] at hsum
      have hmul_b : (Ddeg n + 1) * (3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd)) ≤
          3 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) := calc
        (Ddeg n + 1) * (3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd))
            ≤ ((cd + 1) * (n + 2) ^ kd) * (3 * (cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd)) :=
          Nat.mul_le_mul_right _ hD1
        _ = 3 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) := by
          rw [pow_add (n + 2) ks (4 * kd), pow_add (n + 2) ks (3 * kd)]; ring
      have hlin_b : Ddeg n + 1 ≤ (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) := calc
        Ddeg n + 1 ≤ (cd + 1) * (n + 2) ^ kd := hD1
        _ ≤ ((cs + 2) * (cd + 1) ^ 3 * (n + 2) ^ (ks + 3 * kd)) * ((cd + 1) * (n + 2) ^ kd) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (Nat.one_le_pow _ _ (by omega)))
        _ = (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) := by
          rw [pow_add (n + 2) ks (4 * kd), pow_add (n + 2) ks (3 * kd)]; ring
      have hsz_fin := hsum.2.1; change (M n).size ≤ _ at hsz_fin; rw [hlen_map] at hsz_fin
      let B4 := (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd)
      have hB4_eq : 4 * B4 + 1 = 4 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) + 1 := by
        dsimp only [B4]; ring
      have h3_eq : 3 * B4 = 3 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) := by
        dsimp only [B4]; ring
      rw [← h3_eq] at hmul_b
      have hsum_b : ((List.range (Ddeg n + 1)).map fun k => (mkPart n k).size).sum ≤ 3 * B4 :=
        hmap_sum.trans hmul_b
      change Ddeg n + 1 ≤ B4 at hlin_b
      rw [← hB4_eq]
      omega
    · have hpol := hsum.2.2; simp only [List.map_map] at hpol
      have hcongr : (List.range (Ddeg n + 1)).map (ArithDAG.toMvPoly ∘ mkPart n) =
          (List.range (Ddeg n + 1)).map fun k => MvPolynomial.homogeneousComponent k (A n).toMvPoly := by
        refine List.map_congr_left fun k hk => ?_
        have hst_k := hstr k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))
        exact (homogToMultDisjoint_spec _ hst_k.1).2.2.trans hst_k.2.2.2
      rw [hpol, hcongr, list_map_range_sum_finset]
      have hsub : Finset.range ((A n).toMvPoly.totalDegree + 1) ⊆ Finset.range (Ddeg n + 1) :=
        fun y hy => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.succ_le_succ htot))
      have hcomp_sum : ∑ i ∈ Finset.range (Ddeg n + 1), MvPolynomial.homogeneousComponent i (A n).toMvPoly =
          (A n).toMvPoly := calc
        ∑ i ∈ Finset.range (Ddeg n + 1), MvPolynomial.homogeneousComponent i (A n).toMvPoly
            = ∑ i ∈ Finset.range ((A n).toMvPoly.totalDegree + 1),
                MvPolynomial.homogeneousComponent i (A n).toMvPoly := by
              symm; refine Finset.sum_subset hsub fun i _ hni => MvPolynomial.homogeneousComponent_eq_zero i _ (by
                by_contra hc; exact hni (Finset.mem_range.mpr (by omega)))
        _ = (A n).toMvPoly := MvPolynomial.sum_homogeneousComponent _
      rw [hcomp_sum, hA_mv]
  refine ⟨hv, M, 4 * (cs + 2) * (cd + 1) ^ 4 + 1, ks + 4 * kd, fun n => (hM_spec n).1, ?_,
    fun {S} _ ι n x => arithDAG_evalRing_of_toMvPoly_eq (M n) (hM_spec n).2.2 ι x⟩
  intro n
  have hpow : 1 ≤ (n + 2) ^ (ks + 4 * kd) := Nat.one_le_pow _ _ (by omega)
  calc (M n).size ≤ 4 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) + 1 := (hM_spec n).2.1
    _ ≤ 4 * (cs + 2) * (cd + 1) ^ 4 * (n + 2) ^ (ks + 4 * kd) + (n + 2) ^ (ks + 4 * kd) := by omega
    _ = (4 * (cs + 2) * (cd + 1) ^ 4 + 1) * (n + 2) ^ (ks + 4 * kd) := by ring

/-- **Malod–Portier Equivalence `VP_{md} = VP` (`inVPmd_iff_inVP`):** -/
theorem inVPmd_iff_inVP (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) :
    InVPmd R P ↔ PNP.IdealProofSystem.InVP R P :=
  ⟨inVPmd_subset_inVP, inVP_subset_inVPmd⟩

/-- **`VSBR` Depth-Reduction Bridge for `VP_{md}` (`vpmd_log_depth_reduction`):**
Every homogeneous multiplicatively disjoint circuit `C : ArithDAG R n` of size `s` and formal
degree `d = deg(C.toMvPoly)` satisfies `d ≤ s` automatically and compiles via Strassen
homogenization + `VSBR` to an equivalent binary `ArithDAG R n` of multiplicative depth
`≤ 3 * ceilLog2 d + 1` and binary depth `O(log d · log(s · d))`. -/
theorem vpmd_log_depth_reduction {R : Type} [CommRing R] {n : Nat}
    (C : ArithDAG R n) (hmd : dagIsMultDisjoint C = true) (d : Nat)
    (hhom : C.toMvPoly.IsHomogeneous d) :
    let H := strassenHomogenizeAt C d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    D.WellFormed ∧
    C.degree ≤ C.size ∧
    D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
    H.size ≤ C.size * (d + 1) ^ 2 + 1 ∧
    arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
    arithDAGBinaryDepth D ≤
      (3 + ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2)) * ceilLog2 d +
        ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2) + 1 ∧
    D.toMvPoly = C.toMvPoly := by
  obtain ⟨hWF, _⟩ := (isMultDisjoint_iff C).mp hmd
  obtain ⟨hD_wf, hD_sz, hH_sz, hD_md, hD_bd, hD_pol⟩ :=
    vsbr_general_circuit_log_depth_reduction C hWF d hhom
  exact ⟨hD_wf, dagDegree_le_size_of_isMultDisjoint C hmd, hD_sz, hH_sz, hD_md, hD_bd, hD_pol⟩


end PNP.MultDisjointCircuitEquivCore
