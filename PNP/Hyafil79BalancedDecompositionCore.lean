/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hyafil79ArithCircuitDegreeCore

/-!
# Hyafil (1979) Multiplicative-Degree-Halving Frontier Decomposition and Balanced Compilation

This module formalizes the core algebraic decomposition and recursive balanced compilation of
Laurent Hyafil (*SIAM J. Comput.* 8(2):120–123, 1979; *STOC '78*, pp. 193–195):

1. **Zero/One Wire Normalization (`Section 1`):**
   - Prepends `[const 0, const 1]` (`prependZeroOne`) to any straight-line `ArithCircuit R n` of
     size `S`, shifting all gate references by `+2` while preserving well-formedness, formal
     syntactic degree, and exact `MvPolynomial` semantics.
2. **Frontier Decomposition and Coefficient Subcircuits (`Section 2`):**
   - For any threshold `k ≥ 1`, partitions the degree-halving cut into low-degree gates
     `lowDegList gates k` (`L_k = { g | fdeg(g) ≤ k }`) and frontier multiplication gates
     `frontierMulList gates k` (`S_k = { g = u * w | fdeg(g) > k, fdeg(u) ≤ k, fdeg(w) ≤ k }`).
   - Constructs an explicit same-size coefficient gate list `coeffGates gates k g` (of exact
     length `S`, preserving `HasZeroOne` and `arithGatesValid 0`) for every cut gate `g`.
   - Proves that for every gate `v` with `k < fdeg(v) ≤ 2 * k + 1`:
     * every coefficient subcircuit has formal syntactic degree `≤ fdeg(v) - (k + 1)`
       (`wireDeg_coeffGates_le`);
     * `wirePoly gates v` decomposes unconditionally over every commutative ring `[CommRing R]`
       as an exact linear combination over `cutGateList gates k` (`wirePoly_eq_cutGate_decomp`),
       equivalently split into the frontier-gate sum plus the low-degree remainder combination
       (`wirePoly_eq_frontier_plus_lowDeg`).
3. **Recursive Parallel Formula & Circuit Compilation (`Section 3`):**
   - Constructs `hyafilRec` at dyadic thresholds `k = 2 ^ (r + 1) - 1`, halving the formal degree
     bound from `< 2 ^ (r + 2)` to `< 2 ^ (r + 1)` at each recursion level down to `linearBalanceFormula`
     at `r = 0`.
   - Proves exact depth and size recurrences `hyafilDepthBound S (r + 1) = hyafilDepthBound S r +
     ceilLog2 (S + 1) + 2` and `hyafilSizeBound S (r + 1) = 4 * (S + 1) * hyafilSizeBound S r`,
     closed-form bounds `(r + 1) * (ceilLog2 (S + 1) + 2)` and `(4 * (S + 1)) ^ (r + 1)`, and
     unconditional characteristic-free semantic equivalence `hyafilBalanceCircuit_spec`.
-/

namespace PNP.Hyafil79

open scoped BigOperators

/-! ## Section 1: Zero/One Wire Normalization (`HasZeroOne` and `prependZeroOne`) -/

/-- Normalization invariant asserting that wires `0` and `1` are `const 0` and `const 1`, enabling
zero-overhead coefficient circuits of exact length `gates.length`. -/
def HasZeroOne {R : Type} [Zero R] [One R] {n : Nat} (gates : List (ArithGate R n)) : Prop :=
  gates[0]? = some (.const 0) ∧ gates[1]? = some (.const 1)

/-- `wirePoly` at wire `0` under `HasZeroOne` is `0`. -/
theorem wirePoly_zero_of_hasZeroOne {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) :
    wirePoly gates 0 = 0 := by
  unfold wirePoly
  rw [wireEvalHom, h01.1]
  simp

/-- `wirePoly` at wire `1` under `HasZeroOne` is `1`. -/
theorem wirePoly_one_of_hasZeroOne {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) :
    wirePoly gates 1 = 1 := by
  unfold wirePoly
  rw [wireEvalHom, h01.2]
  simp

/-- `wireDeg` at wire `0` under `HasZeroOne` is `0`. -/
theorem wireDeg_zero_of_hasZeroOne {R : Type} [Zero R] [One R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) :
    wireDeg gates 0 = 0 := by
  rw [wireDeg, h01.1]

/-- `wireDeg` at wire `1` under `HasZeroOne` is `0`. -/
theorem wireDeg_one_of_hasZeroOne {R : Type} [Zero R] [One R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) :
    wireDeg gates 1 = 0 := by
  rw [wireDeg, h01.2]

/-- Under `HasZeroOne`, any wire of positive formal degree has index `≥ 2`. -/
theorem two_le_of_wireDeg_pos {R : Type} [Zero R] [One R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {v : Nat}
    (hpos : 0 < wireDeg gates v) : 2 ≤ v := by
  by_contra hlt
  have hcases : v = 0 ∨ v = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [wireDeg_zero_of_hasZeroOne h01] at hpos; omega
  · rw [wireDeg_one_of_hasZeroOne h01] at hpos; omega

/-- Prepend `[const 0, const 1]` to a gate list and shift all existing wire references by `+2`. -/
def prependZeroOneGates {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) : List (ArithGate R n) :=
  [.const 0, .const 1] ++ gates.map (ArithGate.shift 2)

/-- `prependZeroOneGates gates` has length `gates.length + 2`. -/
theorem prependZeroOneGates_length {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) :
    (prependZeroOneGates gates).length = gates.length + 2 := by
  simp [prependZeroOneGates]

/-- `prependZeroOneGates gates` satisfies `HasZeroOne`. -/
theorem hasZeroOne_prependZeroOneGates {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) :
    HasZeroOne (prependZeroOneGates gates) := by
  exact ⟨rfl, rfl⟩

/-- Lookup at shifted index `v + 2` inside `prependZeroOneGates gates`. -/
theorem prependZeroOneGates_getElem?_add_two {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (v : Nat) :
    (prependZeroOneGates gates)[v + 2]? = (gates[v]?).map (ArithGate.shift 2) := by
  unfold prependZeroOneGates
  simp [List.getElem?_map]

/-- `prependZeroOneGates` preserves topological gate validity. -/
theorem arithGatesValid_prependZeroOneGates {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (hwf : arithGatesValid 0 gates = true) :
    arithGatesValid 0 (prependZeroOneGates gates) = true := by
  rw [arithGatesValid_iff] at hwf ⊢
  intro i hi
  cases i with
  | zero => rfl
  | succ i1 =>
      cases i1 with
      | zero => rfl
      | succ j =>
          have hj : j < gates.length := by
            simp only [prependZeroOneGates_length] at hi; omega
          have hval : (gates[j]).valid j = true := by simpa using hwf j hj
          have hget : (prependZeroOneGates gates)[j + 2] = (gates[j]).shift 2 := by
            have hq := prependZeroOneGates_getElem?_add_two gates j
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hq
            exact Option.some.inj hq
          rw [Nat.zero_add, hget]
          exact ArithGate.valid_shift hval

/-- `prependZeroOneGates` preserves universal `wireEvalHom` at every shifted wire `v + 2`. -/
theorem wireEvalHom_prependZeroOneGates {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gates : List (ArithGate R n)) :
    ∀ v : Nat, wireEvalHom ι x (prependZeroOneGates gates) (v + 2) = wireEvalHom ι x gates v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      conv_lhs => rw [wireEvalHom]
      conv_rhs => rw [wireEvalHom]
      rw [prependZeroOneGates_getElem?_add_two]
      cases hg : gates[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const c => rfl
          | var i => rfl
          | neg u =>
              dsimp only [Option.map, ArithGate.shift]
              by_cases hu : u < v
              · have hu2 : u + 2 < v + 2 := by omega
                simp only [hu, hu2, ↓reduceDIte]
                rw [ih u hu]
              · have hu2 : ¬ (u + 2 < v + 2) := by omega
                simp [hu, hu2]
          | add u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]
          | sub u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]
          | mul u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]

/-- `prependZeroOneGates` preserves `wirePoly` at every shifted wire `v + 2`. -/
theorem wirePoly_prependZeroOneGates {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (v : Nat) :
    wirePoly (prependZeroOneGates gates) (v + 2) = wirePoly gates v :=
  wireEvalHom_prependZeroOneGates MvPolynomial.C MvPolynomial.X gates v

/-- `prependZeroOneGates` preserves formal syntactic degree `wireDeg` at every shifted wire `v + 2`. -/
theorem wireDeg_prependZeroOneGates {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) :
    ∀ v : Nat, wireDeg (prependZeroOneGates gates) (v + 2) = wireDeg gates v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      conv_lhs => rw [wireDeg]
      conv_rhs => rw [wireDeg]
      rw [prependZeroOneGates_getElem?_add_two]
      cases hg : gates[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const _ => rfl
          | var _ => rfl
          | neg u =>
              dsimp only [Option.map, ArithGate.shift]
              by_cases hu : u < v
              · have hu2 : u + 2 < v + 2 := by omega
                simp only [hu, hu2, ↓reduceDIte]
                exact ih u hu
              · have hu2 : ¬ (u + 2 < v + 2) := by omega
                simp [hu, hu2]
          | add u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]
          | sub u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]
          | mul u w =>
              dsimp only [Option.map, ArithGate.shift]
              congr 1
              · by_cases hu : u < v
                · have hu2 : u + 2 < v + 2 := by omega
                  simp only [hu, hu2, ↓reduceDIte]
                  exact ih u hu
                · have hu2 : ¬ (u + 2 < v + 2) := by omega
                  simp [hu, hu2]
              · by_cases hw : w < v
                · have hw2 : w + 2 < v + 2 := by omega
                  simp only [hw, hw2, ↓reduceDIte]
                  exact ih w hw
                · have hw2 : ¬ (w + 2 < v + 2) := by omega
                  simp [hw, hw2]

/-- Normalize an `ArithCircuit R n` by prepending `[const 0, const 1]` and shifting `out` by `+2`. -/
def prependZeroOne {R : Type} [Zero R] [One R] {n : Nat}
    (C : ArithCircuit R n) : ArithCircuit R n :=
  ⟨prependZeroOneGates C.gates, C.out + 2⟩

/-! ## Section 2: Frontier Decomposition and Same-Size Coefficient Subcircuits -/

/-- Decidable frontier-multiplication predicate `g ∈ S_k`: `wireDeg gates g > k` and
`gates[g]? = some (.mul u w)` with `u < g`, `w < g`, `wireDeg gates u ≤ k`, `wireDeg gates w ≤ k`. -/
def isFrontierMul {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k g : Nat) : Bool :=
  decide (k < wireDeg gates g) &&
  match gates[g]? with
  | some (.mul u w) =>
      decide (u < g) && decide (w < g) &&
      decide (wireDeg gates u ≤ k) && decide (wireDeg gates w ≤ k)
  | _ => false

/-- Decidable degree-halving cut predicate `g ∈ L_k ∪ S_k`: either `wireDeg gates g ≤ k` or
`isFrontierMul gates k g = true`. -/
def isCutGate {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k g : Nat) : Bool :=
  decide (wireDeg gates g ≤ k) || isFrontierMul gates k g

/-- Duplicate-free list of low-degree gates `L_k = { g < S | fdeg(g) ≤ k }`. -/
def lowDegList {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k : Nat) : List Nat :=
  (List.range gates.length).filter fun g => decide (wireDeg gates g ≤ k)

/-- Duplicate-free list of frontier multiplication gates `S_k`. -/
def frontierMulList {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k : Nat) : List Nat :=
  (List.range gates.length).filter fun g => isFrontierMul gates k g

/-- Duplicate-free list of all cut gates `L_k ∪ S_k`. -/
def cutGateList {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k : Nat) : List Nat :=
  (List.range gates.length).filter fun g => isCutGate gates k g

/-- `cutGateList gates k` has no duplicate wire indices. -/
theorem cutGateList_nodup {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k : Nat) :
    (cutGateList gates k).Nodup :=
  List.nodup_range.filter _

/-- `cutGateList gates k` has length at most `gates.length`. -/
theorem cutGateList_length_le {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k : Nat) :
    (cutGateList gates k).length ≤ gates.length :=
  (List.length_filter_le _ _).trans (by simp)

/-- Membership characterization for `cutGateList`. -/
theorem mem_cutGateList_iff {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k g : Nat) :
    g ∈ cutGateList gates k ↔ g < gates.length ∧ isCutGate gates k g = true := by
  simp [cutGateList, List.mem_filter, List.mem_range]

/-- Wire redirection inside `coeffGates`: low-degree wires map to `1` (if `u = g`) or `0`
(otherwise), while high-degree wires stay at `u` (which computes the coefficient of `g` at `u`). -/
def coeffRef {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k g u : Nat) : Nat :=
  if wireDeg gates u ≤ k then (if u == g then 1 else 0) else u

/-- Bounds-checked wire redirection for gate `x`: out-of-range inputs redirect safely to wire `0`. -/
def coeffRefChecked {R : Type} {n : Nat} (gates : List (ArithGate R n)) (k g x u : Nat) : Nat :=
  if u < x then coeffRef gates k g u else 0

/-- Single gate of the coefficient subcircuit `coeffGates gates k g` at wire index `x`.
Low-degree wires (`fdeg(x) ≤ k`) copy `gates[x]` verbatim so `P_w` stays available; high-degree
wires (`fdeg(x) > k`) compute the exact linear-combination coefficient `C_{x, g}`. -/
def coeffGateAt {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (k g x : Nat) : ArithGate R n :=
  match gates[x]? with
  | none => .const 0
  | some gt =>
      if wireDeg gates x ≤ k then gt
      else
        match gt with
        | .const _ => .const 0
        | .var _ => .const 0
        | .neg u => if u < x then .neg (coeffRef gates k g u) else .const 0
        | .add u w => .add (coeffRefChecked gates k g x u) (coeffRefChecked gates k g x w)
        | .sub u w => .sub (coeffRefChecked gates k g x u) (coeffRefChecked gates k g x w)
        | .mul u w =>
            if u < x ∧ w < x then
              if wireDeg gates u ≤ k ∧ wireDeg gates w ≤ k then
                if x == g then .const 1 else .const 0
              else if (k < wireDeg gates u ∧ wireDeg gates w ≤ k) ∨
                      (wireDeg gates u ≤ k ∧ k < wireDeg gates w) then
                .mul u w
              else
                .const 0
            else
              .const 0

/-- Same-size coefficient gate list `coeffGates gates k g` of exact length `gates.length`. -/
def coeffGates {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (k g : Nat) : List (ArithGate R n) :=
  (List.range gates.length).map (coeffGateAt gates k g)

/-- `coeffGates gates k g` has the exact same length as `gates`. -/
theorem coeffGates_length {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (k g : Nat) :
    (coeffGates gates k g).length = gates.length := by
  simp [coeffGates]

/-- Lookup inside `coeffGates gates k g` at any index `x < gates.length`. -/
theorem coeffGates_getElem?_of_lt {R : Type} [Zero R] [One R] {n : Nat}
    (gates : List (ArithGate R n)) (k g : Nat) {x : Nat} (hx : x < gates.length) :
    (coeffGates gates k g)[x]? = some (coeffGateAt gates k g x) := by
  unfold coeffGates
  rw [List.getElem?_map, List.getElem?_range hx]
  rfl

/-- `coeffGates gates k g` preserves `HasZeroOne` whenever `1 ≤ k`. -/
theorem hasZeroOne_coeffGates {R : Type} [Zero R] [One R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (_hk : 1 ≤ k) (g : Nat) :
    HasZeroOne (coeffGates gates k g) := by
  have hlen2 : 2 ≤ gates.length := by
    have h1 : gates[1]? ≠ none := by rw [h01.2]; simp
    have hlt : 1 < gates.length := by
      by_contra hge
      have hnone : gates[1]? = none := List.getElem?_eq_none (by omega)
      exact h1 hnone
    omega
  constructor
  · rw [coeffGates_getElem?_of_lt gates k g (by omega)]
    unfold coeffGateAt
    rw [h01.1, wireDeg_zero_of_hasZeroOne h01]
    simp
  · rw [coeffGates_getElem?_of_lt gates k g (by omega)]
    unfold coeffGateAt
    rw [h01.2, wireDeg_one_of_hasZeroOne h01]
    simp

/-- Bounds lemma: if `2 ≤ x`, then `coeffRefChecked gates k g x u < x`. -/
theorem coeffRefChecked_lt {R : Type} {n : Nat} (gates : List (ArithGate R n))
    (k g x u : Nat) (hx2 : 2 ≤ x) :
    coeffRefChecked gates k g x u < x := by
  unfold coeffRefChecked coeffRef
  split_ifs <;> omega

/-- `coeffGates gates k g` preserves `arithGatesValid 0` whenever `HasZeroOne gates` and `1 ≤ k`. -/
theorem arithGatesValid_coeffGates {R : Type} [Zero R] [One R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) (hwf : arithGatesValid 0 gates = true)
    {k : Nat} (hk : 1 ≤ k) (g : Nat) :
    arithGatesValid 0 (coeffGates gates k g) = true := by
  rw [arithGatesValid_iff] at hwf ⊢
  intro x hx
  have hx' : x < gates.length := by rwa [coeffGates_length] at hx
  have hget : (coeffGates gates k g)[x] = coeffGateAt gates k g x := by
    have hq := coeffGates_getElem?_of_lt gates k g hx'
    rw [List.getElem?_eq_getElem hx] at hq
    exact Option.some.inj hq
  rw [Nat.zero_add, hget]
  unfold coeffGateAt
  rw [List.getElem?_eq_getElem hx']
  dsimp only
  by_cases hle : wireDeg gates x ≤ k
  · simp only [hle, ↓reduceIte]
    simpa using hwf x hx'
  · simp only [hle, ↓reduceIte]
    have hx2 : 2 ≤ x := two_le_of_wireDeg_pos h01 (by omega)
    cases hgx : gates[x] with
    | const _ => rfl
    | var _ => rfl
    | neg u =>
        dsimp only
        split_ifs with hu
        · unfold coeffRef
          simp only [ArithGate.valid, decide_eq_true_eq]
          split_ifs <;> omega
        · rfl
    | add u w =>
        dsimp only
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨coeffRefChecked_lt gates k g x u hx2, coeffRefChecked_lt gates k g x w hx2⟩
    | sub u w =>
        dsimp only
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨coeffRefChecked_lt gates k g x u hx2, coeffRefChecked_lt gates k g x w hx2⟩
    | mul u w =>
        dsimp only
        split_ifs with h1 h2 h3 h4
        · rfl
        · rfl
        · simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact h1
        · rfl
        · rfl

/-- On every low-degree wire `x < gates.length` (`wireDeg gates x ≤ k`), `coeffGates gates k g`
preserves both `wireDeg` and `wirePoly` identically. -/
theorem coeffGates_lowDeg_eq {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (k g : Nat) :
    ∀ x : Nat, x < gates.length → wireDeg gates x ≤ k →
      wireDeg (coeffGates gates k g) x = wireDeg gates x ∧
      wirePoly (coeffGates gates k g) x = wirePoly gates x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro hx hdeg
      have hcget : (coeffGates gates k g)[x]? = gates[x]? := by
        rw [coeffGates_getElem?_of_lt gates k g hx]
        unfold coeffGateAt
        rw [List.getElem?_eq_getElem hx]
        simp [hdeg]
      cases hg : gates[x]? with
      | none =>
          rw [List.getElem?_eq_getElem hx] at hg
          cases hg
      | some gt =>
          have hcget' : (coeffGates gates k g)[x]? = some gt := hcget.trans hg
          cases gt with
          | const c =>
              constructor
              · rw [wireDeg, hcget', wireDeg, hg]
              · unfold wirePoly; rw [wireEvalHom, hcget', wireEvalHom, hg]
          | var i =>
              constructor
              · rw [wireDeg, hcget', wireDeg, hg]
              · unfold wirePoly; rw [wireEvalHom, hcget', wireEvalHom, hg]
          | neg u =>
              rw [wireDeg, hg] at hdeg
              dsimp only at hdeg
              constructor
              · conv_lhs => rw [wireDeg, hcget']
                conv_rhs => rw [wireDeg, hg]
                dsimp only
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact (ih u hu (lt_trans hu hx) hdeg).1
                · rfl
              · unfold wirePoly
                conv_lhs => rw [wireEvalHom, hcget']
                conv_rhs => rw [wireEvalHom, hg]
                dsimp only
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact congrArg Neg.neg (ih u hu (lt_trans hu hx) hdeg).2
                · rfl
          | add u w =>
              rw [wireDeg, hg] at hdeg
              dsimp only at hdeg
              constructor
              · conv_lhs => rw [wireDeg, hcget']
                conv_rhs => rw [wireDeg, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).1
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).1
                  · rfl
              · unfold wirePoly
                conv_lhs => rw [wireEvalHom, hcget']
                conv_rhs => rw [wireEvalHom, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).2
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).2
                  · rfl
          | sub u w =>
              rw [wireDeg, hg] at hdeg
              dsimp only at hdeg
              constructor
              · conv_lhs => rw [wireDeg, hcget']
                conv_rhs => rw [wireDeg, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).1
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).1
                  · rfl
              · unfold wirePoly
                conv_lhs => rw [wireEvalHom, hcget']
                conv_rhs => rw [wireEvalHom, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).2
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).2
                  · rfl
          | mul u w =>
              rw [wireDeg, hg] at hdeg
              dsimp only at hdeg
              constructor
              · conv_lhs => rw [wireDeg, hcget']
                conv_rhs => rw [wireDeg, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).1
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).1
                  · rfl
              · unfold wirePoly
                conv_lhs => rw [wireEvalHom, hcget']
                conv_rhs => rw [wireEvalHom, hg]
                dsimp only
                congr 1
                · split_ifs with hu
                  · have hdu : wireDeg gates u ≤ k := by
                      simp only [hu, ↓reduceDIte] at hdeg; omega
                    exact (ih u hu (lt_trans hu hx) hdu).2
                  · rfl
                · split_ifs with hw
                  · have hdw : wireDeg gates w ≤ k := by
                      simp only [hw, ↓reduceDIte] at hdeg; omega
                    exact (ih w hw (lt_trans hw hx) hdw).2
                  · rfl

/-- **Key Hyafil Degree-Drop Theorem (`wireDeg_coeffGates_le`):**
For any normalized gate list (`HasZeroOne gates`), threshold `k ≥ 1`, and cut gate `g`, every wire
`x < gates.length` with `k < wireDeg gates x ≤ 2 * k + 1` has coefficient formal degree
`wireDeg (coeffGates gates k g) x ≤ wireDeg gates x - (k + 1)`. -/
theorem wireDeg_coeffGates_le {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (hk : 1 ≤ k) (g : Nat) :
    ∀ x : Nat, x < gates.length → k < wireDeg gates x → wireDeg gates x ≤ 2 * k + 1 →
      wireDeg (coeffGates gates k g) x ≤ wireDeg gates x - (k + 1) := by
  have hc01 := hasZeroOne_coeffGates h01 hk g
  have hdeg0 : wireDeg (coeffGates gates k g) 0 = 0 := wireDeg_zero_of_hasZeroOne hc01
  have hdeg1 : wireDeg (coeffGates gates k g) 1 = 0 := wireDeg_one_of_hasZeroOne hc01
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro hx hgt hle
      have hnotle : ¬ wireDeg gates x ≤ k := by omega
      have hx2 : 2 ≤ x := two_le_of_wireDeg_pos h01 (by omega)
      have hcget : (coeffGates gates k g)[x]? = some (coeffGateAt gates k g x) :=
        coeffGates_getElem?_of_lt gates k g hx
      cases hg : gates[x]? with
      | none =>
          rw [List.getElem?_eq_getElem hx] at hg
          cases hg
      | some gt =>
          have hdeg_ref : ∀ u : Nat, u < x → wireDeg gates u ≤ wireDeg gates x →
              wireDeg (coeffGates gates k g) (coeffRef gates k g u) ≤ wireDeg gates x - (k + 1) := by
            intro u hu hdu
            unfold coeffRef
            by_cases hul : wireDeg gates u ≤ k
            · simp only [hul, ↓reduceIte]
              split_ifs <;> simp [hdeg0, hdeg1]
            · simp only [hul, ↓reduceIte]
              have hiu := ih u hu (lt_trans hu hx) (by omega) (by omega)
              omega
          have hdeg_chk : ∀ u : Nat, (u < x → wireDeg gates u ≤ wireDeg gates x) →
              wireDeg (coeffGates gates k g) (coeffRefChecked gates k g x u) ≤
                wireDeg gates x - (k + 1) := by
            intro u hdu
            unfold coeffRefChecked
            split_ifs with hu
            · exact hdeg_ref u hu (hdu hu)
            · simp [hdeg0]
          rw [wireDeg, hcget]
          unfold coeffGateAt
          simp only [hg, hnotle, ↓reduceIte]
          cases gt with
          | const _ => simp
          | var _ => simp
          | neg u =>
              dsimp only
              split_ifs with hu
              · have hlt : coeffRef gates k g u < x := by
                  unfold coeffRef; split_ifs <;> omega
                have hdu : wireDeg gates u = wireDeg gates x := by
                  conv_rhs => rw [wireDeg, hg]
                  simp [hu]
                dsimp only
                simp only [hlt, ↓reduceDIte]
                exact hdeg_ref u hu (le_of_eq hdu)
              · simp
          | add u w =>
              dsimp only
              have hlt1 := coeffRefChecked_lt gates k g x u hx2
              have hlt2 := coeffRefChecked_lt gates k g x w hx2
              simp only [hlt1, hlt2, ↓reduceDIte]
              have hdu : u < x → wireDeg gates u ≤ wireDeg gates x := fun hu => by
                conv_rhs => rw [wireDeg, hg]
                simp [hu]
              have hdw : w < x → wireDeg gates w ≤ wireDeg gates x := fun hw => by
                conv_rhs => rw [wireDeg, hg]
                simp [hw]
              exact max_le (hdeg_chk u hdu) (hdeg_chk w hdw)
          | sub u w =>
              dsimp only
              have hlt1 := coeffRefChecked_lt gates k g x u hx2
              have hlt2 := coeffRefChecked_lt gates k g x w hx2
              simp only [hlt1, hlt2, ↓reduceDIte]
              have hdu : u < x → wireDeg gates u ≤ wireDeg gates x := fun hu => by
                conv_rhs => rw [wireDeg, hg]
                simp [hu]
              have hdw : w < x → wireDeg gates w ≤ wireDeg gates x := fun hw => by
                conv_rhs => rw [wireDeg, hg]
                simp [hw]
              exact max_le (hdeg_chk u hdu) (hdeg_chk w hdw)
          | mul u w =>
              dsimp only
              split_ifs with h1 h2 h3 h4
              · simp
              · simp
              · dsimp only
                simp only [h1.1, h1.2, ↓reduceDIte]
                have hdx : wireDeg gates x = wireDeg gates u + wireDeg gates w := by
                  conv_lhs => rw [wireDeg, hg]
                  simp [h1.1, h1.2]
                rcases h4 with ⟨hgu, hlw⟩ | ⟨hlu, hgw⟩
                · have hu_deg := ih u h1.1 (lt_trans h1.1 hx) hgu (by omega)
                  have hw_deg := (coeffGates_lowDeg_eq gates k g w (lt_trans h1.2 hx) hlw).1
                  omega
                · have hu_deg := (coeffGates_lowDeg_eq gates k g u (lt_trans h1.1 hx) hlu).1
                  have hw_deg := ih w h1.2 (lt_trans h1.2 hx) hgw (by omega)
                  omega
              · simp
              · simp

/-- Effective coefficient polynomial of cut gate `g` in wire `x`: `1` if `x = g` and `0` if `x ≠ g`
when `wireDeg gates x ≤ k`, and `wirePoly (coeffGates gates k g) x` when `wireDeg gates x > k`. -/
noncomputable def coeffPoly {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (k g x : Nat) : MvPolynomial (Fin n) R :=
  if wireDeg gates x ≤ k then (if x == g then 1 else 0)
  else wirePoly (coeffGates gates k g) x

/-- Evaluating `wirePoly (coeffGates gates k g)` at `coeffRef gates k g u` recovers `coeffPoly`. -/
theorem wirePoly_coeffRef {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (hk : 1 ≤ k) (g u : Nat) :
    wirePoly (coeffGates gates k g) (coeffRef gates k g u) = coeffPoly gates k g u := by
  have hc01 := hasZeroOne_coeffGates h01 hk g
  unfold coeffRef coeffPoly
  split_ifs with hle heq
  · exact wirePoly_one_of_hasZeroOne hc01
  · exact wirePoly_zero_of_hasZeroOne hc01
  · rfl

/-- Evaluating `wirePoly (coeffGates gates k g)` at `coeffRefChecked` yields `coeffPoly` when `u < x`
and `0` otherwise. -/
theorem wirePoly_coeffRefChecked {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (hk : 1 ≤ k)
    (g x u : Nat) :
    wirePoly (coeffGates gates k g) (coeffRefChecked gates k g x u) =
      if u < x then coeffPoly gates k g u else 0 := by
  have hc01 := hasZeroOne_coeffGates h01 hk g
  unfold coeffRefChecked
  split_ifs with hu
  · exact wirePoly_coeffRef h01 hk g u
  · exact wirePoly_zero_of_hasZeroOne hc01

private theorem list_sum_map_neg' {α M : Type} [AddCommGroup M] (l : List α) (f : α → M) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_add' {α M : Type} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_sub' {α M : Type} [AddCommGroup M] (l : List α) (f g : α → M) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_mul_left' {α M : Type} [NonUnitalSemiring M]
    (l : List α) (c : M) (f : α → M) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem list_sum_map_zero' {α M : Type} [AddCommMonoid M]
    (l : List α) (f : α → M) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, h x (by simp), zero_add]
      exact ih (fun y hy => h y (by simp [hy]))

private theorem list_sum_ite_nat_unique {M : Type} [AddCommMonoid M]
    (l : List Nat) (hnd : l.Nodup) (a : Nat) (ha : a ∈ l) (f : Nat → M) :
    (l.map fun g => if a == g then f g else 0).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hzero : (xs.map fun g => if a == g then f g else 0).sum = 0 :=
          list_sum_map_zero' xs _ fun g hg => by
            have hne : a ≠ g := fun heq => hnd.1 (heq ▸ hg)
            simp [beq_false_of_ne hne]
        rw [hzero, add_zero]
        simp
      · have hne : a ≠ x := fun heq => hnd.1 (heq ▸ hmem)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih hnd.2 hmem

/-- **Hyafil Exact Cut-Gate Linear Decomposition (`wirePoly_eq_cutGate_decomp`):**
For any normalized gate list (`HasZeroOne gates`) over any commutative ring `[CommRing R]` and
threshold `k ≥ 1`, every wire `x < gates.length` of formal syntactic degree `≤ 2 * k + 1` is an
exact linear combination of the cut gates `g ∈ cutGateList gates k` with coefficients
`coeffPoly gates k g x`. -/
theorem wirePoly_eq_cutGate_decomp {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (hk : 1 ≤ k) :
    ∀ x : Nat, x < gates.length → wireDeg gates x ≤ 2 * k + 1 →
      wirePoly gates x =
        ((cutGateList gates k).map fun g => coeffPoly gates k g x * wirePoly gates g).sum := by
  have hnd := cutGateList_nodup gates k
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro hx hle
      by_cases hlow : wireDeg gates x ≤ k
      · have hmem : x ∈ cutGateList gates k := by
          rw [mem_cutGateList_iff]
          exact ⟨hx, by simp [isCutGate, hlow]⟩
        have hrew : ((cutGateList gates k).map fun g => coeffPoly gates k g x * wirePoly gates g) =
            ((cutGateList gates k).map fun g => if x == g then wirePoly gates g else 0) := by
          apply List.map_congr_left
          intro g _
          unfold coeffPoly
          simp only [hlow, ↓reduceIte]
          split_ifs <;> simp
        rw [hrew]
        exact (list_sum_ite_nat_unique (cutGateList gates k) hnd x hmem (wirePoly gates)).symm
      · have hx2 : 2 ≤ x := two_le_of_wireDeg_pos h01 (by omega)
        cases hg : gates[x]? with
        | none =>
            rw [List.getElem?_eq_getElem hx] at hg
            cases hg
        | some gt =>
            have hcpoly : ∀ g : Nat, coeffPoly gates k g x =
                wirePoly (coeffGates gates k g) x := fun g => by
              unfold coeffPoly; simp [hlow]
            have hcg_at : ∀ g : Nat, (coeffGates gates k g)[x]? = some (coeffGateAt gates k g x) :=
              fun g => coeffGates_getElem?_of_lt gates k g hx
            cases gt with
            | const _ =>
                exfalso; rw [wireDeg, hg] at hlow; exact hlow (Nat.zero_le k)
            | var _ =>
                exfalso; rw [wireDeg, hg] at hlow; exact hlow hk
            | neg u =>
                by_cases hu : u < x
                · have hdu : wireDeg gates u ≤ 2 * k + 1 := by
                    rw [wireDeg, hg] at hle; simpa [hu] using hle
                  have hihu := ih u hu (lt_trans hu hx) hdu
                  have hwp : wirePoly gates x = -(wirePoly gates u) := by
                    unfold wirePoly; rw [wireEvalHom, hg]; simp [hu]
                  have hcoeff : ∀ g : Nat, coeffPoly gates k g x = -(coeffPoly gates k g u) := by
                    intro g
                    rw [hcpoly g]
                    unfold wirePoly
                    rw [wireEvalHom, hcg_at g]
                    unfold coeffGateAt
                    rw [hg]
                    simp only [hlow, ↓reduceIte, hu]
                    have hlt : coeffRef gates k g u < x := by
                      unfold coeffRef; split_ifs <;> omega
                    simp only [hlt, ↓reduceDIte]
                    exact congrArg Neg.neg (wirePoly_coeffRef h01 hk g u)
                  have hsum : ((cutGateList gates k).map fun g =>
                      coeffPoly gates k g x * wirePoly gates g).sum =
                      -((cutGateList gates k).map fun g =>
                        coeffPoly gates k g u * wirePoly gates g).sum := by
                    rw [← list_sum_map_neg']
                    congr 1
                    apply List.map_congr_left
                    intro g _
                    rw [hcoeff g, neg_mul]
                  rw [hwp, hsum, hihu]
                · have hwp : wirePoly gates x = 0 := by
                    unfold wirePoly; rw [wireEvalHom, hg]; simp [hu]
                  have hsum : ((cutGateList gates k).map fun g =>
                      coeffPoly gates k g x * wirePoly gates g).sum = 0 :=
                    list_sum_map_zero' _ _ fun g _ => by
                      rw [hcpoly g]
                      unfold wirePoly
                      rw [wireEvalHom, hcg_at g]
                      unfold coeffGateAt
                      rw [hg]
                      simp [hlow, hu]
                  rw [hwp, hsum]
            | add u w =>
                have hwp : wirePoly gates x =
                    (if _ : u < x then wirePoly gates u else 0) +
                    (if _ : w < x then wirePoly gates w else 0) := by
                  unfold wirePoly; conv_lhs => rw [wireEvalHom, hg]
                have h1 : (if _ : u < x then wirePoly gates u else 0) =
                    ((cutGateList gates k).map fun g =>
                      (if u < x then coeffPoly gates k g u else 0) * wirePoly gates g).sum := by
                  split_ifs with hu
                  · have hdu : wireDeg gates u ≤ 2 * k + 1 := by
                      rw [wireDeg, hg] at hle; simp only [hu, ↓reduceDIte] at hle; omega
                    exact ih u hu (lt_trans hu hx) hdu
                  · exact (list_sum_map_zero' _ _ fun g _ => by simp).symm
                have h2 : (if _ : w < x then wirePoly gates w else 0) =
                    ((cutGateList gates k).map fun g =>
                      (if w < x then coeffPoly gates k g w else 0) * wirePoly gates g).sum := by
                  split_ifs with hw
                  · have hdw : wireDeg gates w ≤ 2 * k + 1 := by
                      rw [wireDeg, hg] at hle; simp only [hw, ↓reduceDIte] at hle; omega
                    exact ih w hw (lt_trans hw hx) hdw
                  · exact (list_sum_map_zero' _ _ fun g _ => by simp).symm
                have hcoeff : ∀ g : Nat, coeffPoly gates k g x =
                    (if u < x then coeffPoly gates k g u else 0) +
                    (if w < x then coeffPoly gates k g w else 0) := by
                  intro g
                  rw [hcpoly g]
                  unfold wirePoly
                  rw [wireEvalHom, hcg_at g]
                  unfold coeffGateAt
                  rw [hg]
                  simp only [hlow, ↓reduceIte]
                  have hlt1 := coeffRefChecked_lt gates k g x u hx2
                  have hlt2 := coeffRefChecked_lt gates k g x w hx2
                  simp only [hlt1, hlt2, ↓reduceDIte]
                  exact congrArg₂ HAdd.hAdd
                    (wirePoly_coeffRefChecked h01 hk g x u)
                    (wirePoly_coeffRefChecked h01 hk g x w)
                rw [hwp, h1, h2, ← list_sum_map_add']
                congr 1
                apply List.map_congr_left
                intro g _
                rw [hcoeff g, add_mul]
            | sub u w =>
                have hwp : wirePoly gates x =
                    (if _ : u < x then wirePoly gates u else 0) -
                    (if _ : w < x then wirePoly gates w else 0) := by
                  unfold wirePoly; conv_lhs => rw [wireEvalHom, hg]
                have h1 : (if _ : u < x then wirePoly gates u else 0) =
                    ((cutGateList gates k).map fun g =>
                      (if u < x then coeffPoly gates k g u else 0) * wirePoly gates g).sum := by
                  split_ifs with hu
                  · have hdu : wireDeg gates u ≤ 2 * k + 1 := by
                      rw [wireDeg, hg] at hle; simp only [hu, ↓reduceDIte] at hle; omega
                    exact ih u hu (lt_trans hu hx) hdu
                  · exact (list_sum_map_zero' _ _ fun g _ => by simp).symm
                have h2 : (if _ : w < x then wirePoly gates w else 0) =
                    ((cutGateList gates k).map fun g =>
                      (if w < x then coeffPoly gates k g w else 0) * wirePoly gates g).sum := by
                  split_ifs with hw
                  · have hdw : wireDeg gates w ≤ 2 * k + 1 := by
                      rw [wireDeg, hg] at hle; simp only [hw, ↓reduceDIte] at hle; omega
                    exact ih w hw (lt_trans hw hx) hdw
                  · exact (list_sum_map_zero' _ _ fun g _ => by simp).symm
                have hcoeff : ∀ g : Nat, coeffPoly gates k g x =
                    (if u < x then coeffPoly gates k g u else 0) -
                    (if w < x then coeffPoly gates k g w else 0) := by
                  intro g
                  rw [hcpoly g]
                  unfold wirePoly
                  rw [wireEvalHom, hcg_at g]
                  unfold coeffGateAt
                  rw [hg]
                  simp only [hlow, ↓reduceIte]
                  have hlt1 := coeffRefChecked_lt gates k g x u hx2
                  have hlt2 := coeffRefChecked_lt gates k g x w hx2
                  simp only [hlt1, hlt2, ↓reduceDIte]
                  exact congrArg₂ HSub.hSub
                    (wirePoly_coeffRefChecked h01 hk g x u)
                    (wirePoly_coeffRefChecked h01 hk g x w)
                rw [hwp, h1, h2, ← list_sum_map_sub']
                congr 1
                apply List.map_congr_left
                intro g _
                rw [hcoeff g, sub_mul]
            | mul u w =>
                by_cases huw : u < x ∧ w < x
                · have hdx : wireDeg gates x = wireDeg gates u + wireDeg gates w := by
                    conv_lhs => rw [wireDeg, hg]
                    simp [huw.1, huw.2]
                  have hwp : wirePoly gates x = wirePoly gates u * wirePoly gates w := by
                    unfold wirePoly; rw [wireEvalHom, hg]; simp [huw.1, huw.2]
                  by_cases hboth : wireDeg gates u ≤ k ∧ wireDeg gates w ≤ k
                  · have hmem : x ∈ cutGateList gates k := by
                      rw [mem_cutGateList_iff]
                      refine ⟨hx, ?_⟩
                      unfold isCutGate isFrontierMul
                      rw [hg]
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                      right
                      exact ⟨by omega, ⟨⟨⟨huw.1, huw.2⟩, hboth.1⟩, hboth.2⟩⟩
                    have hrew : ((cutGateList gates k).map fun g =>
                        coeffPoly gates k g x * wirePoly gates g) =
                        ((cutGateList gates k).map fun g =>
                          if x == g then wirePoly gates g else 0) := by
                      apply List.map_congr_left
                      intro g _
                      rw [hcpoly g]
                      unfold wirePoly
                      rw [wireEvalHom, hcg_at g]
                      have hcg_eq : coeffGateAt gates k g x =
                          if x == g then .const 1 else .const 0 := by
                        unfold coeffGateAt
                        simp only [hg, hlow, huw.1, huw.2, hboth.1, hboth.2, and_self, ↓reduceIte]
                      rw [hcg_eq]
                      split_ifs <;> simp
                    rw [hrew]
                    exact (list_sum_ite_nat_unique (cutGateList gates k) hnd x hmem
                      (wirePoly gates)).symm
                  · have hor : (k < wireDeg gates u ∧ wireDeg gates w ≤ k) ∨
                        (wireDeg gates u ≤ k ∧ k < wireDeg gates w) := by omega
                    have hcoeff : ∀ g : Nat, coeffPoly gates k g x =
                        wirePoly (coeffGates gates k g) u * wirePoly (coeffGates gates k g) w := by
                      intro g
                      rw [hcpoly g]
                      unfold wirePoly
                      rw [wireEvalHom, hcg_at g]
                      have hcg_eq : coeffGateAt gates k g x = .mul u w := by
                        unfold coeffGateAt
                        simp only [hg, hlow, huw.1, huw.2, hboth, hor, and_self, ↓reduceIte]
                      rw [hcg_eq]
                      simp [huw.1, huw.2]
                    rcases hor with ⟨hgu, hlw⟩ | ⟨hlu, hgw⟩
                    · have hihu := ih u huw.1 (lt_trans huw.1 hx) (by omega)
                      have hsum : ((cutGateList gates k).map fun g =>
                          coeffPoly gates k g x * wirePoly gates g).sum =
                          wirePoly gates w * ((cutGateList gates k).map fun g =>
                            coeffPoly gates k g u * wirePoly gates g).sum := by
                        rw [← list_sum_map_mul_left']
                        congr 1
                        apply List.map_congr_left
                        intro g _
                        rw [hcoeff g, (coeffGates_lowDeg_eq gates k g w (lt_trans huw.2 hx) hlw).2]
                        have hcu : wirePoly (coeffGates gates k g) u = coeffPoly gates k g u := by
                          unfold coeffPoly; simp [show ¬ wireDeg gates u ≤ k by omega]
                        rw [hcu]
                        ring
                      rw [hwp, hsum, ← hihu]
                      ring
                    · have hihw := ih w huw.2 (lt_trans huw.2 hx) (by omega)
                      have hsum : ((cutGateList gates k).map fun g =>
                          coeffPoly gates k g x * wirePoly gates g).sum =
                          wirePoly gates u * ((cutGateList gates k).map fun g =>
                            coeffPoly gates k g w * wirePoly gates g).sum := by
                        rw [← list_sum_map_mul_left']
                        congr 1
                        apply List.map_congr_left
                        intro g _
                        rw [hcoeff g, (coeffGates_lowDeg_eq gates k g u (lt_trans huw.1 hx) hlu).2]
                        have hcw : wirePoly (coeffGates gates k g) w = coeffPoly gates k g w := by
                          unfold coeffPoly; simp [show ¬ wireDeg gates w ≤ k by omega]
                        rw [hcw]
                        ring
                      rw [hwp, hsum, ← hihw]
                · have hwp : wirePoly gates x = 0 := by
                    unfold wirePoly; rw [wireEvalHom, hg]
                    dsimp only
                    by_cases hu : u < x
                    · have hw : ¬ (w < x) := fun hw => huw ⟨hu, hw⟩
                      simp [hu, hw]
                    · simp [hu]
                  have hsum : ((cutGateList gates k).map fun g =>
                      coeffPoly gates k g x * wirePoly gates g).sum = 0 :=
                    list_sum_map_zero' _ _ fun g _ => by
                      rw [hcpoly g]
                      unfold wirePoly
                      rw [wireEvalHom, hcg_at g]
                      unfold coeffGateAt
                      rw [hg]
                      simp [hlow, huw]
                  rw [hwp, hsum]

private theorem list_filter_or_sum {α M : Type} [AddCommMonoid M]
    (l : List α) (p q : α → Bool) (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) (f : α → M) :
    ((l.filter fun x => p x || q x).map f).sum =
      ((l.filter p).map f).sum + ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hxs := ih (fun y hy => hdisj y (by simp [hy]))
      have hx := hdisj x (by simp)
      cases hp : p x <;> cases hq : q x
      · simp [hp, hq, hxs]
      · simp [hp, hq, hxs]
        abel
      · simp [hp, hq, hxs]
        abel
      · exact False.elim (hx ⟨hp, hq⟩)

/-- **Split Frontier + Low-Degree Remainder Form (`wirePoly_eq_frontier_plus_lowDeg`):**
Every wire `x < gates.length` with `wireDeg gates x ≤ 2 * k + 1` decomposes explicitly as the sum
over frontier multiplication gates `S_k` plus the low-degree remainder combination over `L_k`. -/
theorem wirePoly_eq_frontier_plus_lowDeg {R : Type} [CommRing R] {n : Nat}
    {gates : List (ArithGate R n)} (h01 : HasZeroOne gates) {k : Nat} (hk : 1 ≤ k)
    {x : Nat} (hx : x < gates.length) (hle : wireDeg gates x ≤ 2 * k + 1) :
    wirePoly gates x =
      ((frontierMulList gates k).map fun g => coeffPoly gates k g x * wirePoly gates g).sum +
      ((lowDegList gates k).map fun g => coeffPoly gates k g x * wirePoly gates g).sum := by
  rw [wirePoly_eq_cutGate_decomp h01 hk x hx hle]
  unfold cutGateList frontierMulList lowDegList isCutGate
  have hdisj : ∀ g ∈ List.range gates.length,
      ¬ (decide (wireDeg gates g ≤ k) = true ∧ isFrontierMul gates k g = true) := by
    intro g _ ⟨h1, h2⟩
    unfold isFrontierMul at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    omega
  rw [list_filter_or_sum (List.range gates.length) _ _ hdisj]
  exact add_comm _ _

/-! ## Section 3: Recursive Parallel-Evaluation Formula and Circuit Compilation -/

/-- Exact depth recurrence upper bound for `hyafilRec`:
`hyafilDepthBound S 0 = ceilLog2 (S + 1) + 1` and
`hyafilDepthBound S (r + 1) = hyafilDepthBound S r + ceilLog2 (S + 1) + 2`. -/
def hyafilDepthBound (S : Nat) : Nat → Nat
  | 0 => ceilLog2 (S + 1) + 1
  | r + 1 => hyafilDepthBound S r + ceilLog2 (S + 1) + 2

/-- Closed-form upper bound on `hyafilDepthBound`:
`hyafilDepthBound S r ≤ (r + 1) * (ceilLog2 (S + 1) + 2)`. -/
theorem hyafilDepthBound_le (S r : Nat) :
    hyafilDepthBound S r ≤ (r + 1) * (ceilLog2 (S + 1) + 2) := by
  induction r with
  | zero => simp [hyafilDepthBound]
  | succ r ih =>
      simp only [hyafilDepthBound]
      rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
      omega

/-- Exact size recurrence upper bound for `hyafilRec`:
`hyafilSizeBound S 0 = 4 * (S + 1)` and
`hyafilSizeBound S (r + 1) = 4 * (S + 1) * hyafilSizeBound S r`. -/
def hyafilSizeBound (S : Nat) : Nat → Nat
  | 0 => 4 * (S + 1)
  | r + 1 => 4 * (S + 1) * hyafilSizeBound S r

/-- Exact closed form for `hyafilSizeBound`: `hyafilSizeBound S r = (4 * (S + 1)) ^ (r + 1)`. -/
theorem hyafilSizeBound_eq_pow (S r : Nat) :
    hyafilSizeBound S r = (4 * (S + 1)) ^ (r + 1) := by
  induction r with
  | zero => simp [hyafilSizeBound]
  | succ r ih =>
      simp only [hyafilSizeBound, ih, Nat.pow_succ']

/-- `4 ≤ hyafilSizeBound S r` for all `S, r : Nat`. -/
theorem four_le_hyafilSizeBound (S r : Nat) : 4 ≤ hyafilSizeBound S r := by
  induction r with
  | zero => simp [hyafilSizeBound]
  | succ r ih =>
      simp only [hyafilSizeBound]
      have h1 : 1 ≤ 4 * (S + 1) := by omega
      have h2 : 4 ≤ 1 * hyafilSizeBound S r := by simpa using ih
      exact h2.trans (Nat.mul_le_mul_right _ h1)

/-- Hyafil recursive balanced arithmetic formula at dyadic degree level `r`
(targeting wires `v < gates.length` with `wireDeg gates v < 2 ^ (r + 1)`).
At `r = 0` (`fdeg ≤ 1`), dispatches to `linearBalanceFormula`. At `r + 1`, splits at threshold
`k = 2 ^ (r + 1) - 1`, expanding each cut gate into degree `< 2 ^ (r + 1)` recursive subformulas
combined via `balancedAdd`. -/
def hyafilRec {R : Type} [CommRing R] {n : Nat} :
    Nat → List (ArithGate R n) → Nat → ArithFormula R n
  | 0, gates, v => linearBalanceFormula gates v
  | r + 1, gates, v =>
      let k := 2 ^ (r + 1) - 1
      if wireDeg gates v ≤ k then
        hyafilRec r gates v
      else
        balancedAdd ((cutGateList gates k).map fun g =>
          let cf := hyafilRec r (coeffGates gates k g) v
          if wireDeg gates g ≤ k then
            .mul cf (hyafilRec r gates g)
          else
            match gates[g]? with
            | some (.mul u w) => .mul cf (.mul (hyafilRec r gates u) (hyafilRec r gates w))
            | _ => .const 0)

/-- **Master Recursive Specification of `hyafilRec` (`hyafilRec_spec`):**
Over any commutative ring `[CommRing R]`, for every normalized gate list `gates` of size `S`,
recursion level `r`, and wire `v < S` with `wireDeg gates v < 2 ^ (r + 1)`:
1. `(hyafilRec r gates v).toMvPoly = wirePoly gates v`,
2. `(hyafilRec r gates v).depth ≤ hyafilDepthBound gates.length r`,
3. `(hyafilRec r gates v).size ≤ hyafilSizeBound gates.length r`. -/
theorem hyafilRec_spec {R : Type} [CommRing R] {n : Nat} :
    ∀ (r : Nat) (gates : List (ArithGate R n)) (_ : HasZeroOne gates)
      (v : Nat) (_ : v < gates.length) (_ : wireDeg gates v < 2 ^ (r + 1)),
      (hyafilRec r gates v).toMvPoly = wirePoly gates v ∧
      (hyafilRec r gates v).depth ≤ hyafilDepthBound gates.length r ∧
      (hyafilRec r gates v).size ≤ hyafilSizeBound gates.length r
  | 0, gates, _, v, hv, hdeg => by
      have hdeg1 : wireDeg gates v ≤ 1 := by simpa using Nat.lt_succ_iff.mp hdeg
      obtain ⟨hpol, hdep, hsz⟩ := linearBalanceFormula_spec gates hv hdeg1
      refine ⟨hpol, ?_, hsz⟩
      simp only [hyafilRec, hyafilDepthBound]
      omega
  | r + 1, gates, h01, v, hv, hdeg => by
      set k := 2 ^ (r + 1) - 1
      have hpow2 : 2 ≤ 2 ^ (r + 1) := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have hk1 : 1 ≤ k := by omega
      have hk_succ : k + 1 = 2 ^ (r + 1) := by omega
      have h2k1 : 2 * k + 1 = 2 ^ (r + 2) - 1 := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ']
        omega
      have hv_le_2k1 : wireDeg gates v ≤ 2 * k + 1 := by omega
      by_cases hvlow : wireDeg gates v ≤ k
      · have hvlt : wireDeg gates v < 2 ^ (r + 1) := by omega
        obtain ⟨hpol, hdep, hsz⟩ := hyafilRec_spec r gates h01 v hv hvlt
        simp only [hyafilRec, k, hvlow, ↓reduceIte]
        refine ⟨hpol, ?_, ?_⟩
        · simp only [hyafilDepthBound]; omega
        · simp only [hyafilSizeBound]
          have hmul : 1 ≤ 4 * (gates.length + 1) := by omega
          exact hsz.trans (Nat.le_mul_of_pos_left _ hmul)
      · have hvgt : k < wireDeg gates v := by omega
        set termFn : Nat → ArithFormula R n := fun g =>
          let cf := hyafilRec r (coeffGates gates k g) v
          if wireDeg gates g ≤ k then
            .mul cf (hyafilRec r gates g)
          else
            match gates[g]? with
            | some (.mul u w) => .mul cf (.mul (hyafilRec r gates u) (hyafilRec r gates w))
            | _ => .const 0
        set terms := (cutGateList gates k).map termFn
        have hterm_spec : ∀ g ∈ cutGateList gates k,
            (termFn g).toMvPoly = coeffPoly gates k g v * wirePoly gates g ∧
            (termFn g).depth ≤ hyafilDepthBound gates.length r + 2 ∧
            (termFn g).size ≤ 3 * hyafilSizeBound gates.length r + 2 := by
          intro g hgmem
          rw [mem_cutGateList_iff] at hgmem
          obtain ⟨hglt, hcut⟩ := hgmem
          have hc01 := hasZeroOne_coeffGates h01 hk1 g
          have hv_c : v < (coeffGates gates k g).length := by rwa [coeffGates_length]
          have hdeg_c : wireDeg (coeffGates gates k g) v < 2 ^ (r + 1) := by
            have hd := wireDeg_coeffGates_le h01 hk1 g v hv hvgt hv_le_2k1
            omega
          obtain ⟨hc_pol, hc_dep, hc_sz⟩ := hyafilRec_spec r (coeffGates gates k g) hc01 v hv_c hdeg_c
          rw [coeffGates_length] at hc_dep hc_sz
          have hcp : coeffPoly gates k g v = wirePoly (coeffGates gates k g) v := by
            unfold coeffPoly; simp [hvlow]
          by_cases hglow : wireDeg gates g ≤ k
          · have hglt_deg : wireDeg gates g < 2 ^ (r + 1) := by omega
            obtain ⟨hg_pol, hg_dep, hg_sz⟩ := hyafilRec_spec r gates h01 g hglt hglt_deg
            simp only [termFn, hglow, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · simp only [ArithFormula.toMvPoly, ArithFormula.evalHom]
              change (hyafilRec r (coeffGates gates k g) v).toMvPoly *
                (hyafilRec r gates g).toMvPoly = _
              rw [hc_pol, hg_pol, hcp]
            · simp only [ArithFormula.depth]; omega
            · simp only [ArithFormula.size]; omega
          · unfold isCutGate isFrontierMul at hcut
            simp only [hglow, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcut
            cases hgg : gates[g]? with
            | none => simp [hgg] at hcut
            | some gt =>
                cases gt with
                | const _ | var _ | neg _ | add _ _ | sub _ _ => simp [hgg] at hcut
                | mul u w =>
                    simp only [hgg, Bool.and_eq_true, decide_eq_true_eq] at hcut
                    obtain ⟨_, ⟨⟨⟨hu_lt, hw_lt⟩, hu_deg⟩, hw_deg⟩⟩ := hcut
                    obtain ⟨hu_pol, hu_dep, hu_sz⟩ :=
                      hyafilRec_spec r gates h01 u (lt_trans hu_lt hglt) (by omega)
                    obtain ⟨hw_pol, hw_dep, hw_sz⟩ :=
                      hyafilRec_spec r gates h01 w (lt_trans hw_lt hglt) (by omega)
                    simp only [termFn, hglow, ↓reduceIte, hgg]
                    refine ⟨?_, ?_, ?_⟩
                    · simp only [ArithFormula.toMvPoly, ArithFormula.evalHom]
                      change (hyafilRec r (coeffGates gates k g) v).toMvPoly *
                        ((hyafilRec r gates u).toMvPoly * (hyafilRec r gates w).toMvPoly) = _
                      have hwg : wirePoly gates g = wirePoly gates u * wirePoly gates w := by
                        unfold wirePoly; rw [wireEvalHom, hgg]; simp [hu_lt, hw_lt]
                      rw [hc_pol, hu_pol, hw_pol, hcp, hwg]
                    · simp only [ArithFormula.depth]; omega
                    · simp only [ArithFormula.size]; omega
        have hlen_terms : terms.length ≤ gates.length := by
          simp only [terms, List.length_map]
          exact cutGateList_length_le gates k
        have hrec_eq : hyafilRec (r + 1) gates v = balancedAdd terms := by
          simp only [hyafilRec, k, hvlow, ↓reduceIte, terms, termFn]
        rw [hrec_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [balancedAdd_toMvPoly, wirePoly_eq_cutGate_decomp h01 hk1 v hv hv_le_2k1]
          simp only [terms, List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro g hg
          exact (hterm_spec g hg).1
        · have hd : ∀ t ∈ terms, t.depth ≤ hyafilDepthBound gates.length r + 2 := by
            intro t ht
            rcases List.mem_map.mp ht with ⟨g, hg, rfl⟩
            exact (hterm_spec g hg).2.1
          have hb := balancedAdd_depth_le terms (hyafilDepthBound gates.length r + 2) hd
          have hclog : ceilLog2 terms.length ≤ ceilLog2 (gates.length + 1) :=
            ceilLog2_mono (by omega)
          simp only [hyafilDepthBound]
          omega
        · have hs : ∀ t ∈ terms, t.size ≤ 3 * hyafilSizeBound gates.length r + 2 := by
            intro t ht
            rcases List.mem_map.mp ht with ⟨g, hg, rfl⟩
            exact (hterm_spec g hg).2.2
          have hb := balancedAdd_size_le terms (3 * hyafilSizeBound gates.length r + 2) hs
          have h4 := four_le_hyafilSizeBound gates.length r
          have h1 : 3 * hyafilSizeBound gates.length r + 2 + 1 ≤
              4 * hyafilSizeBound gates.length r := by omega
          have hmul : terms.length * (3 * hyafilSizeBound gates.length r + 2 + 1) ≤
              (gates.length + 1) * (4 * hyafilSizeBound gates.length r) :=
            Nat.mul_le_mul (by omega) h1
          have hrew : (gates.length + 1) * (4 * hyafilSizeBound gates.length r) =
              hyafilSizeBound gates.length (r + 1) := by
            simp only [hyafilSizeBound]; ring
          have hge1 : 1 ≤ hyafilSizeBound gates.length (r + 1) :=
            (by omega : 1 ≤ 4).trans (four_le_hyafilSizeBound gates.length (r + 1))
          rw [hrew] at hmul
          exact hb.trans (max_le hge1 hmul)

/-- Hyafil balanced arithmetic formula for any straight-line circuit `C : ArithCircuit R n`.
Prepends `[const 0, const 1]` once and runs `hyafilRec` with `r = Nat.log 2 C.formalDegree`. -/
def hyafilBalanceFormula {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : ArithFormula R n :=
  hyafilRec (Nat.log 2 C.formalDegree) (prependZeroOneGates C.gates) (C.out + 2)

/-- Hyafil balanced arithmetic circuit compiling `hyafilBalanceFormula C` to a well-formed
`ArithCircuit R n`. -/
def hyafilBalanceCircuit {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : ArithCircuit R n :=
  (hyafilBalanceFormula C).toCircuit

/-- **Hyafil Balanced Formula Specification (`hyafilBalanceFormula_spec`):**
For any circuit `C : ArithCircuit R n` with `C.out < C.gates.length` over any commutative ring
`[CommRing R]`, `hyafilBalanceFormula C` computes the exact polynomial `C.toMvPoly` with depth
`≤ (Nat.log 2 C.formalDegree + 1) * (ceilLog2 (C.size + 3) + 2)` and formula size
`≤ (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1)`. -/
theorem hyafilBalanceFormula_spec {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (hout : C.out < C.gates.length) :
    (hyafilBalanceFormula C).toMvPoly = C.toMvPoly ∧
    (hyafilBalanceFormula C).depth ≤
      (Nat.log 2 C.formalDegree + 1) * (ceilLog2 (C.size + 3) + 2) ∧
    (hyafilBalanceFormula C).size ≤
      (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1) := by
  have h01 := hasZeroOne_prependZeroOneGates C.gates
  have hv : C.out + 2 < (prependZeroOneGates C.gates).length := by
    rw [prependZeroOneGates_length]; omega
  have hdeg_eq : wireDeg (prependZeroOneGates C.gates) (C.out + 2) = C.formalDegree :=
    wireDeg_prependZeroOneGates C.gates C.out
  have hdeg_lt : wireDeg (prependZeroOneGates C.gates) (C.out + 2) <
      2 ^ (Nat.log 2 C.formalDegree + 1) := by
    rw [hdeg_eq]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) C.formalDegree
  obtain ⟨hpol, hdep, hsz⟩ :=
    hyafilRec_spec (Nat.log 2 C.formalDegree) (prependZeroOneGates C.gates) h01 (C.out + 2) hv hdeg_lt
  rw [prependZeroOneGates_length] at hdep hsz
  have hsz_eq : C.gates.length + 2 + 1 = C.size + 3 := by
    unfold ArithCircuit.size; omega
  refine ⟨hpol.trans (wirePoly_prependZeroOneGates C.gates C.out), ?_, ?_⟩
  · refine hdep.trans ?_
    have hb := hyafilDepthBound_le (C.gates.length + 2) (Nat.log 2 C.formalDegree)
    rwa [hsz_eq] at hb
  · refine hsz.trans ?_
    rw [hyafilSizeBound_eq_pow, hsz_eq]

/-- **Hyafil Balanced Circuit Specification (`hyafilBalanceCircuit_spec`):**
For any circuit `C : ArithCircuit R n` with `C.out < C.gates.length` over any commutative ring
`[CommRing R]`, `hyafilBalanceCircuit C` is well-formed, computes the exact same polynomial
`toMvPoly` (and universal `evalHom` / pointwise `eval`), has parallel depth
`≤ (Nat.log 2 C.formalDegree + 1) * (ceilLog2 (C.size + 3) + 2)`, and has circuit size
`≤ (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1)`. -/
theorem hyafilBalanceCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (hout : C.out < C.gates.length) :
    (hyafilBalanceCircuit C).WellFormed = true ∧
    (hyafilBalanceCircuit C).toMvPoly = C.toMvPoly ∧
    (∀ x : Fin n → R, (hyafilBalanceCircuit C).eval x = C.eval x) ∧
    (hyafilBalanceCircuit C).pdepth ≤
      (Nat.log 2 C.formalDegree + 1) * (ceilLog2 (C.size + 3) + 2) ∧
    (hyafilBalanceCircuit C).size ≤
      (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1) := by
  obtain ⟨hpol, hdep, hsz⟩ := hyafilBalanceFormula_spec C hout
  obtain ⟨hwf, hc_sz, hc_dep, hc_pol⟩ := (hyafilBalanceFormula C).toCircuit_spec
  have hmv : (hyafilBalanceCircuit C).toMvPoly = C.toMvPoly := hc_pol.trans hpol
  refine ⟨hwf, hmv, ?_, hc_dep ▸ hdep, hc_sz ▸ hsz⟩
  intro x
  rw [← ArithCircuit.eval_toMvPoly, ← ArithCircuit.eval_toMvPoly, hmv]

end PNP.Hyafil79
