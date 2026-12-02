/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BPSNOFDiscrepancyAndGIPBounds

/-!
# Depth-3 Threshold Circuits with `AND` Gates at the Bottom

This module fixes the circuit model studied by Razborov and Wigderson (1993) and by Håstad and
Goldmann (1991): depth-3 circuits whose

* **bottom layer** consists of `AND` gates of arbitrary fan-in over literals (positive or negated
  input variables),
* **middle layer** consists of symmetric gates (`SYM`), i.e. gates whose output depends only on
  how many of their `AND` inputs are true; unweighted majority gates (`MAJ`) are the special case
  `c ↦ (t ≤ c)`,
* **top layer** is a single integer-weighted linear threshold gate (`THR`); unweighted majority at
  the top is the special case where every weight is `1`.

The module then connects this model to the Generalized Inner Product function
`GIP_{n,k}(x) = ⨁_{r < n} ⋀_{j < k} x_j(r)` of the multiparty discrepancy development:

1. **Circuit syntax and semantics (`Section 1`):** literals `Lit`, bottom gates `AndGate`, middle
   gates `MidGate`, and circuits `Depth3Circuit`, together with the size, top-weight, and
   bottom-fan-in measures used by the lower bounds.
2. **Parity of counts (`Section 2`):** `gip k n y` is the parity of the number of coordinates `r`
   at which all `k` parties hold a `1` (`gip_eq_decide_odd`).
3. **Upper bounds for `GIP` (`Section 3`):** `GIP_{n,k}` is computed by a `MAJ ∘ SYM ∘ AND_k`
   circuit with one middle gate (`gipSymCircuit_computes`) and by a `THR ∘ MAJ ∘ AND_k` circuit with
   top weights `±1` and `n` middle majority gates (`gipMajCircuit_computes`). Every bottom gate has
   fan-in exactly `k`; the companion lower bounds show that fan-in `k - 1` forces exponential size.
4. **The block-composed function (`Section 4`):** the function
   `rwFn k M w (x) = GIP_{M,k}(⨁_{l < w} x_{j,i,l})` used for the unrestricted-fan-in lower bound;
   it is a depth-3 `XOR ∘ AND ∘ XOR` formula with `1 + M (k w + k + 1)` gates and input wires
   (`rwFn_eq_formula`, `rwFormulaSize_le`).

## References

- Alexander A. Razborov and Avi Wigderson, *`n^{Ω(log n)}` lower bounds on the size of depth-3
  threshold circuits with AND gates at the bottom*, Inform. Process. Lett. 45(6):303–307, 1993.
- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

namespace PNP.Depth3ThresholdCircuitCore

open scoped BigOperators
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds

/-! ## Section 1: Circuit Syntax and Semantics -/

/-- A literal over variables `V`: the variable `var` with polarity `pol`. The literal is true
exactly when the variable takes the value `pol` (so `pol = false` is a negated variable). -/
structure Lit (V : Type) where
  -- The underlying input variable.
  var : V
  -- The value of `var` that satisfies the literal.
  pol : Bool

/-- Evaluate a literal under an assignment. -/
def Lit.eval {V : Type} (l : Lit V) (a : V → Bool) : Bool :=
  a l.var == l.pol

/-- A literal is true iff the assignment gives its variable the literal's polarity. -/
theorem Lit.eval_eq_true_iff {V : Type} (l : Lit V) (a : V → Bool) :
    l.eval a = true ↔ a l.var = l.pol := by
  simp [Lit.eval]

/-- A bottom `AND` gate of arbitrary fan-in: the conjunction of a list of literals. -/
abbrev AndGate (V : Type) := List (Lit V)

/-- Evaluate a bottom `AND` gate: true iff every literal is true. -/
def AndGate.eval {V : Type} (A : AndGate V) (a : V → Bool) : Bool :=
  A.all fun l => l.eval a

/-- An `AND` gate is true iff every one of its literals is true. -/
theorem AndGate.eval_eq_true_iff {V : Type} (A : AndGate V) (a : V → Bool) :
    A.eval a = true ↔ ∀ l ∈ A, a l.var = l.pol := by
  simp [AndGate.eval, List.all_eq_true, Lit.eval_eq_true_iff]

/-- Two assignments that agree on every literal of `A` give `A` the same value. -/
theorem AndGate.eval_congr {V : Type} (A : AndGate V) (a b : V → Bool)
    (h : ∀ l ∈ A, a l.var = b l.var) : A.eval a = A.eval b := by
  apply Bool.eq_iff_iff.mpr
  rw [AndGate.eval_eq_true_iff, AndGate.eval_eq_true_iff]
  exact ⟨fun ha l hl => (h l hl) ▸ ha l hl, fun hb l hl => (h l hl).symm ▸ hb l hl⟩

/-- A middle symmetric gate: it reads `fanin` bottom `AND` gates and outputs `φ c`, where `c` is
the number of its `AND` inputs that are true. -/
structure MidGate (V : Type) where
  -- Number of bottom `AND` gates feeding this gate.
  fanin : Nat
  -- The bottom `AND` gates feeding this gate.
  ands : Fin fanin → AndGate V
  -- The symmetric output rule, applied to the number of true inputs.
  φ : Nat → Bool

/-- Number of true bottom inputs of a middle gate. -/
def MidGate.count {V : Type} (g : MidGate V) (a : V → Bool) : Nat :=
  (Finset.univ.filter fun i => (g.ands i).eval a = true).card

/-- Evaluate a middle symmetric gate. -/
def MidGate.eval {V : Type} (g : MidGate V) (a : V → Bool) : Bool :=
  g.φ (g.count a)

/-- A middle gate is an unweighted majority-type gate if its rule is `c ↦ (t ≤ c)`. -/
def MidGate.IsMaj {V : Type} (g : MidGate V) : Prop :=
  ∃ t : Nat, g.φ = fun c => decide (t ≤ c)

/-- The number of true inputs never exceeds the fan-in. -/
theorem MidGate.count_le_fanin {V : Type} (g : MidGate V) (a : V → Bool) :
    g.count a ≤ g.fanin := by
  unfold MidGate.count
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `0/1` integer encoding of a Boolean. -/
def boolInt (b : Bool) : Int :=
  if b then 1 else 0

/-- `2 · [b]` equals `1 - sgn b` for the `{±1}` encoding `sgn`. -/
theorem two_mul_boolInt (b : Bool) : 2 * boolInt b = 1 - sgn b := by
  cases b <;> decide

/-- A depth-3 circuit: `s` middle symmetric gates with integer top weights `wt` and top
threshold `θ`. The circuit outputs `true` iff `θ ≤ ∑_j wt_j · [g_j]`. -/
structure Depth3Circuit (V : Type) where
  -- Number of middle gates.
  s : Nat
  -- The middle gates.
  mid : Fin s → MidGate V
  -- Integer weights of the top threshold gate.
  wt : Fin s → Int
  -- Threshold of the top gate.
  θ : Int

/-- The integer linear form computed below the top threshold gate. -/
def Depth3Circuit.linForm {V : Type} (C : Depth3Circuit V) (a : V → Bool) : Int :=
  ∑ j, C.wt j * boolInt ((C.mid j).eval a)

/-- Evaluate a depth-3 circuit. -/
def Depth3Circuit.eval {V : Type} (C : Depth3Circuit V) (a : V → Bool) : Bool :=
  decide (C.θ ≤ C.linForm a)

/-- A circuit computes `f` if it agrees with `f` on every assignment. -/
def Depth3Circuit.Computes {V : Type} (C : Depth3Circuit V) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, C.eval a = f a

/-- Circuit size: number of middle gates plus the total number of bottom gates (bottom gates
feeding different middle gates are counted separately). -/
def Depth3Circuit.size {V : Type} (C : Depth3Circuit V) : Nat :=
  C.s + ∑ j, (C.mid j).fanin

/-- Total top weight `2 ∑ |wt_j| + |1 - 2θ|`, the quantity that controls the discriminator
argument. For unweighted majority at the top it is linear in the number of middle gates. -/
def Depth3Circuit.topWeight {V : Type} (C : Depth3Circuit V) : Nat :=
  2 * ∑ j, (C.wt j).natAbs + (1 - 2 * C.θ).natAbs

/-- Every bottom gate has fan-in at most `d`. -/
def Depth3Circuit.BottomFaninLe {V : Type} (C : Depth3Circuit V) (d : Nat) : Prop :=
  ∀ j a, ((C.mid j).ands a).length ≤ d

/-- The top gate is an unweighted majority-type gate: every weight equals `1`. -/
def Depth3Circuit.IsMajTop {V : Type} (C : Depth3Circuit V) : Prop :=
  ∀ j, C.wt j = 1

/-- `MAJ ∘ MAJ ∘ AND`: unweighted majority-type gates at the top and in the middle. -/
def Depth3Circuit.IsMajMajAnd {V : Type} (C : Depth3Circuit V) : Prop :=
  C.IsMajTop ∧ ∀ j, (C.mid j).IsMaj

/-- Every middle fan-in is at most the circuit size. -/
theorem Depth3Circuit.fanin_le_size {V : Type} (C : Depth3Circuit V) (j : Fin C.s) :
    (C.mid j).fanin ≤ C.size := by
  unfold Depth3Circuit.size
  have : (C.mid j).fanin ≤ ∑ i, (C.mid i).fanin :=
    Finset.single_le_sum (f := fun i => (C.mid i).fanin) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

/-- The total number of bottom gates is at most the circuit size. -/
theorem Depth3Circuit.sum_fanin_le_size {V : Type} (C : Depth3Circuit V) :
    ∑ j, (C.mid j).fanin ≤ C.size := by
  unfold Depth3Circuit.size
  omega

/-- The number of middle gates is at most the circuit size. -/
theorem Depth3Circuit.s_le_size {V : Type} (C : Depth3Circuit V) : C.s ≤ C.size := by
  unfold Depth3Circuit.size
  omega

/-- With unweighted majority at the top and a threshold `0 ≤ θ ≤ s + 1` (any other threshold
makes the top gate constant), the top weight is at most `4 s + 1`. -/
theorem Depth3Circuit.topWeight_le_of_majTop {V : Type} (C : Depth3Circuit V)
    (hmaj : C.IsMajTop) (hθ0 : 0 ≤ C.θ) (hθ1 : C.θ ≤ C.s + 1) :
    C.topWeight ≤ 4 * C.s + 1 := by
  unfold Depth3Circuit.topWeight
  have h1 : ∀ j, (C.wt j).natAbs = 1 := fun j => by rw [hmaj j]; rfl
  have hw : ∑ j, (C.wt j).natAbs = C.s := by
    simp [h1]
  rw [hw]
  have : (1 - 2 * C.θ).natAbs ≤ 2 * C.s + 1 := by omega
  omega

/-! ## Section 2: `GIP` as the Parity of a Count -/

/-- A product of signs equals `(-1)` raised to the number of `true` values. -/
theorem prod_sgn_eq_neg_one_pow {α : Type} (S : Finset α) (g : α → Bool) :
    (∏ a ∈ S, sgn (g a)) = (-1) ^ (S.filter fun a => g a = true).card := by
  classical
  have h : ∀ a ∈ S, sgn (g a) = if g a = true then -1 else 1 := by
    intro a _
    cases g a <;> rfl
  rw [Finset.prod_congr rfl h, Finset.prod_ite]
  simp

/-- `(-1)^c = -1` in `ℤ` iff `c` is odd. -/
theorem neg_one_pow_eq_neg_one_iff (c : Nat) : ((-1 : Int) ^ c = -1) ↔ c % 2 = 1 := by
  rcases Nat.even_or_odd c with hc | hc
  · rw [hc.neg_one_pow]
    have : c % 2 = 0 := Nat.even_iff.mp hc
    omega
  · rw [hc.neg_one_pow]
    have : c % 2 = 1 := Nat.odd_iff.mp hc
    simp [this]

/-- The XOR of `g` over `S` is the parity of the number of `true` values. -/
theorem xorFinset_eq_decide_odd {α : Type} (S : Finset α) (g : α → Bool) :
    xorFinset S g = decide ((S.filter fun a => g a = true).card % 2 = 1) := by
  unfold xorFinset
  rw [prod_sgn_eq_neg_one_pow]
  exact Bool.eq_iff_iff.mpr (by simp [neg_one_pow_eq_neg_one_iff])

/-- Number of coordinates `r < n` at which all `k` parties hold a `1`. -/
def gipCount (k n : Nat) (y : Fin k → Fin n → Bool) : Nat :=
  (Finset.univ.filter fun r : Fin n => ∀ j : Fin k, y j r = true).card

/-- `GIP_{n,k}` is the parity of `gipCount`. -/
theorem gip_eq_decide_odd (k n : Nat) (y : Fin k → Fin n → Bool) :
    gip k n y = decide (gipCount k n y % 2 = 1) := by
  unfold gip gipCount
  rw [xorFinset_eq_decide_odd]
  simp only [List.all_eq_true, List.mem_finRange, forall_const]

/-! ## Section 3: Explicit Depth-3 Circuits for `GIP_{n,k}` -/

/-- The assignment on variables `Fin k × Fin n` induced by a `k`-party input. -/
def nofAssign {k n : Nat} (y : Fin k → Fin n → Bool) : Fin k × Fin n → Bool :=
  fun v => y v.1 v.2

/-- The bottom gate `⋀_{j < k} x_j(r)` of fan-in `k` for coordinate `r`. -/
def gipAnd (k n : Nat) (r : Fin n) : AndGate (Fin k × Fin n) :=
  (List.finRange k).map fun j => ⟨(j, r), true⟩

/-- The bottom gate `gipAnd k n r` is true iff all parties hold a `1` at coordinate `r`. -/
theorem gipAnd_eval (k n : Nat) (r : Fin n) (y : Fin k → Fin n → Bool) :
    (gipAnd k n r).eval (nofAssign y) = true ↔ ∀ j : Fin k, y j r = true := by
  rw [AndGate.eval_eq_true_iff]
  simp [gipAnd, nofAssign]

/-- Every bottom gate `gipAnd k n r` has fan-in exactly `k`. -/
theorem gipAnd_length (k n : Nat) (r : Fin n) : (gipAnd k n r).length = k := by
  simp [gipAnd]

/-- The middle gate reading all `n` bottom gates `gipAnd k n r` with symmetric rule `φ`. -/
def gipMid (k n : Nat) (φ : Nat → Bool) : MidGate (Fin k × Fin n) where
  fanin := n
  ands := gipAnd k n
  φ := φ

/-- The count of `gipMid` is `gipCount`. -/
theorem gipMid_count (k n : Nat) (φ : Nat → Bool) (y : Fin k → Fin n → Bool) :
    (gipMid k n φ).count (nofAssign y) = gipCount k n y := by
  unfold MidGate.count gipCount
  congr 1
  ext r
  simp [gipMid, gipAnd_eval]
  exact Iff.rfl

/-- `MAJ ∘ SYM ∘ AND_k` circuit for `GIP_{n,k}`: one middle parity gate over the `n` bottom
gates, fed into a top gate with weight `1` and threshold `1`. -/
def gipSymCircuit (k n : Nat) : Depth3Circuit (Fin k × Fin n) where
  s := 1
  mid := fun _ => gipMid k n fun c => decide (c % 2 = 1)
  wt := fun _ => 1
  θ := 1

/-- The circuit `gipSymCircuit k n` computes `GIP_{n,k}`. -/
theorem gipSymCircuit_computes (k n : Nat) (y : Fin k → Fin n → Bool) :
    (gipSymCircuit k n).eval (nofAssign y) = gip k n y := by
  rw [gip_eq_decide_odd]
  show decide ((1 : Int) ≤ ∑ _j : Fin 1,
    (1 : Int) * boolInt ((gipMid k n fun c => decide (c % 2 = 1)).eval (nofAssign y))) = _
  simp only [MidGate.eval, gipMid_count, Fin.sum_univ_one, one_mul]
  by_cases h : gipCount k n y % 2 = 1 <;> simp [h, boolInt, gipMid]

/-- `gipSymCircuit k n` has bottom fan-in `k`, unweighted top, and size `n + 1`. -/
theorem gipSymCircuit_shape (k n : Nat) :
    (gipSymCircuit k n).BottomFaninLe k ∧ (gipSymCircuit k n).IsMajTop ∧
      (gipSymCircuit k n).size = n + 1 ∧ (gipSymCircuit k n).topWeight = 3 := by
  refine ⟨fun _ r => (gipAnd_length k n r).le, fun _ => rfl, ?_, ?_⟩
  · show 1 + ∑ _j : Fin 1, n = n + 1
    simp [Nat.add_comm]
  · show 2 * ∑ _j : Fin 1, ((1 : Int)).natAbs + (1 - 2 * (1 : Int)).natAbs = 3
    simp

/-- Alternating sums: `∑_{t < c} (-1)^t` is `1` for odd `c` and `0` for even `c`. -/
theorem sum_range_neg_one_pow (c : Nat) :
    (∑ t ∈ Finset.range c, (-1 : Int) ^ t) = if c % 2 = 1 then 1 else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd c with hc | hc
      · have h0 : c % 2 = 0 := Nat.even_iff.mp hc
        have h1 : (c + 1) % 2 = 1 := by omega
        simp [h0, h1, hc.neg_one_pow]
      · have h0 : c % 2 = 1 := Nat.odd_iff.mp hc
        have h1 : (c + 1) % 2 = 0 := by omega
        simp [h0, h1, hc.neg_one_pow]

/-- For `c ≤ n`, the alternating indicator sum `∑_{t < n} (-1)^t [t + 1 ≤ c]` equals the parity
of `c`. -/
theorem sum_fin_alt_indicator {n c : Nat} (hc : c ≤ n) :
    (∑ t : Fin n, (-1 : Int) ^ t.val * boolInt (decide (t.val + 1 ≤ c))) =
      if c % 2 = 1 then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (-1 : Int) ^ t * boolInt (decide (t + 1 ≤ c))) n]
  have h : ∀ t ∈ Finset.range n,
      (-1 : Int) ^ t * boolInt (decide (t + 1 ≤ c)) = if t < c then (-1 : Int) ^ t else 0 := by
    intro t _
    by_cases ht : t < c
    · have : t + 1 ≤ c := ht
      simp [ht, this, boolInt]
    · have : ¬ t + 1 ≤ c := by omega
      simp [ht, this, boolInt]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  have hfil : (Finset.range n).filter (fun t => t < c) = Finset.range c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfil, sum_range_neg_one_pow]

/-- `THR ∘ MAJ ∘ AND_k` circuit for `GIP_{n,k}`: middle gate `t` is the majority-type gate
`[count ≥ t + 1]`, the top gate has weights `(-1)^t` and threshold `1`. -/
def gipMajCircuit (k n : Nat) : Depth3Circuit (Fin k × Fin n) where
  s := n
  mid := fun t => gipMid k n fun c => decide (t.val + 1 ≤ c)
  wt := fun t => (-1) ^ t.val
  θ := 1

/-- The circuit `gipMajCircuit k n` computes `GIP_{n,k}`. -/
theorem gipMajCircuit_computes (k n : Nat) (y : Fin k → Fin n → Bool) :
    (gipMajCircuit k n).eval (nofAssign y) = gip k n y := by
  rw [gip_eq_decide_odd]
  have hle : gipCount k n y ≤ n := by
    unfold gipCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  show decide ((1 : Int) ≤ ∑ t : Fin n, (-1 : Int) ^ t.val *
    boolInt ((gipMid k n fun c => decide (t.val + 1 ≤ c)).eval (nofAssign y))) = _
  have hgm : ∀ t : Fin n, (gipMid k n fun c => decide (t.val + 1 ≤ c)).eval (nofAssign y) =
      decide (t.val + 1 ≤ gipCount k n y) := fun t => by
    rw [MidGate.eval, gipMid_count]
    rfl
  simp only [hgm]
  rw [sum_fin_alt_indicator hle]
  by_cases h : gipCount k n y % 2 = 1 <;> simp [h]

/-- `gipMajCircuit k n` has bottom fan-in `k`, majority-type middle gates, top weight
`2 n + 1`, and size `n + n²`. -/
theorem gipMajCircuit_shape (k n : Nat) :
    (gipMajCircuit k n).BottomFaninLe k ∧ (∀ t, ((gipMajCircuit k n).mid t).IsMaj) ∧
      (gipMajCircuit k n).size = n + n * n ∧ (gipMajCircuit k n).topWeight = 2 * n + 1 := by
  refine ⟨fun _ r => (gipAnd_length k n r).le, fun t => ⟨t.val + 1, rfl⟩, ?_, ?_⟩
  · show n + ∑ _t : Fin n, n = n + n * n
    simp
  · show 2 * ∑ t : Fin n, ((-1 : Int) ^ t.val).natAbs + (1 - 2 * (1 : Int)).natAbs = 2 * n + 1
    simp [Int.natAbs_pow]

/-! ## Section 4: The Block-Composed Function `GIP ∘ XOR` -/

/-- The block-composed function on variables `Fin k × Fin M × Fin w`: each party `j` receives
`M` bits, bit `i` being the XOR of the block `x_{j,i,0}, ..., x_{j,i,w-1}`, and the output is
`GIP_{M,k}` of these bits. -/
def rwFn (k M w : Nat) (x : Fin k × Fin M × Fin w → Bool) : Bool :=
  gip k M fun j i => xorFinset (Finset.univ : Finset (Fin w)) fun l => x (j, i, l)

/-- `rwFn` is literally a depth-3 `XOR ∘ AND ∘ XOR` formula:
`⨁_{i < M} ⋀_{j < k} ⨁_{l < w} x_{j,i,l}`. -/
theorem rwFn_eq_formula (k M w : Nat) (x : Fin k × Fin M × Fin w → Bool) :
    rwFn k M w x =
      xorFinset (Finset.univ : Finset (Fin M)) fun i =>
        (List.finRange k).all fun j => xorFinset (Finset.univ : Finset (Fin w)) fun l => x (j, i, l) :=
  rfl

/-- Gate count of the `XOR ∘ AND ∘ XOR` formula for `rwFn k M w`: one top XOR gate, `M` `AND`
gates, `M k` inner XOR gates, and `M k w` input wires into them. -/
def rwFormulaSize (k M w : Nat) : Nat :=
  1 + M + M * k + M * k * w

/-- The formula size of `rwFn k M w` is polynomial in the number `k M w` of variables. -/
theorem rwFormulaSize_le (k M w : Nat) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    rwFormulaSize k M w ≤ 1 + 3 * (k * M * w) := by
  unfold rwFormulaSize
  have h1 : M ≤ k * M * w := by
    calc M = 1 * M * 1 := by ring
      _ ≤ k * M * w := Nat.mul_le_mul (Nat.mul_le_mul_right M hk) hw
  have h2 : M * k ≤ k * M * w := by
    calc M * k = k * M * 1 := by ring
      _ ≤ k * M * w := Nat.mul_le_mul_left _ hw
  have h3 : M * k * w = k * M * w := by ring
  omega

end PNP.Depth3ThresholdCircuitCore
