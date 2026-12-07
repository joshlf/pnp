/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThresholdGateRestrictionCore

/-!
# Bottom-Layer Wire Elimination for Arbitrary-Weight Threshold Circuits

This module formalizes the *wire-elimination* step of Impagliazzo, Paturi, and Saks (*Size-depth
tradeoffs for threshold circuits*, STOC 1993 pp. 196–204; *SIAM J. Comput.* 26(3):693–707,
1997). The step removes the bottom layer of an arbitrary-weight threshold circuit after a
restriction has made every bottom gate trivial.

1. **Collapse under a restriction (`Section 1`).** Let `σ : Fin n → Lit m` be a restriction, and
   suppose that every depth-one gate of `C`, read on `σ`-substituted inputs, equals a literal
   (a constant, `y_j`, or `¬y_j`). Then `collapseRestrict` rewires `C` into a circuit over the
   `m` free variables in which each such gate is replaced by its literal. Literals are
   absorbed into thresholds, so the rewiring never adds wires (`collapseRestrict_wires_le`).
   Every surviving gate computes what it computed before (`collapseRestrict_gateVal`), and
   every surviving gate loses at least one level of depth (`collapseRestrict_gateDepth`).
   Hence the whole circuit drops from depth `d` to depth at most `d - 1`
   (`collapseRestrict_depth`).
2. **Fan-in counting and single-gate fixing (`Section 2`).** In a circuit with `W` wires, at
   most `W / k` gates have fan-in at least `k` (`card_high_fanin_mul_le`). A threshold function
   with integer weights `W_i` becomes constant on a subcube once the fixed coordinates carry at
   least as much absolute weight as the free ones (`threshold_fixable_of_half_weight`): one of
   the two extreme fixings (all coordinates pushed up, or all pushed down) decides the gate.
3. **The one-step reduction (`Section 3`).** `IPSLayerCollapse c e` is a named proposition.
   It states the bottom-layer restriction lemma that drives the IPS induction: every circuit of
   depth at least two, with `n` inputs and `W` wires, admits a parity restriction leaving `m`
   free variables with `n ^ (e + 1) ≤ m * (c * (W + n)) ^ e`, under which every depth-one gate
   becomes a literal. From this hypothesis, `ips_bottom_layer_collapse_restriction` turns any
   depth-`d` circuit for `PARITY_n ⊕ b` into a depth-`(d - 1)` circuit for `PARITY_m ⊕ b'`
   with no more wires. The collapse machinery itself (`collapse_step_parity`) holds
   unconditionally for any restriction and literal witnesses.

## Scope

The random-restriction lemma of Impagliazzo–Paturi–Saks for arbitrary weights rests on
Littlewood–Offord-type anti-concentration. This module does not prove it; it enters only as the
explicit hypothesis `IPSLayerCollapse c e` in `Section 3`. Everything else here is proved
outright: the restriction and collapse semantics, the depth drop, the wire monotonicity, the
fan-in counting, and the half-weight fixing lemma.

## Attribution and Prior Art

The wire-elimination strategy is due to Impagliazzo, Paturi, and Saks (STOC 1993 /
*SIAM J. Comput.* 1997). The half-weight extreme-fixing argument is the elementary convexity
observation underlying their treatment of single threshold gates. Related Lean 4 work on
threshold circuits appears in `cslib-community/cslib-frontier`
(`Computability/Circuit/Boolean/TC0/*`).

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.IPSWireEliminationSwitching

open PNP.ThresholdGateRestrictionCore

/-! ## Section 1: Collapsing the Bottom Layer under a Restriction -/

section Collapse

variable {n m : Nat}

/-- The source map that simultaneously applies the restriction `σ` to the inputs and replaces
each earlier gate `k` with `lits k = some l` by the literal `l`. Gate `j` only rewrites
references to gates `k < j`, so dangling references stay dangling. -/
def collapseMap (σ : Fin n → Lit m) (lits : Nat → Option (Lit m)) (j : Nat) :
    Src n → Src m ⊕ Lit m
  | .input i => .inr (σ i)
  | .gate k =>
    if k < j then
      match lits k with
      | some l => .inr l
      | none => .inl (.gate k)
    else .inl (.gate k)

/-- Restrict the inputs of `C` by `σ` and collapse every gate `k` with `lits k = some l` to the
literal `l`. -/
def collapseRestrict (C : Circuit n) (σ : Fin n → Lit m) (lits : Nat → Option (Lit m)) :
    Circuit m :=
  rewire (collapseMap σ lits) C

/-- The literal witnesses `lits` are *valid* for `C` and `σ` if (i) only depth-one gates
receive a literal, (ii) every depth-one gate receives one, and (iii) each literal agrees with
its gate on all `σ`-substituted inputs. -/
structure CollapseWitness (C : Circuit n) (σ : Fin n → Lit m) (lits : Nat → Option (Lit m)) :
    Prop where
  -- Only depth-one gates are collapsed.
  depth_one : ∀ k l, lits k = some l → C.gateDepth k = 1
  -- Every depth-one gate is collapsed.
  complete : ∀ k < C.gates.length, C.gateDepth k = 1 → (lits k).isSome
  -- Each literal computes its gate on restricted inputs.
  agree : ∀ k l, lits k = some l → ∀ y, C.gateVal k (Lit.subst σ y) = l.eval y

/-- Collapsing never adds wires. -/
theorem collapseRestrict_wires_le (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) : (collapseRestrict C σ lits).wires ≤ C.wires :=
  rewire_wires_le _ C

/-- Collapsing keeps the number of gates. -/
theorem collapseRestrict_size (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) : (collapseRestrict C σ lits).size = C.size :=
  rewire_size _ C

/-- Collapsing keeps the gate count, as a statement about gate lists. -/
theorem collapseRestrict_length (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) :
    (collapseRestrict C σ lits).gates.length = C.gates.length :=
  rewire_size _ C

/-- **Collapse semantics.** Every uncollapsed gate of `collapseRestrict C σ lits` computes, on
`y`, the value of the same gate of `C` on `σ`-substituted inputs. -/
theorem collapseRestrict_gateVal (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) (hw : CollapseWitness C σ lits) (y : Fin m → Bool) :
    ∀ j < C.gates.length, lits j = none →
      (collapseRestrict C σ lits).gateVal j y = C.gateVal j (Lit.subst σ y) := by
  apply rewire_gateVal C (collapseMap σ lits) (Lit.subst σ y) y (fun j => lits j = none)
  intro j _ _ p _ vals' hlen hagree
  rcases p with ⟨s, w⟩
  cases s with
  | input i => rfl
  | gate k =>
    show srcVal _ _ (Src.gate k) = targetVal y vals' (collapseMap σ lits j (Src.gate k))
    rw [srcVal_take]
    simp only [collapseMap]
    by_cases hk : k < j
    · simp only [hk, ite_true]
      cases hl : lits k with
      | some l =>
        simp only [targetVal]
        exact hw.agree k l hl y
      | none =>
        simp only [targetVal, srcVal]
        rw [hagree k hk hl]
        rfl
    · have hk' : vals'.length ≤ k := by omega
      simp [hk, targetVal, srcVal, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk']

/-- Every wire of a rewired gate comes from a wire of the original gate. -/
theorem mem_rewireGate_wires {φ : Src n → Src m ⊕ Lit m} {g : Gate n} {q : Src m × Int}
    (hq : q ∈ (rewireGate φ g).wires) :
    ∃ p ∈ g.wires, (rewireWire (φ p.1) p.2).1 = some q :=
  List.mem_filterMap.mp hq

/-- A wire produced from a literal target always reads an input. -/
theorem rewireWire_inr_input {l : Lit m} {w : Int} {q : Src m × Int}
    (h : (rewireWire (.inr l) w).1 = some q) : ∃ i, q.1 = Src.input i := by
  cases l with
  | const b => simp [rewireWire] at h
  | pos j => simp only [rewireWire, Option.some.injEq] at h; exact ⟨j, by rw [← h]⟩
  | neg j => simp only [rewireWire, Option.some.injEq] at h; exact ⟨j, by rw [← h]⟩

/-- **Collapse lowers depth.** Every uncollapsed gate loses at least one level of depth. -/
theorem collapseRestrict_gateDepth (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) (hw : CollapseWitness C σ lits) :
    ∀ j < C.gates.length, lits j = none →
      (collapseRestrict C σ lits).gateDepth j + 1 ≤ C.gateDepth j := by
  have hlen := collapseRestrict_length C σ lits
  have key := scanGates_sim (fun ds g => g.depthWith ds) (fun ds g => g.depthWith ds)
    C.gates (collapseRestrict C σ lits).gates hlen 0 0
    (fun i a b => i < C.gates.length → lits i = none → b + 1 ≤ a) ?_
  · intro j hj hl
    exact key j hj hj hl
  · intro j hj ih _ hl
    -- The old depth of gate `j` is at least two.
    have hold : 2 ≤ C.gateDepth j := by
      have h1 := gateDepth_pos C hj
      by_contra hcon
      have h2 : C.gateDepth j = 1 := by omega
      have := hw.complete j hj h2
      rw [hl] at this
      simp at this
    have holdEq : C.gateDepth j = C.gates[j].depthWith ((depthVals C.gates).take j) :=
      gateDepth_eq C hj
    change (collapseRestrict C σ lits).gates[j].depthWith
        ((depthVals (collapseRestrict C σ lits).gates).take j) + 1 ≤
      C.gates[j].depthWith ((depthVals C.gates).take j)
    rw [← holdEq]
    unfold collapseRestrict
    rw [rewire_gate _ C j hj]
    unfold Gate.depthWith
    have hbound : ((rewireGate (collapseMap σ lits j) C.gates[j]).wires.map
        fun p => srcDepth ((depthVals (rewire (collapseMap σ lits) C).gates).take j) p.1).foldr
          max 0 ≤ C.gateDepth j - 2 := by
      apply foldr_max_le
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p, hp, hpq⟩ := mem_rewireGate_wires hq
      rcases p with ⟨s, w⟩
      cases s with
      | input i =>
        obtain ⟨i', hi'⟩ := rewireWire_inr_input hpq
        rw [hi']; exact Nat.zero_le _
      | gate k =>
        by_cases hk : k < j
        · cases hlk : lits k with
          | some l =>
            have hpq' : (rewireWire (.inr l) w).1 = some q := by
              simpa [collapseMap, hk, hlk] using hpq
            obtain ⟨i', hi'⟩ := rewireWire_inr_input hpq'
            rw [hi']; exact Nat.zero_le _
          | none =>
            have hq' : q = (Src.gate k, w) := by
              simp [collapseMap, hk, hlk, rewireWire] at hpq
              exact hpq.symm
            rw [hq', srcDepth_take]
            simp only [hk, ite_true]
            have hkl : k < C.gates.length := Nat.lt_trans hk hj
            have hrec := ih k hk hkl hlk
            have hsrc := gateDepth_src_lt C hj hp hk
            change (depthVals (rewire (collapseMap σ lits) C).gates).getD k 0 + 1 ≤
              C.gateDepth k at hrec
            change (depthVals (rewire (collapseMap σ lits) C).gates).getD k 0 ≤ C.gateDepth j - 2
            omega
        · have hq' : q = (Src.gate k, w) := by
            simp [collapseMap, hk, rewireWire] at hpq
            exact hpq.symm
          rw [hq', srcDepth_take]
          simp [hk]
    omega

/-- **Collapse lowers circuit depth.** If the output gate is not collapsed, the collapsed
circuit has depth at most `C.depth - 1`. -/
theorem collapseRestrict_depth (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) (hw : CollapseWitness C σ lits)
    (hout : C.out < C.gates.length) (hl : lits C.out = none) :
    (collapseRestrict C σ lits).depth + 1 ≤ C.depth :=
  collapseRestrict_gateDepth C σ lits hw C.out hout hl

/-- **Collapse semantics for the output.** If the output gate is not collapsed, the collapsed
circuit computes `C ∘ σ`. -/
theorem collapseRestrict_eval (C : Circuit n) (σ : Fin n → Lit m)
    (lits : Nat → Option (Lit m)) (hw : CollapseWitness C σ lits)
    (hout : C.out < C.gates.length) (hl : lits C.out = none) (y : Fin m → Bool) :
    (collapseRestrict C σ lits).eval y = C.eval (Lit.subst σ y) :=
  collapseRestrict_gateVal C σ lits hw y C.out hout hl

/-- **Unconditional collapse step for `PARITY`.** Let `C` compute `PARITY_n ⊕ b` with depth
`d ≥ 2`, and let `σ` be a parity restriction leaving `m` free variables. If every depth-one gate
of `C` becomes a literal under `σ`, then some circuit over the `m` free variables computes
`PARITY_m ⊕ b'`, has depth at most `d - 1`, and has no more wires than `C`. -/
theorem collapse_step_parity (C : Circuit n) (b : Bool) (hC : ∀ x, C.eval x = xor (parity x) b)
    (hd : 2 ≤ C.depth) (σ : Fin n → Lit m) (hσ : IsParityRestriction σ)
    (hlit : ∀ k < C.gates.length, C.gateDepth k = 1 →
      ∃ l : Lit m, ∀ y, C.gateVal k (Lit.subst σ y) = l.eval y) :
    ∃ (C' : Circuit m) (b' : Bool), C'.depth + 1 ≤ C.depth ∧ C'.wires ≤ C.wires ∧
      ∀ y, C'.eval y = xor (parity y) b' := by
  classical
  let lits : Nat → Option (Lit m) := fun k =>
    if h : k < C.gates.length ∧ C.gateDepth k = 1 then some (Classical.choose (hlit k h.1 h.2))
    else none
  have hw : CollapseWitness C σ lits := by
    refine ⟨?_, ?_, ?_⟩
    · intro k l hkl
      simp only [lits] at hkl
      split_ifs at hkl with h
      exact h.2
    · intro k hk hdk
      simp [lits, hk, hdk]
    · intro k l hkl y
      simp only [lits] at hkl
      split_ifs at hkl with h
      cases hkl
      exact Classical.choose_spec (hlit k h.1 h.2) y
  have hout : C.out < C.gates.length := by
    by_contra hcon
    rw [Nat.not_lt] at hcon
    have : C.depth = 0 := by
      unfold Circuit.depth
      simp [List.getD_eq_getElem?_getD, depthVals, length_scanGates, hcon]
    omega
  have hl : lits C.out = none := by
    have : ¬ C.gateDepth C.out = 1 := by
      change ¬ C.depth = 1; omega
    simp [lits, this]
  refine ⟨collapseRestrict C σ lits, xor (decide (restrictionBias σ = 1)) b,
    collapseRestrict_depth C σ lits hw hout hl, collapseRestrict_wires_le C σ lits, ?_⟩
  intro y
  rw [collapseRestrict_eval C σ lits hw hout hl y, hC, parity_restrict σ hσ]
  cases decide (restrictionBias σ = 1) <;> cases parity y <;> cases b <;> rfl

end Collapse

/-! ## Section 2: Fan-In Counting and Single-Gate Half-Weight Fixing -/

section Counting

variable {n : Nat}

/-- **Fan-in counting.** In any gate list, (number of gates of fan-in `≥ k`) `* k` is at most
the total number of wires. -/
theorem high_fanin_mul_le (gs : List (Gate n)) (k : Nat) :
    (gs.filter fun g => decide (k ≤ g.wires.length)).length * k ≤
      (gs.map fun g => g.wires.length).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases h : k ≤ g.wires.length
    · simp only [List.filter_cons, h, decide_true, ite_true, List.length_cons, List.map_cons,
        List.sum_cons]
      rw [Nat.succ_mul]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      omega

/-- **Fan-in counting for circuits (`card_high_fanin_mul_le`).** A circuit with `W` wires has
at most `W / k` gates of fan-in at least `k`. -/
theorem card_high_fanin_mul_le (C : Circuit n) (k : Nat) :
    (C.gates.filter fun g => decide (k ≤ g.wires.length)).length * k ≤ C.wires :=
  high_fanin_mul_le C.gates k

/-- The linear form `∑ᵢ Wᵢ xᵢ` with integer weights. -/
def linForm (W : Fin n → Int) (x : Fin n → Bool) : Int :=
  ∑ i, if x i then W i else 0

/-- Keep the coordinates in `F` from `x` and fix the remaining coordinates to `α`. -/
def fixOutside (α : Fin n → Bool) (F : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ F then x i else α i

/-- Splitting the linear form of a partially fixed input into its free and fixed parts. -/
theorem linForm_fixOutside (W : Fin n → Int) (α : Fin n → Bool) (F : Finset (Fin n))
    (x : Fin n → Bool) :
    linForm W (fixOutside α F x) =
      (∑ i ∈ F, if x i then W i else 0) + ∑ i ∈ Fᶜ, if α i then W i else 0 := by
  unfold linForm fixOutside
  rw [← Finset.sum_add_sum_compl F]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_compl.mp hi]

/-- A single weighted bit lies between `min w 0` and `max w 0`. -/
theorem bit_bounds (b : Bool) (w : Int) :
    min w 0 ≤ (if b then w else 0) ∧ (if b then w else 0) ≤ max w 0 := by
  cases b <;> simp

/-- Absolute value as the spread between the positive and negative parts. -/
theorem abs_eq_max_sub_min (w : Int) : |w| = max w 0 - min w 0 := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h, max_eq_left h, min_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_right h, min_eq_left h]; ring

/-- **Half-weight fixing lemma (`threshold_fixable_of_half_weight`).** Let `f(x) = [θ ≤ ∑ Wᵢ xᵢ]`
be an arbitrary-weight threshold function, and let `F` be a set of coordinates. If the
absolute weight on `F` is at most the absolute weight off `F`, then some fixing `α` of the
coordinates outside `F` makes `f` constant on the subcube of free coordinates `F`. Either the
all-up fixing (`xᵢ := [Wᵢ > 0]`) or the all-down fixing (`xᵢ := [Wᵢ < 0]`) works. -/
theorem threshold_fixable_of_half_weight (W : Fin n → Int) (θ : Int) (F : Finset (Fin n))
    (hF : ∑ i ∈ F, |W i| ≤ ∑ i ∈ Fᶜ, |W i|) :
    ∃ (α : Fin n → Bool) (c : Bool), ∀ x, decide (θ ≤ linForm W (fixOutside α F x)) = c := by
  have hA : ∀ x : Fin n → Bool,
      ∑ i ∈ F, min (W i) 0 ≤ ∑ i ∈ F, (if x i then W i else 0) ∧
        ∑ i ∈ F, (if x i then W i else 0) ≤ ∑ i ∈ F, max (W i) 0 := fun x =>
    ⟨Finset.sum_le_sum fun i _ => (bit_bounds _ _).1,
      Finset.sum_le_sum fun i _ => (bit_bounds _ _).2⟩
  have hup : ∑ i ∈ Fᶜ, (if decide (0 < W i) then W i else 0) = ∑ i ∈ Fᶜ, max (W i) 0 :=
    Finset.sum_congr rfl fun i _ => by by_cases h : 0 < W i <;> simp [h] <;> omega
  have hdown : ∑ i ∈ Fᶜ, (if decide (W i < 0) then W i else 0) = ∑ i ∈ Fᶜ, min (W i) 0 :=
    Finset.sum_congr rfl fun i _ => by by_cases h : W i < 0 <;> simp [h] <;> omega
  have h1 : ∑ i ∈ F, |W i| = ∑ i ∈ F, max (W i) 0 - ∑ i ∈ F, min (W i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_eq_max_sub_min _
  have h2 : ∑ i ∈ Fᶜ, |W i| = ∑ i ∈ Fᶜ, max (W i) 0 - ∑ i ∈ Fᶜ, min (W i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_eq_max_sub_min _
  by_cases hc1 : θ ≤ ∑ i ∈ Fᶜ, max (W i) 0 + ∑ i ∈ F, min (W i) 0
  · refine ⟨fun i => decide (0 < W i), true, fun x => ?_⟩
    rw [linForm_fixOutside, hup]
    have := (hA x).1
    simp only [decide_eq_true_eq]
    linarith
  · by_cases hc2 : ∑ i ∈ Fᶜ, min (W i) 0 + ∑ i ∈ F, max (W i) 0 < θ
    · refine ⟨fun i => decide (W i < 0), false, fun x => ?_⟩
      rw [linForm_fixOutside, hdown]
      have := (hA x).2
      simp only [decide_eq_false_iff_not, not_le]
      linarith
    · exfalso
      rw [not_le] at hc1
      rw [not_lt] at hc2
      linarith

/-- The effective weight of input `i` in a wire list: the sum of the weights of all wires from
`x_i`. Wires from gates contribute nothing. -/
def effWeight (ps : List (Src n × Int)) (i : Fin n) : Int :=
  (ps.map fun p => if p.1 = Src.input i then p.2 else 0).sum

/-- If every non-input source reads `false`, the weighted sum of a wire list is the linear form
of its effective weights. -/
theorem wsum_eq_linForm (v : Src n → Bool) (x : Fin n → Bool) (ps : List (Src n × Int))
    (hin : ∀ i, v (Src.input i) = x i)
    (hgate : ∀ p ∈ ps, ∀ k, p.1 = Src.gate k → v p.1 = false) :
    wsum v ps = linForm (effWeight ps) x := by
  induction ps with
  | nil => simp [linForm, effWeight]
  | cons p ps ih =>
    rw [wsum_cons, ih (fun q hq k hk => hgate q (List.mem_cons_of_mem p hq) k hk)]
    unfold linForm effWeight
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ i, (if x i then (if p.1 = Src.input i then p.2 else 0) +
        (ps.map fun q => if q.1 = Src.input i then q.2 else 0).sum else 0) =
        (if x i then (if p.1 = Src.input i then p.2 else 0) else 0) +
        (if x i then (ps.map fun q => if q.1 = Src.input i then q.2 else 0).sum else 0) := by
      intro i; split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    rcases p with ⟨s, w⟩
    cases s with
    | input j =>
      rw [hin j]
      simp only
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : (Src.input j : Src n) ≠ Src.input i := fun h => hij (Src.input.inj h).symm
        simp [this]
      · simp
    | gate k =>
      rw [hgate _ List.mem_cons_self k rfl]
      simp

end Counting

/-! ## Section 3: The IPS Layer-Collapse Hypothesis and the One-Step Reduction -/

section OneStep

variable {n m : Nat}

/-- A parity restriction leaves at most as many free variables as there are inputs. -/
theorem isParityRestriction_le {σ : Fin n → Lit m} (hσ : IsParityRestriction σ) : m ≤ n := by
  classical
  have hex : ∀ j : Fin m, ∃ i, (σ i).var = some j := fun j => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hσ j)
    have hmem : i ∈ Finset.univ.filter fun i => (σ i).var = some j := by
      rw [hi]; exact Finset.mem_singleton_self i
    exact ⟨i, (Finset.mem_filter.mp hmem).2⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun a b h => by
    have ha := hf a
    rw [h, hf b] at ha
    exact (Option.some.inj ha).symm
  simpa using Fintype.card_le_of_injective f hinj

/-- **The IPS layer-collapse hypothesis `IPSLayerCollapse c e`.** For every circuit `C` of depth
at least two, with `n` inputs and `W = C.wires` wires, there is a parity restriction
`σ : Fin n → Lit m` with `n ^ (e + 1) ≤ m * (c * (W + n)) ^ e`. In other words, `σ` leaves at
least `n / (c * (W / n + 1)) ^ e` free variables, and under `σ` every depth-one gate of `C`
equals a literal. This is the form of the bottom-layer random-restriction lemma used in the
Impagliazzo–Paturi–Saks induction. The exponent `e` measures the polynomial loss in the
average fan-out `W / n` per eliminated layer (`e = 2` gives their base `θ = 3`). This module
states it as a hypothesis and does not prove it. -/
def IPSLayerCollapse (c e : Nat) : Prop :=
  ∀ (n : Nat) (C : Circuit n), 2 ≤ C.depth →
    ∃ (m : Nat) (σ : Fin n → Lit m), IsParityRestriction σ ∧
      n ^ (e + 1) ≤ m * (c * (C.wires + n)) ^ e ∧
      ∀ k < C.gates.length, C.gateDepth k = 1 →
        ∃ l : Lit m, ∀ y, C.gateVal k (Lit.subst σ y) = l.eval y

/-- **One-step IPS wire elimination (`ips_bottom_layer_collapse_restriction`), conditional on
`IPSLayerCollapse c e`.** Every depth-`d` (`d ≥ 2`) arbitrary-weight threshold circuit for
`PARITY_n ⊕ b` with `W` wires yields a circuit for `PARITY_m ⊕ b'` on `m` variables. The new
circuit has depth at most `d - 1` and at most `W` wires, where `m ≤ n` and
`n ^ (e + 1) ≤ m * (c * (W + n)) ^ e`. -/
theorem ips_bottom_layer_collapse_restriction {c e : Nat} (hIPS : IPSLayerCollapse c e)
    (C : Circuit n) (b : Bool) (hC : ∀ x, C.eval x = xor (parity x) b) (hd : 2 ≤ C.depth) :
    ∃ (m : Nat) (C' : Circuit m) (b' : Bool), m ≤ n ∧
      n ^ (e + 1) ≤ m * (c * (C.wires + n)) ^ e ∧
      C'.depth + 1 ≤ C.depth ∧ C'.wires ≤ C.wires ∧ ∀ y, C'.eval y = xor (parity y) b' := by
  obtain ⟨m, σ, hσ, hm, hlit⟩ := hIPS n C hd
  obtain ⟨C', b', hdep, hwires, heval⟩ := collapse_step_parity C b hC hd σ hσ hlit
  exact ⟨m, C', b', isParityRestriction_le hσ, hm, hdep, hwires, heval⟩

end OneStep

end PNP.IPSWireEliminationSwitching
