/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSSuperlinearTC0WireLowerBound
import PNP.TC0AmplificationAndFrontierAtlas

/-!
# Wires versus Gates in Arbitrary-Weight `TC⁰`: The Impagliazzo–Paturi–Saks Frontier Atlas

This module combines the threshold-circuit wire development (`PNP.ThresholdGateRestrictionCore`,
`PNP.IPSWireEliminationSwitching`, `PNP.IPSSuperlinearTC0WireLowerBound`) with the
Allender–Koucký amplification results (`PNP.AllenderKouckyTC0Amplification`,
`PNP.TC0SizeHierarchyCore`, `PNP.TC0AmplificationAndFrontierAtlas`).

1. **From `PARITY` to the `S_5` word problem (`Section 1`).** Fix the transposition
   `τ = (0 1) ∈ S_5`. Substituting the 7-bit code of `τ` or of the identity for each input bit
   is a projection `s5Proj n : Fin (7 * n) → Lit n`, and it maps `PARITY_n` onto
   `wordProblemS5Word` (`wordProblemS5Word_s5Proj`). Restrictions never increase depth
   (`restrict_depth_le`) or wires. Hence every lower bound for `PARITY` in the arbitrary-weight
   circuit model transfers to `wordProblemS5Word` on `7 n` bits.
   Unconditionally, such circuits need depth at least two and at least `n` wires
   (`s5_word_circuit_unconditional_bounds`). Under `IPSLayerCollapse c e`, they obey the
   depth-dependent bound `n ^ (θ ^ d) ≤ (c * (W + n)) ^ (θ ^ d - 1)`
   (`s5_word_wire_lb_of_layer_collapse`).
2. **Gates versus wires at depth two (`Section 2`).** `PARITY_n` has a depth-two circuit with
   `n + 1` gates. Every layered depth-two circuit for it satisfies `n² ≤ 4 · gates · wires`,
   unconditionally. Under the layer-collapse hypothesis, every depth-two circuit also satisfies
   `n ^ (e + 1) ≤ (c * (W + n)) ^ e` (`gates_vs_wires_depth2_dichotomy`).
3. **The quantifier chasm (`Section 3`).** The Impagliazzo–Paturi–Saks method yields, at each
   depth `d`, a wire exponent `1 + 1 / t(d)` with `t(d) = θ ^ d - 1`, and `t(d)` is unbounded
   (`ips_exponent_unbounded`). Allender–Koucký need one depth-independent `t` to separate
   `TC⁰` from `NC¹`. `ips_vs_allender_koucky_quantifier_chasm` places these side by side:
   the conditional `∀ d ∃ t(d)` bound, the divergence of `t(d)`, the Allender–Koucký
   implication from any `∃ t ∀ d` wire lower bound for `wordProblemS5Word` or `bfvpWord` to
   `InTC0Wires ⊊ InNC1`, and the published profile gap
   (`depth_dependent_eps_vs_depth_independent_eps_gap`).
4. **The atlas (`Section 4`).** `tc0_wire_vs_gate_frontier_atlas` collects the unconditional
   results, including the `O(n^{3/2})`-wire depth-three `PARITY` circuit
   (`parity_depth3_wire_ub`).

## Scope

Every statement that mentions `IPSLayerCollapse c e` is conditional on that named proposition
(the Impagliazzo–Paturi–Saks bottom-layer restriction lemma), which is not proved in this
development. All other statements are unconditional. The transfer to `wordProblemS5Word` is
carried out in the arbitrary-weight model of `PNP.ThresholdGateRestrictionCore` (inputs
`Fin (7 * n) → Bool`). It is not translated into the polynomial-weight `TC0Circuit` model
behind `InTC0Wires`.

## Attribution and Prior Art

Impagliazzo–Paturi–Saks (STOC 1993 / *SIAM J. Comput.* 26(3):693–707, 1997); Allender–Koucký
(*CCC 2008* / *J. ACM* 57(3), 2010); Barrington (*JCSS* 1989) for the `S_5` word problem.
Related Lean 4 work on threshold circuits appears in `cslib-community/cslib-frontier`
(`Computability/Circuit/Boolean/TC0/*`).

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.TC0WireVsGateFrontierAtlas

open PNP.ThresholdGateRestrictionCore
open PNP.IPSWireEliminationSwitching
open PNP.IPSSuperlinearTC0WireLowerBound

/-! ## Section 1: Restrictions Preserve Depth, and `PARITY` Projects onto the `S_5` Word Problem -/

section S5Transfer

variable {n m : Nat}

/-- **Restriction never increases gate depth.** -/
theorem restrict_gateDepth_le (C : Circuit n) (σ : Fin n → Lit m) :
    ∀ j < C.gates.length, (restrict C σ).gateDepth j ≤ C.gateDepth j := by
  have hlen : (restrict C σ).gates.length = C.gates.length := restrict_size C σ
  have key := scanGates_sim (fun ds g => g.depthWith ds) (fun ds g => g.depthWith ds)
    C.gates (restrict C σ).gates hlen 0 0 (fun _ a b => b ≤ a) ?_
  · intro j hj
    exact key j hj
  · intro j hj ih
    change (restrict C σ).gates[j].depthWith ((depthVals (restrict C σ).gates).take j) ≤
      C.gates[j].depthWith ((depthVals C.gates).take j)
    unfold restrict
    rw [rewire_gate _ C j hj]
    unfold Gate.depthWith
    have hbound : ((rewireGate (restrictMap σ j) C.gates[j]).wires.map
        fun p => srcDepth ((depthVals (rewire (restrictMap σ) C).gates).take j) p.1).foldr
          max 0 ≤ (C.gates[j].wires.map fun p => srcDepth ((depthVals C.gates).take j) p.1).foldr
          max 0 := by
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
        have hq' : q = (Src.gate k, w) := by
          simp [restrictMap, rewireWire] at hpq
          exact hpq.symm
        have hmem : srcDepth ((depthVals C.gates).take j) (Src.gate k : Src n) ∈
            C.gates[j].wires.map fun p => srcDepth ((depthVals C.gates).take j) p.1 :=
          List.mem_map.mpr ⟨_, hp, rfl⟩
        refine le_trans ?_ (le_foldr_max hmem)
        rw [hq', srcDepth_take, srcDepth_take]
        simp only
        split_ifs with hk
        · exact ih k hk
        · exact le_refl 0
    omega

/-- **Restriction never increases circuit depth (`restrict_depth_le`).** -/
theorem restrict_depth_le (C : Circuit n) (σ : Fin n → Lit m) :
    (restrict C σ).depth ≤ C.depth := by
  by_cases hout : C.out < C.gates.length
  · exact restrict_gateDepth_le C σ C.out hout
  · rw [Nat.not_lt] at hout
    have hsz : (restrict C σ).gates.length = C.gates.length := restrict_size C σ
    have hl : (depthVals (restrict C σ).gates).length ≤ (restrict C σ).out := by
      show (depthVals (restrict C σ).gates).length ≤ C.out
      unfold depthVals
      rw [length_scanGates, hsz]
      exact hout
    have h : (restrict C σ).depth = 0 := by
      unfold Circuit.depth
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
      rfl
    omega

open PNP.AllenderKouckySelfReducibility in
/-- The transposition `τ = (0 1)` in `S_5`. -/
def tau01 : Perm5 :=
  Perm5.ofTables (fun i => if i = 0 then 1 else if i = 1 then 0 else i)
    (fun i => if i = 0 then 1 else if i = 1 then 0 else i) (by decide) (by decide)

open PNP.AllenderKouckySelfReducibility in
/-- `τ` is an involution. -/
theorem tau01_mul_self : tau01 * tau01 = Perm5.id :=
  Perm5.ext (by decide)

open PNP.AllenderKouckySelfReducibility in
/-- `τ` is not the identity. -/
theorem tau01_ne_id : tau01 ≠ Perm5.id := by
  decide

open PNP.AllenderKouckySelfReducibility in
/-- The `S_5` letter assigned to an input bit: `τ` for `true`, the identity for `false`. -/
def bitLetter (b : Bool) : Perm5 :=
  if b then tau01 else Perm5.id

open PNP.AllenderKouckySelfReducibility in
/-- The iterated product of the letters of `y` is `τ` exactly when `PARITY(y)` holds. -/
theorem wordProblemS5_bitLetters : ∀ (n : Nat) (y : Fin n → Bool),
    wordProblemS5 (List.ofFn fun i => bitLetter (y i)) =
      if countTrue y % 2 = 1 then tau01 else Perm5.id
  | 0, y => by simp [countTrue, wordProblemS5]
  | n + 1, y => by
    rw [List.ofFn_succ, wordProblemS5_cons, wordProblemS5_bitLetters n (fun i => y i.succ)]
    have hc : countTrue y = (y 0).toNat + countTrue (fun i => y i.succ) := by
      unfold countTrue; rw [Fin.sum_univ_succ]
    rw [hc]
    unfold bitLetter
    cases y 0 <;> split_ifs with h1 h2 h2 <;>
      simp_all [Perm5.id_mul, Perm5.mul_id, tau01_mul_self] <;> omega

/-- The 7-bit code of `τ`. -/
def tauCode : List Bool :=
  PNP.AllenderKouckySelfReducibility.encodePerm5 tau01

/-- **The `PARITY`-to-`S_5` projection.** Bit `7 i + j` of the `S_5` word is bit `j` of the code
of `bitLetter (yᵢ)`: either `yᵢ` itself (when bit `j` of the code of `τ` is set) or the
constant `false`. -/
def s5Proj (n : Nat) : Fin (7 * n) → Lit n :=
  fun k => if tauCode.getD (k.val % 7) false then
    Lit.pos ⟨k.val / 7, by have := k.isLt; omega⟩ else Lit.const false

open PNP.AllenderKouckySelfReducibility in
/-- Bits of the identity code are all `false`. -/
theorem encodePerm5_id_getD (j : Nat) : (encodePerm5 Perm5.id).getD j false = false := by
  rw [encodePerm5_id, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

open PNP.AllenderKouckySelfReducibility in
/-- Reading bit `k` of a flattened list of 7-bit codes. -/
theorem getD_encodePerm5List (ps : List Perm5) (k : Nat) :
    (encodePerm5List ps).getD k false =
      (encodePerm5 (ps.getD (k / 7) Perm5.id)).getD (k % 7) false := by
  induction ps generalizing k with
  | nil =>
    simp only [List.getD_nil]
    rw [encodePerm5_id_getD]
    simp [encodePerm5List]
  | cons p ps ih =>
    have hsplit : encodePerm5List (p :: ps) = encodePerm5 p ++ encodePerm5List ps := by
      simp [encodePerm5List, List.flatMap_cons]
    rw [hsplit]
    by_cases h7 : k < 7
    · have hd : k / 7 = 0 := Nat.div_eq_of_lt h7
      have hm : k % 7 = k := Nat.mod_eq_of_lt h7
      rw [hd, hm, List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [encodePerm5_length]; exact h7)]
    · rw [Nat.not_lt] at h7
      have hd : k / 7 = (k - 7) / 7 + 1 := by omega
      have hm : (k - 7) % 7 = k % 7 := by omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [encodePerm5_length]; exact h7), encodePerm5_length,
        ← List.getD_eq_getElem?_getD, ih (k - 7), hd, hm, List.getD_cons_succ]

open PNP.AllenderKouckySelfReducibility in
/-- Bits of the code of a letter: the code of `τ` for `true`, all `false` for `false`. -/
theorem encodePerm5_bitLetter_getD (b : Bool) (j : Nat) :
    (encodePerm5 (bitLetter b)).getD j false = (b && tauCode.getD j false) := by
  cases b
  · rw [Bool.false_and]
    exact encodePerm5_id_getD j
  · simp [bitLetter, tauCode]

set_option linter.unusedSimpArgs false in
open PNP.AllenderKouckySelfReducibility in
/-- The projection `s5Proj` maps `y` to the `S_5` encoding of its letters. -/
theorem ofFn_subst_s5Proj (y : Fin n → Bool) :
    List.ofFn (Lit.subst (s5Proj n) y) = encodePerm5List (List.ofFn fun i => bitLetter (y i)) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    have hconv : ∀ (l : List Bool) (k : Nat) (h : k < l.length), l[k] = l.getD k false := by
      intro l k h; simp [List.getD_eq_getElem?_getD, h]
    rw [List.getElem_ofFn, hconv _ k h2, getD_encodePerm5List]
    have hk7 : k / 7 < n := by simp at h1; omega
    have hget : (List.ofFn fun i => bitLetter (y i)).getD (k / 7) Perm5.id =
        bitLetter (y ⟨k / 7, hk7⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hk7]
    rw [hget, encodePerm5_bitLetter_getD]
    unfold Lit.subst s5Proj
    cases hb : tauCode.getD (k % 7) false <;>
      simp only [Lit.eval, Fin.val_mk, hb, Bool.and_false, Bool.and_true, ite_true, ite_false,
        Bool.false_eq_true]

open PNP.AllenderKouckySelfReducibility in
/-- **`PARITY` is a projection of the `S_5` word problem (`wordProblemS5Word_s5Proj`).** -/
theorem wordProblemS5Word_s5Proj (y : Fin n → Bool) :
    wordProblemS5Word (List.ofFn (Lit.subst (s5Proj n) y)) = parity y := by
  rw [ofFn_subst_s5Proj, wordProblemS5Word_encodePerm5List, wordProblemS5_bitLetters,
    parity_eq_countTrue]
  split_ifs with h
  · simp [h, tau01_ne_id]
  · simp [h]

/-- A circuit on `7 n` inputs *computes the `S_5` word problem* if it agrees with
`wordProblemS5Word` on every input. -/
def ComputesS5Word (C : Circuit (7 * n)) : Prop :=
  ∀ z, C.eval z = PNP.AllenderKouckySelfReducibility.wordProblemS5Word (List.ofFn z)

/-- **Transfer.** Restricting an `S_5` word-problem circuit by `s5Proj` yields a `PARITY_n`
circuit with no more depth and no more wires. -/
theorem s5_restrict_parity (C : Circuit (7 * n)) (hC : ComputesS5Word C) :
    (restrict C (s5Proj n)).depth ≤ C.depth ∧ (restrict C (s5Proj n)).wires ≤ C.wires ∧
      ∀ y, (restrict C (s5Proj n)).eval y = xor (parity y) false := by
  refine ⟨restrict_depth_le C _, restrict_wires_le C _, fun y => ?_⟩
  rw [restrict_eval, hC, wordProblemS5Word_s5Proj, Bool.xor_false]

/-- **Unconditional bounds for `S_5` word-problem circuits.** For `n ≥ 2`, every arbitrary-weight
threshold circuit on `7 n` inputs that computes `wordProblemS5Word` has depth at least two and at
least `n` wires. -/
theorem s5_word_circuit_unconditional_bounds (hn : 2 ≤ n) (C : Circuit (7 * n))
    (hC : ComputesS5Word C) : 2 ≤ C.depth ∧ n ≤ C.wires := by
  obtain ⟨hd, hw, he⟩ := s5_restrict_parity C hC
  refine ⟨?_, le_trans (parity_wires_ge _ false he) hw⟩
  by_contra hcon
  exact depth_le_one_not_parity hn _ (by omega) false he

/-- **Conditional IPS bound for the `S_5` word problem (`s5_word_wire_lb_of_layer_collapse`).**
Under `IPSLayerCollapse c e` (`c ≥ 1`), every depth-`(d + 1)` arbitrary-weight threshold circuit
on `7 n` inputs (`n ≥ 2`) computing `wordProblemS5Word` with `W` wires satisfies
`n ^ (θ ^ d) ≤ (c * (W + n)) ^ (θ ^ d - 1)`, where `θ = e + 1`. -/
theorem s5_word_wire_lb_of_layer_collapse {c e : Nat} (hIPS : IPSLayerCollapse c e)
    (hc : 1 ≤ c) (d : Nat) (hn : 2 ≤ n) (C : Circuit (7 * n)) (hC : ComputesS5Word C)
    (hd : C.depth ≤ d + 1) :
    n ^ ((e + 1) ^ d) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1) := by
  obtain ⟨hdep, hw, he⟩ := s5_restrict_parity C hC
  have h := ips_parity_depth_d_superlinear_wire_lb hIPS hc d n _ false hn (le_trans hdep hd) he
  exact le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left c (by omega)) _)

end S5Transfer

/-! ## Section 2: Gates versus Wires at Depth Two -/

section GatesVsWires

/-- **Gates versus wires at depth two (`gates_vs_wires_depth2_dichotomy`).**
1. *(Unconditional.)* `PARITY_n` has an arbitrary-weight threshold circuit of depth at most two
   with `n + 1` gates and `n * n + n` wires.
2. *(Unconditional.)* Every layered depth-two circuit for `PARITY_n ⊕ b` (output gate reading no
   input directly) satisfies `n² ≤ 4 · gates · wires` and `n ≤ 4 · gates²`.
3. *(Conditional on `IPSLayerCollapse c e`, `c ≥ 1`.)* Every circuit of depth at most two for
   `PARITY_n ⊕ b` (`n ≥ 2`) satisfies `n ^ (e + 1) ≤ (c * (W + n)) ^ e`, i.e.
   `W = Ω(n^{1 + 1/e})`, even though `n + 1` gates suffice. -/
theorem gates_vs_wires_depth2_dichotomy (n : Nat) :
    (∃ C : Circuit n, C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = parity x) ∧
    (∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 → (∀ x, C.eval x = xor (parity x) b) →
      ∀ hout : C.out < C.gates.length, directInputs (C.gates[C.out]'hout) = ∅ →
        n ^ 2 ≤ 4 * C.size * C.wires ∧ n ≤ 4 * C.size * C.size) ∧
    (∀ c e : Nat, IPSLayerCollapse c e → 1 ≤ c → 2 ≤ n →
      ∀ (C : Circuit n) (b : Bool), C.depth ≤ 2 → (∀ x, C.eval x = xor (parity x) b) →
        n ^ (e + 1) ≤ (c * (C.wires + n)) ^ e) := by
  refine ⟨parity_depth2_linear_gates n, ?_, ?_⟩
  · intro C b hd hC hout hlayer
    exact depth2_layered_parity_tradeoff C b hd hC hout hlayer
  · intro c e hIPS hc hn C b hd hC
    have h := ips_parity_depth_d_superlinear_wire_lb hIPS hc 1 n C b hn hd hC
    simpa using h

end GatesVsWires

/-! ## Section 3: The Quantifier Chasm between `∀ d ∃ ε(d)` and `∃ ε ∀ d` -/

section Chasm

open PNP.AllenderKouckySelfReducibility (wordProblemS5Word)
open PNP.AlogtimeAndBFVP (bfvpWord)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AllenderKouckyTC0Amplification (InTC0Wires InNearLinearTC0Wires)
open PNP.TC0SizeHierarchyAndBarrierBridge (DepthDependentSuperlinearLB
  DepthIndependentSuperlinearLB ipsExpDecayProfile)

/-- **Depth-dependent IPS wire bounds from layer collapse
(`ips_depth_dependent_wire_lb_of_layer_collapse`).** Under `IPSLayerCollapse c e` (`c ≥ 1`,
`e ≥ 1`), at every depth `d ≥ 1` the exponent `t(d) = (e + 1) ^ d - 1` is at least one.
Every depth-`(d + 1)` circuit for `PARITY_n ⊕ b` (`n ≥ 2`) satisfies
`n · n ^ t(d) ≤ (c * (W + n)) ^ t(d)`. So does every depth-`(d + 1)` circuit on `7 n` inputs
for `wordProblemS5Word`. -/
theorem ips_depth_dependent_wire_lb_of_layer_collapse {c e : Nat} (hIPS : IPSLayerCollapse c e)
    (hc : 1 ≤ c) (he : 1 ≤ e) (d : Nat) (hd : 1 ≤ d) :
    1 ≤ (e + 1) ^ d - 1 ∧
    (∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
      (∀ x, C.eval x = xor (parity x) b) →
        n * n ^ ((e + 1) ^ d - 1) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1)) ∧
    (∀ (n : Nat) (C : Circuit (7 * n)), 2 ≤ n → C.depth ≤ d + 1 → ComputesS5Word C →
        n ^ ((e + 1) ^ d) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1)) :=
  ⟨ips_exponent_pos he hd,
    fun n C b hn hdep hC => ips_parity_wire_lb_root_form hIPS hc d n C b hn hdep hC,
    fun _ C hn hdep hC => s5_word_wire_lb_of_layer_collapse hIPS hc d hn C hC hdep⟩

/-- **The quantifier chasm (`ips_vs_allender_koucky_quantifier_chasm`).** Four facts side by side:
1. *(Conditional on `IPSLayerCollapse c e`.)* For every depth `d ≥ 1` there is an exponent
   `t(d) = (e + 1) ^ d - 1 ≥ 1` with `c * (W + n) ≥ n^{1 + 1/t(d)}` for depth-`(d + 1)` `PARITY`
   circuits. This is the `∀ d ∃ ε(d)` quantifier order.
2. *(Unconditional.)* `t(d)` is unbounded, so the guaranteed `ε(d) = 1 / t(d)` tends to `0`.
3. *(Allender–Koucký, published.)* Any single `t ≥ 1` with a depth-independent `n^{1 + 1/t}`
   wire lower bound for `wordProblemS5Word` or `bfvpWord` (the `∃ ε ∀ d` order) separates
   `InTC0Wires` from `InNC1`.
4. *(Published profile gap.)* The exponentially decaying profile `n^{1 + 2^{-d}}` satisfies
   the depth-dependent but not the depth-independent super-linear predicate.
The vanishing exponent `ε(d) → 0` in item 2 is exactly what separates item 1 from the
hypothesis of item 3. -/
theorem ips_vs_allender_koucky_quantifier_chasm :
    (∀ c e : Nat, IPSLayerCollapse c e → 1 ≤ c → 1 ≤ e → ∀ d : Nat, 1 ≤ d →
      1 ≤ (e + 1) ^ d - 1 ∧
      ∀ (n : Nat) (C : Circuit n) (b : Bool), 2 ≤ n → C.depth ≤ d + 1 →
        (∀ x, C.eval x = xor (parity x) b) →
          n * n ^ ((e + 1) ^ d - 1) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1)) ∧
    (∀ e : Nat, 1 ≤ e → ∀ t : Nat, ∃ d : Nat, t < (e + 1) ^ d - 1) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearTC0Wires t wordProblemS5Word ∨ ¬ InNearLinearTC0Wires t bfvpWord)) →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
        (∃ L : PNP.OracleCircuit.Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) ∧
    (DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsExpDecayProfile) := by
  refine ⟨?_, fun e he t => ips_exponent_unbounded he t,
    PNP.AllenderKouckyTC0Amplification.allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.2,
    PNP.TC0SizeHierarchyAndBarrierBridge.depth_dependent_eps_vs_depth_independent_eps_gap.2.2⟩
  intro c e hIPS hc he d hd
  obtain ⟨h1, h2, _⟩ := ips_depth_dependent_wire_lb_of_layer_collapse hIPS hc he d hd
  exact ⟨h1, h2⟩

end Chasm

/-! ## Section 4: The Unconditional Atlas -/

section Atlas

/-- **Wires-versus-gates frontier atlas (`tc0_wire_vs_gate_frontier_atlas`).** The unconditional
results of this development, for arbitrary-weight threshold circuits:
1. no circuit of depth at most one computes `PARITY_n ⊕ b` for `n ≥ 2`;
2. every circuit for `PARITY_n ⊕ b` has at least `n` wires;
3. `PARITY_n` has a depth-two circuit with `n + 1` gates and `n * n + n` wires;
4. every depth-two circuit for `PARITY_n ⊕ b` satisfies `(n - D)² ≤ 4 · g · W`, where `D`
   counts direct input wires into the output gate and `g` counts bottom gates;
5. every circuit on `7 n` inputs for `wordProblemS5Word` (`n ≥ 2`) has depth at least two and at
   least `n` wires;
6. a threshold function is fixed by one extreme assignment whenever the free coordinates carry
   at most half the absolute weight;
7. `PARITY_n` has a depth-three circuit with at most `3 (⌊√n⌋ + 1)^3 = O(n^{3/2})` wires. -/
theorem tc0_wire_vs_gate_frontier_atlas :
    (∀ n : Nat, 2 ≤ n → ∀ (C : Circuit n) (b : Bool), C.depth ≤ 1 →
      ¬ ∀ x, C.eval x = xor (parity x) b) ∧
    (∀ (n : Nat) (C : Circuit n) (b : Bool), (∀ x, C.eval x = xor (parity x) b) →
      n ≤ C.wires) ∧
    (∀ n : Nat, ∃ C : Circuit n, C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = parity x) ∧
    (∀ (n : Nat) (C : Circuit n) (b : Bool), C.depth ≤ 2 → (∀ x, C.eval x = xor (parity x) b) →
      ∀ hout : C.out < C.gates.length,
        (n - (directInputs (C.gates[C.out]'hout)).card) ^ 2 ≤
          4 * (bottomGates C).card * C.wires) ∧
    (∀ n : Nat, 2 ≤ n → ∀ C : Circuit (7 * n), ComputesS5Word C → 2 ≤ C.depth ∧ n ≤ C.wires) ∧
    (∀ (n : Nat) (W : Fin n → Int) (θ : Int) (F : Finset (Fin n)),
      ∑ i ∈ F, |W i| ≤ ∑ i ∈ Fᶜ, |W i| →
        ∃ (α : Fin n → Bool) (c : Bool), ∀ x, decide (θ ≤ linForm W (fixOutside α F x)) = c) ∧
    (∀ n : Nat, ∃ C : Circuit n, C.depth ≤ 3 ∧ C.wires ≤ 3 * (Nat.sqrt n + 1) ^ 3 ∧
      ∀ x, C.eval x = parity x) :=
  ⟨fun _ hn C b hd => depth_le_one_not_parity hn C hd b,
    fun _ C b hC => parity_wires_ge C b hC,
    parity_depth2_linear_gates,
    fun _ C b hd hC hout => (depth2_parity_edge_cut_tradeoff C b hd hC hout).2.2.1,
    fun _ hn C hC => s5_word_circuit_unconditional_bounds hn C hC,
    fun _ W θ F hF => threshold_fixable_of_half_weight W θ F hF,
    parity_depth3_wire_ub⟩

end Atlas

end PNP.TC0WireVsGateFrontierAtlas
