/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCW98GroverDisjointnessProtocolCore

/-!
# Quantum vs. Classical Communication: Disjointness, Deutsch–Jozsa, and Inner Product

This module assembles the separations of Buhrman, Cleve, and Wigderson (*Quantum vs. classical
communication and computation*, STOC '98, `doi:10.1145/276698.276713`) on top of the BCW compiler
and the Grover protocol, and contrasts them with a linear quantum lower bound for inner product.

## Contents

1. **Quadratic separation on set disjointness (`bcw_quadratic_disj_separation`).** For
   `n = 192r - 1`, `DISJ_n` has a bounded-error quantum protocol communicating
   `q = 2T(⌈log₂ n⌉ + 1)` qubits with `T² ≤ 256 n`, so `q² ≤ 1024 n (⌈log₂ n⌉ + 1)²`, while every
   public-coin randomized protocol with error `1/3` needs `c` bits with `r ≤ 120c + 6`
   (Razborov's corruption bound, from `PNP.GPWQueryToCommClassLiftingCore.disj_bpp_lb`).
2. **Exact quantum protocol for Deutsch–Jozsa (`bcw_exact_dj_protocol`).** The one-query exact
   Deutsch–Jozsa algorithm compiles, through the `XOR` gadget, into an exact quantum protocol for
   the promise problem "`x = y`, `x = ¬y`, or `x` and `y` differ in exactly `n/2` positions" that
   communicates `2(⌈log₂ n⌉ + 1)` qubits.
3. **Kremer decomposition (`kremer_accept_decomp`).** In every protocol of the core model with
   `T` round trips over a channel with `|C|` basis states, the acceptance probability is
   `∑_{k ∈ K} α_k(x) β_k(y)` with `|K| ≤ |C|^{4T}` and `α_k(x)², β_k(y)² ≤ 1`.
4. **Inner product has no quantum speedup (`ip_quantum_lb`).** Combining Kremer's decomposition with
   Lindsey's lemma for the Hadamard matrix, every protocol computing `IP_n` with error `1/3`
   (`n ≥ 3`) communicates at least `(n - 8)/4` qubits: `n ≤ 4q + 8`.

## Honest scope notes

- The deterministic `Ω(n)` lower bound for the Deutsch–Jozsa promise problem uses the
  Frankl–Rödl theorem on forbidden intersections, which is not formalized here. Only the exact
  quantum upper bound is proved.
- The quadratic separation is stated quantitatively (explicit constants, `n = 192r - 1`), with the
  classical lower bound taken from the published Razborov/Klauck development in this repository.
- All quantum statements are about the real-amplitude model of the core module.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCW98QuantumVsClassicalDisjSepTheorem

open scoped BigOperators
open PNP.BCW98QuantumQueryToCommSimCore
open PNP.BCW98GroverDisjointnessProtocolCore
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn ipFn disj_bpp_lb ip_bpp_lb)
open PNP.CommunicationComplexityClassesCore (HasBPPCost)

/-! ## Section 1: Quadratic quantum vs. classical separation on disjointness -/

/-- **Quadratic separation on `DISJ_n` (`bcw_quadratic_disj_separation`).** For `r ≥ 1` and
`n = 192r - 1`: (i) a quantum protocol computes `DISJ_n` with error `1/3` using
`2T(⌈log₂ n⌉ + 1)` qubits where `T² ≤ 256 n`; (ii) every public-coin randomized protocol
computing `DISJ_n` with error `1/3` and cost `c` satisfies `r ≤ 120c + 6`. -/
theorem bcw_quadratic_disj_separation (r : Nat) (hr : 1 ≤ r) :
    (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (P : QCommProtocol (Fin (192 * r - 1) → Bool) (Fin (192 * r - 1) → Bool) S
        (BCWChan (192 * r - 1)) Unit) (T : Nat),
      P.ComputesWithError (disjFn (192 * r - 1)) (1 / 3) ∧
      P.totalQubits = 2 * T * (Nat.clog 2 (192 * r - 1) + 1) ∧ T ^ 2 ≤ 256 * (192 * r - 1)) ∧
    (∀ c, HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) := by
  refine ⟨?_, fun c hc => disj_bpp_lb hr hc⟩
  obtain ⟨S, hF, hD, P, T, hP, -, hcost, hT⟩ :=
    bcw_quantum_disjointness_ub (N := 192 * r - 1) (by omega)
  exact ⟨S, hF, hD, P, T, hP, hcost, hT⟩

/-- Squared form of the quantum cost: `q² ≤ 1024 n (⌈log₂ n⌉ + 1)²` for the BCW disjointness
protocol, compared with the classical linear lower bound. -/
theorem bcw_disj_quantum_cost_sq (N : Nat) (hN : 0 < N) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (P : QCommProtocol (Fin N → Bool) (Fin N → Bool) S (BCWChan N) Unit),
      P.ComputesWithError (disjFn N) (1 / 3) ∧
      P.totalQubits ^ 2 ≤ 1024 * N * (Nat.clog 2 N + 1) ^ 2 := by
  obtain ⟨S, hF, hD, P, T, hP, -, hcost, hT⟩ := bcw_quantum_disjointness_ub hN
  refine ⟨S, hF, hD, P, hP, ?_⟩
  rw [hcost]
  have : (2 * T * (Nat.clog 2 N + 1)) ^ 2 = 4 * T ^ 2 * (Nat.clog 2 N + 1) ^ 2 := by ring
  rw [this]
  have h2 := Nat.mul_le_mul_right ((Nat.clog 2 N + 1) ^ 2) (Nat.mul_le_mul_left 4 hT)
  calc 4 * T ^ 2 * (Nat.clog 2 N + 1) ^ 2 ≤ 4 * (256 * N) * (Nat.clog 2 N + 1) ^ 2 := h2
    _ = 1024 * N * (Nat.clog 2 N + 1) ^ 2 := by ring

/-! ## Section 2: Exact quantum protocol for Deutsch–Jozsa -/

section DeutschJozsa

variable {N : Nat}

/-- The uniform vector on `Fin N` is a unit vector. -/
theorem normSq_uniformVec (hN : 0 < N) : normSq (uniformVec N) = 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold normSq uniformVec
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    one_pow, Real.sq_sqrt hNr.le]
  field_simp

/-- The Deutsch–Jozsa promise function: `true` on constant inputs, `false` on balanced inputs,
undefined otherwise. -/
def djFn (z : Fin N → Bool) : Option Bool :=
  if markedCount z = 0 ∨ markedCount z = N then some true
  else if 2 * markedCount z = N then some false else none

/-- The one-query Deutsch–Jozsa algorithm: prepare the uniform state, query the phase oracle,
undo the preparation, and accept on the initial basis state. -/
noncomputable def djAlg (hN : 0 < N) : QQueryAlg N (Fin N) where
  queries := 1
  start := ⟨0, hN⟩
  ops _ := OrthOp.prepOp ⟨0, hN⟩ (uniformVec N)
  qry _ i := some i
  accept i := decide (i = ⟨0, hN⟩)

/-- Acceptance probability of Deutsch–Jozsa: `((N - 2t)/N)²`. -/
theorem djAlg_acceptProb (hN : 0 < N) (z : Fin N → Bool) :
    (djAlg hN).acceptProb z = (((N : ℝ) - 2 * markedCount z) / N) ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hfin : (djAlg hN).finalState z ⟨0, hN⟩ = ((N : ℝ) - 2 * markedCount z) / N := by
    unfold QQueryAlg.finalState
    change (OrthOp.prepOp ⟨0, hN⟩ (uniformVec N)).apply
      ((oracleOp z fun i => some i).apply
        ((OrthOp.prepOp ⟨0, hN⟩ (uniformVec N)).apply (basisState ⟨0, hN⟩))) ⟨0, hN⟩ = _
    rw [OrthOp.prepOp_basis _ _ (normSq_uniformVec hN), OrthOp.prepOp_apply_at _ _
      (normSq_uniformVec hN)]
    unfold qInner
    simp only [oracleOp, OrthOp.apply_signPhase, qbit, uniformVec]
    have e : ∀ i : Fin N, 1 / Real.sqrt N * (sgn (z i) * (1 / Real.sqrt N)) =
        (if z i = true then -1 else 1) / N := by
      intro i
      rw [show 1 / Real.sqrt N * (sgn (z i) * (1 / Real.sqrt N)) =
        sgn (z i) / (Real.sqrt N * Real.sqrt N) by ring, hsq]
      cases z i <;> simp [sgn]
    simp only [e, ← Finset.sum_div, sum_ite_marked]
    ring
  unfold QQueryAlg.acceptProb accMass
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · have hacc : (djAlg hN).accept ⟨0, hN⟩ = true := by simp [djAlg]
    simp only [hacc, ↓reduceIte, hfin]
  · intro i _ hi
    have hacc : (djAlg hN).accept i = false := by simp [djAlg, hi]
    simp only [hacc, Bool.false_eq_true, ↓reduceIte]
  · simp

/-- **Exact Deutsch–Jozsa.** The one-query algorithm computes `djFn` exactly on its promise. -/
theorem djAlg_exact (hN : 0 < N) : (djAlg hN).ComputesPartialExact djFn := by
  intro z b hb
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [djAlg_acceptProb]
  unfold djFn at hb
  split_ifs at hb with h1 h2
  · cases hb
    rcases h1 with h | h
    · rw [h]; simp [hNr.ne']
    · rw [h]
      have : ((N : ℝ) - 2 * N) / N = -1 := by field_simp; ring
      rw [this]; norm_num
  · cases hb
    have : (N : ℝ) - 2 * markedCount z = 0 := by
      have : ((2 * markedCount z : Nat) : ℝ) = N := by exact_mod_cast h2
      push_cast at this; linarith
    rw [this]; simp

/-- The communication version of Deutsch–Jozsa: `djFn (x ⊕ y)`. -/
def djCommFn (x y : Fin N → Bool) : Option Bool :=
  djFn fun i => xor (x i) (y i)

/-- **Exact quantum protocol for Deutsch–Jozsa (`bcw_exact_dj_protocol`).** For `N ≥ 1` there is a
zero-error quantum protocol for `djCommFn` with one round trip and `2(⌈log₂ N⌉ + 1)` qubits. -/
theorem bcw_exact_dj_protocol (hN : 0 < N) :
    ∃ P : QCommProtocol (Fin N → Bool) (Fin N → Bool) (Fin N) (BCWChan N) Unit,
      P.ComputesPartialExact djCommFn ∧ P.roundTrips = 1 ∧
      P.totalQubits = 2 * (Nat.clog 2 N + 1) := by
  refine ⟨bcwCompile hN xor (djAlg hN), bcw_preserves_partialExact hN xor _ (djAlg_exact hN),
    rfl, ?_⟩
  rw [(bcw_query_to_comm_simulation hN xor (djAlg hN)).2.1]
  change 2 * 1 * (Nat.clog 2 N + 1) = _
  ring

end DeutschJozsa

/-! ## Section 3: Kremer decomposition of quantum protocols -/

section Kremer

variable {X Y A C B : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B]

/-- Alice's step on a decomposed state. -/
theorem aliceStep_decomp {H : Type} [Fintype H] (U : OrthOp (A × C)) (ψ : QState (A × C × B))
    (u : H → QState (A × C)) (v : H → QState B)
    (hdec : ∀ p, ψ p = ∑ h, u h (p.1, p.2.1) * v h p.2.2) (p : A × C × B) :
    QCommProtocol.aliceStep U ψ p = ∑ h, U.apply (u h) (p.1, p.2.1) * v h p.2.2 := by
  unfold QCommProtocol.aliceStep
  have hf : (fun q : A × C => ψ (q.1, q.2, p.2.2)) = fun q => ∑ h, v h p.2.2 * u h q := by
    funext q
    rw [hdec]
    exact Finset.sum_congr rfl fun h _ => by rw [mul_comm]
  rw [hf, OrthOp.apply_sum]
  simp only [OrthOp.apply_smul]
  exact Finset.sum_congr rfl fun h _ => by rw [mul_comm]

/-- Bob's step on a decomposed state, splitting on the channel value. -/
theorem bobStep_decomp {H : Type} [Fintype H] (V : OrthOp (C × B)) (ψ : QState (A × C × B))
    (u : H → QState (A × C)) (v : H → QState B)
    (hdec : ∀ p, ψ p = ∑ h, u h (p.1, p.2.1) * v h p.2.2) (p : A × C × B) :
    QCommProtocol.bobStep V ψ p =
      ∑ h, ∑ c', u h (p.1, c') * V.apply (fun q => basisState c' q.1 * v h q.2) (p.2.1, p.2.2) := by
  unfold QCommProtocol.bobStep
  have hf : (fun q : C × B => ψ (p.1, q.1, q.2)) =
      fun q => ∑ h, ∑ c', u h (p.1, c') * (basisState c' q.1 * v h q.2) := by
    funext q
    rw [hdec]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [basisState]
  rw [hf, OrthOp.apply_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [OrthOp.apply_sum]
  simp only [OrthOp.apply_smul]

/-- A single slice of a vector has at most the full squared norm. -/
theorem slice_normSq_le {α β : Type} [Fintype α] [Fintype β] (f : QState (α × β)) (b : β) :
    ∑ a, f (a, b) ^ 2 ≤ normSq f := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ =>
    Finset.single_le_sum (f := fun b' => f (a, b') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

/-- A single slice (first coordinate fixed) has at most the full squared norm. -/
theorem slice_normSq_le' {α β : Type} [Fintype α] [Fintype β] (f : QState (α × β)) (a : α) :
    ∑ b, f (a, b) ^ 2 ≤ normSq f := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a' => ∑ b, f (a', b) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- **Kremer decomposition at round-trip boundaries.** After `t` round trips the joint state is
`∑_{h ∈ H} u_h(x) ⊗ v_h(y)` with `|H| ≤ |C|^{2t}`, `‖u_h(x)‖ ≤ 1` and `‖v_h(y)‖ ≤ 1`, where
`u_h` depends only on Alice's input and `v_h` only on Bob's. -/
theorem kremer_state_decomp (P : QCommProtocol X Y A C B) : ∀ t : Nat,
    ∃ (H : Type) (_ : Fintype H) (u : H → X → QState (A × C)) (v : H → Y → QState B),
      Fintype.card H ≤ Fintype.card C ^ (2 * t) ∧
      (∀ x y p, P.state x y t p = ∑ h, u h x (p.1, p.2.1) * v h y p.2.2) ∧
      (∀ h x, normSq (u h x) ≤ 1) ∧ (∀ h y, normSq (v h y) ≤ 1)
  | 0 => by
    refine ⟨Unit, inferInstance, fun _ _ => basisState (P.a0, P.c0),
      fun _ _ => basisState P.b0, by simp, fun x y p => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · rcases p with ⟨a, c, b⟩
      simp only [QCommProtocol.state, Finset.univ_unique, Finset.sum_singleton, basisState_prod]
      ring
    · rw [normSq_basisState]
    · rw [normSq_basisState]
  | t + 1 => by
    obtain ⟨H, hH, u, v, hcard, hdec, hu, hv⟩ := kremer_state_decomp P t
    refine ⟨H × C × C, inferInstance,
      fun k x q => basisState k.2.2 q.2 * (P.aliceOp t x).apply (u k.1 x) (q.1, k.2.1),
      fun k y b => (P.bobOp t y).apply (fun q => basisState k.2.1 q.1 * v k.1 y q.2) (k.2.2, b),
      ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_prod]
      calc Fintype.card H * (Fintype.card C * Fintype.card C)
          ≤ Fintype.card C ^ (2 * t) * (Fintype.card C * Fintype.card C) :=
            Nat.mul_le_mul_right _ hcard
        _ = Fintype.card C ^ (2 * (t + 1)) := by ring
    · intro x y p
      rcases p with ⟨a, c, b⟩
      have hA := aliceStep_decomp (P.aliceOp t x) (P.state x y t) (fun h => u h x)
        (fun h => v h y) (hdec x y)
      have hB := bobStep_decomp (P.bobOp t y) _ (fun h => (P.aliceOp t x).apply (u h x))
        (fun h => v h y) hA (a, c, b)
      change QCommProtocol.bobStep (P.bobOp t y)
        (QCommProtocol.aliceStep (P.aliceOp t x) (P.state x y t)) (a, c, b) = _
      rw [hB, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only
      rw [Finset.sum_eq_single c]
      · simp [basisState]
      · intro c'' _ hc''
        simp [basisState, Ne.symm hc'']
      · simp
    · intro k x
      unfold normSq
      rw [Fintype.sum_prod_type]
      calc ∑ a, ∑ c, (basisState k.2.2 c * (P.aliceOp t x).apply (u k.1 x) (a, k.2.1)) ^ 2
          = ∑ a, (P.aliceOp t x).apply (u k.1 x) (a, k.2.1) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single k.2.2]
            · simp [basisState]
            · intro c _ hc; simp [basisState, hc]
            · simp
        _ ≤ normSq ((P.aliceOp t x).apply (u k.1 x)) := slice_normSq_le _ _
        _ ≤ 1 := by rw [OrthOp.normSq_apply]; exact hu _ _
    · intro k y
      calc normSq (fun b => (P.bobOp t y).apply
            (fun q => basisState k.2.1 q.1 * v k.1 y q.2) (k.2.2, b))
          ≤ normSq ((P.bobOp t y).apply (fun q => basisState k.2.1 q.1 * v k.1 y q.2)) :=
            slice_normSq_le' _ _
        _ = normSq (v k.1 y) := by
            rw [OrthOp.normSq_apply]
            unfold normSq
            rw [Fintype.sum_prod_type, Finset.sum_eq_single k.2.1]
            · simp [basisState]
            · intro c _ hc; simp [basisState, hc]
            · simp
        _ ≤ 1 := hv _ _

/-- **Kremer decomposition of the acceptance probability (`kremer_accept_decomp`).** For every
protocol with `T` round trips, `Pr[accept] = ∑_{k ∈ K} α_k(x) β_k(y)` with `|K| ≤ |C|^{4T}`,
`α_k(x)² ≤ 1` and `β_k(y)² ≤ 1`. -/
theorem kremer_accept_decomp (P : QCommProtocol X Y A C B) :
    ∃ (K : Type) (_ : Fintype K) (α : K → X → ℝ) (β : K → Y → ℝ),
      Fintype.card K ≤ Fintype.card C ^ (4 * P.roundTrips) ∧
      (∀ x y, P.acceptProb x y = ∑ k, α k x * β k y) ∧
      (∀ k x, α k x ^ 2 ≤ 1) ∧ (∀ k y, β k y ^ 2 ≤ 1) := by
  obtain ⟨H, hH, u, v, hcard, hdec, hu, hv⟩ := kremer_state_decomp P P.roundTrips
  let ut : H → X → QState (A × C) := fun h x => (P.finalOp x).apply (u h x)
  let acc : A × C → Bool := P.accept
  refine ⟨H × H, inferInstance,
    fun k x => ∑ q, (if acc q then ut k.1 x q * ut k.2 x q else 0),
    fun k y => ∑ b, v k.1 y b * v k.2 y b, ?_, fun x y => ?_, fun k x => ?_, fun k y => ?_⟩
  · simp only [Fintype.card_prod]
    calc Fintype.card H * Fintype.card H ≤
        Fintype.card C ^ (2 * P.roundTrips) * Fintype.card C ^ (2 * P.roundTrips) :=
          Nat.mul_le_mul hcard hcard
      _ = Fintype.card C ^ (4 * P.roundTrips) := by ring
  · have hfin : ∀ p, P.finalState x y p = ∑ h, ut h x (p.1, p.2.1) * v h y p.2.2 :=
      aliceStep_decomp (P.finalOp x) _ (fun h => u h x) (fun h => v h y) (hdec x y)
    have hL : P.acceptProb x y = ∑ q : A × C, ∑ b : B,
        (if acc q then (∑ h, ut h x q * v h y b) ^ 2 else 0) := by
      unfold QCommProtocol.acceptProb accMass
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.prodAssoc A C B).symm _ _ fun p => ?_
      rcases p with ⟨a, c, b⟩
      simp only [Equiv.prodAssoc_symm_apply, hfin]
      rfl
    rw [hL]
    have lhs : ∀ (q : A × C) (b : B),
        (if acc q then (∑ h, ut h x q * v h y b) ^ 2 else 0) =
          ∑ h, ∑ h', (if acc q then ut h x q * ut h' x q else 0) * (v h y b * v h' y b) := by
      intro q b
      split_ifs
      · rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring
      · simp
    simp only [lhs]
    symm
    rw [Fintype.sum_prod_type]
    calc ∑ h, ∑ h', (∑ q, if acc q then ut h x q * ut h' x q else 0) *
          (∑ b, v h y b * v h' y b)
        = ∑ h, ∑ h', ∑ q, ∑ b, (if acc q then ut h x q * ut h' x q else 0) *
            (v h y b * v h' y b) := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.sum_mul_sum]
      _ = ∑ h, ∑ q, ∑ h', ∑ b, (if acc q then ut h x q * ut h' x q else 0) *
            (v h y b * v h' y b) :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ q, ∑ h, ∑ h', ∑ b, (if acc q then ut h x q * ut h' x q else 0) *
            (v h y b * v h' y b) := Finset.sum_comm
      _ = ∑ q, ∑ h, ∑ b, ∑ h', (if acc q then ut h x q * ut h' x q else 0) *
            (v h y b * v h' y b) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ q, ∑ b, ∑ h, ∑ h', (if acc q then ut h x q * ut h' x q else 0) *
            (v h y b * v h' y b) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q => if acc q then ut k.1 x q else 0) (fun q => if acc q then ut k.2 x q else 0)
    have e : ∀ q, (if acc q then ut k.1 x q else 0) * (if acc q then ut k.2 x q else 0) =
        if acc q then ut k.1 x q * ut k.2 x q else 0 := fun q => by split_ifs <;> simp
    simp only [e] at hcs
    have hb : ∀ h, ∑ q, (if acc q then ut h x q else 0) ^ 2 ≤ 1 := by
      intro h
      calc ∑ q, (if acc q then ut h x q else 0) ^ 2 ≤ ∑ q, ut h x q ^ 2 :=
            Finset.sum_le_sum fun q _ => by split_ifs <;> simp [sq_nonneg]
        _ = normSq (ut h x) := rfl
        _ ≤ 1 := by
          show normSq ((P.finalOp x).apply (u h x)) ≤ 1
          rw [OrthOp.normSq_apply]; exact hu _ _
    have h0 : ∀ h, 0 ≤ ∑ q, (if acc q then ut h x q else 0) ^ 2 :=
      fun h => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ _ := hcs
      _ ≤ 1 := by nlinarith [hb k.1, hb k.2, h0 k.1, h0 k.2]
  · have hcs := qInner_sq_le (v k.1 y) (v k.2 y)
    have h1 : normSq (v k.1 y) * normSq (v k.2 y) ≤ 1 := by
      nlinarith [hv k.1 y, hv k.2 y, normSq_nonneg (v k.1 y), normSq_nonneg (v k.2 y)]
    exact le_trans hcs h1

end Kremer

/-! ## Section 4: Inner product has no quantum speedup -/

section InnerProduct

variable {n : Nat}

/-- Inner product mod 2: `IP_n(x, y) = ⨁_i (x_i ∧ y_i)`. -/
def ipBool (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => (x i && y i) = true).card)

/-- Sign of the inner product: `(-1)^{IP_n(x, y)} = ∏_i (-1)^{x_i ∧ y_i}`. -/
noncomputable def ipSign (x y : Fin n → Bool) : ℝ :=
  ∏ i, sgn (x i && y i)

/-- The sign product equals the sign of `IP_n`. -/
theorem ipSign_eq (x y : Fin n → Bool) : ipSign x y = sgn (ipBool n x y) := by
  unfold ipSign ipBool sgn
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
  rcases Nat.even_or_odd (Finset.univ.filter fun i => (x i && y i) = true).card with h | h
  · rw [h.neg_one_pow]
    simp only [Nat.not_odd_iff_even.mpr h, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rw [h.neg_one_pow]
    simp only [h, decide_true, ↓reduceIte]

/-- Signs on the Boolean cube: `∑_b (-1)^{b ∧ u} (-1)^{b ∧ v} = 2·[u = v]`. -/
theorem sum_sgn_pair (u v : Bool) :
    ∑ b : Bool, sgn (b && u) * sgn (b && v) = if u = v then 2 else 0 := by
  cases u <;> cases v <;> norm_num [sgn]

/-- **Orthogonality of characters.** `∑_x (-1)^{x·y} (-1)^{x·y'} = 2^n [y = y']`. -/
theorem char_orth (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign x y * ipSign x y' = if y = y' then (2 : ℝ) ^ n else 0 := by
  unfold ipSign
  have e : ∀ x : Fin n → Bool, (∏ i, sgn (x i && y i)) * ∏ i, sgn (x i && y' i) =
      ∏ i, sgn (x i && y i) * sgn (x i && y' i) := fun x => (Finset.prod_mul_distrib).symm
  simp only [e]
  have key := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => sgn (b && y i) * sgn (b && y' i))
  rw [Fintype.piFinset_univ] at key
  rw [← key]
  simp only [sum_sgn_pair]
  split_ifs with hyy
  · subst hyy; simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ y' i := by
      by_contra hall; push Not at hall; exact hyy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Rows of the Hadamard matrix are orthogonal: `∑_x (∑_y (-1)^{x·y} β(y))² = 2^n ∑_y β(y)²`. -/
theorem hadamard_rows (β : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, (∑ y, ipSign x y * β y) ^ 2 = (2 : ℝ) ^ n * ∑ y, β y ^ 2 := by
  have e : ∀ x : Fin n → Bool, (∑ y, ipSign x y * β y) ^ 2 =
      ∑ y, ∑ y', β y * β y' * (ipSign x y * ipSign x y') := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x : Fin n → Bool, ∑ y', β y * β y' * (ipSign x y * ipSign x y')
      = ∑ y, ∑ y', β y * β y' * ∑ x : Fin n → Bool, ipSign x y * ipSign x y' := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y' _ => by rw [Finset.mul_sum]
    _ = ∑ y, β y * β y * (2 : ℝ) ^ n := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [char_orth]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [Ne.symm hy']
        · simp
    _ = (2 : ℝ) ^ n * ∑ y, β y ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- **Lindsey's lemma for real vectors.** `(∑_{x,y} α(x) (-1)^{x·y} β(y))² ≤ 2^n ‖α‖² ‖β‖²`. -/
theorem lindsey_real (α β : (Fin n → Bool) → ℝ) :
    (∑ x, ∑ y, α x * ipSign x y * β y) ^ 2 ≤
      (2 : ℝ) ^ n * (∑ x, α x ^ 2) * (∑ y, β y ^ 2) := by
  have e : ∑ x, ∑ y, α x * ipSign x y * β y = ∑ x, α x * ∑ y, ipSign x y * β y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α (fun x => ∑ y, ipSign x y * β y)
  rw [hadamard_rows] at hcs
  linarith

/-- The total sign sum: `∑_{x,y} (-1)^{x·y} = 2^n`. -/
theorem ipSign_total : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y = (2 : ℝ) ^ n := by
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin n → Bool, ipSign x (fun _ => false) = 1 := by
    intro x; simp [ipSign, sgn]
  calc ∑ y, ∑ x : Fin n → Bool, ipSign x y
      = ∑ y, ∑ x : Fin n → Bool, ipSign x y * ipSign x (fun _ => false) := by
        simp only [h1, mul_one]
    _ = ∑ y : Fin n → Bool, if y = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
        simp only [char_orth]
    _ = (2 : ℝ) ^ n := by simp

/-- **Discrepancy bound for inner product.** If a function `P(x, y)` decides `IP_n` with error
`1/3` and decomposes as `∑_{k ∈ K} α_k(x) β_k(y)` with `α_k², β_k² ≤ 1`, then
`2^n ≤ 144 |K|²` (for `n ≥ 3`). -/
theorem ip_lb_of_decomp (hn : 3 ≤ n) (Pf : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    {K : Type} [Fintype K] (α : K → (Fin n → Bool) → ℝ) (β : K → (Fin n → Bool) → ℝ)
    (hrep : ∀ x y, Pf x y = ∑ k, α k x * β k y) (hα : ∀ k x, α k x ^ 2 ≤ 1)
    (hβ : ∀ k y, β k y ^ 2 ≤ 1)
    (herr : ∀ x y, (ipBool n x y = true → 2 / 3 ≤ Pf x y) ∧ (ipBool n x y = false → Pf x y ≤ 1 / 3)) :
    (2 : ℝ) ^ n ≤ 144 * (Fintype.card K : ℝ) ^ 2 := by
  set X : ℝ := (2 : ℝ) ^ n with hX
  have hX8 : 8 ≤ X := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this; linarith
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = X := by simp [hX]
  set D := ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y * Pf x y with hDdef
  -- Lower bound from correctness.
  have hterm : ∀ x y, 1 / 6 ≤ ipSign x y * (1 / 2 - Pf x y) := by
    intro x y
    rw [ipSign_eq]
    cases h : ipBool n x y
    · have := (herr x y).2 h; simp [sgn]; linarith
    · have := (herr x y).1 h; simp [sgn]; linarith
  have hsum_lo : X * X * (1 / 6) ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      ipSign x y * (1 / 2 - Pf x y) := by
    calc X * X * (1 / 6) = ∑ _x : Fin n → Bool, ∑ _y : Fin n → Bool, (1 / 6 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
  have hsplit : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y * (1 / 2 - Pf x y) =
      X / 2 - D := by
    have : ∀ x y, ipSign x y * (1 / 2 - Pf x y) = (1 / 2) * ipSign x y - ipSign x y * Pf x y :=
      fun x y => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ipSign_total]
    linarith
  have hD : X * X / 12 ≤ -D := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ X - 6)]
  -- Upper bound from the decomposition and Lindsey's lemma.
  have hDk : D = ∑ k, ∑ x, ∑ y, α k x * ipSign x y * β k y := by
    rw [hDdef]
    calc ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign x y * Pf x y
        = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ k, α k x * ipSign x y * β k y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hrep, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ x : Fin n → Bool, ∑ k, ∑ y : Fin n → Bool, α k x * ipSign x y * β k y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hE : ∀ k, (∑ x, ∑ y, α k x * ipSign x y * β k y) ^ 2 ≤ X * X * X := by
    intro k
    have h := lindsey_real (α k) (β k)
    have ha : ∑ x, α k x ^ 2 ≤ X := by
      calc ∑ x, α k x ^ 2 ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => hα k x
        _ = X := by simp [hX]
    have hb : ∑ y, β k y ^ 2 ≤ X := by
      calc ∑ y, β k y ^ 2 ≤ ∑ _y : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun y _ => hβ k y
        _ = X := by simp [hX]
    have ha0 : 0 ≤ ∑ x, α k x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb0 : 0 ≤ ∑ y, β k y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ X * (∑ x, α k x ^ 2) * (∑ y, β k y ^ 2) := h
      _ ≤ X * X * X := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ha (by linarith)) hb hb0
        positivity
  have hD2 : D ^ 2 ≤ (Fintype.card K : ℝ) ^ 2 * (X * X * X) := by
    rw [hDk]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K)
      (fun _ => (1 : ℝ)) (fun k => ∑ x, ∑ y, α k x * ipSign x y * β k y)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have h2 : ∑ k, (∑ x, ∑ y, α k x * ipSign x y * β k y) ^ 2 ≤
        (Fintype.card K : ℝ) * (X * X * X) := by
      calc _ ≤ ∑ _k : K, X * X * X := Finset.sum_le_sum fun k _ => hE k
        _ = _ := by simp
    calc _ ≤ (Fintype.card K : ℝ) * ∑ k, (∑ x, ∑ y, α k x * ipSign x y * β k y) ^ 2 := hcs
      _ ≤ (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) * (X * X * X)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hlow : (X * X / 12) ^ 2 ≤ D ^ 2 := by
    have h0 : 0 ≤ X * X / 12 := by positivity
    nlinarith
  have hX0 : 0 < X * X * X := by positivity
  have hfin : X * (X * X * X) ≤ 144 * (Fintype.card K : ℝ) ^ 2 * (X * X * X) := by
    nlinarith [hlow, hD2]
  exact le_of_mul_le_mul_right hfin hX0

/-- **Inner product requires linear quantum communication (`ip_quantum_lb`).** Every protocol of
the core model computing `IP_n` with error at most `1/3` (`n ≥ 3`) communicates `q` qubits with
`n ≤ 4q + 8`. -/
theorem ip_quantum_lb (hn : 3 ≤ n) {A C B : Type} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] [DecidableEq B]
    (P : QCommProtocol (Fin n → Bool) (Fin n → Bool) A C B)
    (hP : P.ComputesWithError (ipBool n) (1 / 3)) : n ≤ 4 * P.totalQubits + 8 := by
  obtain ⟨K, hK, α, β, hcard, hrep, hα, hβ⟩ := kremer_accept_decomp P
  have herr : ∀ x y, (ipBool n x y = true → 2 / 3 ≤ P.acceptProb x y) ∧
      (ipBool n x y = false → P.acceptProb x y ≤ 1 / 3) := by
    intro x y
    refine ⟨fun h => ?_, (hP x y).2⟩
    have := (hP x y).1 h; linarith
  have hmain := ip_lb_of_decomp hn (fun x y => P.acceptProb x y) α β hrep hα hβ herr
  have hK2 : Fintype.card K ≤ 2 ^ (4 * P.roundTrips * P.msgQubits) := by
    calc Fintype.card K ≤ Fintype.card C ^ (4 * P.roundTrips) := hcard
      _ ≤ (2 ^ P.msgQubits) ^ (4 * P.roundTrips) := Nat.pow_le_pow_left P.card_le _
      _ = 2 ^ (4 * P.roundTrips * P.msgQubits) := by rw [← pow_mul]; ring_nf
  have hreal : (2 : ℝ) ^ n ≤ 144 * ((2 : ℝ) ^ (4 * P.roundTrips * P.msgQubits)) ^ 2 := by
    have : (Fintype.card K : ℝ) ≤ (2 : ℝ) ^ (4 * P.roundTrips * P.msgQubits) := by
      exact_mod_cast hK2
    calc _ ≤ 144 * (Fintype.card K : ℝ) ^ 2 := hmain
      _ ≤ _ := by gcongr
  have hnat : 2 ^ n ≤ 144 * (2 ^ (4 * P.roundTrips * P.msgQubits)) ^ 2 := by exact_mod_cast hreal
  have hlt : 2 ^ n < 2 ^ (4 * P.totalQubits + 8) := by
    have e : (2 ^ (4 * P.roundTrips * P.msgQubits)) ^ 2 = 2 ^ (4 * P.totalQubits) := by
      rw [← pow_mul]; unfold QCommProtocol.totalQubits; ring_nf
    rw [e] at hnat
    calc 2 ^ n ≤ 144 * 2 ^ (4 * P.totalQubits) := hnat
      _ < 2 ^ 8 * 2 ^ (4 * P.totalQubits) := by
          have := Nat.one_le_two_pow (n := 4 * P.totalQubits); omega
      _ = 2 ^ (4 * P.totalQubits + 8) := by rw [← pow_add]; ring_nf
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

/-- `ipBool n` agrees pointwise with `PNP.GPWQueryToCommClassLiftingCore.ipFn n`. -/
theorem ipBool_eq_ipFn (n : Nat) (x y : Fin n → Bool) : ipBool n x y = ipFn n x y := by
  have hsgn : (PNP.BPSNOFDiscrepancyAndGIPBounds.sgn (ipFn n x y) : ℝ) = sgn (ipBool n x y) := by
    rw [← ipSign_eq, ipFn, PNP.BPSNOFDiscrepancyAndGIPBounds.gip,
      PNP.BPSNOFDiscrepancyAndGIPBounds.sgn_xorFinset]
    push_cast
    unfold ipSign
    refine Finset.prod_congr rfl fun r _ => ?_
    have hall : (List.finRange 2).all (fun j => (if j = 0 then x else y) r) = (x r && y r) := by
      have h2 : List.finRange 2 = [0, 1] := by decide
      rw [h2]
      simp
    rw [hall]
    cases x r && y r <;> norm_num [sgn, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
  cases h1 : ipBool n x y <;> cases h2 : ipFn n x y
  · rfl
  · norm_num [h1, h2, sgn, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn] at hsgn
  · norm_num [h1, h2, sgn, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn] at hsgn
  · rfl

/-- **Inner product (`ipFn`) requires linear quantum communication (`ip_quantum_lb_ipFn`).**
Restates `ip_quantum_lb` directly for the published `ipFn n` function, directly contrasting with
the classical bound `ip_bpp_lb` and the `O(√n log n)` quantum upper bound for `disjFn`. -/
theorem ip_quantum_lb_ipFn (hn : 3 ≤ n) {A C B : Type} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] [DecidableEq B]
    (P : QCommProtocol (Fin n → Bool) (Fin n → Bool) A C B)
    (hP : P.ComputesWithError (ipFn n) (1 / 3)) : n ≤ 4 * P.totalQubits + 8 := by
  apply ip_quantum_lb hn P
  intro x y
  rw [ipBool_eq_ipFn]
  exact hP x y

end InnerProduct

end PNP.BCW98QuantumVsClassicalDisjSepTheorem
