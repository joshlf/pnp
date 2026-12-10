/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25ConfidencePotentialCore

/-!
# KS '25 Section 4.2: Rewind-Simulation Protocol `Π'`, State Invariants, and Depth Bound

This module formalizes Section 4.2 (`Equations (14)–(22)`, `Lemmas 4.6–4.9`, and `Corollary 4.10`)
of Yael Tauman Kalai and Raghuvansh R. Saxena, *Polynomial Size, Short-Circuit Resilient Circuits
for `NC`* (*ITCS 2025*, LIPIcs Vol. 325, Art. 90,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`).

## Main Contents

1. **Simulation Vertex Space & Potential `Φ` (`Equations (14)–(16)`):**
   - Defines `SimVertex`, `simSet`, `simPhi`, and `simRt`, proving the exact cardinality bound
     `|V'| = |V| ^ (2 * c + 2) * (∇ + 1) ^ 3` and `simPhi v' ≤ 5 * ∇`.
2. **Forward & Rewind Transitions (`Equations (17)–(22)`):**
   - Defines `maxPowDiv`, `minFinWhere`, `simFwdA`, `simRewA`, `simFwdB`, `simRewB`, `simKind`,
     `simHasEdge`, `simAliceConsistent`, `simBobConsistent`, and the strict-DAG simulation protocol
     `simProtocol N` (ranked by `simPhi`, with `maxOutDeg ≤ max 1 N.proto.maxOutDeg + 1`).
3. **Inductive State Invariants & Step Properties (`Section 4.2.1`, `Lemmas 4.6–4.9`, `Cor. 4.10`):**
   - Proves `SimInvariant` and `simInvariant_step` establishing `Lemma 4.6` across all vertices
     reachable from `rt'`, forward step properties `Lemma 4.7`, repaired rewind step properties
     `Lemma 4.8`, potential and layer step properties `Lemma 4.9`, and the protocol depth bound
     `Corollary 4.10` (`(simProtocol N).depth ≤ 5 * ksNabla B c ≤ 150 * c * ksTheta B c`).

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25ConfidenceAndSimulationCore

open Classical
open scoped BigOperators
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore
open PNP.KS25ConfidencePotentialCore

/-! ## Section 3: Rewind-Simulation Protocol `Π'` (`Equations (14)–(22)`), `Lemmas 4.6–4.9`, and `Cor. 4.10` -/

/-- State vertex `v' ∈ V'` of the rewind-simulation DAG-protocol `Π'` (`Equations (14)–(15)`). -/
structure SimVertex (V : Type) (c nabla : Nat) where
  -- Current vertex `v(v') ∈ V` being simulated.
  v : V
  -- Candidate next vertex `nxt(v') ∈ V` (`rt` iff none is under consideration).
  nxt : V
  -- Stored Alice rewind checkpoints `v_{i, A}(v')` for `i = k.val + 1 ∈ [1, c]`.
  memA : Fin c → V
  -- Stored Bob rewind checkpoints `v_{i, B}(v')` for `i = k.val + 1 ∈ [1, c]`.
  memB : Fin c → V
  -- Current confidence counter `cnf(v') ∈ [0, ∇]`.
  cnf : Fin (nabla + 1)
  -- Cumulative Alice rewind counter `rew_A(v') ∈ [0, ∇]`.
  rewA : Fin (nabla + 1)
  -- Cumulative Bob rewind counter `rew_B(v') ∈ [0, ∇]`.
  rewB : Fin (nabla + 1)

/-- Canonical equivalence between `SimVertex V c nabla` and its Cartesian product representation
(`Equation (14)`). -/
def simVertexEquiv (V : Type) (c nabla : Nat) :
    SimVertex V c nabla ≃
      V × V × (Fin c → V) × (Fin c → V) ×
        Fin (nabla + 1) × Fin (nabla + 1) × Fin (nabla + 1) where
  toFun s := (s.v, s.nxt, s.memA, s.memB, s.cnf, s.rewA, s.rewB)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _⟩; rfl

-- Finite enumeration instance for `SimVertex V c nabla` via `simVertexEquiv`.
noncomputable instance instFintypeSimVertex {V : Type} [Fintype V] (c nabla : Nat) :
    Fintype (SimVertex V c nabla) :=
  Fintype.ofEquiv _ (simVertexEquiv V c nabla).symm

/-- Exact state-space cardinality `|V'| = |V|^(2 * c + 2) * (∇ + 1)^3` (`Equation (14)`). -/
theorem card_simVertex {V : Type} [Fintype V] (c nabla : Nat) :
    Fintype.card (SimVertex V c nabla) =
      Fintype.card V ^ (2 * c + 2) * (nabla + 1) ^ 3 := by
  rw [Fintype.card_congr (simVertexEquiv V c nabla)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hV : Fintype.card V * (Fintype.card V * (Fintype.card V ^ c * Fintype.card V ^ c)) =
      Fintype.card V ^ (2 * c + 2) := by
    have : 2 * c + 2 = 1 + 1 + c + c := by omega
    rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    ring
  calc
    Fintype.card V *
        (Fintype.card V *
          (Fintype.card V ^ c *
            (Fintype.card V ^ c * ((nabla + 1) * ((nabla + 1) * (nabla + 1))))))
      = (Fintype.card V * (Fintype.card V * (Fintype.card V ^ c * Fintype.card V ^ c))) *
          ((nabla + 1) ^ 3) := by ring
    _ = Fintype.card V ^ (2 * c + 2) * (nabla + 1) ^ 3 := by rw [hV]

/-- Active checkpoint set `S(v') = {v(v')} ∪ {v_{i,A}(v')} ∪ {v_{i,B}(v')}` (`Section 4.2`). -/
def simSet {V : Type} [DecidableEq V] {c nabla : Nat} (v' : SimVertex V c nabla) : Finset V :=
  insert v'.v ((Finset.univ.image v'.memA) ∪ (Finset.univ.image v'.memB))

/-- Membership characterization for `simSet v'`. -/
theorem mem_simSet {V : Type} [DecidableEq V] {c nabla : Nat} {v' : SimVertex V c nabla} {w : V} :
    w ∈ simSet v' ↔ (w = v'.v ∨ (∃ k : Fin c, v'.memA k = w) ∨ (∃ k : Fin c, v'.memB k = w)) := by
  simp [simSet]

/-- Potential function `Φ(v') = 2 * (rew_A(v') + rew_B(v')) + cnf(v') ≤ 5 * ∇` (`Lemma 4.9(1)`). -/
def simPhi {V : Type} {c nabla : Nat} (v' : SimVertex V c nabla) : Nat :=
  2 * (v'.rewA.val + v'.rewB.val) + v'.cnf.val

/-- Every state in `SimVertex V c nabla` has `simPhi v' ≤ 5 * nabla`. -/
theorem simPhi_le_five_mul {V : Type} {c nabla : Nat} (v' : SimVertex V c nabla) :
    simPhi v' ≤ 5 * nabla := by
  unfold simPhi
  have h1 := v'.rewA.isLt
  have h2 := v'.rewB.isLt
  have h3 := v'.cnf.isLt
  omega

/-- Root state `rt' = (rt, rt, ((rt, rt))_{i∈[c]}, (0, 0, 0))` (`Equation (16)`). -/
def simRt {V : Type} (rt : V) (c nabla : Nat) : SimVertex V c nabla where
  v := rt
  nxt := rt
  memA := fun _ => rt
  memB := fun _ => rt
  cnf := ⟨0, Nat.zero_lt_succ nabla⟩
  rewA := ⟨0, Nat.zero_lt_succ nabla⟩
  rewB := ⟨0, Nat.zero_lt_succ nabla⟩

/-- Clamp `x : Nat` into `Fin (nabla + 1)` (`= x` whenever `x ≤ nabla`). -/
def mkFinNabla (nabla x : Nat) : Fin (nabla + 1) :=
  ⟨min x nabla, by omega⟩

/-- Whenever `x ≤ nabla`, `(mkFinNabla nabla x).val = x`. -/
@[simp] theorem mkFinNabla_val_of_le {nabla x : Nat} (h : x ≤ nabla) :
    (mkFinNabla nabla x).val = x :=
  Nat.min_eq_left h

/-- Largest exponent `i' ∈ [0, k]` such that `B ^ i' ∣ z` (`Equations (17) & (19)`). -/
def maxPowDiv (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z => if B ^ (k + 1) ∣ z then k + 1 else maxPowDiv B k z

/-- Specification of `maxPowDiv B c z`: bounded by `c`, `B^(maxPowDiv B c z) ∣ z`, and maximal. -/
theorem maxPowDiv_spec (B : Nat) :
    ∀ (c z : Nat),
      maxPowDiv B c z ≤ c ∧
      B ^ maxPowDiv B c z ∣ z ∧
      (∀ j : Nat, maxPowDiv B c z < j → j ≤ c → ¬(B ^ j ∣ z))
  | 0, z => ⟨Nat.le_refl 0, by simp [maxPowDiv], fun j hj1 hj2 => by omega⟩
  | k + 1, z => by
      simp only [maxPowDiv]
      by_cases hdvd : B ^ (k + 1) ∣ z
      · simp only [hdvd, ↓reduceIte]
        exact ⟨Nat.le_refl _, trivial, fun j hj1 hj2 => by omega⟩
      · simp only [hdvd, ↓reduceIte]
        have ⟨hle, hdiv, hmax⟩ := maxPowDiv_spec B k z
        refine ⟨Nat.le_succ_of_le hle, hdiv, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k + 1
        · subst hjk; exact hdvd
        · exact hmax j hj1 (by omega)

/-- Smallest index `k : Fin c` satisfying `P k`, defaulting to `⟨c - 1, _⟩` (`i'' = c`) if none
exists (`Equations (18) & (20)`). -/
noncomputable def minFinWhere {c : Nat} (hc : 2 ≤ c) (P : Fin c → Prop) : Fin c :=
  if hex : ∃ k : Fin c, P k then
    (Finset.univ.filter fun k => P k).min'
      (let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
  else
    ⟨c - 1, by omega⟩

/-- Specification of `minFinWhere hc P`. -/
theorem minFinWhere_spec {c : Nat} (hc : 2 ≤ c) (P : Fin c → Prop) :
    ((∃ k : Fin c, P k) ∧ P (minFinWhere hc P) ∧
      ∀ k : Fin c, k.val < (minFinWhere hc P).val → ¬P k) ∨
    ((∀ k : Fin c, ¬P k) ∧ minFinWhere hc P = ⟨c - 1, by omega⟩) := by
  by_cases hex : ∃ k : Fin c, P k
  · left
    have hmem : minFinWhere hc P ∈ Finset.univ.filter fun k => P k := by
      unfold minFinWhere
      simp only [hex, ↓reduceDIte]
      exact Finset.min'_mem _ _
    refine ⟨hex, (Finset.mem_filter.mp hmem).2, fun k hklt hPk => ?_⟩
    have hk_in : k ∈ Finset.univ.filter fun j => P j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hPk⟩
    have hle : minFinWhere hc P ≤ k := by
      unfold minFinWhere
      simp only [hex, ↓reduceDIte]
      exact Finset.min'_le _ k hk_in
    exact Nat.not_le.mpr hklt hle
  · right
    refine ⟨fun k hk => hex ⟨k, hk⟩, ?_⟩
    unfold minFinWhere
    simp [hex]

/-- Alice's primary rewind index `i''_1 - 1 ∈ Fin c` (`Equation (18)`). -/
noncomputable def aliceRewIdx1 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : Fin c :=
  minFinWhere N.c_ge_two fun k => N.d (u'.memA k) < N.d u'.v

/-- Specification of `aliceRewIdx1 N u'`. -/
theorem aliceRewIdx1_spec {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (u' : SimVertex V c (ksNabla B c)) :
    ((∃ k : Fin c, N.d (u'.memA k) < N.d u'.v) ∧
      N.d (u'.memA (aliceRewIdx1 N u')) < N.d u'.v ∧
      ∀ k : Fin c, k.val < (aliceRewIdx1 N u').val → ¬(N.d (u'.memA k) < N.d u'.v)) ∨
    ((∀ k : Fin c, ¬(N.d (u'.memA k) < N.d u'.v)) ∧
      aliceRewIdx1 N u' = ⟨c - 1, by have := N.c_ge_two; omega⟩) :=
  minFinWhere_spec N.c_ge_two fun k => N.d (u'.memA k) < N.d u'.v

/-- Alice's secondary checkpoint-reset index `i''_2 - 1 ∈ Fin c` (`Equation (18)`). -/
noncomputable def aliceRewIdx2 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : Fin c :=
  let k1 := aliceRewIdx1 N u'
  minFinWhere N.c_ge_two fun k =>
    k1.val ≤ k.val ∧ ∃ hlt : k.val + 1 < c, N.d (u'.memA ⟨k.val + 1, hlt⟩) < N.d (u'.memA k1)

/-- Specification of `aliceRewIdx2 N u'`. -/
theorem aliceRewIdx2_spec {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (u' : SimVertex V c (ksNabla B c)) :
    let k1 := aliceRewIdx1 N u'
    let P : Fin c → Prop := fun k =>
      k1.val ≤ k.val ∧ ∃ hlt : k.val + 1 < c, N.d (u'.memA ⟨k.val + 1, hlt⟩) < N.d (u'.memA k1)
    ((∃ k : Fin c, P k) ∧ P (aliceRewIdx2 N u') ∧
      ∀ k : Fin c, k.val < (aliceRewIdx2 N u').val → ¬P k) ∨
    ((∀ k : Fin c, ¬P k) ∧ aliceRewIdx2 N u' = ⟨c - 1, by have := N.c_ge_two; omega⟩) :=
  minFinWhere_spec N.c_ge_two _

/-- Bob's rewind index `i'' - 1 ∈ Fin c`, defaulting to `c - 1` (`i'' = c`, `[KS25-LEM48]`,
`Equation (20)`). -/
noncomputable def bobRewIdx {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : Fin c :=
  minFinWhere N.c_ge_two fun k => N.d (u'.memB k) < N.d u'.v

/-- Specification of `bobRewIdx N u'`. -/
theorem bobRewIdx_spec {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (u' : SimVertex V c (ksNabla B c)) :
    ((∃ k : Fin c, N.d (u'.memB k) < N.d u'.v) ∧
      N.d (u'.memB (bobRewIdx N u')) < N.d u'.v ∧
      ∀ k : Fin c, k.val < (bobRewIdx N u').val → ¬(N.d (u'.memB k) < N.d u'.v)) ∨
    ((∀ k : Fin c, ¬(N.d (u'.memB k) < N.d u'.v)) ∧
      bobRewIdx N u' = ⟨c - 1, by have := N.c_ge_two; omega⟩) :=
  minFinWhere_spec N.c_ge_two fun k => N.d (u'.memB k) < N.d u'.v

/-- Alice forward transition `u'_u` along `(v(u'), u) ∈ E` (`Equation (17)`). -/
def simFwdA {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) (u : V) : SimVertex V c (ksNabla B c) :=
  let i' := maxPowDiv B c (N.d u'.v)
  let cnf' := mkFinNabla (ksNabla B c) (u'.cnf.val + 1)
  if u'.cnf.val = confC B c (N.d u'.v) then
    { u' with nxt := u, cnf := cnf' }
  else if confC B c (N.d u'.v + 1) ≤ u'.cnf.val + 1 then
    { v := u'.nxt
      nxt := N.proto.rt
      memA := fun k => if k.val < i' then u'.v else u'.memA k
      memB := fun k => if k.val < i' then u'.nxt else u'.memB k
      cnf := cnf'
      rewA := u'.rewA
      rewB := u'.rewB }
  else
    { u' with cnf := cnf' }

/-- Alice rewind transition `u'_r` (`Equation (18)`). -/
noncomputable def simRewA {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : SimVertex V c (ksNabla B c) :=
  let k1 := aliceRewIdx1 N u'
  let k2 := aliceRewIdx2 N u'
  let C' := confC B c (N.d (u'.memA k1)) + 1
  let cnf' := mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)
  let rewA' := mkFinNabla (ksNabla B c) (u'.rewA.val + 1)
  if u'.cnf.val ≤ C' then
    { v := u'.memA k1
      nxt := N.proto.rt
      memA := fun k => if k.val ≤ k2.val then u'.memA k1 else u'.memA k
      memB := fun k => if k.val ≤ k2.val then N.proto.rt else u'.memB k
      cnf := cnf'
      rewA := rewA'
      rewB := u'.rewB }
  else if u'.cnf.val ≤ confC B c (N.d u'.v) + 1 then
    { u' with nxt := N.proto.rt, cnf := cnf', rewA := rewA' }
  else
    { u' with cnf := cnf', rewA := rewA' }

/-- Bob forward transition `u'_u` along `(v(u'), u) ∈ E` (`Equation (19)`). -/
def simFwdB {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) (u : V) : SimVertex V c (ksNabla B c) :=
  let i' := maxPowDiv B c (N.d u'.v + 1)
  let cnf' := mkFinNabla (ksNabla B c) (u'.cnf.val + 1)
  if u'.cnf.val = confC B c (N.d u'.v) then
    { u' with nxt := u, cnf := cnf' }
  else if confC B c (N.d u'.v + 1) ≤ u'.cnf.val + 1 then
    { v := u'.nxt
      nxt := N.proto.rt
      memA := fun k => if k.val < i' then u'.nxt else u'.memA k
      memB := fun k => if k.val < i' then N.proto.rt else u'.memB k
      cnf := cnf'
      rewA := u'.rewA
      rewB := u'.rewB }
  else
    { u' with cnf := cnf' }

/-- Bob rewind transition `u'_r` (`Equation (20)`). -/
noncomputable def simRewB {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : SimVertex V c (ksNabla B c) :=
  let idxB := bobRewIdx N u'
  let C' := confC B c (N.d (u'.memB idxB)) + 1
  let cnf' := mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)
  let rewB' := mkFinNabla (ksNabla B c) (u'.rewB.val + 1)
  if u'.cnf.val ≤ C' then
    { v := u'.memB idxB
      nxt := N.proto.rt
      memA := fun k => u'.memA (if k.val ≤ idxB.val then idxB else k)
      memB := fun k => u'.memB (if k.val ≤ idxB.val then idxB else k)
      cnf := cnf'
      rewA := u'.rewA
      rewB := rewB' }
  else if u'.cnf.val ≤ confC B c (N.d u'.v) + 1 then
    { u' with nxt := N.proto.rt, cnf := cnf', rewB := rewB' }
  else
    { u' with cnf := cnf', rewB := rewB' }

/-- Unified forward transition `u'_u` dispatching on `N.proto.kind u'.v`. -/
noncomputable def simFwdTarget {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) (u : V) : SimVertex V c (ksNabla B c) :=
  if N.proto.kind u'.v = .bob then simFwdB N u' u else simFwdA N u' u

/-- Unified rewind transition `u'_r` dispatching on `N.proto.kind u'.v`. -/
noncomputable def simRewindTarget {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : SimVertex V c (ksNabla B c) :=
  if N.proto.kind u'.v = .bob then simRewB N u' else simRewA N u'

/-- Node partition `V' = V'_A ∪ V'_B ∪ V'_O` and output values `o'_{v'}` (`Section 4.2`). -/
noncomputable def simKind {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) : DagNodeKind O :=
  match N.proto.kind u'.v with
  | .out o => .out o
  | .alice =>
      if u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧ u'.cnf.val < ksNabla B c then
        .alice
      else
        .out (defaultProtocolOut N.proto)
  | .bob =>
      if u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧ u'.cnf.val < ksNabla B c then
        .bob
      else
        .out (defaultProtocolOut N.proto)

/-- Unfolding `simKind N u' = .alice` into `N.proto.kind u'.v = .alice` and counter bounds. -/
theorem simKind_eq_alice_iff {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (u' : SimVertex V c (ksNabla B c)) :
    simKind N u' = .alice ↔
      N.proto.kind u'.v = .alice ∧
      u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧ u'.cnf.val < ksNabla B c := by
  unfold simKind
  cases hk : N.proto.kind u'.v with
  | alice => simp only [hk]; split <;> simp_all
  | bob => simp only [hk]; split <;> simp_all
  | out o => simp [hk]

/-- Unfolding `simKind N u' = .bob` into `N.proto.kind u'.v = .bob` and counter bounds. -/
theorem simKind_eq_bob_iff {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (u' : SimVertex V c (ksNabla B c)) :
    simKind N u' = .bob ↔
      N.proto.kind u'.v = .bob ∧
      u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧ u'.cnf.val < ksNabla B c := by
  unfold simKind
  cases hk : N.proto.kind u'.v with
  | alice => simp only [hk]; split <;> simp_all
  | bob => simp only [hk]; split <;> simp_all
  | out o => simp [hk]

/-- Every non-output state `u'` of `simProtocol N` has all three counters strictly below `∇`. -/
theorem simKind_isOut_false_bounds {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {u' : SimVertex V c (ksNabla B c)}
    (hno : (simKind N u').isOut = false) :
    u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧ u'.cnf.val < ksNabla B c := by
  cases hk : simKind N u' with
  | alice => exact ((simKind_eq_alice_iff N u').mp hk).2
  | bob => exact ((simKind_eq_bob_iff N u').mp hk).2
  | out o => rw [hk] at hno; exact nomatch hno

/-- Directed edge predicate `(u', v') ∈ E'` of `simProtocol N` (`Equations (17)–(20)`). -/
def simHasEdge {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' v' : SimVertex V c (ksNabla B c)) : Prop :=
  (simKind N u').isOut = false ∧
    (v' = simRewindTarget N u' ∨
      ∃ u : V, (u'.v, u) ∈ N.proto.edges ∧ v' = simFwdTarget N u' u)

/-- Alice's rectangle consistency test `x ∈ (R_{nxt(v')})_A ∩ ⋂_{w ∈ S(v')} (R_w)_A` (`Eq. (21)`). -/
def simAliceConsistent {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) (x : X) : Prop :=
  x ∈ rectA (N.proto.rect u'.nxt) ∧ ∀ w ∈ simSet u', x ∈ rectA (N.proto.rect w)

/-- Bob's rectangle consistency test `y ∈ (R_{nxt(v')})_B ∩ ⋂_{w ∈ S(v')} (R_w)_B` (`Eq. (22)`). -/
def simBobConsistent {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (u' : SimVertex V c (ksNabla B c)) (y : Y) : Prop :=
  y ∈ rectB (N.proto.rect u'.nxt) ∧ ∀ w ∈ simSet u', y ∈ rectB (N.proto.rect w)

/-- For every vertex `w : V` in a `NormalizedDagProtocol`, `confC B c (N.d w) + 1 ≤ ksNabla B c`. -/
theorem confC_d_add_one_le_ksNabla {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) (w : V) :
    confC B c (N.d w) + 1 ≤ ksNabla B c := by
  have hle : confC B c (N.d w) ≤ confC B c (B ^ (c - 1)) := confC_mono (N.d_le_top w)
  have hlt : confC B c (B ^ (c - 1)) < ksNabla B c :=
    (ks25_eq13_theta_spec N.base_ge_four N.c_ge_two).2.2.2.2
  omega

/-- Along any active state `u'` (`(simKind N u').isOut = false`), `simFwdTarget N u' u` never
coincides with `simRewindTarget N u'` because rewinds strictly increment `rewA + rewB`. -/
theorem simFwdTarget_ne_simRewindTarget {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' : SimVertex V c (ksNabla B c)} (hno : (simKind N u').isOut = false) (u : V) :
    simFwdTarget N u' u ≠ simRewindTarget N u' := by
  have hbounds : u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c := by
    unfold simKind at hno
    cases hk : N.proto.kind u'.v with
    | out o => simp [hk, DagNodeKind.isOut] at hno
    | alice =>
        simp only [hk] at hno
        split at hno
        · next h => exact ⟨h.1, h.2.1⟩
        · simp [DagNodeKind.isOut] at hno
    | bob =>
        simp only [hk] at hno
        split at hno
        · next h => exact ⟨h.1, h.2.1⟩
        · simp [DagNodeKind.isOut] at hno
  intro heq
  have hf_sum : (simFwdTarget N u' u).rewA.val + (simFwdTarget N u' u).rewB.val =
      u'.rewA.val + u'.rewB.val := by
    unfold simFwdTarget simFwdB simFwdA
    split <;> (dsimp only; split <;> [rfl; split <;> rfl])
  have hr_sum : (simRewindTarget N u').rewA.val + (simRewindTarget N u').rewB.val =
      u'.rewA.val + u'.rewB.val + 1 := by
    unfold simRewindTarget simRewB simRewA
    by_cases hkb : N.proto.kind u'.v = .bob
    · simp only [hkb, ↓reduceIte]
      have hrb : (mkFinNabla (ksNabla B c) (u'.rewB.val + 1)).val = u'.rewB.val + 1 :=
        mkFinNabla_val_of_le (by omega)
      split <;> [simp [hrb]; split <;> simp [hrb]] <;> omega
    · simp only [hkb, ↓reduceIte]
      have hra : (mkFinNabla (ksNabla B c) (u'.rewA.val + 1)).val = u'.rewA.val + 1 :=
        mkFinNabla_val_of_le (by omega)
      split <;> [simp [hra]; split <;> simp [hra]] <;> omega
  rw [heq] at hf_sum
  omega

/-- Every `simHasEdge N u' v'` strictly increases `simPhi` (`simPhi u' < simPhi v'`). -/
theorem simHasEdge_phi_lt {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)} (hed : simHasEdge N u' v') :
    simPhi u' < simPhi v' := by
  rcases hed with ⟨hno, hrew | ⟨u, _, rfl⟩⟩
  · subst hrew
    have hbounds : u'.rewA.val < ksNabla B c ∧ u'.rewB.val < ksNabla B c ∧
        u'.cnf.val < ksNabla B c := by
      unfold simKind at hno
      cases hk : N.proto.kind u'.v with
      | out o => simp [hk, DagNodeKind.isOut] at hno
      | alice =>
          simp only [hk] at hno; split at hno
          · next h => exact h
          · simp [DagNodeKind.isOut] at hno
      | bob =>
          simp only [hk] at hno; split at hno
          · next h => exact h
          · simp [DagNodeKind.isOut] at hno
    unfold simRewindTarget simPhi
    by_cases hkb : N.proto.kind u'.v = .bob
    · simp only [hkb, ↓reduceIte, simRewB]
      set C' := confC B c (N.d (u'.memB (bobRewIdx N u'))) + 1
      have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
      have hC'_pos : 1 ≤ C' := by dsimp [C']; omega
      have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
          max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
      have hrew_val : (mkFinNabla (ksNabla B c) (u'.rewB.val + 1)).val = u'.rewB.val + 1 :=
        mkFinNabla_val_of_le (by omega)
      split <;> [simp only [hcnf_val, hrew_val]; (split <;> simp only [hcnf_val, hrew_val])] <;>
        omega
    · simp only [hkb, ↓reduceIte, simRewA]
      set C' := confC B c (N.d (u'.memA (aliceRewIdx1 N u'))) + 1
      have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
      have hC'_pos : 1 ≤ C' := by dsimp [C']; omega
      have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
          max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
      have hrew_val : (mkFinNabla (ksNabla B c) (u'.rewA.val + 1)).val = u'.rewA.val + 1 :=
        mkFinNabla_val_of_le (by omega)
      split <;> [simp only [hcnf_val, hrew_val]; (split <;> simp only [hcnf_val, hrew_val])] <;>
        omega
  · have hcnf_lt : u'.cnf.val < ksNabla B c := by
      unfold simKind at hno
      cases hk : N.proto.kind u'.v with
      | out o => simp [hk, DagNodeKind.isOut] at hno
      | alice =>
          simp only [hk] at hno; split at hno
          · next h => exact h.2.2
          · simp [DagNodeKind.isOut] at hno
      | bob =>
          simp only [hk] at hno; split at hno
          · next h => exact h.2.2
          · simp [DagNodeKind.isOut] at hno
    have hcnf_val : (mkFinNabla (ksNabla B c) (u'.cnf.val + 1)).val = u'.cnf.val + 1 :=
      mkFinNabla_val_of_le (by omega)
    unfold simFwdTarget simFwdB simFwdA simPhi
    by_cases hkb : N.proto.kind u'.v = .bob <;> simp only [hkb, ↓reduceIte] <;>
      (split <;> [simp only [hcnf_val]; (split <;> simp only [hcnf_val])]) <;> omega

/-- Rewind-simulation DAG-protocol `Π'` (`KS '25 Section 4.2`, `Equations (14)–(22)`). -/
noncomputable def simProtocol {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) :
    DagProtocol X Y O (SimVertex V c (ksNabla B c)) where
  edges := Finset.univ.filter fun p => simHasEdge N p.1 p.2
  kind := simKind N
  rt := simRt N.proto.rt c (ksNabla B c)
  msgA := fun u' x =>
    if simAliceConsistent N u' x then simFwdA N u' (N.proto.msgA u'.v x) else simRewA N u'
  msgB := fun u' y =>
    if simBobConsistent N u' y then simFwdB N u' (N.proto.msgB u'.v y) else simRewB N u'
  rank := simPhi
  strict_dag := fun {u' v'} huv => simHasEdge_phi_lt N (Finset.mem_filter.mp huv).2
  out_no_out := fun {u' _ o} hko huv => by
    have hno := (Finset.mem_filter.mp huv).2.1
    rw [hko] at hno; exact nomatch hno
  nonOut_has_out := fun u' hno =>
    ⟨simRewindTarget N u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hno, Or.inl rfl⟩⟩⟩
  msgA_mem := fun {u'} x hk => by
    have ⟨hkA, hbounds⟩ := (simKind_eq_alice_iff N u').mp hk
    have hno : (simKind N u').isOut = false := by rw [hk]; rfl
    have hnb : N.proto.kind u'.v ≠ .bob := by rw [hkA]; exact fun h => nomatch h
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hno, ?_⟩
    by_cases hcons : simAliceConsistent N u' x
    · simp only [hcons, ↓reduceIte]
      exact Or.inr ⟨N.proto.msgA u'.v x, N.proto.msgA_mem x hkA, by simp [simFwdTarget, hnb]⟩
    · simp only [hcons, ↓reduceIte]
      exact Or.inl (by simp [simRewindTarget, hnb])
  msgB_mem := fun {u'} y hk => by
    have ⟨hkB, hbounds⟩ := (simKind_eq_bob_iff N u').mp hk
    have hno : (simKind N u').isOut = false := by rw [hk]; rfl
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hno, ?_⟩
    by_cases hcons : simBobConsistent N u' y
    · simp only [hcons, ↓reduceIte]
      exact Or.inr ⟨N.proto.msgB u'.v y, N.proto.msgB_mem y hkB, by simp [simFwdTarget, hkB]⟩
    · simp only [hcons, ↓reduceIte]
      exact Or.inl (by simp [simRewindTarget, hkB])

/-- Edge membership characterization for `simProtocol N`. -/
@[simp] theorem mem_simProtocol_edges {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)} :
    (u', v') ∈ (simProtocol N).edges ↔ simHasEdge N u' v' := by
  simp [simProtocol]

/-- Exact size and maximum out-degree bound (`maxOutDeg ≤ N.proto.maxOutDeg + 1`) of `simProtocol`. -/
theorem simProtocol_size_and_outDeg {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) :
    (simProtocol N).size = N.proto.size ^ (2 * c + 2) * (ksNabla B c + 1) ^ 3 ∧
    (simProtocol N).maxOutDeg ≤ N.proto.maxOutDeg + 1 := by
  refine ⟨card_simVertex c (ksNabla B c), ?_⟩
  unfold DagProtocol.maxOutDeg
  apply Finset.sup_le
  intro u' _
  have hsub : (simProtocol N).outNeighbors u' ⊆
      insert (simRewindTarget N u') ((N.proto.outNeighbors u'.v).image (simFwdTarget N u')) := by
    intro v' hv'
    rw [DagProtocol.mem_outNeighbors, mem_simProtocol_edges] at hv'
    rcases hv'.2 with rfl | ⟨u, hu, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨u, (N.proto.mem_outNeighbors).mpr hu, rfl⟩)
  calc
    ((simProtocol N).outNeighbors u').card
      ≤ (insert (simRewindTarget N u')
          ((N.proto.outNeighbors u'.v).image (simFwdTarget N u'))).card :=
        Finset.card_le_card hsub
    _ ≤ ((N.proto.outNeighbors u'.v).image (simFwdTarget N u')).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (N.proto.outNeighbors u'.v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ N.proto.maxOutDeg + 1 := Nat.add_le_add_right (N.proto.outDeg_le_maxOutDeg u'.v) 1

/-- Inductive invariant bundle for reachable states of `simProtocol N` (`Lemma 4.6`, items 1–4,
plus `nxt_edge : nxt ≠ rt → (v, nxt) ∈ E`). -/
structure SimInvariant {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    (v' : SimVertex V c (ksNabla B c)) : Prop where
  -- `Lemma 4.6(1a)`: `d(v_{i,A}(v')) = B^i * ⌊d(v(v')) / B^i⌋`.
  memA_d : ∀ k : Fin c, N.d (v'.memA k) = zTrunc B (N.d v'.v) (k.val + 1)
  -- `Lemma 4.6(1b)`: `d(v_{i,B}(v')) = d(v_{i,A}(v')) + 1` if `d(v_{i,A}(v')) < d(v(v'))`, else `0`.
  memB_d : ∀ k : Fin c, N.d (v'.memB k) =
    if N.d (v'.memA k) < N.d v'.v then N.d (v'.memA k) + 1 else 0
  -- `Lemma 4.6(2a)`: `cnf(v') < C(d(v(v')) + 1)`.
  cnf_lt : v'.cnf.val < confC B c (N.d v'.v + 1)
  -- `Lemma 4.6(2b)`: if `v(v') ∈ V_B`, then `C(1) ≤ cnf(v')`.
  cnf_ge_bob : N.proto.kind v'.v = .bob → confC B c 1 ≤ v'.cnf.val
  -- `Lemma 4.6(3)`: checkpoint lower bound on `cnf(v')`.
  cnf_gt_mem : ∀ k : Fin c,
    N.d (v'.memA k) + (if N.proto.kind v'.v = .bob then 1 else 0) < N.d v'.v →
    confC B c (N.d (v'.memA k) + (if N.proto.kind v'.v = .bob then 1 else 0)) < v'.cnf.val
  -- `Lemma 4.6(4a)`: `cnf(v') ≤ C(d(v(v'))) ↔ nxt(v') = rt`.
  nxt_iff_cnf : v'.cnf.val ≤ confC B c (N.d v'.v) ↔ v'.nxt = N.proto.rt
  -- `Lemma 4.6(4b)` (strengthened): whenever `nxt(v') ≠ rt`, `(v(v'), nxt(v')) ∈ E`.
  nxt_edge : v'.nxt ≠ N.proto.rt → (v'.v, v'.nxt) ∈ N.proto.edges

/-- Derived corollaries of `SimInvariant N v'` (`Lemma 4.6(1) & (4)` corollaries + `cnf < ∇` on
non-output layers). -/
theorem SimInvariant.corollaries {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    {N : NormalizedDagProtocol X Y O V B c} {v' : SimVertex V c (ksNabla B c)}
    (h : SimInvariant N v') :
    (∀ w ∈ simSet v', N.d w ≤ N.d v'.v) ∧
    v'.memA ⟨c - 1, by have := N.c_ge_two; omega⟩ = N.proto.rt ∧
    (∀ k₁ k₂ : Fin c, k₁.val ≤ k₂.val → N.d (v'.memA k₂) ≤ N.d (v'.memA k₁)) ∧
    (N.proto.kind v'.v = .bob → ∀ k : Fin c, 0 < N.d (v'.memB k)) ∧
    (v'.nxt = N.proto.rt ↔ N.d v'.v + 1 ≠ N.d v'.nxt) ∧
    (N.d v'.v < B ^ (c - 1) → v'.cnf.val < ksNabla B c) := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases mem_simSet.mp hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Nat.le_refl _
    · rw [h.memA_d k]; exact zTrunc_le B (N.d v'.v) (k.val + 1)
    · rw [h.memB_d k]; split <;> omega
  · apply (N.rt_layer _).mp
    rw [h.memA_d ⟨c - 1, by omega⟩]
    simp only [show c - 1 + 1 = c by omega]
    apply zTrunc_of_lt_pow
    exact Nat.lt_of_le_of_lt (N.d_le_top v'.v)
      (Nat.pow_lt_pow_right (by omega) (by omega : c - 1 < c))
  · intro k₁ k₂ hle
    rw [h.memA_d k₁, h.memA_d k₂]
    exact zTrunc_anti (by omega)
  · intro hbob k
    have hodd : N.d v'.v % 2 = 1 := (N.eq9_bob v'.v).mp hbob
    have heven : N.d (v'.memA k) % 2 = 0 := by
      rw [h.memA_d k]; unfold zTrunc
      rw [Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (B ^ k.val), N.base_even,
        Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
    have hle : N.d (v'.memA k) ≤ N.d v'.v := by
      rw [h.memA_d k]; exact zTrunc_le B (N.d v'.v) (k.val + 1)
    have hlt : N.d (v'.memA k) < N.d v'.v := by omega
    rw [h.memB_d k]; simp [hlt]
  · constructor
    · intro hrt
      rw [hrt, N.rt_d_and_kind.1]; omega
    · intro hne_d
      by_contra hne_rt
      exact hne_d (N.eq9_step (h.nxt_edge hne_rt)).symm
  · intro hlt_top
    have h1 : confC B c (N.d v'.v + 1) ≤ confC B c (B ^ (c - 1)) := confC_mono (by omega)
    have h2 : confC B c (B ^ (c - 1)) < ksNabla B c :=
      (ks25_eq13_theta_spec hb4 hc2).2.2.2.2
    exact Nat.lt_of_lt_of_le h.cnf_lt h1 |>.trans h2

/-- Dividing an odd number `2 * q + 1` or `d + 1` (with `d` even) by an even power `B ^ m` (`1 ≤ m`,
`B % 2 = 0`) leaves the quotient unchanged: `(d + 1) / B ^ m = d / B ^ m`. -/
theorem even_succ_div_even_pow {B d m : Nat} (hb_pos : 2 ≤ B) (hb_even : B % 2 = 0)
    (hd_even : d % 2 = 0) (hm : 1 ≤ m) :
    (d + 1) / B ^ m = d / B ^ m := by
  have hBm_pos : 0 < B ^ m := Nat.pow_pos (by omega)
  have hBm_even : B ^ m % 2 = 0 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
    rw [Nat.mul_mod, hb_even, Nat.mul_zero, Nat.zero_mod]
  have hmod_lt : d % B ^ m + 1 < B ^ m := by
    have hlt : d % B ^ m < B ^ m := Nat.mod_lt d hBm_pos
    have hpar : (d % B ^ m) % 2 = 0 := by
      have hdiv := Nat.div_add_mod d (B ^ m)
      have hm0 : (B ^ m * (d / B ^ m)) % 2 = 0 := by
        rw [Nat.mul_mod, hBm_even, Nat.zero_mul, Nat.zero_mod]
      omega
    omega
  conv_lhs => rw [← Nat.div_add_mod d (B ^ m), Nat.add_assoc, Nat.add_comm (B ^ m * _) _,
    Nat.add_mul_div_left _ _ hBm_pos, Nat.div_eq_of_lt hmod_lt, Nat.zero_add]

/-- If `¬(B ^ m ∣ (d + 1))` (`1 ≤ B`), then `(d + 1) / B ^ m = d / B ^ m`. -/
theorem succ_div_eq_of_not_dvd {B d m : Nat} (hb_pos : 1 ≤ B) (hndvd : ¬(B ^ m ∣ (d + 1))) :
    (d + 1) / B ^ m = d / B ^ m := by
  have hBm_pos : 0 < B ^ m := Nat.pow_pos (by omega)
  have hmod_lt : d % B ^ m + 1 < B ^ m := by
    have hlt : d % B ^ m < B ^ m := Nat.mod_lt d hBm_pos
    by_contra hge
    have heq : d % B ^ m + 1 = B ^ m := by omega
    apply hndvd
    refine ⟨d / B ^ m + 1, ?_⟩
    have hdiv := Nat.div_add_mod d (B ^ m)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  conv_lhs => rw [← Nat.div_add_mod d (B ^ m), Nat.add_assoc, Nat.add_comm (B ^ m * _) _,
    Nat.add_mul_div_left _ _ hBm_pos, Nat.div_eq_of_lt hmod_lt, Nat.zero_add]

/-- Every stored Alice checkpoint layer `zTrunc B z (k + 1)` is even (so `∉ V_B`). -/
theorem zTrunc_succ_even {B : Nat} (hb_even : B % 2 = 0) (z k : Nat) :
    zTrunc B z (k + 1) % 2 = 0 := by
  unfold zTrunc
  rw [Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (B ^ k), hb_even,
    Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]

/-- One-step preservation of `SimInvariant` along any `simHasEdge N u' v'`. -/
theorem simInvariant_step {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)}
    (hu : SimInvariant N u') (hed : simHasEdge N u' v') :
    SimInvariant N v' := by
  have hb4 := N.base_ge_four
  have hc2 := N.c_ge_two
  have hcor := hu.corollaries
  rcases hed with ⟨hno, hrew | ⟨u, hu_edge, rfl⟩⟩
  · -- Rewind edge: Eq. (18) (Alice) or Eq. (20) (Bob)
    subst hrew
    have hbounds : u'.cnf.val < ksNabla B c := (simKind_isOut_false_bounds N hno).2.2
    unfold simRewindTarget
    by_cases hkb : N.proto.kind u'.v = .bob
    · -- Bob rewind: Equation (20)
      simp only [hkb, ↓reduceIte, simRewB]
      set idxB := bobRewIdx N u'
      set C' := confC B c (N.d (u'.memB idxB)) + 1
      have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
      have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
          max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
      have hall_A_lt : ∀ k : Fin c, N.d (u'.memA k) < N.d u'.v := by
        intro k
        have hodd : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
        have hev : N.d (u'.memA k) % 2 = 0 := by
          rw [hu.memA_d k]; exact zTrunc_succ_even N.base_even _ _
        have hle : N.d (u'.memA k) ≤ N.d u'.v := by
          rw [hu.memA_d k]; exact zTrunc_le _ _ _
        omega
      have hall_B_eq : ∀ k : Fin c, N.d (u'.memB k) = N.d (u'.memA k) + 1 := fun k => by
        rw [hu.memB_d k]; simp [hall_A_lt k]
      have hd_idxB_pos : 1 ≤ N.d (u'.memB idxB) := by
        rw [hall_B_eq idxB]; omega
      have hC'_ge : confC B c 1 + 1 ≤ C' :=
        Nat.add_le_add_right (confC_mono hd_idxB_pos) 1
      split
      · -- Eq. (20) Case 1: u'.cnf ≤ C'
        next hle_C' =>
          have hcnf_eq : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
              confC B c (N.d (u'.memB idxB)) := by
            rw [hcnf_val, Nat.max_eq_left hle_C']; simp [C']
          have hbob_new : N.proto.kind (u'.memB idxB) = .bob := by
            apply (N.eq9_bob _).mpr
            rw [hall_B_eq idxB, hu.memA_d idxB]
            have := zTrunc_succ_even N.base_even (N.d u'.v) idxB.val
            omega
          have hmemA_new : ∀ k : Fin c,
              N.d (u'.memA (if k.val ≤ idxB.val then idxB else k)) =
                zTrunc B (N.d (u'.memB idxB)) (k.val + 1) := by
            intro k
            have h1 : zTrunc B (N.d (u'.memB idxB)) (k.val + 1) =
                zTrunc B (N.d (u'.memA idxB)) (k.val + 1) := by
              unfold zTrunc
              rw [hall_B_eq idxB, even_succ_div_even_pow (by omega) N.base_even
                (by rw [hu.memA_d]; exact zTrunc_succ_even N.base_even _ _) (by omega)]
            rw [h1]
            split
            · next hk_le =>
                rw [hu.memA_d idxB]
                have hdiv : B ^ (k.val + 1) ∣ zTrunc B (N.d u'.v) (idxB.val + 1) := by
                  unfold zTrunc
                  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow B (by omega)) _
                obtain ⟨q, hq⟩ := hdiv
                unfold zTrunc at hq ⊢
                rw [hq, Nat.mul_div_right q (Nat.pow_pos (by omega))]
            · next hk_gt =>
                rw [hu.memA_d k, hu.memA_d idxB,
                  zTrunc_idem (by omega) (by omega : idxB.val + 1 ≤ k.val + 1)]
          refine {
            memA_d := hmemA_new
            memB_d := fun k => by
              have hev_k : zTrunc B (N.d (u'.memB idxB)) (k.val + 1) % 2 = 0 :=
                zTrunc_succ_even N.base_even _ _
              have hodd_new : N.d (u'.memB idxB) % 2 = 1 := (N.eq9_bob _).mp hbob_new
              have hle_k : zTrunc B (N.d (u'.memB idxB)) (k.val + 1) ≤ N.d (u'.memB idxB) :=
                zTrunc_le _ _ _
              have hlt_k : N.d (u'.memA (if k.val ≤ idxB.val then idxB else k)) <
                  N.d (u'.memB idxB) := by
                rw [hmemA_new k]; omega
              simp only [hlt_k, ↓reduceIte]
              exact hall_B_eq _
            cnf_lt := by
              dsimp only; rw [hcnf_eq]
              exact confC_strictMono (by omega) (Nat.lt_succ_self _)
            cnf_ge_bob := fun _ => by
              dsimp only; rw [hcnf_eq]
              exact confC_mono hd_idxB_pos
            cnf_gt_mem := fun k hlt_k => by
              dsimp only at hlt_k ⊢
              simp only [hbob_new, ↓reduceIte] at hlt_k ⊢
              rw [hcnf_eq]
              exact confC_strictMono (by omega) hlt_k
            nxt_iff_cnf := by dsimp only; rw [hcnf_eq]; simp
            nxt_edge := fun hne => absurd rfl hne
          }
      · next hgt_C' =>
          have hmax_u : max C' u'.cnf.val = u'.cnf.val := Nat.max_eq_right (by omega)
          have hcnf_eq : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
              u'.cnf.val - 1 := by rw [hcnf_val, hmax_u]
          split
          · -- Eq. (20) Case 2: C' < u'.cnf ≤ C(d(u'.v)) + 1
            next hle_Cu1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_eq]; have := hu.cnf_lt; omega
                cnf_ge_bob := fun _ => by dsimp only; rw [hcnf_eq]; omega
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  rw [hcnf_eq]
                  simp only [hkb, ↓reduceIte, ← hall_B_eq k] at hlt_k ⊢
                  rcases bobRewIdx_spec N u' with ⟨_, _, hmin⟩ | ⟨hnone, _⟩
                  · have hidx_le : idxB.val ≤ k.val := by
                      by_contra hlt_idx
                      exact hmin k (by omega) hlt_k
                    have hmono_A : N.d (u'.memA k) ≤ N.d (u'.memA idxB) :=
                      hcor.2.2.1 idxB k hidx_le
                    have hmono_B : N.d (u'.memB k) ≤ N.d (u'.memB idxB) := by
                      rw [hall_B_eq k, hall_B_eq idxB]; omega
                    have hC_le : confC B c (N.d (u'.memB k)) ≤ C' - 1 := by
                      dsimp [C']; simp [confC_mono hmono_B]
                    omega
                  · exact absurd hlt_k (hnone k)
                nxt_iff_cnf := by dsimp only; rw [hcnf_eq]; simp; omega
                nxt_edge := fun hne => absurd rfl hne
              }
          · -- Eq. (20) Case 3: C(d(u'.v)) + 1 < u'.cnf
            next hgt_Cu1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_eq]; have := hu.cnf_lt; omega
                cnf_ge_bob := fun _ => by dsimp only; rw [hcnf_eq]; omega
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  rw [hcnf_eq]
                  have hle_k : N.d (u'.memA k) + (if N.proto.kind u'.v = .bob then 1 else 0) ≤
                      N.d u'.v := by omega
                  have hC_le : confC B c (N.d (u'.memA k) +
                      (if N.proto.kind u'.v = .bob then 1 else 0)) ≤ confC B c (N.d u'.v) :=
                    confC_mono hle_k
                  omega
                nxt_iff_cnf := by
                  dsimp only; rw [hcnf_eq]
                  have h1 : ¬(u'.cnf.val - 1 ≤ confC B c (N.d u'.v)) := by omega
                  have h2 : ¬(u'.cnf.val ≤ confC B c (N.d u'.v)) := by omega
                  have hne_rt : u'.nxt ≠ N.proto.rt := fun hr => h2 (hu.nxt_iff_cnf.mpr hr)
                  simp [h1, hne_rt]
                nxt_edge := hu.nxt_edge
              }
    · -- Alice rewind: Equation (18)
      have hka : N.proto.kind u'.v = .alice := by
        unfold simKind at hno
        cases hk : N.proto.kind u'.v with
        | alice => rfl
        | bob => exact absurd hk hkb
        | out o => simp [hk, DagNodeKind.isOut] at hno
      simp only [hkb, ↓reduceIte, simRewA]
      set k1 := aliceRewIdx1 N u'
      set k2 := aliceRewIdx2 N u'
      set C' := confC B c (N.d (u'.memA k1)) + 1
      have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
      have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
          max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
      split
      · -- Eq. (18) Case 1: u'.cnf ≤ C'
        next hle_C' =>
          have hcnf_eq : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
              confC B c (N.d (u'.memA k1)) := by
            rw [hcnf_val, Nat.max_eq_left hle_C']; simp [C']
          have hnb_new : N.proto.kind (u'.memA k1) ≠ .bob := by
            intro hb_new
            have hodd := (N.eq9_bob _).mp hb_new
            have hev : N.d (u'.memA k1) % 2 = 0 := by
              rw [hu.memA_d k1]; exact zTrunc_succ_even N.base_even _ _
            omega
          have hk1_le_k2 : k1.val ≤ k2.val := by
            rcases aliceRewIdx2_spec N u' with ⟨_, hP, _⟩ | ⟨_, hdef⟩
            · exact hP.1
            · have : k2.val = c - 1 := congrArg Fin.val hdef
              have := k1.isLt; omega
          have hmid_eq : ∀ k : Fin c, k1.val ≤ k.val → k.val ≤ k2.val →
              N.d (u'.memA k) = N.d (u'.memA k1) := by
            intro k hk1k hkk2
            by_cases heq1 : k.val = k1.val
            · have : k = k1 := Fin.ext heq1; rw [this]
            · have hk_pos : 1 ≤ k.val := by omega
              let km1 : Fin c := ⟨k.val - 1, by omega⟩
              have hkm1_lt : km1.val < k2.val := by dsimp [km1]; omega
              have hkm1_ge : k1.val ≤ km1.val := by dsimp [km1]; omega
              have hle_anti : N.d (u'.memA k) ≤ N.d (u'.memA k1) := hcor.2.2.1 k1 k hk1k
              rcases aliceRewIdx2_spec N u' with ⟨_, _, hmin2⟩ | ⟨hnone2, _⟩
              · have hnotP := hmin2 km1 hkm1_lt
                by_contra hne_d
                apply hnotP
                refine ⟨hkm1_ge, by dsimp [km1]; omega, ?_⟩
                have hfin_eq : (⟨km1.val + 1, by dsimp [km1]; omega⟩ : Fin c) = k := by
                  ext; dsimp [km1]; omega
                rw [hfin_eq]
                change N.d (u'.memA k) < N.d (u'.memA k1); omega
              · have hnotP := hnone2 km1
                by_contra hne_d
                apply hnotP
                refine ⟨hkm1_ge, by dsimp [km1]; omega, ?_⟩
                have hfin_eq : (⟨km1.val + 1, by dsimp [km1]; omega⟩ : Fin c) = k := by
                  ext; dsimp [km1]; omega
                rw [hfin_eq]
                change N.d (u'.memA k) < N.d (u'.memA k1); omega
          have hmemA_new : ∀ k : Fin c,
              N.d (if k.val ≤ k2.val then u'.memA k1 else u'.memA k) =
                zTrunc B (N.d (u'.memA k1)) (k.val + 1) := by
            intro k
            by_cases hle2 : k.val ≤ k2.val
            · simp only [hle2, ↓reduceIte]
              by_cases hle1 : k.val ≤ k1.val
              · rw [hu.memA_d k1]
                have hdiv : B ^ (k.val + 1) ∣ zTrunc B (N.d u'.v) (k1.val + 1) := by
                  unfold zTrunc
                  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow B (by omega)) _
                obtain ⟨q, hq⟩ := hdiv
                unfold zTrunc at hq ⊢
                rw [hq, Nat.mul_div_right q (Nat.pow_pos (by omega))]
              · have h_eq_k := hmid_eq k (by omega) hle2
                rw [← h_eq_k, hu.memA_d k]
                unfold zTrunc
                rw [Nat.mul_div_right _ (Nat.pow_pos (by have := N.base_ge_four; omega))]
            · simp only [hle2, ↓reduceIte]
              have hk1_lt : k1.val < k.val := by omega
              rw [hu.memA_d k, hu.memA_d k1,
                zTrunc_idem (by omega) (by omega : k1.val + 1 ≤ k.val + 1)]
          have hgt_k2_lt : ∀ k : Fin c, ¬(k.val ≤ k2.val) →
              N.d (u'.memA k) < N.d (u'.memA k1) := by
            intro k hnot_le2
            have hk2_lt_c1 : k2.val + 1 < c := by have := k.isLt; omega
            rcases aliceRewIdx2_spec N u' with ⟨_, hP2, _⟩ | ⟨_, hdef2⟩
            · obtain ⟨hlt_c, hlt_d⟩ := hP2.2
              have hle_anti : N.d (u'.memA k) ≤ N.d (u'.memA ⟨k2.val + 1, hlt_c⟩) :=
                hcor.2.2.1 ⟨k2.val + 1, hlt_c⟩ k (by dsimp; omega)
              change N.d (u'.memA ⟨k2.val + 1, hlt_c⟩) < N.d (u'.memA k1) at hlt_d
              omega
            · have : k2.val = c - 1 := congrArg Fin.val hdef2
              omega
          refine {
            memA_d := hmemA_new
            memB_d := fun k => by
              dsimp only
              by_cases hle2 : k.val ≤ k2.val
              · simp only [hle2, ↓reduceIte, Nat.lt_irrefl, N.rt_d_and_kind.1]
              · simp only [hle2, ↓reduceIte]
                have hlt_k1 : N.d (u'.memA k) < N.d (u'.memA k1) := hgt_k2_lt k hle2
                have hk1_le_u : N.d (u'.memA k1) ≤ N.d u'.v := by
                  rw [hu.memA_d k1]; exact zTrunc_le _ _ _
                have hlt_u : N.d (u'.memA k) < N.d u'.v := Nat.lt_of_lt_of_le hlt_k1 hk1_le_u
                simp only [hlt_k1, ↓reduceIte]
                rw [hu.memB_d k]; simp [hlt_u]
            cnf_lt := by
              dsimp only; rw [hcnf_eq]
              exact confC_strictMono (by omega) (Nat.lt_succ_self _)
            cnf_ge_bob := fun hb => absurd hb hnb_new
            cnf_gt_mem := fun k hlt_k => by
              dsimp only at hlt_k ⊢
              simp only [hnb_new, ↓reduceIte, Nat.add_zero] at hlt_k ⊢
              rw [hcnf_eq]
              by_cases hle2 : k.val ≤ k2.val
              · simp only [hle2, ↓reduceIte] at hlt_k
                exact absurd hlt_k (Nat.lt_irrefl _)
              · simp only [hle2, ↓reduceIte] at hlt_k ⊢
                have hk2_1_lt : k2.val + 1 < c := by have := k.isLt; omega
                have hle_k21 : N.d (u'.memA k) ≤ N.d (u'.memA ⟨k2.val + 1, hk2_1_lt⟩) :=
                  hcor.2.2.1 ⟨k2.val + 1, hk2_1_lt⟩ k (by dsimp; omega)
                have hk21_lt_k1 : N.d (u'.memA ⟨k2.val + 1, hk2_1_lt⟩) < N.d (u'.memA k1) :=
                  hgt_k2_lt ⟨k2.val + 1, hk2_1_lt⟩ (by dsimp; omega)
                exact confC_strictMono (by omega) (Nat.lt_of_le_of_lt hle_k21 hk21_lt_k1)
            nxt_iff_cnf := by dsimp only; rw [hcnf_eq]; simp
            nxt_edge := fun hne => absurd rfl hne
          }
      · next hgt_C' =>
          have hmax_u : max C' u'.cnf.val = u'.cnf.val := Nat.max_eq_right (by omega)
          have hcnf_eq : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
              u'.cnf.val - 1 := by rw [hcnf_val, hmax_u]
          split
          · -- Eq. (18) Case 2: C' < u'.cnf ≤ C(d(u'.v)) + 1
            next hle_Cu1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_eq]; have := hu.cnf_lt; omega
                cnf_ge_bob := fun hb => absurd hb hkb
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  rw [hcnf_eq]
                  simp only [hkb, ↓reduceIte, Nat.add_zero] at hlt_k ⊢
                  rcases aliceRewIdx1_spec N u' with ⟨_, _, hmin1⟩ | ⟨hnone1, _⟩
                  · have hk1_le : k1.val ≤ k.val := by
                      by_contra hlt1
                      exact hmin1 k (by omega) hlt_k
                    have hmono_A : N.d (u'.memA k) ≤ N.d (u'.memA k1) := hcor.2.2.1 k1 k hk1_le
                    have hC_le : confC B c (N.d (u'.memA k)) ≤ C' - 1 := by
                      dsimp [C']; simp [confC_mono hmono_A]
                    omega
                  · exact absurd hlt_k (hnone1 k)
                nxt_iff_cnf := by dsimp only; rw [hcnf_eq]; simp; omega
                nxt_edge := fun hne => absurd rfl hne
              }
          · -- Eq. (18) Case 3: C(d(u'.v)) + 1 < u'.cnf
            next hgt_Cu1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_eq]; have := hu.cnf_lt; omega
                cnf_ge_bob := fun hb => absurd hb hkb
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  rw [hcnf_eq]
                  have hC_le : confC B c (N.d (u'.memA k) +
                      (if N.proto.kind u'.v = .bob then 1 else 0)) ≤ confC B c (N.d u'.v) :=
                    confC_mono (by omega)
                  omega
                nxt_iff_cnf := by
                  dsimp only; rw [hcnf_eq]
                  have h1 : ¬(u'.cnf.val - 1 ≤ confC B c (N.d u'.v)) := by omega
                  have h2 : ¬(u'.cnf.val ≤ confC B c (N.d u'.v)) := by omega
                  have hne_rt : u'.nxt ≠ N.proto.rt := fun hr => h2 (hu.nxt_iff_cnf.mpr hr)
                  simp [h1, hne_rt]
                nxt_edge := hu.nxt_edge
              }
  · -- Forward edge: Eq. (17) (Alice) or Eq. (19) (Bob)
    have hcnf_lt_nabla : u'.cnf.val < ksNabla B c := (simKind_isOut_false_bounds N hno).2.2
    have hcnf_val : (mkFinNabla (ksNabla B c) (u'.cnf.val + 1)).val = u'.cnf.val + 1 :=
      mkFinNabla_val_of_le (by omega)
    have hd_u : N.d u = N.d u'.v + 1 := N.eq9_step hu_edge
    have hu_ne_rt : u ≠ N.proto.rt := by
      intro hrt; have := N.rt_d_and_kind.1; rw [← hrt] at this; omega
    unfold simFwdTarget
    by_cases hkb : N.proto.kind u'.v = .bob
    · -- Bob forward: Equation (19)
      simp only [hkb, ↓reduceIte, simFwdB]
      set i' := maxPowDiv B c (N.d u'.v + 1)
      have ⟨hi'_le, hi'_dvd, hi'_max⟩ := maxPowDiv_spec B c (N.d u'.v + 1)
      split
      · -- Eq. (19) Case 1: u'.cnf = C(d(u'.v))
        next h_eq_C =>
          refine {
            memA_d := hu.memA_d
            memB_d := hu.memB_d
            cnf_lt := by
              dsimp only; rw [hcnf_val, h_eq_C]
              have := confC_strictMono (B := B) (c := c) (by omega)
                (Nat.lt_succ_self (N.d u'.v))
              have hpos_pow : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                calc
                  1 < 2 ^ 1 := by norm_num
                  _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                  _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                      Nat.pow_le_pow_right (by omega) (by omega)
              simp only [confC]; omega
            cnf_ge_bob := fun hb => by
              dsimp only; rw [hcnf_val]
              exact Nat.le_trans (hu.cnf_ge_bob hb) (Nat.le_succ _)
            cnf_gt_mem := fun k hlt_k => by
              dsimp only at hlt_k ⊢; rw [hcnf_val]
              exact Nat.lt_trans (hu.cnf_gt_mem k hlt_k) (Nat.lt_succ_self _)
            nxt_iff_cnf := by dsimp only; rw [hcnf_val, h_eq_C]; simp [hu_ne_rt]
            nxt_edge := fun _ => hu_edge
          }
      · next h_ne_C =>
          split
          · -- Eq. (19) Case 2: C(d(u'.v) + 1) ≤ u'.cnf + 1
            next h_ge_C1 =>
              have hcnf_tight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                have := hu.cnf_lt; omega
              have hnxt_ne_rt : u'.nxt ≠ N.proto.rt := by
                intro hrt
                have hle_C := hu.nxt_iff_cnf.mpr hrt
                have hpos_pow : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                  calc
                    1 < 2 ^ 1 := by norm_num
                    _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                    _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                        Nat.pow_le_pow_right (by omega) (by omega)
                have hstep_C : confC B c (N.d u'.v + 1) =
                    confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                omega
              have hnxt_edge : (u'.v, u'.nxt) ∈ N.proto.edges := hu.nxt_edge hnxt_ne_rt
              have hd_nxt : N.d u'.nxt = N.d u'.v + 1 := N.eq9_step hnxt_edge
              have hnb_nxt : N.proto.kind u'.nxt ≠ .bob := by
                intro hb_nxt
                have hodd1 := (N.eq9_bob u'.v).mp hkb
                have hodd2 := (N.eq9_bob u'.nxt).mp hb_nxt
                omega
              have hmemA_new : ∀ k : Fin c,
                  N.d (if k.val < i' then u'.nxt else u'.memA k) =
                    zTrunc B (N.d u'.nxt) (k.val + 1) := by
                intro k
                by_cases hlt_i : k.val < i'
                · simp only [hlt_i, ↓reduceIte, hd_nxt]
                  have hdvd_k : B ^ (k.val + 1) ∣ (N.d u'.v + 1) :=
                    Nat.dvd_trans (Nat.pow_dvd_pow B (by omega)) hi'_dvd
                  obtain ⟨q, hq⟩ := hdvd_k
                  unfold zTrunc
                  rw [hq, Nat.mul_div_right q (Nat.pow_pos (by omega))]
                · simp only [hlt_i, ↓reduceIte, hd_nxt, hu.memA_d k]
                  have hndvd : ¬(B ^ (k.val + 1) ∣ (N.d u'.v + 1)) :=
                    hi'_max (k.val + 1) (by omega) k.isLt
                  unfold zTrunc
                  rw [succ_div_eq_of_not_dvd (by omega) hndvd]
              refine {
                memA_d := hmemA_new
                memB_d := fun k => by
                  dsimp only
                  by_cases hlt_i : k.val < i'
                  · simp only [hlt_i, ↓reduceIte, Nat.lt_irrefl, N.rt_d_and_kind.1]
                  · simp only [hlt_i, ↓reduceIte]
                    have hndvd : ¬(B ^ (k.val + 1) ∣ (N.d u'.v + 1)) :=
                      hi'_max (k.val + 1) (by omega) k.isLt
                    have hlt_u : N.d (u'.memA k) < N.d u'.v := by
                      have hodd : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
                      have hev : N.d (u'.memA k) % 2 = 0 := by
                        rw [hu.memA_d k]; exact zTrunc_succ_even N.base_even _ _
                      have hle : N.d (u'.memA k) ≤ N.d u'.v := by
                        rw [hu.memA_d k]; exact zTrunc_le _ _ _
                      omega
                    have hlt_nxt : N.d (u'.memA k) < N.d u'.nxt := by omega
                    simp only [hlt_nxt, ↓reduceIte]
                    rw [hu.memB_d k]; simp [hlt_u]
                cnf_lt := by
                  dsimp only; rw [hcnf_val, hcnf_tight, ← hd_nxt]
                  exact confC_strictMono (by omega) (Nat.lt_succ_self _)
                cnf_ge_bob := fun hb => absurd hb hnb_nxt
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  simp only [hnb_nxt, ↓reduceIte, Nat.add_zero] at hlt_k ⊢
                  rw [hcnf_val, hcnf_tight]
                  by_cases hlt_i : k.val < i'
                  · simp only [hlt_i, ↓reduceIte] at hlt_k
                    exact absurd hlt_k (Nat.lt_irrefl _)
                  · simp only [hlt_i, ↓reduceIte] at hlt_k ⊢
                    have hle_u : N.d (u'.memA k) ≤ N.d u'.v := by
                      rw [hu.memA_d k]; exact zTrunc_le _ _ _
                    exact confC_strictMono (by omega) (by omega)
                nxt_iff_cnf := by dsimp only; rw [hcnf_val, hcnf_tight, ← hd_nxt]; simp
                nxt_edge := fun hne => absurd rfl hne
              }
          · -- Eq. (19) Case 3: otherwise
            next h_lt_C1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_val]; omega
                cnf_ge_bob := fun hb => by
                  dsimp only; rw [hcnf_val]
                  exact Nat.le_trans (hu.cnf_ge_bob hb) (Nat.le_succ _)
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢; rw [hcnf_val]
                  exact Nat.lt_trans (hu.cnf_gt_mem k hlt_k) (Nat.lt_succ_self _)
                nxt_iff_cnf := by
                  dsimp only; rw [hcnf_val, ← hu.nxt_iff_cnf]; omega
                nxt_edge := hu.nxt_edge
              }
    · -- Alice forward: Equation (17)
      have hka : N.proto.kind u'.v = .alice := by
        unfold simKind at hno
        cases hk : N.proto.kind u'.v with
        | alice => rfl
        | bob => exact absurd hk hkb
        | out o => simp [hk, DagNodeKind.isOut] at hno
      have hd_u_lt : N.d u'.v < B ^ (c - 1) := by
        by_contra hge
        have hd_eq : N.d u'.v = B ^ (c - 1) := by have := N.d_le_top u'.v; omega
        have hisOut := (N.eq9_out u'.v).mpr hd_eq
        rw [hka] at hisOut; exact nomatch hisOut
      have hd_u_even : N.d u'.v % 2 = 0 := (N.alice_iff_even hd_u_lt).mp hka
      simp only [hkb, ↓reduceIte, simFwdA]
      set i' := maxPowDiv B c (N.d u'.v)
      have ⟨hi'_le, hi'_dvd, hi'_max⟩ := maxPowDiv_spec B c (N.d u'.v)
      split
      · -- Eq. (17) Case 1: u'.cnf = C(d(u'.v))
        next h_eq_C =>
          refine {
            memA_d := hu.memA_d
            memB_d := hu.memB_d
            cnf_lt := by
              dsimp only; rw [hcnf_val, h_eq_C]
              have hpos_pow : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                calc
                  1 < 2 ^ 1 := by norm_num
                  _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                  _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                      Nat.pow_le_pow_right (by omega) (by omega)
              simp only [confC]; omega
            cnf_ge_bob := fun hb => absurd hb hkb
            cnf_gt_mem := fun k hlt_k => by
              dsimp only at hlt_k ⊢; rw [hcnf_val]
              exact Nat.lt_trans (hu.cnf_gt_mem k hlt_k) (Nat.lt_succ_self _)
            nxt_iff_cnf := by dsimp only; rw [hcnf_val, h_eq_C]; simp [hu_ne_rt]
            nxt_edge := fun _ => hu_edge
          }
      · next h_ne_C =>
          split
          · -- Eq. (17) Case 2: C(d(u'.v) + 1) ≤ u'.cnf + 1
            next h_ge_C1 =>
              have hcnf_tight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                have := hu.cnf_lt; omega
              have hnxt_ne_rt : u'.nxt ≠ N.proto.rt := by
                intro hrt
                have hle_C := hu.nxt_iff_cnf.mpr hrt
                have hpos_pow : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                  calc
                    1 < 2 ^ 1 := by norm_num
                    _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                    _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                        Nat.pow_le_pow_right (by omega) (by omega)
                have hstep_C : confC B c (N.d u'.v + 1) =
                    confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                omega
              have hnxt_edge : (u'.v, u'.nxt) ∈ N.proto.edges := hu.nxt_edge hnxt_ne_rt
              have hd_nxt : N.d u'.nxt = N.d u'.v + 1 := N.eq9_step hnxt_edge
              have hbob_nxt : N.proto.kind u'.nxt = .bob :=
                (N.eq9_bob u'.nxt).mpr (by omega)
              have hmemA_new : ∀ k : Fin c,
                  N.d (if k.val < i' then u'.v else u'.memA k) =
                    zTrunc B (N.d u'.nxt) (k.val + 1) := by
                intro k
                have htrunc_eq : zTrunc B (N.d u'.nxt) (k.val + 1) =
                    zTrunc B (N.d u'.v) (k.val + 1) := by
                  unfold zTrunc
                  rw [hd_nxt, even_succ_div_even_pow (by omega) N.base_even hd_u_even (by omega)]
                rw [htrunc_eq]
                by_cases hlt_i : k.val < i'
                · simp only [hlt_i, ↓reduceIte]
                  have hdvd_k : B ^ (k.val + 1) ∣ N.d u'.v :=
                    Nat.dvd_trans (Nat.pow_dvd_pow B (by omega)) hi'_dvd
                  obtain ⟨q, hq⟩ := hdvd_k
                  unfold zTrunc
                  rw [hq, Nat.mul_div_right q (Nat.pow_pos (by omega))]
                · simp only [hlt_i, ↓reduceIte, hu.memA_d k]
              refine {
                memA_d := hmemA_new
                memB_d := fun k => by
                  dsimp only
                  have hle_k : N.d (if k.val < i' then u'.v else u'.memA k) ≤ N.d u'.v := by
                    rw [hmemA_new k, hd_nxt]
                    unfold zTrunc
                    rw [even_succ_div_even_pow (by omega) N.base_even hd_u_even (by omega)]
                    exact Nat.mul_div_le _ _
                  have hlt_nxt : N.d (if k.val < i' then u'.v else u'.memA k) < N.d u'.nxt := by
                    omega
                  simp only [hlt_nxt, ↓reduceIte]
                  by_cases hlt_i : k.val < i'
                  · simp [hlt_i, hd_nxt]
                  · simp only [hlt_i, ↓reduceIte]
                    have hndvd : ¬(B ^ (k.val + 1) ∣ N.d u'.v) :=
                      hi'_max (k.val + 1) (by omega) k.isLt
                    have hlt_u : N.d (u'.memA k) < N.d u'.v := by
                      have hle_u : N.d (u'.memA k) ≤ N.d u'.v := by
                        rw [hu.memA_d k]; exact zTrunc_le _ _ _
                      by_contra hge_u
                      have heq_u : N.d (u'.memA k) = N.d u'.v := by omega
                      rw [hu.memA_d k] at heq_u
                      exact hndvd ⟨N.d u'.v / B ^ (k.val + 1), heq_u.symm⟩
                    rw [hu.memB_d k]; simp [hlt_u]
                cnf_lt := by
                  dsimp only; rw [hcnf_val, hcnf_tight, ← hd_nxt]
                  exact confC_strictMono (by omega) (Nat.lt_succ_self _)
                cnf_ge_bob := fun _ => by
                  dsimp only; rw [hcnf_val, hcnf_tight]
                  exact confC_mono (by omega)
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢
                  simp only [hbob_nxt, ↓reduceIte] at hlt_k ⊢
                  rw [hcnf_val, hcnf_tight]
                  by_cases hlt_i : k.val < i'
                  · simp only [hlt_i, ↓reduceIte] at hlt_k
                    omega
                  · simp only [hlt_i, ↓reduceIte] at hlt_k ⊢
                    exact confC_strictMono (by omega) (by omega)
                nxt_iff_cnf := by dsimp only; rw [hcnf_val, hcnf_tight, ← hd_nxt]; simp
                nxt_edge := fun hne => absurd rfl hne
              }
          · -- Eq. (17) Case 3: otherwise
            next h_lt_C1 =>
              refine {
                memA_d := hu.memA_d
                memB_d := hu.memB_d
                cnf_lt := by dsimp only; rw [hcnf_val]; omega
                cnf_ge_bob := fun hb => absurd hb hkb
                cnf_gt_mem := fun k hlt_k => by
                  dsimp only at hlt_k ⊢; rw [hcnf_val]
                  exact Nat.lt_trans (hu.cnf_gt_mem k hlt_k) (Nat.lt_succ_self _)
                nxt_iff_cnf := by
                  dsimp only; rw [hcnf_val, ← hu.nxt_iff_cnf]; omega
                nxt_edge := hu.nxt_edge
              }

/-- **`Lemma 4.6` (`ks25_lemma_4_6`, KS '25 Section 4.2.1, Page 25):**
Every vertex `v'` of `simProtocol N` reachable from `rt'` satisfies `SimInvariant N v'`. -/
theorem ks25_lemma_4_6 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {v' : SimVertex V c (ksNabla B c)}
    (hreach : (simProtocol N).Reaches (simProtocol N).rt v') :
    SimInvariant N v' := by
  have hchain : ∀ (p : List (SimVertex V c (ksNabla B c))) (hne : p ≠ []),
      (simProtocol N).IsChain p → SimInvariant N (p.head hne) →
      SimInvariant N (p.getLast hne) := by
    intro p
    induction p with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
        cases tl with
        | nil => intros _ _ ha; exact ha
        | cons b rest =>
            intro _ ⟨hab, htl⟩ ha
            have hb : SimInvariant N b :=
              simInvariant_step N ha ((mem_simProtocol_edges N).mp hab)
            exact ih (List.cons_ne_nil b rest) htl hb
  rcases hreach with ⟨p, hne, hch, hhead, hlast⟩
  have hrt_inv : SimInvariant N (simProtocol N).rt := {
    memA_d := fun k => by simp [simProtocol, simRt, N.rt_d_and_kind.1, zTrunc]
    memB_d := fun k => by simp [simProtocol, simRt, N.rt_d_and_kind.1]
    cnf_lt := by
      have hc2 := N.c_ge_two
      simp only [simProtocol, simRt, N.rt_d_and_kind.1, Nat.zero_add, confC_one]
      omega
    cnf_ge_bob := fun hb => by
      have hka := N.rt_d_and_kind.2
      change N.proto.kind N.proto.rt = .bob at hb
      rw [hka] at hb; exact nomatch hb
    cnf_gt_mem := fun k hlt => by
      have hka := N.rt_d_and_kind.2
      simp [simProtocol, simRt, N.rt_d_and_kind.1, hka] at hlt
    nxt_iff_cnf := by simp [simProtocol, simRt]
    nxt_edge := fun hne_rt => absurd rfl hne_rt
  }
  rw [← hlast]
  exact hchain p hne hch (hhead.symm ▸ hrt_inv)

/-- **`Lemma 4.7` (`ks25_lemma_4_7`, KS '25 Section 4.2.1, Page 31):**
For any reachable forward edge `(u', v') ∈ E'` (`v' ≠ u'_r`),
1. `cnf(v') = cnf(u') + 1`, `rew_A(v') = rew_A(u')`, `rew_B(v') = rew_B(u')`,
2. `S(v') \ {v(v')} ⊆ S(u')`, and if `v(v') ∉ S(u')` then `d(v(v')) = d(v(u')) + 1`,
   `v(v') = nxt(u')`, `(v(u'), v(v')) ∈ E`, and `cnf(v') = C(d(v(v')))`. -/
theorem ks25_lemma_4_7 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)}
    (hreach_u : (simProtocol N).Reaches (simProtocol N).rt u')
    (hed : (u', v') ∈ (simProtocol N).edges)
    (hnot_rew : v' ≠ simRewindTarget N u') :
    (v'.cnf.val = u'.cnf.val + 1 ∧ v'.rewA = u'.rewA ∧ v'.rewB = u'.rewB) ∧
    (∀ w ∈ simSet v', w ≠ v'.v → w ∈ simSet u') ∧
    (v'.v ∉ simSet u' →
      v'.v = u'.nxt ∧ (u'.v, v'.v) ∈ N.proto.edges ∧
      N.d v'.v = N.d u'.v + 1 ∧ v'.cnf.val = confC B c (N.d v'.v)) := by
  have hu := ks25_lemma_4_6 N hreach_u
  rcases (mem_simProtocol_edges N).mp hed with ⟨hno, hrew | ⟨u, hu_edge, rfl⟩⟩
  · exact absurd hrew hnot_rew
  · have hcnf_lt_nabla : u'.cnf.val < ksNabla B c := (simKind_isOut_false_bounds N hno).2.2
    have hcnf_val : (mkFinNabla (ksNabla B c) (u'.cnf.val + 1)).val = u'.cnf.val + 1 :=
      mkFinNabla_val_of_le (by omega)
    have hrt_mem_u : N.proto.rt ∈ simSet u' := by
      rw [mem_simSet]
      exact Or.inr (Or.inl ⟨⟨c - 1, by have := N.c_ge_two; omega⟩, hu.corollaries.2.1⟩)
    have hu_mem_u : u'.v ∈ simSet u' := by rw [mem_simSet]; exact Or.inl rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold simFwdTarget simFwdB simFwdA
      by_cases hkb : N.proto.kind u'.v = .bob <;> simp only [hkb, ↓reduceIte] <;>
        (split <;> [simp [hcnf_val]; (split <;> simp [hcnf_val])])
    · intro w hw hw_ne
      unfold simFwdTarget simFwdB simFwdA at hw hw_ne
      by_cases hkb : N.proto.kind u'.v = .bob
      · simp only [hkb, ↓reduceIte] at hw hw_ne
        split at hw
        · next h1 => simp only [h1, ↓reduceIte] at hw_ne; exact hw
        · next h1 =>
            simp only [h1, ↓reduceIte] at hw_ne
            split at hw
            · next h2 =>
                simp only [h2, ↓reduceIte] at hw_ne
                rcases mem_simSet.mp hw with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
                · exact absurd rfl hw_ne
                · dsimp only at hk
                  split at hk
                  · subst hk; exact absurd rfl hw_ne
                  · exact mem_simSet.mpr (Or.inr (Or.inl ⟨k, hk⟩))
                · dsimp only at hk
                  split at hk
                  · subst hk; exact hrt_mem_u
                  · exact mem_simSet.mpr (Or.inr (Or.inr ⟨k, hk⟩))
            · exact hw
      · simp only [hkb, ↓reduceIte] at hw hw_ne
        split at hw
        · exact hw
        · next h1 =>
            simp only [h1, ↓reduceIte] at hw_ne
            split at hw
            · next h2 =>
                simp only [h2, ↓reduceIte] at hw_ne
                rcases mem_simSet.mp hw with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
                · exact absurd rfl hw_ne
                · dsimp only at hk
                  split at hk
                  · subst hk; exact hu_mem_u
                  · exact mem_simSet.mpr (Or.inr (Or.inl ⟨k, hk⟩))
                · dsimp only at hk
                  split at hk
                  · subst hk; exact absurd rfl hw_ne
                  · exact mem_simSet.mpr (Or.inr (Or.inr ⟨k, hk⟩))
            · exact hw
    · intro hnot_in
      have hc2 := N.c_ge_two
      have hpos_pow : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
        calc
          1 < 2 ^ 1 := by norm_num
          _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
          _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
              Nat.pow_le_pow_right (by omega) (by omega)
      unfold simFwdTarget simFwdB simFwdA at hnot_in ⊢
      by_cases hkb : N.proto.kind u'.v = .bob <;> simp only [hkb, ↓reduceIte] at hnot_in ⊢
      · split at hnot_in
        · exact absurd hu_mem_u hnot_in
        · next h1 =>
            simp only [h1, ↓reduceIte]
            split at hnot_in
            · next h2 =>
                simp only [h2, ↓reduceIte]
                have htight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                  have := hu.cnf_lt; omega
                have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                  have := hu.nxt_iff_cnf.mpr hrt
                  have hstep : confC B c (N.d u'.v + 1) =
                      confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                  omega
                have hedge_nxt := hu.nxt_edge hne_rt
                have hd_nxt := N.eq9_step hedge_nxt
                exact ⟨trivial, hedge_nxt, hd_nxt, by rw [hcnf_val, htight, hd_nxt]⟩
            · exact absurd hu_mem_u hnot_in
      · split at hnot_in
        · exact absurd hu_mem_u hnot_in
        · next h1 =>
            simp only [h1, ↓reduceIte]
            split at hnot_in
            · next h2 =>
                simp only [h2, ↓reduceIte]
                have htight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                  have := hu.cnf_lt; omega
                have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                  have := hu.nxt_iff_cnf.mpr hrt
                  have hstep : confC B c (N.d u'.v + 1) =
                      confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                  omega
                have hedge_nxt := hu.nxt_edge hne_rt
                have hd_nxt := N.eq9_step hedge_nxt
                exact ⟨trivial, hedge_nxt, hd_nxt, by rw [hcnf_val, htight, hd_nxt]⟩
            · exact absurd hu_mem_u hnot_in

/-- **`Lemma 4.8` (`[KS25-LEM48]`, `ks25_lemma_4_8`, KS '25 Section 4.2.1, Page 31):**
For any reachable rewind edge `(u', v') ∈ E'` with `v' = u'_r` (incorporating the repaired
`rew_B(v') = rew_B(u') + 1_{u' ∈ V'_B}` equation and `i'' = c` boundary at `d(v(u')) = 1`):
1. `rew_A(v') = rew_A(u') + 1_{u' ∈ V'_A}`, `rew_B(v') = rew_B(u') + 1_{u' ∈ V'_B}`, and
   `cnf(v') + 1 = cnf(u') + 1_{d(v(u')) < 2 ∧ cnf(u') = C(d(v(u')))}`,
2. `nxt(v') ∈ {nxt(u'), rt}`,
3. `S(v') ⊆ S(u')`. -/
theorem ks25_lemma_4_8 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)}
    (hreach_u : (simProtocol N).Reaches (simProtocol N).rt u')
    (hed : (u', v') ∈ (simProtocol N).edges)
    (hrew : v' = simRewindTarget N u') :
    v'.rewA.val = u'.rewA.val + (if simKind N u' = .alice then 1 else 0) ∧
    v'.rewB.val = u'.rewB.val + (if simKind N u' = .bob then 1 else 0) ∧
    v'.cnf.val + 1 = u'.cnf.val +
      (if N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) ∧
    (v'.nxt = u'.nxt ∨ v'.nxt = N.proto.rt) ∧
    simSet v' ⊆ simSet u' := by
  subst hrew
  have hu := ks25_lemma_4_6 N hreach_u
  have hcor := hu.corollaries
  have hno := ((mem_simProtocol_edges N).mp hed).1
  have hrt_mem_u : N.proto.rt ∈ simSet u' := by
    rw [mem_simSet]
    exact Or.inr (Or.inl ⟨⟨c - 1, by have := N.c_ge_two; omega⟩, hcor.2.1⟩)
  by_cases hkb_sim : simKind N u' = .bob
  · -- u' ∈ V'_B: Equation (20)
    have ⟨hkb, hrewA_lt, hrewB_lt, hcnf_lt⟩ := (simKind_eq_bob_iff N u').mp hkb_sim
    have hnot_alice : simKind N u' ≠ .alice := by rw [hkb_sim]; exact fun h => nomatch h
    unfold simRewindTarget
    simp only [hkb, ↓reduceIte, hkb_sim, hnot_alice, Nat.add_zero]
    set idxB := bobRewIdx N u'
    set C' := confC B c (N.d (u'.memB idxB)) + 1
    have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
    have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
        max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
    have hrewB_val : (mkFinNabla (ksNabla B c) (u'.rewB.val + 1)).val = u'.rewB.val + 1 :=
      mkFinNabla_val_of_le (by omega)
    have hrewA_eq : (simRewB N u').rewA.val = u'.rewA.val := by
      dsimp only [simRewB]; split <;> [rfl; (split <;> rfl)]
    have hrewB_eq : (simRewB N u').rewB.val = u'.rewB.val + 1 := by
      dsimp only [simRewB]; split <;> [exact hrewB_val; (split <;> exact hrewB_val)]
    have hnxt_cases : (simRewB N u').nxt = u'.nxt ∨ (simRewB N u').nxt = N.proto.rt := by
      dsimp only [simRewB]; split <;> [exact Or.inr rfl; (split <;> [exact Or.inr rfl; exact Or.inl rfl])]
    have hset_sub : simSet (simRewB N u') ⊆ simSet u' := by
      intro w hw
      dsimp only [simRewB] at hw
      split at hw
      · rcases mem_simSet.mp hw with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact mem_simSet.mpr (Or.inr (Or.inr ⟨idxB, rfl⟩))
        · exact mem_simSet.mpr (Or.inr (Or.inl ⟨_, rfl⟩))
        · exact mem_simSet.mpr (Or.inr (Or.inr ⟨_, rfl⟩))
      · split at hw <;> exact hw
    have hcnf_out : (simRewB N u').cnf.val = max C' u'.cnf.val - 1 := by
      dsimp only [simRewB]; split <;> [exact hcnf_val; (split <;> exact hcnf_val)]
    refine ⟨hrewA_eq, hrewB_eq, ?_, hnxt_cases, hset_sub⟩
    rw [hcnf_out]
    have hodd : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
    by_cases hd2 : 2 ≤ N.d u'.v
    · have hd3 : 3 ≤ N.d u'.v := by omega
      let klast : Fin c := ⟨c - 1, by have := N.c_ge_two; omega⟩
      have hd_last_A : N.d (u'.memA klast) = 0 := by rw [hcor.2.1, N.rt_d_and_kind.1]
      have hd_last_B : N.d (u'.memB klast) = 1 := by
        rw [hu.memB_d klast, hd_last_A]; simp [show 0 < N.d u'.v by omega]
      have hex_lt : ∃ k : Fin c, N.d (u'.memB k) < N.d u'.v := ⟨klast, by omega⟩
      have hidx_lt : N.d (u'.memB idxB) < N.d u'.v := by
        rcases bobRewIdx_spec N u' with ⟨_, hP, _⟩ | ⟨hnone, _⟩
        · exact hP
        · exact absurd (by omega : N.d (u'.memB klast) < N.d u'.v) (hnone klast)
      have hall_A_lt : N.d (u'.memA idxB) < N.d u'.v := by
        have hle := zTrunc_le B (N.d u'.v) (idxB.val + 1)
        have hev := zTrunc_succ_even N.base_even (N.d u'.v) idxB.val
        rw [hu.memA_d idxB]; omega
      have hB_eq_A1 : N.d (u'.memB idxB) = N.d (u'.memA idxB) + 1 := by
        rw [hu.memB_d idxB]; simp [hall_A_lt]
      have h3 := hu.cnf_gt_mem idxB (by simp [hkb, ← hB_eq_A1, hidx_lt])
      simp only [hkb, ↓reduceIte, ← hB_eq_A1] at h3
      have hC'_le_u : C' ≤ u'.cnf.val := by dsimp [C']; omega
      have hnot_lt2 : ¬(N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v)) := by omega
      simp only [hnot_lt2, ↓reduceIte]
      omega
    · -- d(u'.v) < 2 and odd => d(u'.v) = 1 => idxB = ⟨c - 1, _⟩ (i'' = c, [KS25-LEM48]!)
      have hd1 : N.d u'.v = 1 := by omega
      have hall_B_1 : ∀ k : Fin c, N.d (u'.memB k) = 1 := by
        intro k
        have hA0 : N.d (u'.memA k) = 0 := by
          rw [hu.memA_d k]
          apply zTrunc_of_lt_pow
          rw [hd1]
          have hb4 := N.base_ge_four
          calc
            1 < 4 ^ 1 := by norm_num
            _ ≤ B ^ 1 := Nat.pow_le_pow_left hb4 1
            _ ≤ B ^ (k.val + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hu.memB_d k, hA0, hd1]; simp
      have hC'_eq : C' = confC B c 1 + 1 := by dsimp [C']; rw [hall_B_1 idxB]
      have hcnf_ge_C1 : confC B c 1 ≤ u'.cnf.val := hu.cnf_ge_bob hkb
      have hlt2 : N.d u'.v < 2 := by omega
      have h12 : (1 : Nat) < 2 := by omega
      rw [hC'_eq, hd1]
      by_cases heq1 : u'.cnf.val = confC B c 1
      · simp only [h12, heq1, true_and, ↓reduceIte]; omega
      · simp only [h12, heq1, and_false, ↓reduceIte]; omega
  · -- u' ∈ V'_A: Equation (18)
    have hka_sim : simKind N u' = .alice := by
      cases hk : simKind N u' with
      | alice => rfl
      | bob => exact absurd hk hkb_sim
      | out o => rw [hk] at hno; exact nomatch hno
    have ⟨hka, hrewA_lt, hrewB_lt, hcnf_lt⟩ := (simKind_eq_alice_iff N u').mp hka_sim
    have hnb : N.proto.kind u'.v ≠ .bob := by rw [hka]; exact fun h => nomatch h
    unfold simRewindTarget
    simp only [hnb, ↓reduceIte, hka_sim, hkb_sim, Nat.add_zero]
    set k1 := aliceRewIdx1 N u'
    set C' := confC B c (N.d (u'.memA k1)) + 1
    have hC'_le : C' ≤ ksNabla B c := confC_d_add_one_le_ksNabla N _
    have hcnf_val : (mkFinNabla (ksNabla B c) (max C' u'.cnf.val - 1)).val =
        max C' u'.cnf.val - 1 := mkFinNabla_val_of_le (by omega)
    have hrewA_val : (mkFinNabla (ksNabla B c) (u'.rewA.val + 1)).val = u'.rewA.val + 1 :=
      mkFinNabla_val_of_le (by omega)
    have hrewA_eq : (simRewA N u').rewA.val = u'.rewA.val + 1 := by
      dsimp only [simRewA]; split <;> [exact hrewA_val; (split <;> exact hrewA_val)]
    have hrewB_eq : (simRewA N u').rewB.val = u'.rewB.val := by
      dsimp only [simRewA]; split <;> [rfl; (split <;> rfl)]
    have hnxt_cases : (simRewA N u').nxt = u'.nxt ∨ (simRewA N u').nxt = N.proto.rt := by
      dsimp only [simRewA]; split <;> [exact Or.inr rfl; (split <;> [exact Or.inr rfl; exact Or.inl rfl])]
    have hset_sub : simSet (simRewA N u') ⊆ simSet u' := by
      intro w hw
      dsimp only [simRewA] at hw
      split at hw
      · rcases mem_simSet.mp hw with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
        · exact mem_simSet.mpr (Or.inr (Or.inl ⟨k1, rfl⟩))
        · dsimp only at hk
          split at hk
          · subst hk; exact mem_simSet.mpr (Or.inr (Or.inl ⟨k1, rfl⟩))
          · exact mem_simSet.mpr (Or.inr (Or.inl ⟨k, hk⟩))
        · dsimp only at hk
          split at hk
          · subst hk; exact hrt_mem_u
          · exact mem_simSet.mpr (Or.inr (Or.inr ⟨k, hk⟩))
      · split at hw <;> exact hw
    have hcnf_out : (simRewA N u').cnf.val = max C' u'.cnf.val - 1 := by
      dsimp only [simRewA]; split <;> [exact hcnf_val; (split <;> exact hcnf_val)]
    refine ⟨hrewA_eq, hrewB_eq, ?_, hnxt_cases, hset_sub⟩
    rw [hcnf_out]
    have hd_lt_top : N.d u'.v < B ^ (c - 1) := by
      by_contra hge
      have hd_eq : N.d u'.v = B ^ (c - 1) := by have := N.d_le_top u'.v; omega
      have ho := (N.eq9_out u'.v).mpr hd_eq
      rw [hka] at ho; exact nomatch ho
    have heven : N.d u'.v % 2 = 0 := (N.alice_iff_even hd_lt_top).mp hka
    by_cases hd2 : 2 ≤ N.d u'.v
    · let klast : Fin c := ⟨c - 1, by have := N.c_ge_two; omega⟩
      have hd_last : N.d (u'.memA klast) = 0 := by rw [hcor.2.1, N.rt_d_and_kind.1]
      have hk1_lt : N.d (u'.memA k1) < N.d u'.v := by
        rcases aliceRewIdx1_spec N u' with ⟨_, hP, _⟩ | ⟨hnone, _⟩
        · exact hP
        · exact absurd (by omega : N.d (u'.memA klast) < N.d u'.v) (hnone klast)
      have h3 := hu.cnf_gt_mem k1 (by simp [hnb, hk1_lt])
      simp only [hnb, ↓reduceIte, Nat.add_zero] at h3
      have hC'_le_u : C' ≤ u'.cnf.val := by dsimp [C']; omega
      have hnot_lt2 : ¬(N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v)) := by omega
      simp only [hnot_lt2, ↓reduceIte]
      omega
    · have hd0 : N.d u'.v = 0 := by omega
      have hk1_0 : N.d (u'.memA k1) = 0 := by
        have := zTrunc_le B (N.d u'.v) (k1.val + 1)
        rw [hu.memA_d k1]; omega
      have hC'_1 : C' = 1 := by dsimp [C']; simp [hk1_0]
      have hlt2 : N.d u'.v < 2 := by omega
      rw [hC'_1, hd0, confC_zero]
      by_cases hc0 : u'.cnf.val = 0
      · simp [hlt2, hc0]
      · simp [hlt2, hc0]; omega

/-- **`Lemma 4.9` (`ks25_lemma_4_9`, KS '25 Section 4.2.1, Page 33):**
For any reachable edge `(u', v') ∈ E'` of `simProtocol N`:
1. `simPhi v' = simPhi u' + 1 + 1_{v' = u'_r ∧ d(v(u')) < 2 ∧ cnf(u') = C(d(v(u')))}`,
2. `(u'.cnf + 1_{v' ≠ u'_r} + 1_{v' = u'_r ∧ d < 2 ∧ cnf = C(d)} : Nat) = v'.cnf + 1_{v' = u'_r}`,
3. `d(v(v')) ≤ d(v(u')) + 1`, `N.d u'.v ≠ N.d v'.v + 1` (`d(v(v')) ≠ d(v(u')) - 1`), if
   `d(v(v')) ≠ d(v(u'))` then `cnf(v') = C(d(v(v')))`, and if `d(v(v')) = d(v(u'))` then
   `v(v') = v(u')`,
4. `S(v') ⊆ insert (nxt(u')) (S(u'))`. -/
theorem ks25_lemma_4_9 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c)
    {u' v' : SimVertex V c (ksNabla B c)}
    (hreach_u : (simProtocol N).Reaches (simProtocol N).rt u')
    (hed : (u', v') ∈ (simProtocol N).edges) :
    let bLow := v' = simRewindTarget N u' ∧ N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v)
    simPhi v' = simPhi u' + 1 + (if bLow then 1 else 0) ∧
    u'.cnf.val + (if v' ≠ simRewindTarget N u' then 1 else 0) + (if bLow then 1 else 0) =
      v'.cnf.val + (if v' = simRewindTarget N u' then 1 else 0) ∧
    N.d v'.v ≤ N.d u'.v + 1 ∧
    N.d u'.v ≠ N.d v'.v + 1 ∧
    (N.d v'.v ≠ N.d u'.v → v'.cnf.val = confC B c (N.d v'.v)) ∧
    (N.d v'.v = N.d u'.v → v'.v = u'.v) ∧
    simSet v' ⊆ insert u'.nxt (simSet u') := by
  dsimp only
  have hu := ks25_lemma_4_6 N hreach_u
  have hcor := hu.corollaries
  have hno := ((mem_simProtocol_edges N).mp hed).1
  by_cases hrew : v' = simRewindTarget N u'
  · subst hrew
    have ⟨hrewA, hrewB, hcnf, _, hsub⟩ := ks25_lemma_4_8 N hreach_u hed rfl
    have hk_ab : simKind N u' = .alice ∨ simKind N u' = .bob := by
      cases hk : simKind N u' with
      | alice => exact Or.inl rfl
      | bob => exact Or.inr rfl
      | out o => rw [hk] at hno; exact nomatch hno
    have hrew_sum : (simRewindTarget N u').rewA.val + (simRewindTarget N u').rewB.val =
        u'.rewA.val + u'.rewB.val + 1 := by
      rcases hk_ab with ha | hb
      · simp only [ha, reduceCtorEq, ↓reduceIte] at hrewA hrewB; omega
      · simp only [hb, reduceCtorEq, ↓reduceIte] at hrewA hrewB; omega
    have hphi : simPhi (simRewindTarget N u') = simPhi u' + 1 +
        (if simRewindTarget N u' = simRewindTarget N u' ∧ N.d u'.v < 2 ∧
            u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) := by
      unfold simPhi
      by_cases hlow : N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v)
      · simp [hlow] at hcnf ⊢; omega
      · simp [hlow] at hcnf ⊢; omega
    have hcnf_bal : u'.cnf.val + (if simRewindTarget N u' ≠ simRewindTarget N u' then 1 else 0) +
        (if simRewindTarget N u' = simRewindTarget N u' ∧ N.d u'.v < 2 ∧
            u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) =
        (simRewindTarget N u').cnf.val +
          (if simRewindTarget N u' = simRewindTarget N u' then 1 else 0) := by
      by_cases hlow : N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v)
      · simp [hlow] at hcnf ⊢; omega
      · simp [hlow] at hcnf ⊢; omega
    have hd_le_u : N.d (simRewindTarget N u').v ≤ N.d u'.v :=
      hcor.1 (simRewindTarget N u').v (hsub (mem_simSet.mpr (Or.inl rfl)))
    have hbounds_cnf : u'.cnf.val < ksNabla B c := (simKind_isOut_false_bounds N hno).2.2
    have hpar_eq : N.d (simRewindTarget N u').v % 2 = N.d u'.v % 2 ∧
        (N.d (simRewindTarget N u').v ≠ N.d u'.v →
          (simRewindTarget N u').cnf.val = confC B c (N.d (simRewindTarget N u').v)) := by
      unfold simRewindTarget
      by_cases hkb : N.proto.kind u'.v = .bob
      · simp only [hkb, ↓reduceIte, simRewB]
        have hodd_u : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
        set idxB := bobRewIdx N u'
        set C' := confC B c (N.d (u'.memB idxB)) + 1
        have hC'_le := confC_d_add_one_le_ksNabla N (u'.memB idxB)
        split
        · next hle_C' =>
            have hall_A_lt : N.d (u'.memA idxB) < N.d u'.v := by
              have hle := zTrunc_le B (N.d u'.v) (idxB.val + 1)
              have hev := zTrunc_succ_even N.base_even (N.d u'.v) idxB.val
              rw [hu.memA_d idxB]; omega
            have hB_eq : N.d (u'.memB idxB) = N.d (u'.memA idxB) + 1 := by
              rw [hu.memB_d idxB]; simp [hall_A_lt]
            have hev_A : N.d (u'.memA idxB) % 2 = 0 := by
              rw [hu.memA_d idxB]; exact zTrunc_succ_even N.base_even _ _
            refine ⟨by dsimp only; omega, fun _ => ?_⟩
            dsimp only
            rw [mkFinNabla_val_of_le (by omega), Nat.max_eq_left hle_C']
            simp [C']
        · split <;> exact ⟨rfl, fun hne => absurd rfl hne⟩
      · simp only [hkb, ↓reduceIte, simRewA]
        have hka : N.proto.kind u'.v = .alice := by
          rcases hk_ab with ha | hb
          · exact ((simKind_eq_alice_iff N u').mp ha).1
          · exact absurd ((simKind_eq_bob_iff N u').mp hb).1 hkb
        have hd_lt_top : N.d u'.v < B ^ (c - 1) := by
          by_contra hge
          have hd_eq : N.d u'.v = B ^ (c - 1) := by have := N.d_le_top u'.v; omega
          have ho := (N.eq9_out u'.v).mpr hd_eq
          rw [hka] at ho; exact nomatch ho
        have hev_u : N.d u'.v % 2 = 0 := (N.alice_iff_even hd_lt_top).mp hka
        set k1 := aliceRewIdx1 N u'
        set C' := confC B c (N.d (u'.memA k1)) + 1
        have hC'_le := confC_d_add_one_le_ksNabla N (u'.memA k1)
        split
        · next hle_C' =>
            have hev_A : N.d (u'.memA k1) % 2 = 0 := by
              rw [hu.memA_d k1]; exact zTrunc_succ_even N.base_even _ _
            refine ⟨by dsimp only; omega, fun _ => ?_⟩
            dsimp only
            rw [mkFinNabla_val_of_le (by omega), Nat.max_eq_left hle_C']
            simp [C']
        · split <;> exact ⟨rfl, fun hne => absurd rfl hne⟩
    have hsame_eq : N.d (simRewindTarget N u').v = N.d u'.v → (simRewindTarget N u').v = u'.v := by
      intro hd_eq
      by_cases hd0 : N.d u'.v = 0
      · rw [(N.rt_layer _).mp (hd_eq.trans hd0), (N.rt_layer u'.v).mp hd0]
      · by_cases hd1 : N.d u'.v = 1
        · exact N.layer1_unique (hd_eq.trans hd1) hd1
        · unfold simRewindTarget at hd_eq ⊢
          by_cases hkb : N.proto.kind u'.v = .bob
          · simp only [hkb, ↓reduceIte, simRewB] at hd_eq ⊢
            have hodd_u : N.d u'.v % 2 = 1 := (N.eq9_bob u'.v).mp hkb
            have hd3 : 3 ≤ N.d u'.v := by omega
            let klast : Fin c := ⟨c - 1, by have := N.c_ge_two; omega⟩
            have hd_last_A : N.d (u'.memA klast) = 0 := by rw [hcor.2.1, N.rt_d_and_kind.1]
            have hd_last_B : N.d (u'.memB klast) = 1 := by
              rw [hu.memB_d klast, hd_last_A]; simp [show 0 < N.d u'.v by omega]
            have hidx_lt : N.d (u'.memB (bobRewIdx N u')) < N.d u'.v := by
              rcases bobRewIdx_spec N u' with ⟨_, hP, _⟩ | ⟨hnone, _⟩
              · exact hP
              · exact absurd (by omega : N.d (u'.memB klast) < N.d u'.v) (hnone klast)
            split at hd_eq
            · dsimp only at hd_eq; omega
            · next hnc1 => simp only [hnc1, ↓reduceIte]; split <;> rfl
          · simp only [hkb, ↓reduceIte, simRewA] at hd_eq ⊢
            let klast : Fin c := ⟨c - 1, by have := N.c_ge_two; omega⟩
            have hd_last_A : N.d (u'.memA klast) = 0 := by rw [hcor.2.1, N.rt_d_and_kind.1]
            have hk1_lt : N.d (u'.memA (aliceRewIdx1 N u')) < N.d u'.v := by
              rcases aliceRewIdx1_spec N u' with ⟨_, hP, _⟩ | ⟨hnone, _⟩
              · exact hP
              · exact absurd (by omega : N.d (u'.memA klast) < N.d u'.v) (hnone klast)
            split at hd_eq
            · dsimp only at hd_eq; omega
            · next hnc1 => simp only [hnc1, ↓reduceIte]; split <;> rfl
    refine ⟨hphi, hcnf_bal, by omega, by have := hpar_eq.1; omega, hpar_eq.2, hsame_eq,
      Finset.Subset.trans hsub (Finset.subset_insert _ _)⟩
  · -- Forward edge: v' ≠ simRewindTarget N u'
    have ⟨⟨hcnf_1, hrewA_eq, hrewB_eq⟩, hset_minus, hnew⟩ :=
      ks25_lemma_4_7 N hreach_u hed hrew
    have hphi : simPhi v' = simPhi u' + 1 +
        (if v' = simRewindTarget N u' ∧ N.d u'.v < 2 ∧
            u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) := by
      unfold simPhi
      simp only [hrew, false_and, ↓reduceIte, hrewA_eq, hrewB_eq, hcnf_1]
      omega
    have hcnf_bal : u'.cnf.val + (if v' ≠ simRewindTarget N u' then 1 else 0) +
        (if v' = simRewindTarget N u' ∧ N.d u'.v < 2 ∧
            u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) =
        v'.cnf.val + (if v' = simRewindTarget N u' then 1 else 0) := by
      simp [hrew, hcnf_1]
    rcases (mem_simProtocol_edges N).mp hed with ⟨_, hrew_eq | ⟨u, _, rfl⟩⟩
    · exact absurd hrew_eq hrew
    · have hv_cases : (simFwdTarget N u' u).v = u'.v ∨
          ((simFwdTarget N u' u).v = u'.nxt ∧
            N.d (simFwdTarget N u' u).v = N.d u'.v + 1 ∧
            (simFwdTarget N u' u).cnf.val = confC B c (N.d (simFwdTarget N u' u).v)) := by
        by_cases hin : (simFwdTarget N u' u).v ∈ simSet u'
        · unfold simFwdTarget simFwdB simFwdA
          by_cases hkb : N.proto.kind u'.v = .bob <;> simp only [hkb, ↓reduceIte]
          · split
            · exact Or.inl rfl
            · split
              · next h1 h2 =>
                  have htight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                    have := hu.cnf_lt; omega
                  have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                    have hle_C := hu.nxt_iff_cnf.mpr hrt
                    have hc2 := N.c_ge_two
                    have hpos : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                      calc
                        1 < 2 ^ 1 := by norm_num
                        _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                        _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                            Nat.pow_le_pow_right (by omega) (by omega)
                    have hstep : confC B c (N.d u'.v + 1) =
                        confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                    omega
                  have hd_nxt := N.eq9_step (hu.nxt_edge hne_rt)
                  have hcnf_val : (mkFinNabla (ksNabla B c) (u'.cnf.val + 1)).val =
                      u'.cnf.val + 1 :=
                    mkFinNabla_val_of_le (by have := (simKind_isOut_false_bounds N hno).2.2; omega)
                  exact Or.inr ⟨rfl, hd_nxt, by dsimp only; rw [hcnf_val, htight, hd_nxt]⟩
              · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · next h1 h2 =>
                  have htight : u'.cnf.val + 1 = confC B c (N.d u'.v + 1) := by
                    have := hu.cnf_lt; omega
                  have hne_rt : u'.nxt ≠ N.proto.rt := fun hrt => by
                    have hle_C := hu.nxt_iff_cnf.mpr hrt
                    have hc2 := N.c_ge_two
                    have hpos : 1 < c ^ (1 + digitSum B (N.d u'.v)) := by
                      calc
                        1 < 2 ^ 1 := by norm_num
                        _ ≤ c ^ 1 := Nat.pow_le_pow_left hc2 1
                        _ ≤ c ^ (1 + digitSum B (N.d u'.v)) :=
                            Nat.pow_le_pow_right (by omega) (by omega)
                    have hstep : confC B c (N.d u'.v + 1) =
                        confC B c (N.d u'.v) + c ^ (1 + digitSum B (N.d u'.v)) := rfl
                    omega
                  have hd_nxt := N.eq9_step (hu.nxt_edge hne_rt)
                  have hcnf_val : (mkFinNabla (ksNabla B c) (u'.cnf.val + 1)).val =
                      u'.cnf.val + 1 :=
                    mkFinNabla_val_of_le (by have := (simKind_isOut_false_bounds N hno).2.2; omega)
                  exact Or.inr ⟨rfl, hd_nxt, by dsimp only; rw [hcnf_val, htight, hd_nxt]⟩
              · exact Or.inl rfl
        · obtain ⟨hnxt, _, hd_nxt, hcnf_nxt⟩ := hnew hin
          exact Or.inr ⟨hnxt, hd_nxt, hcnf_nxt⟩
      refine ⟨hphi, hcnf_bal, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hv_cases with heq | ⟨_, hd1, _⟩
        · rw [heq]; omega
        · omega
      · rcases hv_cases with heq | ⟨_, hd1, _⟩
        · rw [heq]; omega
        · omega
      · intro hne_d
        rcases hv_cases with heq | ⟨_, _, hC⟩
        · exact absurd (congrArg N.d heq) hne_d
        · exact hC
      · intro heq_d
        rcases hv_cases with heq | ⟨_, hd1, _⟩
        · exact heq
        · omega
      · intro w hw
        by_cases hweq : w = (simFwdTarget N u' u).v
        · subst hweq
          rcases hv_cases with heq | ⟨hnxt, _, _⟩
          · rw [heq]; exact Finset.mem_insert_of_mem (mem_simSet.mpr (Or.inl rfl))
          · rw [hnxt]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hset_minus w hw hweq)

/-- **`Corollary 4.10` (`ks25_corollary_4_10`, KS '25 Section 4.2.1, Page 34):**
The protocol depth of `simProtocol N` is at most `5 * ksNabla B c ≤ 150 * c * ksTheta B c`. -/
theorem ks25_corollary_4_10 {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) :
    (simProtocol N).depth ≤ 5 * ksNabla B c ∧
    (simProtocol N).depth ≤ 150 * c * ksTheta B c := by
  have hht : ∀ v' : SimVertex V c (ksNabla B c),
      (simProtocol N).heightFrom v' + simPhi v' ≤ 5 * ksNabla B c := by
    intro v'
    induction hr : (simProtocol N).maxRank - (simProtocol N).rank v'
        using Nat.strong_induction_on generalizing v' with
    | h m ih =>
      rw [DagProtocol.heightFrom]
      by_cases hemp : ((simProtocol N).outNeighbors v').attach = ∅
      · simp only [hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.zero_add]
        exact simPhi_le_five_mul v'
      · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hsup_le : (((simProtocol N).outNeighbors v').attach.sup fun w =>
            (simProtocol N).heightFrom w.1 + 1) + simPhi v' ≤ 5 * ksNabla B c := by
          have hex := Finset.exists_mem_eq_sup ((simProtocol N).outNeighbors v').attach
            ⟨w₀, hw₀⟩ (fun w => (simProtocol N).heightFrom w.1 + 1)
          obtain ⟨w, hw_mem, hw_eq⟩ := hex
          rw [hw_eq]
          have hvw : (v', w.1) ∈ (simProtocol N).edges :=
            ((simProtocol N).mem_outNeighbors).mp w.2
          have hlt_m : (simProtocol N).maxRank - (simProtocol N).rank w.1 < m :=
            hr ▸ (simProtocol N).maxRank_sub_lt hvw
          have ih_w := ih _ hlt_m w.1 rfl
          have hphi_lt : simPhi v' < simPhi w.1 :=
            simHasEdge_phi_lt N ((mem_simProtocol_edges N).mp hvw)
          omega
        exact hsup_le
  have hrt_phi : simPhi (simProtocol N).rt = 0 := by simp [simProtocol, simRt, simPhi]
  have hd5 : (simProtocol N).depth ≤ 5 * ksNabla B c := by
    have h0 := hht (simProtocol N).rt
    rw [hrt_phi, Nat.add_zero] at h0
    exact h0
  have h150 := (ks25_eq13_theta_spec N.base_ge_four N.c_ge_two).2.2.1
  exact ⟨hd5, Nat.le_trans hd5 h150⟩

end PNP.KS25ConfidenceAndSimulationCore
