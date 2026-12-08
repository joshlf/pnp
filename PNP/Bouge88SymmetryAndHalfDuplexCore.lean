/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WSTSBackwardCoverabilityCore

/-!
# Symmetric Graph Coverings, Anonymous Leader Election, & Symmetric CSP vs. Half-Duplex 2-CFSMs

This module formalizes Luc Bougé's (1988) symmetry and covering characterization of distributed
leader election and symmetric CSP synchronization (*Acta Inform.* 25(2):179–201,
`doi:10.1007/BF00263584`), generalizing deterministic ring equivariance (`Fin n` shifts in
`https://github.com/cslib-community/complexitylib`, commit
`5d400dabc2ec1f26bb5a8ba04f989480ef9bc6de`, `CslibFrontier/Computability/Distributed/RingElection/`
`Anonymous.lean`, lines 19–42) to arbitrary port-labeled graphs and bridging symmetric 2-party
rendezvous into the half-duplex 2-CFSM core (`PNP.WSTSBackwardCoverability`):

1. **Port-Labeled Symmetric Networks & Covering Projections (`Bougé 1988`, §2):**
   - `PortGraph V P`, covering homomorphisms `CoveringProj G₁ G₂`, and graph automorphisms
     `NetAut G`.
   - `bouge88_covering_equivariance`: every anonymous symmetric protocol `SymProtocol P S` has
     fiber-identical states across any covering `φ : CoveringProj G₁ G₂`.
   - `bouge88_fiber_divisibility` & `bouge88_covering_impossibility`: if every fiber `φ⁻¹(w)` has
     size divisible by `k ≥ 2` (in particular, non-trivial multi-sheet coverings), then `k` divides
     the global leader count at every round `t`, precluding unique leader election.
   - `bouge88_automorphism_equivariance`, `bouge88_no_fixed_point_impossibility`, and
     `bouge88_orbit_divisibility`: fixed-point-free symmetry actions forbid unique leaders on
     arbitrary finite topologies (`K_n`, tori, symmetric regular graphs).
   - `ringPortGraph n` extends deterministic ring equivariance (`bouge88_ring_equivariance`,
     `bouge88_recovers_ring_impossibility`), contrasted with the explicit asymmetric 3-node graph
     witness `bouge88_asymmetric_positive_contrast` electing a unique leader in `1` round.
2. **Symmetric CSP Input/Output Guards vs. Input-Only Guards (`CSP_IO` vs. `CSP_I`, §3–4):**
   - `SymCSPIO` (input and output guards) vs. `SymCSPI` (input-only alternative guards;
     output-committed vs. input-listening states).
   - `bouge88_csp_i_deadlock_on_any_symmetric_graph` and `bouge88_csp_io_vs_i_on_k2`: symmetric
     deterministic `CSP_I` deadlocks from any homogeneous initial state, whereas `SymCSPIO` elects
     a unique leader on `K_2` (`ringPortGraph 2`).
   - `bouge88_csp_io_covering_lift_even`, `cycle4ToK2Covering`, and
     `bouge88_csp_io_c4_never_one_leader`: `k2LeaderCSP` elects `1` leader on `K_2`, while on the
     2-sheeted covering cycle `C_4 → K_2` every reachable terminal configuration has `2` leaders
     (never `1`).
3. **Half-Duplex 2-CFSM Bridge (`Cécé & Finkel 2005`, `PNP.WSTSBackwardCoverability`):**
   - `cspIOToHalfDuplex` embeds `SymCSPIO` on `K_2` into `WSTSBackwardCoverability.HalfDuplexSys`,
     proving exact summary-step correspondence (`bouge88_csp_io_k2_embeds_halfDuplex`) and
     empty-channel FIFO realization (`hdSummaryStep_sound`).

## Prior-Art Credit & Scope Deductions

- `https://github.com/cslib-community/complexitylib` (renamed from `cslib-frontier`, commit
  `5d400dabc2ec1f26bb5a8ba04f989480ef9bc6de`, `Anonymous.lean`, lines 19–42): proves
  shift-equivariance and impossibility exclusively on oriented `Fin n` rings. All arbitrary-graph
  port-involution coverings, orbit divisibility, `CSP_IO` vs. `CSP_I`, `C_4 → K_2` impossibility,
  asymmetric positive witnesses, and half-duplex CFSM embeddings here are new.
-/

set_option autoImplicit false

namespace PNP.Bouge88

open PNP.WSTSBackwardCoverability

private theorem nat_dvd_sum {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, k ∣ f x) : k ∣ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Nat.dvd_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem nat_le_sum {α : Type} (s : Finset α) (f : α → ℕ) {a : α} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

/-! ## Section 1: Port-Labeled Networks, Coverings, & Graph Automorphisms (`Bougé 1988`) -/

/-- Undirected port-labeled communication graph (`Bougé 1988`, §2): each local port `(v, p)` may
connect to a remote port `(w, q)`, and connectivity is symmetric (`mate_symm`). -/
structure PortGraph (V P : Type) : Type where
  -- Partial matching of local ports `(v, p)` to remote neighbor ports `(w, q)`.
  mate : V × P → Option (V × P)
  -- Symmetry of port pairing.
  mate_symm : ∀ (v : V) (p : P) (w : V) (q : P),
    mate (v, p) = some (w, q) → mate (w, q) = some (v, p)

/-- Local port-preserving map between two port-labeled graphs: `(G₁.mate (v, p))` maps cleanly
under `Prod.map toFun id` to `G₂.mate (toFun v, p)`. -/
def IsCoveringMap {V₁ V₂ P : Type} (G₁ : PortGraph V₁ P) (G₂ : PortGraph V₂ P)
    (φ : V₁ → V₂) : Prop :=
  ∀ (v : V₁) (p : P), (G₁.mate (v, p)).map (Prod.map φ id) = G₂.mate (φ v, p)

/-- Graph covering projection (`φ : V₁ → V₂`) preserving local port neighborhoods surjectively
(`Bougé 1988`, Definition 2.1). -/
structure CoveringProj {V₁ V₂ P : Type} (G₁ : PortGraph V₁ P) (G₂ : PortGraph V₂ P) : Type where
  -- Underlying vertex projection.
  toFun : V₁ → V₂
  -- Surjectivity onto the quotient graph.
  surjective : Function.Surjective toFun
  -- Local port isomorphism along every edge `(v, p)`.
  map_mate : IsCoveringMap G₁ G₂ toFun

/-- Port-preserving automorphism of a `PortGraph V P`. -/
structure NetAut {V P : Type} (G : PortGraph V P) : Type where
  -- Underlying vertex bijection.
  toEquiv : V ≃ V
  -- Local port compatibility.
  map_mate : IsCoveringMap G G toEquiv

/-- Identity automorphism of any `PortGraph`. -/
def NetAut.refl {V P : Type} (G : PortGraph V P) : NetAut G where
  toEquiv := Equiv.refl V
  map_mate v p := by
    change (G.mate (v, p)).map (Prod.map id id) = G.mate (v, p)
    cases G.mate (v, p) with
    | none => rfl
    | some x => rfl

/-- Composition of two `NetAut` automorphisms. -/
def NetAut.trans {V P : Type} {G : PortGraph V P} (σ₁ σ₂ : NetAut G) : NetAut G where
  toEquiv := σ₁.toEquiv.trans σ₂.toEquiv
  map_mate v p := by
    have hcomp : Prod.map (σ₁.toEquiv.trans σ₂.toEquiv : V → V) (id : P → P) =
        Prod.map (σ₂.toEquiv : V → V) (id : P → P) ∘
          Prod.map (σ₁.toEquiv : V → V) (id : P → P) := rfl
    change (G.mate (v, p)).map (Prod.map (σ₁.toEquiv.trans σ₂.toEquiv) id) =
      G.mate (σ₂.toEquiv (σ₁.toEquiv v), p)
    rw [hcomp, ← Option.map_map, σ₁.map_mate v p, σ₂.map_mate (σ₁.toEquiv v) p]

/-- Inverse of a `NetAut` automorphism. -/
def NetAut.symm {V P : Type} {G : PortGraph V P} (σ : NetAut G) : NetAut G where
  toEquiv := σ.toEquiv.symm
  map_mate v p := by
    have h := σ.map_mate (σ.toEquiv.symm v) p
    rw [Equiv.apply_symm_apply] at h
    cases h1 : G.mate (σ.toEquiv.symm v, p) with
    | none =>
      rw [h1, Option.map_none] at h
      rw [← h]; rfl
    | some wq =>
      rcases wq with ⟨w, q⟩
      rw [h1, Option.map_some] at h
      rw [← h]
      simp [Option.map_some, Prod.map, Equiv.symm_apply_apply]

/-- Every `NetAut G` induces a self-covering `CoveringProj G G`. -/
def NetAut.toCoveringProj {V P : Type} {G : PortGraph V P} (σ : NetAut G) : CoveringProj G G where
  toFun := σ.toEquiv
  surjective := σ.toEquiv.surjective
  map_mate := σ.map_mate

/-! ## Section 2: Anonymous Symmetric Protocols, Covering Impossibility, & Ring Extension -/

/-- Anonymous deterministic synchronous distributed protocol (`Bougé 1988`, §2): identical local
transition program `step : S → (P → Option S) → S` executed at every vertex without node IDs. -/
structure SymProtocol (P S : Type) : Type where
  -- Common initial state of all processes.
  initState : S
  -- Local leader decision predicate.
  isLeader : S → Bool
  -- Synchronous state-transition function taking own state and neighbor states per port.
  step : S → (P → Option S) → S

/-- Neighbor state view from vertex `v` across port `p` under global state map `st`. -/
def neighborView {V P S : Type} (G : PortGraph V P) (st : V → S) (v : V) (p : P) : Option S :=
  (G.mate (v, p)).map fun x => st x.1

/-- One synchronous round updating every vertex uniformly via `proto.step`. -/
def globalStep {V P S : Type} (G : PortGraph V P) (proto : SymProtocol P S)
    (st : V → S) (v : V) : S :=
  proto.step (st v) (neighborView G st v)

/-- Synchronous execution trace of `proto` on `G` starting from the homogeneous `initState`. -/
def run {V P S : Type} (G : PortGraph V P) (proto : SymProtocol P S) (t : ℕ) : V → S :=
  (globalStep G proto)^[t] (fun _ => proto.initState)

/-- Number of elected leaders at round `t` on finite network `G`. -/
def leaderCount {V P S : Type} [Fintype V]
    (G : PortGraph V P) (proto : SymProtocol P S) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun v => proto.isLeader (run G proto t v)).card

/-- A symmetric protocol elects a unique leader on finite `G` iff some round has exactly `1`
leader. -/
def ElectsUniqueLeader {V P S : Type} [Fintype V]
    (G : PortGraph V P) (proto : SymProtocol P S) : Prop :=
  ∃ t : ℕ, leaderCount G proto t = 1

/-- **Covering Equivariance (`Bougé 1988`, Lemma 2.1):**
along any port-preserving covering `φ : CoveringProj G₁ G₂`, every vertex `v` in `G₁` computes
the exact same state at every round `t` as its quotient image `φ v` in `G₂`. -/
theorem bouge88_covering_equivariance {V₁ V₂ P S : Type}
    {G₁ : PortGraph V₁ P} {G₂ : PortGraph V₂ P} (φ : CoveringProj G₁ G₂)
    (proto : SymProtocol P S) (t : ℕ) (v : V₁) :
    run G₁ proto t v = run G₂ proto t (φ.toFun v) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run, Function.iterate_succ_apply']
    change proto.step (run G₁ proto t v) (neighborView G₁ (run G₁ proto t) v) =
      proto.step (run G₂ proto t (φ.toFun v)) (neighborView G₂ (run G₂ proto t) (φ.toFun v))
    rw [ih v]
    congr 1
    funext p
    unfold neighborView
    have hmap := φ.map_mate v p
    rw [← hmap, Option.map_map]
    cases G₁.mate (v, p) with
    | none => rfl
    | some x =>
      rcases x with ⟨w, q⟩
      simp only [Option.map_some, Function.comp_apply, Prod.map_apply]
      exact congrArg some (ih w)

/-- **Fiber Leader-Count Formula:**
for any covering projection `φ : CoveringProj G₁ G₂`, the leader count in `G₁` at round `t`
equals the sum over all `w : V₂` of fiber sizes `(φ⁻¹(w)).card` whenever `w` is a leader. -/
theorem bouge88_leaderCount_eq_sum_fiber {V₁ V₂ P S : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : PortGraph V₁ P} {G₂ : PortGraph V₂ P} (φ : CoveringProj G₁ G₂)
    (proto : SymProtocol P S) (t : ℕ) :
    leaderCount G₁ proto t =
      ∑ w : V₂, if proto.isLeader (run G₂ proto t w)
        then (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card
        else 0 := by
  classical
  unfold leaderCount
  have hpart : (Finset.univ.filter fun v : V₁ => proto.isLeader (run G₁ proto t v) = true) =
      Finset.biUnion (Finset.univ.filter fun w : V₂ =>
        proto.isLeader (run G₂ proto t w) = true)
        (fun w => Finset.univ.filter fun v : V₁ => φ.toFun v = w) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [bouge88_covering_equivariance φ proto t v]
    constructor
    · intro h; exact ⟨φ.toFun v, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  rw [hpart, Finset.card_biUnion]
  · simp only [Finset.sum_filter]
  · intro w₁ _ w₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- **Covering Fiber Divisibility (`Bougé 1988`, Theorem 2.1):**
if every fiber `φ⁻¹(w)` has size divisible by `k`, then `k` divides `leaderCount G₁ proto t`
at every round `t`. -/
theorem bouge88_fiber_divisibility {V₁ V₂ P S : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : PortGraph V₁ P} {G₂ : PortGraph V₂ P} (φ : CoveringProj G₁ G₂)
    (proto : SymProtocol P S) (k : ℕ)
    (hdiv : ∀ w : V₂, k ∣ (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card) (t : ℕ) :
    k ∣ leaderCount G₁ proto t := by
  rw [bouge88_leaderCount_eq_sum_fiber φ proto t]
  refine nat_dvd_sum Finset.univ _ k fun w _ => ?_
  split_ifs
  · exact hdiv w
  · exact Nat.dvd_zero k

/-- **Covering Impossibility Theorem (`Bougé 1988`, Theorem 2.1):**
if `φ : CoveringProj G₁ G₂` has every fiber of cardinality `≥ 2`, then no symmetric deterministic
protocol elects a unique leader on `G₁`. -/
theorem bouge88_covering_impossibility {V₁ V₂ P S : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : PortGraph V₁ P} {G₂ : PortGraph V₂ P} (φ : CoveringProj G₁ G₂)
    (proto : SymProtocol P S)
    (hfiber : ∀ w : V₂, 2 ≤ (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card) :
    ¬ ElectsUniqueLeader G₁ proto := by
  rintro ⟨t, ht⟩
  rw [bouge88_leaderCount_eq_sum_fiber φ proto t] at ht
  by_cases hex : ∃ w : V₂, proto.isLeader (run G₂ proto t w) = true
  · rcases hex with ⟨w₀, hw₀⟩
    have hle : (Finset.univ.filter fun v : V₁ => φ.toFun v = w₀).card ≤
        ∑ w : V₂, if proto.isLeader (run G₂ proto t w) = true
          then (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card
          else 0 := by
      have hterm := nat_le_sum Finset.univ (fun w : V₂ =>
        if proto.isLeader (run G₂ proto t w) = true
        then (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card else 0) (Finset.mem_univ w₀)
      simpa [hw₀] using hterm
    have hge2 := hfiber w₀
    omega
  · have hzero : ∑ w : V₂, (if proto.isLeader (run G₂ proto t w) = true
        then (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : proto.isLeader (run G₂ proto t w) ≠ true := fun h => hex ⟨w, h⟩
      simp [hnot]
    omega

/-- **Automorphism Equivariance:**
every network automorphism `σ : NetAut G` preserves the local state of every round `t`. -/
theorem bouge88_automorphism_equivariance {V P S : Type} {G : PortGraph V P}
    (σ : NetAut G) (proto : SymProtocol P S) (t : ℕ) (v : V) :
    run G proto t (σ.toEquiv v) = run G proto t v :=
  (bouge88_covering_equivariance σ.toCoveringProj proto t v).symm

/-- **Fixed-Point-Free Symmetry Impossibility (`Bougé 1988`, Corollary 2.1):**
if every vertex `v` in a finite network `G` is moved by at least one automorphism `σ : NetAut G`
(`σ.toEquiv v ≠ v`), then no symmetric deterministic protocol can elect a unique leader on `G`. -/
theorem bouge88_no_fixed_point_impossibility {V P S : Type} [Fintype V]
    {G : PortGraph V P} (proto : SymProtocol P S)
    (hmoved : ∀ v : V, ∃ σ : NetAut G, σ.toEquiv v ≠ v) :
    ¬ ElectsUniqueLeader G proto := by
  classical
  rintro ⟨t, ht⟩
  have hone : (Finset.univ.filter fun v : V => proto.isLeader (run G proto t v) = true).card = 1 :=
    ht
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hone
  have hv₀_mem : v₀ ∈ Finset.univ.filter fun v : V => proto.isLeader (run G proto t v) = true := by
    rw [hv₀]; simp
  obtain ⟨σ, hσ⟩ := hmoved v₀
  have hσ_mem : σ.toEquiv v₀ ∈
      Finset.univ.filter fun v : V => proto.isLeader (run G proto t v) = true := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀_mem ⊢
    rwa [bouge88_automorphism_equivariance σ proto t v₀]
  rw [hv₀, Finset.mem_singleton] at hσ_mem
  exact hσ hσ_mem

/-- Finite vertex-orbit divisibility (`Bougé 1988`): if the vertex set decomposes into `NetAut`-
closed classes indexed by `orb : V → I`, each of size divisible by `k`, then `k ∣ leaderCount G
proto t` at every round. -/
theorem bouge88_orbit_divisibility {V P S : Type} [Fintype V] [DecidableEq V]
    {G : PortGraph V P} (proto : SymProtocol P S) {I : Type} [Fintype I] [DecidableEq I]
    (orb : V → I) (hconst : ∀ v₁ v₂ : V, orb v₁ = orb v₂ → ∃ σ : NetAut G, σ.toEquiv v₁ = v₂)
    (k : ℕ) (hdiv : ∀ i : I, k ∣ (Finset.univ.filter fun v : V => orb v = i).card) (t : ℕ) :
    k ∣ leaderCount G proto t := by
  classical
  unfold leaderCount
  let L : Finset V := Finset.univ.filter fun v : V => proto.isLeader (run G proto t v) = true
  have hL : L = Finset.biUnion (Finset.image orb L)
      (fun i => Finset.univ.filter fun v : V => orb v = i) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      exact ⟨orb v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, heq⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := hconst u v heq
      dsimp only [L] at hu ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rwa [← hσ, bouge88_automorphism_equivariance σ proto t u]
  rw [show (Finset.univ.filter fun v : V => proto.isLeader (run G proto t v) = true) = L from rfl]
  rw [hL, Finset.card_biUnion]
  · exact nat_dvd_sum (Finset.image orb L) _ k fun i _ => hdiv i
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hij (hv₁.symm.trans hv₂)

/-- Modular successor step on `Fin n`. -/
def ringNext (n : ℕ) [NeZero n] (v : Fin n) : Fin n :=
  ⟨(v.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Modular predecessor step on `Fin n`. -/
def ringPrev (n : ℕ) [NeZero n] (v : Fin n) : Fin n :=
  ⟨(v.1 + (n - 1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Cyclic modular shift `v ↦ v + r (mod n)` on `Fin n`. -/
def ringShift (n : ℕ) [NeZero n] (r v : Fin n) : Fin n :=
  ⟨(v.1 + r.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private theorem ringNext_ringPrev (n : ℕ) [NeZero n] (v : Fin n) :
    ringNext n (ringPrev n v) = v := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlt : v.1 < n := v.isLt
  apply Fin.ext
  dsimp [ringNext, ringPrev]
  rw [Nat.mod_add_mod, show v.1 + (n - 1) + 1 = v.1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hlt]

private theorem ringPrev_ringNext (n : ℕ) [NeZero n] (v : Fin n) :
    ringPrev n (ringNext n v) = v := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlt : v.1 < n := v.isLt
  apply Fin.ext
  dsimp [ringPrev, ringNext]
  rw [Nat.mod_add_mod, show v.1 + 1 + (n - 1) = v.1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hlt]

/-- Oriented ring of size `n` (`n ≥ 1`) as a `PortGraph (Fin n) Bool` (`false` = left/CCW port,
`true` = right/CW port), matching deterministic ring symmetry (`cslib-frontier`, `5d400dab`). -/
def ringPortGraph (n : ℕ) [NeZero n] : PortGraph (Fin n) Bool where
  mate x := if x.2 then some (ringNext n x.1, false) else some (ringPrev n x.1, true)
  mate_symm v p w q h := by
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [ringNext_ringPrev]
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [ringPrev_ringNext]

/-- Shift rotation `v ↦ v + r (mod n)` is a `NetAut` of `ringPortGraph n`. -/
def ringShiftAut (n : ℕ) [NeZero n] (r : Fin n) : NetAut (ringPortGraph n) where
  toEquiv :=
    { toFun := ringShift n r
      invFun := fun v => ⟨(v.1 + (n - r.1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
      left_inv := fun v => by
        have hlt := v.isLt
        have hr := r.isLt
        apply Fin.ext
        dsimp [ringShift]
        rw [Nat.mod_add_mod, show v.1 + r.1 + (n - r.1) = v.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      right_inv := fun v => by
        have hlt := v.isLt
        have hr := r.isLt
        apply Fin.ext
        dsimp [ringShift]
        rw [Nat.mod_add_mod, show v.1 + (n - r.1) + r.1 = v.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt] }
  map_mate v p := by
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    cases p
    · simp only [ringPortGraph, Bool.false_eq_true, ↓reduceIte, Option.map_some, Prod.map_apply,
        id_eq, Equiv.coe_fn_mk, Option.some.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, trivial⟩
      dsimp [ringShift, ringPrev]
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show v.1 + (n - 1) + r.1 = v.1 + r.1 + (n - 1) by omega]
    · simp only [ringPortGraph, ↓reduceIte, Option.map_some, Prod.map_apply, id_eq,
        Equiv.coe_fn_mk, Option.some.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, trivial⟩
      dsimp [ringShift, ringNext]
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show v.1 + 1 + r.1 = v.1 + r.1 + 1 by omega]

/-- **Deterministic Ring Equivariance Extension:**
every `SymProtocol Bool S` on `ringPortGraph n` satisfies rotation shift invariance (`run` at
`ringShift n r i` equals `run` at `i`), recovering the deterministic ring equivariance theorem in
`CslibFrontier/Computability/Distributed/RingElection/Anonymous.lean` (`5d400dab`, lines 19–42). -/
theorem bouge88_ring_equivariance (n : ℕ) [NeZero n] {S : Type}
    (proto : SymProtocol Bool S) (t : ℕ) (i r : Fin n) :
    run (ringPortGraph n) proto t (ringShift n r i) = run (ringPortGraph n) proto t i :=
  bouge88_automorphism_equivariance (ringShiftAut n r) proto t i

/-- **Ring Election Impossibility from General Covering Symmetry:**
for any `n ≥ 2`, `ringShiftAut n 1` moves every vertex of `ringPortGraph n`, so
`bouge88_no_fixed_point_impossibility` immediately rules out unique leader election. -/
theorem bouge88_recovers_ring_impossibility (n : ℕ) [NeZero n] (hn : 2 ≤ n) {S : Type}
    (proto : SymProtocol Bool S) :
    ¬ ElectsUniqueLeader (ringPortGraph n) proto := by
  refine bouge88_no_fixed_point_impossibility proto fun v => ?_
  refine ⟨ringShiftAut n ⟨1, by omega⟩, fun heq => ?_⟩
  have hval : (ringShift n ⟨1, by omega⟩ v).val = v.val := congrArg Fin.val heq
  dsimp [ringShift] at hval
  have hv_lt : v.val < n := v.isLt
  by_cases hwrap : v.val + 1 < n
  · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
  · have hwrap_eq : v.val + 1 = n := by omega
    rw [hwrap_eq, Nat.mod_self] at hval
    omega

/-- Explicit 3-vertex asymmetric path graph `0 — 1 — 2`: vertex `1` uniquely has both ports active
(`false` and `true`), while `0` and `2` only use port `false`. -/
def asym3Graph : PortGraph (Fin 3) Bool where
  mate
    | (0, false) => some (1, false)
    | (1, false) => some (0, false)
    | (1, true) => some (2, false)
    | (2, false) => some (1, true)
    | (_, _) => none
  mate_symm v p w q h := by
    fin_cases v <;> cases p
    · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
    · cases h
    · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
    · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
    · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
    · cases h

/-- 1-round local protocol electing vertex `1` (the unique degree-2 center) in `asym3Graph`. -/
def asym3Proto : SymProtocol Bool Bool where
  initState := false
  isLeader := id
  step _ nbrs := (nbrs false).isSome && (nbrs true).isSome

/-- **Positive Asymmetric Contrast (`bouge88_asymmetric_positive_contrast`):**
unlike homogeneous symmetric rings (`bouge88_recovers_ring_impossibility`), breaking port symmetry
on `asym3Graph` allows `asym3Proto` to elect the unique center vertex `1` in exactly `1` round. -/
theorem bouge88_asymmetric_positive_contrast :
    ElectsUniqueLeader asym3Graph asym3Proto ∧ leaderCount asym3Graph asym3Proto 1 = 1 := by
  have h1 : leaderCount asym3Graph asym3Proto 1 = 1 := by
    unfold leaderCount
    have hfilt : (Finset.univ.filter fun v : Fin 3 =>
        asym3Proto.isLeader (run asym3Graph asym3Proto 1 v)) = {1} := by
      ext v
      fin_cases v <;>
        simp [asym3Proto, run, globalStep, neighborView, asym3Graph]
    rw [hfilt, Finset.card_singleton]
  exact ⟨⟨1, h1⟩, h1⟩

/-! ## Section 3: Symmetric CSP (`CSP_IO` vs. `CSP_I`), `C_4 → K_2`, & Half-Duplex 2-CFSM Bridge -/

/-- Guard direction in symmetric CSP (`Bougé 1988`, §3). -/
inductive CSPGuardDir (Q Msg : Type) : Type where
  -- Output guard emitting `msg` and transitioning to `next`.
  | out (msg : Msg) (next : Q) : CSPGuardDir Q Msg
  -- Input guard accepting `msg` and transitioning to `next`.
  | inp (msg : Msg) (next : Q) : CSPGuardDir Q Msg
  deriving DecidableEq, Repr

/-- Guarded command in a symmetric `CSP_IO` program (`Bougé 1988`, §3): enabled from state `src`
over port `port`. -/
structure CSPGuard (P Q Msg : Type) : Type where
  -- Local source control state.
  src : Q
  -- Port identifier along which rendezvous occurs.
  port : P
  -- Input or output action with target state.
  dir : CSPGuardDir Q Msg
  deriving DecidableEq, Repr

/-- Symmetric `CSP_IO` distributed program (`Bougé 1988`, §3): every vertex executes the same
initial state, leader predicate, and input/output-guarded transition list. -/
structure SymCSPIO (P Q Msg : Type) : Type where
  -- Initial local state of all nodes.
  initState : Q
  -- Local leader decision predicate.
  isLeader : Q → Bool
  -- Finite list of symmetric guarded transitions.
  guards : List (CSPGuard P Q Msg)

/-- Asynchronous/nondeterministic single rendezvous step of a `SymCSPIO` program on a
`PortGraph V P`: adjacent matched ports `(v, p) ↔ (w, q)` synchronize on identical `msg`. -/
inductive CSPIOStep {V P Q Msg : Type} [DecidableEq V]
    (G : PortGraph V P) (prog : SymCSPIO P Q Msg) : (V → Q) → (V → Q) → Prop where
  | sync (st : V → Q) (v w : V) (p q : P) (m : Msg) (qv' qw' : Q)
      (hmate : G.mate (v, p) = some (w, q))
      (hout : ⟨st v, p, .out m qv'⟩ ∈ prog.guards)
      (hinp : ⟨st w, q, .inp m qw'⟩ ∈ prog.guards) :
      CSPIOStep G prog st (Function.update (Function.update st v qv') w qw')

/-- Reachable global state map of `prog` on `G` starting from the homogeneous `initState`. -/
abbrev CSPIOReach {V P Q Msg : Type} [DecidableEq V]
    (G : PortGraph V P) (prog : SymCSPIO P Q Msg) : (V → Q) → Prop :=
  Relation.ReflTransGen (CSPIOStep G prog) (fun _ => prog.initState)

/-- Terminal global state map of `prog` on `G` (no enabled `CSPIOStep` transitions). -/
def CSPIOStuck {V P Q Msg : Type} [DecidableEq V]
    (G : PortGraph V P) (prog : SymCSPIO P Q Msg) (st : V → Q) : Prop :=
  ¬ ∃ st', CSPIOStep G prog st st'

/-- Leader count in global `CSP_IO` state `st`. -/
def cspLeaderCount {V Q : Type} [Fintype V] (isLeader : Q → Bool) (st : V → Q) : ℕ :=
  (Finset.univ.filter fun v => isLeader (st v) = true).card

/-- `CSP_I` (`Bougé 1988`, §3): restricted symmetric CSP without output guards in alternative
commands; every state `q` is *exclusively* either a committed output (`sendCmd q = some ...`) or
an input-alternative state (`recvCmds q`), never both simultaneously. -/
structure SymCSPI (P Q Msg : Type) : Type where
  -- Initial local state of all nodes.
  initState : Q
  -- Local leader decision predicate.
  isLeader : Q → Bool
  -- Committed single-output action (if `q` is an output state).
  sendCmd : Q → Option (P × Msg × Q)
  -- Input-guard alternatives (empty whenever `sendCmd q ≠ none`).
  recvCmds : Q → List (P × Msg × Q)
  -- Disjointness: no state admits both output and input guards (`CSP_I` discipline).
  disjoint_io : ∀ q, sendCmd q ≠ none → recvCmds q = []

/-- Single rendezvous step of `SymCSPI` on `PortGraph V P`. -/
inductive CSPIStep {V P Q Msg : Type} [DecidableEq V]
    (G : PortGraph V P) (prog : SymCSPI P Q Msg) : (V → Q) → (V → Q) → Prop where
  | sync (st : V → Q) (v w : V) (p q : P) (m : Msg) (qv' qw' : Q)
      (hmate : G.mate (v, p) = some (w, q))
      (hout : prog.sendCmd (st v) = some (p, m, qv'))
      (hinp : (q, m, qw') ∈ prog.recvCmds (st w)) :
      CSPIStep G prog st (Function.update (Function.update st v qv') w qw')

/-- **`CSP_I` Universal Symmetry Deadlock (`Bougé 1988`, Theorem 3.1 / Prop. 4.1):**
from any homogeneous initial configuration `fun _ => prog.initState` on *any* port graph `G`,
a deterministic symmetric `SymCSPI` program cannot execute even a single rendezvous step. -/
theorem bouge88_csp_i_deadlock_on_any_symmetric_graph {V P Q Msg : Type} [DecidableEq V]
    (G : PortGraph V P) (prog : SymCSPI P Q Msg) :
    ¬ ∃ st', CSPIStep G prog (fun _ => prog.initState) st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | sync _ _ _ _ _ _ _ hmate hout hinp =>
    have hne : prog.sendCmd prog.initState ≠ none := fun h => by rw [h] at hout; cases hout
    have hnil := prog.disjoint_io prog.initState hne
    rw [hnil] at hinp
    cases hinp

/-- Minimal `SymCSPIO` leader-election program on `K_2` (`ringPortGraph 2`):
in state `0`, either sends `true` along port `true` to become leader `1` or receives `true` along
port `false` to become follower `2`. (On `ringPortGraph 2`, `mate (v, true) = some (v + 1, false)`.)
-/
def k2LeaderCSP : SymCSPIO Bool (Fin 3) Bool where
  initState := 0
  isLeader q := q == 1
  guards :=
    [ ⟨0, true, .out true 1⟩,
      ⟨0, false, .inp true 2⟩ ]

/-- **Exact `CSP_IO` vs. `CSP_I` Expressiveness Separation on `K_2` (`Bougé 1988`, §3–4):**
on `K_2 = ringPortGraph 2`:
1. `SymCSPI` cannot make a single step (`¬ ∃ st', CSPIStep (ringPortGraph 2) prog ...`), so every
   reachable state keeps `0` or `2` leaders (`≠ 1`).
2. `k2LeaderCSP : SymCSPIO` executes a 1-step rendezvous from `(0, 0)` to a stuck configuration
   with **exactly `1` leader** (`v = 0` in state `1`, `v = 1` in state `2`). -/
theorem bouge88_csp_io_vs_i_on_k2 :
    (∀ (Q Msg : Type) (prog : SymCSPI Bool Q Msg) (st : Fin 2 → Q),
      Relation.ReflTransGen (CSPIStep (ringPortGraph 2) prog) (fun _ => prog.initState) st →
      cspLeaderCount prog.isLeader st ≠ 1) ∧
    (∃ st : Fin 2 → Fin 3,
      CSPIOReach (ringPortGraph 2) k2LeaderCSP st ∧
      CSPIOStuck (ringPortGraph 2) k2LeaderCSP st ∧
      cspLeaderCount k2LeaderCSP.isLeader st = 1) := by
  constructor
  · intro Q Msg prog st hr
    have hzero : st = fun _ => prog.initState := by
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ => exact absurd ⟨_, hs⟩ (bouge88_csp_i_deadlock_on_any_symmetric_graph _ prog)
    subst hzero
    unfold cspLeaderCount
    by_cases hl : prog.isLeader prog.initState = true
    · have huniv : (Finset.univ.filter fun _ : Fin 2 =>
          prog.isLeader prog.initState = true) = Finset.univ := by
        ext v; simp [hl]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      decide
    · have hempty : (Finset.univ.filter fun _ : Fin 2 =>
          prog.isLeader prog.initState = true) = ∅ := by
        ext v; simp [hl]
      rw [hempty, Finset.card_empty]
      decide
  · let st₁ : Fin 2 → Fin 3 :=
      Function.update (Function.update (fun _ : Fin 2 => 0) 0 1) 1 2
    have hmate01 : (ringPortGraph 2).mate (0, true) = some (1, false) := rfl
    have hstep : CSPIOStep (ringPortGraph 2) k2LeaderCSP (fun _ => 0) st₁ :=
      CSPIOStep.sync (fun _ => 0) 0 1 true false true 1 2
        hmate01 (by simp [k2LeaderCSP]) (by simp [k2LeaderCSP])
    have hstuck : CSPIOStuck (ringPortGraph 2) k2LeaderCSP st₁ := by
      rintro ⟨st', hs⟩
      cases hs with
      | sync v w p q m qv' qw' hmate hout _ =>
        simp only [k2LeaderCSP, List.mem_cons, List.not_mem_nil, or_false] at hout
        rcases hout with hout | hout
        · have hv0 : st₁ v = 0 := congrArg CSPGuard.src hout
          fin_cases v <;> simp [st₁, Function.update] at hv0
        · have hdir := congrArg CSPGuard.dir hout
          cases hdir
    have hcard : cspLeaderCount k2LeaderCSP.isLeader st₁ = 1 := by
      unfold cspLeaderCount
      have hfilt : (Finset.univ.filter fun v : Fin 2 => k2LeaderCSP.isLeader (st₁ v) = true) =
          {0} := by
        ext v
        fin_cases v <;> simp [st₁, k2LeaderCSP, Function.update]
      rw [hfilt, Finset.card_singleton]
    exact ⟨st₁, Relation.ReflTransGen.single hstep, hstuck, hcard⟩

/-- Explicit 2-sheeted covering projection from the 4-cycle `C_4 = ringPortGraph 4` onto
`K_2 = ringPortGraph 2` (`v ↦ v.1 % 2`). -/
def cycle4ToK2Covering : CoveringProj (ringPortGraph 4) (ringPortGraph 2) where
  toFun v := ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩
  surjective w := ⟨⟨w.1, Nat.lt_trans w.2 (by decide)⟩, Fin.ext (Nat.mod_eq_of_lt w.2)⟩
  map_mate v p := by
    fin_cases v <;> cases p <;> rfl

/-- **Covering Lift for Symmetric `CSP_IO` (`Bougé 1988`, Lemma 4.1):**
every fiber-uniform state projection along `cycle4ToK2Covering : C_4 → K_2` produces an even
leader count on `C_4` (`2 ∣ cspLeaderCount`), ruling out `1` leader. -/
theorem bouge88_csp_io_covering_lift_even {Q Msg : Type} (prog : SymCSPIO Bool Q Msg)
    (st₂ : Fin 2 → Q) :
    2 ∣ cspLeaderCount prog.isLeader (fun v : Fin 4 => st₂ (cycle4ToK2Covering.toFun v)) := by
  classical
  let st₁ : Fin 4 → Q := fun v => st₂ (cycle4ToK2Covering.toFun v)
  have hf0 : st₁ 0 = st₂ 0 := rfl
  have hf1 : st₁ 1 = st₂ 1 := rfl
  have hf2 : st₁ 2 = st₂ 0 := rfl
  have hf3 : st₁ 3 = st₂ 1 := rfl
  unfold cspLeaderCount
  by_cases h0 : prog.isLeader (st₂ 0) = true <;> by_cases h1 : prog.isLeader (st₂ 1) = true
  · have huniv : (Finset.univ.filter fun v : Fin 4 => prog.isLeader (st₁ v) = true) = Finset.univ := by
      ext v
      fin_cases v
      · simpa [hf0] using h0
      · simpa [hf1] using h1
      · simpa [hf2] using h0
      · simpa [hf3] using h1
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    decide
  · have hpair : (Finset.univ.filter fun v : Fin 4 => prog.isLeader (st₁ v) = true) = {0, 2} := by
      ext v
      fin_cases v
      · simpa [hf0] using h0
      · simp [hf1, h1]
      · simpa [hf2] using h0
      · simp [hf3, h1]
    rw [hpair]
    decide
  · have hpair : (Finset.univ.filter fun v : Fin 4 => prog.isLeader (st₁ v) = true) = {1, 3} := by
      ext v
      fin_cases v
      · simp [hf0, h0]
      · simpa [hf1] using h1
      · simp [hf2, h0]
      · simpa [hf3] using h1
    rw [hpair]
    decide
  · have hempty : (Finset.univ.filter fun v : Fin 4 => prog.isLeader (st₁ v) = true) = ∅ := by
      ext v
      fin_cases v
      · simp [hf0, h0]
      · simp [hf1, h1]
      · simp [hf2, h0]
      · simp [hf3, h1]
    rw [hempty, Finset.card_empty]
    exact Nat.dvd_zero 2

/-- Global configuration invariant along arbitrary nondeterministic `k2LeaderCSP` executions on
`C_4 = ringPortGraph 4`: `card(st⁻¹(1)) = card(st⁻¹(2))` and either all `4` nodes are in `0`, an
adjacent pair is non-zero while its opposite adjacent pair is `(0, 0)`, or all `4` nodes are
non-zero. Consequently, every terminal configuration on `C_4` has **exactly `2` leaders (`≠ 1`)**.
-/
theorem bouge88_csp_io_c4_never_one_leader :
    ∀ st : Fin 4 → Fin 3,
      CSPIOReach (ringPortGraph 4) k2LeaderCSP st →
      CSPIOStuck (ringPortGraph 4) k2LeaderCSP st →
      cspLeaderCount k2LeaderCSP.isLeader st = 2 ∧
      cspLeaderCount k2LeaderCSP.isLeader st ≠ 1 := by
  let invZero (st : Fin 4 → Fin 3) : Prop :=
    (∀ v : Fin 4, st v = 0) ∨
    (∃ a : Fin 4, st a ≠ 0 ∧ st (a + 1) ≠ 0 ∧ st (a + 2) = 0 ∧ st (a + 3) = 0) ∨
    (∀ v : Fin 4, st v ≠ 0)
  have hreach_inv : ∀ st : Fin 4 → Fin 3,
      CSPIOReach (ringPortGraph 4) k2LeaderCSP st →
      (Finset.univ.filter fun v : Fin 4 => st v = 1).card =
        (Finset.univ.filter fun v : Fin 4 => st v = 2).card ∧
      invZero st := by
    intro st hr
    induction hr with
    | refl =>
      refine ⟨?_, Or.inl fun _ => rfl⟩
      have h1 : (Finset.univ.filter fun v : Fin 4 => (k2LeaderCSP.initState : Fin 3) = 1) = ∅ := by
        ext v; simp [k2LeaderCSP]
      have h2 : (Finset.univ.filter fun v : Fin 4 => (k2LeaderCSP.initState : Fin 3) = 2) = ∅ := by
        ext v; simp [k2LeaderCSP]
      rw [h1, h2]
    | @tail b c _ hstep ih =>
      rcases ih with ⟨ih_card, ih_zero⟩
      cases hstep with
      | sync v w p q m qv' qw' hmate hout hinp =>
        simp only [k2LeaderCSP, List.mem_cons, List.not_mem_nil, or_false] at hout hinp
        rcases hout with hout | hout
        · have hbv : b v = 0 := congrArg CSPGuard.src hout
          have hp : p = true := congrArg CSPGuard.port hout
          have hdir_o := congrArg CSPGuard.dir hout
          injection hdir_o with _ hqv
          subst hp hqv
          rcases hinp with hinp | hinp
          · have hdir_i := congrArg CSPGuard.dir hinp
            cases hdir_i
          · have hbw : b w = 0 := congrArg CSPGuard.src hinp
            have hq : q = false := congrArg CSPGuard.port hinp
            have hdir_i := congrArg CSPGuard.dir hinp
            injection hdir_i with _ hqw
            subst hq hqw
            have hw_eq : w = ringNext 4 v := by
              have hm' : (ringNext 4 v, false) = (w, false) := by
                simpa [ringPortGraph] using hmate
              exact (congrArg Prod.fst hm').symm
            subst hw_eq
            have hne : v ≠ ringNext 4 v := by
              fin_cases v <;> decide
            constructor
            · let b₁ := Function.update b v (1 : Fin 3)
              have h1eq : (Finset.univ.filter fun u : Fin 4 =>
                  Function.update b₁ (ringNext 4 v) (2 : Fin 3) u = 1) =
                  insert v (Finset.univ.filter fun u : Fin 4 => b u = 1) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Function.update]
                by_cases huw : u = ringNext 4 v
                · subst huw; simp [hne.symm, hbw]
                · by_cases huv : u = v
                  · subst huv; simp [b₁, huw, hbv]
                  · simp [b₁, huw, huv]
              have h2eq : (Finset.univ.filter fun u : Fin 4 =>
                  Function.update b₁ (ringNext 4 v) (2 : Fin 3) u = 2) =
                  insert (ringNext 4 v) (Finset.univ.filter fun u : Fin 4 => b u = 2) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Function.update]
                by_cases huw : u = ringNext 4 v
                · subst huw; simp
                · by_cases huv : u = v
                  · subst huv; simp [b₁, hbv]
                  · simp [b₁, huw, huv]
              have hv_not : v ∉ Finset.univ.filter fun u : Fin 4 => b u = 1 := by simp [hbv]
              have hw_not : ringNext 4 v ∉ Finset.univ.filter fun u : Fin 4 => b u = 2 := by
                simp [hbw]
              change (Finset.univ.filter fun u : Fin 4 =>
                Function.update b₁ (ringNext 4 v) (2 : Fin 3) u = 1).card = _
              rw [h1eq, h2eq, Finset.card_insert_of_notMem hv_not,
                Finset.card_insert_of_notMem hw_not, ih_card]
            · rcases ih_zero with hall0 | ⟨a, ha0, ha1, ha2, ha3⟩ | hno0
              · refine Or.inr (Or.inl ⟨v, ?_⟩)
                fin_cases v <;> simp [ringNext, Function.update, hall0]
              · refine Or.inr (Or.inr ?_)
                intro u
                fin_cases a <;> fin_cases v <;> fin_cases u <;>
                  simp_all [ringNext, Function.update]
              · exact absurd hbv (hno0 v)
        · have hdir_o := congrArg CSPGuard.dir hout
          cases hdir_o
  intro st hr hstuck
  obtain ⟨hcard_eq, hzero⟩ := hreach_inv st hr
  have hall_nz : ∀ v : Fin 4, st v ≠ 0 := by
    rcases hzero with hall0 | ⟨a, _, _, ha2, ha3⟩ | hno0
    · exfalso
      apply hstuck
      refine ⟨_, CSPIOStep.sync st 0 1 true false true 1 2
        rfl (by simp [k2LeaderCSP, hall0 0]) (by simp [k2LeaderCSP, hall0 1])⟩
    · exfalso
      apply hstuck
      have hmate_a2 : (ringPortGraph 4).mate (a + 2, true) = some (a + 3, false) := by
        fin_cases a <;> rfl
      exact ⟨_, CSPIOStep.sync st (a + 2) (a + 3) true false true 1 2
        hmate_a2 (by simp [k2LeaderCSP, ha2]) (by simp [k2LeaderCSP, ha3])⟩
    · exact hno0
  have hsum4 :
      (Finset.univ.filter fun v : Fin 4 => st v = 1).card +
        (Finset.univ.filter fun v : Fin 4 => st v = 2).card = 4 := by
    let s1 := Finset.univ.filter fun v : Fin 4 => st v = 1
    let s2 := Finset.univ.filter fun v : Fin 4 => st v = 2
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rw [hv1] at hv2; cases hv2
    have hunion : s1 ∪ s2 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hnv := hall_nz v
      match hval : st v with
      | 0 => exact absurd hval hnv
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr rfl
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlead : cspLeaderCount k2LeaderCSP.isLeader st =
      (Finset.univ.filter fun v : Fin 4 => st v = 1).card := by
    unfold cspLeaderCount
    congr 1
    ext v
    simp [k2LeaderCSP]
  omega

/-- Single-port symmetric `K_2` communication graph on `Fin 2` along distinguished port `p₀`. -/
def k2SinglePortGraph {P : Type} [DecidableEq P] (p₀ : P) : PortGraph (Fin 2) P where
  mate x := if x.2 = p₀ then some (⟨(x.1.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩, p₀) else none
  mate_symm v p w q h := by
    split_ifs at h with hp
    obtain ⟨hw, hq⟩ := Prod.mk.inj (Option.some.inj h)
    subst hw hq
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, hp.symm⟩
    fin_cases v <;> rfl

/-- Project `SymCSPIO` transitions along port `p₀` into `HDAutomaton` edges (`WSTSBackwardCoverability`). -/
def cspPortEdges {P Q Msg : Type} [DecidableEq P] (prog : SymCSPIO P Q Msg) (p₀ : P) :
    List (Q × HDAction Msg × Q) :=
  prog.guards.filterMap fun g =>
    if g.port = p₀ then
      match g.dir with
      | .out m q' => some (g.src, .send m, q')
      | .inp m q' => some (g.src, .recv m, q')
    else none

/-- Canonical symmetric half-duplex 2-CFSM induced by a `SymCSPIO` program along port `p₀`. -/
def cspIOToHalfDuplex {P Q Msg : Type} [DecidableEq P] (prog : SymCSPIO P Q Msg) (p₀ : P) :
    HalfDuplexSys Q Q Msg where
  m0 := ⟨cspPortEdges prog p₀⟩
  m1 := ⟨cspPortEdges prog p₀⟩

private theorem mem_cspPortEdges_send {P Q Msg : Type} [DecidableEq P]
    {prog : SymCSPIO P Q Msg} {p₀ : P} {src q' : Q} {m : Msg}
    (h : ⟨src, p₀, .out m q'⟩ ∈ prog.guards) :
    (src, .send m, q') ∈ cspPortEdges prog p₀ := by
  unfold cspPortEdges
  rw [List.mem_filterMap]
  exact ⟨⟨src, p₀, .out m q'⟩, h, by simp⟩

private theorem mem_cspPortEdges_recv {P Q Msg : Type} [DecidableEq P]
    {prog : SymCSPIO P Q Msg} {p₀ : P} {src q' : Q} {m : Msg}
    (h : ⟨src, p₀, .inp m q'⟩ ∈ prog.guards) :
    (src, .recv m, q') ∈ cspPortEdges prog p₀ := by
  unfold cspPortEdges
  rw [List.mem_filterMap]
  exact ⟨⟨src, p₀, .inp m q'⟩, h, by simp⟩

/-- **Symmetric `CSP_IO` to Half-Duplex 2-CFSM Single-Step Embedding (`Cécé & Finkel 2005`):**
every rendezvous step `(st 0, st 1) ↦ (st' 0, st' 1)` of `prog` on `k2SinglePortGraph p₀` is an
exact empty-channel summary step `HDSummaryStep (cspIOToHalfDuplex prog p₀)` and hence realized
by `HDReach` with empty channels before and after the step. -/
theorem bouge88_csp_io_k2_embeds_halfDuplex {P Q Msg : Type} [DecidableEq P]
    (prog : SymCSPIO P Q Msg) (p₀ : P) {st st' : Fin 2 → Q}
    (hstep : CSPIOStep (k2SinglePortGraph p₀) prog st st') :
    HDSummaryStep (cspIOToHalfDuplex prog p₀) (st 0, st 1) (st' 0, st' 1) ∧
    HDReach (cspIOToHalfDuplex prog p₀) ⟨st 0, st 1, [], []⟩ ⟨st' 0, st' 1, [], []⟩ := by
  cases hstep with
  | sync v w p q m qv' qw' hmate hout hinp =>
    have hsum : HDSummaryStep (cspIOToHalfDuplex prog p₀) (st 0, st 1)
        (Function.update (Function.update st v qv') w qw' 0,
         Function.update (Function.update st v qv') w qw' 1) := by
      fin_cases v <;> dsimp only
      · have hpq : p = p₀ ∧ w = 1 ∧ q = p₀ := by
          dsimp [k2SinglePortGraph] at hmate
          split_ifs at hmate with hp
          obtain ⟨hw, hq⟩ := Prod.mk.inj (Option.some.inj hmate)
          exact ⟨hp, hw.symm, hq.symm⟩
        rcases hpq with ⟨hp, hw, hq⟩
        subst hw
        have hst_upd :
            (Function.update (Function.update st (0 : Fin 2) qv') 1 qw' 0,
             Function.update (Function.update st (0 : Fin 2) qv') 1 qw' 1) = (qv', qw') := by
          simp [Function.update]
        change HDSummaryStep (cspIOToHalfDuplex prog p₀) (st 0, st 1)
          (Function.update (Function.update st (0 : Fin 2) qv') 1 qw' 0,
           Function.update (Function.update st (0 : Fin 2) qv') 1 qw' 1)
        rw [hst_upd]
        refine Or.inl ⟨[m], ?_, ?_⟩
        · exact SendTrace.cons (mem_cspPortEdges_send (by rwa [← hp])) (SendTrace.nil _)
        · exact RecvTrace.cons (mem_cspPortEdges_recv (by rwa [← hq])) (RecvTrace.nil _)
      · have hpq : p = p₀ ∧ w = 0 ∧ q = p₀ := by
          dsimp [k2SinglePortGraph] at hmate
          split_ifs at hmate with hp
          obtain ⟨hw, hq⟩ := Prod.mk.inj (Option.some.inj hmate)
          exact ⟨hp, hw.symm, hq.symm⟩
        rcases hpq with ⟨hp, hw, hq⟩
        subst hw
        have hst_upd :
            (Function.update (Function.update st (1 : Fin 2) qv') 0 qw' 0,
             Function.update (Function.update st (1 : Fin 2) qv') 0 qw' 1) = (qw', qv') := by
          simp [Function.update]
        change HDSummaryStep (cspIOToHalfDuplex prog p₀) (st 0, st 1)
          (Function.update (Function.update st (1 : Fin 2) qv') 0 qw' 0,
           Function.update (Function.update st (1 : Fin 2) qv') 0 qw' 1)
        rw [hst_upd]
        refine Or.inr ⟨[m], ?_, ?_⟩
        · exact SendTrace.cons (mem_cspPortEdges_send (by rwa [← hp])) (SendTrace.nil _)
        · exact RecvTrace.cons (mem_cspPortEdges_recv (by rwa [← hq])) (RecvTrace.nil _)
    exact ⟨hsum, hdSummaryStep_sound (cspIOToHalfDuplex prog p₀) (Relation.ReflTransGen.single hsum)⟩

/-- Multi-step symmetric `CSP_IO` reachability on `K_2` embeds into empty-channel `HDSummaryStep`
reachability and `HDReach` in `cspIOToHalfDuplex prog p₀`. -/
theorem bouge88_csp_io_k2_reach_embeds_halfDuplex {P Q Msg : Type} [DecidableEq P]
    (prog : SymCSPIO P Q Msg) (p₀ : P) {st st' : Fin 2 → Q}
    (hreach : Relation.ReflTransGen (CSPIOStep (k2SinglePortGraph p₀) prog) st st') :
    Relation.ReflTransGen (HDSummaryStep (cspIOToHalfDuplex prog p₀))
      (st 0, st 1) (st' 0, st' 1) ∧
    HDReach (cspIOToHalfDuplex prog p₀) ⟨st 0, st 1, [], []⟩ ⟨st' 0, st' 1, [], []⟩ := by
  have hsum : Relation.ReflTransGen (HDSummaryStep (cspIOToHalfDuplex prog p₀))
      (st 0, st 1) (st' 0, st' 1) := by
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      exact Relation.ReflTransGen.tail ih (bouge88_csp_io_k2_embeds_halfDuplex prog p₀ hstep).1
  exact ⟨hsum, hdSummaryStep_sound (cspIOToHalfDuplex prog p₀) hsum⟩

/-- Converse correspondence for single-message empty-channel exchanges: any `SendTrace ... [a] ...`
plus `RecvTrace ... [a] ...` in `cspIOToHalfDuplex prog p₀` arises from a genuine `SymCSPIO`
rendezvous step on `k2SinglePortGraph p₀`. -/
theorem bouge88_halfDuplex_singleMsg_to_csp_k2 {P Q Msg : Type} [DecidableEq P]
    (prog : SymCSPIO P Q Msg) (p₀ : P) (q0 q1 q0' q1' : Q) (a : Msg)
    (hex : (SendTrace (cspIOToHalfDuplex prog p₀).m0 q0 [a] q0' ∧
            RecvTrace (cspIOToHalfDuplex prog p₀).m1 q1 [a] q1') ∨
           (SendTrace (cspIOToHalfDuplex prog p₀).m1 q1 [a] q1' ∧
            RecvTrace (cspIOToHalfDuplex prog p₀).m0 q0 [a] q0')) :
    CSPIOStep (k2SinglePortGraph p₀) prog
      (fun i : Fin 2 => if i = 0 then q0 else q1)
      (fun i : Fin 2 => if i = 0 then q0' else q1') := by
  have hfromSend : ∀ {u v : Q},
      (u, .send a, v) ∈ cspPortEdges prog p₀ → ⟨u, p₀, .out a v⟩ ∈ prog.guards := by
    intro u v hu
    unfold cspPortEdges at hu
    rw [List.mem_filterMap] at hu
    rcases hu with ⟨g, hg, hif⟩
    split_ifs at hif with hp
    cases hdir : g.dir with
    | out m next =>
      rw [hdir] at hif
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      rcases hif with ⟨hsrc, hm, hnext⟩
      cases hm
      rcases g with ⟨gs, gp, gd⟩
      dsimp at hsrc hdir hp hnext
      subst hsrc hp hnext hdir
      exact hg
    | inp m next =>
      rw [hdir] at hif
      simp at hif
  have hfromRecv : ∀ {u v : Q},
      (u, .recv a, v) ∈ cspPortEdges prog p₀ → ⟨u, p₀, .inp a v⟩ ∈ prog.guards := by
    intro u v hu
    unfold cspPortEdges at hu
    rw [List.mem_filterMap] at hu
    rcases hu with ⟨g, hg, hif⟩
    split_ifs at hif with hp
    cases hdir : g.dir with
    | out m next =>
      rw [hdir] at hif
      simp at hif
    | inp m next =>
      rw [hdir] at hif
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      rcases hif with ⟨hsrc, hm, hnext⟩
      cases hm
      rcases g with ⟨gs, gp, gd⟩
      dsimp at hsrc hdir hp hnext
      subst hsrc hp hnext hdir
      exact hg
  let st : Fin 2 → Q := fun i => if i = 0 then q0 else q1
  let st' : Fin 2 → Q := fun i => if i = 0 then q0' else q1'
  rcases hex with ⟨hs0, hr1⟩ | ⟨hs1, hr0⟩
  · cases hs0 with
    | @cons _ qm _ _ _ he0 hnil0 =>
      cases hnil0
      cases hr1 with
      | @cons _ qm1 _ _ _ he1 hnil1 =>
        cases hnil1
        have hstep := CSPIOStep.sync (G := k2SinglePortGraph p₀) st 0 1 p₀ p₀ a q0' q1'
          (by dsimp [k2SinglePortGraph]; simp)
          (hfromSend he0) (hfromRecv he1)
        have hupd : Function.update (Function.update st 0 q0') 1 q1' = st' := by
          funext i; fin_cases i <;> rfl
        simpa [hupd] using hstep
  · cases hs1 with
    | @cons _ qm _ _ _ he1 hnil1 =>
      cases hnil1
      cases hr0 with
      | @cons _ qm0 _ _ _ he0 hnil0 =>
        cases hnil0
        have hstep := CSPIOStep.sync (G := k2SinglePortGraph p₀) st 1 0 p₀ p₀ a q1' q0'
          (by dsimp [k2SinglePortGraph]; simp)
          (hfromSend he1) (hfromRecv he0)
        have hupd : Function.update (Function.update st 1 q1') 0 q0' = st' := by
          funext i; fin_cases i <;> rfl
        simpa [hupd] using hstep

/-- **Master Symmetry & Half-Duplex Synthesis (`bouge88_symmetry_and_half_duplex_synthesis`):**
bundles `Bougé '88` arbitrary-graph covering impossibility and orbit divisibility, extension of
deterministic `Fin n` ring equivariance vs. asymmetric 3-node leader election, `SymCSPIO` vs.
`SymCSPI` on `K_2` and `C_4 → K_2`, and the exact `K_2` half-duplex 2-CFSM embedding. -/
theorem bouge88_symmetry_and_half_duplex_synthesis :
    (∀ (V₁ V₂ P S : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
      (G₁ : PortGraph V₁ P) (G₂ : PortGraph V₂ P) (φ : CoveringProj G₁ G₂)
      (proto : SymProtocol P S),
      (∀ w : V₂, 2 ≤ (Finset.univ.filter fun v : V₁ => φ.toFun v = w).card) →
      ¬ ElectsUniqueLeader G₁ proto) ∧
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (S : Type) (proto : SymProtocol Bool S),
      ¬ ElectsUniqueLeader (ringPortGraph n) proto) ∧
    (ElectsUniqueLeader asym3Graph asym3Proto ∧ leaderCount asym3Graph asym3Proto 1 = 1) ∧
    (type_of% bouge88_csp_io_vs_i_on_k2) ∧
    (∀ st : Fin 4 → Fin 3,
      CSPIOReach (ringPortGraph 4) k2LeaderCSP st →
      CSPIOStuck (ringPortGraph 4) k2LeaderCSP st →
      cspLeaderCount k2LeaderCSP.isLeader st = 2) ∧
    (∀ (P Q Msg : Type) [DecidableEq P] (prog : SymCSPIO P Q Msg) (p₀ : P)
      (st st' : Fin 2 → Q),
      Relation.ReflTransGen (CSPIOStep (k2SinglePortGraph p₀) prog) st st' →
      HDReach (cspIOToHalfDuplex prog p₀) ⟨st 0, st 1, [], []⟩ ⟨st' 0, st' 1, [], []⟩) := by
  refine ⟨?_, ?_, bouge88_asymmetric_positive_contrast, bouge88_csp_io_vs_i_on_k2, ?_, ?_⟩
  · intro V₁ V₂ P S _ _ _ G₁ G₂ φ proto hfib
    exact bouge88_covering_impossibility φ proto hfib
  · intro n _ hn S proto
    exact bouge88_recovers_ring_impossibility n hn proto
  · intro st hr hstuck
    exact (bouge88_csp_io_c4_never_one_leader st hr hstuck).1
  · intro P Q Msg _ prog p₀ st st' hreach
    exact (bouge88_csp_io_k2_reach_embeds_halfDuplex prog p₀ hreach).2

end PNP.Bouge88
