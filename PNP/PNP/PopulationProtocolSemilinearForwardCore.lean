/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS66PresburgerSemilinearTheorem
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Count
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Population Protocols: Stable Computation of Semilinear Predicates (Forward Direction)

This module formalizes the forward characterization of stable computation by constant-state
population protocols from Dana Angluin, James Aspnes, Zoë Diamadi, Michael J. Fischer, and René
Peralta, *Computation in networks of passively mobile finite-state sensors*, *Distributed
Computing* 18(4):235–253 (2006), `doi:10.1007/s00446-005-0138-3`, together with the sharp 3-state
approximate-majority versus 4-state exact-majority contrast from Dana Angluin, James Aspnes, and
David Eisenstat, *A simple population protocol for fast robust approximate majority*, *Distributed
Computing* 21(2):87–102 (2008), `doi:10.1007/s00446-008-0059-z`.

## Main definitions and results

1. **Population protocols and stable computation (`PopProtocol`, `Step`, `Reach`, `OutputStable`,
   `StablyComputes`, `StablyComputes.fair_converges`):**
   - Anonymous finite-state agents interact pairwise via an asymmetric transition function
     `δ : Q → Q → Q × Q`, input map `ι : X → Q`, and output map `ω : Q → Bool`.
   - `StablyComputes.fair_converges` proves that on any finite state space, every globally fair
     execution of a stably computing protocol eventually outputs the target value forever.
2. **Boolean closure (`PopProtocol.neg`, `PopProtocol.prod`, `StablyComputable.not`,
   `StablyComputable.and`, `StablyComputable.or`):**
   - Simulations (`IsSim`) push forward and lift reachability; product protocols stably compute
     arbitrary Boolean combinations of stably computable predicates.
3. **Threshold predicates (`thresholdProtocol`, `threshold_stablyComputable`):**
   - For any finite input alphabet `X`, integer weights `a : X → ℤ`, and threshold `θ : ℤ`, the
     bounded active–passive merge/split protocol stably computes `∑_{σ ∈ x} a σ ≥ θ` for every
     input multiset `x` (including `|x| = 0, 1`).
4. **Modulo predicates (`modProtocol`, `mod_stablyComputable`):**
   - For any modulus `m ≥ 1`, residue weights `a : X → ZMod m`, and target predicate
     `T : ZMod m → Bool`, the `(m + 2)`-state active–passive protocol stably computes
     `T (∑_{σ ∈ x} a σ)`.
5. **Forward semilinearity theorem (`semilinear_stablyComputable`,
   `presburger_definable_stablyComputable`):**
   - Combining Ginsburg–Spanier quantifier elimination
     (`PNP.GS66PresburgerSemilinearTheorem.gs66_presburger_normal_forms`) with the threshold,
     modulo, and Boolean-product constructions proves that every semilinear (equivalently
     Presburger-definable) subset of `ℕ^k` is stably computable by a constant-state protocol.
6. **3-state approximate majority vs. 4-state exact majority (`approxMaj3Sym`, `approxMaj3OneWay`,
   `maj4Protocol`):**
   - Neither the symmetric cancel-and-convert 3-state protocol nor the one-way 3-state protocol
     stably computes exact majority: on `(3A, 2B)` (`n = 5`), both reach all-`B` consensus with
     positive probability. Using a maximum-principle uniqueness theorem for finite absorbing
     Markov chains (`harmonic_unique`), the exact rational wrong-absorption probabilities on
     `(3A, 2B)` are proved to be `19/156` (symmetric cancel-and-convert) and `5/16` (one-way).
   - By contrast, the 4-state protocol `maj4Protocol` stably computes exact strict majority
     `#A > #B` for all populations (`maj4Protocol_stablyComputes`), accompanied by `decide`
     witnesses across all `65` nonempty input profiles of size `1 ≤ n ≤ 10`.

## Prior-Art Credit

This development builds directly beyond
`https://github.com/google-deepmind/formal-papers/blob/91adefe64612/PaperLib/Computability/PopulationProtocol.lean`,
which defines population protocols, reachability, fairness convergence, and 2-state protocols
(`orProtocol`, `noopProtocol`), leaving the forward/converse semilinearity characterization and
the 3-vs-4-state majority separation open.
-/

set_option autoImplicit false

namespace PNP.PopulationProtocolSemilinearForwardCore

open PNP.GS66SemilinearAndPresburgerCore PNP.GS66PresburgerSemilinearTheorem

/-! ## Section 1: Population protocols, reachability, and stable computation -/

/-- A **population protocol** with state set `Q` and input alphabet `X`: a joint transition
function `δ` applied to an ordered pair (initiator, responder) of interacting agents, an input map
`ι` assigning an initial state to each input symbol, and an output map `ω` reading a Boolean
output off each state. Agents are anonymous, so a configuration is a multiset of states. -/
structure PopProtocol (Q : Type*) (X : Type*) where
  -- Joint transition function on (initiator, responder) pairs.
  δ : Q → Q → Q × Q
  -- Input map: the initial state of an agent holding a given input symbol.
  ι : X → Q
  -- Output map: the Boolean output of an agent in a given state.
  ω : Q → Bool

namespace PopProtocol

variable {Q X : Type*} (P : PopProtocol Q X)

/-- One interaction: two distinct agents in states `p` (initiator) and `q` (responder) are
replaced by agents in states `(δ p q).1` and `(δ p q).2`; all other agents `r` are unchanged. -/
def Step (c c' : Multiset Q) : Prop :=
  ∃ p q r, c = p ::ₘ q ::ₘ r ∧ c' = (P.δ p q).1 ::ₘ (P.δ p q).2 ::ₘ r

/-- Reachability: the reflexive–transitive closure of `Step`. -/
def Reach : Multiset Q → Multiset Q → Prop := Relation.ReflTransGen P.Step

/-- Reachability is reflexive. -/
theorem Reach.refl (c : Multiset Q) : P.Reach c c := Relation.ReflTransGen.refl

variable {P}

/-- Reachability is transitive. -/
theorem Reach.trans {c₁ c₂ c₃ : Multiset Q} (h₁ : P.Reach c₁ c₂) (h₂ : P.Reach c₂ c₃) :
    P.Reach c₁ c₃ := Relation.ReflTransGen.trans h₁ h₂

/-- A single interaction is a reachability witness. -/
theorem Step.reach {c c' : Multiset Q} (h : P.Step c c') : P.Reach c c' :=
  Relation.ReflTransGen.single h

/-- Explicit constructor for an interaction between agents in states `p` and `q`. -/
theorem step_pair (p q : Q) (r : Multiset Q) :
    P.Step (p ::ₘ q ::ₘ r) ((P.δ p q).1 ::ₘ (P.δ p q).2 ::ₘ r) := ⟨p, q, r, rfl, rfl⟩

/-- An interaction preserves the number of agents. -/
theorem Step.card_eq {c c' : Multiset Q} (h : P.Step c c') : Multiset.card c' = Multiset.card c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  simp

/-- Reachability preserves the number of agents. -/
theorem Reach.card_eq {c c' : Multiset Q} (h : P.Reach c c') :
    Multiset.card c' = Multiset.card c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.card_eq, ih]

/-- **Additivity of interactions:** bystander agents `e` can always be added to a step. -/
theorem Step.add_right {c c' : Multiset Q} (h : P.Step c c') (e : Multiset Q) :
    P.Step (c + e) (c' + e) := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  exact ⟨p, q, r + e, by simp [Multiset.cons_add], by simp [Multiset.cons_add]⟩

/-- **Additivity of reachability:** if `c ⟶* c'` then `c + e ⟶* c' + e` for every multiset `e` of
bystander agents. -/
theorem Reach.add_right {c c' : Multiset Q} (h : P.Reach c c') (e : Multiset Q) :
    P.Reach (c + e) (c' + e) := by
  induction h with
  | refl => exact Reach.refl P _
  | tail _ hstep ih => exact ih.trans (hstep.add_right e).reach

/-- Additivity of reachability with the bystanders added on the left. -/
theorem Reach.add_left {c c' : Multiset Q} (h : P.Reach c c') (e : Multiset Q) :
    P.Reach (e + c) (e + c') := by
  rw [add_comm e c, add_comm e c']
  exact h.add_right e

/-- Additivity of reachability for one extra bystander agent. -/
theorem Reach.cons {c c' : Multiset Q} (h : P.Reach c c') (a : Q) :
    P.Reach (a ::ₘ c) (a ::ₘ c') := by
  have := h.add_left {a}
  simpa using this

/-- The only configuration reachable from the empty population is the empty population. -/
theorem Reach.eq_zero_of_zero {c' : Multiset Q} (h : P.Reach 0 c') : c' = 0 := by
  have := h.card_eq
  simpa using this

variable (P)

/-- A configuration `c` is **output-stable with output `b`** if every agent of every configuration
reachable from `c` outputs `b`. -/
def OutputStable (b : Bool) (c : Multiset Q) : Prop :=
  ∀ c', P.Reach c c' → ∀ q ∈ c', P.ω q = b

/-- The protocol **stably computes** the predicate `ψ` on input multisets if, for every input `x`,
every configuration reachable from the initial configuration `x.map ι` can still reach an
output-stable configuration with output `ψ x`. (Under a globally fair scheduler this is equivalent
to convergence of every fair execution; see `StablyComputes.fair_converges`.) -/
def StablyComputes (ψ : Multiset X → Bool) : Prop :=
  ∀ x : Multiset X, ∀ c, P.Reach (x.map P.ι) c → ∃ c', P.Reach c c' ∧ P.OutputStable (ψ x) c'

variable {P}

/-- Output-stability is inherited by every reachable configuration. -/
theorem OutputStable.of_reach {b : Bool} {c c' : Multiset Q} (h : P.OutputStable b c)
    (hr : P.Reach c c') : P.OutputStable b c' := fun _ hr' => h _ (hr.trans hr')

/-- Every agent of an output-stable configuration has the stable output. -/
theorem OutputStable.output {b : Bool} {c : Multiset Q} (h : P.OutputStable b c) :
    ∀ q ∈ c, P.ω q = b := h c (Reach.refl P c)

/-- **Output-stable configurations are closed downward:** removing agents from an output-stable
configuration leaves it output-stable (by additivity of reachability). -/
theorem OutputStable.of_le {b : Bool} {c c' : Multiset Q} (h : P.OutputStable b c) (hle : c' ≤ c) :
    P.OutputStable b c' := by
  classical
  intro d hd q hq
  have hreach : P.Reach c (d + (c - c')) := by
    have := hd.add_right (c - c')
    rwa [add_comm c' (c - c'), Multiset.sub_add_cancel hle] at this
  exact h _ hreach q (Multiset.mem_add.2 (Or.inl hq))

/-- The empty population is output-stable for every output value. -/
theorem outputStable_zero (b : Bool) : P.OutputStable b (0 : Multiset Q) := by
  intro c' h q hq
  rw [h.eq_zero_of_zero] at hq
  exact absurd hq (Multiset.notMem_zero q)

/-- **Invariant principle for output-stability:** a set of configurations closed under
interactions, all of whose agents output `b`, consists of output-stable configurations. -/
theorem outputStable_of_invariant {b : Bool} (Inv : Multiset Q → Prop)
    (hstep : ∀ c c', Inv c → P.Step c c' → Inv c')
    (hout : ∀ c, Inv c → ∀ q ∈ c, P.ω q = b) {c : Multiset Q} (hc : Inv c) :
    P.OutputStable b c := by
  intro c' h
  have : Inv c' := by
    induction h with
    | refl => exact hc
    | tail _ hs ih => exact hstep _ _ ih hs
  exact hout c' this

/-- **Invariant principle for stable computation:** if an input-indexed invariant holds initially,
is preserved by interactions, and always allows reaching an output-stable configuration with the
correct output, then the protocol stably computes `ψ`. -/
theorem stablyComputes_of_invariant {ψ : Multiset X → Bool} (Inv : Multiset X → Multiset Q → Prop)
    (hinit : ∀ x, Inv x (x.map P.ι))
    (hstep : ∀ x c c', Inv x c → P.Step c c' → Inv x c')
    (hconv : ∀ x c, Inv x c → ∃ c', P.Reach c c' ∧ P.OutputStable (ψ x) c') :
    P.StablyComputes ψ := by
  intro x c h
  have : Inv x c := by
    induction h with
    | refl => exact hinit x
    | tail _ hs ih => exact hstep x _ _ ih hs
  exact hconv x c this

/-- **Progress principle:** if every configuration satisfying `Inv` but not `Done` has an
interaction that preserves `Inv` and strictly decreases a natural-number measure `μ`, then from
every `Inv`-configuration one can reach a configuration satisfying both `Inv` and `Done`. -/
theorem reach_of_measure (Inv Done : Multiset Q → Prop) (μ : Multiset Q → ℕ)
    (h : ∀ c, Inv c → ¬ Done c → ∃ c', P.Step c c' ∧ Inv c' ∧ μ c' < μ c) :
    ∀ c, Inv c → ∃ c', P.Reach c c' ∧ Inv c' ∧ Done c' := by
  intro c
  induction hn : μ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro hc
    by_cases hd : Done c
    · exact ⟨c, Reach.refl P c, hc, hd⟩
    · obtain ⟨c₁, hs, hc₁, hlt⟩ := h c hc hd
      obtain ⟨c₂, hr, hc₂, hd₂⟩ := ih (μ c₁) (hn ▸ hlt) c₁ rfl hc₁
      exact ⟨c₂, hs.reach.trans hr, hc₂, hd₂⟩

/-- Two distinct states that both occur in a configuration can be split off as two agents. -/
theorem exists_cons_cons_of_mem_of_ne {c : Multiset Q} {p q : Q} (hp : p ∈ c) (hq : q ∈ c)
    (hne : p ≠ q) : ∃ r, c = p ::ₘ q ::ₘ r := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
  have hq' : q ∈ t := by
    rcases Multiset.mem_cons.1 hq with h | h
    · exact absurd h.symm hne
    · exact h
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq'
  exact ⟨r, rfl⟩

/-- If at least two agents satisfy a predicate, two such agents can be split off. -/
theorem exists_cons_cons_of_two_le_countP (f : Q → Prop) [DecidablePred f] {c : Multiset Q}
    (h : 2 ≤ Multiset.countP f c) : ∃ p q r, f p ∧ f q ∧ c = p ::ₘ q ::ₘ r := by
  obtain ⟨p, hp, hfp⟩ := Multiset.countP_pos.1 (by omega : 0 < Multiset.countP f c)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [Multiset.countP_cons_of_pos _ hfp] at h
  obtain ⟨q, hq, hfq⟩ := Multiset.countP_pos.1 (by omega : 0 < Multiset.countP f t)
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
  exact ⟨p, q, r, hfp, hfq, rfl⟩

/-! ## Section 2: Globally fair executions converge -/

/-- An **execution** is an infinite sequence of configurations in which consecutive configurations
are equal or related by one interaction. (Stuttering is allowed so that populations with fewer
than two agents, which have no interaction, still have executions.) -/
def IsExecution (P : PopProtocol Q X) (e : ℕ → Multiset Q) : Prop :=
  ∀ t, e (t + 1) = e t ∨ P.Step (e t) (e (t + 1))

/-- **Global fairness** (Angluin–Aspnes–Diamadi–Fischer–Peralta): if a configuration `c` occurs
infinitely often and `c ⟶ c'` is a possible interaction, then `c'` occurs infinitely often. -/
def IsFair (P : PopProtocol Q X) (e : ℕ → Multiset Q) : Prop :=
  ∀ c c', P.Step c c' → (∃ᶠ t in Filter.atTop, e t = c) → ∃ᶠ t in Filter.atTop, e t = c'

/-- Every configuration of an execution is reachable from every earlier one. -/
theorem IsExecution.reach {e : ℕ → Multiset Q} (he : IsExecution P e) {s t : ℕ} (hst : s ≤ t) :
    P.Reach (e s) (e t) := by
  induction t, hst using Nat.le_induction with
  | base => exact Reach.refl P _
  | succ t _ ih =>
    rcases he t with h | h
    · rw [h]; exact ih
    · exact ih.trans h.reach

/-- For a finite state set there are only finitely many configurations of a given size. -/
theorem finite_card_eq [Finite Q] (n : ℕ) : Finite {c : Multiset Q // Multiset.card c = n} := by
  classical
  let f : {c : Multiset Q // Multiset.card c = n} → Q → Fin (n + 1) := fun c q =>
    ⟨Multiset.count q c.1, Nat.lt_succ_of_le ((Multiset.count_le_card q c.1).trans_eq c.2)⟩
  refine Finite.of_injective f ?_
  intro c d hcd
  apply Subtype.ext
  ext q
  have := congrFun hcd q
  simpa [f] using congrArg Fin.val this

/-- In a fair execution, the set of infinitely recurring configurations is closed under
reachability. -/
theorem IsFair.frequently_of_reach {e : ℕ → Multiset Q} (hf : IsFair P e) {c c' : Multiset Q}
    (hr : P.Reach c c') (hc : ∃ᶠ t in Filter.atTop, e t = c) :
    ∃ᶠ t in Filter.atTop, e t = c' := by
  induction hr with
  | refl => exact hc
  | tail _ hs ih => exact hf _ _ hs ih

/-- **Fair executions of a stably computing protocol converge (finite state set):** if `P` stably
computes `ψ`, then along every globally fair execution started from the initial configuration of
an input `x`, from some time on every agent outputs `ψ x` forever. -/
theorem StablyComputes.fair_converges [Finite Q] {ψ : Multiset X → Bool} (h : P.StablyComputes ψ)
    (x : Multiset X) (e : ℕ → Multiset Q) (he : IsExecution P e) (h0 : e 0 = x.map P.ι)
    (hf : IsFair P e) : ∃ T, ∀ t, T ≤ t → ∀ q ∈ e t, P.ω q = ψ x := by
  -- Some configuration recurs infinitely often, since all `e t` have the same size.
  have hcard : ∀ t, Multiset.card (e t) = Multiset.card (e 0) := fun t =>
    (he.reach (Nat.zero_le t)).card_eq
  have := finite_card_eq (Q := Q) (Multiset.card (e 0))
  obtain ⟨c, hc⟩ : ∃ c, ∃ᶠ t in Filter.atTop, e t = c := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ t in Filter.atTop,
        ∀ d : {c : Multiset Q // Multiset.card c = Multiset.card (e 0)}, e t ≠ d.1 :=
      Filter.eventually_all.2 fun d => hcon d.1
    obtain ⟨t, ht⟩ := hall.exists
    exact ht ⟨e t, hcard t⟩ rfl
  obtain ⟨t₀, ht₀⟩ := hc.exists
  have hreach : P.Reach (x.map P.ι) c := by
    rw [← h0, ← ht₀]
    exact he.reach (Nat.zero_le t₀)
  obtain ⟨c', hcc', hstab⟩ := h x c hreach
  obtain ⟨T, hT⟩ := (hf.frequently_of_reach hcc' hc).exists
  refine ⟨T, fun t hTt q hq => ?_⟩
  exact hstab (e t) (hT ▸ he.reach hTt) q hq

/-! ## Section 3: Simulations, complement, and products (Boolean closure) -/

/-- A state map `g : Q → Q'` is a **simulation** from `P` to `P'` if it commutes with the joint
transition functions. Simulations map interactions to interactions and, conversely, lift
interactions of the image configuration back to the source. -/
def IsSim {Q' X' : Type*} (P : PopProtocol Q X) (P' : PopProtocol Q' X') (g : Q → Q') : Prop :=
  ∀ p q, P'.δ (g p) (g q) = (g (P.δ p q).1, g (P.δ p q).2)

section Sim

variable {Q' X' : Type*} {P' : PopProtocol Q' X'} {g : Q → Q'}

/-- A simulation maps interactions to interactions. -/
theorem IsSim.step_map (hg : IsSim P P' g) {c c' : Multiset Q} (h : P.Step c c') :
    P'.Step (c.map g) (c'.map g) := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  refine ⟨g p, g q, r.map g, by simp, ?_⟩
  rw [hg p q]
  simp

/-- A simulation maps reachability to reachability. -/
theorem IsSim.reach_map (hg : IsSim P P' g) {c c' : Multiset Q} (h : P.Reach c c') :
    P'.Reach (c.map g) (c'.map g) := by
  induction h with
  | refl => exact Reach.refl P' _
  | tail _ hs ih => exact ih.trans (hg.step_map hs).reach

/-- **Lifting an interaction along a simulation:** every interaction available in the image
configuration `c.map g` is the image of an interaction available in `c`. -/
theorem IsSim.lift_step (hg : IsSim P P' g) {c : Multiset Q} {d : Multiset Q'}
    (h : P'.Step (c.map g) d) : ∃ c', P.Step c c' ∧ c'.map g = d := by
  classical
  obtain ⟨p, q, r, hc, rfl⟩ := h
  obtain ⟨a, ha, hap, hrest⟩ := (Multiset.map_eq_cons g c _ p).2 hc
  obtain ⟨a', ha', haq, hrest'⟩ := (Multiset.map_eq_cons g (c.erase a) _ q).2 hrest
  refine ⟨_, ⟨a, a', (c.erase a).erase a', ?_, rfl⟩, ?_⟩
  · rw [Multiset.cons_erase ha', Multiset.cons_erase ha]
  · rw [← hap, ← haq, hg a a', ← hrest']
    simp

/-- **Lifting reachability along a simulation.** -/
theorem IsSim.lift_reach (hg : IsSim P P' g) {c : Multiset Q} {d : Multiset Q'}
    (h : P'.Reach (c.map g) d) : ∃ c', P.Reach c c' ∧ c'.map g = d := by
  induction h with
  | refl => exact ⟨c, Reach.refl P c, rfl⟩
  | tail _ hs ih =>
    obtain ⟨c₁, hr, rfl⟩ := ih
    obtain ⟨c₂, hs₂, rfl⟩ := hg.lift_step hs
    exact ⟨c₂, hr.trans hs₂.reach, rfl⟩

end Sim

/-- The **complement protocol**: same transitions, negated outputs. -/
def neg (P : PopProtocol Q X) : PopProtocol Q X where
  δ := P.δ
  ι := P.ι
  ω q := !P.ω q

/-- Negating outputs turns a protocol for `ψ` into a protocol for `¬ ψ`. -/
theorem StablyComputes.neg {ψ : Multiset X → Bool} (h : P.StablyComputes ψ) :
    P.neg.StablyComputes fun x => !ψ x := by
  have hid : IsSim P.neg P id := fun _ _ => rfl
  have hid' : IsSim P P.neg id := fun _ _ => rfl
  intro x c hc
  have hc' : P.Reach (x.map P.ι) c := by
    have h1 := hid.reach_map hc
    rw [Multiset.map_id, Multiset.map_id] at h1
    exact h1
  obtain ⟨c', hr, hs⟩ := h x c hc'
  refine ⟨c', by simpa using hid'.reach_map hr, fun d hd q hq => ?_⟩
  have hd' : P.Reach c' d := by simpa using hid.reach_map hd
  change (!P.ω q) = !ψ x
  rw [hs d hd' q hq]

/-- The **product protocol**: both protocols run in parallel on the same pair of agents, and the
output combines the two component outputs through `f`. -/
def prod {Q₁ Q₂ : Type*} (P₁ : PopProtocol Q₁ X) (P₂ : PopProtocol Q₂ X)
    (f : Bool → Bool → Bool) : PopProtocol (Q₁ × Q₂) X where
  δ p q := (((P₁.δ p.1 q.1).1, (P₂.δ p.2 q.2).1), ((P₁.δ p.1 q.1).2, (P₂.δ p.2 q.2).2))
  ι x := (P₁.ι x, P₂.ι x)
  ω q := f (P₁.ω q.1) (P₂.ω q.2)

/-- **Product construction (Angluin–Aspnes–Diamadi–Fischer–Peralta):** if `P₁` stably computes
`ψ₁` and `P₂` stably computes `ψ₂`, then the product protocol stably computes any Boolean
combination `f (ψ₁ x) (ψ₂ x)`. -/
theorem StablyComputes.prod {Q₁ Q₂ : Type*} {P₁ : PopProtocol Q₁ X} {P₂ : PopProtocol Q₂ X}
    {ψ₁ ψ₂ : Multiset X → Bool} (h₁ : P₁.StablyComputes ψ₁) (h₂ : P₂.StablyComputes ψ₂)
    (f : Bool → Bool → Bool) : (P₁.prod P₂ f).StablyComputes fun x => f (ψ₁ x) (ψ₂ x) := by
  have s₁ : IsSim (P₁.prod P₂ f) P₁ Prod.fst := fun _ _ => rfl
  have s₂ : IsSim (P₁.prod P₂ f) P₂ Prod.snd := fun _ _ => rfl
  intro x c hc
  have hι₁ : (x.map (P₁.prod P₂ f).ι).map Prod.fst = x.map P₁.ι := by
    rw [Multiset.map_map]; rfl
  have hι₂ : (x.map (P₁.prod P₂ f).ι).map Prod.snd = x.map P₂.ι := by
    rw [Multiset.map_map]; rfl
  -- First stabilise the first component.
  obtain ⟨d₁, hd₁, hst₁⟩ := h₁ x (c.map Prod.fst) (hι₁ ▸ s₁.reach_map hc)
  obtain ⟨c₁, hc₁, rfl⟩ := s₁.lift_reach hd₁
  -- Then stabilise the second component; the first stays stable.
  obtain ⟨d₂, hd₂, hst₂⟩ := h₂ x (c₁.map Prod.snd) (hι₂ ▸ s₂.reach_map (hc.trans hc₁))
  obtain ⟨c₂, hc₂, rfl⟩ := s₂.lift_reach hd₂
  refine ⟨c₂, hc₁.trans hc₂, fun d hd q hq => ?_⟩
  have e₁ : P₁.ω q.1 = ψ₁ x :=
    hst₁ _ ((s₁.reach_map hc₂).trans (s₁.reach_map hd)) q.1 (Multiset.mem_map_of_mem _ hq)
  have e₂ : P₂.ω q.2 = ψ₂ x := hst₂ _ (s₂.reach_map hd) q.2 (Multiset.mem_map_of_mem _ hq)
  change f (P₁.ω q.1) (P₂.ω q.2) = f (ψ₁ x) (ψ₂ x)
  rw [e₁, e₂]

end PopProtocol

/-- A predicate on input multisets is **stably computable** if some population protocol with a
finite state set stably computes it. -/
def StablyComputable {X : Type*} (ψ : Multiset X → Bool) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (P : PopProtocol Q X), P.StablyComputes ψ

/-- Stable computability only depends on the values of the predicate. -/
theorem StablyComputable.congr {X : Type*} {ψ ψ' : Multiset X → Bool} (h : StablyComputable ψ)
    (hψ : ∀ x, ψ x = ψ' x) : StablyComputable ψ' := by
  obtain rfl : ψ = ψ' := funext hψ
  exact h

/-- Stably computable predicates are closed under complement. -/
theorem StablyComputable.not {X : Type*} {ψ : Multiset X → Bool} (h : StablyComputable ψ) :
    StablyComputable fun x => !ψ x := by
  obtain ⟨Q, hQ, P, hP⟩ := h
  exact ⟨Q, hQ, P.neg, hP.neg⟩

/-- Stably computable predicates are closed under arbitrary binary Boolean combinations. -/
theorem StablyComputable.comb {X : Type*} {ψ₁ ψ₂ : Multiset X → Bool} (h₁ : StablyComputable ψ₁)
    (h₂ : StablyComputable ψ₂) (f : Bool → Bool → Bool) :
    StablyComputable fun x => f (ψ₁ x) (ψ₂ x) := by
  obtain ⟨Q₁, hQ₁, P₁, hP₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, P₂, hP₂⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, P₁.prod P₂ f, hP₁.prod hP₂ f⟩

/-- Stably computable predicates are closed under conjunction. -/
theorem StablyComputable.and {X : Type*} {ψ₁ ψ₂ : Multiset X → Bool} (h₁ : StablyComputable ψ₁)
    (h₂ : StablyComputable ψ₂) : StablyComputable fun x => ψ₁ x && ψ₂ x := h₁.comb h₂ (· && ·)

/-- Stably computable predicates are closed under disjunction. -/
theorem StablyComputable.or {X : Type*} {ψ₁ ψ₂ : Multiset X → Bool} (h₁ : StablyComputable ψ₁)
    (h₂ : StablyComputable ψ₂) : StablyComputable fun x => ψ₁ x || ψ₂ x := h₁.comb h₂ (· || ·)


/-! ## Section 4: Threshold predicates `∑ a_i x_i ≥ θ` (AADFP 2006) -/

/-- States of the threshold protocol with bound `B : ℕ`: an agent is either **active** carrying a
clamped integer accumulator `v ∈ [-B, B]`, or **passive** carrying a cached Boolean output `b`. -/
inductive ThresholdState (B : ℕ) : Type
  | active (v : ℤ) (hlo : -(B : ℤ) ≤ v) (hhi : v ≤ (B : ℤ))
  | passive (b : Bool)
  deriving DecidableEq

/-- The state space of the threshold protocol is finite (`2B + 3` states). -/
instance thresholdState_finite (B : ℕ) : Finite (ThresholdState B) := by
  let f : ThresholdState B → Option (Set.Icc (-(B : ℤ)) (B : ℤ)) × Bool
    | .active v hlo hhi => (some ⟨v, hlo, hhi⟩, false)
    | .passive b => (none, b)
  refine Finite.of_injective f ?_
  intro x y hxy
  cases x <;> cases y <;> simp [f] at hxy
  · cases hxy; rfl
  · subst hxy; rfl

namespace ThresholdState

/-- Whether a threshold-protocol state is active. -/
def isActive {B : ℕ} : ThresholdState B → Bool
  | .active _ _ _ => true
  | .passive _ => false

/-- The integer value carried by an agent (`0` for passive agents). -/
def val {B : ℕ} : ThresholdState B → ℤ
  | .active v _ _ => v
  | .passive _ => 0

/-- Output map of the threshold protocol with threshold `θ : ℤ`. -/
def output {B : ℕ} (θ : ℤ) : ThresholdState B → Bool
  | .active v _ _ => decide (θ ≤ v)
  | .passive b => b

/-- Helper predicate: active agent with value `≤ k`. -/
def isActiveLe {B : ℕ} (k : ℤ) : ThresholdState B → Bool
  | .active v _ _ => decide (v ≤ k)
  | .passive _ => false

/-- Helper predicate: active agent with value `≥ k`. -/
def isActiveGe {B : ℕ} (k : ℤ) : ThresholdState B → Bool
  | .active v _ _ => decide (k ≤ v)
  | .passive _ => false

/-- Helper predicate: passive agent disagreeing with target Boolean `t`. -/
def isBadPassive {B : ℕ} (t : Bool) : ThresholdState B → Bool
  | .active _ _ _ => false
  | .passive b => decide (b ≠ t)

/-- Joint transition rule of the threshold protocol:
- Two active agents whose sum lies in `[-B, B]` merge into one active agent carrying `v₁ + v₂`
  and one passive agent caching `decide (θ ≤ v₁ + v₂)`.
- Two active agents whose sum exceeds `B` or falls below `-B` split their sum evenly via
  `m = (v₁ + v₂) / 2` and `(v₁ + v₂) - m`, keeping both values inside `[-B, B]` and away from `θ`.
- An active agent updates a passive partner's cached output.
- Two passive agents do not change state. -/
def stepFn (B : ℕ) (θ : ℤ) : ThresholdState B → ThresholdState B → ThresholdState B × ThresholdState B
  | .active v₁ hlo₁ hhi₁, .active v₂ hlo₂ hhi₂ =>
    let s := v₁ + v₂
    if h1 : -(B : ℤ) ≤ s ∧ s ≤ (B : ℤ) then
      (.active s h1.1 h1.2, .passive (decide (θ ≤ s)))
    else
      let m := s / 2
      (.active m (by omega) (by omega), .active (s - m) (by omega) (by omega))
  | .active v hlo hhi, .passive _ => (.active v hlo hhi, .passive (decide (θ ≤ v)))
  | .passive _, .active v hlo hhi => (.passive (decide (θ ≤ v)), .active v hlo hhi)
  | .passive b₁, .passive b₂ => (.passive b₁, .passive b₂)

/-- Every threshold-protocol interaction preserves the sum of active values. -/
theorem stepFn_val_sum (B : ℕ) (θ : ℤ) (p q : ThresholdState B) :
    (stepFn B θ p q).1.val + (stepFn B θ p q).2.val = p.val + q.val := by
  cases p with
  | active v₁ hlo₁ hhi₁ =>
    cases q with
    | active v₂ hlo₂ hhi₂ =>
      simp only [stepFn]
      split_ifs <;> simp [val]
    | passive b₂ => simp [stepFn, val]
  | passive b₁ =>
    cases q with
    | active v₂ hlo₂ hhi₂ => simp [stepFn, val]
    | passive b₂ => simp [stepFn, val]

/-- Every threshold-protocol interaction preserves the existence of an active agent. -/
theorem stepFn_exists_active (B : ℕ) (θ : ℤ) {p q : ThresholdState B}
    (h : p.isActive = true ∨ q.isActive = true) :
    (stepFn B θ p q).1.isActive = true ∨ (stepFn B θ p q).2.isActive = true := by
  cases p with
  | active v₁ hlo₁ hhi₁ =>
    cases q with
    | active v₂ hlo₂ hhi₂ =>
      simp only [stepFn]
      split_ifs <;> simp [isActive]
    | passive b₂ => simp [stepFn, isActive]
  | passive b₁ =>
    cases q with
    | active v₂ hlo₂ hhi₂ => simp [stepFn, isActive]
    | passive b₂ => simp [isActive] at h

end ThresholdState

/-- The **threshold population protocol** for weights `a : X → ℤ`, threshold `θ : ℤ`, and bound
`B : ℕ` satisfying `2 * |θ| + 2 ≤ B` and `∀ x, -B ≤ a x ≤ B`. -/
def thresholdProtocol {X : Type*} (a : X → ℤ) (θ : ℤ) (B : ℕ)
    (ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)) : PopProtocol (ThresholdState B) X where
  δ := ThresholdState.stepFn B θ
  ι x := .active (a x) (ha x).1 (ha x).2
  ω := ThresholdState.output θ

namespace ThresholdProtocol

open ThresholdState

/-- Sum of active accumulator values across a configuration. -/
def activeSum {B : ℕ} (c : Multiset (ThresholdState B)) : ℤ :=
  (c.map ThresholdState.val).sum

/-- Number of active agents in a configuration. -/
def activeCount {B : ℕ} (c : Multiset (ThresholdState B)) : ℕ :=
  Multiset.countP (fun q => q.isActive = true) c

/-- Active count of `p ::ₘ c`. -/
@[simp] theorem activeCount_cons {B : ℕ} (p : ThresholdState B) (c : Multiset (ThresholdState B)) :
    activeCount (p ::ₘ c) = activeCount c + if p.isActive = true then 1 else 0 :=
  Multiset.countP_cons _ p c

/-- Active sum of `p ::ₘ c`. -/
@[simp] theorem activeSum_cons {B : ℕ} (p : ThresholdState B) (c : Multiset (ThresholdState B)) :
    activeSum (p ::ₘ c) = p.val + activeSum c := by
  simp [activeSum]

/-- Active sum of an initial configuration equals the weighted input sum. -/
theorem activeSum_init {X : Type*} (a : X → ℤ) (θ : ℤ) (B : ℕ)
    (ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)) (x : Multiset X) :
    activeSum (x.map (thresholdProtocol a θ B ha).ι) = (x.map a).sum := by
  simp [activeSum, thresholdProtocol, Multiset.map_map, Function.comp_def, val]

/-- Every step of `thresholdProtocol` preserves `activeSum`. -/
theorem step_activeSum {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {c c' : Multiset (ThresholdState B)}
    (h : (thresholdProtocol a θ B ha).Step c c') : activeSum c' = activeSum c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  simp only [activeSum_cons, ← add_assoc]
  rw [show (thresholdProtocol a θ B ha).δ = stepFn B θ from rfl, stepFn_val_sum]

/-- Every step of `thresholdProtocol` preserves non-emptiness of the active subpopulation. -/
theorem step_hasActive {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {c c' : Multiset (ThresholdState B)}
    (h : (thresholdProtocol a θ B ha).Step c c') (hact : ∃ q ∈ c, q.isActive = true) :
    ∃ q ∈ c', q.isActive = true := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  obtain ⟨u, hu, hua⟩ := hact
  simp only [Multiset.mem_cons] at hu
  rcases hu with rfl | rfl | hr
  · rcases stepFn_exists_active B θ (Or.inl hua) with h1 | h2
    · exact ⟨_, Multiset.mem_cons_self _ _, h1⟩
    · exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h2⟩
  · rcases stepFn_exists_active B θ (Or.inr hua) with h1 | h2
    · exact ⟨_, Multiset.mem_cons_self _ _, h1⟩
    · exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h2⟩
  · exact ⟨u, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr), hua⟩

/-- If every active agent has value `≤ 0`, then `activeSum c ≤ 0`. -/
theorem activeSum_le_zero_of_all_le {B : ℕ} {c : Multiset (ThresholdState B)}
    (h : ∀ q ∈ c, q.val ≤ 0) : activeSum c ≤ 0 := by
  induction c using Multiset.induction_on with
  | empty => simp [activeSum]
  | cons a s ih =>
    rw [activeSum_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    omega

/-- If every active agent has value `≥ 0`, then `0 ≤ activeSum c`. -/
theorem zero_le_activeSum_of_all_ge {B : ℕ} {c : Multiset (ThresholdState B)}
    (h : ∀ q ∈ c, 0 ≤ q.val) : 0 ≤ activeSum c := by
  induction c using Multiset.induction_on with
  | empty => simp [activeSum]
  | cons a s ih =>
    rw [activeSum_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    omega

/-- If every active agent has value `= 0` except at most one agent `p`, then `activeSum c = p.val`. -/
theorem activeSum_eq_of_unique_active {B : ℕ} {p : ThresholdState B}
    {r : Multiset (ThresholdState B)} (hr : ∀ q ∈ r, q.isActive = false) :
    activeSum (p ::ₘ r) = p.val := by
  have hsum : activeSum r = 0 := by
    induction r using Multiset.induction_on with
    | empty => simp [activeSum]
    | cons a s ih =>
      rw [activeSum_cons]
      have ha := hr a (Multiset.mem_cons_self a s)
      have hva : a.val = 0 := by cases a <;> simp [isActive, val] at ha ⊢
      rw [hva, zero_add]
      exact ih (fun q hq => hr q (Multiset.mem_cons_of_mem hq))
  rw [activeSum_cons, hsum, add_zero]

/-- If every agent in `r` is passive, then `activeCount r = 0`. -/
theorem activeCount_eq_zero_iff {B : ℕ} {c : Multiset (ThresholdState B)} :
    activeCount c = 0 ↔ ∀ q ∈ c, q.isActive = false := by
  simp only [activeCount, Multiset.countP_eq_zero]
  constructor
  · intro h q hq
    cases hb : q.isActive
    · rfl
    · exact absurd hb (h q hq)
  · intro h q hq htrue
    rw [h q hq] at htrue
    cases htrue

/-- Updating all passive agents against a persistent active agent stabilizes the passive agents
once the active subpopulation satisfies an interaction-closed predicate `GoodAct` guaranteeing
output `t` for every active agent. -/
theorem reach_outputStable_of_goodActive {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {t : Bool}
    (GoodAct : Multiset (ThresholdState B) → Prop)
    (hstep : ∀ c c', GoodAct c → (thresholdProtocol a θ B ha).Step c c' → GoodAct c')
    (hact_out : ∀ c, GoodAct c → ∀ q ∈ c, q.isActive = true → output θ q = t)
    (hhas_act : ∀ c, GoodAct c → ∃ q ∈ c, q.isActive = true) :
    ∀ c, GoodAct c →
      ∃ c', (thresholdProtocol a θ B ha).Reach c c' ∧
        (thresholdProtocol a θ B ha).OutputStable t c' := by
  let P := thresholdProtocol a θ B ha
  let Done : Multiset (ThresholdState B) → Prop :=
    fun c => ∀ q ∈ c, q.isActive = false → output θ q = t
  let μ : Multiset (ThresholdState B) → ℕ :=
    fun c => Multiset.countP (fun q => isBadPassive t q = true) c
  intro c hc
  obtain ⟨c', hr, hgc', hdone⟩ := P.reach_of_measure GoodAct Done μ (by
    intro d hd hnd
    simp only [Done, not_forall] at hnd
    obtain ⟨p, hp, hpa, hpo⟩ := hnd
    obtain ⟨q, hq, hqa⟩ := hhas_act d hd
    have hne : q ≠ p := fun h => by rw [h, hpa] at hqa; cases hqa
    obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne hq hp hne
    cases q with
    | passive _ => simp [isActive] at hqa
    | active v hlo hhi =>
      cases p with
      | active _ _ _ => simp [isActive] at hpa
      | passive b =>
        have hvt : decide (θ ≤ v) = t := hact_out _ hd _ (Multiset.mem_cons_self _ _) rfl
        have hbt : b ≠ t := by simpa [output] using hpo
        have hst : P.Step (.active v hlo hhi ::ₘ .passive b ::ₘ r)
            (.active v hlo hhi ::ₘ .passive (decide (θ ≤ v)) ::ₘ r) :=
          P.step_pair (.active v hlo hhi) (.passive b) r
        refine ⟨_, hst, hstep _ _ hd hst, ?_⟩
        have h1 : μ (.active v hlo hhi ::ₘ .passive (decide (θ ≤ v)) ::ₘ r) = μ r := by
          simp [μ, isBadPassive, hvt]
        have h2 : μ (.active v hlo hhi ::ₘ .passive b ::ₘ r) = μ r + 1 := by
          simp [μ, isBadPassive, hbt]
        omega) c hc
  refine ⟨c', hr, PopProtocol.outputStable_of_invariant
    (Inv := fun d => GoodAct d ∧ Done d) ?_ ?_ ⟨hgc', hdone⟩⟩
  · intro d d' ⟨hgd, hdd⟩ hs
    refine ⟨hstep d d' hgd hs, ?_⟩
    obtain ⟨p, q, r, rfl, rfl⟩ := hs
    intro u hu hua
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr'
    · -- `(δ p q).1` is passive
      cases p with
      | active v₁ hlo₁ hhi₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          change (stepFn B θ _ _).1.isActive = false at hua
          simp only [stepFn] at hua
          split_ifs at hua <;> simp [isActive] at hua
        | passive b₂ => simp [thresholdProtocol, stepFn, isActive] at hua
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          change output θ (.passive (decide (θ ≤ v₂))) = t
          have hv₂ := hact_out _ hgd (.active v₂ hlo₂ hhi₂)
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          simpa [output] using hv₂
        | passive b₂ =>
          exact hdd (.passive b₁) (Multiset.mem_cons_self _ _) rfl
    · -- `(δ p q).2` is passive
      cases p with
      | active v₁ hlo₁ hhi₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          change (stepFn B θ _ _).2.isActive = false at hua
          change output θ (stepFn B θ _ _).2 = t
          simp only [stepFn] at hua ⊢
          split_ifs with h1
          · have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
                (.active (v₁ + v₂) h1.1 h1.2 ::ₘ .passive (decide (θ ≤ v₁ + v₂)) ::ₘ r) := by
              have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
              simpa [P, thresholdProtocol, stepFn, h1] using hsp
            have hact1 := hact_out _ (hstep _ _ hgd hst) (.active (v₁ + v₂) h1.1 h1.2)
              (Multiset.mem_cons_self _ _) rfl
            simpa [output] using hact1
          · simp [h1, isActive] at hua
        | passive b₂ =>
          have hv₁ := hact_out _ hgd (.active v₁ hlo₁ hhi₁) (Multiset.mem_cons_self _ _) rfl
          simpa [thresholdProtocol, stepFn, output] using hv₁
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ => simp [thresholdProtocol, stepFn, isActive] at hua
        | passive b₂ =>
          exact hdd (.passive b₂) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
    · exact hdd u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr')) hua
  · intro d ⟨hgd, hdd⟩ u hu
    cases hua : u.isActive
    · exact hdd u hu hua
    · exact hact_out d hgd u hu hua

/-- **Case 1 (`-B ≤ S ≤ B`):** when the total active sum lies in `[-B, B]`, any nonempty
configuration can merge down to a single active agent carrying `S`, and then stabilize to
`decide (θ ≤ S)`. -/
theorem threshold_reach_mid {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {S : ℤ}
    (hlo : -(B : ℤ) ≤ S) (hhi : S ≤ (B : ℤ)) {c : Multiset (ThresholdState B)}
    (hsum : activeSum c = S) (hact : ∃ q ∈ c, q.isActive = true) :
    ∃ c', (thresholdProtocol a θ B ha).Reach c c' ∧
      (thresholdProtocol a θ B ha).OutputStable (decide (θ ≤ S)) c' := by
  let P := thresholdProtocol a θ B ha
  let Inv : Multiset (ThresholdState B) → Prop :=
    fun d => activeSum d = S ∧ ∃ q ∈ d, q.isActive = true
  let OneAct : Multiset (ThresholdState B) → Prop := fun d => activeCount d = 1
  obtain ⟨c₁, hr₁, hinv₁, hone₁⟩ := P.reach_of_measure Inv OneAct activeCount (by
    intro d ⟨hds, hda⟩ hne1
    have hge1 : 1 ≤ activeCount d := by
      obtain ⟨q, hq, hqa⟩ := hda
      exact Multiset.countP_pos.2 ⟨q, hq, hqa⟩
    have hge2 : 2 ≤ activeCount d := by omega
    -- Either some active agent is ≤ 0 and another is ≥ 0, or all active agents have the same sign.
    by_cases hpair : ∃ p q r, p.isActive = true ∧ q.isActive = true ∧
        d = p ::ₘ q ::ₘ r ∧ -(B : ℤ) ≤ p.val + q.val ∧ p.val + q.val ≤ (B : ℤ)
    · obtain ⟨p, q, r, hp, hq, rfl, h1, h2⟩ := hpair
      cases p with
      | passive _ => simp [isActive] at hp
      | active v₁ hlo₁ hhi₁ =>
        cases q with
        | passive _ => simp [isActive] at hq
        | active v₂ hlo₂ hhi₂ =>
          have h12 : -(B : ℤ) ≤ v₁ + v₂ ∧ v₁ + v₂ ≤ (B : ℤ) := ⟨h1, h2⟩
          have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
              (.active (v₁ + v₂) h12.1 h12.2 ::ₘ .passive (decide (θ ≤ v₁ + v₂)) ::ₘ r) := by
            have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
            simpa [P, thresholdProtocol, stepFn, h12] using hsp
          refine ⟨_, hst, ⟨(step_activeSum hst).trans hds, step_hasActive hst hda⟩, ?_⟩
          simp [activeCount_cons, isActive]
    · -- Contradiction: no pair sums into `[-B, B]` yet `activeCount d ≥ 2` and `S ∈ [-B, B]`.
      exfalso
      push Not at hpair
      obtain ⟨p, q, r, hp, hq, rfl⟩ :=
        PopProtocol.exists_cons_cons_of_two_le_countP (fun u : ThresholdState B => u.isActive = true) hge2
      cases p with
      | passive _ => simp [isActive] at hp
      | active v₁ hlo₁ hhi₁ =>
        cases q with
        | passive _ => simp [isActive] at hq
        | active v₂ hlo₂ hhi₂ =>
          have hsum_pq : ¬(-(B : ℤ) ≤ v₁ + v₂ ∧ v₁ + v₂ ≤ (B : ℤ)) := fun h =>
            (hpair _ _ r rfl rfl rfl h.1).not_ge h.2
          have hsame_sign : (0 < v₁ ∧ 0 < v₂) ∨ (v₁ < 0 ∧ v₂ < 0) := by omega
          rcases hsame_sign with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩
          · -- All active agents in `r` must be `> 0`, so `activeSum ≥ v₁ + v₂ > B`, contradicting `S ≤ B`.
            have hr_ge : ∀ u ∈ r, 0 ≤ u.val := by
              intro u hu
              cases u with
              | passive _ => simp [val]
              | active v₃ hlo₃ hhi₃ =>
                obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hu
                have hno : ¬(-(B : ℤ) ≤ v₁ + v₃ ∧ v₁ + v₃ ≤ (B : ℤ)) := fun h => by
                  have hperm : .active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ
                      .active v₃ hlo₃ hhi₃ ::ₘ r' =
                      .active v₁ hlo₁ hhi₁ ::ₘ .active v₃ hlo₃ hhi₃ ::ₘ
                      .active v₂ hlo₂ hhi₂ ::ₘ r' := by
                    congr 1; exact Multiset.cons_swap _ _ _
                  exact (hpair _ _ _ rfl rfl hperm h.1).not_ge h.2
                simp [val]; omega
            have hr_sum := zero_le_activeSum_of_all_ge hr_ge
            simp only [activeSum_cons, val] at hds
            omega
          · -- All active agents in `r` must be `≤ 0`, so `activeSum ≤ v₁ + v₂ < -B`, contradicting `-B ≤ S`.
            have hr_le : ∀ u ∈ r, u.val ≤ 0 := by
              intro u hu
              cases u with
              | passive _ => simp [val]
              | active v₃ hlo₃ hhi₃ =>
                obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hu
                have hno : ¬(-(B : ℤ) ≤ v₁ + v₃ ∧ v₁ + v₃ ≤ (B : ℤ)) := fun h => by
                  have hperm : .active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ
                      .active v₃ hlo₃ hhi₃ ::ₘ r' =
                      .active v₁ hlo₁ hhi₁ ::ₘ .active v₃ hlo₃ hhi₃ ::ₘ
                      .active v₂ hlo₂ hhi₂ ::ₘ r' := by
                    congr 1; exact Multiset.cons_swap _ _ _
                  exact (hpair _ _ _ rfl rfl hperm h.1).not_ge h.2
                simp [val]; omega
            have hr_sum := activeSum_le_zero_of_all_le hr_le
            simp only [activeSum_cons, val] at hds
            omega) c ⟨hsum, hact⟩
  -- Once `activeCount = 1`, it stays `1` forever and the unique active agent holds `S`.
  have hstep_good : ∀ d d', (Inv d ∧ OneAct d) → P.Step d d' → (Inv d' ∧ OneAct d') := by
    intro d d' ⟨⟨hds, hda⟩, h1⟩ hs
    refine ⟨⟨(step_activeSum hs).trans hds, step_hasActive hs hda⟩, ?_⟩
    obtain ⟨p, q, r, rfl, rfl⟩ := hs
    cases p <;> cases q
    · simp [OneAct, isActive] at h1
    · simpa [P, thresholdProtocol, stepFn, OneAct, activeCount_cons, isActive] using h1
    · simpa [P, thresholdProtocol, stepFn, OneAct, activeCount_cons, isActive] using h1
    · simpa [P, thresholdProtocol, stepFn, OneAct, activeCount_cons, isActive] using h1
  have hact_out : ∀ d, (Inv d ∧ OneAct d) → ∀ q ∈ d, q.isActive = true → output θ q = decide (θ ≤ S) := by
    intro d ⟨⟨hds, _⟩, h1⟩ q hq hqa
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
    have hr0 : activeCount r = 0 := by
      simp [OneAct, hqa] at h1
      omega
    have hval : q.val = S := by
      rw [← hds]
      exact (activeSum_eq_of_unique_active (activeCount_eq_zero_iff.1 hr0)).symm
    cases q with
    | passive _ => simp [isActive] at hqa
    | active v hlo hhi =>
      simp only [val] at hval
      simp [output, hval]
  obtain ⟨c₂, hr₂, hst₂⟩ := reach_outputStable_of_goodActive
    (fun d => Inv d ∧ OneAct d) hstep_good hact_out (fun _ h => h.1.2) c₁ ⟨hinv₁, hone₁⟩
  exact ⟨c₂, hr₁.trans hr₂, hst₂⟩

/-- **Case 2 (`S > B`):** when the total active sum exceeds `B ≥ 2|θ| + 2`, every configuration can
reach one where all active agents hold values `≥ |θ| + 1`, which is interaction-closed and
stabilizes to `true`. -/
theorem threshold_reach_high {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    (hB : 2 * θ.natAbs + 2 ≤ B)
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {S : ℤ} (hhi : (B : ℤ) < S)
    {c : Multiset (ThresholdState B)} (hsum : activeSum c = S) (hact : ∃ q ∈ c, q.isActive = true) :
    ∃ c', (thresholdProtocol a θ B ha).Reach c c' ∧
      (thresholdProtocol a θ B ha).OutputStable true c' := by
  let P := thresholdProtocol a θ B ha
  let k : ℤ := (θ.natAbs : ℤ)
  let Inv : Multiset (ThresholdState B) → Prop :=
    fun d => activeSum d = S ∧ ∃ q ∈ d, q.isActive = true
  let AllHigh : Multiset (ThresholdState B) → Prop :=
    fun d => ∀ q ∈ d, q.isActive = true → k < q.val
  let μ : Multiset (ThresholdState B) → ℕ :=
    fun d => 2 * activeCount d + Multiset.countP (fun q => isActiveLe k q = true) d
  obtain ⟨c₁, hr₁, hinv₁, hhigh₁⟩ := P.reach_of_measure Inv AllHigh μ (by
    intro d ⟨hds, hda⟩ hnot
    simp only [AllHigh, not_forall, not_lt] at hnot
    obtain ⟨p, hp, hpa, hple⟩ := hnot
    cases p with
    | passive _ => simp [isActive] at hpa
    | active v₁ hlo₁ hhi₁ =>
      simp only [val] at hple
      -- Find another active agent `q` to interact with `p`.
      have hex_other : ∃ q r, d = .active v₁ hlo₁ hhi₁ ::ₘ q ::ₘ r ∧ q.isActive = true ∧
          (v₁ ≤ 0 → 0 < q.val) := by
        by_cases hv₁ : v₁ ≤ 0
        · -- Since `activeSum d = S > B > 0`, some agent in `d` has positive value.
          have hpos : ∃ q ∈ d, 0 < q.val := by
            by_contra hno
            push Not at hno
            have := activeSum_le_zero_of_all_le hno
            omega
          obtain ⟨q, hq, hqv⟩ := hpos
          have hne : (.active v₁ hlo₁ hhi₁ : ThresholdState B) ≠ q := fun h => by
            rw [← h] at hqv; simp [val] at hqv; omega
          obtain ⟨r, hr⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne hp hq hne
          have hqa : q.isActive = true := by cases q <;> simp [val, isActive] at hqv ⊢
          exact ⟨q, r, hr, hqa, fun _ => hqv⟩
        · -- `1 ≤ v₁ ≤ k < B < S`, so `p` cannot be the sole active agent.
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
          have ht_act : ∃ q ∈ t, q.isActive = true := by
            by_contra hno
            push Not at hno
            have hall : ∀ u ∈ t, u.isActive = false := fun u hu => by
              cases hb : u.isActive
              · rfl
              · exact absurd hb (hno u hu)
            have h1 := activeSum_eq_of_unique_active (p := .active v₁ hlo₁ hhi₁) hall
            simp only [val] at h1
            omega
          obtain ⟨q, hq, hqa⟩ := ht_act
          obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
          exact ⟨q, r, rfl, hqa, fun h => absurd h hv₁⟩
      obtain ⟨q, r, rfl, hqa, hqpos⟩ := hex_other
      cases q with
      | passive _ => simp [isActive] at hqa
      | active v₂ hlo₂ hhi₂ =>
        by_cases h12 : -(B : ℤ) ≤ v₁ + v₂ ∧ v₁ + v₂ ≤ (B : ℤ)
        · -- Merge: activeCount drops by 1, countP(isActiveLe k) does not increase.
          have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
              (.active (v₁ + v₂) h12.1 h12.2 ::ₘ .passive (decide (θ ≤ v₁ + v₂)) ::ₘ r) := by
            have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
            simpa [P, thresholdProtocol, stepFn, h12] using hsp
          refine ⟨_, hst, ⟨(step_activeSum hst).trans hds, step_hasActive hst hda⟩, ?_⟩
          dsimp only [μ]
          rw [activeCount_cons, activeCount_cons, activeCount_cons, activeCount_cons,
            Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
          simp [isActive, isActiveLe]
          split_ifs <;> omega
        · -- Cannot be `v₁ + v₂ < -B` since either `v₁ ≤ 0 < v₂` (so sum in `[-B, B]`) or `v₁ ≥ 1`.
          have hgtB : (B : ℤ) < v₁ + v₂ := by
            by_cases hv₁ : v₁ ≤ 0
            · have := hqpos hv₁; simp only [val] at this; omega
            · omega
          have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
              (.active ((v₁ + v₂) / 2) (by omega) (by omega) ::ₘ
               .active ((v₁ + v₂) - (v₁ + v₂) / 2) (by omega) (by omega) ::ₘ r) := by
            have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
            simpa [P, thresholdProtocol, stepFn, h12] using hsp
          refine ⟨_, hst, ⟨(step_activeSum hst).trans hds, step_hasActive hst hda⟩, ?_⟩
          have hm1 : ¬ ((v₁ + v₂) / 2 ≤ k) := by omega
          have hm2 : ¬ ((v₁ + v₂) - (v₁ + v₂) / 2 ≤ k) := by omega
          dsimp only [μ]
          rw [activeCount_cons, activeCount_cons, activeCount_cons, activeCount_cons,
            Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
          simp [isActive, isActiveLe]
          split_ifs <;> omega) c ⟨hsum, hact⟩
  -- `AllHigh` is closed under all steps, and every active agent outputs `true`.
  have hstep_good : ∀ d d', (Inv d ∧ AllHigh d) → P.Step d d' → (Inv d' ∧ AllHigh d') := by
    intro d d' ⟨⟨hds, hda⟩, hall⟩ hs
    refine ⟨⟨(step_activeSum hs).trans hds, step_hasActive hs hda⟩, ?_⟩
    obtain ⟨p, q, r, rfl, rfl⟩ := hs
    intro u hu hua
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr'
    · cases p with
      | active v₁ hlo₁ hhi₁ =>
        have hv₁ : k < v₁ := hall _ (Multiset.mem_cons_self _ _) rfl
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : k < v₂ := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          change k < (stepFn B θ _ _).1.val
          simp only [stepFn]
          split_ifs <;> simp only [val] <;> omega
        | passive b₂ => simpa [P, thresholdProtocol, stepFn, val] using hv₁
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
    · cases p with
      | active v₁ hlo₁ hhi₁ =>
        have hv₁ : k < v₁ := hall _ (Multiset.mem_cons_self _ _) rfl
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : k < v₂ := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          change (stepFn B θ _ _).2.isActive = true at hua
          change k < (stepFn B θ _ _).2.val
          simp only [stepFn] at hua ⊢
          split_ifs at hua ⊢
          · simp [isActive] at hua
          · simp only [val]; omega
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : k < v₂ := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          simpa [P, thresholdProtocol, stepFn, val] using hv₂
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
    · exact hall u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr')) hua
  have hact_out : ∀ d, (Inv d ∧ AllHigh d) → ∀ q ∈ d, q.isActive = true → output θ q = true := by
    intro d ⟨_, hall⟩ q hq hqa
    have hlt := hall q hq hqa
    cases q with
    | passive _ => simp [isActive] at hqa
    | active v _ _ =>
      simp only [val] at hlt
      simp only [output, decide_eq_true_eq]
      omega
  obtain ⟨c₂, hr₂, hst₂⟩ := reach_outputStable_of_goodActive
    (fun d => Inv d ∧ AllHigh d) hstep_good hact_out (fun _ h => h.1.2) c₁ ⟨hinv₁, hhigh₁⟩
  exact ⟨c₂, hr₁.trans hr₂, hst₂⟩

/-- **Case 3 (`S < -B`):** symmetric to Case 2; when the total active sum falls below `-B`, every
configuration can reach one where all active agents hold values `≤ -(|θ| + 1)`, which is
interaction-closed and stabilizes to `false`. -/
theorem threshold_reach_low {X : Type*} {a : X → ℤ} {θ : ℤ} {B : ℕ}
    (hB : 2 * θ.natAbs + 2 ≤ B)
    {ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)} {S : ℤ} (hlo : S < -(B : ℤ))
    {c : Multiset (ThresholdState B)} (hsum : activeSum c = S) (hact : ∃ q ∈ c, q.isActive = true) :
    ∃ c', (thresholdProtocol a θ B ha).Reach c c' ∧
      (thresholdProtocol a θ B ha).OutputStable false c' := by
  let P := thresholdProtocol a θ B ha
  let k : ℤ := (θ.natAbs : ℤ)
  let Inv : Multiset (ThresholdState B) → Prop :=
    fun d => activeSum d = S ∧ ∃ q ∈ d, q.isActive = true
  let AllLow : Multiset (ThresholdState B) → Prop :=
    fun d => ∀ q ∈ d, q.isActive = true → q.val < -k
  let μ : Multiset (ThresholdState B) → ℕ :=
    fun d => 2 * activeCount d + Multiset.countP (fun q => isActiveGe (-k) q = true) d
  obtain ⟨c₁, hr₁, hinv₁, hlow₁⟩ := P.reach_of_measure Inv AllLow μ (by
    intro d ⟨hds, hda⟩ hnot
    simp only [AllLow, not_forall, not_lt] at hnot
    obtain ⟨p, hp, hpa, hpge⟩ := hnot
    cases p with
    | passive _ => simp [isActive] at hpa
    | active v₁ hlo₁ hhi₁ =>
      simp only [val] at hpge
      have hex_other : ∃ q r, d = .active v₁ hlo₁ hhi₁ ::ₘ q ::ₘ r ∧ q.isActive = true ∧
          (0 ≤ v₁ → q.val < 0) := by
        by_cases hv₁ : 0 ≤ v₁
        · have hneg : ∃ q ∈ d, q.val < 0 := by
            by_contra hno
            push Not at hno
            have := zero_le_activeSum_of_all_ge hno
            omega
          obtain ⟨q, hq, hqv⟩ := hneg
          have hne : (.active v₁ hlo₁ hhi₁ : ThresholdState B) ≠ q := fun h => by
            rw [← h] at hqv; simp [val] at hqv; omega
          obtain ⟨r, hr⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne hp hq hne
          have hqa : q.isActive = true := by cases q <;> simp [val, isActive] at hqv ⊢
          exact ⟨q, r, hr, hqa, fun _ => hqv⟩
        · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
          have ht_act : ∃ q ∈ t, q.isActive = true := by
            by_contra hno
            push Not at hno
            have hall : ∀ u ∈ t, u.isActive = false := fun u hu => by
              cases hb : u.isActive
              · rfl
              · exact absurd hb (hno u hu)
            have h1 := activeSum_eq_of_unique_active (p := .active v₁ hlo₁ hhi₁) hall
            simp only [val] at h1
            omega
          obtain ⟨q, hq, hqa⟩ := ht_act
          obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
          exact ⟨q, r, rfl, hqa, fun h => absurd h hv₁⟩
      obtain ⟨q, r, rfl, hqa, hqneg⟩ := hex_other
      cases q with
      | passive _ => simp [isActive] at hqa
      | active v₂ hlo₂ hhi₂ =>
        by_cases h12 : -(B : ℤ) ≤ v₁ + v₂ ∧ v₁ + v₂ ≤ (B : ℤ)
        · have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
              (.active (v₁ + v₂) h12.1 h12.2 ::ₘ .passive (decide (θ ≤ v₁ + v₂)) ::ₘ r) := by
            have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
            simpa [P, thresholdProtocol, stepFn, h12] using hsp
          refine ⟨_, hst, ⟨(step_activeSum hst).trans hds, step_hasActive hst hda⟩, ?_⟩
          dsimp only [μ]
          rw [activeCount_cons, activeCount_cons, activeCount_cons, activeCount_cons,
            Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
          simp [isActive, isActiveGe]
          split_ifs <;> omega
        · have hltB : v₁ + v₂ < -(B : ℤ) := by
            by_cases hv₁ : 0 ≤ v₁
            · have := hqneg hv₁; simp only [val] at this; omega
            · omega
          have hst : P.Step (.active v₁ hlo₁ hhi₁ ::ₘ .active v₂ hlo₂ hhi₂ ::ₘ r)
              (.active ((v₁ + v₂) / 2) (by omega) (by omega) ::ₘ
               .active ((v₁ + v₂) - (v₁ + v₂) / 2) (by omega) (by omega) ::ₘ r) := by
            have hsp := P.step_pair (.active v₁ hlo₁ hhi₁) (.active v₂ hlo₂ hhi₂) r
            simpa [P, thresholdProtocol, stepFn, h12] using hsp
          refine ⟨_, hst, ⟨(step_activeSum hst).trans hds, step_hasActive hst hda⟩, ?_⟩
          have hm1 : ¬ (-k ≤ (v₁ + v₂) / 2) := by omega
          have hm2 : ¬ (-k ≤ (v₁ + v₂) - (v₁ + v₂) / 2) := by omega
          dsimp only [μ]
          rw [activeCount_cons, activeCount_cons, activeCount_cons, activeCount_cons,
            Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
          simp [isActive, isActiveGe]
          split_ifs <;> omega) c ⟨hsum, hact⟩
  have hstep_good : ∀ d d', (Inv d ∧ AllLow d) → P.Step d d' → (Inv d' ∧ AllLow d') := by
    intro d d' ⟨⟨hds, hda⟩, hall⟩ hs
    refine ⟨⟨(step_activeSum hs).trans hds, step_hasActive hs hda⟩, ?_⟩
    obtain ⟨p, q, r, rfl, rfl⟩ := hs
    intro u hu hua
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr'
    · cases p with
      | active v₁ hlo₁ hhi₁ =>
        have hv₁ : v₁ < -k := hall _ (Multiset.mem_cons_self _ _) rfl
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : v₂ < -k := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          change (stepFn B θ _ _).1.val < -k
          simp only [stepFn]
          split_ifs <;> simp only [val] <;> omega
        | passive b₂ => simpa [P, thresholdProtocol, stepFn, val] using hv₁
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
    · cases p with
      | active v₁ hlo₁ hhi₁ =>
        have hv₁ : v₁ < -k := hall _ (Multiset.mem_cons_self _ _) rfl
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : v₂ < -k := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          change (stepFn B θ _ _).2.isActive = true at hua
          change (stepFn B θ _ _).2.val < -k
          simp only [stepFn] at hua ⊢
          split_ifs at hua ⊢
          · simp [isActive] at hua
          · simp only [val]; omega
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
      | passive b₁ =>
        cases q with
        | active v₂ hlo₂ hhi₂ =>
          have hv₂ : v₂ < -k := hall _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
          simpa [P, thresholdProtocol, stepFn, val] using hv₂
        | passive b₂ => simp [P, thresholdProtocol, stepFn, isActive] at hua
    · exact hall u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr')) hua
  have hact_out : ∀ d, (Inv d ∧ AllLow d) → ∀ q ∈ d, q.isActive = true → output θ q = false := by
    intro d ⟨_, hall⟩ q hq hqa
    have hlt := hall q hq hqa
    cases q with
    | passive _ => simp [isActive] at hqa
    | active v _ _ =>
      simp only [val] at hlt
      simp only [output, decide_eq_false_iff_not]
      omega
  obtain ⟨c₂, hr₂, hst₂⟩ := reach_outputStable_of_goodActive
    (fun d => Inv d ∧ AllLow d) hstep_good hact_out (fun _ h => h.1.2) c₁ ⟨hinv₁, hlow₁⟩
  exact ⟨c₂, hr₁.trans hr₂, hst₂⟩

end ThresholdProtocol

/-- **AADFP (2006) Threshold Protocol Correctness:** for any bound `B ≥ 2|θ| + 2` bounding all
input weights `|a x| ≤ B`, `thresholdProtocol a θ B ha` stably computes the linear threshold
predicate `∑_{σ ∈ x} a σ ≥ θ`. -/
theorem thresholdProtocol_stablyComputes {X : Type*} (a : X → ℤ) (θ : ℤ) (B : ℕ)
    (hB : 2 * θ.natAbs + 2 ≤ B) (ha : ∀ x, -(B : ℤ) ≤ a x ∧ a x ≤ (B : ℤ)) :
    (thresholdProtocol a θ B ha).StablyComputes (fun x => decide (θ ≤ (x.map a).sum)) := by
  let P := thresholdProtocol a θ B ha
  refine PopProtocol.stablyComputes_of_invariant
    (Inv := fun x c =>
      ThresholdProtocol.activeSum c = (x.map a).sum ∧
        (c = 0 ∨ ∃ q ∈ c, q.isActive = true)) ?_ ?_ ?_
  · intro x
    refine ⟨ThresholdProtocol.activeSum_init a θ B ha x, ?_⟩
    by_cases hx : x = 0
    · left; simp [hx]
    · right
      obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero hx
      exact ⟨P.ι σ, Multiset.mem_map_of_mem _ hσ, rfl⟩
  · intro x c c' ⟨hsum, hact⟩ hs
    refine ⟨(ThresholdProtocol.step_activeSum hs).trans hsum, ?_⟩
    rcases hact with rfl | hact
    · obtain ⟨p, q, r, h0, _⟩ := hs
      exact False.elim (Multiset.cons_ne_zero h0.symm)
    · exact Or.inr (ThresholdProtocol.step_hasActive hs hact)
  · intro x c ⟨hsum, hact⟩
    rcases hact with rfl | hact
    · exact ⟨0, PopProtocol.Reach.refl P 0, PopProtocol.outputStable_zero _⟩
    · set S := (x.map a).sum
      by_cases hhi : (B : ℤ) < S
      · have hdec : decide (θ ≤ S) = true := by
          simp only [decide_eq_true_eq]; omega
        rw [hdec]
        exact ThresholdProtocol.threshold_reach_high hB hhi hsum hact
      · by_cases hlo : S < -(B : ℤ)
        · have hdec : decide (θ ≤ S) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hdec]
          exact ThresholdProtocol.threshold_reach_low hB hlo hsum hact
        · exact ThresholdProtocol.threshold_reach_mid (by omega) (by omega) hsum hact

/-- Every linear threshold predicate on a finite input alphabet `X` is stably computable by a
constant-state population protocol. -/
theorem threshold_stablyComputable {X : Type*} [Fintype X] (a : X → ℤ) (θ : ℤ) :
    StablyComputable (fun x : Multiset X => decide (θ ≤ (x.map a).sum)) := by
  let B : ℕ := max (2 * θ.natAbs + 2) (Finset.univ.sup (fun σ : X => (a σ).natAbs))
  have hB : 2 * θ.natAbs + 2 ≤ B := le_max_left _ _
  have ha : ∀ σ : X, -(B : ℤ) ≤ a σ ∧ a σ ≤ (B : ℤ) := fun σ => by
    have hle : (a σ).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun τ : X => (a τ).natAbs) (Finset.mem_univ σ)) (le_max_right _ _)
    omega
  exact ⟨ThresholdState B, thresholdState_finite B, thresholdProtocol a θ B ha,
    thresholdProtocol_stablyComputes a θ B hB ha⟩

/-! ## Section 5: Modulo predicates `∑ a_i x_i ≡ r (mod m)` (AADFP 2006) -/

/-- States of the modulo-`m` protocol: either an **active** agent holding a residue `v : ZMod m`
or a **passive** agent caching a Boolean output `b`. -/
inductive ModState (m : ℕ) : Type
  | active (v : ZMod m)
  | passive (b : Bool)
  deriving DecidableEq

/-- For `m ≥ 1`, `ModState m` has `m + 2` states and is therefore finite. -/
instance modState_finite (m : ℕ) [NeZero m] : Finite (ModState m) := by
  let f : ModState m → Option (ZMod m) × Bool
    | .active v => (some v, false)
    | .passive b => (none, b)
  refine Finite.of_injective f ?_
  intro x y hxy
  cases x <;> cases y <;> simp [f] at hxy
  · subst hxy; rfl
  · subst hxy; rfl

namespace ModState

/-- Whether a modulo-protocol state is active. -/
def isActive {m : ℕ} : ModState m → Bool
  | .active _ => true
  | .passive _ => false

/-- Residue carried by a modulo-protocol state (`0` for passive agents). -/
def val {m : ℕ} : ModState m → ZMod m
  | .active v => v
  | .passive _ => 0

/-- Output map for a target residue predicate `T : ZMod m → Bool`. -/
def output {m : ℕ} (T : ZMod m → Bool) : ModState m → Bool
  | .active v => T v
  | .passive b => b

/-- Joint transition rule of the modulo-`m` protocol: two active agents add their residues and
one becomes passive; an active agent broadcasts `T v` to any passive partner. -/
def stepFn {m : ℕ} (T : ZMod m → Bool) : ModState m → ModState m → ModState m × ModState m
  | .active v₁, .active v₂ => (.active (v₁ + v₂), .passive (T (v₁ + v₂)))
  | .active v, .passive _ => (.active v, .passive (T v))
  | .passive _, .active v => (.passive (T v), .active v)
  | .passive b₁, .passive b₂ => (.passive b₁, .passive b₂)

/-- Whether an agent is passive with cached output different from `t`. -/
def isBadPassive {m : ℕ} (t : Bool) : ModState m → Bool
  | .active _ => false
  | .passive b => decide (b ≠ t)

end ModState

/-- The **modulo-`m` population protocol** (`m + 2` states) computing `T (∑_{σ ∈ x} a σ)` for
residue weights `a : X → ZMod m` and target predicate `T : ZMod m → Bool`. -/
def modProtocol {X : Type*} {m : ℕ} (a : X → ZMod m) (T : ZMod m → Bool) :
    PopProtocol (ModState m) X where
  δ := ModState.stepFn T
  ι x := .active (a x)
  ω := ModState.output T

/-- **AADFP (2006) Modulo Protocol Correctness:** `modProtocol a T` stably computes
`T (∑_{σ ∈ x} a σ)` for every input multiset `x`. -/
theorem modProtocol_stablyComputes {X : Type*} {m : ℕ} (a : X → ZMod m) (T : ZMod m → Bool) :
    (modProtocol a T).StablyComputes (fun x => T (x.map a).sum) := by
  let P := modProtocol a T
  let activeSum : Multiset (ModState m) → ZMod m := fun c => (c.map ModState.val).sum
  let activeCount : Multiset (ModState m) → ℕ :=
    fun c => Multiset.countP (fun q => q.isActive = true) c
  have hstep_sum : ∀ {c c'}, P.Step c c' → activeSum c' = activeSum c := by
    rintro c c' ⟨p, q, r, rfl, rfl⟩
    cases p <;> cases q <;> simp [P, modProtocol, ModState.stepFn, activeSum, ModState.val, add_assoc]
  have hstep_act : ∀ {c c'}, P.Step c c' → (∃ q ∈ c, q.isActive = true) →
      ∃ q ∈ c', q.isActive = true := by
    rintro c c' ⟨p, q, r, rfl, rfl⟩ ⟨u, hu, hua⟩
    simp only [Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · cases u with
      | passive _ => simp [ModState.isActive] at hua
      | active v₁ =>
        cases q <;> exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩
    · cases u with
      | passive _ => simp [ModState.isActive] at hua
      | active v₂ =>
        cases p
        · exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩
        · exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), rfl⟩
    · exact ⟨u, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr), hua⟩
  refine PopProtocol.stablyComputes_of_invariant
    (Inv := fun x c => activeSum c = (x.map a).sum ∧ (c = 0 ∨ ∃ q ∈ c, q.isActive = true)) ?_ ?_ ?_
  · intro x
    refine ⟨by simp [activeSum, modProtocol, Multiset.map_map, Function.comp_def, ModState.val], ?_⟩
    by_cases hx : x = 0
    · left; simp [hx]
    · right
      obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero hx
      exact ⟨P.ι σ, Multiset.mem_map_of_mem _ hσ, rfl⟩
  · intro x c c' ⟨hsum, hact⟩ hs
    refine ⟨(hstep_sum hs).trans hsum, ?_⟩
    rcases hact with rfl | hact
    · obtain ⟨p, q, r, h0, _⟩ := hs
      exact False.elim (Multiset.cons_ne_zero h0.symm)
    · exact Or.inr (hstep_act hs hact)
  · intro x c ⟨hsum, hact⟩
    rcases hact with rfl | hact
    · exact ⟨0, PopProtocol.Reach.refl P 0, PopProtocol.outputStable_zero _⟩
    · set S := (x.map a).sum
      let Inv₁ : Multiset (ModState m) → Prop :=
        fun d => activeSum d = S ∧ ∃ q ∈ d, q.isActive = true
      -- Phase 1: merge pairs of active agents down to a single active agent.
      obtain ⟨c₁, hr₁, ⟨hsum₁, hact₁⟩, hone₁⟩ := P.reach_of_measure Inv₁
        (fun d => activeCount d = 1) activeCount (by
          intro d ⟨hds, hda⟩ hne1
          have hge1 : 1 ≤ activeCount d := by
            obtain ⟨q, hq, hqa⟩ := hda
            exact Multiset.countP_pos.2 ⟨q, hq, hqa⟩
          have hge2 : 2 ≤ activeCount d := by omega
          obtain ⟨p, q, r, hp, hq, rfl⟩ :=
            PopProtocol.exists_cons_cons_of_two_le_countP (fun u : ModState m => u.isActive = true) hge2
          cases p with
          | passive _ => simp [ModState.isActive] at hp
          | active v₁ =>
            cases q with
            | passive _ => simp [ModState.isActive] at hq
            | active v₂ =>
              have hs := P.step_pair (.active v₁) (.active v₂) r
              refine ⟨_, hs, ⟨(hstep_sum hs).trans hds, hstep_act hs hda⟩, ?_⟩
              change activeCount (.active (v₁ + v₂) ::ₘ .passive (T (v₁ + v₂)) ::ₘ r) <
                activeCount (.active v₁ ::ₘ .active v₂ ::ₘ r)
              dsimp only [activeCount]
              rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
              simp [ModState.isActive]) c ⟨hsum, hact⟩
      -- Helper: with `activeCount d = 1`, the unique active agent holds `S`.
      have huniq : ∀ d, Inv₁ d → activeCount d = 1 →
          ∀ q ∈ d, q.isActive = true → q = .active S := by
        intro d ⟨hds, _⟩ h1 q hq hqa
        obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
        have hr0 : activeCount r = 0 := by
          dsimp only [activeCount] at h1 ⊢
          rw [Multiset.countP_cons] at h1
          simp only [hqa, ↓reduceIte] at h1
          omega
        have hr_sum : activeSum r = 0 := by
          have hall : ∀ u ∈ r, u.isActive = false := fun u hu => by
            cases hb : u.isActive
            · rfl
            · exact absurd hb ((Multiset.countP_eq_zero.1 hr0) u hu)
          suffices ∀ s : Multiset (ModState m), (∀ u ∈ s, u.isActive = false) → activeSum s = 0 from
            this r hall
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp [activeSum]
          | cons u t ih =>
            intro ht
            have hu : u.val = 0 := by
              have h := ht u (Multiset.mem_cons_self u t)
              cases u <;> simp [ModState.isActive, ModState.val] at h ⊢
            simp only [activeSum, Multiset.map_cons, Multiset.sum_cons, hu, zero_add]
            exact ih (fun v hv => ht v (Multiset.mem_cons_of_mem hv))
        cases q with
        | passive _ => simp [ModState.isActive] at hqa
        | active v =>
          have hv : v = S := by
            rw [← hds]
            simp only [activeSum, Multiset.map_cons, Multiset.sum_cons, ModState.val]
            rw [show (r.map ModState.val).sum = 0 from hr_sum, add_zero]
          rw [hv]
      -- Invariant for Phase 2: `Inv₁ d ∧ activeCount d = 1`.
      have hstep_one : ∀ d d', (Inv₁ d ∧ activeCount d = 1) → P.Step d d' →
          (Inv₁ d' ∧ activeCount d' = 1) := by
        intro d d' ⟨⟨hds, hda⟩, h1⟩ hs
        refine ⟨⟨(hstep_sum hs).trans hds, hstep_act hs hda⟩, ?_⟩
        obtain ⟨p, q, r, rfl, rfl⟩ := hs
        dsimp only [activeCount] at h1 ⊢
        rw [Multiset.countP_cons, Multiset.countP_cons] at h1 ⊢
        cases p <;> cases q <;>
          simp [P, modProtocol, ModState.stepFn, ModState.isActive] at h1 ⊢ <;> omega
      -- Phase 2: broadcast `T S` from the unique active agent to all passive agents.
      let Done : Multiset (ModState m) → Prop :=
        fun d => ∀ q ∈ d, q.isActive = false → ModState.output T q = T S
      obtain ⟨c₂, hr₂, hinv₂, hdone₂⟩ := P.reach_of_measure
        (fun d => Inv₁ d ∧ activeCount d = 1) Done
        (fun d => Multiset.countP (fun q => ModState.isBadPassive (T S) q = true) d) (by
          intro d ⟨hdi, hd1⟩ hnd
          simp only [Done, not_forall] at hnd
          obtain ⟨p, hp, hpa, hpo⟩ := hnd
          obtain ⟨q, hq, hqa⟩ := hdi.2
          have hne : q ≠ p := fun h => by rw [h, hpa] at hqa; cases hqa
          obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne hq hp hne
          have hqS : q = .active S := huniq _ hdi hd1 q (Multiset.mem_cons_self _ _) hqa
          subst hqS
          cases p with
          | active _ => simp [ModState.isActive] at hpa
          | passive b =>
            have hbt : b ≠ T S := by simpa [ModState.output] using hpo
            have hs := P.step_pair (.active S) (.passive b) r
            refine ⟨_, hs, hstep_one _ _ ⟨hdi, hd1⟩ hs, ?_⟩
            change Multiset.countP (fun q => ModState.isBadPassive (T S) q = true)
                (.active S ::ₘ .passive (T S) ::ₘ r) <
              Multiset.countP (fun q => ModState.isBadPassive (T S) q = true)
                (.active S ::ₘ .passive b ::ₘ r)
            rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
            simp [ModState.isBadPassive, hbt]) c₁ ⟨⟨hsum₁, hact₁⟩, hone₁⟩
      refine ⟨c₂, hr₁.trans hr₂, PopProtocol.outputStable_of_invariant
        (Inv := fun d => (Inv₁ d ∧ activeCount d = 1) ∧ Done d) ?_ ?_ ⟨hinv₂, hdone₂⟩⟩
      · intro d d' ⟨h1, hdd⟩ hs
        refine ⟨hstep_one d d' h1 hs, ?_⟩
        obtain ⟨p, q, r, rfl, rfl⟩ := hs
        intro u hu hua
        simp only [Multiset.mem_cons] at hu
        rcases hu with rfl | rfl | hr'
        · cases p with
          | active _ =>
            cases q with
            | active _ =>
              have hact2 := h1.2
              dsimp only [activeCount] at hact2
              rw [Multiset.countP_cons, Multiset.countP_cons] at hact2
              simp [ModState.isActive] at hact2
            | passive _ => simp [modProtocol, ModState.stepFn, ModState.isActive] at hua
          | passive b₁ =>
            cases q with
            | active v₂ =>
              have hv₂ : ModState.active v₂ = .active S :=
                huniq _ h1.1 h1.2 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
              cases hv₂
              rfl
            | passive _ => exact hdd (.passive b₁) (Multiset.mem_cons_self _ _) rfl
        · cases p with
          | active v₁ =>
            cases q with
            | active _ =>
              have hact2 := h1.2
              dsimp only [activeCount] at hact2
              rw [Multiset.countP_cons, Multiset.countP_cons] at hact2
              simp [ModState.isActive] at hact2
            | passive _ =>
              have hv₁ : ModState.active v₁ = .active S :=
                huniq _ h1.1 h1.2 _ (Multiset.mem_cons_self _ _) rfl
              cases hv₁
              rfl
          | passive _ =>
            cases q with
            | active _ => simp [modProtocol, ModState.stepFn, ModState.isActive] at hua
            | passive b₂ =>
              exact hdd (.passive b₂) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
        · exact hdd u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr')) hua
      · intro d ⟨⟨hdi, hd1⟩, hdd⟩ u hu
        cases hua : u.isActive
        · exact hdd u hu hua
        · rw [huniq d hdi hd1 u hu hua]
          rfl

/-- Every modulo-`m` linear predicate (`m ≥ 1`) is stably computable by an `(m + 2)`-state
population protocol. -/
theorem mod_stablyComputable {X : Type*} {m : ℕ} [NeZero m] (a : X → ZMod m)
    (T : ZMod m → Bool) : StablyComputable (fun x : Multiset X => T (x.map a).sum) :=
  ⟨ModState m, modState_finite m, modProtocol a T, modProtocol_stablyComputes a T⟩

/-- In particular, congruence predicates `∑ a_i x_i ≡ r [MOD m]` (`m ≥ 1`) are stably computable. -/
theorem modEq_stablyComputable {X : Type*} (m : ℕ) (hm : 0 < m) (a : X → ℕ) (r : ℕ) :
    StablyComputable (fun x : Multiset X => decide ((x.map a).sum % m = r % m)) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine (mod_stablyComputable (m := m) (fun σ => (a σ : ZMod m))
    (fun v => decide (v = (r : ZMod m)))).congr ?_
  intro x
  have hcast : ((x.map a).sum : ZMod m) = (x.map (fun σ => (a σ : ZMod m))).sum := by
    induction x using Multiset.induction_on with
    | empty => simp
    | cons σ s ih => simp [ih]
  rw [← hcast]
  simp only [decide_eq_decide]
  exact ZMod.natCast_eq_natCast_iff' _ _ m

/-! ## Section 6: Forward semilinearity theorem (`AADFP 2006` + `Ginsburg–Spanier 1966`) -/

/-- The Parikh count vector `countVec x : Fin k → ℕ` of an input multiset `x : Multiset (Fin k)`. -/
def countVec {k : ℕ} (x : Multiset (Fin k)) : Fin k → ℕ := fun i => x.count i

/-- Reconstruct a multiset of `Fin k` from its count vector `v : Fin k → ℕ`. -/
def ofCountVec {k : ℕ} (v : Fin k → ℕ) : Multiset (Fin k) :=
  ∑ i : Fin k, Multiset.replicate (v i) i

/-- `countVec` is a left inverse to `ofCountVec`. -/
@[simp] theorem countVec_ofCountVec {k : ℕ} (v : Fin k → ℕ) : countVec (ofCountVec v) = v := by
  ext i
  simp [countVec, ofCountVec, Multiset.count_sum', Multiset.count_replicate]

/-- `ofCountVec` is a left inverse to `countVec`. -/
@[simp] theorem ofCountVec_countVec {k : ℕ} (x : Multiset (Fin k)) :
    ofCountVec (countVec x) = x := by
  ext i
  simp [countVec, ofCountVec, Multiset.count_sum', Multiset.count_replicate]

/-- Any additive homomorphism `u : (Fin k → ℕ) →+ ℕ` applied to `countVec x` equals the multiset
sum of `x` weighted by the basis values `u (Pi.single i 1)`. -/
theorem addMonoidHom_countVec {k : ℕ} (u : (Fin k → ℕ) →+ ℕ) (x : Multiset (Fin k)) :
    u (countVec x) = (x.map (fun i : Fin k => u (Pi.single i 1))).sum := by
  induction x using Multiset.induction_on with
  | empty =>
    have h0 : countVec (0 : Multiset (Fin k)) = 0 := by ext i; simp [countVec]
    simp [h0]
  | cons a s ih =>
    have hadd : countVec (a ::ₘ s) = Pi.single a 1 + countVec s := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [countVec, add_comm]
      · simp [countVec, Pi.single_eq_of_ne hia, Multiset.count_cons_of_ne hia]
    rw [hadd, map_add, ih, Multiset.map_cons, Multiset.sum_cons]

/-- Every atomic Presburger inequality `s ≤ t` defines a stably computable predicate on
`Multiset (Fin k)`. -/
theorem le_atom_stablyComputable {k : ℕ} (s t : GSTerm) :
    StablyComputable (fun x : Multiset (Fin k) =>
      decide (s.eval (gsEnv (countVec x)) ≤ t.eval (gsEnv (countVec x)))) := by
  obtain ⟨c₁, u₁, hs⟩ := GSTerm.exists_affine k s
  obtain ⟨c₂, u₂, ht⟩ := GSTerm.exists_affine k t
  let a : Fin k → ℤ := fun i => (u₂ (Pi.single i 1) : ℤ) - (u₁ (Pi.single i 1) : ℤ)
  let θ : ℤ := (c₁ : ℤ) - (c₂ : ℤ)
  refine (threshold_stablyComputable a θ).congr ?_
  intro x
  have hsum : (x.map a).sum = (u₂ (countVec x) : ℤ) - (u₁ (countVec x) : ℤ) := by
    rw [addMonoidHom_countVec u₁ x, addMonoidHom_countVec u₂ x]
    induction x using Multiset.induction_on with
    | empty => simp
    | cons i r ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, a]
      linarith
  rw [hs (countVec x), ht (countVec x), hsum]
  simp only [decide_eq_decide]
  omega

/-- Every atomic Presburger divisibility constraint `m ∣ t` defines a stably computable predicate
on `Multiset (Fin k)`. -/
theorem dvd_atom_stablyComputable {k : ℕ} (m : ℕ) (t : GSTerm) :
    StablyComputable (fun x : Multiset (Fin k) => decide (m ∣ t.eval (gsEnv (countVec x)))) := by
  obtain ⟨c, u, ht⟩ := GSTerm.exists_affine k t
  by_cases hm : m = 0
  · subst hm
    have h0 := le_atom_stablyComputable (k := k) t (GSTerm.const 0)
    refine h0.congr ?_
    intro x
    simp only [GSTerm.eval, zero_dvd_iff, Nat.le_zero]
  · have : NeZero m := ⟨hm⟩
    let a : Fin k → ZMod m := fun i => (u (Pi.single i 1) : ZMod m)
    let T : ZMod m → Bool := fun v => decide (v + (c : ZMod m) = 0)
    refine (mod_stablyComputable a T).congr ?_
    intro x
    have hsum : (x.map a).sum = (u (countVec x) : ZMod m) := by
      rw [addMonoidHom_countVec u x]
      induction x using Multiset.induction_on with
      | empty => simp
      | cons i r ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, a, ih]
    rw [ht (countVec x)]
    simp only [T, hsum, ← Nat.cast_add, decide_eq_decide]
    exact ZMod.natCast_eq_zero_iff (u (countVec x) + c) m

/-- Every quantifier-free Presburger formula defines a stably computable predicate on
`Multiset (Fin k)`. -/
theorem qf_presburger_stablyComputable {k : ℕ} {φ : GSPresForm} (hφ : φ.IsQF) :
    StablyComputable (fun x : Multiset (Fin k) => φ.evalQF (gsEnv (countVec x))) := by
  induction φ with
  | le s t =>
    refine (le_atom_stablyComputable (k := k) s t).congr ?_
    intro x; rfl
  | dvd m t =>
    refine (dvd_atom_stablyComputable (k := k) m t).congr ?_
    intro x; rfl
  | not ψ ih =>
    exact (ih hφ).not.congr (fun _ => rfl)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    exact ((ih₁ hφ.1).and (ih₂ hφ.2)).congr (fun _ => rfl)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    exact ((ih₁ hφ.1).or (ih₂ hφ.2)).congr (fun _ => rfl)
  | ex _ _ => cases hφ
  | all _ _ => cases hφ

/-- A subset `S ⊆ ℕ^k` is **stably computable by a population protocol** if its indicator
function on input multisets `Multiset (Fin k)` (via `countVec`) is stably computable. -/
def SetStablyComputable {k : ℕ} (S : Set (Fin k → ℕ)) : Prop :=
  ∃ ψ : Multiset (Fin k) → Bool, StablyComputable ψ ∧ ∀ x, ψ x = true ↔ countVec x ∈ S

/-- **Forward Semilinearity Theorem (Angluin–Aspnes–Diamadi–Fischer–Peralta 2006):**
every Presburger-definable subset `S ⊆ ℕ^k` is stably computable by a constant-state population
protocol. -/
theorem presburger_definable_stablyComputable {k : ℕ} {S : Set (Fin k → ℕ)}
    (hS : IsPresburgerDefinable S) : SetStablyComputable S := by
  obtain ⟨⟨φ, hqf, hφ⟩, _⟩ := gs66_presburger_normal_forms hS
  refine ⟨fun x => φ.evalQF (gsEnv (countVec x)), qf_presburger_stablyComputable hqf, ?_⟩
  intro x
  rw [GSPresForm.evalQF_iff hqf (gsEnv (countVec x)), ← hφ (countVec x)]

/-- **Forward Semilinearity Theorem (`IsSemilinear → SetStablyComputable`):**
every semilinear subset of `ℕ^k` is stably computable by a finite-state population protocol. -/
theorem semilinear_stablyComputable {k : ℕ} {S : Set (Fin k → ℕ)} (hS : IsSemilinear S) :
    SetStablyComputable S :=
  presburger_definable_stablyComputable ((gs66_presburger_iff_semilinear S).1 hS)


/-! ## Section 7: 3-state approximate majority vs. 4-state exact majority (`AAE 2008a`) -/

/-- The three states of the Angluin–Aspnes–Eisenstat approximate-majority protocols: opinion `A`,
opinion `B`, and undecided/blank `U`. -/
inductive ApproxMaj3State : Type
  | A
  | B
  | U
  deriving DecidableEq

/-- Explicit `Fintype` instance for `ApproxMaj3State` (cardinality `3`). -/
instance : Fintype ApproxMaj3State where
  elems := {.A, .B, .U}
  complete x := by cases x <;> simp

/-- **Symmetric 3-state cancel-and-convert approximate majority (`approxMaj3Sym`):** opposing
opinions both become undecided (`(A, B) ↦ (U, U)` and `(B, A) ↦ (U, U)`), while any opinion
recruits an undecided partner (`(A, U)/(U, A) ↦ (A, A)`, `(B, U)/(U, B) ↦ (B, B)`). -/
def approxMaj3Sym : PopProtocol ApproxMaj3State Bool where
  δ
    | .A, .B => (.U, .U)
    | .B, .A => (.U, .U)
    | .A, .U => (.A, .A)
    | .U, .A => (.A, .A)
    | .B, .U => (.B, .B)
    | .U, .B => (.B, .B)
    | p, q => (p, q)
  ι b := if b then .A else .B
  ω
    | .A => true
    | .B => false
    | .U => false

/-- **One-way 3-state approximate majority (`approxMaj3OneWay`, `AAE 2008a`):** the initiator
retains its state while an opposing responder becomes blank and a blank responder adopts the
initiator's opinion: `(A, B) ↦ (A, U)`, `(B, A) ↦ (B, U)`, `(A, U) ↦ (A, A)`, `(B, U) ↦ (B, B)`. -/
def approxMaj3OneWay : PopProtocol ApproxMaj3State Bool where
  δ
    | .A, .B => (.A, .U)
    | .B, .A => (.B, .U)
    | .A, .U => (.A, .A)
    | .B, .U => (.B, .B)
    | p, q => (p, q)
  ι b := if b then .A else .B
  ω
    | .A => true
    | .B => false
    | .U => false

/-- The majority predicate on `Multiset Bool`: `true` iff `#true > #false`. -/
def exactMajorityPred (x : Multiset Bool) : Bool :=
  decide (x.count false < x.count true)

/-- Helper configuration with `a` copies of `A`, `b` copies of `B`, and `u` copies of `U`. -/
def mk3 (a b u : ℕ) : Multiset ApproxMaj3State :=
  Multiset.replicate a .A + Multiset.replicate b .B + Multiset.replicate u .U

/-- All-`B` consensus is absorbing and output-stable with output `false` under `approxMaj3Sym`. -/
theorem approxMaj3Sym_allB_stable (n : ℕ) :
    approxMaj3Sym.OutputStable false (Multiset.replicate n .B) := by
  refine PopProtocol.outputStable_of_invariant
    (Inv := fun c => ∀ q ∈ c, q = .B) ?_ ?_ (fun q hq => Multiset.eq_of_mem_replicate hq)
  · rintro c c' hc ⟨p, q, r, rfl, rfl⟩
    have hp : p = .B := hc p (Multiset.mem_cons_self _ _)
    have hq : q = .B := hc q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    subst hp; subst hq
    intro u hu
    simp only [approxMaj3Sym, Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · rfl
    · rfl
    · exact hc u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  · intro c hc q hq
    rw [hc q hq]; rfl

/-- All-`B` consensus is absorbing and output-stable with output `false` under `approxMaj3OneWay`. -/
theorem approxMaj3OneWay_allB_stable (n : ℕ) :
    approxMaj3OneWay.OutputStable false (Multiset.replicate n .B) := by
  refine PopProtocol.outputStable_of_invariant
    (Inv := fun c => ∀ q ∈ c, q = .B) ?_ ?_ (fun q hq => Multiset.eq_of_mem_replicate hq)
  · rintro c c' hc ⟨p, q, r, rfl, rfl⟩
    have hp : p = .B := hc p (Multiset.mem_cons_self _ _)
    have hq : q = .B := hc q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    subst hp; subst hq
    intro u hu
    simp only [approxMaj3OneWay, Multiset.mem_cons] at hu
    rcases hu with rfl | rfl | hr
    · rfl
    · rfl
    · exact hc u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  · intro c hc q hq
    rw [hc q hq]; rfl

/-- Single cancellation step in `approxMaj3Sym`: `(a+1, b+1, u) ⟶ (a, b, u+2)`. -/
theorem approxMaj3Sym_step_cancel (a b u : ℕ) :
    approxMaj3Sym.Step (mk3 (a + 1) (b + 1) u) (mk3 a b (u + 2)) := by
  refine ⟨.A, .B, mk3 a b u, ?_, ?_⟩
  · ext q; cases q <;> simp [mk3]
  · ext q; cases q <;> simp [mk3, approxMaj3Sym]

/-- Single `B`-recruitment step in `approxMaj3Sym`: `(a, b+1, u+1) ⟶ (a, b+2, u)`. -/
theorem approxMaj3Sym_step_recB (a b u : ℕ) :
    approxMaj3Sym.Step (mk3 a (b + 1) (u + 1)) (mk3 a (b + 2) u) := by
  refine ⟨.B, .U, mk3 a b u, ?_, ?_⟩
  · ext q; cases q <;> simp [mk3]
  · ext q; cases q <;> simp [mk3, approxMaj3Sym]

/-- From `(3A, 2B)`, `approxMaj3Sym` reaches all-`B` consensus `(0A, 5B)` in 9 interactions. -/
theorem approxMaj3Sym_reaches_wrong_32 :
    approxMaj3Sym.Reach (mk3 3 2 0) (Multiset.replicate 5 .B) := by
  have h1 := (approxMaj3Sym_step_cancel 2 1 0).reach
  have h2 := (approxMaj3Sym_step_recB 2 0 1).reach
  have h3 := (approxMaj3Sym_step_cancel 1 1 1).reach
  have h4 := (approxMaj3Sym_step_recB 1 0 2).reach
  have h5 := (approxMaj3Sym_step_cancel 0 1 2).reach
  have h6 := (approxMaj3Sym_step_recB 0 0 3).reach
  have h7 := (approxMaj3Sym_step_recB 0 1 2).reach
  have h8 := (approxMaj3Sym_step_recB 0 2 1).reach
  have h9 := (approxMaj3Sym_step_recB 0 3 0).reach
  have hfin : mk3 0 5 0 = Multiset.replicate 5 .B := by simp [mk3]
  rw [← hfin]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))

/-- Single `B`-blanking step in `approxMaj3OneWay`: `(a+1, b+1, u) ⟶ (a, b+1, u+1)`. -/
theorem approxMaj3OneWay_step_blankA (a b u : ℕ) :
    approxMaj3OneWay.Step (mk3 (a + 1) (b + 1) u) (mk3 a (b + 1) (u + 1)) := by
  refine ⟨.B, .A, mk3 a b u, ?_, ?_⟩
  · ext q; cases q <;> simp [mk3]
  · ext q; cases q <;> simp [mk3, approxMaj3OneWay]

/-- Single `B`-recruitment step in `approxMaj3OneWay`: `(a, b+1, u+1) ⟶ (a, b+2, u)`. -/
theorem approxMaj3OneWay_step_recB (a b u : ℕ) :
    approxMaj3OneWay.Step (mk3 a (b + 1) (u + 1)) (mk3 a (b + 2) u) := by
  refine ⟨.B, .U, mk3 a b u, ?_, ?_⟩
  · ext q; cases q <;> simp [mk3]
  · ext q; cases q <;> simp [mk3, approxMaj3OneWay]

/-- From `(3A, 2B)`, `approxMaj3OneWay` reaches all-`B` consensus `(0A, 5B)` in 6 interactions. -/
theorem approxMaj3OneWay_reaches_wrong_32 :
    approxMaj3OneWay.Reach (mk3 3 2 0) (Multiset.replicate 5 .B) := by
  have h1 := (approxMaj3OneWay_step_blankA 2 1 0).reach
  have h2 := (approxMaj3OneWay_step_blankA 1 1 1).reach
  have h3 := (approxMaj3OneWay_step_blankA 0 1 2).reach
  have h4 := (approxMaj3OneWay_step_recB 0 1 2).reach
  have h5 := (approxMaj3OneWay_step_recB 0 2 1).reach
  have h6 := (approxMaj3OneWay_step_recB 0 3 0).reach
  have hfin : mk3 0 5 0 = Multiset.replicate 5 .B := by simp [mk3]
  rw [← hfin]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Input multiset consisting of `3` copies of `true` (`A`) and `2` copies of `false` (`B`). -/
def input32 : Multiset Bool :=
  Multiset.replicate 3 true + Multiset.replicate 2 false

/-- `approxMaj3Sym` does NOT stably compute exact majority (witnessed on `(3A, 2B)`). -/
theorem approxMaj3Sym_not_stablyComputes_exactMajority :
    ¬ approxMaj3Sym.StablyComputes exactMajorityPred := by
  intro hcomp
  have hinit : input32.map approxMaj3Sym.ι = mk3 3 2 0 := by
    simp [input32, mk3, approxMaj3Sym]
  have hpred : exactMajorityPred input32 = true := by
    simp [exactMajorityPred, input32]
  obtain ⟨c', hr, hstab⟩ := hcomp input32 (Multiset.replicate 5 .B)
    (hinit ▸ approxMaj3Sym_reaches_wrong_32)
  have hcard : Multiset.card c' = 5 := by
    simpa using hr.card_eq
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (s := c') (fun h => by rw [h, Multiset.card_zero] at hcard; omega)
  have htrue : approxMaj3Sym.ω q = true := by
    rw [← hpred]; exact hstab.output q hq
  have hfalse : approxMaj3Sym.ω q = false := approxMaj3Sym_allB_stable 5 c' hr q hq
  rw [htrue] at hfalse
  cases hfalse

/-- `approxMaj3OneWay` does NOT stably compute exact majority (witnessed on `(3A, 2B)`). -/
theorem approxMaj3OneWay_not_stablyComputes_exactMajority :
    ¬ approxMaj3OneWay.StablyComputes exactMajorityPred := by
  intro hcomp
  have hinit : input32.map approxMaj3OneWay.ι = mk3 3 2 0 := by
    simp [input32, mk3, approxMaj3OneWay]
  have hpred : exactMajorityPred input32 = true := by
    simp [exactMajorityPred, input32]
  obtain ⟨c', hr, hstab⟩ := hcomp input32 (Multiset.replicate 5 .B)
    (hinit ▸ approxMaj3OneWay_reaches_wrong_32)
  have hcard : Multiset.card c' = 5 := by
    simpa using hr.card_eq
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (s := c') (fun h => by rw [h, Multiset.card_zero] at hcard; omega)
  have htrue : approxMaj3OneWay.ω q = true := by
    rw [← hpred]; exact hstab.output q hq
  have hfalse : approxMaj3OneWay.ω q = false := approxMaj3OneWay_allB_stable 5 c' hr q hq
  rw [htrue] at hfalse
  cases hfalse

/-! ### Exact rational Markov absorption probabilities on `(3A, 2B)` -/

/-- **Maximum principle / uniqueness of harmonic functions on finite absorbing Markov chains:**
if a finite transition kernel `K : S → S → ℚ` is row-stochastic and every state can reach the
absorbing boundary `Bdr` along positive-probability steps, then any two functions `h₁, h₂ : S → ℚ`
agreeing on `Bdr` and harmonic outside `Bdr` are identical everywhere. -/
theorem harmonic_unique {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℚ) (Bdr : S → Prop)
    (hnonneg : ∀ s t, 0 ≤ K s t)
    (hsum1 : ∀ s, ∑ t : S, K s t = 1)
    (hreach : ∀ s, ∃ b, Bdr b ∧ Relation.ReflTransGen (fun u v => ¬ Bdr u ∧ 0 < K u v) s b)
    {h₁ h₂ : S → ℚ}
    (hbdr : ∀ s, Bdr s → h₁ s = h₂ s)
    (hharm₁ : ∀ s, ¬ Bdr s → h₁ s = ∑ t : S, K s t * h₁ t)
    (hharm₂ : ∀ s, ¬ Bdr s → h₂ s = ∑ t : S, K s t * h₂ t) :
    ∀ s, h₁ s = h₂ s := by
  let d : S → ℚ := fun s => h₁ s - h₂ s
  have hd_bdr : ∀ s, Bdr s → d s = 0 := fun s hs => sub_eq_zero.2 (hbdr s hs)
  have hd_harm : ∀ s, ¬ Bdr s → d s = ∑ t : S, K s t * d t := fun s hs => by
    simp only [d, hharm₁ s hs, hharm₂ s hs, ← Finset.sum_sub_distrib, mul_sub]
  intro s₀
  by_contra hne
  have hd0 : d s₀ ≠ 0 := sub_ne_zero.2 hne
  have hne_univ : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ (fun s => |d s|) hne_univ
  set M : ℚ := |d smax|
  have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.2 hd0) (hsmax s₀ (Finset.mem_univ s₀))
  have hprop : ∀ u v, ¬ Bdr u → 0 < K u v → |d u| = M → |d v| = M := by
    intro u v hu huv hdu
    have hle_all : ∀ t : S, |d t| ≤ M := fun t => hsmax t (Finset.mem_univ t)
    have hsum_le : ∑ t : S, K u t * |d t| ≤ M := by
      calc ∑ t : S, K u t * |d t|
          ≤ ∑ t : S, K u t * M :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hle_all t) (hnonneg u t)
        _ = (∑ t : S, K u t) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hsum1 u, one_mul]
    have hM_le : M ≤ ∑ t : S, K u t * |d t| := by
      calc M = |d u| := hdu.symm
        _ = |∑ t : S, K u t * d t| := by rw [hd_harm u hu]
        _ ≤ ∑ t : S, |K u t * d t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : S, K u t * |d t| := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (hnonneg u t)]
    have heq : ∑ t : S, K u t * (M - |d t|) = 0 := by
      have : ∑ t : S, K u t * (M - |d t|) =
          (∑ t : S, K u t * M) - ∑ t : S, K u t * |d t| := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => mul_sub _ _ _
      rw [this, ← Finset.sum_mul, hsum1 u, one_mul]
      linarith
    have hterm_zero : K u v * (M - |d v|) = 0 := by
      have hnn : ∀ t ∈ (Finset.univ : Finset S), 0 ≤ K u t * (M - |d t|) := fun t _ =>
        mul_nonneg (hnonneg u t) (sub_nonneg.2 (hle_all t))
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 heq v (Finset.mem_univ v)
    rcases mul_eq_zero.1 hterm_zero with hk0 | hsub0
    · linarith
    · linarith
  obtain ⟨b, hb, hpath⟩ := hreach smax
  have hdb : |d b| = M := by
    clear hb
    induction hpath with
    | refl => rfl
    | tail _ hstep ih => exact hprop _ _ hstep.1 hstep.2 ih
  rw [hd_bdr b hb, abs_zero] at hdb
  linarith

/-- State counts `(a, b)` with `a + b ≤ 5` (representing `a` agents in `A`, `b` in `B`, and
`5 - a - b` in `U`) for the `n = 5` uniform-scheduler Markov chain. -/
abbrev State5 := { p : Fin 6 × Fin 6 // p.1.val + p.2.val ≤ 5 }

/-- Construct a `State5` from natural coordinates `a, b` with `a + b ≤ 5`. -/
def mkS5 (a b : ℕ) (h : a + b ≤ 5 := by omega) : State5 :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h⟩

/-- Helper: target state of cancellation `(a-1, b-1)` (or `s` if `a = 0` or `b = 0`). -/
def s5Cancel (s : State5) : State5 :=
  mkS5 (s.1.1.val - 1) (s.1.2.val - 1) (by have := s.2; omega)

/-- Helper: target state of `A`-recruitment `(a+1, b)` when `a + b < 5` (else `s`). -/
def s5RecA (s : State5) : State5 :=
  if h : s.1.1.val + s.1.2.val < 5 then mkS5 (s.1.1.val + 1) s.1.2.val (by omega) else s

/-- Helper: target state of `B`-recruitment `(a, b+1)` when `a + b < 5` (else `s`). -/
def s5RecB (s : State5) : State5 :=
  if h : s.1.1.val + s.1.2.val < 5 then mkS5 s.1.1.val (s.1.2.val + 1) (by omega) else s

/-- Helper: target state of blanking one `A` `(a-1, b)`. -/
def s5BlankA (s : State5) : State5 :=
  mkS5 (s.1.1.val - 1) s.1.2.val (by have := s.2; omega)

/-- Helper: target state of blanking one `B` `(a, b-1)`. -/
def s5BlankB (s : State5) : State5 :=
  mkS5 s.1.1.val (s.1.2.val - 1) (by have := s.2; omega)

/-- Uniform-scheduler single-interaction transition probability `K₅(s, t)` for `approxMaj3Sym` on
`n = 5` agents (`5 * 4 = 20` equiprobable ordered pairs of distinct agents), written directly as
a convex combination of its four possible post-step states. -/
def symKernel5 (s t : State5) : ℚ :=
  let a := s.1.1.val
  let b := s.1.2.val
  let u := 5 - a - b
  (if t = s5Cancel s then (2 * a * b : ℚ) / 20 else 0) +
  (if t = s5RecA s then (2 * a * u : ℚ) / 20 else 0) +
  (if t = s5RecB s then (2 * b * u : ℚ) / 20 else 0) +
  (if t = s then ((20 - 2 * a * b - 2 * a * u - 2 * b * u : ℕ) : ℚ) / 20 else 0)

/-- Absorbing states of `approxMaj3Sym` on `n = 5`: all-`A` `(5, 0)`, all-`B` `(0, 5)`, and
all-`U` `(0, 0)`. -/
def symAbsorbing5 (s : State5) : Prop :=
  (s.1.1.val = 5 ∧ s.1.2.val = 0) ∨ (s.1.1.val = 0 ∧ s.1.2.val = 5) ∨
    (s.1.1.val = 0 ∧ s.1.2.val = 0)

/-- Exact rational wrong-absorption probability `P(absorb at all-B | s)` for `approxMaj3Sym` on
`n = 5`; in particular `symWrongProb5 (3, 2) = 19 / 156`. -/
def symWrongProb5 (s : State5) : ℚ :=
  match s.1.1.val, s.1.2.val with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 1 => 38 / 91
  | 1, 2 => 133 / 156
  | 1, 3 => 1069 / 1092
  | 1, 4 => 1
  | 2, 1 => 19 / 156
  | 2, 2 => 19 / 42
  | 2, 3 => 133 / 156
  | 3, 1 => 19 / 1092
  | 3, 2 => 19 / 156
  | _, _ => 0

/-- Every entry of `symKernel5` is nonnegative. -/
theorem symKernel5_nonneg (s t : State5) : 0 ≤ symKernel5 s t := by
  dsimp only [symKernel5]
  apply add_nonneg (add_nonneg (add_nonneg _ _) _) _ <;> (split_ifs <;> positivity)

/-- Total non-self transition count in `symKernel5` is at most `20`. -/
private theorem sym_active_pairs_le_20 (a b : ℕ) (hab : a + b ≤ 5) :
    2 * a * b + 2 * a * (5 - a - b) + 2 * b * (5 - a - b) ≤ 20 := by
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> omega

/-- `symKernel5` is row-stochastic: every row sums to `1`. -/
theorem symKernel5_row_sum (s : State5) : ∑ t : State5, symKernel5 s t = 1 := by
  unfold symKernel5
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hle := sym_active_pairs_le_20 s.1.1.val s.1.2.val s.2
  have hcast : ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
      2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) =
      20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val : ℕ) -
      2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val : ℕ) := by
    have h1 : 20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) +
        (2 * s.1.1.val * s.1.2.val + 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) +
          2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val)) = 20 := by omega
    have hq : ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) +
        ((2 * s.1.1.val * s.1.2.val + 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) +
          2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) = 20 := by
      exact_mod_cast h1
    push_cast at hq
    linarith
  rw [hcast]
  ring

/-- Explicit 4-term expansion of `∑ t, symKernel5 s t * f t`. -/
theorem symKernel5_expect (s : State5) (f : State5 → ℚ) :
    ∑ t : State5, symKernel5 s t * f t =
      (2 * s.1.1.val * s.1.2.val : ℚ) / 20 * f (s5Cancel s) +
      (2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val : ℕ) : ℚ) / 20 * f (s5RecA s) +
      (2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val : ℕ) : ℚ) / 20 * f (s5RecB s) +
      ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 * f s := by
  unfold symKernel5
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- `symWrongProb5` is harmonic at every non-absorbing state of `symKernel5`. -/
theorem symWrongProb5_harmonic (s : State5) (hs : ¬ symAbsorbing5 s) :
    symWrongProb5 s = ∑ t : State5, symKernel5 s t * symWrongProb5 t := by
  rw [symKernel5_expect]
  rcases s with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
  dsimp only at hab
  interval_cases a <;> interval_cases b <;>
    first
    | omega
    | (exact absurd (Or.inl ⟨rfl, rfl⟩) hs)
    | (exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs)
    | (exact absurd (Or.inr (Or.inr ⟨rfl, rfl⟩)) hs)
    | (simp [symWrongProb5, s5Cancel, s5RecA, s5RecB, mkS5]; done)
    | (simp [symWrongProb5, s5Cancel, s5RecA, s5RecB, mkS5]; norm_num)

/-- Positivity of `symKernel5` on a cancellation step when `a ≥ 1` and `b ≥ 1`. -/
private theorem symKernel5_cancel_pos (s : State5) (ha : 1 ≤ s.1.1.val) (hb : 1 ≤ s.1.2.val) :
    0 < symKernel5 s (s5Cancel s) := by
  dsimp only [symKernel5]
  have h1 : 0 < (2 * (s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 := by
    have hap : (0 : ℚ) < s.1.1.val := by exact_mod_cast (by omega : 0 < s.1.1.val)
    have hbp : (0 : ℚ) < s.1.2.val := by exact_mod_cast (by omega : 0 < s.1.2.val)
    positivity
  have h2 : 0 ≤ if s5Cancel s = s5RecA s then
      (2 * (s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h3 : 0 ≤ if s5Cancel s = s5RecB s then
      (2 * (s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h4 : 0 ≤ if s5Cancel s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Positivity of `symKernel5` on an `A`-recruitment step when `a ≥ 1` and `a + b < 5`. -/
private theorem symKernel5_recA_pos (s : State5) (ha : 1 ≤ s.1.1.val)
    (hu : s.1.1.val + s.1.2.val < 5) : 0 < symKernel5 s (s5RecA s) := by
  dsimp only [symKernel5]
  have h2 : 0 < (2 * (s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 := by
    have hap : (0 : ℚ) < s.1.1.val := by exact_mod_cast (by omega : 0 < s.1.1.val)
    have hup : (0 : ℚ) < (5 - s.1.1.val - s.1.2.val : ℕ) := by
      exact_mod_cast (by omega : 0 < 5 - s.1.1.val - s.1.2.val)
    positivity
  have h1 : 0 ≤ if s5RecA s = s5Cancel s then
      (2 * (s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h3 : 0 ≤ if s5RecA s = s5RecB s then
      (2 * (s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h4 : 0 ≤ if s5RecA s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Positivity of `symKernel5` on a `B`-recruitment step when `b ≥ 1` and `a + b < 5`. -/
private theorem symKernel5_recB_pos (s : State5) (hb : 1 ≤ s.1.2.val)
    (hu : s.1.1.val + s.1.2.val < 5) : 0 < symKernel5 s (s5RecB s) := by
  dsimp only [symKernel5]
  have h3 : 0 < (2 * (s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 := by
    have hbp : (0 : ℚ) < s.1.2.val := by exact_mod_cast (by omega : 0 < s.1.2.val)
    have hup : (0 : ℚ) < (5 - s.1.1.val - s.1.2.val : ℕ) := by
      exact_mod_cast (by omega : 0 < 5 - s.1.1.val - s.1.2.val)
    positivity
  have h1 : 0 ≤ if s5RecB s = s5Cancel s then
      (2 * (s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h2 : 0 ≤ if s5RecB s = s5RecA s then
      (2 * (s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h4 : 0 ≤ if s5RecB s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - 2 * s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        2 * s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Every state of `symKernel5` has a positive-probability path to an absorbing state. -/
theorem symKernel5_reaches_absorbing (s : State5) :
    ∃ b, symAbsorbing5 b ∧
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < symKernel5 u v) s b := by
  -- Helper 1: `(0, k)` with `1 ≤ k ≤ 5` reaches `(0, 5)` by `B`-recruitment.
  have hrecB : ∀ d k (hk : 1 ≤ k ∧ k ≤ 5) (hd : 5 - k = d),
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < symKernel5 u v)
        (mkS5 0 k (by omega)) (mkS5 0 5) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk5 : k = 5 := by omega
      subst hk5; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro k hk hd
      have hnot : ¬ symAbsorbing5 (mkS5 0 k (by omega)) := by simp only [symAbsorbing5, mkS5]; omega
      have hpos := symKernel5_recB_pos (mkS5 0 k (by omega)) (by simp [mkS5]; omega)
        (by simp [mkS5]; omega)
      have hnxt : s5RecB (mkS5 0 k (by omega)) = mkS5 0 (k + 1) (by omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [s5RecB, mkS5, show k < 5 by omega]
      rw [hnxt] at hpos
      exact Relation.ReflTransGen.head ⟨hnot, hpos⟩ (ih (k + 1) (by omega) (by omega))
  -- Helper 2: `(k, 0)` with `1 ≤ k ≤ 5` reaches `(5, 0)` by `A`-recruitment.
  have hrecA : ∀ d k (hk : 1 ≤ k ∧ k ≤ 5) (hd : 5 - k = d),
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < symKernel5 u v)
        (mkS5 k 0 (by omega)) (mkS5 5 0) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk5 : k = 5 := by omega
      subst hk5; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro k hk hd
      have hnot : ¬ symAbsorbing5 (mkS5 k 0 (by omega)) := by simp only [symAbsorbing5, mkS5]; omega
      have hpos := symKernel5_recA_pos (mkS5 k 0 (by omega)) (by simp [mkS5]; omega)
        (by simp [mkS5]; omega)
      have hnxt : s5RecA (mkS5 k 0 (by omega)) = mkS5 (k + 1) 0 (by omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [s5RecA, mkS5, show k < 5 by omega]
      rw [hnxt] at hpos
      exact Relation.ReflTransGen.head ⟨hnot, hpos⟩ (ih (k + 1) (by omega) (by omega))
  suffices ∀ m (s : State5), s.1.1.val = m →
      ∃ b, symAbsorbing5 b ∧
        Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < symKernel5 u v) s b from
    this s.1.1.val s rfl
  intro m
  induction m with
  | zero =>
    intro s hm
    by_cases hb0 : s.1.2.val = 0
    · exact ⟨s, Or.inr (Or.inr ⟨hm, hb0⟩), Relation.ReflTransGen.refl⟩
    · have hEq : s = mkS5 0 s.1.2.val (by have := s.2; omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, hm]
      rw [hEq]
      exact ⟨mkS5 0 5, Or.inr (Or.inl ⟨rfl, rfl⟩), hrecB _ _ ⟨by omega, by have := s.2; omega⟩ rfl⟩
  | succ m ih =>
    intro s hm
    by_cases hb0 : s.1.2.val = 0
    · have hEq : s = mkS5 (m + 1) 0 (by have := s.2; omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, hm, hb0]
      rw [hEq]
      exact ⟨mkS5 5 0, Or.inl ⟨rfl, rfl⟩, hrecA _ _ ⟨by omega, by have := s.2; omega⟩ rfl⟩
    · have hnot : ¬ symAbsorbing5 s := by simp only [symAbsorbing5, hm, hb0]; omega
      have hpos := symKernel5_cancel_pos s (by omega) (by omega)
      obtain ⟨b₀, hb₀, hpath⟩ := ih (s5Cancel s) (by simp [s5Cancel, mkS5, hm])
      exact ⟨b₀, hb₀, Relation.ReflTransGen.head ⟨hnot, hpos⟩ hpath⟩

/-- **Exact `19/156` wrong-absorption witness on `(3A, 2B)` (`approxMaj3Sym`):**
any harmonic absorption-probability function `h : State5 → ℚ` for the uniform-scheduler Markov
chain of `approxMaj3Sym` with boundary values `h(0, 5) = 1`, `h(5, 0) = 0`, `h(0, 0) = 0`
satisfies `h(3, 2) = 19 / 156`. -/
theorem approxMaj3Sym_wrong_absorption_32_eq (h : State5 → ℚ)
    (hbdr_B : h (mkS5 0 5) = 1) (hbdr_A : h (mkS5 5 0) = 0) (hbdr_U : h (mkS5 0 0) = 0)
    (hharm : ∀ s, ¬ symAbsorbing5 s → h s = ∑ t : State5, symKernel5 s t * h t) :
    h (mkS5 3 2) = 19 / 156 := by
  have heq := harmonic_unique symKernel5 symAbsorbing5 symKernel5_nonneg symKernel5_row_sum
    symKernel5_reaches_absorbing (h₁ := h) (h₂ := symWrongProb5) (by
      intro s hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : s = mkS5 5 0 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_A]; norm_num [symWrongProb5, mkS5]
      · have : s = mkS5 0 5 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_B]; norm_num [symWrongProb5, mkS5]
      · have : s = mkS5 0 0 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_U]; norm_num [symWrongProb5, mkS5]) hharm symWrongProb5_harmonic (mkS5 3 2)
  rw [heq]; norm_num [symWrongProb5, mkS5]

/-- Uniform-scheduler transition kernel `K₅` for the one-way `AAE 2008a` 3-state protocol on
`n = 5` agents. -/
def oneWayKernel5 (s t : State5) : ℚ :=
  let a := s.1.1.val
  let b := s.1.2.val
  let u := 5 - a - b
  (if t = s5BlankA s then (a * b : ℚ) / 20 else 0) +
  (if t = s5BlankB s then (a * b : ℚ) / 20 else 0) +
  (if t = s5RecA s then (a * u : ℚ) / 20 else 0) +
  (if t = s5RecB s then (b * u : ℚ) / 20 else 0) +
  (if t = s then ((20 - 2 * a * b - a * u - b * u : ℕ) : ℚ) / 20 else 0)

/-- Exact rational wrong-absorption probability `P(absorb at all-B | s)` for the one-way `AAE 2008a`
3-state protocol on `n = 5`; in particular `oneWayWrongProb5 (3, 2) = 5 / 16`. -/
def oneWayWrongProb5 (s : State5) : ℚ :=
  match s.1.1.val, s.1.2.val with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 1 => 1 / 2
  | 1, 2 => 3 / 4
  | 1, 3 => 7 / 8
  | 1, 4 => 15 / 16
  | 2, 1 => 1 / 4
  | 2, 2 => 1 / 2
  | 2, 3 => 11 / 16
  | 3, 1 => 1 / 8
  | 3, 2 => 5 / 16
  | 4, 1 => 1 / 16
  | _, _ => 0

/-- Every entry of `oneWayKernel5` is nonnegative. -/
theorem oneWayKernel5_nonneg (s t : State5) : 0 ≤ oneWayKernel5 s t := by
  dsimp only [oneWayKernel5]
  apply add_nonneg (add_nonneg (add_nonneg (add_nonneg _ _) _) _) _ <;> (split_ifs <;> positivity)

/-- Total non-self transition count in `oneWayKernel5` is at most `20`. -/
private theorem oneWay_active_pairs_le_20 (a b : ℕ) (hab : a + b ≤ 5) :
    2 * a * b + a * (5 - a - b) + b * (5 - a - b) ≤ 20 := by
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> omega

/-- `oneWayKernel5` is row-stochastic. -/
theorem oneWayKernel5_row_sum (s : State5) : ∑ t : State5, oneWayKernel5 s t = 1 := by
  unfold oneWayKernel5
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hle := oneWay_active_pairs_le_20 s.1.1.val s.1.2.val s.2
  have hcast : ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
      s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) =
      20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val : ℕ) -
      s.1.2.val * (5 - s.1.1.val - s.1.2.val : ℕ) := by
    have h1 : 20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) +
        (2 * s.1.1.val * s.1.2.val + s.1.1.val * (5 - s.1.1.val - s.1.2.val) +
          s.1.2.val * (5 - s.1.1.val - s.1.2.val)) = 20 := by omega
    have hq : ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) +
        ((2 * s.1.1.val * s.1.2.val + s.1.1.val * (5 - s.1.1.val - s.1.2.val) +
          s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) = 20 := by
      exact_mod_cast h1
    push_cast at hq
    linarith
  rw [hcast]
  ring

/-- Explicit 5-term expansion of `∑ t, oneWayKernel5 s t * f t`. -/
theorem oneWayKernel5_expect (s : State5) (f : State5 → ℚ) :
    ∑ t : State5, oneWayKernel5 s t * f t =
      (s.1.1.val * s.1.2.val : ℚ) / 20 * f (s5BlankA s) +
      (s.1.1.val * s.1.2.val : ℚ) / 20 * f (s5BlankB s) +
      (s.1.1.val * (5 - s.1.1.val - s.1.2.val : ℕ) : ℚ) / 20 * f (s5RecA s) +
      (s.1.2.val * (5 - s.1.1.val - s.1.2.val : ℕ) : ℚ) / 20 * f (s5RecB s) +
      ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 * f s := by
  unfold oneWayKernel5
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- `oneWayWrongProb5` is harmonic at every non-absorbing state of `oneWayKernel5`. -/
theorem oneWayWrongProb5_harmonic (s : State5) (hs : ¬ symAbsorbing5 s) :
    oneWayWrongProb5 s = ∑ t : State5, oneWayKernel5 s t * oneWayWrongProb5 t := by
  rw [oneWayKernel5_expect]
  rcases s with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
  dsimp only at hab
  interval_cases a <;> interval_cases b <;>
    first
    | omega
    | (exact absurd (Or.inl ⟨rfl, rfl⟩) hs)
    | (exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs)
    | (exact absurd (Or.inr (Or.inr ⟨rfl, rfl⟩)) hs)
    | (simp [oneWayWrongProb5, s5BlankA, s5BlankB, s5RecA, s5RecB, mkS5]; done)
    | (simp [oneWayWrongProb5, s5BlankA, s5BlankB, s5RecA, s5RecB, mkS5]; norm_num)

/-- Positivity of `oneWayKernel5` on blanking an `A` when `a ≥ 1` and `b ≥ 1`. -/
private theorem oneWayKernel5_blankA_pos (s : State5) (ha : 1 ≤ s.1.1.val) (hb : 1 ≤ s.1.2.val) :
    0 < oneWayKernel5 s (s5BlankA s) := by
  dsimp only [oneWayKernel5]
  have h1 : 0 < ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 := by
    have hap : (0 : ℚ) < s.1.1.val := by exact_mod_cast (by omega : 0 < s.1.1.val)
    have hbp : (0 : ℚ) < s.1.2.val := by exact_mod_cast (by omega : 0 < s.1.2.val)
    positivity
  have h2 : 0 ≤ if s5BlankA s = s5BlankB s then
      ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h3 : 0 ≤ if s5BlankA s = s5RecA s then
      ((s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h4 : 0 ≤ if s5BlankA s = s5RecB s then
      ((s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h5 : 0 ≤ if s5BlankA s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Positivity of `oneWayKernel5` on `A`-recruitment when `a ≥ 1` and `a + b < 5`. -/
private theorem oneWayKernel5_recA_pos (s : State5) (ha : 1 ≤ s.1.1.val)
    (hu : s.1.1.val + s.1.2.val < 5) : 0 < oneWayKernel5 s (s5RecA s) := by
  dsimp only [oneWayKernel5]
  have h3 : 0 < ((s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 := by
    have hap : (0 : ℚ) < s.1.1.val := by exact_mod_cast (by omega : 0 < s.1.1.val)
    have hup : (0 : ℚ) < (5 - s.1.1.val - s.1.2.val : ℕ) := by
      exact_mod_cast (by omega : 0 < 5 - s.1.1.val - s.1.2.val)
    positivity
  have h1 : 0 ≤ if s5RecA s = s5BlankA s then
      ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h2 : 0 ≤ if s5RecA s = s5BlankB s then
      ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h4 : 0 ≤ if s5RecA s = s5RecB s then
      ((s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h5 : 0 ≤ if s5RecA s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Positivity of `oneWayKernel5` on `B`-recruitment when `b ≥ 1` and `a + b < 5`. -/
private theorem oneWayKernel5_recB_pos (s : State5) (hb : 1 ≤ s.1.2.val)
    (hu : s.1.1.val + s.1.2.val < 5) : 0 < oneWayKernel5 s (s5RecB s) := by
  dsimp only [oneWayKernel5]
  have h4 : 0 < ((s.1.2.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 := by
    have hbp : (0 : ℚ) < s.1.2.val := by exact_mod_cast (by omega : 0 < s.1.2.val)
    have hup : (0 : ℚ) < (5 - s.1.1.val - s.1.2.val : ℕ) := by
      exact_mod_cast (by omega : 0 < 5 - s.1.1.val - s.1.2.val)
    positivity
  have h1 : 0 ≤ if s5RecB s = s5BlankA s then
      ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h2 : 0 ≤ if s5RecB s = s5BlankB s then
      ((s.1.1.val : ℚ) * (s.1.2.val : ℚ)) / 20 else 0 := by split_ifs <;> positivity
  have h3 : 0 ≤ if s5RecB s = s5RecA s then
      ((s.1.1.val : ℚ) * ((5 - s.1.1.val - s.1.2.val : ℕ) : ℚ)) / 20 else 0 := by
    split_ifs <;> positivity
  have h5 : 0 ≤ if s5RecB s = s then
      ((20 - 2 * s.1.1.val * s.1.2.val - s.1.1.val * (5 - s.1.1.val - s.1.2.val) -
        s.1.2.val * (5 - s.1.1.val - s.1.2.val) : ℕ) : ℚ) / 20 else 0 := by
    split_ifs <;> positivity
  simp only [↓reduceIte]
  linarith

/-- Every state of `oneWayKernel5` has a positive-probability path to an absorbing state. -/
theorem oneWayKernel5_reaches_absorbing (s : State5) :
    ∃ b, symAbsorbing5 b ∧
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < oneWayKernel5 u v) s b := by
  have hrecB : ∀ d k (hk : 1 ≤ k ∧ k ≤ 5) (hd : 5 - k = d),
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < oneWayKernel5 u v)
        (mkS5 0 k (by omega)) (mkS5 0 5) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk5 : k = 5 := by omega
      subst hk5; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro k hk hd
      have hnot : ¬ symAbsorbing5 (mkS5 0 k (by omega)) := by simp only [symAbsorbing5, mkS5]; omega
      have hpos := oneWayKernel5_recB_pos (mkS5 0 k (by omega)) (by simp [mkS5]; omega)
        (by simp [mkS5]; omega)
      have hnxt : s5RecB (mkS5 0 k (by omega)) = mkS5 0 (k + 1) (by omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [s5RecB, mkS5, show k < 5 by omega]
      rw [hnxt] at hpos
      exact Relation.ReflTransGen.head ⟨hnot, hpos⟩ (ih (k + 1) (by omega) (by omega))
  have hrecA : ∀ d k (hk : 1 ≤ k ∧ k ≤ 5) (hd : 5 - k = d),
      Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < oneWayKernel5 u v)
        (mkS5 k 0 (by omega)) (mkS5 5 0) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk5 : k = 5 := by omega
      subst hk5; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro k hk hd
      have hnot : ¬ symAbsorbing5 (mkS5 k 0 (by omega)) := by simp only [symAbsorbing5, mkS5]; omega
      have hpos := oneWayKernel5_recA_pos (mkS5 k 0 (by omega)) (by simp [mkS5]; omega)
        (by simp [mkS5]; omega)
      have hnxt : s5RecA (mkS5 k 0 (by omega)) = mkS5 (k + 1) 0 (by omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [s5RecA, mkS5, show k < 5 by omega]
      rw [hnxt] at hpos
      exact Relation.ReflTransGen.head ⟨hnot, hpos⟩ (ih (k + 1) (by omega) (by omega))
  suffices ∀ m (s : State5), s.1.1.val = m →
      ∃ b, symAbsorbing5 b ∧
        Relation.ReflTransGen (fun u v => ¬ symAbsorbing5 u ∧ 0 < oneWayKernel5 u v) s b from
    this s.1.1.val s rfl
  intro m
  induction m with
  | zero =>
    intro s hm
    by_cases hb0 : s.1.2.val = 0
    · exact ⟨s, Or.inr (Or.inr ⟨hm, hb0⟩), Relation.ReflTransGen.refl⟩
    · have hEq : s = mkS5 0 s.1.2.val (by have := s.2; omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, hm]
      rw [hEq]
      exact ⟨mkS5 0 5, Or.inr (Or.inl ⟨rfl, rfl⟩), hrecB _ _ ⟨by omega, by have := s.2; omega⟩ rfl⟩
  | succ m ih =>
    intro s hm
    by_cases hb0 : s.1.2.val = 0
    · have hEq : s = mkS5 (m + 1) 0 (by have := s.2; omega) := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, hm, hb0]
      rw [hEq]
      exact ⟨mkS5 5 0, Or.inl ⟨rfl, rfl⟩, hrecA _ _ ⟨by omega, by have := s.2; omega⟩ rfl⟩
    · have hnot : ¬ symAbsorbing5 s := by simp only [symAbsorbing5, hm, hb0]; omega
      have hpos := oneWayKernel5_blankA_pos s (by omega) (by omega)
      obtain ⟨b₀, hb₀, hpath⟩ := ih (s5BlankA s) (by simp [s5BlankA, mkS5, hm])
      exact ⟨b₀, hb₀, Relation.ReflTransGen.head ⟨hnot, hpos⟩ hpath⟩

/-- **Exact `5/16` wrong-absorption witness on `(3A, 2B)` (`approxMaj3OneWay`, `AAE 2008a`):**
any harmonic absorption-probability function `h : State5 → ℚ` for the uniform-scheduler Markov
chain of `approxMaj3OneWay` with boundary values `h(0, 5) = 1`, `h(5, 0) = 0`, `h(0, 0) = 0`
satisfies `h(3, 2) = 5 / 16`. -/
theorem approxMaj3OneWay_wrong_absorption_32_eq (h : State5 → ℚ)
    (hbdr_B : h (mkS5 0 5) = 1) (hbdr_A : h (mkS5 5 0) = 0) (hbdr_U : h (mkS5 0 0) = 0)
    (hharm : ∀ s, ¬ symAbsorbing5 s → h s = ∑ t : State5, oneWayKernel5 s t * h t) :
    h (mkS5 3 2) = 5 / 16 := by
  have heq := harmonic_unique oneWayKernel5 symAbsorbing5 oneWayKernel5_nonneg oneWayKernel5_row_sum
    oneWayKernel5_reaches_absorbing (h₁ := h) (h₂ := oneWayWrongProb5) (by
      intro s hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : s = mkS5 5 0 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_A]; norm_num [oneWayWrongProb5, mkS5]
      · have : s = mkS5 0 5 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_B]; norm_num [oneWayWrongProb5, mkS5]
      · have : s = mkS5 0 0 := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkS5, h1, h2]
        rw [this, hbdr_U]; norm_num [oneWayWrongProb5, mkS5]) hharm oneWayWrongProb5_harmonic
    (mkS5 3 2)
  rw [heq]; norm_num [oneWayWrongProb5, mkS5]

/-! ## Section 8: 4-state exact majority protocol & `65/65` `decide` stabilization witnesses -/

/-- The four states of the exact-majority protocol: strong `A`, strong `B`, weak `a`, weak `b`. -/
inductive Maj4State : Type
  | A
  | B
  | a
  | b
  deriving DecidableEq

/-- Explicit `Fintype` instance for `Maj4State` (cardinality `4`). -/
instance : Fintype Maj4State where
  elems := {.A, .B, .a, .b}
  complete x := by cases x <;> simp

/-- The 4-state state space has cardinality `4`. -/
theorem card_maj4State : Fintype.card Maj4State = 4 := rfl

/-- The **4-state exact-majority population protocol** (`maj4Protocol`):
- Strong opinions cancel into weak `b` (`(A, B) | (B, A) ↦ (b, b)`), breaking exact ties `#A = #B`
  deterministically toward `false`.
- Strong `A` recruits weak `b` to weak `a`; strong `B` recruits weak `a` to weak `b`.
- Weak tie-breaking (`(a, b) | (b, a) ↦ (b, b)`) clears any leftover weak `a` once all strong
  agents have cancelled. -/
def maj4Protocol : PopProtocol Maj4State Bool where
  δ
    | .A, .B => (.b, .b)
    | .B, .A => (.b, .b)
    | .A, .b => (.A, .a)
    | .b, .A => (.a, .A)
    | .B, .a => (.B, .b)
    | .a, .B => (.b, .B)
    | .a, .b => (.b, .b)
    | .b, .a => (.b, .b)
    | p, q => (p, q)
  ι b := if b then .A else .B
  ω
    | .A => true
    | .a => true
    | .B => false
    | .b => false

/-- Signed strong-opinion balance `#A - #B` of a 4-state configuration. -/
def maj4Balance (c : Multiset Maj4State) : ℤ :=
  (c.count .A : ℤ) - (c.count .B : ℤ)

/-- Every step of `maj4Protocol` preserves the signed strong-opinion balance `#A - #B`. -/
theorem maj4Protocol_step_balance {c c' : Multiset Maj4State} (h : maj4Protocol.Step c c') :
    maj4Balance c' = maj4Balance c := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  cases p <;> cases q <;> simp [maj4Protocol, maj4Balance]

/-- Every step of `maj4Protocol` preserves the non-all-`a` invariant (`#A + #B + #b > 0`). -/
theorem maj4Protocol_step_nonAllWeakA {c c' : Multiset Maj4State} (h : maj4Protocol.Step c c')
    (hn : 0 < c.count .A + c.count .B + c.count .b) :
    0 < c'.count .A + c'.count .B + c'.count .b := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  cases p <;> cases q <;> (simp [maj4Protocol] at hn ⊢; try omega)

/-- **4-State Exact Majority Theorem (`maj4Protocol_stablyComputes`):**
the 4-state protocol `maj4Protocol` stably computes exact strict majority `#true > #false` on
every finite population (all `n ≥ 0`). -/
theorem maj4Protocol_stablyComputes : maj4Protocol.StablyComputes exactMajorityPred := by
  let Inv : Multiset Bool → Multiset Maj4State → Prop := fun x c =>
    maj4Balance c = (x.count true : ℤ) - (x.count false : ℤ) ∧
      (c = 0 ∨ 0 < c.count .A + c.count .B + c.count .b)
  refine PopProtocol.stablyComputes_of_invariant Inv ?_ ?_ ?_
  · intro x
    have hA : (x.map maj4Protocol.ι).count .A = x.count true := by
      induction x using Multiset.induction_on with
      | empty => simp
      | cons v s ih =>
        cases v
        · rw [Multiset.map_cons, Multiset.count_cons_of_ne (by decide : Maj4State.A ≠ maj4Protocol.ι false),
            Multiset.count_cons_of_ne (by decide : true ≠ false), ih]
        · simp only [Multiset.map_cons, show maj4Protocol.ι true = .A from rfl,
            Multiset.count_cons_self, ih]
    have hB : (x.map maj4Protocol.ι).count .B = x.count false := by
      clear hA
      induction x using Multiset.induction_on with
      | empty => simp
      | cons v s ih =>
        cases v
        · simp only [Multiset.map_cons, show maj4Protocol.ι false = .B from rfl,
            Multiset.count_cons_self, ih]
        · rw [Multiset.map_cons, Multiset.count_cons_of_ne (by decide : Maj4State.B ≠ maj4Protocol.ι true),
            Multiset.count_cons_of_ne (by decide : false ≠ true), ih]
    refine ⟨by simp [maj4Balance, hA, hB], ?_⟩
    by_cases hx : x = 0
    · left; simp [hx]
    · right
      obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hx
      cases v
      · have : 0 < x.count false := Multiset.count_pos.2 hv
        omega
      · have : 0 < x.count true := Multiset.count_pos.2 hv
        omega
  · intro x c c' ⟨hbal, hnon⟩ hs
    refine ⟨(maj4Protocol_step_balance hs).trans hbal, ?_⟩
    rcases hnon with rfl | hpos
    · obtain ⟨p, q, r, h0, _⟩ := hs
      exact False.elim (Multiset.cons_ne_zero h0.symm)
    · exact Or.inr (maj4Protocol_step_nonAllWeakA hs hpos)
  · intro x c ⟨hbal, hnon⟩
    rcases hnon with rfl | hpos
    · exact ⟨0, PopProtocol.Reach.refl maj4Protocol 0, PopProtocol.outputStable_zero _⟩
    · set Δ : ℤ := (x.count true : ℤ) - (x.count false : ℤ)
      by_cases hgt : 0 < Δ
      · have hpred : exactMajorityPred x = true := by
          simp only [exactMajorityPred, decide_eq_true_eq]; omega
        rw [hpred]
        obtain ⟨c₁, hr₁, ⟨hbal₁, _⟩, hB0⟩ := maj4Protocol.reach_of_measure
          (fun d => maj4Balance d = Δ ∧ 0 < d.count .A + d.count .B + d.count .b)
          (fun d => d.count .B = 0) (fun d => d.count .B) (by
            intro d ⟨hb, hn⟩ hne
            have hBp : 0 < d.count .B := Nat.pos_of_ne_zero hne
            have hAp : 0 < d.count .A := by simp only [maj4Balance] at hb; omega
            obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne
              (Multiset.count_pos.1 hAp) (Multiset.count_pos.1 hBp) (by decide)
            have hs := maj4Protocol.step_pair .A .B r
            refine ⟨_, hs, ⟨(maj4Protocol_step_balance hs).trans hb,
              maj4Protocol_step_nonAllWeakA hs hn⟩, ?_⟩
            simp [maj4Protocol]) c ⟨hbal, hpos⟩
        obtain ⟨c₂, hr₂, ⟨hbal₂, hB0₂⟩, hb0⟩ := maj4Protocol.reach_of_measure
          (fun d => maj4Balance d = Δ ∧ d.count .B = 0)
          (fun d => d.count .b = 0) (fun d => d.count .b) (by
            intro d ⟨hb, hB0'⟩ hne
            have hbp : 0 < d.count .b := Nat.pos_of_ne_zero hne
            have hAp : 0 < d.count .A := by simp only [maj4Balance] at hb; omega
            obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne
              (Multiset.count_pos.1 hAp) (Multiset.count_pos.1 hbp) (by decide)
            have hs := maj4Protocol.step_pair .A .b r
            refine ⟨_, hs, ⟨(maj4Protocol_step_balance hs).trans hb, ?_⟩, ?_⟩
            · simp [maj4Protocol] at hB0' ⊢; exact hB0'
            · simp [maj4Protocol]) c₁ ⟨hbal₁, hB0⟩
        refine ⟨c₂, hr₁.trans hr₂, PopProtocol.outputStable_of_invariant
          (Inv := fun d => d.count .B = 0 ∧ d.count .b = 0) ?_ ?_ ⟨hB0₂, hb0⟩⟩
        · rintro d d' ⟨hB', hb'⟩ ⟨p, q, r, rfl, rfl⟩
          have hpB : p ≠ .B := fun h => by subst h; simp at hB'
          have hpb : p ≠ .b := fun h => by subst h; simp at hb'
          have hqB : q ≠ .B := fun h => by subst h; simp at hB'
          have hqb : q ≠ .b := fun h => by subst h; simp at hb'
          cases p <;> cases q <;>
            first | exact absurd rfl hpB | exact absurd rfl hpb
                  | exact absurd rfl hqB | exact absurd rfl hqb
                  | simpa [maj4Protocol] using And.intro hB' hb'
        · intro d ⟨hB', hb'⟩ u hu
          cases u
          · rfl
          · exact absurd (Multiset.count_pos.2 hu) (by omega)
          · rfl
          · exact absurd (Multiset.count_pos.2 hu) (by omega)
      · have hpred : exactMajorityPred x = false := by
          simp only [exactMajorityPred, decide_eq_false_iff_not]; omega
        rw [hpred]
        obtain ⟨c₁, hr₁, ⟨hbal₁, hpos₁⟩, hA0⟩ := maj4Protocol.reach_of_measure
          (fun d => maj4Balance d = Δ ∧ 0 < d.count .A + d.count .B + d.count .b)
          (fun d => d.count .A = 0) (fun d => d.count .A) (by
            intro d ⟨hb, hn⟩ hne
            have hAp : 0 < d.count .A := Nat.pos_of_ne_zero hne
            have hBp : 0 < d.count .B := by simp only [maj4Balance] at hb; omega
            obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne
              (Multiset.count_pos.1 hAp) (Multiset.count_pos.1 hBp) (by decide)
            have hs := maj4Protocol.step_pair .A .B r
            refine ⟨_, hs, ⟨(maj4Protocol_step_balance hs).trans hb,
              maj4Protocol_step_nonAllWeakA hs hn⟩, ?_⟩
            simp [maj4Protocol]) c ⟨hbal, hpos⟩
        obtain ⟨c₂, hr₂, ⟨hA0₂, _⟩, ha0⟩ := maj4Protocol.reach_of_measure
          (fun d => d.count .A = 0 ∧ 0 < d.count .B + d.count .b)
          (fun d => d.count .a = 0) (fun d => d.count .a) (by
            intro d ⟨hA', hBb⟩ hne
            have hap : 0 < d.count .a := Nat.pos_of_ne_zero hne
            by_cases hBp : 0 < d.count .B
            · obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne
                (Multiset.count_pos.1 hBp) (Multiset.count_pos.1 hap) (by decide)
              have hs := maj4Protocol.step_pair .B .a r
              refine ⟨_, hs, ⟨?_, ?_⟩, ?_⟩
              · simp [maj4Protocol] at hA' ⊢; exact hA'
              · simp [maj4Protocol] at hBb ⊢
              · simp [maj4Protocol]
            · have hbp : 0 < d.count .b := by omega
              obtain ⟨r, rfl⟩ := PopProtocol.exists_cons_cons_of_mem_of_ne
                (Multiset.count_pos.1 hbp) (Multiset.count_pos.1 hap) (by decide)
              have hs := maj4Protocol.step_pair .b .a r
              refine ⟨_, hs, ⟨?_, ?_⟩, ?_⟩
              · simp [maj4Protocol] at hA' ⊢; exact hA'
              · simp [maj4Protocol] at hBb ⊢
              · simp [maj4Protocol]) c₁ ⟨hA0, by omega⟩
        refine ⟨c₂, hr₁.trans hr₂, PopProtocol.outputStable_of_invariant
          (Inv := fun d => d.count .A = 0 ∧ d.count .a = 0) ?_ ?_ ⟨hA0₂, ha0⟩⟩
        · rintro d d' ⟨hA', ha'⟩ ⟨p, q, r, rfl, rfl⟩
          have hpA : p ≠ .A := fun h => by subst h; simp at hA'
          have hpa : p ≠ .a := fun h => by subst h; simp at ha'
          have hqA : q ≠ .A := fun h => by subst h; simp at hA'
          have hqa : q ≠ .a := fun h => by subst h; simp at ha'
          cases p <;> cases q <;>
            first | exact absurd rfl hpA | exact absurd rfl hpa
                  | exact absurd rfl hqA | exact absurd rfl hqa
                  | simpa [maj4Protocol] using And.intro hA' ha'
        · intro d ⟨hA', ha'⟩ u hu
          cases u
          · exact absurd (Multiset.count_pos.2 hu) (by omega)
          · rfl
          · exact absurd (Multiset.count_pos.2 hu) (by omega)
          · rfl

/-! ### Executable deterministic 4-state stabilization witnesses (`65/65` for `1 ≤ n ≤ 10`) -/

/-- Count-tuple representation `(nA, nB, na, nb)` of a 4-state configuration. -/
abbrev Maj4Counts := ℕ × ℕ × ℕ × ℕ

/-- Multiset corresponding to a count tuple `(nA, nB, na, nb)`. -/
def mkMaj4 (s : Maj4Counts) : Multiset Maj4State :=
  Multiset.replicate s.1 .A + Multiset.replicate s.2.1 .B +
    Multiset.replicate s.2.2.1 .a + Multiset.replicate s.2.2.2 .b

/-- One deterministic stabilizing interaction of `maj4Protocol` on count tuples:
cancel `(A, B)`, else let `A` recruit `b`, else let `B` recruit `a`, else let `b` convert `a`. -/
def maj4DetStep (s : Maj4Counts) : Maj4Counts :=
  let (nA, nB, na, nb) := s
  if 0 < nA ∧ 0 < nB then (nA - 1, nB - 1, na, nb + 2)
  else if 0 < nA ∧ 0 < nb then (nA, nB, na + 1, nb - 1)
  else if 0 < nB ∧ 0 < na then (nA, nB, na - 1, nb + 1)
  else if 0 < nb ∧ 0 < na then (nA, nB, na - 1, nb + 1)
  else s

/-- Iterate `maj4DetStep` for `k` rounds. -/
def maj4DetRun : ℕ → Maj4Counts → Maj4Counts
  | 0, s => s
  | k + 1, s => maj4DetRun k (maj4DetStep s)

/-- Every deterministic step `maj4DetStep` is either a no-op or a genuine `maj4Protocol.Step`. -/
theorem maj4DetStep_reach (s : Maj4Counts) :
    maj4Protocol.Reach (mkMaj4 s) (mkMaj4 (maj4DetStep s)) := by
  rcases s with ⟨nA, nB, na, nb⟩
  dsimp only [maj4DetStep]
  split_ifs with h1 h2 h3 h4
  · refine PopProtocol.Step.reach ⟨.A, .B, mkMaj4 (nA - 1, nB - 1, na, nb), ?_, ?_⟩
    · ext q; cases q <;> simp [mkMaj4, Multiset.count_replicate] <;> omega
    · ext q; cases q <;> simp [mkMaj4, maj4Protocol, Multiset.count_replicate]
  · refine PopProtocol.Step.reach ⟨.A, .b, mkMaj4 (nA - 1, nB, na, nb - 1), ?_, ?_⟩
    · ext q; cases q <;> simp [mkMaj4, Multiset.count_replicate] <;> omega
    · ext q; cases q <;> simp [mkMaj4, maj4Protocol, Multiset.count_replicate]; omega
  · refine PopProtocol.Step.reach ⟨.B, .a, mkMaj4 (nA, nB - 1, na - 1, nb), ?_, ?_⟩
    · ext q; cases q <;> simp [mkMaj4, Multiset.count_replicate] <;> omega
    · ext q; cases q <;> simp [mkMaj4, maj4Protocol, Multiset.count_replicate]; omega
  · refine PopProtocol.Step.reach ⟨.b, .a, mkMaj4 (nA, nB, na - 1, nb - 1), ?_, ?_⟩
    · ext q; cases q <;> simp [mkMaj4, Multiset.count_replicate] <;> omega
    · ext q; cases q <;> simp [mkMaj4, maj4Protocol, Multiset.count_replicate]; omega
  · exact PopProtocol.Reach.refl maj4Protocol _

/-- Iterated deterministic runs correspond to genuine `maj4Protocol.Reach` executions. -/
theorem maj4DetRun_reach (k : ℕ) (s : Maj4Counts) :
    maj4Protocol.Reach (mkMaj4 s) (mkMaj4 (maj4DetRun k s)) := by
  induction k generalizing s with
  | zero => exact PopProtocol.Reach.refl maj4Protocol _
  | succ k ih => exact (maj4DetStep_reach s).trans (ih (maj4DetStep s))

/-- Check that a final count tuple is output-stable with the exact majority output of `(nA, nB)`:
if `nB < nA` then `nB' = 0 ∧ nb' = 0`; otherwise `nA' = 0 ∧ na' = 0`. -/
def maj4FinalStableOk (nA nB : ℕ) (f : Maj4Counts) : Bool :=
  let (fA, fB, fa, fb) := f
  (fA + fB + fa + fb == nA + nB) &&
    if nB < nA then (fB == 0) && (fb == 0) else (fA == 0) && (fa == 0)

/-- The list of all `65` nonempty binary input profiles `(nA, nB)` with `1 ≤ nA + nB ≤ 10`. -/
def profiles1to10 : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun m =>
    let n := m + 1
    (List.range (n + 1)).map fun nA => (nA, n - nA)

/-- Exact count of nonempty input profiles of size `1 ≤ n ≤ 10` is `65`. -/
theorem profiles1to10_length : profiles1to10.length = 65 := by decide

/-- **`65/65` `decide` witness:** for every one of the `65` nonempty input profiles `(nA, nB)`
with `1 ≤ nA + nB ≤ 10`, running `maj4DetRun 20 (nA, nB, 0, 0)` reaches an absorbing
output-stable configuration with the exact majority output `decide (nB < nA)`. -/
theorem maj4_deterministic_stabilization_65_witness :
    profiles1to10.all (fun p => maj4FinalStableOk p.1 p.2 (maj4DetRun 20 (p.1, p.2, 0, 0))) = true := by
  decide

/-- **`AAE 2008a` 3-state vs. 4-state sharp majority contrast summary:**
1. Both 3-state approximate-majority protocols (`approxMaj3Sym` and `approxMaj3OneWay`) fail to
   stably compute exact majority, with exact rational wrong-absorption probabilities `19/156` and
   `5/16` respectively on `(3A, 2B)` (`n = 5`);
2. By contrast, the 4-state protocol `maj4Protocol` stably computes exact majority on all finite
   populations, with `65/65` deterministic stabilization witnesses verified across `1 ≤ n ≤ 10`. -/
theorem approxMaj3_vs_exactMaj4_contrast :
    Fintype.card ApproxMaj3State = 3 ∧
    Fintype.card Maj4State = 4 ∧
    ¬ approxMaj3Sym.StablyComputes exactMajorityPred ∧
    ¬ approxMaj3OneWay.StablyComputes exactMajorityPred ∧
    symWrongProb5 (mkS5 3 2) = 19 / 156 ∧
    oneWayWrongProb5 (mkS5 3 2) = 5 / 16 ∧
    maj4Protocol.StablyComputes exactMajorityPred ∧
    profiles1to10.length = 65 ∧
    profiles1to10.all (fun p => maj4FinalStableOk p.1 p.2 (maj4DetRun 20 (p.1, p.2, 0, 0))) = true :=
  ⟨rfl, rfl, approxMaj3Sym_not_stablyComputes_exactMajority,
    approxMaj3OneWay_not_stablyComputes_exactMajority, by norm_num [symWrongProb5, mkS5],
    by norm_num [oneWayWrongProb5, mkS5], maj4Protocol_stablyComputes, profiles1to10_length,
    maj4_deterministic_stabilization_65_witness⟩

end PNP.PopulationProtocolSemilinearForwardCore
