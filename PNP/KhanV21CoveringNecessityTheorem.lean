/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KhanV21HypergraphModelCore

/-!
# Necessity of Condition LCR-hyper by a 3-Copy Cover (Khan and Vaidya 2021)

The synchronous Byzantine model on directed hypergraphs and the necessity half of the main
theorem of:
- Muhammad Samir Khan and Nitin H. Vaidya, *"Byzantine Consensus with Local Multicast
  Channels"*, DISC 2021, LIPIcs **209**, Art. 26, `doi:10.4230/LIPIcs.DISC.2021.26`; full version
  *"Byzantine Consensus in Directed Hypergraphs"*, `arXiv:2109.01205v1`.

## Main Contents

1. **Protocols** (`Protocol`, `Protocol.run`, `SolvesConsensus`, `ConsensusSolvable`): a
   deterministic synchronous protocol in which every channel carries one message per round, so a
   Byzantine sender cannot equivocate within a channel.
2. **Covering simulation** (`Protocol.coverRun`, `Protocol.run_eq_coverRun`).
3. **Necessity** (`lcrHyper_of_solvable`): consensus implies condition LCR-hyper. The proof uses
   one uniform 3-copy cover in place of the paper's Lemma 6.1 and its 20-supernode Figure 2.
4. **Point-to-point and local broadcast channels**: Theorems A.2 and B.2 (condition LCR-hyper
   becomes the Tseng–Vaidya condition, resp. the local broadcast condition), and the undirected
   Theorems 4.1 and 4.2 (`p2p_iff_connAvoid`, `localCond_iff_degree_connAvoid`), each with the
   smallest guard on `n` and `f` under which it holds.
5. **Undirected hypergraphs** (`undirHyp`): Lemmas C.1–C.4 and the graph form of Theorem 4.3
   (`uh_lcrHyper_iff`), which needs `2 ≤ n` (`uh_card_guard_needed`).
6. **Appendix F** (`rv_lemma3_false`): an explicit 8-node, `f = 3` counterexample to Lemma 3 of
   Ravikant et al.
-/

set_option autoImplicit false

namespace PNP.KhanV21CoveringNecessityTheorem

open PNP.KhanV21HypergraphModelCore

/-! ## Synchronous protocols on directed hypergraphs -/

section Protocols

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- A deterministic synchronous protocol for binary consensus on a hypergraph with nodes `V` and
channels `E`, with local states `S` and messages `M`.

* `init v b` is the initial state of node `v` with input `b`.
* `send e s` is the message that the sender of channel `e` transmits on `e` in a round that starts
  in state `s`. A channel carries one message per round, which all its receivers get identically.
* `trans v s inbox` is the next state of `v`. The inbox maps each channel to `some m` if `v` is a
  receiver of it and to `none` otherwise.
* `output v s` is the decision of `v` in state `s`, if it has decided. -/
structure Protocol (V E S M : Type) where
  -- The initial state of a node with a given input.
  init : V → Bool → S
  -- The message sent on a channel by its sender in a given state.
  send : E → S → M
  -- The state transition of a node, given the messages it received this round.
  trans : V → S → (E → Option M) → S
  -- The decision of a node in a given state, if any.
  output : V → S → Option Bool

namespace Protocol

variable {S M : Type}

/-- The inbox of `v` when the message on each channel `e` is `msg e`: `v` sees exactly the channels
of which it is a receiver. -/
def inbox (G : DHyp V E) (v : V) (msg : E → M) : E → Option M :=
  fun e => if v ∈ G.tail e then some (msg e) else none

/-- An execution of `P` on `G` in which the nodes of `Fs` are Byzantine faulty. In round `t`, a
faulty sender transmits `adv t e` on channel `e` (one message per channel, so even a faulty node
cannot equivocate within a channel), and a non-faulty sender follows `P`. Nodes start with inputs
`x`. The states of faulty nodes are computed but never used. -/
def run (P : Protocol V E S M) (G : DHyp V E) (Fs : Finset V) (adv : ℕ → E → M)
    (x : V → Bool) : ℕ → V → S
  | 0, v => P.init v (x v)
  | t + 1, v => P.trans v (run P G Fs adv x t v)
      (inbox G v (fun e => if G.head e ∈ Fs then adv t e else P.send e (run P G Fs adv x t (G.head e))))

/-- `P` solves Byzantine consensus on `G` tolerating at most `f` faults: for every faulty set of
size at most `f`, every adversary, and every input vector,

* (termination) every non-faulty node eventually decides,
* (agreement) any two decisions of non-faulty nodes, at any times, are equal, and
* (validity) every decision of a non-faulty node is the input of some non-faulty node. -/
def SolvesConsensus (P : Protocol V E S M) (G : DHyp V E) (f : ℕ) : Prop :=
  ∀ Fs : Finset V, Fs.card ≤ f → ∀ (adv : ℕ → E → M) (x : V → Bool),
    (∀ v, v ∉ Fs → ∃ t b, P.output v (P.run G Fs adv x t v) = some b) ∧
    (∀ u, u ∉ Fs → ∀ w, w ∉ Fs → ∀ t t' b b', P.output u (P.run G Fs adv x t u) = some b →
      P.output w (P.run G Fs adv x t' w) = some b' → b = b') ∧
    (∀ v, v ∉ Fs → ∀ t b, P.output v (P.run G Fs adv x t v) = some b → ∃ w, w ∉ Fs ∧ x w = b)

/-- An execution of `P` on a covering network whose nodes are the copies `(v, i)` of the nodes of
`G`. Copy `(v, i)` runs the code of `v`, starts with input `inp v i`, and receives channel `e` from
the copy `(head e, ρ i e)` of its sender. No node is faulty. -/
def coverRun (P : Protocol V E S M) (G : DHyp V E) {I : Type} (ρ : I → E → I)
    (inp : V → I → Bool) : ℕ → V → I → S
  | 0, v, i => P.init v (inp v i)
  | t + 1, v, i => P.trans v (coverRun P G ρ inp t v i)
      (inbox G v (fun e => P.send e (coverRun P G ρ inp t (G.head e) (ρ i e))))

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- **Covering simulation.** Suppose each non-faulty node `v` of an execution is assigned a set
`Sec v` of copies such that inputs agree, every non-faulty sender of a channel into `v` is
represented by the copy that feeds `v`'s copies, and every faulty sender `head e` of a channel
into `v` is represented by one fixed copy `c e`. If each faulty sender replays, on each of its
channels `e`, the messages of copy `c e` in the cover, then every non-faulty node is in the same
state as each of its assigned copies, in every round. -/
theorem run_eq_coverRun (P : Protocol V E S M) (G : DHyp V E) {I : Type} (ρ : I → E → I)
    (inp : V → I → Bool) (Fs : Finset V) (x : V → Bool) (Sec : V → I → Prop) (c : E → I)
    (h1 : ∀ v i, v ∉ Fs → Sec v i → x v = inp v i)
    (h2 : ∀ v i e, v ∉ Fs → Sec v i → v ∈ G.tail e → G.head e ∉ Fs → Sec (G.head e) (ρ i e))
    (h3 : ∀ v i e, v ∉ Fs → Sec v i → v ∈ G.tail e → G.head e ∈ Fs → ρ i e = c e) :
    ∀ t v i, v ∉ Fs → Sec v i →
      P.run G Fs (fun t e => P.send e (P.coverRun G ρ inp t (G.head e) (c e))) x t v =
        P.coverRun G ρ inp t v i := by
  intro t
  induction t with
  | zero =>
    intro v i hv hi
    simp only [run, coverRun]
    rw [h1 v i hv hi]
  | succ t ih =>
    intro v i hv hi
    simp only [run, coverRun]
    rw [ih v i hv hi]
    congr 1
    funext e
    simp only [inbox]
    by_cases he : v ∈ G.tail e
    · simp only [he, ite_true]
      by_cases hh : G.head e ∈ Fs
      · simp only [hh, ite_true, h3 v i e hv hi he hh]
      · simp only [hh, ite_false]
        rw [ih (G.head e) (ρ i e) hh (h2 v i e hv hi he hh)]
    · simp only [he, ite_false]

end Protocol

/-- Byzantine consensus tolerating at most `f` faults is achievable on `G`: some protocol, with
some state and message types, solves it. -/
def ConsensusSolvable (G : DHyp V E) (f : ℕ) : Prop :=
  ∃ (S M : Type) (P : Protocol V E S M), P.SolvesConsensus G f

end Protocols

/-! ## Necessity of condition LCR-hyper (Section 6 and Appendix D) -/

section Necessity

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The three worlds of the covering execution: copy `l` lives in the world where every
non-faulty node has input `0`, copy `r` in the world where every non-faulty node has input `1`, and
copy `c` carries the centre nodes of the mixed execution. -/
inductive Side
  | l
  | c
  | r
  deriving DecidableEq

open Classical in
/-- The side of a node of the split hypergraph in a partition `(L, C, R)`. -/
noncomputable def sideOf {W : Type} (L R : Finset W) (w : W) : Side :=
  if w ∈ L then Side.l else if w ∈ R then Side.r else Side.c

open Classical in
/-- The routing of the 3-copy cover. Copy `k` of a receiver hears channel `e` from copy
`route k u` of the sender, where `u` is the copy of the sender that owns `e` in `G'`:
the `l`-world switches to the sender's own side exactly on the senders in `NL`, the `r`-world on
those in `NR`, and the `c`-world always. -/
noncomputable def route {W : Type} (L R NL NR : Finset W) (k : Side) (u : W) : Side :=
  match k with
  | Side.l => if u ∈ NL then sideOf L R u else Side.l
  | Side.r => if u ∈ NR then sideOf L R u else Side.r
  | Side.c => sideOf L R u

/-- The key routing identity: a node `v` outside `F'` hears every in-neighbour `u` from the copy on
`u`'s own side. If `v ∈ L` and `u ∉ NL = Γ(R ∪ C, L - F')`, then `u ∈ L`; symmetrically for `R`. -/
theorem route_sideOf {W : Type} [DecidableEq W] (adj : W → W → Prop) [DecidableRel adj]
    (N L C R Fp : Finset W) (hpart : IsPart3 N L C R) {u v : W} (hu : u ∈ N) (_hv : v ∈ N)
    (hvF : v ∉ Fp) (huv : adj u v) :
    route L R (inNb adj (R ∪ C) (L \ Fp)) (inNb adj (L ∪ C) (R \ Fp)) (sideOf L R v) u =
      sideOf L R u := by
  classical
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  have huN : u ∈ L ∪ C ∪ R := by rw [hU]; exact hu
  by_cases hvL : v ∈ L
  · simp only [sideOf, hvL, ite_true, route]
    by_cases huNL : u ∈ inNb adj (R ∪ C) (L \ Fp)
    · simp only [huNL, ite_true]
    · simp only [huNL, ite_false]
      have huL : u ∈ L := by
        by_contra huL
        apply huNL
        refine mem_inNb.2 ⟨?_, v, Finset.mem_sdiff.2 ⟨hvL, hvF⟩, huv⟩
        simp only [Finset.mem_union] at huN ⊢
        tauto
      simp only [huL, ite_true]
  · by_cases hvR : v ∈ R
    · simp only [sideOf, hvL, hvR, ite_true, ite_false, route]
      by_cases huNR : u ∈ inNb adj (L ∪ C) (R \ Fp)
      · simp only [huNR, ite_true]
      · simp only [huNR, ite_false]
        have huR : u ∈ R := by
          by_contra huR
          apply huNR
          refine mem_inNb.2 ⟨?_, v, Finset.mem_sdiff.2 ⟨hvR, hvF⟩, huv⟩
          simp only [Finset.mem_union] at huN ⊢
          tauto
        have huL : u ∉ L := fun huL => Finset.disjoint_left.1 hLR huL huR
        simp only [huL, huR, ite_true, ite_false]
    · simp only [sideOf, hvL, hvR, ite_false, route]

omit [DecidableEq E] in
/-- **Necessity (Theorem 3.1, "only if").** If some protocol solves Byzantine consensus on `G`
tolerating `f` faults, then `G` satisfies condition LCR-hyper.

The proof replaces the paper's Lemma 6.1 and its 20-supernode covering network (Figure 2) by one
uniform 3-copy cover of `G`, with copies indexed by `Side`, and three sections `σ₁ = l`,
`σ₂ = r`, `σ₃ = sideOf` that realize the executions `E₁`, `E₂`, `E₃` (`run_eq_coverRun`). In `E₁`
the faulty set is the projection of `NL = Γ(R ∪ C, L - F')` and every input is `0`; in `E₂` it is
the projection of `NR = Γ(L ∪ C, R - F')` and every input is `1`; in `E₃` it is `F`. Nodes of
`L - F'` decide `0` in `E₁` and hence in `E₃`, nodes of `R - F'` decide `1` in `E₂` and hence in
`E₃`, contradicting agreement in `E₃`. -/
theorem lcrHyper_of_solvable (G : DHyp V E) (f : ℕ) (h : ConsensusSolvable G f) :
    G.LCRHyper f := by
  classical
  obtain ⟨S, M, P, hP⟩ := h
  intro F hF X hXF a L C R hpart
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold AdjTo at h1 h2
  rw [not_or] at h1 h2
  obtain ⟨hR0, hc1⟩ := h1
  obtain ⟨hL0, hc2⟩ := h2
  set G' := G.split X a with hG'
  set Fp := DHyp.splitF X F with hFp
  set NL := inNb G'.Adj (R ∪ C) (L \ Fp) with hNL
  set NR := inNb G'.Adj (L ∪ C) (R \ Fp) with hNR
  have hNRc : NR.card ≤ f := by omega
  have hNLc : NL.card ≤ f := by omega
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  -- Nodes of `G'` outside `F'` are unsplit nodes outside `F`.
  have hunsplit : ∀ p : V × Bool, p ∈ DHyp.splitNodes X → p ∉ Fp → p.1 ∉ F ∧ p.2 = false := by
    rintro ⟨v, b⟩ hp hpF
    have hp' := Finset.mem_filter.1 hp
    have hvF : v ∉ F := fun hvF => hpF (Finset.mem_filter.2 ⟨hp, hvF⟩)
    refine ⟨hvF, ?_⟩
    rcases hp'.2 with hb | hvX
    · exact hb
    · exact absurd (hXF hvX) hvF
  have hLN : ∀ p ∈ L, p ∈ DHyp.splitNodes X := fun p hp => by
    rw [← hU]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hRN : ∀ p ∈ R, p ∈ DHyp.splitNodes X := fun p hp => by
    rw [← hU]; exact Finset.mem_union_right _ hp
  have hmemN : ∀ v : V, v ∉ F → (v, false) ∈ DHyp.splitNodes X := fun v _ => by
    simp [DHyp.splitNodes]
  have hnotFp : ∀ v : V, v ∉ F → (v, false) ∉ Fp := fun v hv hvF =>
    hv (Finset.mem_filter.1 hvF).2
  have hheadN : ∀ e, G'.head e ∈ DHyp.splitNodes X := by
    intro e
    simp only [hG', DHyp.split, DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hh : G.head e ∈ X
    · exact Or.inr hh
    · simp [hh]
  have hadj : ∀ v e, v ∉ F → v ∈ G.tail e → G'.Adj (G'.head e) (v, false) := by
    intro v e hv hve
    refine ⟨e, rfl, ?_⟩
    simp only [hG', DHyp.split, Finset.mem_filter]
    exact ⟨hmemN v hv, hve⟩
  have hheadF : ∀ e, G.head e ∉ F → G'.head e = (G.head e, false) := by
    intro e hh
    simp only [hG', DHyp.split]
    have : G.head e ∉ X := fun h' => hh (hXF h')
    simp [this]
  -- The cover.
  let ρ : Side → E → Side := fun k e => route L R NL NR k (G'.head e)
  let inp : V → Side → Bool := fun _ k => decide (k = Side.r)
  -- Execution `E₁`: faulty set `π(NL)`, all inputs `0`, section `σ₁ = l`.
  set Fs1 := NL.image Prod.fst with hFs1
  have hFs1c : Fs1.card ≤ f := Finset.card_image_le.trans hNLc
  have sim1 := Protocol.run_eq_coverRun P G ρ inp Fs1 (fun _ => false) (fun _ k => k = Side.l)
    (fun e => ρ Side.l e)
    (by rintro v i - rfl; rfl)
    (by
      rintro v i e - rfl - hh
      show route L R NL NR Side.l (G'.head e) = Side.l
      have : G'.head e ∉ NL := fun h' => hh (Finset.mem_image.2 ⟨_, h', rfl⟩)
      simp [route, this])
    (by rintro v i e - rfl - -; rfl)
  -- Execution `E₂`: faulty set `π(NR)`, all inputs `1`, section `σ₂ = r`.
  set Fs2 := NR.image Prod.fst with hFs2
  have hFs2c : Fs2.card ≤ f := Finset.card_image_le.trans hNRc
  have sim2 := Protocol.run_eq_coverRun P G ρ inp Fs2 (fun _ => true) (fun _ k => k = Side.r)
    (fun e => ρ Side.r e)
    (by rintro v i - rfl; rfl)
    (by
      rintro v i e - rfl - hh
      show route L R NL NR Side.r (G'.head e) = Side.r
      have : G'.head e ∉ NR := fun h' => hh (Finset.mem_image.2 ⟨_, h', rfl⟩)
      simp [route, this])
    (by rintro v i e - rfl - -; rfl)
  -- Execution `E₃`: faulty set `F`, section `σ₃ = sideOf`.
  have hroute : ∀ v e, v ∉ F → v ∈ G.tail e →
      ρ (sideOf L R (v, false)) e = sideOf L R (G'.head e) := fun v e hv hve =>
    route_sideOf G'.Adj (DHyp.splitNodes X) L C R Fp ⟨hU, hLC, hLR, hCR⟩ (hheadN e)
      (hmemN v hv) (hnotFp v hv) (hadj v e hv hve)
  have sim3 := Protocol.run_eq_coverRun P G ρ inp F
    (fun v => decide (sideOf L R (v, false) = Side.r)) (fun v k => k = sideOf L R (v, false))
    (fun e => sideOf L R (G'.head e))
    (by rintro v i - rfl; rfl)
    (by
      rintro v i e hv rfl hve hh
      rw [hroute v e hv hve, hheadF e hh])
    (by
      rintro v i e hv rfl hve -
      exact hroute v e hv hve)
  -- A node of `L - F'` and a node of `R - F'`.
  obtain ⟨⟨l0, bl⟩, hl⟩ := Finset.nonempty_iff_ne_empty.2 hL0
  obtain ⟨⟨r0, br⟩, hr⟩ := Finset.nonempty_iff_ne_empty.2 hR0
  obtain ⟨hlL, hlF⟩ := Finset.mem_sdiff.1 hl
  obtain ⟨hrR, hrF⟩ := Finset.mem_sdiff.1 hr
  obtain ⟨hl0F, hbl⟩ := hunsplit _ (hLN _ hlL) hlF
  obtain ⟨hr0F, hbr⟩ := hunsplit _ (hRN _ hrR) hrF
  simp only at hl0F hbl hr0F hbr
  subst hbl
  subst hbr
  have hsl : sideOf L R (l0, false) = Side.l := by simp [sideOf, hlL]
  have hsr : sideOf L R (r0, false) = Side.r := by
    have : (r0, false) ∉ L := fun h' => Finset.disjoint_left.1 hLR h' hrR
    simp [sideOf, this, hrR]
  -- `l0` is non-faulty in `E₁`, `r0` is non-faulty in `E₂`.
  have hl0Fs1 : l0 ∉ Fs1 := by
    intro h'
    obtain ⟨⟨w, b⟩, hw, hwl⟩ := Finset.mem_image.1 h'
    simp only at hwl
    subst hwl
    obtain ⟨hwRC, -⟩ := mem_inNb.1 hw
    have hwN : (w, b) ∈ DHyp.splitNodes X := by
      rcases Finset.mem_union.1 hwRC with h'' | h''
      · exact hRN _ h''
      · rw [← hU]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h'')
    have hb : b = false := by
      rcases (Finset.mem_filter.1 hwN).2 with hb | hwX
      · exact hb
      · exact absurd (hXF hwX) hl0F
    subst hb
    rcases Finset.mem_union.1 hwRC with h'' | h''
    · exact Finset.disjoint_left.1 hLR hlL h''
    · exact Finset.disjoint_left.1 hLC hlL h''
  have hr0Fs2 : r0 ∉ Fs2 := by
    intro h'
    obtain ⟨⟨w, b⟩, hw, hwr⟩ := Finset.mem_image.1 h'
    simp only at hwr
    subst hwr
    obtain ⟨hwLC, -⟩ := mem_inNb.1 hw
    have hwN : (w, b) ∈ DHyp.splitNodes X := by
      rcases Finset.mem_union.1 hwLC with h'' | h''
      · exact hLN _ h''
      · rw [← hU]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h'')
    have hb : b = false := by
      rcases (Finset.mem_filter.1 hwN).2 with hb | hwX
      · exact hb
      · exact absurd (hXF hwX) hr0F
    subst hb
    rcases Finset.mem_union.1 hwLC with h'' | h''
    · exact Finset.disjoint_left.1 hLR h'' hrR
    · exact Finset.disjoint_left.1 hCR h'' hrR
  -- `l0` decides `0` in `E₁`, `r0` decides `1` in `E₂`.
  obtain ⟨hterm1, -, hval1⟩ := hP Fs1 hFs1c _ (fun _ => false)
  obtain ⟨t1, b1, hb1⟩ := hterm1 l0 hl0Fs1
  obtain ⟨w1, -, hw1⟩ := hval1 l0 hl0Fs1 t1 b1 hb1
  obtain ⟨hterm2, -, hval2⟩ := hP Fs2 hFs2c _ (fun _ => true)
  obtain ⟨t2, b2, hb2⟩ := hterm2 r0 hr0Fs2
  obtain ⟨w2, -, hw2⟩ := hval2 r0 hr0Fs2 t2 b2 hb2
  rw [sim1 t1 l0 Side.l hl0Fs1 rfl] at hb1
  rw [sim2 t2 r0 Side.r hr0Fs2 rfl] at hb2
  -- The same copies model `l0` and `r0` in `E₃`.
  obtain ⟨-, hagr3, -⟩ := hP F hF _ (fun v => decide (sideOf L R (v, false) = Side.r))
  have e3l := sim3 t1 l0 (sideOf L R (l0, false)) hl0F rfl
  have e3r := sim3 t2 r0 (sideOf L R (r0, false)) hr0F rfl
  rw [hsl] at e3l
  rw [hsr] at e3r
  have := hagr3 l0 hl0F r0 hr0F t1 t2 b1 b2 (by rw [e3l]; exact hb1) (by rw [e3r]; exact hb2)
  have hw1' : false = b1 := hw1
  have hw2' : true = b2 := hw2
  rw [← hw1', ← hw2'] at this
  exact Bool.false_ne_true this

end Necessity

/-! ## Point-to-point and local broadcast channels (Theorems 4.1, 4.2, A.2, B.2) -/

section ReductionP2P

/-- The point-to-point condition of Tseng and Vaidya for a digraph `adj` and fault bound `f`:
for every set `F` of at most `f` nodes and every partition `(L, C, R)` of the remaining nodes,
either `R ∪ C →_adj L` or `L ∪ C →_adj R`. -/
def P2PCond {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop) [DecidableRel adj]
    (f : ℕ) : Prop :=
  ∀ F : Finset W, F.card ≤ f → ∀ L C R : Finset W, IsPart3 (Finset.univ \ F) L C R →
    AdjTo adj f (R ∪ C) L ∨ AdjTo adj f (L ∪ C) R

/-- Adjacency in a split hypergraph, unfolded: `p` is an in-neighbour of `(w, c)` exactly when
some channel `e` is owned by the copy `p` of its sender, `(w, c)` is a node of the split
hypergraph, and `w` receives on `e`. -/
theorem rd_split_adj_iff {V E : Type} [DecidableEq V] [Fintype V] (G : DHyp V E)
    (X : Finset V) (a : E → Bool) (p : V × Bool) (w : V) (c : Bool) :
    (G.split X a).Adj p (w, c) ↔ ∃ e, (G.head e, if G.head e ∈ X then a e else false) = p ∧
      (c = false ∨ w ∈ X) ∧ w ∈ G.tail e := by
  simp [DHyp.Adj, DHyp.split, DHyp.splitNodes]

/-- Every partition of the nodes outside `F` covers each node outside `F`. -/
theorem rd_part3_cover {W : Type} [DecidableEq W] [Fintype W] {F L C R : Finset W}
    (h : IsPart3 (Finset.univ \ F) L C R) (v : W) :
    (v ∈ L ∨ v ∈ C ∨ v ∈ R ↔ v ∉ F) := by
  have := congrArg (v ∈ ·) h.1
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, eq_iff_iff]
    at this
  tauto

/-- The parts of a partition are pairwise disjoint, stated pointwise. -/
theorem rd_part3_disj {W : Type} [DecidableEq W] {N L C R : Finset W}
    (h : IsPart3 N L C R) (v : W) :
    (v ∈ L → v ∉ C) ∧ (v ∈ L → v ∉ R) ∧ (v ∈ C → v ∉ R) :=
  ⟨fun hv => Finset.disjoint_left.1 h.2.1 hv, fun hv => Finset.disjoint_left.1 h.2.2.1 hv,
    fun hv => Finset.disjoint_left.1 h.2.2.2 hv⟩

/-- A partition `(L, C, R)` read in mirror image `(R, C, L)` is again a partition. -/
theorem rd_part3_swap {W : Type} [DecidableEq W] {N L C R : Finset W}
    (h : IsPart3 N L C R) : IsPart3 N R C L := by
  obtain ⟨hU, hLC, hLR, hCR⟩ := h
  refine ⟨?_, hCR.symm, hLR.symm, hLC.symm⟩
  rw [← hU]
  ext v
  simp only [Finset.mem_union]
  tauto

/-- The point-to-point condition implies condition LCR-hyper for every directed hypergraph: in a
split hypergraph the nodes outside `F` are unsplit, so every edge counted in `G` is still present
between the corresponding copies. -/
theorem lcrHyper_of_p2p {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : DHyp V E)
    (f : ℕ) (h : P2PCond G.Adj f) : G.LCRHyper f := by
  intro F hF X hX a L' C' R' hpart
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  have hin : ∀ v : V, (v, false) ∈ L' ∨ (v, false) ∈ C' ∨ (v, false) ∈ R' := by
    intro v
    have hv : (v, false) ∈ DHyp.splitNodes X := by simp [DHyp.splitNodes]
    rw [← hU] at hv
    simp only [Finset.mem_union] at hv
    tauto
  have hsub : ∀ p, p ∈ L' ∨ p ∈ C' ∨ p ∈ R' → p ∈ DHyp.splitNodes X := by
    intro p hp
    rw [← hU]
    simp only [Finset.mem_union]
    tauto
  let L : Finset V := Finset.univ.filter (fun v => v ∉ F ∧ (v, false) ∈ L')
  let C : Finset V := Finset.univ.filter (fun v => v ∉ F ∧ (v, false) ∈ C')
  let R : Finset V := Finset.univ.filter (fun v => v ∉ F ∧ (v, false) ∈ R')
  have hpart : IsPart3 (Finset.univ \ F) L C R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext v
      have := hin v
      simp only [L, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [L, C, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hLC hv.2 hv'.2
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hLR hv.2 hv'.2
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hCR hv.2 hv'.2
  -- The unsplit part of `Y' \ F'` is exactly the projection of `Y'` outside `F`.
  have hproj : ∀ Y' : Finset (V × Bool), (∀ p ∈ Y', p ∈ DHyp.splitNodes X) →
      (Y' \ DHyp.splitF X F = ∅ ↔ ∀ v, v ∉ F → (v, false) ∉ Y') := by
    intro Y' hY'
    constructor
    · intro he v hv hvY
      have : (v, false) ∈ Y' \ DHyp.splitF X F := by
        simp [DHyp.splitF, hv, hvY]
      rw [he] at this
      simp at this
    · intro hall
      ext ⟨v, b⟩
      simp only [Finset.mem_sdiff, DHyp.splitF, Finset.mem_filter, Finset.notMem_empty,
        iff_false, not_and]
      intro hp hnot
      have hs := hY' _ hp
      have hvF := hnot hs
      have hb : b = false := by
        simp only [DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rcases hs with hs | hs
        · exact hs
        · exact absurd (hX hs) hvF
      subst hb
      exact hall v hvF hp
  -- Counted in-neighbours in `G` map to counted in-neighbours in the split hypergraph.
  have hcnt : ∀ (Y Z : Finset V) (Y' Z' : Finset (V × Bool)),
      (∀ v ∈ Y, (v, false) ∈ Y') → (∀ v ∈ Z, (v, false) ∈ Z' ∧ v ∉ F) →
      (∀ v ∈ Y, v ∉ F) →
      (inNb G.Adj Y Z).card ≤ (inNb (G.split X a).Adj Y' (Z' \ DHyp.splitF X F)).card := by
    intro Y Z Y' Z' hY hZ hYF
    refine Finset.card_le_card_of_injOn (fun v => (v, false)) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, mem_inNb] at hv ⊢
      obtain ⟨hvY, w, hwZ, e, he, hw⟩ := hv
      refine ⟨hY v hvY, (w, false), ?_, ?_⟩
      · simp [DHyp.splitF, (hZ w hwZ).1, (hZ w hwZ).2]
      · rw [rd_split_adj_iff]
        have hvX : v ∉ X := fun h' => hYF v hvY (hX h')
        exact ⟨e, by simp [he, hvX], Or.inl rfl, hw⟩
    · intro v _ w _ hvw
      simpa using hvw
  have hRmem : ∀ v ∈ R, (v, false) ∈ R' ∧ v ∉ F := by
    intro v hv
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨hv.2, hv.1⟩
  have hLmem : ∀ v ∈ L, (v, false) ∈ L' ∧ v ∉ F := by
    intro v hv
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨hv.2, hv.1⟩
  have hCmem : ∀ v ∈ C, (v, false) ∈ C' ∧ v ∉ F := by
    intro v hv
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨hv.2, hv.1⟩
  rcases h F hF L C R hpart with h' | h'
  · right
    rcases h' with h' | h'
    · left
      rw [hproj L' (fun p hp => hsub p (Or.inl hp))]
      intro v hv hvL
      have : v ∈ L := by simp [L, hv, hvL]
      rw [h'] at this
      simp at this
    · right
      refine le_trans h' (hcnt _ _ _ _ ?_ hLmem ?_)
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (hRmem v hv).1
        · exact Finset.mem_union_right _ (hCmem v hv).1
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact (hRmem v hv).2
        · exact (hCmem v hv).2
  · left
    rcases h' with h' | h'
    · left
      rw [hproj R' (fun p hp => hsub p (Or.inr (Or.inr hp)))]
      intro v hv hvR
      have : v ∈ R := by simp [R, hv, hvR]
      rw [h'] at this
      simp at this
    · right
      refine le_trans h' (hcnt _ _ _ _ ?_ hRmem ?_)
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (hLmem v hv).1
        · exact Finset.mem_union_right _ (hCmem v hv).1
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact (hLmem v hv).2
        · exact (hCmem v hv).2

/-- Condition LCR-hyper implies the point-to-point condition when every channel has exactly one
receiver. Every node `u` of `F` is split: the copy `u¹` goes to the left part and owns the
channels of `u` whose receiver is on the left, and the copy `u⁰` goes to the right part and owns
the other channels, so neither copy is counted on either side. -/
theorem p2p_of_lcrHyper {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : DHyp V E)
    (f : ℕ) (h1 : ∀ e, (G.tail e).card = 1) (h : G.LCRHyper f) : P2PCond G.Adj f := by
  intro F hF L C R hpart
  have hcov := rd_part3_cover hpart
  have hdis := rd_part3_disj hpart
  have huniq : ∀ e x y, x ∈ G.tail e → y ∈ G.tail e → x = y := by
    intro e x y hx hy
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (h1 e)
    rw [hz, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  let a : E → Bool := fun e => decide (∃ v ∈ G.tail e, v ∈ L)
  let L' : Finset (V × Bool) :=
    Finset.univ.filter (fun p => (p.2 = false ∧ p.1 ∈ L) ∨ (p.2 = true ∧ p.1 ∈ F))
  let C' : Finset (V × Bool) := Finset.univ.filter (fun p => p.2 = false ∧ p.1 ∈ C)
  let R' : Finset (V × Bool) :=
    Finset.univ.filter (fun p => p.2 = false ∧ (p.1 ∈ R ∨ p.1 ∈ F))
  have hpart' : IsPart3 (DHyp.splitNodes F) L' C' R' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨v, b⟩
      have := hcov v
      have := hdis v
      cases b <;>
        (simp only [L', C', R', DHyp.splitNodes, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]; simp; try tauto)
    all_goals
      rw [Finset.disjoint_left]
      rintro ⟨v, b⟩ hv hv'
      have := hcov v
      have := hdis v
      simp only [L', C', R', Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      cases b <;> (simp at hv hv'; try tauto)
  have hR'F : ∀ q, q ∈ R' \ DHyp.splitF F F ↔ q.2 = false ∧ q.1 ∈ R := by
    rintro ⟨v, b⟩
    have := hcov v
    have := hdis v
    simp only [R', DHyp.splitF, DHyp.splitNodes, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases b <;> (simp; try tauto)
  have hL'F : ∀ q, q ∈ L' \ DHyp.splitF F F ↔ q.2 = false ∧ q.1 ∈ L := by
    rintro ⟨v, b⟩
    have := hcov v
    have := hdis v
    simp only [L', DHyp.splitF, DHyp.splitNodes, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases b <;> (simp; try tauto)
  rcases h F hF F (Finset.Subset.refl F) a L' C' R' hpart' with h' | h'
  · right
    rcases h' with h' | h'
    · left
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      have : (v, false) ∈ R' \ DHyp.splitF F F := (hR'F _).2 ⟨rfl, hv⟩
      rw [h'] at this
      simp at this
    · right
      refine le_trans h' (le_trans (Finset.card_le_card
        (t := (inNb G.Adj (L ∪ C) R).image (fun v : V => (v, false))) ?_) Finset.card_image_le)
      rintro ⟨v, b⟩ hp
      rw [mem_inNb] at hp
      obtain ⟨hvLC, ⟨w, c⟩, hw, hadj⟩ := hp
      obtain ⟨-, hwR⟩ := (hR'F _).1 hw
      rw [rd_split_adj_iff] at hadj
      obtain ⟨e, hpe, -, hwe⟩ := hadj
      simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, hb⟩ := hpe
      rw [Finset.mem_image]
      simp only [L', C', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at hvLC
      rcases hvLC with (⟨rfl, hvL⟩ | ⟨rfl, hvF⟩) | ⟨rfl, hvC⟩
      · exact ⟨G.head e, mem_inNb.2 ⟨Finset.mem_union_left _ hvL, w, hwR, e, rfl, hwe⟩, rfl⟩
      · exfalso
        simp only [hvF, ↓reduceIte] at hb
        simp only [a, decide_eq_true_eq] at hb
        obtain ⟨x, hx, hxL⟩ := hb
        rw [huniq e x w hx hwe] at hxL
        exact (hdis w).2.1 hxL hwR
      · exact ⟨G.head e, mem_inNb.2 ⟨Finset.mem_union_right _ hvC, w, hwR, e, rfl, hwe⟩, rfl⟩
  · left
    rcases h' with h' | h'
    · left
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      have : (v, false) ∈ L' \ DHyp.splitF F F := (hL'F _).2 ⟨rfl, hv⟩
      rw [h'] at this
      simp at this
    · right
      refine le_trans h' (le_trans (Finset.card_le_card
        (t := (inNb G.Adj (R ∪ C) L).image (fun v : V => (v, false))) ?_) Finset.card_image_le)
      rintro ⟨v, b⟩ hp
      rw [mem_inNb] at hp
      obtain ⟨hvRC, ⟨w, c⟩, hw, hadj⟩ := hp
      obtain ⟨-, hwL⟩ := (hL'F _).1 hw
      rw [rd_split_adj_iff] at hadj
      obtain ⟨e, hpe, -, hwe⟩ := hadj
      simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, hb⟩ := hpe
      rw [Finset.mem_image]
      simp only [R', C', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at hvRC
      rcases hvRC with ⟨rfl, hvR | hvF⟩ | ⟨rfl, hvC⟩
      · exact ⟨G.head e, mem_inNb.2 ⟨Finset.mem_union_left _ hvR, w, hwL, e, rfl, hwe⟩, rfl⟩
      · exfalso
        simp only [hvF, ↓reduceIte] at hb
        simp only [a, decide_eq_false_iff_not, not_exists, not_and] at hb
        exact hb w hwe hwL
      · exact ⟨G.head e, mem_inNb.2 ⟨Finset.mem_union_right _ hvC, w, hwL, e, rfl, hwe⟩, rfl⟩

/-- **Theorem A.2.** When every channel has exactly one receiver (the point-to-point model),
condition LCR-hyper is equivalent to the point-to-point condition of Tseng and Vaidya. -/
theorem lcrHyper_iff_p2p {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : DHyp V E)
    (f : ℕ) (h1 : ∀ e, (G.tail e).card = 1) : G.LCRHyper f ↔ P2PCond G.Adj f :=
  ⟨p2p_of_lcrHyper G f h1, lcrHyper_of_p2p G f⟩

/-- Removing any set `S` of at most `k` nodes leaves the other nodes connected: any two nodes
outside `S` are joined by a walk of `adj` that stays outside `S`. For a symmetric digraph this
says that the graph is complete or `(k + 1)`-connected. -/
def ConnAvoid {W : Type} (adj : W → W → Prop) (k : ℕ) : Prop :=
  ∀ S : Finset W, S.card ≤ k → ∀ u v : W, u ∉ S → v ∉ S →
    Relation.ReflTransGen (fun x y => adj x y ∧ x ∉ S ∧ y ∉ S) u v

/-- If removing at most `k` nodes keeps the graph connected, then a property `T` that holds at
some node outside `S` (with `|S| ≤ k`) and is preserved by every edge into a node outside `S`
holds at every node outside `S`. -/
theorem rd_cover_of_conn {W : Type} (adj : W → W → Prop) {k : ℕ} (hc : ConnAvoid adj k)
    (S : Finset W) (T : W → Prop) (hS : S.card ≤ k) {u : W} (hu : T u) (huS : u ∉ S)
    (hT : ∀ x y, T x → adj x y → y ∉ S → T y) (w : W) : w ∈ S ∨ T w := by
  by_cases hw : w ∈ S
  · exact Or.inl hw
  · right
    have hr := hc S hS u w huS hw
    clear hw
    induction hr with
    | refl => exact hu
    | tail _ hyz ih => exact hT _ _ ih hyz.1 hyz.2.2

/-- A partition can be checked pointwise. -/
theorem rd_part3_of_mem {W : Type} [DecidableEq W] {N L C R : Finset W}
    (h : ∀ v, (v ∈ N ↔ v ∈ L ∨ v ∈ C ∨ v ∈ R) ∧ (v ∈ L → v ∉ C) ∧ (v ∈ L → v ∉ R) ∧
      (v ∈ C → v ∉ R)) : IsPart3 N L C R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    rw [(h v).1]
    simp only [Finset.mem_union]
    tauto
  · exact Finset.disjoint_left.2 fun _ hv => (h _).2.1 hv
  · exact Finset.disjoint_left.2 fun _ hv => (h _).2.2.1 hv
  · exact Finset.disjoint_left.2 fun _ hv => (h _).2.2.2 hv

/-- The counted in-neighbours `Γ(A, B)` form a subset of `A`. -/
theorem rd_inNb_subset {W : Type} (adj : W → W → Prop) [DecidableRel adj] (A B : Finset W) :
    inNb adj A B ⊆ A :=
  fun _ hu => (mem_inNb.1 hu).1

/-- One side of the converse of Theorem 4.1. Let `adj` be symmetric and stay connected after
removing at most `k` nodes, let `(L, C, R)` partition the nodes outside `F` with `L` nonempty,
and let `P = Γ(R ∪ C, L)`. If `|F ∪ P| ≤ k`, then `F ∪ P` cannot separate `L` from anything,
so every node of `R ∪ C` lies in `P`. -/
theorem uh_p2p_side {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] {k : ℕ} (hs : ∀ u v, adj u v ↔ adj v u) (hc : ConnAvoid adj k)
    {F L C R : Finset W} (hpart : IsPart3 (Finset.univ \ F) L C R)
    (hk : (F ∪ inNb adj (R ∪ C) L).card ≤ k) (hL : L.Nonempty) :
    R ∪ C ⊆ inNb adj (R ∪ C) L := by
  obtain ⟨x, hx⟩ := hL
  have hcov := rd_part3_cover hpart
  have hdis := rd_part3_disj hpart
  have hxS : x ∉ F ∪ inNb adj (R ∪ C) L := by
    simp only [Finset.mem_union, mem_inNb, not_or]
    refine ⟨(hcov x).1 (Or.inl hx), fun h => ?_⟩
    rcases h.1 with h | h
    · exact (hdis x).2.1 hx h
    · exact (hdis x).1 hx h
  have hcl : ∀ a b, a ∈ L → adj a b → b ∉ F ∪ inNb adj (R ∪ C) L → b ∈ L := by
    intro a b ha hab hb
    simp only [Finset.mem_union, not_or] at hb
    obtain ⟨hbF, hbP⟩ := hb
    rcases (hcov b).2 hbF with h | h | h
    · exact h
    · exact absurd (mem_inNb.2 ⟨Finset.mem_union_right _ h, a, ha, (hs a b).1 hab⟩) hbP
    · exact absurd (mem_inNb.2 ⟨Finset.mem_union_left _ h, a, ha, (hs a b).1 hab⟩) hbP
  intro z hz
  have hzF : z ∉ F := by
    rcases Finset.mem_union.1 hz with h | h
    · exact (hcov z).1 (Or.inr (Or.inr h))
    · exact (hcov z).1 (Or.inr (Or.inl h))
  have hzL : z ∉ L := by
    intro h
    rcases Finset.mem_union.1 hz with h' | h'
    · exact (hdis z).2.1 h h'
    · exact (hdis z).1 h h'
  rcases rd_cover_of_conn adj hc _ (· ∈ L) hk hx hxS hcl z with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact absurd h hzF
    · exact h
  · exact absurd h hzL

/-- Converse of Theorem 4.1: a symmetric digraph with at least `3f + 1` nodes that stays
connected after removing any `2f` nodes satisfies the point-to-point condition. -/
theorem p2p_of_connAvoid {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u)
    (hn : 3 * f + 1 ≤ Fintype.card W) (hc : ConnAvoid adj (2 * f)) : P2PCond adj f := by
  intro F hF L C R hpart
  rcases Finset.eq_empty_or_nonempty L with hL | hL
  · exact Or.inl (Or.inl hL)
  rcases Finset.eq_empty_or_nonempty R with hR | hR
  · exact Or.inr (Or.inl hR)
  by_cases hP : f + 1 ≤ (inNb adj (R ∪ C) L).card
  · exact Or.inl (Or.inr hP)
  by_cases hQ : f + 1 ≤ (inNb adj (L ∪ C) R).card
  · exact Or.inr (Or.inr hQ)
  exfalso
  have hk1 : (F ∪ inNb adj (R ∪ C) L).card ≤ 2 * f :=
    le_trans (Finset.card_union_le _ _) (by omega)
  have hk2 : (F ∪ inNb adj (L ∪ C) R).card ≤ 2 * f :=
    le_trans (Finset.card_union_le _ _) (by omega)
  have h1 := uh_p2p_side adj hs hc hpart hk1 hL
  have h2 := uh_p2p_side adj hs hc (rd_part3_swap hpart) hk2 hR
  have hcov := rd_part3_cover hpart
  have hsub : (Finset.univ : Finset W) ⊆ F ∪ ((L ∪ C) ∪ (R ∪ C)) := by
    intro v _
    by_cases hv : v ∈ F
    · exact Finset.mem_union_left _ hv
    · have := (hcov v).2 hv
      simp only [Finset.mem_union]
      tauto
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le F ((L ∪ C) ∪ (R ∪ C))
  have c3 := Finset.card_union_le (L ∪ C) (R ∪ C)
  have c4 := Finset.card_le_card h1
  have c5 := Finset.card_le_card h2
  rw [Finset.card_univ] at c1
  omega

/-- The point-to-point condition for a symmetric digraph implies that removing any `2f` nodes
keeps it connected: otherwise split a disconnecting set into `F` and `C` of at most `f` nodes
each, and take `L` to be one remaining component. -/
theorem connAvoid_of_p2p {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u) (h : P2PCond adj f) :
    ConnAvoid adj (2 * f) := by
  classical
  intro S hS u v hu hv
  by_contra hne
  let r : W → W → Prop := fun x y => adj x y ∧ x ∉ S ∧ y ∉ S
  obtain ⟨L, hL⟩ : ∃ L : Finset W, ∀ y, y ∈ L ↔ y ∉ S ∧ Relation.ReflTransGen r u y :=
    ⟨Finset.univ.filter (fun y => y ∉ S ∧ Relation.ReflTransGen r u y), by simp⟩
  obtain ⟨F, hFS, hFc⟩ :=
    Finset.exists_subset_card_eq (show min f S.card ≤ S.card from min_le_right _ _)
  have hCc : (S \ F).card ≤ f := by
    rw [Finset.card_sdiff_of_subset hFS]
    omega
  obtain ⟨R, hR⟩ : ∃ R : Finset W, ∀ y, y ∈ R ↔ y ∉ S ∧ y ∉ L :=
    ⟨Finset.univ.filter (fun y => y ∉ S ∧ y ∉ L), by simp⟩
  have hpart : IsPart3 (Finset.univ \ F) L (S \ F) R := by
    refine rd_part3_of_mem fun y => ?_
    have h1 := hL y
    have h2 := hR y
    have h3 : y ∈ F → y ∈ S := fun hy => hFS hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcl : ∀ x y, x ∈ L → adj x y → y ∉ S → y ∈ L := by
    intro x y hx hxy hy
    have hx' := (hL x).1 hx
    exact (hL y).2 ⟨hy, hx'.2.tail ⟨hxy, hx'.1, hy⟩⟩
  have huL : u ∈ L := (hL u).2 ⟨hu, Relation.ReflTransGen.refl⟩
  have hvR : v ∈ R := (hR v).2 ⟨hv, fun h' => hne ((hL v).1 h').2⟩
  have hP : inNb adj (R ∪ S \ F) L ⊆ S \ F := by
    intro z hz
    obtain ⟨hz, x, hx, hzx⟩ := mem_inNb.1 hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exfalso
      have hz' := (hR z).1 hz
      exact hz'.2 (hcl x z hx ((hs z x).1 hzx) hz'.1)
    · exact hz
  have hQ : inNb adj (L ∪ S \ F) R ⊆ S \ F := by
    intro z hz
    obtain ⟨hz, y, hy, hzy⟩ := mem_inNb.1 hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exfalso
      have hy' := (hR y).1 hy
      exact hy'.2 (hcl z y hz hzy hy'.1)
    · exact hz
  rcases h F (by omega) L (S \ F) R hpart with h' | h'
  · rcases h' with h' | h'
    · rw [h'] at huL
      simp at huL
    · have := Finset.card_le_card hP
      omega
  · rcases h' with h' | h'
    · rw [h'] at hvR
      simp at hvR
    · have := Finset.card_le_card hQ
      omega

/-- The point-to-point condition forces at least `3f + 1` nodes once there are two nodes (or
fewer than `f + 1` faults to place): split the nodes into `L` and `R` of at most `f` nodes each,
and declare the rest faulty. -/
theorem card_of_p2p {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hV : f < Fintype.card W ∨ 2 ≤ Fintype.card W)
    (h : P2PCond adj f) : 3 * f + 1 ≤ Fintype.card W := by
  by_contra hlt
  have hn2 : 2 ≤ Fintype.card W := by omega
  obtain ⟨L, -, hLc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W))
    (n := min f (Fintype.card W - 1)) (by rw [Finset.card_univ]; omega)
  have hcL : (Finset.univ \ L).card = Fintype.card W - L.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨R, hRs, hRc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ L)
    (n := min f (Fintype.card W - L.card)) (by rw [hcL]; omega)
  have hFc : ((Finset.univ \ L) \ R).card ≤ f := by
    rw [Finset.card_sdiff_of_subset hRs, hcL]
    omega
  have hpart : IsPart3 (Finset.univ \ ((Finset.univ \ L) \ R)) L ∅ R := by
    refine rd_part3_of_mem fun y => ?_
    have := @hRs y
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty] at this ⊢
    tauto
  have hLne : L ≠ ∅ := by
    intro h0
    rw [h0, Finset.card_empty] at hLc
    omega
  have hRne : R ≠ ∅ := by
    intro h0
    rw [h0, Finset.card_empty] at hRc
    omega
  rcases h _ hFc L ∅ R hpart with h' | h'
  · rcases h' with h' | h'
    · exact hLne h'
    · have := Finset.card_le_card (rd_inNb_subset adj (R ∪ ∅) L)
      rw [Finset.union_empty] at this h'
      omega
  · rcases h' with h' | h'
    · exact hRne h'
    · have := Finset.card_le_card (rd_inNb_subset adj (L ∪ ∅) R)
      rw [Finset.union_empty] at this h'
      omega

/-- **Theorem 4.1 (undirected point-to-point networks).** For a symmetric digraph, the
point-to-point condition holds exactly when there are at least `3f + 1` nodes and removing any
`2f` nodes keeps the graph connected (the graph is complete or `(2f + 1)`-connected). The paper
states this without the hypothesis `f < n ∨ 2 ≤ n` (with `n` the number of nodes); it fails for
`n = 0` and for `n = 1` with `f ≥ 1`, where the point-to-point condition holds vacuously.
Exhaustive search over all symmetric digraphs with `n ≤ 5` and `f ≤ 2` finds no other
counterexample. -/
theorem p2p_iff_connAvoid {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u)
    (hV : f < Fintype.card W ∨ 2 ≤ Fintype.card W) :
    P2PCond adj f ↔ 3 * f + 1 ≤ Fintype.card W ∧ ConnAvoid adj (2 * f) :=
  ⟨fun h => ⟨card_of_p2p adj f hV h, connAvoid_of_p2p adj f hs h⟩,
    fun h => p2p_of_connAvoid adj f hs h.1 h.2⟩

/-- Theorems A.2 and 4.1 combined: a hypergraph in which every channel has one receiver and
every link is bidirectional satisfies condition LCR-hyper exactly when it has at least `3f + 1`
nodes and stays connected after removing any `2f` nodes (under the same boundary hypothesis as
`p2p_iff_connAvoid`). -/
theorem lcrHyper_iff_connAvoid_p2p {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : DHyp V E) (f : ℕ) (h1 : ∀ e, (G.tail e).card = 1)
    (hs : ∀ u v, G.Adj u v ↔ G.Adj v u) (hV : f < Fintype.card V ∨ 2 ≤ Fintype.card V) :
    G.LCRHyper f ↔ 3 * f + 1 ≤ Fintype.card V ∧ ConnAvoid G.Adj (2 * f) :=
  (lcrHyper_iff_p2p G f h1).trans (p2p_iff_connAvoid G.Adj f hs hV)

end ReductionP2P

section ReductionLocal

/-- The local broadcast condition for a digraph `adj` and fault bound `f`: for every set `F` of
at most `f` nodes, `adj` satisfies the left-centre-right condition on all nodes with `F`
distinguished. -/
def LocalCond {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop) [DecidableRel adj]
    (f : ℕ) : Prop :=
  ∀ F : Finset W, F.card ≤ f → DLCR adj Finset.univ F f

/-- Condition LCR-hyper implies the local broadcast condition for every directed hypergraph. -/
theorem localCond_of_lcrHyper {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : DHyp V E) (f : ℕ) (h : G.LCRHyper f) : LocalCond G.Adj f :=
  fun F hF => G.dlcr_of_lcrWith f F (h F hF)

/-- The local broadcast condition implies condition LCR-hyper when every node sends on exactly
one channel. In a split hypergraph only one copy of a split node owns that channel; the other
copy has no out-neighbours, so the partition can be read off the owning copies. -/
theorem lcrHyper_of_localCond {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : DHyp V E) (f : ℕ) (h1 : ∀ u, ∃! e, G.head e = u) (h : LocalCond G.Adj f) :
    G.LCRHyper f := by
  intro F hF X hX a L' C' R' hpart
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  let b : V → Bool := fun v => decide (v ∈ X ∧ ∃ e, G.head e = v ∧ a e = true)
  have hb : ∀ e, (if G.head e ∈ X then a e else false) = b (G.head e) := by
    intro e
    by_cases hx : G.head e ∈ X
    · simp only [hx, ↓reduceIte]
      cases hae : a e
      · symm
        simp only [b, decide_eq_false_iff_not, not_and, not_exists]
        intro _ e' he' hae'
        obtain ⟨e0, -, hu⟩ := h1 (G.head e)
        have : e' = e := (hu e' he').trans (hu e rfl).symm
        rw [this, hae] at hae'
        exact Bool.false_ne_true hae'
      · symm
        simp only [b, decide_eq_true_eq]
        exact ⟨hx, e, rfl, hae⟩
    · simp only [hx, ↓reduceIte]
      symm
      simp [b, hx]
  have hbX : ∀ v, v ∉ X → b v = false := by
    intro v hv
    simp [b, hv]
  have hsplit : ∀ p, p ∈ DHyp.splitNodes X ↔ p ∈ L' ∨ p ∈ C' ∨ p ∈ R' := by
    intro p
    rw [← hU]
    simp only [Finset.mem_union]
    tauto
  have hin : ∀ v, (v, b v) ∈ L' ∨ (v, b v) ∈ C' ∨ (v, b v) ∈ R' := by
    intro v
    rw [← hsplit]
    by_cases hv : v ∈ X
    · simp [DHyp.splitNodes, hv]
    · simp [DHyp.splitNodes, hbX v hv]
  let L : Finset V := Finset.univ.filter (fun v => (v, b v) ∈ L')
  let C : Finset V := Finset.univ.filter (fun v => (v, b v) ∈ C')
  let R : Finset V := Finset.univ.filter (fun v => (v, b v) ∈ R')
  have hpart : IsPart3 Finset.univ L C R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext v
      have := hin v
      simp only [L, C, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [L, C, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hLC hv hv'
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hLR hv hv'
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      exact Finset.disjoint_left.1 hCR hv hv'
  -- Nodes of `Z' \ F'` are unsplit copies of nodes outside `F` whose class is `Z'`.
  have hproj : ∀ Z' : Finset (V × Bool), (∀ p ∈ Z', p ∈ DHyp.splitNodes X) →
      (Finset.univ.filter (fun v => (v, b v) ∈ Z')) \ F = ∅ → Z' \ DHyp.splitF X F = ∅ := by
    intro Z' hZ' he
    ext ⟨w, c⟩
    simp only [Finset.mem_sdiff, DHyp.splitF, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_and]
    intro hp hnot
    have hs := hZ' _ hp
    have hwF := hnot hs
    have hwX : w ∉ X := fun h' => hwF (hX h')
    have hc : c = false := by
      simp only [DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with hs | hs
      · exact hs
      · exact absurd hs hwX
    subst hc
    have : w ∈ (Finset.univ.filter (fun v => (v, b v) ∈ Z')) \ F := by
      simp [hbX w hwX, hp, hwF]
    rw [he] at this
    simp at this
  -- Counted in-neighbours in `G` map to counted in-neighbours in the split hypergraph.
  have hcnt : ∀ (Y Z : Finset V) (Y' Z' : Finset (V × Bool)),
      (∀ v ∈ Y, (v, b v) ∈ Y') → (∀ v ∈ Z, v ∉ F → (v, false) ∈ Z') →
      (inNb G.Adj Y (Z \ F)).card ≤ (inNb (G.split X a).Adj Y' (Z' \ DHyp.splitF X F)).card := by
    intro Y Z Y' Z' hY hZ
    refine Finset.card_le_card_of_injOn (fun v => (v, b v)) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, mem_inNb] at hv ⊢
      obtain ⟨hvY, w, hwZ, e, he, hw⟩ := hv
      rw [Finset.mem_sdiff] at hwZ
      refine ⟨hY v hvY, (w, false), ?_, ?_⟩
      · simp [DHyp.splitF, hZ w hwZ.1 hwZ.2, hwZ.2]
      · rw [rd_split_adj_iff]
        exact ⟨e, by rw [hb e, he], Or.inl rfl, hw⟩
    · intro v _ w _ hvw
      exact congrArg Prod.fst hvw
  have hmemZ : ∀ (Z' : Finset (V × Bool)) (v : V), v ∈ Finset.univ.filter
      (fun v => (v, b v) ∈ Z') → v ∉ F → (v, false) ∈ Z' := by
    intro Z' v hv hvF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rwa [hbX v (fun h' => hvF (hX h'))] at hv
  have hmemY : ∀ (Y' Z' : Finset (V × Bool)) (v : V),
      v ∈ (Finset.univ.filter (fun v => (v, b v) ∈ Y')) ∪
        Finset.univ.filter (fun v => (v, b v) ∈ Z') → (v, b v) ∈ Y' ∪ Z' := by
    intro Y' Z' v hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv
  rcases h F hF L C R hpart with h' | h'
  · left
    rcases h' with h' | h'
    · exact Or.inl (hproj R' (fun p hp => (hsplit p).2 (Or.inr (Or.inr hp))) h')
    · exact Or.inr (le_trans h' (hcnt _ _ _ _ (hmemY L' C') (hmemZ R')))
  · right
    rcases h' with h' | h'
    · exact Or.inl (hproj L' (fun p hp => (hsplit p).2 (Or.inl hp)) h')
    · exact Or.inr (le_trans h' (hcnt _ _ _ _ (hmemY R' C') (hmemZ L')))

/-- **Theorem B.2.** When every node sends on exactly one channel (the local broadcast model),
condition LCR-hyper is equivalent to the local broadcast condition. -/
theorem lcrHyper_iff_localCond {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : DHyp V E) (f : ℕ) (h1 : ∀ u, ∃! e, G.head e = u) :
    G.LCRHyper f ↔ LocalCond G.Adj f :=
  ⟨localCond_of_lcrHyper G f, lcrHyper_of_localCond G f h1⟩

/-- The degree of `v` in the digraph `adj`: the number of nodes `w ≠ v` with `adj v w`. -/
def nbrDegree {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop) [DecidableRel adj]
    (v : W) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ v ∧ adj v w)).card

/-- One side of the converse of Theorem 4.2. Let `(L, C, R)` partition all nodes, and suppose
that both `L ∪ C →_adj R \ F` and `R ∪ C →_adj L \ F` fail, with counted sets
`P = Γ(L ∪ C, R \ F)` and `Q = Γ(R ∪ C, L \ F)`. If `K = (L ∩ F) ∪ Q` has at most `k` nodes and
removing `k` nodes keeps the graph connected, then `K` cannot cut `L \ F` off, so `R ⊆ Q`; but
then a node `r ∈ R \ F` has all its neighbours in `(P ∪ Q) \ {r}`, contradicting degree `2f`. -/
theorem lb_side {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] {f k : ℕ} (hs : ∀ u v, adj u v ↔ adj v u)
    (hd : ∀ v, 2 * f ≤ nbrDegree adj v) (hc : ConnAvoid adj k) {F L C R : Finset W}
    (hpart : IsPart3 Finset.univ L C R)
    (hk : ((L ∩ F) ∪ inNb adj (R ∪ C) (L \ F)).card ≤ k)
    (hL : (L \ F).Nonempty) (hR : (R \ F).Nonempty)
    (hP : (inNb adj (L ∪ C) (R \ F)).card ≤ f) (hQ : (inNb adj (R ∪ C) (L \ F)).card ≤ f) :
    False := by
  obtain ⟨x, hx⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have hdis := rd_part3_disj hpart
  have hcov : ∀ v, v ∈ L ∨ v ∈ C ∨ v ∈ R := by
    intro v
    have := congrArg (v ∈ ·) hpart.1
    simp only [Finset.mem_union, Finset.mem_univ, eq_iff_iff, iff_true] at this
    tauto
  have hxK : x ∉ (L ∩ F) ∪ inNb adj (R ∪ C) (L \ F) := by
    have hx' := Finset.mem_sdiff.1 hx
    simp only [Finset.mem_union, Finset.mem_inter, not_or, mem_inNb]
    refine ⟨fun h => hx'.2 h.2, fun h => ?_⟩
    rcases h.1 with h | h
    · exact (hdis x).2.1 hx'.1 h
    · exact (hdis x).1 hx'.1 h
  have hcl : ∀ a b, a ∈ L \ F → adj a b → b ∉ (L ∩ F) ∪ inNb adj (R ∪ C) (L \ F) →
      b ∈ L \ F := by
    intro a b ha hab hb
    simp only [Finset.mem_union, Finset.mem_inter, not_or] at hb
    obtain ⟨hbLF, hbQ⟩ := hb
    rcases hcov b with h | h | h
    · exact Finset.mem_sdiff.2 ⟨h, fun h' => hbLF ⟨h, h'⟩⟩
    · exact absurd (mem_inNb.2 ⟨Finset.mem_union_right _ h, a, ha, (hs a b).1 hab⟩) hbQ
    · exact absurd (mem_inNb.2 ⟨Finset.mem_union_left _ h, a, ha, (hs a b).1 hab⟩) hbQ
  have hRQ : ∀ z, z ∈ R → z ∈ inNb adj (R ∪ C) (L \ F) := by
    intro z hz
    have hzL : z ∉ L := fun h => (hdis z).2.1 h hz
    rcases rd_cover_of_conn adj hc _ (· ∈ L \ F) hk hx hxK hcl z with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd (Finset.mem_inter.1 h).1 hzL
      · exact h
    · exact absurd (Finset.mem_sdiff.1 h).1 hzL
  have hrR := (Finset.mem_sdiff.1 hr).1
  have hsub : Finset.univ.filter (fun w => w ≠ r ∧ adj r w) ⊆
      (inNb adj (L ∪ C) (R \ F) ∪ inNb adj (R ∪ C) (L \ F)).erase r := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine Finset.mem_erase.2 ⟨hw.1, ?_⟩
    rcases hcov w with h | h | h
    · exact Finset.mem_union_left _
        (mem_inNb.2 ⟨Finset.mem_union_left _ h, r, hr, (hs r w).1 hw.2⟩)
    · exact Finset.mem_union_left _
        (mem_inNb.2 ⟨Finset.mem_union_right _ h, r, hr, (hs r w).1 hw.2⟩)
    · exact Finset.mem_union_right _ (hRQ w h)
  have c1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_union_right _ (hRQ r hrR))] at c1
  have c2 := Finset.card_union_le (inNb adj (L ∪ C) (R \ F)) (inNb adj (R ∪ C) (L \ F))
  have c3 := hd r
  have c4 := Finset.card_pos.2 ⟨r, Finset.mem_union_right
    (inNb adj (L ∪ C) (R \ F)) (hRQ r hrR)⟩
  unfold nbrDegree at c3
  omega

/-- Converse of Theorem 4.2: a symmetric digraph in which every node has degree at least `2f`
and which stays connected after removing any `⌊3f/2⌋` nodes satisfies the local broadcast
condition. -/
theorem localCond_of_degree_connAvoid {W : Type} [DecidableEq W] [Fintype W]
    (adj : W → W → Prop) [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u)
    (hd : ∀ v, 2 * f ≤ nbrDegree adj v) (hc : ConnAvoid adj (3 * f / 2)) :
    LocalCond adj f := by
  intro F hF L C R hpart
  rcases Finset.eq_empty_or_nonempty (R \ F) with hR | hR
  · exact Or.inl (Or.inl hR)
  rcases Finset.eq_empty_or_nonempty (L \ F) with hL | hL
  · exact Or.inr (Or.inl hL)
  by_cases hP : f + 1 ≤ (inNb adj (L ∪ C) (R \ F)).card
  · exact Or.inl (Or.inr hP)
  by_cases hQ : f + 1 ≤ (inNb adj (R ∪ C) (L \ F)).card
  · exact Or.inr (Or.inr hQ)
  exfalso
  have hLR : (L ∩ F).card + (R ∩ F).card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_union.1 hv with h | h
      · exact (Finset.mem_inter.1 h).2
      · exact (Finset.mem_inter.1 h).2
    · exact Finset.disjoint_left.2 fun _ hv hv' =>
        Finset.disjoint_left.1 hpart.2.2.1 (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hv').1
  have c1 := Finset.card_union_le (L ∩ F) (inNb adj (R ∪ C) (L \ F))
  have c2 := Finset.card_union_le (R ∩ F) (inNb adj (L ∪ C) (R \ F))
  by_cases hk : ((L ∩ F) ∪ inNb adj (R ∪ C) (L \ F)).card ≤ 3 * f / 2
  · exact lb_side adj hs hd hc hpart hk hL hR (by omega) (by omega)
  · exact lb_side adj hs hd hc (rd_part3_swap hpart) (by omega) hR hL (by omega) (by omega)

/-- The local broadcast condition forces every node to have degree at least `2f` once there are
at least two nodes: for a node `v` of smaller degree, declare faulty a set `A` of at most `f - 1`
neighbours of `v`, and take `L = {v} ∪ A`, `C = ∅`, and `R` the other nodes. -/
theorem degree_of_localCond {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u)
    (hV : Fintype.card W = 1 → f = 0) (h : LocalCond adj f) (v : W) :
    2 * f ≤ nbrDegree adj v := by
  by_contra hlt
  have hf : f ≠ 0 := by
    intro h0
    rw [h0] at hlt
    omega
  have hn1 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.2 ⟨v⟩
  have hn2 : 2 ≤ Fintype.card W := by
    rcases Nat.lt_or_ge (Fintype.card W) 2 with h' | h'
    · exact absurd (hV (by omega)) hf
    · exact h'
  obtain ⟨N, hN⟩ : ∃ N : Finset W, ∀ w, w ∈ N ↔ w ≠ v ∧ adj v w :=
    ⟨Finset.univ.filter (fun w => w ≠ v ∧ adj v w), by simp⟩
  have hNd : N.card = nbrDegree adj v := by
    unfold nbrDegree
    congr 1
    ext w
    simp [hN]
  rw [← hNd] at hlt
  have hNn : N.card ≤ Fintype.card W - 1 := by
    have hsub : N ⊆ Finset.univ.erase v :=
      fun w hw => Finset.mem_erase.2 ⟨((hN w).1 hw).1, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
  obtain ⟨A, hAN, hAc⟩ := Finset.exists_subset_card_eq (s := N)
    (n := min (f - 1) (min N.card (Fintype.card W - 2))) (by omega)
  have hvA : v ∉ A := fun h' => ((hN v).1 (hAN h')).1 rfl
  obtain ⟨R, hR⟩ : ∃ R : Finset W, ∀ w, w ∈ R ↔ w ≠ v ∧ w ∉ A :=
    ⟨Finset.univ.filter (fun w => w ≠ v ∧ w ∉ A), by simp⟩
  have hpart : IsPart3 Finset.univ (insert v A) ∅ R := by
    refine rd_part3_of_mem fun w => ?_
    have := hR w
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.notMem_empty,
      false_or, not_false_eq_true, implies_true, true_and, IsEmpty.forall_iff]
    by_cases hw : w = v
    · subst hw
      tauto
    · tauto
  have hRe : R = Finset.univ \ insert v A := by
    ext w
    rw [hR w]
    simp
  have hRc : R.card = Fintype.card W - (A.card + 1) := by
    rw [hRe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hvA]
  have hRA : R \ A = R := by
    ext w
    rw [Finset.mem_sdiff, hR w]
    tauto
  have hLA : insert v A \ A = {v} := by
    ext w
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, hvA⟩
  rcases h A (by omega) (insert v A) ∅ R hpart with h' | h'
  · rcases h' with h' | h'
    · rw [hRA] at h'
      rw [h', Finset.card_empty] at hRc
      omega
    · have := Finset.card_le_card (rd_inNb_subset adj (insert v A ∪ ∅) (R \ A))
      rw [Finset.union_empty, Finset.card_insert_of_notMem hvA] at this
      rw [Finset.union_empty] at h'
      omega
  · rcases h' with h' | h'
    · rw [hLA] at h'
      exact Finset.singleton_ne_empty v h'
    · have hsub : inNb adj (R ∪ ∅) (insert v A \ A) ⊆ N \ A := by
        intro z hzm
        obtain ⟨hz, y, hy, hzy⟩ := mem_inNb.1 hzm
        rw [hLA, Finset.mem_singleton] at hy
        rw [hy] at hzy
        rw [Finset.union_empty] at hz
        have hz' := (hR z).1 hz
        exact Finset.mem_sdiff.2 ⟨(hN z).2 ⟨hz'.1, (hs _ _).1 hzy⟩, hz'.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hAN] at this
      omega

/-- The local broadcast condition for a symmetric digraph implies that removing any `⌊3f/2⌋`
nodes keeps it connected: split a disconnecting set into three parts `X₁, X₂, X₃` whose pairwise
sizes add up to at most `f`, declare `X₂ ∪ X₃` faulty, and put `X₂` with one side, `X₃` with the
other, and `X₁` in the centre. -/
theorem connAvoid_of_localCond {W : Type} [DecidableEq W] [Fintype W] (adj : W → W → Prop)
    [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u) (h : LocalCond adj f) :
    ConnAvoid adj (3 * f / 2) := by
  classical
  intro S hS u v hu hv
  by_contra hne
  let r : W → W → Prop := fun x y => adj x y ∧ x ∉ S ∧ y ∉ S
  obtain ⟨A, hA⟩ : ∃ A : Finset W, ∀ y, y ∈ A ↔ y ∉ S ∧ Relation.ReflTransGen r u y :=
    ⟨Finset.univ.filter (fun y => y ∉ S ∧ Relation.ReflTransGen r u y), by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset W, ∀ y, y ∈ B ↔ y ∉ S ∧ y ∉ A :=
    ⟨Finset.univ.filter (fun y => y ∉ S ∧ y ∉ A), by simp⟩
  obtain ⟨X2, hX2S, hX2c⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := S.card / 3) (by omega)
  obtain ⟨X3, hX3S, hX3c⟩ := Finset.exists_subset_card_eq (s := S \ X2)
    (n := (S.card + 1) / 3) (by rw [Finset.card_sdiff_of_subset hX2S]; omega)
  have hX1c : ((S \ X2) \ X3).card = S.card - S.card / 3 - (S.card + 1) / 3 := by
    rw [Finset.card_sdiff_of_subset hX3S, Finset.card_sdiff_of_subset hX2S, hX2c, hX3c]
  have h2 : ∀ y, y ∈ X2 → y ∈ S := fun y hy => hX2S hy
  have h3 : ∀ y, y ∈ X3 → y ∈ S ∧ y ∉ X2 := fun y hy => Finset.mem_sdiff.1 (hX3S hy)
  have hFc : (X2 ∪ X3).card ≤ f := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.2 fun y hy hy' => (h3 y hy').2 hy)]
    omega
  have hpart : IsPart3 Finset.univ (A ∪ X2) ((S \ X2) \ X3) (B ∪ X3) := by
    refine rd_part3_of_mem fun y => ?_
    have hAy := hA y
    have hBy := hB y
    have h2y := h2 y
    have h3y := h3 y
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hyS : y ∈ S
      · by_cases hy2 : y ∈ X2
        · exact Or.inl (Or.inr hy2)
        · by_cases hy3 : y ∈ X3
          · exact Or.inr (Or.inr (Or.inr hy3))
          · exact Or.inr (Or.inl ⟨⟨hyS, hy2⟩, hy3⟩)
      · by_cases hyA : y ∈ A
        · exact Or.inl (Or.inl hyA)
        · exact Or.inr (Or.inr (Or.inl (hBy.2 ⟨hyS, hyA⟩)))
    · rintro (hy | hy) ⟨⟨hyS, hy2⟩, -⟩
      · exact (hAy.1 hy).1 hyS
      · exact hy2 hy
    · rintro (hy | hy) (hy' | hy')
      · exact (hBy.1 hy').2 hy
      · exact (hAy.1 hy).1 (h3y hy').1
      · exact (hBy.1 hy').1 (h2y hy)
      · exact (h3y hy').2 hy
    · rintro ⟨⟨hyS, -⟩, hy3⟩ (hy' | hy')
      · exact (hBy.1 hy').1 hyS
      · exact hy3 hy'
  have hcl : ∀ x y, x ∈ A → adj x y → y ∉ S → y ∈ A := by
    intro x y hx hxy hy
    have hx' := (hA x).1 hx
    exact (hA y).2 ⟨hy, hx'.2.tail ⟨hxy, hx'.1, hy⟩⟩
  have hLF : ∀ y, y ∈ (A ∪ X2) \ (X2 ∪ X3) ↔ y ∈ A := by
    intro y
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
    constructor
    · rintro ⟨hy | hy, hy2, -⟩
      · exact hy
      · exact absurd hy hy2
    · intro hy
      have hyS := ((hA y).1 hy).1
      exact ⟨Or.inl hy, fun h' => hyS (h2 y h'), fun h' => hyS (h3 y h').1⟩
  have hRF : ∀ y, y ∈ (B ∪ X3) \ (X2 ∪ X3) ↔ y ∈ B := by
    intro y
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
    constructor
    · rintro ⟨hy | hy, -, hy3⟩
      · exact hy
      · exact absurd hy hy3
    · intro hy
      have hyS := ((hB y).1 hy).1
      exact ⟨Or.inl hy, fun h' => hyS (h2 y h'), fun h' => hyS (h3 y h').1⟩
  have huA : u ∈ A := (hA u).2 ⟨hu, Relation.ReflTransGen.refl⟩
  have hvB : v ∈ B := (hB v).2 ⟨hv, fun h' => hne ((hA v).1 h').2⟩
  have hP : inNb adj ((A ∪ X2) ∪ (S \ X2) \ X3) ((B ∪ X3) \ (X2 ∪ X3)) ⊆ X2 ∪ (S \ X2) \ X3 := by
    intro z hz
    obtain ⟨hz, y, hy, hzy⟩ := mem_inNb.1 hz
    have hy' := (hB y).1 ((hRF y).1 hy)
    simp only [Finset.mem_union] at hz ⊢
    rcases hz with (hz | hz) | hz
    · exact absurd (hcl z y hz hzy hy'.1) hy'.2
    · exact Or.inl hz
    · exact Or.inr hz
  have hQ : inNb adj ((B ∪ X3) ∪ (S \ X2) \ X3) ((A ∪ X2) \ (X2 ∪ X3)) ⊆ X3 ∪ (S \ X2) \ X3 := by
    intro z hz
    obtain ⟨hz, y, hy, hzy⟩ := mem_inNb.1 hz
    have hy' := (hLF y).1 hy
    simp only [Finset.mem_union] at hz ⊢
    rcases hz with (hz | hz) | hz
    · have hz' := (hB z).1 hz
      exact absurd (hcl y z hy' ((hs z y).1 hzy) hz'.1) hz'.2
    · exact Or.inl hz
    · exact Or.inr hz
  have c3 := Finset.card_union_le X2 ((S \ X2) \ X3)
  have c4 := Finset.card_union_le X3 ((S \ X2) \ X3)
  rcases h _ hFc _ _ _ hpart with h' | h'
  · rcases h' with h' | h'
    · have := (hRF v).2 hvB
      rw [h'] at this
      simp at this
    · have := Finset.card_le_card hP
      omega
  · rcases h' with h' | h'
    · have := (hLF u).2 huA
      rw [h'] at this
      simp at this
    · have := Finset.card_le_card hQ
      omega

/-- **Theorem 4.2 (undirected local broadcast networks).** For a symmetric digraph, the local
broadcast condition holds exactly when every node has degree at least `2f` and removing any
`⌊3f/2⌋` nodes keeps the graph connected. The paper states this without the hypothesis
`n = 1 → f = 0` (with `n` the number of nodes); it fails for `n = 1` with `f ≥ 1`, where the
local broadcast condition holds vacuously but the single node has degree `0`. Exhaustive search
over all symmetric digraphs with `n ≤ 5` and `f ≤ 2` finds no other counterexample. -/
theorem localCond_iff_degree_connAvoid {W : Type} [DecidableEq W] [Fintype W]
    (adj : W → W → Prop) [DecidableRel adj] (f : ℕ) (hs : ∀ u v, adj u v ↔ adj v u)
    (hV : Fintype.card W = 1 → f = 0) :
    LocalCond adj f ↔ (∀ v, 2 * f ≤ nbrDegree adj v) ∧ ConnAvoid adj (3 * f / 2) :=
  ⟨fun h => ⟨degree_of_localCond adj f hs hV h, connAvoid_of_localCond adj f hs h⟩,
    fun h => localCond_of_degree_connAvoid adj f hs h.1 h.2⟩

/-- Theorems B.2 and 4.2 combined: a hypergraph in which every node sends on exactly one channel
and every link is bidirectional satisfies condition LCR-hyper exactly when every node has degree
at least `2f` and the graph stays connected after removing any `⌊3f/2⌋` nodes (under the same
boundary hypothesis as `localCond_iff_degree_connAvoid`). -/
theorem lcrHyper_iff_degree_connAvoid {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : DHyp V E) (f : ℕ) (h1 : ∀ u, ∃! e, G.head e = u)
    (hs : ∀ u v, G.Adj u v ↔ G.Adj v u) (hV : Fintype.card V = 1 → f = 0) :
    G.LCRHyper f ↔ (∀ v, 2 * f ≤ nbrDegree G.Adj v) ∧ ConnAvoid G.Adj (3 * f / 2) :=
  (lcrHyper_iff_localCond G f h1).trans (localCond_iff_degree_connAvoid G.Adj f hs hV)

end ReductionLocal


/-! ## Undirected hypergraphs (Theorem 4.3, Appendix C) and the Ravikant et al. counterexample (Appendix F) -/

section UndirectedHypergraphs

variable {V : Type} [DecidableEq V] [Fintype V]

open DHyp (splitNodes splitF)

/-- The channels of an undirected hypergraph `H` (a family of node sets): one directed channel
`(h, u)` for every hyperedge `h ∈ H` and every member `u ∈ h`, which acts as its sender. -/
abbrev UHEdge (H : Finset (Finset V)) : Type :=
  {p : Finset V × V // p.1 ∈ H ∧ p.2 ∈ p.1}

/-- The directed hypergraph of an undirected hypergraph `H`: any member of a hyperedge can send on
it, and all other members receive. The channel `(h, u)` has sender `u` and receivers `h \ {u}`. -/
def undirHyp (H : Finset (Finset V)) : DHyp V (UHEdge H) where
  head e := e.1.2
  tail e := e.1.1.erase e.1.2

omit [Fintype V] in
/-- Two nodes are adjacent in `undirHyp H` iff they are distinct and some hyperedge of `H`
contains both. -/
theorem uh_adj_iff (H : Finset (Finset V)) (u v : V) :
    (undirHyp H).Adj u v ↔ u ≠ v ∧ ∃ h ∈ H, u ∈ h ∧ v ∈ h := by
  simp only [DHyp.Adj]
  constructor
  · rintro ⟨⟨⟨h, w⟩, hh, hw⟩, hu, hv⟩
    simp only [undirHyp] at hu hv
    subst hu
    rw [Finset.mem_erase] at hv
    exact ⟨hv.1.symm, h, hh, hw, hv.2⟩
  · rintro ⟨hne, h, hh, hu, hv⟩
    exact ⟨⟨(h, u), hh, hu⟩, rfl, Finset.mem_erase.2 ⟨hne.symm, hv⟩⟩

omit [Fintype V] in
/-- Adjacency in `undirHyp H` is symmetric. -/
theorem uh_adj_symm (H : Finset (Finset V)) {u v : V} (h : (undirHyp H).Adj u v) :
    (undirHyp H).Adj v u := by
  obtain ⟨hne, e, he, hu, hv⟩ := (uh_adj_iff H u v).1 h
  exact (uh_adj_iff H v u).2 ⟨Ne.symm hne, e, he, hv, hu⟩

/-- Membership in the node set of a split hypergraph. -/
theorem uh_mem_splitNodes {X : Finset V} {p : V × Bool} :
    p ∈ splitNodes X ↔ p.2 = false ∨ p.1 ∈ X := by
  simp [splitNodes]

/-- Adjacency in a split of `undirHyp H`, unfolded. -/
theorem uh_split_adj_iff (H : Finset (Finset V)) (X : Finset V) (a : UHEdge H → Bool)
    (p q : V × Bool) :
    ((undirHyp H).split X a).Adj p q ↔ ∃ e : UHEdge H,
      (e.1.2, if e.1.2 ∈ X then a e else false) = p ∧ q ∈ splitNodes X ∧ q.1 ∈ e.1.1 ∧
        q.1 ≠ e.1.2 := by
  simp only [DHyp.Adj, DHyp.split, undirHyp, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨e, h1, h2, h4, h3⟩
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨e, h1, h2, h4, h3⟩

/-- An unsplit node `(v, false)` (with `v ∉ X`) is adjacent in the split to `q` iff `q` is a node
of the split and `v` is adjacent to `q.1` in `undirHyp H`. -/
theorem uh_split_adj_unsplit (H : Finset (Finset V)) (X : Finset V) (a : UHEdge H → Bool)
    {v : V} (hv : v ∉ X) (q : V × Bool) :
    ((undirHyp H).split X a).Adj (v, false) q ↔ q ∈ splitNodes X ∧ (undirHyp H).Adj v q.1 := by
  rw [uh_split_adj_iff, uh_adj_iff]
  constructor
  · rintro ⟨e, he, hq, hqe, hne⟩
    rw [Prod.mk.injEq] at he
    rw [← he.1]
    exact ⟨hq, Ne.symm hne, e.1.1, e.2.1, e.2.2, hqe⟩
  · rintro ⟨hq, hne, h, hh, hvh, hqh⟩
    refine ⟨⟨(h, v), hh, hvh⟩, ?_, hq, hqh, Ne.symm hne⟩
    simp [hv]

/-- If a split node `(v, b)` with `v ∈ X` is adjacent to `q`, then the witnessing channel has
sender `v`, is assigned to copy `b`, and its hyperedge contains `q.1 ≠ v`. -/
theorem uh_split_adj_split (H : Finset (Finset V)) (X : Finset V) (a : UHEdge H → Bool)
    {v : V} (hv : v ∈ X) (b : Bool) (q : V × Bool)
    (h : ((undirHyp H).split X a).Adj (v, b) q) :
    ∃ e : UHEdge H, e.1.2 = v ∧ a e = b ∧ q.1 ∈ e.1.1 ∧ q.1 ≠ v := by
  obtain ⟨e, he, -, hqe, hne⟩ := (uh_split_adj_iff H X a _ q).1 h
  rw [Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  subst h1
  simp only [hv, ↓reduceIte] at h2
  exact ⟨e, rfl, h2, hqe, hne⟩

/-- The sender copy of a channel `e` of `undirHyp H` in a split is adjacent to every split node
`q` whose original lies in the channel's hyperedge and differs from the sender. -/
theorem uh_split_adj_edge (H : Finset (Finset V)) (X : Finset V) (a : UHEdge H → Bool)
    (e : UHEdge H) (q : V × Bool) (hq : q ∈ splitNodes X) (hqe : q.1 ∈ e.1.1)
    (hne : q.1 ≠ e.1.2) :
    ((undirHyp H).split X a).Adj (e.1.2, if e.1.2 ∈ X then a e else false) q :=
  (uh_split_adj_iff H X a _ q).2 ⟨e, rfl, hq, hqe, hne⟩

/-- **Cut construction.** Suppose every node lies in `Z ⊆ F` (the nodes to split) or in one of
`P`, `Q`, `K` (with `Z`, `Q`, `K` and `P`, `Q`, `K` pairwise disjoint), where `P \ F` and
`Q \ F` are non-empty, no hyperedge through a node of `Z`
meets both `P \ F` and `Q \ F`, at most `f` nodes of `P ∪ K` are adjacent to `Q \ F`, and at most
`f` nodes of `Q ∪ K` are adjacent to `P \ F`. Then `undirHyp H` violates condition LCR-hyper with
parameter `F`: split every node of `Z`, sending each channel that reaches `P \ F` from its first
copy and every other channel from its second copy, and take `L = P ∪ Z⁰`, `C = K`,
`R = Q ∪ Z¹`. This is the common core of the proofs of Lemmas C.1, C.2, and C.3. -/
theorem uh_not_lcrWith_of_cut (H : Finset (Finset V)) (f : ℕ) (F Z P Q K : Finset V)
    (hZF : Z ⊆ F) (hcov : ∀ v, v ∈ Z ∨ v ∈ P ∨ v ∈ Q ∨ v ∈ K)
    (hZQ : Disjoint Z Q) (hZK : Disjoint Z K) (hPQ : Disjoint P Q)
    (hPK : Disjoint P K) (hQK : Disjoint Q K)
    (hPne : (P \ F).Nonempty) (hQne : (Q \ F).Nonempty)
    (hZe : ∀ z ∈ Z, ∀ h ∈ H, z ∈ h → ∀ x ∈ P \ F, x ∈ h → ∀ y ∈ Q \ F, y ∉ h)
    (hLR : ((P ∪ K).filter (fun u => ∃ w ∈ Q \ F, (undirHyp H).Adj u w)).card ≤ f)
    (hRL : ((Q ∪ K).filter (fun u => ∃ w ∈ P \ F, (undirHyp H).Adj u w)).card ≤ f) :
    ¬ (undirHyp H).LCRWith f F := by
  intro hW
  let a : UHEdge H → Bool := fun e => !decide (∃ x ∈ P \ F, x ∈ e.1.1)
  let L : Finset (V × Bool) :=
    Finset.univ.filter (fun p => p.2 = false ∧ (p.1 ∈ P ∨ p.1 ∈ Z))
  let C : Finset (V × Bool) := Finset.univ.filter (fun p => p.2 = false ∧ p.1 ∈ K)
  let R : Finset (V × Bool) :=
    Finset.univ.filter (fun p => (p.2 = false ∧ p.1 ∈ Q) ∨ (p.2 = true ∧ p.1 ∈ Z))
  have hpart : IsPart3 (splitNodes Z) L C R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨v, b⟩
      have := hcov v
      cases b <;> simp [L, C, R, splitNodes]
      tauto
    · rw [Finset.disjoint_left]
      rintro ⟨v, b⟩ h1 h2
      cases b <;> simp [L, C] at h1 h2
      rcases h1 with h | h
      · exact Finset.disjoint_left.1 hPK h h2
      · exact Finset.disjoint_left.1 hZK h h2
    · rw [Finset.disjoint_left]
      rintro ⟨v, b⟩ h1 h2
      cases b <;> simp [L, R] at h1 h2
      rcases h1 with h | h
      · exact Finset.disjoint_left.1 hPQ h h2
      · exact Finset.disjoint_left.1 hZQ h h2
    · rw [Finset.disjoint_left]
      rintro ⟨v, b⟩ h1 h2
      cases b <;> simp [C, R] at h1 h2
      exact Finset.disjoint_left.1 hQK h2 h1
  have hRF : ∀ p, p ∈ R \ splitF Z F ↔ p.2 = false ∧ p.1 ∈ Q \ F := by
    rintro ⟨v, b⟩
    have hzf : v ∈ Z → v ∈ F := fun h => hZF h
    cases b <;> simp [R, splitF, splitNodes]
    tauto
  have hLF : ∀ p, p ∈ L \ splitF Z F ↔ p.2 = false ∧ p.1 ∈ P \ F := by
    rintro ⟨v, b⟩
    have hzf : v ∈ Z → v ∈ F := fun h => hZF h
    cases b <;> simp [L, splitF, splitNodes]
    tauto
  have h1 : ¬ AdjTo ((undirHyp H).split Z a).Adj f (L ∪ C) (R \ splitF Z F) := by
    rintro (h | h)
    · obtain ⟨q, hq⟩ := hQne
      have hm : (q, false) ∈ R \ splitF Z F := (hRF _).2 ⟨rfl, hq⟩
      rw [h] at hm
      simp at hm
    · have hsub : inNb ((undirHyp H).split Z a).Adj (L ∪ C) (R \ splitF Z F) ⊆
          ((P ∪ K).filter (fun u => ∃ w ∈ Q \ F, (undirHyp H).Adj u w)).image
            (fun v => (v, false)) := by
        rintro ⟨v, b⟩ hp
        rw [mem_inNb] at hp
        obtain ⟨hLC, ⟨y, c⟩, hw, hadj⟩ := hp
        obtain ⟨hc, hy⟩ := (hRF _).1 hw
        simp only at hc hy
        subst hc
        simp only [L, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          at hLC
        have hb : b = false := by tauto
        subst hb
        by_cases hvZ : v ∈ Z
        · obtain ⟨e, he, hae, hye, -⟩ := uh_split_adj_split H Z a hvZ false _ hadj
          simp only [a, Bool.not_eq_false', decide_eq_true_eq] at hae
          obtain ⟨x, hx, hxe⟩ := hae
          have hve : v ∈ e.1.1 := he ▸ e.2.2
          exact absurd hye (hZe v hvZ e.1.1 e.2.1 hve x hx hxe y hy)
        · have hvPK : v ∈ P ∪ K := by
            rw [Finset.mem_union]; tauto
          have hG := ((uh_split_adj_unsplit H Z a hvZ _).1 hadj).2
          exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvPK, y, hy, hG⟩, rfl⟩
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
  have h2 : ¬ AdjTo ((undirHyp H).split Z a).Adj f (R ∪ C) (L \ splitF Z F) := by
    rintro (h | h)
    · obtain ⟨x, hx⟩ := hPne
      have hm : (x, false) ∈ L \ splitF Z F := (hLF _).2 ⟨rfl, hx⟩
      rw [h] at hm
      simp at hm
    · have hsub : inNb ((undirHyp H).split Z a).Adj (R ∪ C) (L \ splitF Z F) ⊆
          ((Q ∪ K).filter (fun u => ∃ w ∈ P \ F, (undirHyp H).Adj u w)).image
            (fun v => (v, false)) := by
        rintro ⟨v, b⟩ hp
        rw [mem_inNb] at hp
        obtain ⟨hRC, ⟨x, c⟩, hw, hadj⟩ := hp
        obtain ⟨hc, hx⟩ := (hLF _).1 hw
        simp only at hc hx
        subst hc
        simp only [R, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          at hRC
        by_cases hvZ : v ∈ Z
        · have hb : b = true := by
            rcases hRC with (⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩
            · exact absurd h (Finset.disjoint_left.1 hZQ hvZ)
            · exact h
            · exact absurd h (Finset.disjoint_left.1 hZK hvZ)
          subst hb
          obtain ⟨e, -, hae, hxe, -⟩ := uh_split_adj_split H Z a hvZ true _ hadj
          simp only [a, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
            at hae
          exact absurd hxe (hae x hx)
        · have hb : b = false := by
            rcases hRC with (⟨h, -⟩ | ⟨-, h⟩) | ⟨h, -⟩
            · exact h
            · exact absurd h hvZ
            · exact h
          subst hb
          have hvQK : v ∈ Q ∪ K := by
            rw [Finset.mem_union]; tauto
          have hG := ((uh_split_adj_unsplit H Z a hvZ _).1 hadj).2
          exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvQK, x, hx, hG⟩, rfl⟩
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
  rcases hW Z hZF a L C R hpart with h | h
  · exact h1 h
  · exact h2 h

/-- **Lemma C.1.** If `undirHyp H` satisfies condition LCR-hyper and has at least two nodes, then
`n ≥ 2f + 1`. The paper states this without the hypothesis `2 ≤ n`; it fails for `n = 1`,
`f ≥ 1` (and for `n = 0`), where condition LCR-hyper holds vacuously
(`uh_lcrHyper_of_card_le_one`, `uh_card_guard_needed`). -/
theorem uh_card_of_lcrHyper (H : Finset (Finset V)) (f : ℕ) (h : (undirHyp H).LCRHyper f)
    (hn : 2 ≤ Fintype.card V) : 2 * f + 1 ≤ Fintype.card V := by
  by_contra hlt
  obtain ⟨P, -, hPc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := Fintype.card V / 2) (by rw [Finset.card_univ]; omega)
  have hQc : (Finset.univ \ P).card = Fintype.card V - Fintype.card V / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hPc]
  refine uh_not_lcrWith_of_cut H f ∅ ∅ P (Finset.univ \ P) ∅ (Finset.empty_subset _)
    ?_ (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) Finset.sdiff_disjoint.symm
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) ?_ ?_
    (by simp) ?_ ?_ (h ∅ (by simp))
  · intro v
    by_cases hv : v ∈ P <;> simp [hv]
  · rw [Finset.sdiff_empty, ← Finset.card_pos]; omega
  · rw [Finset.sdiff_empty, ← Finset.card_pos]; omega
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.union_empty]; omega
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.union_empty]; omega

/-- With at most one node, every hypergraph satisfies condition LCR-hyper for every `f`: two
non-empty sets `L \ F'` and `R \ F'` would need two distinct unsplit nodes. -/
theorem uh_lcrHyper_of_card_le_one (H : Finset (Finset V)) (f : ℕ)
    (hn : Fintype.card V ≤ 1) : (undirHyp H).LCRHyper f := by
  intro F _ X hX a L C R hpart
  by_cases hR : R \ splitF X F = ∅
  · exact Or.inl (Or.inl hR)
  · refine Or.inr (Or.inl ?_)
    by_contra hL
    obtain ⟨⟨v, b⟩, hvb⟩ := Finset.nonempty_iff_ne_empty.2 hR
    obtain ⟨⟨w, c⟩, hwc⟩ := Finset.nonempty_iff_ne_empty.2 hL
    have hvw : v = w := Fintype.card_le_one_iff.1 hn v w
    subst hvw
    have hfst : ∀ p ∈ splitNodes X, p ∉ splitF X F → p.2 = false := by
      intro p hp hpF
      rw [uh_mem_splitNodes] at hp
      rcases hp with hp | hp
      · exact hp
      · exact absurd (Finset.mem_filter.2 ⟨uh_mem_splitNodes.2 (Or.inr hp), hX hp⟩) hpF
    have hU := hpart.1
    rw [Finset.mem_sdiff] at hvb hwc
    have hvbN : (v, b) ∈ splitNodes X := hU ▸ Finset.mem_union_right _ hvb.1
    have hwcN : (v, c) ∈ splitNodes X := by
      rw [← hU]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hwc.1)
    have hb := hfst _ hvbN hvb.2
    have hc := hfst _ hwcN hwc.2
    simp only at hb hc
    subst hb hc
    exact Finset.disjoint_left.1 hpart.2.2.1 hwc.1 hvb.1

/-- The guard `2 ≤ n` in Lemma C.1 (and in Lemma C.3 and Theorem 4.3) is necessary: on one node
with no hyperedges, condition LCR-hyper holds for `f = 1` but `n ≥ 2f + 1` fails. -/
theorem uh_card_guard_needed :
    (undirHyp (∅ : Finset (Finset (Fin 1)))).LCRHyper 1 ∧ ¬ 2 * 1 + 1 ≤ Fintype.card (Fin 1) :=
  ⟨uh_lcrHyper_of_card_le_one _ _ (by simp), by simp⟩

/-- Condition 3 of Theorem 4.3 (the 3-way hyperedge condition): for every `V₁, V₂, V₃` of size
`f` covering all nodes, some hyperedge contains a node `u` only in `V₁`, a node `v` only in `V₂`,
and a node `w` only in `V₃`. -/
def ThreeWayH (H : Finset (Finset V)) (f : ℕ) : Prop :=
  ∀ V₁ V₂ V₃ : Finset V, V₁ ∪ V₂ ∪ V₃ = Finset.univ → V₁.card = f → V₂.card = f →
    V₃.card = f → ∃ u ∈ V₁ \ (V₂ ∪ V₃), ∃ v ∈ V₂ \ (V₁ ∪ V₃), ∃ w ∈ V₃ \ (V₁ ∪ V₂),
      ∃ h ∈ H, u ∈ h ∧ v ∈ h ∧ w ∈ h

/-- If `A`, `B` have size `f`, `A`, `B`, `C` cover all nodes and `n ≥ 2f + 1`, then some node lies
in `C` but in neither `A` nor `B`. -/
theorem uh_sdiff_nonempty (f : ℕ) (hn : 2 * f + 1 ≤ Fintype.card V) (A B C : Finset V)
    (hA : A.card = f) (hB : B.card = f) (hcov : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C) :
    (C \ (A ∪ B)).Nonempty := by
  by_contra hE
  rw [Finset.not_nonempty_iff_eq_empty] at hE
  have hsub : (Finset.univ : Finset V) ⊆ A ∪ B := by
    intro v _
    rcases hcov v with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
    · by_contra hv
      have hm : v ∈ C \ (A ∪ B) := Finset.mem_sdiff.2 ⟨h, hv⟩
      rw [hE] at hm
      simp at hm
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  rw [Finset.card_univ] at this
  omega

/-- **Lemma C.3.** If `undirHyp H` satisfies condition LCR-hyper and has at least two nodes, then
it satisfies the 3-way hyperedge condition. The paper states this without the hypothesis
`2 ≤ n`; it fails for `n = 1, f = 1` and for `n = 0, f = 0`, where condition LCR-hyper holds
(`uh_lcrHyper_of_card_le_one`) but the three sets `Vᵢ \ (Vⱼ ∪ Vₖ)` are empty. -/
theorem uh_threeWay_of_lcrHyper (H : Finset (Finset V)) (f : ℕ)
    (h : (undirHyp H).LCRHyper f) (hn : 2 ≤ Fintype.card V) : ThreeWayH H f := by
  have hc := uh_card_of_lcrHyper H f h hn
  intro V₁ V₂ V₃ hU h1 h2 h3
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hmem : ∀ v, v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ V₃ := by
    intro v
    have hv : v ∈ V₁ ∪ V₂ ∪ V₃ := hU ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    tauto
  have hn2 := uh_sdiff_nonempty f hc V₁ V₃ V₂ h1 h3 (fun v => by have := hmem v; tauto)
  have hn3 := uh_sdiff_nonempty f hc V₁ V₂ V₃ h1 h2 hmem
  refine uh_not_lcrWith_of_cut H f V₁ (V₁ \ (V₂ ∪ V₃)) (V₂ \ V₃) (V₃ \ V₂) (V₂ ∩ V₃)
    Finset.sdiff_subset ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h V₁ h1.le)
  · intro v
    have := hmem v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  iterate 5
    · rw [Finset.disjoint_left]
      intro v
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
  · obtain ⟨x, hx⟩ := hn2
    refine ⟨x, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    tauto
  · obtain ⟨x, hx⟩ := hn3
    refine ⟨x, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    tauto
  · intro z hz e he hze x hx hxe y hy hye
    refine hno z hz x ?_ y ?_ e he hze hxe hye
    · simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
    · simp only [Finset.mem_sdiff, Finset.mem_union] at hy ⊢
      tauto
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_le_card ?_).trans h2.le)
    intro v hv
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hv
    tauto
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_le_card ?_).trans h3.le)
    intro v hv
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hv
    tauto

/-- Condition 2 of Theorem 4.3: deleting any set `S` of at most `2f` nodes leaves every two
remaining nodes joined by a walk of the underlying graph of `undirHyp H` that avoids `S`. This is
equivalent to the paper's "the underlying simple graph is complete or `(2f + 1)`-connected": if
`n ≥ 2f + 2` it is `(2f + 1)`-connectivity, and if `n ≤ 2f + 1` it forces every two nodes to be
adjacent (delete all the other nodes). -/
def ConnAvoidH (H : Finset (Finset V)) (f : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ 2 * f → ∀ u v, u ∉ S → v ∉ S →
    WalkIn (undirHyp H).Adj (Finset.univ \ S) u v

omit [DecidableEq V] [Fintype V] in
/-- A walk inside `M` can be extended by one step to a node of `M`. -/
theorem uh_walkIn_snoc {adj : V → V → Prop} {M : Finset V} {x v w : V}
    (h : WalkIn adj M x v) (hvw : adj v w) (hw : w ∈ M) : WalkIn adj M x w := by
  obtain ⟨l, hc, hh, hl, hM⟩ := h
  refine ⟨l ++ [w], isChain_append_of_getLast adj hc hl
    (List.isChain_cons_cons.2 ⟨hvw, List.isChain_singleton w⟩), ?_, ?_, ?_⟩
  · simp [List.head?_append, hh]
  · simp
  · intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hM z hz
    · rw [List.mem_singleton] at hz
      subst hz
      exact hw

omit [DecidableEq V] [Fintype V] in
/-- A set of at most `2f` nodes splits into two parts of at most `f` nodes each. -/
theorem uh_exists_halves [DecidableEq V] (S : Finset V) (f : ℕ) (hS : S.card ≤ 2 * f) :
    ∃ F ⊆ S, F.card ≤ f ∧ (S \ F).card ≤ f := by
  by_cases h : S.card ≤ f
  · exact ⟨S, Finset.Subset.refl S, h, by simp⟩
  · obtain ⟨F, hFS, hF⟩ := Finset.exists_subset_card_eq (s := S) (n := f) (by omega)
    refine ⟨F, hFS, hF.le, ?_⟩
    rw [Finset.card_sdiff_of_subset hFS]
    omega

/-- **Lemma C.2.** If `undirHyp H` satisfies condition LCR-hyper, then its underlying graph is
complete or `(2f + 1)`-connected, in the form `ConnAvoidH`. No guard on `n` is needed. -/
theorem uh_connAvoid_of_lcrHyper (H : Finset (Finset V)) (f : ℕ)
    (h : (undirHyp H).LCRHyper f) : ConnAvoidH H f := by
  classical
  intro S hS u v hu hv
  by_contra hw
  obtain ⟨F, hFS, hFc, hCc⟩ := uh_exists_halves S f hS
  let A : Finset V :=
    Finset.univ.filter (fun w => w ∉ S ∧ WalkIn (undirHyp H).Adj (Finset.univ \ S) u w)
  let B : Finset V := (Finset.univ \ S) \ A
  have hAS : ∀ x ∈ A, x ∉ S := fun x hx => (Finset.mem_filter.1 hx).2.1
  have hBS : ∀ x ∈ B, x ∉ S := fun x hx => by
    simpa [B] using (Finset.mem_sdiff.1 hx).1
  have hclosed : ∀ x ∈ A, ∀ y, y ∉ S → (undirHyp H).Adj x y → y ∈ A := by
    intro x hx y hy hxy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, ?_⟩
    exact uh_walkIn_snoc (Finset.mem_filter.1 hx).2.2 hxy (by simpa using hy)
  have huA : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu,
    ⟨[u], List.isChain_singleton u, rfl, rfl, by simpa using hu⟩⟩
  have hvB : v ∈ B := by
    refine Finset.mem_sdiff.2 ⟨by simpa using hv, fun hvA => hw ?_⟩
    exact (Finset.mem_filter.1 hvA).2.2
  have hFS' : ∀ x ∈ F, x ∈ S := fun x hx => hFS hx
  refine uh_not_lcrWith_of_cut H f F F A B (S \ F) (Finset.Subset.refl F) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (h F hFc)
  · intro x
    by_cases hxS : x ∈ S
    · by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨hxS, hxF⟩)))
    · by_cases hxA : x ∈ A
      · exact Or.inr (Or.inl hxA)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.2 ⟨by simpa using hxS, hxA⟩)))
  · exact Finset.disjoint_left.2 fun x hx hxB => hBS x hxB (hFS' x hx)
  · exact Finset.disjoint_sdiff
  · exact Finset.disjoint_sdiff
  · exact Finset.disjoint_left.2 fun x hxA hx => hAS x hxA (Finset.mem_sdiff.1 hx).1
  · exact Finset.disjoint_left.2 fun x hxB hx => hBS x hxB (Finset.mem_sdiff.1 hx).1
  · exact ⟨u, Finset.mem_sdiff.2 ⟨huA, fun h => hu (hFS' u h)⟩⟩
  · exact ⟨v, Finset.mem_sdiff.2 ⟨hvB, fun h => hv (hFS' v h)⟩⟩
  · intro z _ e he _ x hx hxe y hy hye
    have hxA := (Finset.mem_sdiff.1 hx).1
    have hyB := (Finset.mem_sdiff.1 hy).1
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.1 hyB).2 (h ▸ hxA)
    exact (Finset.mem_sdiff.1 hyB).2
      (hclosed x hxA y (hBS y hyB) ((uh_adj_iff H x y).2 ⟨hxy, e, he, hxe, hye⟩))
  · refine (Finset.card_le_card ?_).trans hCc
    intro x hx
    obtain ⟨hx, w, hwB, hxw⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_union.1 hx with hxA | hxK
    · exact absurd (hclosed x hxA w (hBS w (Finset.mem_sdiff.1 hwB).1) hxw)
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hwB).1).2
    · exact hxK
  · refine (Finset.card_le_card ?_).trans hCc
    intro x hx
    obtain ⟨hx, w, hwA, hxw⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_union.1 hx with hxB | hxK
    · exact absurd (hclosed w (Finset.mem_sdiff.1 hwA).1 x (hBS x hxB) (uh_adj_symm H hxw))
        (Finset.mem_sdiff.1 hxB).2
    · exact hxK

omit [Fintype V] in
/-- In a split with `X ⊆ F`, every node whose original lies outside `F` is an unsplit copy. -/
theorem uh_snd_of_not_mem [Fintype V] {X F : Finset V} (hX : X ⊆ F) {p : V × Bool}
    (hp : p ∈ splitNodes X) (hpF : p.1 ∉ F) : p.2 = false := by
  rcases uh_mem_splitNodes.1 hp with h | h
  · exact h
  · exact absurd (hX h) hpF

/-- **Key step of Lemma C.4.** Suppose `(L, C, R)` partitions the nodes of a split
`G' ∈ Λ_F(undirHyp H)`, `R \ F'` is non-empty, and `Γ(L ∪ C, R \ F')` has at most `f` nodes. If
condition 2 holds, then every unsplit node of `L ∪ C` outside `F'` lies in `Γ(L ∪ C, R \ F')`:
otherwise deleting `F` and the originals of `Γ(L ∪ C, R \ F')` (at most `2f` nodes) would leave
no walk from it to `R \ F'`. -/
theorem uh_cover_step (H : Finset (Finset V)) (f : ℕ) (F X : Finset V) (hX : X ⊆ F)
    (hF : F.card ≤ f) (a : UHEdge H → Bool) (L C R : Finset (V × Bool))
    (hpart : IsPart3 (splitNodes X) L C R) (hRne : (R \ splitF X F).Nonempty)
    (hA : (inNb ((undirHyp H).split X a).Adj (L ∪ C) (R \ splitF X F)).card ≤ f)
    (h2 : ConnAvoidH H f) (v : V) (hvF : v ∉ F) (hv : (v, false) ∈ L ∪ C) :
    (v, false) ∈ inNb ((undirHyp H).split X a).Adj (L ∪ C) (R \ splitF X F) := by
  set A' := inNb ((undirHyp H).split X a).Adj (L ∪ C) (R \ splitF X F) with hA'
  by_contra hvA
  obtain ⟨hU, -, hLR, hCR⟩ := hpart
  have hnode : ∀ w : V, (w, false) ∈ splitNodes X := fun _ => uh_mem_splitNodes.2 (Or.inl rfl)
  obtain ⟨⟨y, c⟩, hy⟩ := hRne
  rw [Finset.mem_sdiff] at hy
  have hyN : (y, c) ∈ splitNodes X := hU ▸ Finset.mem_union_right _ hy.1
  have hyF : y ∉ F := fun h => hy.2 (Finset.mem_filter.2 ⟨hyN, h⟩)
  have hc : c = false := uh_snd_of_not_mem hX hyN hyF
  subst hc
  have himg : ∀ w, w ∉ F → w ∈ A'.image Prod.fst → (w, false) ∈ A' := by
    intro w hw hwi
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.1 hwi
    have hpN : p ∈ splitNodes X := hU ▸ Finset.mem_union_left _ (mem_inNb.1 hp).1
    have hp2 := uh_snd_of_not_mem hX hpN (hpw ▸ hw)
    have hp' : p = (w, false) := Prod.ext hpw hp2
    exact hp' ▸ hp
  have hLCR : ∀ w, (w, false) ∈ L ∪ C → (w, false) ∉ R := by
    intro w hw hR
    rcases Finset.mem_union.1 hw with h' | h'
    · exact Finset.disjoint_left.1 hLR h' hR
    · exact Finset.disjoint_left.1 hCR h' hR
  let S : Finset V := F ∪ A'.image Prod.fst
  have hScard : S.card ≤ 2 * f := by
    show (F ∪ A'.image Prod.fst).card ≤ 2 * f
    have := Finset.card_union_le F (A'.image Prod.fst)
    have := Finset.card_image_le (s := A') (f := Prod.fst)
    omega
  have hyS : y ∉ S := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hyF h
    · exact hLCR y (mem_inNb.1 (himg y hyF h)).1 hy.1
  have hvS : v ∉ S := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hvF h
    · exact hvA (himg v hvF h)
  obtain ⟨l, hc, hh, hl, hM⟩ := h2 S hScard v y hvS hyS
  let Y : Finset V := Finset.univ.filter (fun w => (w, false) ∈ R)
  have hvY : v ∉ Y := by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hLCR v hv
  have hyY : y ∈ Y := by simp [Y, hy.1]
  obtain ⟨x, z, hxl, hzl, hxY, hzY, hxz⟩ := exists_entry_step _ Y l hc v y hh hl hvY hyY
  have hxS : x ∉ S := by simpa using hM x hxl
  have hzS : z ∉ S := by simpa using hM z hzl
  have hxF : x ∉ F := fun h => hxS (Finset.mem_union_left _ h)
  have hzF : z ∉ F := fun h => hzS (Finset.mem_union_left _ h)
  have hxLC : (x, false) ∈ L ∪ C := by
    have hxN := hnode x
    rw [← hU] at hxN
    rcases Finset.mem_union.1 hxN with h | h
    · exact h
    · exact absurd (by simp [Y, h]) hxY
  have hzR : (z, false) ∈ R \ splitF X F := by
    refine Finset.mem_sdiff.2 ⟨by simpa [Y] using hzY, fun h => hzF (Finset.mem_filter.1 h).2⟩
  have hadj : ((undirHyp H).split X a).Adj (x, false) (z, false) :=
    (uh_split_adj_unsplit H X a (fun h => hxF (hX h)) _).2 ⟨hnode z, hxz⟩
  have hxA : (x, false) ∈ A' := mem_inNb.2 ⟨hxLC, _, hzR, hadj⟩
  exact hxS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hxA, rfl⟩))

/-- **Lemma C.4.** If `n ≥ 2f + 1`, condition 2 (`ConnAvoidH`), and condition 3 (`ThreeWayH`)
hold, then `undirHyp H` satisfies condition LCR-hyper. (Only `f ≤ n` is used from the first
condition.) -/
theorem uh_lcrHyper_of_conds (H : Finset (Finset V)) (f : ℕ)
    (h1 : 2 * f + 1 ≤ Fintype.card V) (h2 : ConnAvoidH H f) (h3 : ThreeWayH H f) :
    (undirHyp H).LCRHyper f := by
  intro F hF X hX a L C R hpart
  by_contra hneg
  rw [not_or] at hneg
  obtain ⟨hnA, hnB⟩ := hneg
  simp only [AdjTo, not_or, not_le] at hnA hnB
  have hpart' : IsPart3 (splitNodes X) R C L := by
    obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
    refine ⟨?_, hCR.symm, hLR.symm, hLC.symm⟩
    rw [← hU]
    ext p
    simp only [Finset.mem_union]
    tauto
  have hRne : (R \ splitF X F).Nonempty := Finset.nonempty_iff_ne_empty.2 hnA.1
  have hLne : (L \ splitF X F).Nonempty := Finset.nonempty_iff_ne_empty.2 hnB.1
  have hcovA := uh_cover_step H f F X hX hF a L C R hpart hRne (by omega) h2
  have hcovB := uh_cover_step H f F X hX hF a R C L hpart' hLne (by omega) h2
  set A' := inNb ((undirHyp H).split X a).Adj (L ∪ C) (R \ splitF X F) with hA'
  set B' := inNb ((undirHyp H).split X a).Adj (R ∪ C) (L \ splitF X F) with hB'
  obtain ⟨hU, -, -, -⟩ := hpart
  have hnode : ∀ w : V, (w, false) ∈ L ∪ C ∪ R := fun w => hU ▸ uh_mem_splitNodes.2 (Or.inl rfl)
  have hnotF : ∀ w, w ∉ F → (w, false) ∉ splitF X F := fun w hw h => hw (Finset.mem_filter.1 h).2
  set A := A'.image Prod.fst with hAdef
  set B := B'.image Prod.fst with hBdef
  have hAc : A.card ≤ f := Finset.card_image_le.trans (by omega)
  have hBc : B.card ≤ f := Finset.card_image_le.trans (by omega)
  have hcov : ∀ w, w ∈ A ∨ w ∈ B ∨ w ∈ F := by
    intro w
    by_cases hwF : w ∈ F
    · exact Or.inr (Or.inr hwF)
    · rcases Finset.mem_union.1 (hnode w) with h | h
      · exact Or.inl (Finset.mem_image.2 ⟨_, hcovA w hwF h, rfl⟩)
      · exact Or.inr (Or.inl
          (Finset.mem_image.2 ⟨_, hcovB w hwF (Finset.mem_union_left _ h), rfl⟩))
  have hfn : f ≤ Fintype.card V := by omega
  obtain ⟨V₁, hA1, hV1⟩ := Finset.exists_superset_card_eq hAc hfn
  obtain ⟨V₂, hB2, hV2⟩ := Finset.exists_superset_card_eq hBc hfn
  obtain ⟨V₃, hF3, hV3⟩ := Finset.exists_superset_card_eq hF hfn
  have hU3 : V₁ ∪ V₂ ∪ V₃ = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcov w with h | h | h
    · exact Or.inl (Or.inl (hA1 h))
    · exact Or.inl (Or.inr (hB2 h))
    · exact Or.inr (hF3 h)
  obtain ⟨u, hu, v, hv, w, hw, e, he, hue, hve, hwe⟩ := h3 V₁ V₂ V₃ hU3 hV1 hV2 hV3
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hu hv hw
  have huF : u ∉ F := fun h => hu.2.2 (hF3 h)
  have huB : u ∉ B := fun h => hu.2.1 (hB2 h)
  have hvF : v ∉ F := fun h => hv.2.2 (hF3 h)
  have hvA : v ∉ A := fun h => hv.2.1 (hA1 h)
  have hwA : w ∉ A := fun h => hw.2.1 (hA1 h)
  have hwB : w ∉ B := fun h => hw.2.2 (hB2 h)
  have hwF : w ∈ F := by
    rcases hcov w with h | h | h
    · exact absurd h hwA
    · exact absurd h hwB
    · exact h
  have huL : (u, false) ∈ L \ splitF X F := by
    refine Finset.mem_sdiff.2 ⟨?_, hnotF u huF⟩
    rcases Finset.mem_union.1 (hnode u) with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact h
      · exact absurd (Finset.mem_image.2 ⟨_, hcovB u huF (Finset.mem_union_right _ h), rfl⟩)
          huB
    · exact absurd (Finset.mem_image.2 ⟨_, hcovB u huF (Finset.mem_union_left _ h), rfl⟩) huB
  have hvR : (v, false) ∈ R \ splitF X F := by
    refine Finset.mem_sdiff.2 ⟨?_, hnotF v hvF⟩
    rcases Finset.mem_union.1 (hnode v) with h | h
    · exact absurd (Finset.mem_image.2 ⟨_, hcovA v hvF h, rfl⟩) hvA
    · exact h
  let ee : UHEdge H := ⟨(e, w), he, hwe⟩
  have hzu := uh_split_adj_edge H X a ee (u, false) (uh_mem_splitNodes.2 (Or.inl rfl)) hue
    (fun h => huF (by have h' : u = w := h; rw [h']; exact hwF))
  have hzv := uh_split_adj_edge H X a ee (v, false) (uh_mem_splitNodes.2 (Or.inl rfl)) hve
    (fun h => hvF (by have h' : v = w := h; rw [h']; exact hwF))
  have hzN : ((w, if w ∈ X then a ee else false) : V × Bool) ∈ L ∪ C ∪ R := by
    rw [hU, uh_mem_splitNodes]
    by_cases hwX : w ∈ X
    · exact Or.inr hwX
    · simp [hwX]
  rcases Finset.mem_union.1 hzN with h | h
  · exact hwA (Finset.mem_image.2 ⟨_, mem_inNb.2 ⟨h, _, hvR, hzv⟩, rfl⟩)
  · exact hwB (Finset.mem_image.2 ⟨_, mem_inNb.2 ⟨Finset.mem_union_left _ h, _, huL, hzu⟩, rfl⟩)

/-- **Theorem 4.3 (graph form).** An undirected hypergraph with at least two nodes satisfies
condition LCR-hyper iff (1) `n ≥ 2f + 1`, (2) its underlying graph is complete or
`(2f + 1)`-connected (`ConnAvoidH`), and (3) the 3-way hyperedge condition holds. The paper
states this without the hypothesis `2 ≤ n`; it fails for `n = 1, f = 1`
(`uh_card_guard_needed`). -/
theorem uh_lcrHyper_iff (H : Finset (Finset V)) (f : ℕ) (hn : 2 ≤ Fintype.card V) :
    (undirHyp H).LCRHyper f ↔
      2 * f + 1 ≤ Fintype.card V ∧ ConnAvoidH H f ∧ ThreeWayH H f :=
  ⟨fun h => ⟨uh_card_of_lcrHyper H f h hn, uh_connAvoid_of_lcrHyper H f h,
      uh_threeWay_of_lcrHyper H f h hn⟩,
    fun ⟨h1, h2, h3⟩ => uh_lcrHyper_of_conds H f h1 h2 h3⟩

end UndirectedHypergraphs

section RavikantCounterexample

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Definition 4 of Ravikant et al.: `H` is `(ℓ, t)`-hyper-`k`-connected if, for every set `C` of
exactly `k - 1` nodes and every partition of the remaining nodes into `ℓ` non-empty parts
`P 0, …, P (ℓ - 1)` of at most `t` nodes each, some hyperedge meets every part. -/
def RavikantHyperConn (H : Finset (Finset V)) (ℓ t k : ℕ) : Prop :=
  ∀ C : Finset V, C.card = k - 1 → ∀ P : Fin ℓ → Finset V,
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ v, v ∉ C ↔ ∃ i, v ∈ P i) →
    (∀ i, (P i).Nonempty ∧ (P i).card ≤ t) → ∃ h ∈ H, ∀ i, (h ∩ P i).Nonempty

/-- `H` is a `(2, 3)`-hypergraph: every hyperedge has exactly two or exactly three nodes. -/
def IsTwoThreeHyp (H : Finset (Finset V)) : Prop :=
  ∀ h ∈ H, h.card = 2 ∨ h.card = 3

/-- The 3-way condition as stated in Lemma 3 of Ravikant et al.: for every `V₁, V₂, V₃` of size
`f` covering all nodes, there are `u` only in `V₁`, `v` only in `V₂`, `w` only in `V₃` with
`{u, v, w}` a hyperedge. -/
def ThreeWayExact (H : Finset (Finset V)) (f : ℕ) : Prop :=
  ∀ V₁ V₂ V₃ : Finset V, V₁ ∪ V₂ ∪ V₃ = Finset.univ → V₁.card = f → V₂.card = f →
    V₃.card = f → ∃ u ∈ V₁ \ (V₂ ∪ V₃), ∃ v ∈ V₂ \ (V₁ ∪ V₃), ∃ w ∈ V₃ \ (V₁ ∪ V₂),
      ({u, v, w} : Finset V) ∈ H

/-- The claim of Lemma 3 of Ravikant et al. for node type `W` and fault bound `f`: every
`(2, 3)`-hypergraph on `W` with `2f < n ≤ 3f` is `(3, f)`-hyper-`(3f - n + 1)`-connected iff it
satisfies the 3-way condition. -/
def RavikantLemma3Claim (W : Type) [DecidableEq W] [Fintype W] (f : ℕ) : Prop :=
  ∀ H : Finset (Finset W), IsTwoThreeHyp H → 2 * f < Fintype.card W →
    Fintype.card W ≤ 3 * f →
    (RavikantHyperConn H 3 f (3 * f - Fintype.card W + 1) ↔ ThreeWayExact H f)

/-- The part `X = {0, …, 6}` of the counterexample (`2f + 1` nodes for `f = 3`); the remaining
node `7` forms the part `Y` (`f - 2` nodes). -/
def rvX : Finset (Fin 8) :=
  Finset.univ.filter (fun v => v ≠ 7)

/-- The counterexample hypergraph of Appendix F at `f = 3`, `n = 8`: every pair of nodes is a
hyperedge, and every three nodes of `X` form a hyperedge. -/
def rvH : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powerset.filter (fun h => h.card = 2) ∪
    rvX.powerset.filter (fun h => h.card = 3)

/-- Membership in the counterexample hypergraph. -/
theorem rv_mem_H {h : Finset (Fin 8)} : h ∈ rvH ↔ h.card = 2 ∨ (h ⊆ rvX ∧ h.card = 3) := by
  simp [rvH]

/-- The part `X` has seven nodes. -/
theorem rv_card_X : rvX.card = 7 := by
  decide

/-- The counterexample is a `(2, 3)`-hypergraph. -/
theorem rv_twoThree : IsTwoThreeHyp rvH := by
  intro h hh
  rcases rv_mem_H.1 hh with h2 | ⟨-, h3⟩
  · exact Or.inl h2
  · exact Or.inr h3

/-- The counterexample satisfies the 3-way condition at `f = 3`: since `|X| = 7 > 6`, each
`Vᵢ \ (Vⱼ ∪ Vₖ)` contains a node of `X`, and any three distinct nodes of `X` form a hyperedge. -/
theorem rv_threeWay : ThreeWayExact rvH 3 := by
  intro V₁ V₂ V₃ hU h1 h2 h3
  have key : ∀ A B C : Finset (Fin 8), (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) → B.card = 3 →
      C.card = 3 → ∃ x ∈ A \ (B ∪ C), x ∈ rvX := by
    intro A B C hABC hB hC
    have hlt : (B ∪ C).card < rvX.card := by
      have := Finset.card_union_le B C
      rw [rv_card_X]
      omega
    obtain ⟨x, hxX, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨x, Finset.mem_sdiff.2 ⟨?_, hx⟩, hxX⟩
    have := hABC x
    simp only [Finset.mem_union, not_or] at hx
    tauto
  have hmem : ∀ x, x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃ := by
    intro x
    have hx : x ∈ V₁ ∪ V₂ ∪ V₃ := hU ▸ Finset.mem_univ x
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨u, hu, huX⟩ := key V₁ V₂ V₃ hmem h2 h3
  obtain ⟨v, hv, hvX⟩ := key V₂ V₁ V₃ (fun x => by
    rcases hmem x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)) h1 h3
  obtain ⟨w, hw, hwX⟩ := key V₃ V₁ V₂ (fun x => by
    rcases hmem x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h) h1 h2
  refine ⟨u, hu, v, hv, w, hw, ?_⟩
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hu hv hw
  have huv : u ≠ v := fun h => hu.2.1 (by rw [h]; exact hv.1)
  have huw : u ≠ w := fun h => hu.2.2 (by rw [h]; exact hw.1)
  have hvw : v ≠ w := fun h => hv.2.2 (by rw [h]; exact hw.1)
  rw [rv_mem_H]
  refine Or.inr ⟨?_, Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- The three parts used to refute hyper-connectivity: `{1, 2, 3}` and `{4, 5, 6}` (inside `X`)
and `{7} = Y`. -/
def rvParts (i : Fin 3) : Finset (Fin 8) :=
  if i = 0 then {1, 2, 3} else if i = 1 then {4, 5, 6} else {7}

/-- The counterexample is not `(3, 3)`-hyper-`(3f - n + 1)`-connected (`3f - n + 1 = 2`): with
`C = {0}`, no hyperedge meets all of `{1, 2, 3}`, `{4, 5, 6}`, and `{7}`, since a hyperedge
through node `7` is a pair. -/
theorem rv_not_hyperConn :
    ¬ RavikantHyperConn rvH 3 3 (3 * 3 - Fintype.card (Fin 8) + 1) := by
  intro hc
  obtain ⟨h, hh, hP⟩ := hc {0} (by simp) rvParts (by decide) (by decide) (by decide)
  have key : ∀ a b : Fin 8, a ∈ h → b ∈ h → (7 : Fin 8) ∈ h → a ≠ b → a ≠ 7 → b ≠ 7 →
      False := by
    intro a b ha hb h7 hab ha7 hb7
    rcases rv_mem_H.1 hh with h2 | ⟨hX, -⟩
    · have hsub : ({a, b, 7} : Finset (Fin 8)) ⊆ h := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_eq_three.2 ⟨a, b, 7, hab, ha7, hb7, rfl⟩] at this
      omega
    · have := hX h7
      simp [rvX] at this
  obtain ⟨a, ha⟩ := hP 0
  obtain ⟨b, hb⟩ := hP 1
  obtain ⟨c, hc'⟩ := hP 2
  simp only [rvParts, Finset.mem_inter] at ha hb hc'
  simp at ha hb hc'
  obtain ⟨hcH, rfl⟩ := hc'
  obtain ⟨haH, ha'⟩ := ha
  obtain ⟨hbH, hb'⟩ := hb
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    exact key _ _ haH hbH hcH (by decide) (by decide) (by decide)

/-- **Appendix F.** The counterexample to the reverse direction of Lemma 3 of Ravikant et al. at
`f = 3`, `n = 8`: `rvH` is a `(2, 3)`-hypergraph with `2f < n ≤ 3f` that satisfies the 3-way
condition but is not `(3, f)`-hyper-`(3f - n + 1)`-connected. (An earlier exhaustive Python
enumeration over all covers `(V₁, V₂, V₃)` agrees; it is a cross-check, not part of this proof.) -/
theorem rv_counterexample :
    IsTwoThreeHyp rvH ∧ 2 * 3 < Fintype.card (Fin 8) ∧ Fintype.card (Fin 8) ≤ 3 * 3 ∧
      ThreeWayExact rvH 3 ∧ ¬ RavikantHyperConn rvH 3 3 (3 * 3 - Fintype.card (Fin 8) + 1) :=
  ⟨rv_twoThree, by simp, by simp, rv_threeWay, rv_not_hyperConn⟩

/-- **Lemma 3 of Ravikant et al. is false** (Appendix F), already for `f = 3` on eight nodes. -/
theorem rv_lemma3_false : ¬ RavikantLemma3Claim (Fin 8) 3 := fun h =>
  rv_not_hyperConn ((h rvH rv_twoThree (by simp) (by simp)).2 rv_threeWay)

end RavikantCounterexample


end PNP.KhanV21CoveringNecessityTheorem
