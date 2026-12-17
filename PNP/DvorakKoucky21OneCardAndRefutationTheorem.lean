/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.DvorakKoucky21TMSimAndEncodingsTheorem
/-!
# Dvořák–Koucký (STACS 2021): Section 5.1 One-Card Extension and Section 5.2 Refutation

Formalizes Section 5.1 and the exact `ℚ` refutation of Section 5.2 from Pavel Dvořák and Michal
Koucký, *"Barrington Plays Cards: The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs
Vol. 187, Art. 26, pp. 26:1–26:17 (`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`):

1. **Section 1 (§5.1 1-Card Extension Security & Uniform Picking):**
   `ExtendAction`, `ExtendSubProto`, `ExtendProtocol`, `ViewFrom`, `AgreeOn`, `ExtendComputes`,
   `ExtendSecure`, `ExtendInputRestoring`, `ExtendWorkOutputOnly`, `ExtendStageOK`,
   `extendStageOK_seq`, `extendStageOK_ofRW`, `extendSingle_ok`, `oneCard_extend_cheat_detected`,
   `oneCard_readOnly_lift`, `seqUniformPick` (`uniformSuitPick_exact`), 4-card deck `{♡, ♡, ♣, ♣}`
   blind pair-extension uniformity (`pairExtend4Deck_uniform`, exact `1 / 12` across all four suit
   pairs), and 6-card cyclic blind pair-extension view security (`blindPairExtend6_alice_view_equiv`).
2. **Section 2 (§5.2 Refutation Witness `[DK21-P2-1]` `half_card_parity_leak`):**
   Computable `balancedMasks`, deterministic global parity invariant (`halfCardVis_xorAll`), exact
   `1 / 2` per-bit `ℚ` marginal (`halfCardDist_marginal_half`), disjoint supports, and exact `ℚ`
   `TVD = 1` (`halfCardDist_disjoint_and_tvd_one`, `half_card_parity_leak`) refuting
   `CommittedSecure` for Section 5.2.
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21OneCardAndRefutationTheorem
open PNP.DvorakKoucky21CardModelCore PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21TMSimAndEncodingsTheorem
/-! ## Section 1: Section 5.1 — 1-Card Extension Model, Uniform Picking, and Security -/
private theorem sumQ_map' {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    FinDist.sumQ (l.map g) f = FinDist.sumQ l (fun a => f (g a)) := by
  induction l with | nil => rfl | cons _ _ ih => simp [FinDist.sumQ, ih]
private theorem sumQ_add' {α : Type} (l : List α) (f g : α → ℚ) :
    FinDist.sumQ l (fun a => f a + g a) = FinDist.sumQ l f + FinDist.sumQ l g := by
  induction l with | nil => simp [FinDist.sumQ] | cons _ _ ih => simp only [FinDist.sumQ, ih]; ring
private theorem sumQ_mul_left' {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    FinDist.sumQ l (fun a => c * f a) = c * FinDist.sumQ l f := by
  induction l with | nil => simp [FinDist.sumQ] | cons _ _ ih => simp only [FinDist.sumQ, ih]; ring
private theorem sumQ_mul_right' {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    FinDist.sumQ l (fun a => f a * c) = FinDist.sumQ l f * c := by
  induction l with | nil => simp [FinDist.sumQ] | cons _ _ ih => simp only [FinDist.sumQ, ih]; ring
private theorem sumQ_zero' {α : Type} (l : List α) : FinDist.sumQ l (fun _ => 0) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp [FinDist.sumQ, ih]
private theorem sumQ_const' {α : Type} (l : List α) (c : ℚ) :
    FinDist.sumQ l (fun _ => c) = (l.length : ℚ) * c := by
  induction l with
  | nil => simp [FinDist.sumQ]
  | cons _ _ ih =>
    simp only [FinDist.sumQ, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
private theorem sumQ_perm' {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → ℚ) :
    FinDist.sumQ l₁ f = FinDist.sumQ l₂ f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [FinDist.sumQ, ih]
  | swap _ _ _ => simp only [FinDist.sumQ]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem sumQ_flatMap' {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    FinDist.sumQ (l.flatMap g) f = FinDist.sumQ l (fun a => FinDist.sumQ (g a) f) := by
  have happ : ∀ l₁ l₂ : List β, FinDist.sumQ (l₁ ++ l₂) f = FinDist.sumQ l₁ f + FinDist.sumQ l₂ f := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [FinDist.sumQ]
    | cons _ _ ih => simp [FinDist.sumQ, ih, add_assoc]
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, FinDist.sumQ, happ, ih]
private theorem sumQ_ite_const' {α : Type} (l : List α) (p : α → Bool) (c : ℚ) :
    FinDist.sumQ l (fun a => if p a then c else 0) = ((l.filter p).length : ℚ) * c := by
  induction l with
  | nil => simp [FinDist.sumQ]
  | cons a t ih =>
    simp only [FinDist.sumQ, List.filter_cons, ih]
    cases p a
    · simp
    · simp [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
/-- Extended card-protocol action (Section 5.1): either a standard oblivious `Action` or a
player-owned card-conserving extension shuffling the 2-card deck `(d0, d1)`, peeking at `src`
and `(d0, d1)`, and placing the complementary card into empty slot `dst`. -/
inductive ExtendAction (inSlots workSlots : ℕ) where
  | base (act : Action inSlots workSlots)
  | extend (p : Player) (src dst : Pos inSlots workSlots) (d0 d1 : Fin workSlots)
/-- Oblivious subprotocol augmented with Section 5.1 player-owned extension actions. -/
structure ExtendSubProto (inSlots workSlots : ℕ) where
  -- Number of actions and step-indexed action selector.
  steps : ℕ
  action : Fin steps → VisState 2 inSlots workSlots → ExtendAction inSlots workSlots
/-- Complete Section 5.1 card protocol with initial auxiliary deck and workspace output rule. -/
structure ExtendProtocol (inSlots workSlots : ℕ) extends ExtendSubProto inSlots workSlots where
  -- Initial auxiliary deck configuration and output bit extraction.
  initDeck : Fin workSlots → Slot 2
  outputOf : TableState 2 inSlots workSlots → Bool
/-- Combined execution trace `(publicVisTrace, alicePeeks, bobPeeks)` of an `ExtendSubProto`. -/
abbrev ExtendTrace (inSlots workSlots : ℕ) :=
  List (VisState 2 inSlots workSlots) × List (Fin 2) × List (Fin 2)
/-- Projects an `ExtendTrace` onto player `p`'s complete view (public trace plus `p`'s peeks). -/
def viewOfTrace {i w : ℕ} (p : Player) (tr : ExtendTrace i w) :
    List (VisState 2 i w) × List (Fin 2) :=
  match p with | .alice => (tr.1, tr.2.1) | .bob => (tr.1, tr.2.2)
/-- Card-conserving state update for `ExtendAction.extend` under deck permutation `r : Fin 2`. -/
def applyExtend {i w : ℕ} (src dst : Pos i w) (d0 d1 : Fin w) (r : Fin 2)
    (st : TableState 2 i w) : TableState 2 i w × List (Fin 2) :=
  match st.get src, st.get dst, st.work d0, st.work d1 with
  | some ⟨s, false⟩, none, some ⟨a, false⟩, some ⟨a', false⟩ =>
    if a' = flipSuit a then
      ((((st.set dst (faceDownSlot (flipSuit s))).set (.inr d0) (faceDownSlot s)).set (.inr d1) none),
        [s, if r.val = 0 then a else a', if r.val = 0 then a' else a])
    else (st, [0, 0, 0])
  | _, _, _, _ => (st, [0, 0, 0])
/-- Single-step exact `ℚ` transition distribution for an `ExtendAction`. -/
def stepExtendDist {i w : ℕ} (act : ExtendAction i w) (st : TableState 2 i w) :
    FinDist (TableState 2 i w × List (Fin 2) × List (Fin 2)) :=
  match act with
  | .base a => (stepActionDist a st).map fun st' => (st', [], [])
  | .extend p src dst d0 d1 =>
    (FinDist.uniformFin 2).map fun r =>
      let res := applyExtend src dst d0 d1 r st
      (res.1, if p = .alice then res.2 else [], if p = .bob then res.2 else [])
/-- Runs an `ExtendSubProto` for `rem` remaining steps, accumulating public trace and peeks. -/
def runExtendSubProtoFrom {i w : ℕ} (P : ExtendSubProto i w) :
    (rem : ℕ) → (h : rem ≤ P.steps) → TableState 2 i w → FinDist (TableState 2 i w × ExtendTrace i w)
  | 0, _, st => FinDist.pure (st, [], [], [])
  | rem + 1, h, st =>
    let act := P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis
    (stepExtendDist act st).bind fun q =>
      (runExtendSubProtoFrom P rem (by omega) q.1).map fun r =>
        (r.1, q.1.vis :: r.2.1, q.2.1 ++ r.2.2.1, q.2.2 ++ r.2.2.2)
/-- Runs an `ExtendSubProto` from step `0`. -/
def runExtendSubProto {i w : ℕ} (P : ExtendSubProto i w) (st : TableState 2 i w) :
    FinDist (TableState 2 i w × ExtendTrace i w) :=
  runExtendSubProtoFrom P P.steps (Nat.le_refl _) st
/-- Runs an `ExtendProtocol` from initial input `initInp`, prepending `st₀.vis`. -/
def runExtendProtocol {i w : ℕ} (proto : ExtendProtocol i w) (initInp : Fin i → Slot 2) :
    FinDist (TableState 2 i w × ExtendTrace i w) :=
  let st₀ : TableState 2 i w := ⟨initInp, proto.initDeck⟩
  (runExtendSubProto proto.toExtendSubProto st₀).map fun r => (r.1, st₀.vis :: r.2.1, r.2.2)
/-- Player `p`'s exact `ℚ` view distribution when running `proto` on `initInp`. -/
def ViewFrom {i w : ℕ} (p : Player) (proto : ExtendProtocol i w) (initInp : Fin i → Slot 2) :
    FinDist (List (VisState 2 i w) × List (Fin 2)) :=
  (runExtendProtocol proto initInp).map fun r => viewOfTrace p r.2
/-- Non-deterministic single-step reachability for `ExtendAction`. -/
inductive ExtendActionStep {i w : ℕ} :
    ExtendAction i w → TableState 2 i w → TableState 2 i w → Prop where
  | base {act : Action i w} {st st' : TableState 2 i w} (h : ActionStep act st st') :
      ExtendActionStep (.base act) st st'
  | extend (p : Player) (src dst : Pos i w) (d0 d1 : Fin w) (r : Fin 2) (st : TableState 2 i w) :
      ExtendActionStep (.extend p src dst d0 d1) st (applyExtend src dst d0 d1 r st).1
/-- Reachability after `t` steps (`t ≤ P.steps`) of an `ExtendSubProto`. -/
inductive ExtendReachableAt {i w : ℕ} (P : ExtendSubProto i w) (st₀ : TableState 2 i w) :
    (t : ℕ) → TableState 2 i w → Prop where
  | zero : ExtendReachableAt P st₀ 0 st₀
  | step {t : ℕ} (ht : t < P.steps) {st st' : TableState 2 i w} :
      ExtendReachableAt P st₀ t st → ExtendActionStep (P.action ⟨t, ht⟩ st.vis) st st' →
      ExtendReachableAt P st₀ (t + 1) st'
/-- Two inputs agree on all coordinates owned by player `p`. -/
def AgreeOn {n : ℕ} (owner : Fin n → Player) (p : Player) (x₁ x₂ : Fin n → Bool) : Prop :=
  ∀ i : Fin n, owner i = p → x₁ i = x₂ i
/-- Correctness of an `ExtendProtocol`. -/
def ExtendComputes {i w : ℕ} {α : Type} (proto : ExtendProtocol i w)
    (encode : α → Fin i → Slot 2) (f : α → Bool) : Prop :=
  ∀ (x : α) (st : TableState 2 i w),
    ExtendReachableAt proto.toExtendSubProto ⟨encode x, proto.initDeck⟩ proto.steps st →
      proto.outputOf st = f x
/-- Two-party Section 5.1 security: view of player `p` depends only on `p`'s owned bits (Alice and Bob). -/
def ExtendSecure {n i w : ℕ} (owner : Fin n → Player) (proto : ExtendProtocol i w)
    (encode : (Fin n → Bool) → Fin i → Slot 2) : Prop :=
  ∀ (p : Player) (x₁ x₂ : Fin n → Bool), AgreeOn owner p x₁ x₂ →
    FinDist.Equiv (ViewFrom p proto (encode x₁)) (ViewFrom p proto (encode x₂))
/-- Input restoration for an `ExtendProtocol`. -/
def ExtendInputRestoring {i w : ℕ} {α : Type} (proto : ExtendProtocol i w)
    (encode : α → Fin i → Slot 2) : Prop :=
  ∀ (x : α) (st : TableState 2 i w),
    ExtendReachableAt proto.toExtendSubProto ⟨encode x, proto.initDeck⟩ proto.steps st →
      st.inp = encode x
/-- Output depends solely on workspace slots for an `ExtendProtocol`. -/
def ExtendWorkOutputOnly {i w : ℕ} (proto : ExtendProtocol i w) : Prop :=
  ∀ s₁ s₂ : TableState 2 i w, s₁.work = s₂.work → proto.outputOf s₁ = proto.outputOf s₂
/-- Empty zero-step `ExtendSubProto`. -/
def ExtendSubProto.nil {i w : ℕ} : ExtendSubProto i w := ⟨0, Fin.elim0⟩
/-- Single-action `ExtendSubProto`. -/
def ExtendSubProto.single {i w : ℕ} (act : ExtendAction i w) : ExtendSubProto i w :=
  ⟨1, fun _ _ => act⟩
/-- Sequential composition of two `ExtendSubProto`s. -/
def ExtendSubProto.seq {i w : ℕ} (P₁ P₂ : ExtendSubProto i w) : ExtendSubProto i w where
  steps := P₁.steps + P₂.steps
  action t vis := if h : t.val < P₁.steps then P₁.action ⟨t.val, h⟩ vis
    else P₂.action ⟨t.val - P₁.steps, by omega⟩ vis
/-- Embeds a standard `SubProto 2` into `ExtendSubProto` (zero peeks). -/
def ExtendSubProto.ofSubProto {i w : ℕ} (P : SubProto 2 i w) : ExtendSubProto i w :=
  ⟨P.steps, fun t vis => .base (P.action t vis)⟩
private theorem mem_stepExtendDist_step {i w : ℕ} (act : ExtendAction i w) (st : TableState 2 i w)
    (p : (TableState 2 i w × List (Fin 2) × List (Fin 2)) × ℚ)
    (hp : p ∈ (stepExtendDist act st).entries) :
    ExtendActionStep act st p.1.1 := by
  cases act with
  | base a =>
    simp only [stepExtendDist, FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact .base (mem_stepActionDist_actionStep a st q hq)
  | extend pl src dst d0 d1 =>
    simp only [stepExtendDist, FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, _, rfl⟩
    exact .extend pl src dst d0 d1 q.1 st
/-- Every support entry of `runExtendSubProtoFrom` reaches its final state via `ExtendReachableAt`. -/
theorem mem_runExtendSubProto_reachable {i w : ℕ} (P : ExtendSubProto i w) (st₀ : TableState 2 i w) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState 2 i w),
      ExtendReachableAt P st₀ (P.steps - rem) st →
      ∀ p ∈ (runExtendSubProtoFrom P rem h st).entries, ExtendReachableAt P st₀ P.steps p.1.1
  | 0, _, _, hr, p, hp => by
    simp only [Nat.sub_zero] at hr
    simp only [runExtendSubProtoFrom, FinDist.pure, List.mem_singleton] at hp
    rw [hp]; exact hr
  | rem + 1, h, st, hr, p, hp => by
    simp only [runExtendSubProtoFrom, FinDist.bind, FinDist.map, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, _, ⟨u, hu, rfl⟩, rfl⟩
    have hnext : ExtendReachableAt P st₀ (P.steps - rem) q.1.1 := by
      rw [show P.steps - rem = P.steps - (rem + 1) + 1 by omega]
      exact .step (by omega) hr (mem_stepExtendDist_step _ st q hq)
    exact mem_runExtendSubProto_reachable P st₀ rem (by omega) q.1.1 hnext u hu
/-- Reachability across `ExtendSubProto.seq` splits through step `P₁.steps`. -/
theorem extendReachableAt_seq_suffix {i w : ℕ} (P₁ P₂ : ExtendSubProto i w) (st₀ : TableState 2 i w) :
    ∀ {k : ℕ} (_ : k ≤ P₂.steps) {st : TableState 2 i w},
      ExtendReachableAt (P₁.seq P₂) st₀ (P₁.steps + k) st ↔
      ∃ stMid, ExtendReachableAt P₁ st₀ P₁.steps stMid ∧ ExtendReachableAt P₂ stMid k st := by
  have hpre : ∀ {t : ℕ} (_ : t ≤ P₁.steps) {st : TableState 2 i w},
      ExtendReachableAt (P₁.seq P₂) st₀ t st ↔ ExtendReachableAt P₁ st₀ t st := by
    intro t; induction t with
    | zero => intro _ st; exact ⟨fun h => by cases h; exact .zero, fun h => by cases h; exact .zero⟩
    | succ t ih =>
      intro ht st; constructor
      · intro h; cases h with | step hlt hprev hact =>
          have hlt₁ : t < P₁.steps := by omega
          have heq : ∀ vis, (P₁.seq P₂).action ⟨t, hlt⟩ vis = P₁.action ⟨t, hlt₁⟩ vis := fun _ => by
            dsimp [ExtendSubProto.seq]; simp [hlt₁]
          rw [heq] at hact; exact .step hlt₁ ((ih (by omega)).mp hprev) hact
      · intro h; cases h with | step hlt₁ hprev₁ hact =>
          have hlt : t < (P₁.seq P₂).steps := by dsimp [ExtendSubProto.seq]; omega
          have heq : ∀ vis, (P₁.seq P₂).action ⟨t, hlt⟩ vis = P₁.action ⟨t, hlt₁⟩ vis := fun _ => by
            dsimp [ExtendSubProto.seq]; simp [hlt₁]
          exact .step hlt ((ih (by omega)).mpr hprev₁) (heq _ ▸ hact)
  intro k; induction k with
  | zero =>
    intro _ st; simp only [Nat.add_zero]
    exact ⟨fun h => ⟨st, (hpre (Nat.le_refl _)).mp h, .zero⟩,
      fun ⟨_, h₁, h₂⟩ => by cases h₂; exact (hpre (Nat.le_refl _)).mpr h₁⟩
  | succ k ih =>
    intro hk st; constructor
    · intro h; cases h with | step hlt hprev hact =>
        obtain ⟨stMid, h₁, h₂⟩ := (ih (by omega)).mp hprev
        have hlt₂ : k < P₂.steps := by omega
        have hact' : ExtendActionStep ((P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ _) _ st := hact
        have heq : ∀ vis, (P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ vis = P₂.action ⟨k, hlt₂⟩ vis :=
          fun _ => by
            dsimp [ExtendSubProto.seq]; have hn : ¬(P₁.steps + k < P₁.steps) := by omega
            simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp; omega
        rw [heq] at hact'; exact ⟨stMid, h₁, .step hlt₂ h₂ hact'⟩
    · rintro ⟨stMid, h₁, h₂⟩; cases h₂ with | step hlt₂ hprev₂ hact =>
        have hlt : P₁.steps + k < (P₁.seq P₂).steps := by dsimp [ExtendSubProto.seq]; omega
        have heq : ∀ vis, (P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ vis = P₂.action ⟨k, hlt₂⟩ vis :=
          fun _ => by
            dsimp [ExtendSubProto.seq]; have hn : ¬(P₁.steps + k < P₁.steps) := by omega
            simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp; omega
        exact .step hlt ((ih (by omega)).mpr ⟨stMid, h₁, hprev₂⟩) (heq _ ▸ hact)
private theorem runExtendSubProtoFrom_seq_suffix {i w : ℕ} (P₁ P₂ : ExtendSubProto i w) :
    ∀ (rem : ℕ) (h : rem ≤ P₂.steps) (st : TableState 2 i w),
      runExtendSubProtoFrom (P₁.seq P₂) rem (by dsimp [ExtendSubProto.seq]; omega) st =
      runExtendSubProtoFrom P₂ rem h st
  | 0, _, _ => rfl
  | rem + 1, h, st => by
    simp only [runExtendSubProtoFrom]
    have hact : (P₁.seq P₂).action
        ⟨(P₁.seq P₂).steps - (rem + 1), by dsimp [ExtendSubProto.seq]; omega⟩ st.vis =
        P₂.action ⟨P₂.steps - (rem + 1), by omega⟩ st.vis := by
      dsimp only [ExtendSubProto.seq]
      have hn : ¬(P₁.steps + P₂.steps - (rem + 1) < P₁.steps) := by omega
      simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp; omega
    rw [hact]; congr 1; funext q; rw [runExtendSubProtoFrom_seq_suffix P₁ P₂ rem (by omega) q.1]
/-- Exact compositional execution law for `ExtendSubProto.seq`. -/
theorem runExtendSubProtoFrom_seq {i w : ℕ} (P₁ P₂ : ExtendSubProto i w) :
    ∀ (rem : ℕ) (h : rem ≤ P₁.steps) (st : TableState 2 i w),
      FinDist.Equiv
        (runExtendSubProtoFrom (P₁.seq P₂) (rem + P₂.steps) (by dsimp [ExtendSubProto.seq]; omega) st)
        ((runExtendSubProtoFrom P₁ rem h st).bind fun p =>
          (runExtendSubProto P₂ p.1).map fun q =>
            (q.1, p.2.1 ++ q.2.1, p.2.2.1 ++ q.2.2.1, p.2.2.2 ++ q.2.2.2))
  | 0, _, st => by
    simp only [Nat.zero_add, runExtendSubProtoFrom_seq_suffix P₁ P₂ P₂.steps (Nat.le_refl _) st,
      runExtendSubProtoFrom]
    refine FinDist.Equiv.symm ((FinDist.bind_pure_left (st, [], [], []) _).trans fun x => ?_)
    rw [FinDist.prob_map]; simp [FinDist.prob, runExtendSubProto]
  | rem + 1, h, st => by
    have hcast : ∀ (a b : ℕ) (ha : a ≤ (P₁.seq P₂).steps) (hb : b ≤ (P₁.seq P₂).steps),
        a = b →
        runExtendSubProtoFrom (P₁.seq P₂) a ha st = runExtendSubProtoFrom (P₁.seq P₂) b hb st := by
      intro a b _ _ hab; subst hab; rfl
    have hact : (P₁.seq P₂).action
        ⟨(P₁.seq P₂).steps - (rem + P₂.steps + 1), by dsimp [ExtendSubProto.seq]; omega⟩ st.vis =
        P₁.action ⟨P₁.steps - (rem + 1), by omega⟩ st.vis := by
      dsimp only [ExtendSubProto.seq]
      have hlt : P₁.steps + P₂.steps - (rem + P₂.steps + 1) < P₁.steps := by omega
      simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega
    rw [hcast (rem + 1 + P₂.steps) ((rem + P₂.steps) + 1) (by dsimp [ExtendSubProto.seq]; omega)
      (by dsimp [ExtendSubProto.seq]; omega) (by omega)]
    simp only [runExtendSubProtoFrom, hact]
    let dS := stepExtendDist (P₁.action ⟨P₁.steps - (rem + 1), by omega⟩ st.vis) st
    have hR : FinDist.Equiv
        ((dS.bind fun q => (runExtendSubProtoFrom P₁ rem (by omega) q.1).map fun r =>
            (r.1, q.1.vis :: r.2.1, q.2.1 ++ r.2.2.1, q.2.2 ++ r.2.2.2)).bind fun p =>
          (runExtendSubProto P₂ p.1).map fun u =>
            (u.1, p.2.1 ++ u.2.1, p.2.2.1 ++ u.2.2.1, p.2.2.2 ++ u.2.2.2))
        (dS.bind fun q => ((runExtendSubProtoFrom P₁ rem (by omega) q.1).bind fun p =>
            (runExtendSubProto P₂ p.1).map fun u =>
              (u.1, p.2.1 ++ u.2.1, p.2.2.1 ++ u.2.2.1, p.2.2.2 ++ u.2.2.2)).map fun r =>
            (r.1, q.1.vis :: r.2.1, q.2.1 ++ r.2.2.1, q.2.2 ++ r.2.2.2)) :=
      (FinDist.bind_assoc dS _ _).trans (FinDist.bind_congr_right dS fun _ _ =>
        (FinDist.bind_map_left _ _ _).trans (by
          rw [FinDist.map_bind]
          exact FinDist.bind_congr_right _ fun _ _ => by
            rw [FinDist.map_map]; simp only [Function.comp_def, List.cons_append, List.append_assoc]
            exact FinDist.Equiv.refl _))
    exact (FinDist.bind_congr_right dS fun q _ =>
      FinDist.Equiv.pushforward _ (runExtendSubProtoFrom_seq P₁ P₂ rem (by omega) q.1.1)).trans hR.symm
/-- Compositional trace equivalence for paired list traces `(List V × List W)` of fixed prefix lengths. -/
theorem finDist_seq_pair_list_equiv {S V W : Type} [DecidableEq V] [DecidableEq W]
    (Inv : S → Prop) (L₁ K₁ : ℕ) (d₁ d₂ : FinDist (S × (List V × List W)))
    (hInv₁ : ∀ p ∈ d₁.entries, Inv p.1.1 ∧ p.1.2.1.length = L₁ ∧ p.1.2.2.length = K₁)
    (hInv₂ : ∀ p ∈ d₂.entries, Inv p.1.1 ∧ p.1.2.1.length = L₁ ∧ p.1.2.2.length = K₁)
    (hd : FinDist.Equiv (d₁.map Prod.snd) (d₂.map Prod.snd))
    (step : S → FinDist (S × (List V × List W))) (tr₂ : FinDist (List V × List W))
    (hstep : ∀ s, Inv s → FinDist.Equiv ((step s).map Prod.snd) tr₂) :
    FinDist.Equiv
      ((d₁.bind fun st => (step st.1).map fun st' =>
          (st'.1, (st.2.1 ++ st'.2.1, st.2.2 ++ st'.2.2))).map Prod.snd)
      ((d₂.bind fun st => (step st.1).map fun st' =>
          (st'.1, (st.2.1 ++ st'.2.1, st.2.2 ++ st'.2.2))).map Prod.snd) := by
  intro tr
  have hfact : ∀ d : FinDist (S × (List V × List W)),
      (∀ p ∈ d.entries, Inv p.1.1 ∧ p.1.2.1.length = L₁ ∧ p.1.2.2.length = K₁) →
      ((d.bind fun st => (step st.1).map fun st' =>
          (st'.1, (st.2.1 ++ st'.2.1, st.2.2 ++ st'.2.2))).map Prod.snd).prob tr =
        if L₁ ≤ tr.1.length ∧ K₁ ≤ tr.2.length then
          (d.map Prod.snd).prob (tr.1.take L₁, tr.2.take K₁) * tr₂.prob (tr.1.drop L₁, tr.2.drop K₁)
        else 0 := by
    intro d hInv; rw [FinDist.map_bind, FinDist.prob_bind]
    have hcomp : ∀ p : (S × (List V × List W)) × ℚ,
        (((step p.1.1).map fun st' =>
            (st'.1, (p.1.2.1 ++ st'.2.1, p.1.2.2 ++ st'.2.2))).map Prod.snd).prob tr =
        FinDist.sumQ (step p.1.1).entries (fun q =>
          if (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) = tr then q.2 else 0) := fun _ => by
      rw [FinDist.map_map, FinDist.prob_map]; rfl
    by_cases hlen : L₁ ≤ tr.1.length ∧ K₁ ≤ tr.2.length
    · simp only [hlen, and_self, ↓reduceIte]; rw [FinDist.prob_map, ← sumQ_mul_right']
      apply FinDist.sumQ_congr; intro p hp; rw [hcomp p]
      have hpL := (hInv p hp).2.1; have hpK := (hInv p hp).2.2
      by_cases htake : p.1.2 = (tr.1.take L₁, tr.2.take K₁)
      · have hinner : FinDist.sumQ (step p.1.1).entries (fun q =>
            if (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) = tr then q.2 else 0) =
            ((step p.1.1).map Prod.snd).prob (tr.1.drop L₁, tr.2.drop K₁) := by
          rw [FinDist.prob_map]; apply FinDist.sumQ_congr; intro q _
          have hiff : (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) = tr ↔
              q.1.2 = (tr.1.drop L₁, tr.2.drop K₁) :=
            ⟨fun heq => Prod.ext
              (by simpa [List.drop_append, hpL] using congrArg (List.drop L₁) (congrArg Prod.fst heq))
              (by simpa [List.drop_append, hpK] using congrArg (List.drop K₁) (congrArg Prod.snd heq)),
             fun heq => Prod.ext
              (by rw [congrArg Prod.fst htake, congrArg Prod.fst heq, List.take_append_drop])
              (by rw [congrArg Prod.snd htake, congrArg Prod.snd heq, List.take_append_drop])⟩
          by_cases hq : q.1.2 = (tr.1.drop L₁, tr.2.drop K₁)
          · have h1 := hiff.mpr hq; simp only [h1, ↓reduceIte]; simp only [hq, ↓reduceIte]
          · have h1 := mt hiff.mp hq; simp only [h1, hq, ↓reduceIte]
        rw [hinner, hstep p.1.1 (hInv p hp).1 _]; simp [htake]
      · have hz : FinDist.sumQ (step p.1.1).entries (fun q =>
            if (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) = tr then q.2 else 0) = 0 :=
          (FinDist.sumQ_congr fun q _ => by
            have hne : (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) ≠ tr := fun heq => htake (Prod.ext
              (by simpa [List.take_append, hpL] using congrArg (List.take L₁) (congrArg Prod.fst heq))
              (by simpa [List.take_append, hpK] using congrArg (List.take K₁) (congrArg Prod.snd heq)))
            simp [hne]).trans (sumQ_zero' _)
        rw [hz]; simp [htake]
    · simp only [hlen, ↓reduceIte]
      refine (FinDist.sumQ_congr fun p hp => ?_).trans (sumQ_zero' _)
      rw [hcomp p]; have hpL := (hInv p hp).2.1; have hpK := (hInv p hp).2.2
      have hz : FinDist.sumQ (step p.1.1).entries (fun q =>
          if (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) = tr then q.2 else 0) = 0 :=
        (FinDist.sumQ_congr fun q _ => by
          have hne : (p.1.2.1 ++ q.1.2.1, p.1.2.2 ++ q.1.2.2) ≠ tr := fun heq => by
            have h1 := congrArg List.length (congrArg Prod.fst heq)
            have h2 := congrArg List.length (congrArg Prod.snd heq)
            simp only [List.length_append, hpL, hpK] at h1 h2; omega
          simp [hne]).trans (sumQ_zero' _)
      rw [hz]; ring
  rw [hfact d₁ hInv₁, hfact d₂ hInv₂]; split_ifs
  · rw [hd (tr.1.take L₁, tr.2.take K₁)]
  · rfl
/-- Compositional two-party stage specification for Section 5.1 `ExtendSubProto`s. -/
structure ExtendStageOK {i w : ℕ} {α : Type} (P : ExtendSubProto i w)
    (aliceEq bobEq : α → α → Prop) (inSt outSt : α → TableState 2 i w) : Prop where
  -- Deterministic final state, fixed trace/peek lengths, and exact `ℚ` Alice/Bob view equivalence.
  final_eq : ∀ a st, ExtendReachableAt P (inSt a) P.steps st → st = outSt a
  lens_ok : ∃ aLen bLen : ℕ, ∀ a p, p ∈ (runExtendSubProto P (inSt a)).entries →
    p.1.2.1.length = P.steps ∧ p.1.2.2.1.length = aLen ∧ p.1.2.2.2.length = bLen
  alice_equiv : ∀ a a', aliceEq a a' →
    FinDist.Equiv ((runExtendSubProto P (inSt a)).map fun p => viewOfTrace .alice p.2)
      ((runExtendSubProto P (inSt a')).map fun p => viewOfTrace .alice p.2)
  bob_equiv : ∀ a a', bobEq a a' →
    FinDist.Equiv ((runExtendSubProto P (inSt a)).map fun p => viewOfTrace .bob p.2)
      ((runExtendSubProto P (inSt a')).map fun p => viewOfTrace .bob p.2)
/-- Empty `ExtendSubProto.nil` satisfies `ExtendStageOK`. -/
theorem extendStageOK_nil {i w : ℕ} {α : Type} {ae be : α → α → Prop} {st : α → TableState 2 i w} :
    ExtendStageOK ExtendSubProto.nil ae be st st :=
  ⟨fun _ _ h => by cases h; rfl, ⟨0, 0, fun _ p hp => by
    simp only [runExtendSubProto, runExtendSubProtoFrom, ExtendSubProto.nil, FinDist.pure,
      List.mem_singleton] at hp
    rw [hp]; exact ⟨rfl, rfl, rfl⟩⟩, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩
/-- Sequential composition preserves `ExtendStageOK`. -/
theorem extendStageOK_seq {i w : ℕ} {α : Type} {P₁ P₂ : ExtendSubProto i w} {ae be : α → α → Prop}
    {s₀ s₁ s₂ : α → TableState 2 i w} (h₁ : ExtendStageOK P₁ ae be s₀ s₁)
    (h₂ : ExtendStageOK P₂ ae be s₁ s₂) : ExtendStageOK (P₁.seq P₂) ae be s₀ s₂ := by
  obtain ⟨a1, b1, hl1⟩ := h₁.lens_ok; obtain ⟨a2, b2, hl2⟩ := h₂.lens_ok
  have hview : ∀ (pl : Player) (a a' : α)
      (heq₁ : FinDist.Equiv ((runExtendSubProto P₁ (s₀ a)).map fun p => viewOfTrace pl p.2)
        ((runExtendSubProto P₁ (s₀ a')).map fun p => viewOfTrace pl p.2))
      (heq₂ : FinDist.Equiv ((runExtendSubProto P₂ (s₁ a)).map fun p => viewOfTrace pl p.2)
        ((runExtendSubProto P₂ (s₁ a')).map fun p => viewOfTrace pl p.2)),
      FinDist.Equiv ((runExtendSubProto (P₁.seq P₂) (s₀ a)).map fun p => viewOfTrace pl p.2)
        ((runExtendSubProto (P₁.seq P₂) (s₀ a')).map fun p => viewOfTrace pl p.2) := by
    intro pl a a' heq₁ heq₂
    let K := match pl with | .alice => a1 | .bob => b1
    let proj (p : TableState 2 i w × ExtendTrace i w) := (p.1, viewOfTrace pl p.2)
    have hrew : ∀ b, FinDist.Equiv ((runExtendSubProto (P₁.seq P₂) (s₀ b)).map fun p => viewOfTrace pl p.2)
        ((((runExtendSubProto P₁ (s₀ b)).map proj).bind fun st =>
          ((runExtendSubProto P₂ st.1).map proj).map fun st' =>
            (st'.1, (st.2.1 ++ st'.2.1, st.2.2 ++ st'.2.2))).map Prod.snd) := fun b =>
      (FinDist.Equiv.pushforward (fun p => viewOfTrace pl p.2)
        (runExtendSubProtoFrom_seq P₁ P₂ P₁.steps (Nat.le_refl _) (s₀ b))).trans (FinDist.Equiv.symm (by
          rw [FinDist.map_bind, FinDist.map_bind]
          refine (FinDist.bind_map_left _ proj _).trans (FinDist.bind_congr_right _ fun _ _ => ?_)
          rw [FinDist.map_map, FinDist.map_map, FinDist.map_map]
          cases pl <;> exact FinDist.Equiv.refl _))
    refine (hrew a).trans ((finDist_seq_pair_list_equiv (fun s => s = s₁ a ∨ s = s₁ a') P₁.steps K
      ((runExtendSubProto P₁ (s₀ a)).map proj) ((runExtendSubProto P₁ (s₀ a')).map proj)
      (fun p hp => by
        simp only [FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have hl := hl1 a q hq
        have hf := h₁.final_eq a q.1.1 (mem_runExtendSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _
          (by simpa using ExtendReachableAt.zero) q hq)
        cases pl
        · exact ⟨Or.inl hf, hl.1, hl.2.1⟩
        · exact ⟨Or.inl hf, hl.1, hl.2.2⟩)
      (fun p hp => by
        simp only [FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have hl := hl1 a' q hq
        have hf := h₁.final_eq a' q.1.1 (mem_runExtendSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _
          (by simpa using ExtendReachableAt.zero) q hq)
        cases pl
        · exact ⟨Or.inr hf, hl.1, hl.2.1⟩
        · exact ⟨Or.inr hf, hl.1, hl.2.2⟩)
      (by simp only [FinDist.map_map, proj, Function.comp_def]; exact heq₁)
      (fun s => (runExtendSubProto P₂ s).map proj)
      ((runExtendSubProto P₂ (s₁ a)).map fun p => viewOfTrace pl p.2)
      (fun s hs => by simp only [FinDist.map_map, proj, Function.comp_def]
                      rcases hs with rfl | rfl; exact .refl _; exact heq₂.symm)).trans (hrew a').symm)
  have hseqMem : ∀ (r : ℕ) (hr : r ≤ P₁.steps) (s : TableState 2 i w)
      (x : (TableState 2 i w × ExtendTrace i w) × ℚ),
      x ∈ (runExtendSubProtoFrom (P₁.seq P₂) (r + P₂.steps) (by dsimp [ExtendSubProto.seq]; omega) s).entries →
      ∃ q₁ ∈ (runExtendSubProtoFrom P₁ r hr s).entries, ∃ q₂ ∈ (runExtendSubProto P₂ q₁.1.1).entries,
        x.1 = (q₂.1.1, q₁.1.2.1 ++ q₂.1.2.1, q₁.1.2.2.1 ++ q₂.1.2.2.1, q₁.1.2.2.2 ++ q₂.1.2.2.2) := by
    intro r; induction r with
    | zero =>
      intro hr s x hx
      simp only [Nat.zero_add, runExtendSubProtoFrom_seq_suffix P₁ P₂ P₂.steps (Nat.le_refl _) s] at hx
      exact ⟨((s, [], [], []), 1), by simp [runExtendSubProtoFrom, FinDist.pure], x, hx, by
        rcases x with ⟨⟨s', v, al, bo⟩, pr⟩; rfl⟩
    | succ r ih =>
      intro hr s x hx
      have hcast : ∀ (u v : ℕ) (hu : u ≤ (P₁.seq P₂).steps) (hv : v ≤ (P₁.seq P₂).steps),
          u = v →
          runExtendSubProtoFrom (P₁.seq P₂) u hu s = runExtendSubProtoFrom (P₁.seq P₂) v hv s := by
        intro u v _ _ huv; subst huv; rfl
      rw [hcast (r + 1 + P₂.steps) ((r + P₂.steps) + 1) (by dsimp [ExtendSubProto.seq]; omega)
        (by dsimp [ExtendSubProto.seq]; omega) (by omega)] at hx
      simp only [runExtendSubProtoFrom, FinDist.bind, FinDist.map, List.mem_flatMap, List.mem_map] at hx
      have hact : (P₁.seq P₂).action
          ⟨(P₁.seq P₂).steps - (r + P₂.steps + 1), by dsimp [ExtendSubProto.seq]; omega⟩ s.vis =
          P₁.action ⟨P₁.steps - (r + 1), by omega⟩ s.vis := by
        dsimp only [ExtendSubProto.seq]
        have hlt : P₁.steps + P₂.steps - (r + P₂.steps + 1) < P₁.steps := by omega
        simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega
      rw [hact] at hx; rcases hx with ⟨qs, hqs, _, ⟨xm, hxm, rfl⟩, rfl⟩
      obtain ⟨q₁, hq₁, q₂, hq₂, hxmEq⟩ := ih (by omega) qs.1.1 xm hxm
      refine ⟨((q₁.1.1, qs.1.1.vis :: q₁.1.2.1, qs.1.2.1 ++ q₁.1.2.2.1, qs.1.2.2 ++ q₁.1.2.2.2),
        qs.2 * q₁.2), ?_, q₂, hq₂, by simp only [hxmEq, List.cons_append, List.append_assoc]⟩
      simp only [runExtendSubProtoFrom, FinDist.bind, FinDist.map, List.mem_flatMap, List.mem_map]
      exact ⟨qs, hqs, _, ⟨q₁, hq₁, rfl⟩, rfl⟩
  refine ⟨fun a st hr => ?_, ⟨a1 + a2, b1 + b2, fun a p hp => ?_⟩,
    fun a a' h => hview .alice a a' (h₁.alice_equiv a a' h) (h₂.alice_equiv a a' h),
    fun a a' h => hview .bob a a' (h₁.bob_equiv a a' h) (h₂.bob_equiv a a' h)⟩
  · obtain ⟨m, hm1, hm2⟩ := (extendReachableAt_seq_suffix P₁ P₂ (s₀ a) (Nat.le_refl _)).mp hr
    exact h₂.final_eq a st (h₁.final_eq a m hm1 ▸ hm2)
  · obtain ⟨q₁, hq₁, q₂, hq₂, hEq⟩ := hseqMem P₁.steps (Nat.le_refl _) (s₀ a) p hp
    have hm : q₁.1.1 = s₁ a := h₁.final_eq a q₁.1.1 (mem_runExtendSubProto_reachable P₁ _ P₁.steps
      (Nat.le_refl _) _ (by simpa using ExtendReachableAt.zero) q₁ hq₁)
    have hL1 := hl1 a q₁ hq₁; rw [hm] at hq₂; have hL2 := hl2 a q₂ hq₂
    rw [hEq]; simp [ExtendSubProto.seq, hL1.1, hL1.2.1, hL1.2.2, hL2.1, hL2.2.1, hL2.2.2]
private theorem runExtend_ofSubProto {i w : ℕ} (P : SubProto 2 i w) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState 2 i w),
      runExtendSubProtoFrom (ExtendSubProto.ofSubProto P) rem h st =
      (runSubProtoFrom P rem h st).map fun p => (p.1, p.2, [], [])
  | 0, _, _ => rfl
  | rem + 1, h, st => by
    have hLHS : runExtendSubProtoFrom (ExtendSubProto.ofSubProto P) (rem + 1) h st =
        (stepExtendDist (.base (P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis)) st).bind fun q =>
          (runExtendSubProtoFrom (ExtendSubProto.ofSubProto P) rem
            (by dsimp [ExtendSubProto.ofSubProto]; omega) q.1).map fun r =>
            (r.1, q.1.vis :: r.2.1, q.2.1 ++ r.2.2.1, q.2.2 ++ r.2.2.2) := rfl
    rw [hLHS]
    simp only [stepExtendDist, runSubProtoFrom, FinDist.bind, FinDist.map,
      List.flatMap_map, List.map_flatMap, List.map_map]
    congr 1
    exact List.flatMap_congr fun q _ => by
      rw [runExtend_ofSubProto P rem (by omega) q.1]
      simp [FinDist.map, List.map_map]
private theorem extendReachableAt_ofSubProto {i w : ℕ} (P : SubProto 2 i w) (st₀ : TableState 2 i w) :
    ∀ {t : ℕ} {st : TableState 2 i w},
      ExtendReachableAt (ExtendSubProto.ofSubProto P) st₀ t st → ReachableAt P st₀ t st := by
  intro t st h; induction h with
  | zero => exact .zero
  | step ht _ hact ih => cases hact with | base ha => exact .step ht ih ha
/-- Every `RWStageOK` pure card subprotocol lifts to `ExtendStageOK` with zero peeks. -/
theorem extendStageOK_ofRW {i w : ℕ} {α : Type} {P : SubProto 2 i w} {ae be : α → α → Prop}
    {s₀ s₁ : α → TableState 2 i w} (h : RWStageOK P s₀ s₁) :
    ExtendStageOK (ExtendSubProto.ofSubProto P) ae be s₀ s₁ := by
  have hvp : ∀ (pl : Player) (a : α),
      (runExtendSubProto (ExtendSubProto.ofSubProto P) (s₀ a)).map (fun p => viewOfTrace pl p.2) =
      ((runSubProto P (s₀ a)).map Prod.snd).map fun v => (v, []) := fun pl a => by
    change (runExtendSubProtoFrom (ExtendSubProto.ofSubProto P) P.steps (Nat.le_refl _) (s₀ a)).map _ = _
    rw [runExtend_ofSubProto, FinDist.map_map, FinDist.map_map]; cases pl <;> rfl
  refine ⟨fun a st hr => h.final_eq a st (extendReachableAt_ofSubProto P _ hr), ⟨0, 0, fun a p hp => ?_⟩,
    fun a a' _ => by rw [hvp .alice a, hvp .alice a']; exact FinDist.Equiv.pushforward _ (h.trace_equiv a a'),
    fun a a' _ => by rw [hvp .bob a, hvp .bob a']; exact FinDist.Equiv.pushforward _ (h.trace_equiv a a')⟩
  change p ∈ (runExtendSubProtoFrom (ExtendSubProto.ofSubProto P) P.steps (Nat.le_refl _) (s₀ a)).entries at hp
  rw [runExtend_ofSubProto] at hp; simp only [FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
  exact ⟨runSubProtoFrom_trace_length P P.steps (Nat.le_refl _) (s₀ a) q hq, rfl, rfl⟩
/-- Single `ExtendAction.extend` step satisfies `ExtendStageOK` whenever the peeked suit depends
only on the owning player's bits and the post-step visible state is input-independent. -/
theorem extendSingle_ok {n i w : ℕ} {α : Type} (owner : Fin n → Player) (p : Player)
    (src dst : Pos i w) (d0 d1 : Fin w) (xF : α → Fin n → Bool) (s₀ s₁ : α → TableState 2 i w)
    (suitF : α → Fin 2) (hsuit : ∀ a b, AgreeOn owner p (xF a) (xF b) → suitF a = suitF b)
    (happ : ∀ a (r : Fin 2), applyExtend src dst d0 d1 r (s₀ a) =
      (s₁ a, [suitF a, if r.val = 0 then heartSuit else clubSuit,
        if r.val = 0 then clubSuit else heartSuit]))
    (hvis : ∀ a b, (s₁ a).vis = (s₁ b).vis) :
    ExtendStageOK (ExtendSubProto.single (.extend p src dst d0 d1))
      (fun a b => AgreeOn owner .alice (xF a) (xF b))
      (fun a b => AgreeOn owner .bob (xF a) (xF b)) s₀ s₁ := by
  have hflat : ∀ {β γ : Type} (l : List β) (g : β → γ), l.flatMap (fun x => [g x]) = l.map g := by
    intro β γ l g; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  have hrun : ∀ a, runExtendSubProto (ExtendSubProto.single (.extend p src dst d0 d1)) (s₀ a) =
      (FinDist.uniformFin 2).map fun r => (s₁ a, [(s₁ a).vis],
        if p = .alice then [suitF a, if r.val = 0 then heartSuit else clubSuit,
          if r.val = 0 then clubSuit else heartSuit] else [],
        if p = .bob then [suitF a, if r.val = 0 then heartSuit else clubSuit,
          if r.val = 0 then clubSuit else heartSuit] else []) := by
    intro a
    simp only [runExtendSubProto, runExtendSubProtoFrom, ExtendSubProto.single, stepExtendDist, happ,
      FinDist.bind, FinDist.map, FinDist.pure, List.flatMap_map, List.map_singleton, List.append_nil,
      mul_one]
    exact congrArg FinDist.mk (hflat _ _)
  have hvEq : ∀ (pl : Player) (a b : α), AgreeOn owner pl (xF a) (xF b) →
      FinDist.Equiv
        ((runExtendSubProto (ExtendSubProto.single (.extend p src dst d0 d1)) (s₀ a)).map
          fun q => viewOfTrace pl q.2)
        ((runExtendSubProto (ExtendSubProto.single (.extend p src dst d0 d1)) (s₀ b)).map
          fun q => viewOfTrace pl q.2) := by
    intro pl a b hAg; rw [hrun a, hrun b, FinDist.map_map, FinDist.map_map]
    intro v; rw [FinDist.prob_map, FinDist.prob_map]
    refine FinDist.sumQ_congr fun r _ => ?_
    simp only [Function.comp_def, viewOfTrace, hvis a b]
    cases pl <;> cases hp : p <;> simp only [↓reduceIte]
    · rw [hsuit a b (hp ▸ hAg)]
    · rfl
    · rfl
    · rw [hsuit a b (hp ▸ hAg)]
  exact ⟨fun a st hr => by
      cases hr with | step _ h0 ha => cases h0; cases ha with | extend _ _ _ _ _ r _ =>
        exact congrArg Prod.fst (happ a r),
    ⟨if p = .alice then 3 else 0, if p = .bob then 3 else 0, fun a q hq => by
      rw [hrun a] at hq; simp only [FinDist.map, List.mem_map] at hq; rcases hq with ⟨_, _, rfl⟩
      exact ⟨rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩⟩,
    fun a b h => hvEq .alice a b h, fun a b h => hvEq .bob a b h⟩
/-- **Section 5.1 Active-Adversary Cheat Detection (`oneCard_extend_cheat_detected`):**
Honest complementary extension passes Step 14 of `copy8SubProto` (`countFirst4Hearts = 2`),
whereas cheating with the same suit is caught with `100%` certainty (`countFirst4Hearts ≠ 2`). -/
theorem oneCard_extend_cheat_detected :
    (∀ (b : Bool) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8Init b) 14 st → countFirst4Hearts st.vis = 2) ∧
    (∀ (b : Bool) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8CheatInit (bitSuit b)) 14 st → countFirst4Hearts st.vis ≠ 2) :=
  ⟨theorem3_copy8_cheat_detected.1, fun b st hr => theorem3_copy8_cheat_detected.2 (bitSuit b) st hr⟩
/-- Embeds a `SubProto 2 inSlots w₁` into a wider workspace `w₁ + w₂`, leaving slots `≥ w₁` untouched. -/
def embedWorkSubProto {i w₁ w₂ : ℕ} (P : SubProto 2 i w₁) : SubProto 2 i (w₁ + w₂) where
  steps := P.steps
  action t vis :=
    let emb := finCastEmb w₁ (w₁ + w₂) (Nat.le_add_right w₁ w₂)
    match P.action t ⟨vis.inpVis, fun j => vis.workVis (emb j)⟩ with
    | .move p src dst => .move p (src.map id emb) (dst.map id emb)
    | .turn p pos => .turn p (pos.map id emb)
    | .shuffle p spec => .shuffle p (liftShuffleSpec emb spec)
/-- Concatenates a primary workspace `w₁` with a trailing workspace `w₂` (`w₁ + w₂` slots). -/
def joinWork {w₁ w₂ : ℕ} (u : Fin w₁ → Slot 2) (v : Fin w₂ → Slot 2) : Fin (w₁ + w₂) → Slot 2 :=
  fun j => if h : j.val < w₁ then u ⟨j.val, h⟩ else v ⟨j.val - w₁, by omega⟩
/-- Concatenates a primary visible workspace with a trailing visible workspace. -/
def joinWorkVis {i w₁ w₂ : ℕ} (vis : VisState 2 i w₁) (v : Fin w₂ → VisSlot 2) :
    VisState 2 i (w₁ + w₂) :=
  ⟨vis.inpVis, fun j => if h : j.val < w₁ then vis.workVis ⟨j.val, h⟩ else v ⟨j.val - w₁, by omega⟩⟩
private theorem embedWork_spec {i w₁ w₂ : ℕ} (P : SubProto 2 i w₁) (tail : Fin w₂ → Slot 2) :
    (∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState 2 i w₁),
      runSubProtoFrom (embedWorkSubProto (w₂ := w₂) P) rem h ⟨st.inp, joinWork st.work tail⟩ =
      (runSubProtoFrom P rem h st).map fun p =>
        (⟨p.1.inp, joinWork p.1.work tail⟩, p.2.map fun v => joinWorkVis v fun k => (tail k).vis)) ∧
    (∀ {t : ℕ} (st₀ : TableState 2 i w₁) {st : TableState 2 i (w₁ + w₂)},
      ReachableAt (embedWorkSubProto (w₂ := w₂) P) ⟨st₀.inp, joinWork st₀.work tail⟩ t st →
      ∃ st', st = ⟨st'.inp, joinWork st'.work tail⟩ ∧ ReachableAt P st₀ t st') := by
  let emb := finCastEmb w₁ (w₁ + w₂) (Nat.le_add_right w₁ w₂)
  have hvisEq : ∀ s : TableState 2 i w₁,
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).vis =
        joinWorkVis s.vis fun k => (tail k).vis :=
    fun s => VisState.ext rfl (funext fun j => by
      simp only [TableState.vis, joinWork, joinWorkVis]; split_ifs <;> rfl)
  have hresVis : ∀ s : TableState 2 i w₁,
      (⟨(⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).vis.inpVis,
        fun j => (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).vis.workVis (emb j)⟩ :
        VisState 2 i w₁) = s.vis :=
    fun s => VisState.ext rfl (funext fun j => by simp [TableState.vis, joinWork, emb, finCastEmb, j.isLt])
  have hset : ∀ (s : TableState 2 i w₁) (pos : Pos i w₁) (v : Slot 2),
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).set (pos.map id emb) v =
      ⟨(s.set pos v).inp, joinWork (s.set pos v).work tail⟩ := fun s pos v => by
    cases pos with | inl _ => rfl | inr k =>
      refine TableState.ext rfl (funext fun j => ?_)
      simp only [TableState.set, joinWork, Sum.map_inr, emb, finCastEmb, Function.Embedding.coeFn_mk]
      by_cases hj : j.val < w₁
      · by_cases hjk : j = Fin.castLE (Nat.le_add_right w₁ w₂) k
        · subst hjk; simp [k.isLt]
        · have hne : (⟨j.val, hj⟩ : Fin w₁) ≠ k := fun e => hjk (Fin.ext (by simpa using congrArg Fin.val e))
          simp [hj, hjk, hne]
      · simp [hj, show j ≠ Fin.castLE (Nat.le_add_right w₁ w₂) k from fun e => hj (by rw [e]; exact k.isLt)]
  have hget : ∀ (s : TableState 2 i w₁) (pos : Pos i w₁),
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).get (pos.map id emb) = s.get pos :=
    fun s pos => by cases pos with | inl _ => rfl | inr k => simp [TableState.get, joinWork, emb, finCastEmb, k.isLt]
  have hmove : ∀ (s : TableState 2 i w₁) (src dst : Pos i w₁),
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).moveSlot (src.map id emb) (dst.map id emb) =
      ⟨(s.moveSlot src dst).inp, joinWork (s.moveSlot src dst).work tail⟩ := fun s src dst => by
    simp only [TableState.moveSlot, hget]
    have hinj : src.map id emb = dst.map id emb ↔ src = dst := by
      cases src <;> cases dst <;> simp [emb.injective.eq_iff]
    by_cases heq : src = dst; · subst heq; simp
    · simp only [heq, show ¬(src.map id emb = dst.map id emb) from fun h => heq (hinj.mp h), ↓reduceIte]
      cases s.get dst with | some _ => rfl | none => rw [hset, hset]
  have hturn : ∀ (s : TableState 2 i w₁) (pos : Pos i w₁),
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).turnAt (pos.map id emb) =
      ⟨(s.turnAt pos).inp, joinWork (s.turnAt pos).work tail⟩ :=
    fun s pos => by simp only [TableState.turnAt, hget, hset]
  have hperm : ∀ (s : TableState 2 i w₁) (π : Equiv.Perm (Fin w₁)),
      (⟨s.inp, joinWork s.work tail⟩ : TableState 2 i (w₁ + w₂)).permWork (liftPerm emb π) =
      ⟨(s.permWork π).inp, joinWork (s.permWork π).work tail⟩ := fun s π => TableState.ext rfl (funext fun j => by
    simp only [TableState.permWork, joinWork]
    by_cases hj : j.val < w₁
    · conv_lhs => rw [show j = emb ⟨j.val, hj⟩ from Fin.ext rfl]
      rw [show (liftPerm emb π)⁻¹ (emb ⟨j.val, hj⟩) = emb (π⁻¹ ⟨j.val, hj⟩) from liftPerm_apply_emb emb π⁻¹ _]
      simp [emb, finCastEmb, hj]
    · have hnone : embIdx? emb j = none := by
        unfold embIdx?; rw [List.find?_eq_none]; intro k _
        simp only [decide_eq_true_eq]; intro e; exact hj (by rw [← e]; exact k.isLt)
      rw [show (liftPerm emb π)⁻¹ j = j by simp [liftPerm, hnone]]; simp [hj])
  refine ⟨?_, ?_⟩
  · intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro h st
      have hact : (embedWorkSubProto (w₂ := w₂) P).action
          ⟨(embedWorkSubProto (w₂ := w₂) P).steps - (rem + 1), by dsimp [embedWorkSubProto]; omega⟩
          (⟨st.inp, joinWork st.work tail⟩ : TableState 2 i (w₁ + w₂)).vis =
          match P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis with
          | .move p a b => .move p (a.map id emb) (b.map id emb)
          | .turn p a => .turn p (a.map id emb)
          | .shuffle p sp => .shuffle p (liftShuffleSpec emb sp) := by
        dsimp only [embedWorkSubProto]; rw [hresVis st]
      have hst : stepActionDist (match P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis with
          | .move p a b => .move p (a.map id emb) (b.map id emb) | .turn p a => .turn p (a.map id emb)
          | .shuffle p sp => .shuffle p (liftShuffleSpec emb sp)) ⟨st.inp, joinWork st.work tail⟩ =
          (stepActionDist (P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis) st).map
            fun s' => ⟨s'.inp, joinWork s'.work tail⟩ := by
        cases P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis with
        | move _ _ _ => simp [stepActionDist, FinDist.pure, FinDist.map, hmove]
        | turn _ _ => simp [stepActionDist, FinDist.pure, FinDist.map, hturn]
        | shuffle _ _ =>
          simp only [stepActionDist, liftShuffleSpec, FinDist.map, FinDist.uniform, List.map_map,
            List.length_map]
          congr 1; exact List.map_congr_left fun π _ => Prod.ext (hperm st π) rfl
      have hLHS : runSubProtoFrom (embedWorkSubProto (w₂ := w₂) P) (rem + 1) h
            ⟨st.inp, joinWork st.work tail⟩ =
          (stepActionDist ((embedWorkSubProto (w₂ := w₂) P).action
              ⟨(embedWorkSubProto (w₂ := w₂) P).steps - (rem + 1), by dsimp [embedWorkSubProto]; omega⟩
              (⟨st.inp, joinWork st.work tail⟩ : TableState 2 i (w₁ + w₂)).vis)
            ⟨st.inp, joinWork st.work tail⟩).bind fun q =>
            (runSubProtoFrom (embedWorkSubProto (w₂ := w₂) P) rem
              (by dsimp [embedWorkSubProto]; omega) q).map
              fun r => (r.1, q.vis :: r.2) := rfl
      rw [hLHS, hact, hst]
      simp only [runSubProtoFrom, FinDist.bind, FinDist.map, List.flatMap_map, List.map_flatMap,
        List.map_map]
      congr 1
      exact List.flatMap_congr fun q _ => by
        rw [ih (by omega) q.1]; simp [FinDist.map, List.map_map, hvisEq]
  · intro t st₀ st hr; induction hr with
    | zero => exact ⟨st₀, rfl, .zero⟩
    | step ht _ hact ih =>
      rcases ih with ⟨sm, rfl, hsm⟩
      have htP : _ < P.steps := ht
      dsimp only [embedWorkSubProto] at hact; rw [hresVis sm] at hact
      cases hA : P.action ⟨_, htP⟩ sm.vis with
      | move p src dst =>
        rw [hA] at hact; cases hact
        exact ⟨sm.moveSlot src dst, hmove sm src dst,
          ReachableAt.step htP hsm (by rw [hA]; exact ActionStep.move p src dst sm)⟩
      | turn p pos =>
        rw [hA] at hact; cases hact
        exact ⟨sm.turnAt pos, hturn sm pos,
          ReachableAt.step htP hsm (by rw [hA]; exact ActionStep.turn p pos sm)⟩
      | shuffle p sp =>
        rw [hA] at hact; cases hact with | shuffle _ _ π hπ _ =>
          rcases List.mem_map.mp hπ with ⟨π₀, hπ₀, rfl⟩
          exact ⟨sm.permWork π₀, hperm sm π₀,
            ReachableAt.step htP hsm (by rw [hA]; exact ActionStep.shuffle p sp π₀ hπ₀ sm)⟩
/-- Sparse 1-card commitment into `2 * n` slots (bit `i` at even slot `2 * i`, odd slots empty). -/
def encodeInput1CardSparse {n : ℕ} (x : Fin n → Bool) : Fin (2 * n) → Slot 2 :=
  fun k => if k.val % 2 = 0 then faceDownSlot (bitSuit (x ⟨k.val / 2, by omega⟩)) else none
/-- Sequential `n`-step Section 5.1 extension lifting `encodeInput1CardSparse` to `encodeInput2Card`. -/
def liftExtendPrefix {n w : ℕ} (owner : Fin n → Player) :
    (k : ℕ) → k ≤ n → ExtendSubProto (2 * n) (w + 2 * n)
  | 0, _ => ExtendSubProto.nil
  | k + 1, hk =>
    (liftExtendPrefix owner k (by omega)).seq
      (ExtendSubProto.single (.extend (owner ⟨k, hk⟩) (.inl ⟨2 * k, by omega⟩) (.inl ⟨2 * k + 1, by omega⟩)
        ⟨w + 2 * k, by omega⟩ ⟨w + 2 * k + 1, by omega⟩))
/-- **Section 5.1 Read-Only 1-Card Lift (`oneCard_readOnly_lift`):**
Every read-only `CommittedSecure` 2-card protocol lifts to a card-conserving Section 5.1
1-card-input `ExtendProtocol` with identical correctness and two-party `ExtendSecure` security
using `n` complementary `{♡, ♣}` helper pairs (`2 * n` extra slots). -/
theorem oneCard_readOnly_lift {n w : ℕ} (owner : Fin n → Player) (proto : ObliviousProtocol 2 (2 * n) w)
    (f : (Fin n → Bool) → Bool) (hcomp : Computes proto encodeInput2Card f)
    (hsec : CommittedSecure proto encodeInput2Card) :
    ∃ ext : ExtendProtocol (2 * n) (w + 2 * n),
      ext.steps = n + proto.steps ∧ ExtendComputes ext encodeInput1CardSparse f ∧
      ExtendSecure owner ext encodeInput1CardSparse := by
  let tailInit : Fin (2 * n) → Slot 2 :=
    fun j => faceDownSlot (if j.val % 2 = 0 then heartSuit else clubSuit)
  let inpMid (k : ℕ) (x : Fin n → Bool) : Fin (2 * n) → Slot 2 := fun j =>
    if j.val < 2 * k then encodeInput2Card x j else encodeInput1CardSparse x j
  let tailMid (k : ℕ) (x : Fin n → Bool) : Fin (2 * n) → Slot 2 := fun j =>
    if j.val < 2 * k then if j.val % 2 = 0 then faceDownSlot (bitSuit (x ⟨j.val / 2, by omega⟩)) else none
    else tailInit j
  have hpre : ∀ (k : ℕ) (hk : k ≤ n),
      (liftExtendPrefix (w := w) owner k hk).steps = k ∧
      ExtendStageOK (liftExtendPrefix (w := w) owner k hk) (AgreeOn owner .alice) (AgreeOn owner .bob)
        (fun x => ⟨encodeInput1CardSparse x, joinWork proto.initDeck tailInit⟩)
        (fun x => ⟨inpMid k x, joinWork proto.initDeck (tailMid k x)⟩) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨rfl, ?_⟩
      have h0 : (fun x => (⟨inpMid 0 x, joinWork proto.initDeck (tailMid 0 x)⟩ :
          TableState 2 (2 * n) (w + 2 * n))) =
          fun x => ⟨encodeInput1CardSparse x, joinWork proto.initDeck tailInit⟩ :=
        funext fun x => TableState.ext (funext fun j => by simp [inpMid]) (funext fun j => by
          simp only [joinWork, tailMid]; split_ifs <;> simp_all)
      rw [h0]; exact extendStageOK_nil
    | succ k ih =>
      intro hk; obtain ⟨hsk, hok⟩ := ih (by omega)
      have hstepOK := extendSingle_ok owner (owner ⟨k, hk⟩) (.inl ⟨2 * k, by omega⟩)
        (.inl ⟨2 * k + 1, by omega⟩) ⟨w + 2 * k, by omega⟩ ⟨w + 2 * k + 1, by omega⟩ id
        (fun x => ⟨inpMid k x, joinWork proto.initDeck (tailMid k x)⟩)
        (fun x => ⟨inpMid (k + 1) x, joinWork proto.initDeck (tailMid (k + 1) x)⟩)
        (fun x => bitSuit (x ⟨k, hk⟩)) (fun a b h => congrArg bitSuit (h ⟨k, hk⟩ rfl)) (fun x r => by
          have hg0 : (⟨inpMid k x, joinWork proto.initDeck (tailMid k x)⟩ :
              TableState 2 (2 * n) (w + 2 * n)).get (.inl ⟨2 * k, by omega⟩) =
              faceDownSlot (bitSuit (x ⟨k, hk⟩)) := by
            simp [TableState.get, inpMid, encodeInput1CardSparse, show (2 * k) % 2 = 0 by omega]
          have hg1 : (⟨inpMid k x, joinWork proto.initDeck (tailMid k x)⟩ :
              TableState 2 (2 * n) (w + 2 * n)).get (.inl ⟨2 * k + 1, by omega⟩) = none := by
            simp [TableState.get, inpMid, encodeInput1CardSparse, show ¬(2 * k + 1 < 2 * k) by omega,
              show (2 * k + 1) % 2 = 1 by omega]
          have hw0 : joinWork proto.initDeck (tailMid k x) ⟨w + 2 * k, by omega⟩ =
              faceDownSlot heartSuit := by
            simp [joinWork, tailMid, tailInit, show ¬(w + 2 * k < w) by omega, show (2 * k) % 2 = 0 by omega]
          have hw1 : joinWork proto.initDeck (tailMid k x) ⟨w + 2 * k + 1, by omega⟩ =
              faceDownSlot clubSuit := by
            simp [joinWork, tailMid, tailInit, show ¬(w + 2 * k + 1 < w) by omega,
              show w + 2 * k + 1 - w = 2 * k + 1 by omega, show ¬(2 * k + 1 < 2 * k) by omega,
              show (2 * k + 1) % 2 = 1 by omega]
          simp only [applyExtend, hg0, hg1, hw0, hw1, faceDownSlot,
            show clubSuit = flipSuit heartSuit by decide, ↓reduceIte, Prod.mk.injEq, and_true]
          refine TableState.ext (funext fun j => ?_) (funext fun j => ?_)
          · simp only [TableState.set, inpMid]
            by_cases hj : j = ⟨2 * k + 1, by omega⟩
            · subst hj; simp [encodeInput2Card, faceDownSlot, show 2 * k + 1 < 2 * (k + 1) by omega,
                show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
            · have hne : j.val ≠ 2 * k + 1 := fun e => hj (Fin.ext e)
              by_cases hlt : j.val < 2 * k; · simp [hj, hlt, show j.val < 2 * (k + 1) by omega]
              by_cases h2k : j.val = 2 * k
              · simp [hj, h2k, encodeInput2Card, encodeInput1CardSparse, show (2 * k) % 2 = 0 by omega]
              · simp [hj, hlt, show ¬(j.val < 2 * (k + 1)) by omega]
          · simp only [TableState.set, joinWork, tailMid]
            by_cases hj1 : j = ⟨w + 2 * k + 1, by omega⟩
            · subst hj1; simp [show ¬(w + 2 * k + 1 < w) by omega,
                show w + 2 * k + 1 - w = 2 * k + 1 by omega,
                show 2 * k + 1 < 2 * (k + 1) by omega, show (2 * k + 1) % 2 = 1 by omega]
            · by_cases hj0 : j = ⟨w + 2 * k, by omega⟩
              · subst hj0; simp [hj1, faceDownSlot, show ¬(w + 2 * k < w) by omega,
                  show 2 * k < 2 * (k + 1) by omega, show (2 * k) % 2 = 0 by omega]
              · have hne0 : j.val ≠ w + 2 * k := fun e => hj0 (Fin.ext e)
                have hne1 : j.val ≠ w + 2 * k + 1 := fun e => hj1 (Fin.ext e)
                by_cases hltw : j.val < w; · simp [hj1, hj0, hltw]
                · simp only [hj1, hj0, ↓reduceIte, hltw, ↓reduceDIte]
                  by_cases hlk : j.val - w < 2 * k
                  · simp [hlk, show j.val - w < 2 * (k + 1) by omega]
                  · simp [hlk, show ¬(j.val - w < 2 * (k + 1)) by omega])
        (fun x₁ x₂ => VisState.ext (funext fun j => by
          simp only [TableState.vis, inpMid, encodeInput2Card, encodeInput1CardSparse]; split_ifs <;> rfl)
          (funext fun j => by simp only [TableState.vis, joinWork, tailMid, tailInit]; split_ifs <;> rfl))
      exact ⟨by dsimp [liftExtendPrefix, ExtendSubProto.seq, ExtendSubProto.single]; omega,
        extendStageOK_seq hok hstepOK⟩
  obtain ⟨hstepsPre, hokPre⟩ := hpre n (Nat.le_refl n)
  let tailFin (x : Fin n → Bool) : Fin (2 * n) → Slot 2 := tailMid n x
  have hinpFin : ∀ x, inpMid n x = encodeInput2Card x := fun x => funext fun j => by simp [inpMid, j.isLt]
  let P2 : ExtendSubProto (2 * n) (w + 2 * n) :=
    ExtendSubProto.ofSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
  let ext : ExtendProtocol (2 * n) (w + 2 * n) :=
    { toExtendSubProto := (liftExtendPrefix owner n (Nat.le_refl n)).seq P2
      initDeck := joinWork proto.initDeck tailInit
      outputOf := fun st =>
        proto.outputOf ⟨st.inp, fun j => st.work (finCastEmb w (w + 2 * n) (Nat.le_add_right _ _) j)⟩ }
  refine ⟨ext, by dsimp [ext, P2, ExtendSubProto.seq, ExtendSubProto.ofSubProto, embedWorkSubProto]; omega,
    ?_, ?_⟩
  · intro x st hr
    obtain ⟨m, hm1, hm2⟩ := (extendReachableAt_seq_suffix _ P2 _ (Nat.le_refl _)).mp hr
    rw [hokPre.final_eq x m hm1, hinpFin x] at hm2
    obtain ⟨st', rfl, hr'⟩ := (embedWork_spec proto.toSubProto (tailFin x)).2
      ⟨encodeInput2Card x, proto.initDeck⟩ (extendReachableAt_ofSubProto _ _ hm2)
    have heq : (⟨st'.inp, fun j => joinWork st'.work (tailFin x)
        (finCastEmb w (w + 2 * n) (Nat.le_add_right w (2 * n)) j)⟩ : TableState 2 (2 * n) w) = st' :=
      TableState.ext rfl (funext fun j => by simp [joinWork, finCastEmb, j.isLt])
    dsimp only [ext]; rw [heq]; exact hcomp x st' hr'
  · intro pl x₁ x₂ hAg
    obtain ⟨a1, b1, hl1⟩ := hokPre.lens_ok
    have htv : ∀ x : Fin n → Bool, (fun k => (tailFin x k).vis) =
        fun k => if k.val % 2 = 0 then VisSlot.faceDown else VisSlot.empty := fun x => funext fun k => by
      simp only [tailFin, tailMid, k.isLt, ↓reduceIte]; split_ifs <;> rfl
    have hsecP : ∀ a b, FinDist.Equiv
        ((runSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
          ⟨encodeInput2Card a, joinWork proto.initDeck (tailFin a)⟩).map Prod.snd)
        ((runSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
          ⟨encodeInput2Card b, joinWork proto.initDeck (tailFin b)⟩).map Prod.snd) := fun a b => by
      have hspec : ∀ y, runSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
          ⟨encodeInput2Card y, joinWork proto.initDeck (tailFin y)⟩ =
          (runSubProto proto.toSubProto ⟨encodeInput2Card y, proto.initDeck⟩).map fun p =>
            (⟨p.1.inp, joinWork p.1.work (tailFin y)⟩,
              p.2.map fun v => joinWorkVis v fun k => (tailFin y k).vis) := fun y =>
        (embedWork_spec proto.toSubProto (tailFin y)).1 proto.steps (Nat.le_refl _)
          ⟨encodeInput2Card y, proto.initDeck⟩
      rw [hspec a, hspec b, htv a, htv b, FinDist.map_map, FinDist.map_map]
      have h1 : ∀ y, ((runSubProto proto.toSubProto
          ⟨encodeInput2Card y, proto.initDeck⟩).map (Prod.snd ∘
            fun (p : TableState 2 (2 * n) w × List (VisState 2 (2 * n) w)) =>
              ((⟨p.1.inp, joinWork p.1.work (tailFin y)⟩ : TableState 2 (2 * n) (w + 2 * n)),
                p.2.map fun v =>
                  joinWorkVis v fun (k : Fin (2 * n)) =>
                    if k.val % 2 = 0 then VisSlot.faceDown else VisSlot.empty))) =
          ((runProtocol proto (encodeInput2Card y)).map Prod.snd).map
            (fun (tr : List (VisState 2 (2 * n) w)) =>
              tr.tail.map fun v =>
                joinWorkVis v fun (k : Fin (2 * n)) =>
                  if k.val % 2 = 0 then VisSlot.faceDown else VisSlot.empty) :=
        fun y => by simp [runProtocol, runSubProto, FinDist.map_map, Function.comp_def]
      rw [h1 a, h1 b]; exact FinDist.Equiv.pushforward _ (hsec a b)
    have hP2v : ∀ b, FinDist.Equiv ((runExtendSubProto P2 ⟨inpMid n b, joinWork proto.initDeck (tailFin b)⟩).map
        fun p => viewOfTrace pl p.2) (((runSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
        ⟨encodeInput2Card b, joinWork proto.initDeck (tailFin b)⟩).map Prod.snd).map fun v => (v, [])) :=
      fun b => by
        rw [hinpFin b]
        change ((runExtendSubProtoFrom (ExtendSubProto.ofSubProto
          (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)) proto.steps (Nat.le_refl _) _).map _).Equiv _
        rw [runExtend_ofSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto) proto.steps
          (Nat.le_refl _) _, FinDist.map_map, FinDist.map_map]
        cases pl <;> exact FinDist.Equiv.refl _
    let K := match pl with | .alice => a1 | .bob => b1
    let proj (p : TableState 2 (2 * n) (w + 2 * n) × ExtendTrace (2 * n) (w + 2 * n)) :=
      (p.1, viewOfTrace pl p.2)
    have hrew : ∀ b, FinDist.Equiv ((runExtendSubProto ext.toExtendSubProto
        ⟨encodeInput1CardSparse b, joinWork proto.initDeck tailInit⟩).map fun p => viewOfTrace pl p.2)
        ((((runExtendSubProto (liftExtendPrefix owner n (Nat.le_refl n))
            ⟨encodeInput1CardSparse b, joinWork proto.initDeck tailInit⟩).map proj).bind fun st =>
          ((runExtendSubProto P2 st.1).map proj).map fun st' =>
            (st'.1, (st.2.1 ++ st'.2.1, st.2.2 ++ st'.2.2))).map Prod.snd) := fun b =>
      (FinDist.Equiv.pushforward (fun p => viewOfTrace pl p.2)
        (runExtendSubProtoFrom_seq _ P2 _ (Nat.le_refl _) _)).trans (FinDist.Equiv.symm (by
          rw [FinDist.map_bind, FinDist.map_bind]
          refine (FinDist.bind_map_left _ proj _).trans (FinDist.bind_congr_right _ fun _ _ => ?_)
          rw [FinDist.map_map, FinDist.map_map, FinDist.map_map]
          cases pl <;> exact FinDist.Equiv.refl _))
    have hsub := (hrew x₁).trans ((finDist_seq_pair_list_equiv
      (fun s => s = ⟨inpMid n x₁, joinWork proto.initDeck (tailFin x₁)⟩ ∨
        s = ⟨inpMid n x₂, joinWork proto.initDeck (tailFin x₂)⟩)
      (liftExtendPrefix (w := w) owner n (Nat.le_refl n)).steps K _ _
      (fun p hp => by
        simp only [FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have hl := hl1 x₁ q hq
        have hf := hokPre.final_eq x₁ q.1.1 (mem_runExtendSubProto_reachable _ _ _ (Nat.le_refl _) _
          (by simpa using ExtendReachableAt.zero) q hq)
        cases pl
        · exact ⟨Or.inl hf, hl.1, hl.2.1⟩
        · exact ⟨Or.inl hf, hl.1, hl.2.2⟩)
      (fun p hp => by
        simp only [FinDist.map, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have hl := hl1 x₂ q hq
        have hf := hokPre.final_eq x₂ q.1.1 (mem_runExtendSubProto_reachable _ _ _ (Nat.le_refl _) _
          (by simpa using ExtendReachableAt.zero) q hq)
        cases pl
        · exact ⟨Or.inr hf, hl.1, hl.2.1⟩
        · exact ⟨Or.inr hf, hl.1, hl.2.2⟩)
      (by simp only [FinDist.map_map, proj, Function.comp_def]
          cases pl; exact hokPre.alice_equiv x₁ x₂ hAg; exact hokPre.bob_equiv x₁ x₂ hAg)
      (fun s => (runExtendSubProto P2 s).map proj)
      (((runSubProto (embedWorkSubProto (w₂ := 2 * n) proto.toSubProto)
        ⟨encodeInput2Card x₁, joinWork proto.initDeck (tailFin x₁)⟩).map Prod.snd).map fun v => (v, []))
      (fun s hs => by
        rw [FinDist.map_map]; dsimp only [proj, Function.comp_def]
        rcases hs with rfl | rfl
        · exact hP2v x₁
        · exact (hP2v x₂).trans (FinDist.Equiv.pushforward _ (hsecP x₂ x₁)))).trans
      (hrew x₂).symm)
    have hvf : ∀ y, ViewFrom pl ext (encodeInput1CardSparse y) =
        ((runExtendSubProto ext.toExtendSubProto
          ⟨encodeInput1CardSparse y, joinWork proto.initDeck tailInit⟩).map fun p => viewOfTrace pl p.2).map
          fun v => ((⟨encodeInput1CardSparse y, joinWork proto.initDeck tailInit⟩ :
            TableState 2 (2 * n) (w + 2 * n)).vis :: v.1, v.2) := fun y => by
      simp only [ViewFrom, runExtendProtocol, FinDist.map_map]; cases pl <;> rfl
    have hvis0 : (⟨encodeInput1CardSparse x₁, joinWork proto.initDeck tailInit⟩ :
          TableState 2 (2 * n) (w + 2 * n)).vis =
        (⟨encodeInput1CardSparse x₂, joinWork proto.initDeck tailInit⟩ :
          TableState 2 (2 * n) (w + 2 * n)).vis :=
      VisState.ext (funext fun j => by simp only [TableState.vis, encodeInput1CardSparse]; split_ifs <;> rfl) rfl
    rw [hvf x₁, hvf x₂, hvis0]; exact FinDist.Equiv.pushforward _ hsub
/-- Left-to-right `1 / (k + 1)` uniform suit-picking process (Section 5.1, Theorem 11). -/
def seqUniformPick : (m : ℕ) → FinDist (Fin m)
  | 0 => ⟨[]⟩
  | m + 1 =>
    ⟨(⟨0, Nat.zero_lt_succ m⟩, (1 : ℚ) / (m + 1 : ℚ)) ::
      (seqUniformPick m).entries.map fun p => (p.1.succ, ((m : ℚ) / (m + 1 : ℚ)) * p.2)⟩
/-- **Exact `ℚ` Uniform Suit-Picking (`uniformSuitPick_exact`):**
Both `seqUniformPick m` (Section 5.1 left-to-right `1 / (k + 1)` rule) and `FinDist.uniformFin m`
assign exact rational probability `1 / m` to every index `k : Fin m`. -/
theorem uniformSuitPick_exact (m : ℕ) (k : Fin m) :
    (seqUniformPick m).prob k = (1 : ℚ) / (m : ℚ) ∧ (FinDist.uniformFin m).prob k = (1 : ℚ) / (m : ℚ) := by
  have hseq : ∀ (m : ℕ) (k : Fin m), (seqUniformPick m).prob k = (1 : ℚ) / (m : ℚ) := by
    intro m; induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      intro k; refine Fin.cases ?_ ?_ k
      · have h00 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        simp only [seqUniformPick, FinDist.prob, FinDist.sumQ, h00, ↓reduceIte]
        have hz : ∀ l : List (Fin m × ℚ),
            FinDist.sumQ (l.map fun p => (p.1.succ, ((m : ℚ) / (m + 1 : ℚ)) * p.2))
              (fun p => if p.1 = 0 then p.2 else 0) = 0 := fun l => by
          induction l with | nil => rfl | cons a t ih' => simp [FinDist.sumQ, ih', Fin.succ_ne_zero]
        rw [hz, add_zero, Nat.cast_add, Nat.cast_one]
      · intro j
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [seqUniformPick, FinDist.prob, FinDist.sumQ, hne, ↓reduceIte, zero_add]
        have hpull : ∀ l : List (Fin m × ℚ),
            FinDist.sumQ (l.map fun p => (p.1.succ, ((m : ℚ) / (m + 1 : ℚ)) * p.2))
              (fun p => if p.1 = j.succ then p.2 else 0) =
            ((m : ℚ) / (m + 1 : ℚ)) * FinDist.sumQ l (fun p => if p.1 = j then p.2 else 0) := fun l => by
          induction l with
          | nil => simp [FinDist.sumQ]
          | cons a t ih' =>
            simp only [List.map_cons, FinDist.sumQ, Fin.succ_inj, ih']
            by_cases h : a.1 = j <;> simp [h, mul_add]
        rw [hpull, show FinDist.sumQ (seqUniformPick m).entries (fun p => if p.1 = j then p.2 else 0) =
            (seqUniformPick m).prob j from rfl, ih j]
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hm0]
  have huf : (FinDist.uniformFin m).prob k = (1 : ℚ) / (m : ℚ) := by
    have hsum : ∀ (l : List (Fin m)), l.Nodup → k ∈ l →
        FinDist.sumQ (l.map fun x => (x, (1 : ℚ) / (m : ℚ))) (fun p => if p.1 = k then p.2 else 0) =
        (1 : ℚ) / (m : ℚ) := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons a t ih =>
        intro hnd hm; rcases List.nodup_cons.mp hnd with ⟨hnt, ht⟩; simp only [List.map_cons, FinDist.sumQ]
        by_cases hak : a = k
        · subst hak
          have hz : ∀ u : List (Fin m), a ∉ u →
              FinDist.sumQ (u.map fun x => (x, (1 : ℚ) / (m : ℚ)))
                (fun p => if p.1 = a then p.2 else 0) = 0 := by
            intro u; induction u with
            | nil => intro _; rfl
            | cons b r ihr =>
              intro hnu
              simp only [List.map_cons, FinDist.sumQ,
                show b ≠ a from fun e => hnu (e ▸ List.mem_cons_self ..), ↓reduceIte, zero_add]
              exact ihr fun h => hnu (List.mem_cons_of_mem _ h)
          simp only [↓reduceIte, hz t hnt, add_zero]
        · simp only [hak, ↓reduceIte, zero_add]
          exact ih ht ((List.mem_cons.mp hm).resolve_left (Ne.symm hak))
    simpa [FinDist.uniformFin, FinDist.uniform, FinDist.prob, List.length_finRange] using
      hsum (List.finRange m) (List.nodup_finRange m) (List.mem_finRange k)
  exact ⟨hseq m k, huf⟩
private theorem seqUniformPick_map_getElem_prob {α : Type} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (a : α) :
    ((seqUniformPick l.length).map fun idx => l[idx.val]'idx.isLt).prob a =
      if a ∈ l then (1 : ℚ) / (l.length : ℚ) else 0 := by
  rw [FinDist.prob_map]
  by_cases ha : a ∈ l
  · simp only [ha, ↓reduceIte]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hinj : ∀ j : Fin l.length, l[j.val]'j.isLt = l[k]'hk ↔ j = ⟨k, hk⟩ := fun j =>
      ⟨fun h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h), fun h => by subst h; rfl⟩
    have hEq : FinDist.sumQ (seqUniformPick l.length).entries
        (fun p => if l[p.1.val]'p.1.isLt = l[k]'hk then p.2 else 0) =
        (seqUniformPick l.length).prob ⟨k, hk⟩ :=
      FinDist.sumQ_congr fun p _ => by simp only [hinj p.1]
    exact hEq.trans (uniformSuitPick_exact l.length ⟨k, hk⟩).1
  · simp only [ha, ↓reduceIte]
    refine (FinDist.sumQ_congr fun p _ => ?_).trans (sumQ_zero' _)
    have hne : l[p.1.val]'p.1.isLt ≠ a := fun h => ha (h ▸ List.getElem_mem p.1.isLt)
    simp [hne]
/-- All `6` suit placements of the 4-card auxiliary deck `{♡, ♡, ♣, ♣}` in positions `0..3`. -/
def deck4Placements : List (Fin 4 → Fin 2) :=
  [fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1, fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1,
   fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0, fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1,
   fun | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0, fun | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0]
/-- Exact `ℚ` distribution over ordered emptied slot pairs `(e₁, e₂)` when extending arbitrary
`(γ₁, γ₂) ∈ {♡, ♣}²` from a shuffled 4-card deck `{♡, ♡, ♣, ♣}` using `seqUniformPick` (§5.1). -/
def pairExtend4DeckDist (γ₁ γ₂ : Fin 2) : FinDist (Fin 4 × Fin 4) :=
  (FinDist.uniform deck4Placements).bind fun d =>
    let L₁ := (List.finRange 4).filter fun i => decide (d i = flipSuit γ₁)
    ((seqUniformPick L₁.length).map fun idx => L₁[idx.val]'idx.isLt).bind fun e₁ =>
      let L₂ := (List.finRange 4).filter fun i => decide (d i = flipSuit γ₂ ∧ i ≠ e₁)
      (seqUniformPick L₂.length).map fun idx => (e₁, L₂[idx.val]'idx.isLt)
/-- **4-Card Deck `{♡, ♡, ♣, ♣}` Blind Pair-Extension Uniformity (§5.1 / Theorem 11):**
Across all `4` suit pairs `(γ₁, γ₂) ∈ {♡, ♣}²`, every ordered distinct emptied pair `(e₁, e₂)`
occurs with exact rational probability `1 / 12`. -/
theorem pairExtend4Deck_uniform (γ₁ γ₂ : Fin 2) (e₁ e₂ : Fin 4) :
    (pairExtend4DeckDist γ₁ γ₂).prob (e₁, e₂) = if e₁ = e₂ then 0 else (1 : ℚ) / 12 := by
  have hL1 : ∀ d ∈ deck4Placements, ∀ s : Fin 2,
      ((List.finRange 4).filter fun i => decide (d i = s)).length = 2 := by decide
  have hL2 : ∀ d ∈ deck4Placements, ∀ (s₁ s₂ : Fin 2) (a : Fin 4), d a = s₁ →
      ((List.finRange 4).filter fun i => decide (d i = s₂ ∧ i ≠ a)).length =
        if s₁ = s₂ then 1 else 2 := by decide
  have hcnt : ∀ (s₁ s₂ : Fin 2) (a b : Fin 4),
      (deck4Placements.filter fun d => decide (d a = s₁ ∧ d b = s₂ ∧ b ≠ a)).length =
        if a = b then 0 else if s₁ = s₂ then 1 else 2 := by decide
  let s₁ := flipSuit γ₁; let s₂ := flipSuit γ₂
  let w : ℚ := ((1 : ℚ) / 6) * (((1 : ℚ) / 2) * ((1 : ℚ) / (if s₁ = s₂ then (1 : ℚ) else 2)))
  have hinner : ∀ d ∈ deck4Placements,
      (let L₁ := (List.finRange 4).filter fun i => decide (d i = s₁)
       ((seqUniformPick L₁.length).map fun idx => L₁[idx.val]'idx.isLt).bind fun a =>
         let L₂ := (List.finRange 4).filter fun i => decide (d i = s₂ ∧ i ≠ a)
         (seqUniformPick L₂.length).map fun idx => (a, L₂[idx.val]'idx.isLt)).prob (e₁, e₂) =
      if d e₁ = s₁ ∧ d e₂ = s₂ ∧ e₂ ≠ e₁ then
        ((1 : ℚ) / 2) * ((1 : ℚ) / (if s₁ = s₂ then (1 : ℚ) else 2))
      else 0 := by
    intro d hd
    let L₁ := (List.finRange 4).filter fun i => decide (d i = s₁)
    let L₂ (a : Fin 4) := (List.finRange 4).filter fun i => decide (d i = s₂ ∧ i ≠ a)
    rw [FinDist.prob_bind]
    have hstep : ∀ a : Fin 4,
        ((seqUniformPick (L₂ a).length).map fun idx => (a, (L₂ a)[idx.val]'idx.isLt)).prob (e₁, e₂) =
          if a = e₁ then (if e₂ ∈ L₂ e₁ then (1 : ℚ) / ((L₂ e₁).length : ℚ) else 0) else 0 := by
      intro a
      by_cases ha : a = e₁
      · subst ha; simp only [↓reduceIte, FinDist.prob_map]
        have hEq : FinDist.sumQ (seqUniformPick (L₂ a).length).entries
            (fun p => if (a, (L₂ a)[p.1.val]'p.1.isLt) = (a, e₂) then p.2 else 0) =
            ((seqUniformPick (L₂ a).length).map fun idx => (L₂ a)[idx.val]'idx.isLt).prob e₂ := by
          rw [FinDist.prob_map]; exact FinDist.sumQ_congr fun p _ => by simp
        exact hEq.trans (seqUniformPick_map_getElem_prob (L₂ a) ((List.nodup_finRange 4).filter _) e₂)
      · simp only [ha, ↓reduceIte, FinDist.prob_map]
        exact (FinDist.sumQ_congr fun p _ => by simp [ha]).trans (sumQ_zero' _)
    have hmul : FinDist.sumQ ((seqUniformPick L₁.length).map fun idx => L₁[idx.val]'idx.isLt).entries
        (fun p => p.2 * (if p.1 = e₁ then (if e₂ ∈ L₂ e₁ then (1 : ℚ) / ((L₂ e₁).length : ℚ) else 0)
          else 0)) =
        ((seqUniformPick L₁.length).map fun idx => L₁[idx.val]'idx.isLt).prob e₁ *
          (if e₂ ∈ L₂ e₁ then (1 : ℚ) / ((L₂ e₁).length : ℚ) else 0) := by
      rw [FinDist.prob, ← sumQ_mul_right']
      exact FinDist.sumQ_congr fun p _ => by split_ifs <;> ring
    rw [FinDist.sumQ_congr fun p _ => by rw [hstep p.1], hmul,
      seqUniformPick_map_getElem_prob L₁ ((List.nodup_finRange 4).filter _) e₁]
    have hm1 : e₁ ∈ L₁ ↔ d e₁ = s₁ := by simp [L₁, List.mem_finRange]
    have hm2 : e₂ ∈ L₂ e₁ ↔ d e₂ = s₂ ∧ e₂ ≠ e₁ := by simp [L₂, List.mem_finRange]
    by_cases h1 : d e₁ = s₁
    · by_cases h2 : d e₂ = s₂ ∧ e₂ ≠ e₁
      · have hlen1 : L₁.length = 2 := hL1 d hd s₁
        have hlen2 : (L₂ e₁).length = if s₁ = s₂ then 1 else 2 := hL2 d hd s₁ s₂ e₁ h1
        rcases h2 with ⟨h2a, h2b⟩
        simp only [hm1.mpr h1, hm2.mpr ⟨h2a, h2b⟩, h1, h2a, ↓reduceIte, hlen1, hlen2]
        by_cases hss : s₁ = s₂ <;> simp [hss, h2b]
      · simp [hm1.mpr h1, mt hm2.mp h2, h2]
    · simp [mt hm1.mp h1, h1]
  rw [pairExtend4DeckDist, FinDist.prob_bind]
  simp only [FinDist.uniform, sumQ_map']
  have hlenD : (deck4Placements.length : ℚ) = 6 := by decide
  have hsum : FinDist.sumQ deck4Placements
      (fun d => (1 : ℚ) / 6 * (if d e₁ = s₁ ∧ d e₂ = s₂ ∧ e₂ ≠ e₁ then
        ((1 : ℚ) / 2) * ((1 : ℚ) / (if s₁ = s₂ then (1 : ℚ) else 2)) else 0)) =
      FinDist.sumQ deck4Placements
        (fun d => if decide (d e₁ = s₁ ∧ d e₂ = s₂ ∧ e₂ ≠ e₁) then w else 0) :=
    FinDist.sumQ_congr fun d _ => by
      by_cases h : d e₁ = s₁ ∧ d e₂ = s₂ ∧ e₂ ≠ e₁ <;> simp [h, w]
  rw [hlenD, FinDist.sumQ_congr fun d hd => by rw [hinner d hd], hsum, sumQ_ite_const', hcnt s₁ s₂ e₁ e₂]
  by_cases he : e₁ = e₂ <;> by_cases hs : s₁ = s₂ <;> simp [w, he, hs] <;> norm_num
/-- Initial 6-card layout `♣ ? α ♣ ? β` for Section 5.1 / Theorem 11 blind pair extension. -/
def blindExtend6Init (α β : Fin 2) : TableState 2 0 6 :=
  ⟨Fin.elim0, fun
    | ⟨0, _⟩ => faceUpSlot clubSuit | ⟨1, _⟩ => faceDownSlot clubSuit | ⟨2, _⟩ => faceDownSlot α
    | ⟨3, _⟩ => faceUpSlot clubSuit | ⟨4, _⟩ => faceDownSlot heartSuit | ⟨5, _⟩ => faceDownSlot β⟩
/-- Extracts the two suits preceding the two face-up `♣` markers on the 6-card cyclic ring. -/
def blindExtend6Peek (st : TableState 2 0 6) : Fin 2 × Fin 2 :=
  let p₁ : Fin 6 :=
    match (List.finRange 6).find? fun i => decide (st.vis.workVis i = .faceUp clubSuit) with
    | some i => i | none => 0
  let p₂ : Fin 6 := ⟨(p₁.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
  let suitAt (k : Fin 6) : Fin 2 := match st.work k with | some cd => cd.suit | none => 0
  (suitAt ⟨(p₁.val + 5) % 6, Nat.mod_lt _ (by decide)⟩,
    suitAt ⟨(p₂.val + 5) % 6, Nat.mod_lt _ (by decide)⟩)
/-- Exact `ℚ` joint distribution of `(publicVis, alicePeekedSuits)` under Bob's uniform cyclic
shuffle of the 6-card layout `♣ ? α ♣ ? β` (§5.1 / Theorem 11). -/
def blindPairExtend6Dist (α β : Fin 2) : FinDist (VisState 2 0 6 × (Fin 2 × Fin 2)) :=
  (FinDist.uniformFin 6).map fun r =>
    let st' := (blindExtend6Init α β).permWork (cyclicShiftPerm 6 r)
    (st'.vis, blindExtend6Peek st')
/-- **6-Card Cyclic Blind Pair-Extension Security (§5.1 / Theorem 11):**
Alice's joint `(visibleRing, peekedSuits)` distribution is identical for valid 2-card bits `0`
(`(♣, ♡)`) and `1` (`(♡, ♣)`), and public ring visibility is independent of all `(α, β)`. -/
theorem blindPairExtend6_alice_view_equiv :
    FinDist.Equiv (blindPairExtend6Dist heartSuit clubSuit) (blindPairExtend6Dist clubSuit heartSuit) ∧
    ∀ α₁ β₁ α₂ β₂ : Fin 2,
      FinDist.Equiv ((blindPairExtend6Dist α₁ β₁).map Prod.fst)
        ((blindPairExtend6Dist α₂ β₂).map Prod.fst) := by
  refine ⟨fun a => ?_, fun α₁ β₁ α₂ β₂ v => ?_⟩
  · have hshift : ∀ r : Fin 6,
        let s₁ := (blindExtend6Init heartSuit clubSuit).permWork (cyclicShiftPerm 6 r)
        let s₂ := (blindExtend6Init clubSuit heartSuit).permWork
          (cyclicShiftPerm 6 (FinDist.finAddPerm 6 3 r))
        (s₁.vis, blindExtend6Peek s₁) = (s₂.vis, blindExtend6Peek s₂) := fun r => by
      fin_cases r <;> refine Prod.ext (VisState.ext (funext fun i => Fin.elim0 i)
        (funext fun j => by fin_cases j <;> decide)) (by decide)
    have hmap : (blindPairExtend6Dist heartSuit clubSuit).prob a =
        (((FinDist.uniformFin 6).map (FinDist.finAddPerm 6 3)).map fun r =>
          let s₂ := (blindExtend6Init clubSuit heartSuit).permWork (cyclicShiftPerm 6 r)
          (s₂.vis, blindExtend6Peek s₂)).prob a := by
      rw [blindPairExtend6Dist, FinDist.map_map, FinDist.prob_map, FinDist.prob_map]
      exact FinDist.sumQ_congr fun p _ => by simp only [Function.comp_def, hshift p.1]
    exact hmap.trans (FinDist.Equiv.pushforward _ (FinDist.uniformFin_add_equiv 6 3) a)
  · simp only [blindPairExtend6Dist, FinDist.map_map, FinDist.prob_map, Function.comp_def]
    refine FinDist.sumQ_congr fun p _ => ?_
    have hv : ((blindExtend6Init α₁ β₁).permWork (cyclicShiftPerm 6 p.1)).vis =
        ((blindExtend6Init α₂ β₂).permWork (cyclicShiftPerm 6 p.1)).vis :=
      VisState.ext (funext fun i => Fin.elim0 i) (funext fun j => by
        dsimp only [TableState.vis, TableState.permWork]
        generalize (cyclicShiftPerm 6 p.1)⁻¹ j = k
        fin_cases k <;> rfl)
    rw [hv]
/-! ## Section 2: Section 5.2 Refutation Witness (`[DK21-P2-1] half_card_parity_leak`) -/
/-- Computable duplicate-free enumeration of all Boolean vectors `Fin k → Bool`. -/
def allBoolVecs : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allBoolVecs k).map (Fin.cons false) ++ (allBoolVecs k).map (Fin.cons true)
private theorem mem_allBoolVecs : ∀ {k : ℕ} (v : Fin k → Bool), v ∈ allBoolVecs k
  | 0, _ => by simp only [allBoolVecs, List.mem_singleton]; exact funext fun i => Fin.elim0 i
  | k + 1, v => by
    simp only [allBoolVecs, List.mem_append, List.mem_map]
    cases hv0 : v 0
    · exact Or.inl ⟨fun i => v i.succ, mem_allBoolVecs _,
        funext fun i => Fin.cases hv0.symm (fun _ => rfl) i⟩
    · exact Or.inr ⟨fun i => v i.succ, mem_allBoolVecs _,
        funext fun i => Fin.cases hv0.symm (fun _ => rfl) i⟩
private theorem nodup_allBoolVecs : ∀ k : ℕ, (allBoolVecs k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
    have hinj : ∀ b : Bool, Function.Injective (Fin.cons (n := k) (α := fun _ => Bool) b) :=
      fun _ _ _ h => funext fun i => by simpa using congrFun h i.succ
    refine List.nodup_append.mpr
      ⟨(nodup_allBoolVecs k).map (hinj false), (nodup_allBoolVecs k).map (hinj true), ?_⟩
    intro x hx y hy hxy; subst hxy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, hv⟩; have := congrFun hv 0; simp at this
/-- Number of `true` coordinates of `v : Fin k → Bool`. -/
def trueCount {k : ℕ} (v : Fin k → Bool) : ℕ := ((List.finRange k).filter fun i => v i).length
/-- Global XOR parity of `v : Fin k → Bool`. -/
def xorAll {k : ℕ} (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (v i)) false
private theorem xorAll_eq_trueCount_mod2 {k : ℕ} (v : Fin k → Bool) :
    xorAll v = decide (trueCount v % 2 = 1) := by
  have hgen : ∀ (l : List (Fin k)) (init : Bool),
      l.foldl (fun acc i => xor acc (v i)) init =
        xor init (decide ((l.filter fun i => v i).length % 2 = 1)) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, ih, List.filter_cons]
      cases v a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases init <;> simp
      · simp only [↓reduceIte, List.length_cons]
        cases init <;> (rcases Nat.mod_two_eq_zero_or_one (t.filter fun i => v i).length with h | h <;>
          simp [Nat.add_mod, h])
  unfold xorAll trueCount; simpa using hgen (List.finRange k) false
/-- Balanced Section 5.2 drop-heart masks (`trueCount H = m`) as a `Finset`. -/
def balancedMasks (m : ℕ) : Finset (Fin (2 * m) → Bool) :=
  Finset.univ.filter fun H => trueCount H = m
/-- Computable duplicate-free list of all balanced Section 5.2 masks (`trueCount H = m`). -/
def balancedMasksList (m : ℕ) : List (Fin (2 * m) → Bool) :=
  (allBoolVecs (2 * m)).filter fun H => decide (trueCount H = m)
private theorem mem_balancedMasksList {m : ℕ} (H : Fin (2 * m) → Bool) :
    H ∈ balancedMasksList m ↔ trueCount H = m := by
  simp [balancedMasksList, mem_allBoolVecs]
private theorem balancedMasksList_nonempty {m : ℕ} : balancedMasksList m ≠ [] := by
  let w : Fin (2 * m) → Bool := fun i => decide (i.val < m)
  have hw : trueCount w = m := by
    unfold trueCount
    have hlen : ∀ (k : ℕ) (hk : k ≤ 2 * m),
        (((List.finRange (2 * m)).take k).filter fun i => decide (i.val < m)).length = min k m := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.filter_append, List.length_append,
          ih (by omega)]
        simp only [List.getElem_finRange, List.filter_cons, List.filter_nil]
        by_cases hkm : k < m <;> simp [hkm] <;> omega
    have h2 := hlen (2 * m) (le_refl _); rw [List.take_of_length_le (by simp)] at h2
    simpa [w, Nat.min_eq_right (show m ≤ 2 * m by omega)] using h2
  intro hemp; have hm := (mem_balancedMasksList w).mpr hw; rw [hemp] at hm; cases hm
/-- Nonemptiness of `balancedMasks m`. -/
theorem balancedMasks_nonempty (m : ℕ) : (balancedMasks m).Nonempty := by
  cases hl : balancedMasksList m with
  | nil => exact absurd hl balancedMasksList_nonempty
  | cons H _ =>
    exact ⟨H, by simp [balancedMasks, (mem_balancedMasksList H).mp (hl ▸ List.mem_cons_self ..)]⟩
/-- Visible empty-slot vector `L_i` of Section 5.2 (`true` iff `×` is on the left):
`L_i = xor (xor (x i) (H i)) true`. -/
def halfCardVis {m : ℕ} (x H : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun i => xor (xor (x i) (H i)) true
/-- Physical Section 5.2 `1/2`-card slot encoding of `x` under drop-heart mask `H` into `4 * m` slots. -/
def encodeHalfCard {m : ℕ} (x H : Fin (2 * m) → Bool) : Fin (4 * m) → Slot 2 := fun k =>
  let i : Fin (2 * m) := ⟨k.val / 2, by omega⟩; let leftEmpty := halfCardVis x H i
  if k.val % 2 = 0 then if leftEmpty then none else faceDownSlot (bitSuit (x i))
  else if leftEmpty then faceDownSlot (bitSuit (!(x i))) else none
/-- Publicly visible state of `encodeHalfCard x H` deterministically recovers `halfCardVis x H`. -/
theorem halfCardVis_of_vis {m : ℕ} (x H : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    decide ((encodeHalfCard x H ⟨2 * i.val, by omega⟩).vis = .empty) = halfCardVis x H i := by
  simp only [encodeHalfCard, show (2 * i.val) % 2 = 0 by omega, show (2 * i.val) / 2 = i.val by omega,
    Fin.eta, ↓reduceIte]
  cases halfCardVis x H i <;> rfl
/-- **Section 5.2 Deterministic Global Parity Invariant (`[DK21-P2-1]`):**
For every `m`, input `x : Fin (2 * m) → Bool`, and balanced mask `H ∈ balancedMasks m`,
`xorAll (halfCardVis x H) = xor (xorAll x) (decide (m % 2 = 1))`. -/
theorem halfCardVis_xorAll {m : ℕ} (x H : Fin (2 * m) → Bool) (hH : H ∈ balancedMasks m) :
    xorAll (halfCardVis x H) = xor (xorAll x) (decide (m % 2 = 1)) := by
  have hfold : ∀ (l : List (Fin (2 * m))) (a b c : Bool),
      l.foldl (fun acc i => xor acc (halfCardVis x H i)) (xor (xor a b) c) =
      xor (xor (l.foldl (fun acc i => xor acc (x i)) a) (l.foldl (fun acc i => xor acc (H i)) b))
        (l.foldl (fun acc _ => xor acc true) c) := by
    intro l; induction l with
    | nil => intros; rfl
    | cons u t ih =>
      intro a b c; simp only [List.foldl_cons, halfCardVis]
      rw [show xor (xor (xor a b) c) (xor (xor (x u) (H u)) true) =
        xor (xor (xor a (x u)) (xor b (H u))) (xor c true) by
          cases a <;> cases b <;> cases c <;> cases x u <;> cases H u <;> rfl]
      exact ih _ _ _
  have htr : ∀ (l : List (Fin (2 * m))) (c : Bool),
      l.foldl (fun acc _ => xor acc true) c = xor c (decide (l.length % 2 = 1)) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons _ t ih =>
      intro c; simp only [List.foldl_cons, ih, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one t.length with h | h <;> cases c <;> simp [Nat.add_mod, h]
  have h1 := hfold (List.finRange (2 * m)) false false false; simp only [Bool.false_xor] at h1
  have h2 := htr (List.finRange (2 * m)) false
  simp only [List.length_finRange, Bool.false_xor, Nat.mul_mod_right] at h2
  change (List.finRange (2 * m)).foldl (fun acc i => xor acc (halfCardVis x H i)) false = _
  rw [h1, h2, show decide (0 = 1) = false by decide, Bool.xor_false]
  change xor (xorAll x) (xorAll H) = _
  rw [xorAll_eq_trueCount_mod2 H, (Finset.mem_filter.mp hH).2]
/-- Exact `ℚ` distribution over visible empty-slot vectors `halfCardVis x H` for uniform
`H ∈ balancedMasks m`. -/
def halfCardDist (m : ℕ) (x : Fin (2 * m) → Bool) : FinDist (Fin (2 * m) → Bool) :=
  (FinDist.uniform (balancedMasksList m)).map (halfCardVis x)
private theorem trueCount_comp {m : ℕ} (H : Fin (2 * m) → Bool) :
    trueCount (fun i => !(H i)) + trueCount H = 2 * m := by
  have hgen : ∀ l : List (Fin (2 * m)),
      (l.filter fun i => !(H i)).length + (l.filter fun i => H i).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.filter_cons, List.length_cons]; cases H a <;> simp <;> omega
  simpa [trueCount] using hgen (List.finRange (2 * m))
/-- **Exact `1 / 2` Per-Bit Marginal (`[DK21-P2-1]`):**
Every coordinate `i` of `halfCardDist m x` has exact rational marginal probability `1 / 2` for
both `false` and `true` (exposing the marginal-vs-joint fallacy in Section 5.2). -/
theorem halfCardDist_marginal_half (m : ℕ) (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) (b : Bool) :
    ((halfCardDist m x).map fun v => v i).prob b = (1 : ℚ) / 2 := by
  let L := balancedMasksList m; let inv (H : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := fun j => !(H j)
  have hinv_mem : ∀ H ∈ L, inv H ∈ L := fun H hH => by
    rw [mem_balancedMasksList] at hH ⊢; dsimp only [inv]; have := trueCount_comp H; omega
  have hinv_inv : ∀ H, inv (inv H) = H := fun H => funext fun j => Bool.not_not (H j)
  have hperm : (L.map inv).Perm L :=
    (List.perm_ext_iff_of_nodup (((nodup_allBoolVecs (2 * m)).filter _).map fun a b h => by
      have := congrArg inv h; rwa [hinv_inv, hinv_inv] at this) ((nodup_allBoolVecs (2 * m)).filter _)).mpr
      fun H => by
        simp only [List.mem_map]
        exact ⟨fun ⟨K, hK, hEq⟩ => hEq ▸ hinv_mem K hK, fun hH => ⟨inv H, hinv_mem H hH, hinv_inv H⟩⟩
  have hprob : ∀ b' : Bool, ((halfCardDist m x).map fun v => v i).prob b' =
      FinDist.sumQ L (fun H => if halfCardVis x H i = b' then (1 : ℚ) / (L.length : ℚ) else 0) :=
    fun b' => by simp [halfCardDist, FinDist.map_map, FinDist.prob_map, FinDist.uniform, sumQ_map', L]
  have heq : ((halfCardDist m x).map fun v => v i).prob b =
      ((halfCardDist m x).map fun v => v i).prob (!b) := by
    rw [hprob b, hprob (!b), ← sumQ_perm' hperm, sumQ_map']
    refine FinDist.sumQ_congr fun H _ => ?_
    have hflip : halfCardVis x (inv H) i = !(halfCardVis x H i) := by
      simp only [halfCardVis, inv]; cases x i <;> cases H i <;> rfl
    rw [hflip]; cases halfCardVis x H i <;> cases b <;> rfl
  have htot : ((halfCardDist m x).map fun v => v i).prob b +
      ((halfCardDist m x).map fun v => v i).prob (!b) = 1 := by
    have hconst : FinDist.sumQ L
        (fun H => (if halfCardVis x H i = b then (1 : ℚ) / (L.length : ℚ) else 0) +
          (if halfCardVis x H i = !b then (1 : ℚ) / (L.length : ℚ) else 0)) =
        FinDist.sumQ L (fun _ => (1 : ℚ) / (L.length : ℚ)) :=
      FinDist.sumQ_congr fun H _ => by cases halfCardVis x H i <;> cases b <;> simp
    rw [hprob b, hprob (!b), ← sumQ_add', hconst, sumQ_const', mul_one_div,
      div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil balancedMasksList_nonempty).ne')]
  linarith
/-- Exact rational Total Variation Distance between two distributions on `Fin k → Bool`. -/
def tvdBoolVec {k : ℕ} (d₁ d₂ : FinDist (Fin k → Bool)) : ℚ :=
  ((1 : ℚ) / 2) * FinDist.sumQ (allBoolVecs k) (fun v => |d₁.prob v - d₂.prob v|)
private theorem halfCardDist_prob_nonneg (m : ℕ) (x v : Fin (2 * m) → Bool) :
    0 ≤ (halfCardDist m x).prob v := by
  have hnn : ∀ l : List (Fin (2 * m) → Bool),
      0 ≤ FinDist.sumQ l (fun H =>
        if halfCardVis x H = v then (1 : ℚ) / ((balancedMasksList m).length : ℚ) else 0) := by
    intro l; induction l with
    | nil => exact le_refl 0
    | cons a t ih =>
      simp only [FinDist.sumQ]
      have h1 : 0 ≤ (if halfCardVis x a = v then (1 : ℚ) / ((balancedMasksList m).length : ℚ) else 0) := by
        split_ifs; exact div_nonneg (by norm_num) (Nat.cast_nonneg _); exact le_refl 0
      linarith
  simpa [halfCardDist, FinDist.prob_map, FinDist.uniform, sumQ_map'] using hnn (balancedMasksList m)
private theorem halfCardDist_total_mass (m : ℕ) (x : Fin (2 * m) → Bool) :
    FinDist.sumQ (allBoolVecs (2 * m)) (fun v => (halfCardDist m x).prob v) = 1 := by
  have hswap : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → ℚ),
      FinDist.sumQ l₁ (fun a => FinDist.sumQ l₂ (fun b => f a b)) =
      FinDist.sumQ l₂ (fun b => FinDist.sumQ l₁ (fun a => f a b)) := by
    intro α β l₁ l₂ f; induction l₁ with
    | nil => exact (sumQ_zero' l₂).symm
    | cons _ _ ih => simp only [FinDist.sumQ, ih, sumQ_add']
  have hdirac : ∀ (l : List (Fin (2 * m) → Bool)) (u : Fin (2 * m) → Bool) (c : ℚ),
      l.Nodup → u ∈ l → FinDist.sumQ l (fun v => if u = v then c else 0) = c := by
    intro l u c; induction l with
    | nil => intro _ hm; cases hm
    | cons a t ih =>
      intro hnd hm; rcases List.nodup_cons.mp hnd with ⟨hnt, ht⟩; simp only [FinDist.sumQ]
      by_cases hau : u = a
      · subst hau
        have hz : ∀ w : List (Fin (2 * m) → Bool), u ∉ w →
            FinDist.sumQ w (fun v => if u = v then c else 0) = 0 := by
          intro w; induction w with
          | nil => intro _; rfl
          | cons b r ihr =>
            intro hnu; simp only [FinDist.sumQ,
              show u ≠ b from fun e => hnu (e ▸ List.mem_cons_self ..), ↓reduceIte, zero_add]
            exact ihr fun h => hnu (List.mem_cons_of_mem _ h)
        simp only [↓reduceIte, hz t hnt, add_zero]
      · simp only [hau, ↓reduceIte, zero_add]; exact ih ht ((List.mem_cons.mp hm).resolve_left hau)
  simp only [halfCardDist, FinDist.prob_map, FinDist.uniform, sumQ_map']
  rw [hswap, FinDist.sumQ_congr fun H _ => hdirac (allBoolVecs (2 * m)) (halfCardVis x H) _
    (nodup_allBoolVecs (2 * m)) (mem_allBoolVecs _), sumQ_const', mul_one_div,
    div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil balancedMasksList_nonempty).ne')]
/-- **Section 5.2 Disjoint Supports & Exact `ℚ` `TVD = 1` (`[DK21-P2-1]`):**
Opposite-parity inputs induce disjoint supports and exact rational `TVD = 1`. -/
theorem halfCardDist_disjoint_and_tvd_one {m : ℕ} (x₀ x₁ : Fin (2 * m) → Bool)
    (hpar : xorAll x₀ ≠ xorAll x₁) :
    (∀ v : Fin (2 * m) → Bool, (halfCardDist m x₀).prob v = 0 ∨ (halfCardDist m x₁).prob v = 0) ∧
    tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 1 ∧
    ¬ FinDist.Equiv (halfCardDist m x₀) (halfCardDist m x₁) := by
  have hzero_of_ne : ∀ (x v : Fin (2 * m) → Bool),
      xorAll v ≠ xor (xorAll x) (decide (m % 2 = 1)) → (halfCardDist m x).prob v = 0 := fun x v hne => by
    simp only [halfCardDist, FinDist.prob_map, FinDist.uniform, sumQ_map']
    refine (FinDist.sumQ_congr fun H hH => ?_).trans (sumQ_zero' _)
    have hneq : halfCardVis x H ≠ v := fun hEq => hne (hEq ▸ halfCardVis_xorAll x H
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_balancedMasksList H).mp hH⟩))
    simp [hneq]
  have hdisj : ∀ v : Fin (2 * m) → Bool,
      (halfCardDist m x₀).prob v = 0 ∨ (halfCardDist m x₁).prob v = 0 := fun v => by
    by_cases h0 : xorAll v = xor (xorAll x₀) (decide (m % 2 = 1))
    · refine Or.inr (hzero_of_ne x₁ v fun h1 => hpar ?_)
      have heq := h0.symm.trans h1
      cases xorAll x₀ <;> cases xorAll x₁ <;> cases decide (m % 2 = 1) <;> simp_all
    · exact Or.inl (hzero_of_ne x₀ v h0)
  have htvd : tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 1 := by
    unfold tvdBoolVec
    have habs : FinDist.sumQ (allBoolVecs (2 * m))
          (fun v => |(halfCardDist m x₀).prob v - (halfCardDist m x₁).prob v|) =
        FinDist.sumQ (allBoolVecs (2 * m))
          (fun v => (halfCardDist m x₀).prob v + (halfCardDist m x₁).prob v) :=
      FinDist.sumQ_congr fun v _ => by
        rcases hdisj v with h0 | h1
        · rw [h0, zero_sub, abs_neg, abs_of_nonneg (halfCardDist_prob_nonneg m x₁ v), zero_add]
        · rw [h1, sub_zero, abs_of_nonneg (halfCardDist_prob_nonneg m x₀ v), add_zero]
    rw [habs, sumQ_add', halfCardDist_total_mass m x₀, halfCardDist_total_mass m x₁]; norm_num
  refine ⟨hdisj, htvd, fun heq => ?_⟩
  have hz : tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 0 := by
    unfold tvdBoolVec
    rw [FinDist.sumQ_congr fun v _ => by rw [heq v, sub_self, abs_zero], sumQ_zero', mul_zero]
  linarith
/-- **Refutation of Section 5.2 `CommittedSecure` (`[DK21-P2-1]` `half_card_parity_leak`):**
For EVERY `m ≥ 1` (`n = 2 * m` bits) and EVERY `ObliviousProtocol 2 (4 * m) w` initialized with
the randomized Section 5.2 commitment `encodeHalfCard`, `x₀ = 0^{2m}` and `x₁ = 1 0^{2m-1}` have
exact `1 / 2` per-bit marginals yet induce disjoint trace distributions with exact `ℚ` `TVD = 1`. -/
theorem half_card_parity_leak {m w : ℕ} (hm : 1 ≤ m) (proto : ObliviousProtocol 2 (4 * m) w) :
    let x₀ : Fin (2 * m) → Bool := fun _ => false
    let x₁ : Fin (2 * m) → Bool := fun i => decide (i.val = 0)
    (∀ i b, ((halfCardDist m x₀).map fun v => v i).prob b = (1 : ℚ) / 2) ∧
    (∀ i b, ((halfCardDist m x₁).map fun v => v i).prob b = (1 : ℚ) / 2) ∧
    tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 1 ∧
    ¬ FinDist.Equiv
        (((FinDist.uniform (balancedMasksList m)).bind fun H =>
            runProtocol proto (encodeHalfCard x₀ H)).map Prod.snd)
        (((FinDist.uniform (balancedMasksList m)).bind fun H =>
            runProtocol proto (encodeHalfCard x₁ H)).map Prod.snd) := by
  let x₀ : Fin (2 * m) → Bool := fun _ => false
  let x₁ : Fin (2 * m) → Bool := fun i => decide (i.val = 0)
  have hparGen : ∀ (k : ℕ), 1 ≤ k →
      xorAll (fun _ : Fin k => false) ≠ xorAll (fun i : Fin k => decide (i.val = 0)) := by
    intro k hk; cases k with
    | zero => omega
    | succ r =>
      have hc0 : trueCount (fun _ : Fin (r + 1) => false) = 0 := by
        unfold trueCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro _ _; simp
      have hc1 : trueCount (fun i : Fin (r + 1) => decide (i.val = 0)) = 1 := by
        unfold trueCount; rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, decide_true, ↓reduceIte, List.length_cons]
        have hz : ((List.finRange r).map Fin.succ).filter
            (fun i : Fin (r + 1) => decide (i.val = 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro a ha
          simp only [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩; simp
        rw [hz]; rfl
      rw [xorAll_eq_trueCount_mod2, xorAll_eq_trueCount_mod2, hc0, hc1]; decide
  have hpar : xorAll x₀ ≠ xorAll x₁ := hparGen (2 * m) (by omega)
  obtain ⟨_, htvd, hneq⟩ := halfCardDist_disjoint_and_tvd_one x₀ x₁ hpar
  refine ⟨halfCardDist_marginal_half m x₀, halfCardDist_marginal_half m x₁, htvd, fun hEq => hneq ?_⟩
  let extract (tr : List (VisState 2 (4 * m) w)) : Fin (2 * m) → Bool :=
    match tr with
    | [] => fun _ => false
    | v0 :: _ => fun i => decide (v0.inpVis ⟨2 * i.val, by omega⟩ = .empty)
  have hrunMass : ∀ initInp : Fin (4 * m) → Slot 2,
      FinDist.sumQ (runProtocol proto initInp).entries (fun p => p.2) = 1 := by
    intro initInp
    have hstepMass : ∀ (act : Action (4 * m) w) (st : TableState 2 (4 * m) w),
        FinDist.sumQ (stepActionDist act st).entries (fun p => p.2) = 1 := fun act st => by
      cases act with
      | move _ _ _ | turn _ _ => simp [stepActionDist, FinDist.pure, FinDist.sumQ]
      | shuffle _ sp =>
        simp only [stepActionDist, FinDist.map, FinDist.uniform, List.map_map, Function.comp_def, sumQ_map']
        rw [sumQ_const', mul_one_div]
        exact div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil sp.nonempty).ne')
    have hsubMass : ∀ (rem : ℕ) (h : rem ≤ proto.steps) (st : TableState 2 (4 * m) w),
        FinDist.sumQ (runSubProtoFrom proto.toSubProto rem h st).entries (fun p => p.2) = 1 := by
      intro rem; induction rem with
      | zero => intros; simp [runSubProtoFrom, FinDist.pure, FinDist.sumQ]
      | succ rem ih =>
        intro h st
        simp only [runSubProtoFrom, FinDist.bind, FinDist.map, sumQ_flatMap', sumQ_map', sumQ_mul_left']
        rw [FinDist.sumQ_congr fun q _ => by rw [ih (by omega) q.1, mul_one]]; exact hstepMass _ st
    simpa [runProtocol, runSubProto, FinDist.map, sumQ_map'] using
      hsubMass proto.steps (Nat.le_refl _) ⟨initInp, proto.initDeck⟩
  have hcoll : ∀ x, FinDist.Equiv
      ((((FinDist.uniform (balancedMasksList m)).bind fun H =>
          runProtocol proto (encodeHalfCard x H)).map Prod.snd).map extract)
      (halfCardDist m x) := fun x v => by
    rw [FinDist.map_map, FinDist.map_bind, FinDist.prob_bind]
    have hinner : ∀ H : Fin (2 * m) → Bool,
        ((runProtocol proto (encodeHalfCard x H)).map (extract ∘ Prod.snd)).prob v =
          if halfCardVis x H = v then 1 else 0 := by
      intro H; rw [FinDist.prob_map]
      have hpt : ∀ p ∈ (runProtocol proto (encodeHalfCard x H)).entries,
          extract p.1.2 = halfCardVis x H := fun p hp => by
        simp only [runProtocol, FinDist.map, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩
        funext i; exact halfCardVis_of_vis x H i
      have hsum : FinDist.sumQ (runProtocol proto (encodeHalfCard x H)).entries
          (fun p => if (extract ∘ Prod.snd) p.1 = v then p.2 else 0) =
          FinDist.sumQ (runProtocol proto (encodeHalfCard x H)).entries
            (fun p => if halfCardVis x H = v then p.2 else 0) :=
        FinDist.sumQ_congr fun p hp => by simp only [Function.comp_def, hpt p hp]
      rw [hsum]
      by_cases hEqv : halfCardVis x H = v
      · simp only [hEqv, ↓reduceIte]; exact hrunMass (encodeHalfCard x H)
      · simp only [hEqv, ↓reduceIte]; exact sumQ_zero' _
    rw [FinDist.sumQ_congr fun p _ => by rw [hinner p.1], halfCardDist, FinDist.prob_map]
    exact FinDist.sumQ_congr fun p _ => by split_ifs <;> ring
  exact (hcoll x₀).symm.trans ((FinDist.Equiv.pushforward extract hEq).trans (hcoll x₁))
end PNP.DvorakKoucky21OneCardAndRefutationTheorem
