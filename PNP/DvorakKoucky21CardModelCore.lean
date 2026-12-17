/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dvořák–Koucký (STACS 2021) Core: Card-Based Protocol Model, Exact `ℚ` Security, and Copy Gadget

This module formalizes the operational card-protocol model, exact rational (`ℚ`) finite-distribution
security framework, disjoint-slot subprotocol lifting, active-robust double cyclic shuffles, and
Theorem 3 (8-card oblivious copy with `100%` wrong-suit cheat detection) from Pavel Dvořák and
Michal Koucký, *"Barrington Plays Cards: The Complexity of Card-Based Protocols"*, *STACS 2021*,
LIPIcs Vol. 187, Art. 26, pp. 26:1–26:17 (`doi:10.4230/LIPIcs.STACS.2021.26`,
`arXiv:2010.08445v1`), Sections 2.1 and 3.1.

## Contents

1. **Cards, Slots, Visible States, and Exact Cardinalities (`Section 1`):**
   `Player`, `Card c`, `Slot c`, `VisSlot c`, `TableState`, `VisState`, 2-card and 1-card
   encodings, and exact cardinalities `|Slot c| = 2c + 1`, `|VisSlot c| = c + 2`,
   `|Fin w → Slot c| = (2c + 1)^w`.
2. **Exact Finite Rational Distributions & Compositional Security (`Section 2`):**
   `FinDist α`, `uniformFin`, bijection invariance (`bind_uniformFin_perm`), double-shuffle
   robustness (`uniformFin_add_equiv`), and sequential trace-security (`finDist_seq_list_equiv`).
3. **Oblivious Card Protocols, Subprotocols, and Workspace Lifting (`Section 3`):**
   `Action`, `ShuffleSpec`, `SubProto`, `ObliviousProtocol`, `Computes`, `CommittedSecure`,
   `OutputSecure`, `IsReadOnly`, `InputScheduleOblivious`, `IsInputRestoring`, `SubProto.seq`,
   deterministic subprotocol helpers, and disjoint-slot lifting (`liftSubProto`).
4. **Double Cyclic Shuffles, Basic Bit Gadgets, and Theorem 3 (`Section 4`):**
   `doubleCyclicSubProto` (active-cheating robustness), `not2SubProto`, `discard2SubProto` (with
   cheat detection), and **Theorem 3** (`copy8SubProto`, 8-card oblivious copy + exact `ℚ` security
   + `100%` wrong-suit cheat detection).
-/

set_option autoImplicit false

namespace PNP.DvorakKoucky21CardModelCore

/-! ## Section 1: Cards, Slots, Visible States, and Exact Cardinalities -/
/-- The two players participating in a card-based protocol. -/
inductive Player where | alice | bob deriving DecidableEq, Repr
/-- The opponent of a player. -/
def Player.other : Player → Player | .alice => .bob | .bob => .alice
/-- Swapping the player twice is the identity. -/
@[simp] theorem Player.other_other (p : Player) : p.other.other = p := by cases p <;> rfl
/-- A playing card with suit in `Fin c` and face-up/face-down orientation. -/
structure Card (c : ℕ) where
  -- Suit index in `{0, ..., c - 1}`.
  suit : Fin c
  -- `true` if face-up, `false` if face-down.
  faceUp : Bool
  deriving DecidableEq, Repr
/-- Canonical suit `♡` (`0 : Fin 2`) in the standard two-suit deck. -/
abbrev heartSuit : Fin 2 := 0
/-- Canonical suit `♣` (`1 : Fin 2`) in the standard two-suit deck. -/
abbrev clubSuit : Fin 2 := 1
/-- Complementary suit involution on `{♡, ♣}`. -/
def flipSuit (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0
/-- Flipping a suit twice returns the original suit. -/
@[simp] theorem flipSuit_flipSuit (s : Fin 2) : flipSuit (flipSuit s) = s := by fin_cases s <;> rfl
/-- Flipping a suit always changes its value. -/
theorem flipSuit_ne (s : Fin 2) : flipSuit s ≠ s := by fin_cases s <;> decide
/-- Encodes a Boolean bit as a single suit (`true ↦ ♡`, `false ↦ ♣`). -/
def bitSuit (b : Bool) : Fin 2 := if b then heartSuit else clubSuit
/-- Negating the bit flips the suit. -/
@[simp] theorem bitSuit_not (b : Bool) : bitSuit (!b) = flipSuit (bitSuit b) := by cases b <;> rfl
/-- `bitSuit` is injective on `Bool`. -/
theorem bitSuit_injective : Function.Injective bitSuit := fun a b h => by
  cases a <;> cases b <;> simp [bitSuit] at h ⊢
/-- Encodes a bit into the standard 2-card pair (`true ↦ (♡, ♣)`, `false ↦ (♣, ♡)`). -/
def bitToCards (b : Bool) : Fin 2 × Fin 2 := (bitSuit b, bitSuit (!b))
/-- Decodes a pair of suits into a Boolean bit when the two suits are complementary. -/
def cardsToBit? (s₁ s₂ : Fin 2) : Option Bool :=
  if s₁ = heartSuit ∧ s₂ = clubSuit then some true
  else if s₁ = clubSuit ∧ s₂ = heartSuit then some false else none
/-- Decoding `bitToCards b` recovers `some b`. -/
@[simp] theorem cardsToBit?_bitToCards (b : Bool) :
    cardsToBit? (bitToCards b).1 (bitToCards b).2 = some b := by cases b <;> rfl
/-- A table slot is either empty (`none`) or holds a single card (`some card`). -/
abbrev Slot (c : ℕ) := Option (Card c)
/-- Constructs a face-down card slot with suit `s`. -/
def faceDownSlot {c : ℕ} (s : Fin c) : Slot c := some ⟨s, false⟩
/-- Constructs a face-up card slot with suit `s`. -/
def faceUpSlot {c : ℕ} (s : Fin c) : Slot c := some ⟨s, true⟩
/-- Flips the orientation of the card in a slot, leaving an empty slot empty. -/
def turnSlotVal {c : ℕ} : Slot c → Slot c
  | none => none | some card => some ⟨card.suit, !card.faceUp⟩
/-- Turning a slot twice restores it. -/
@[simp] theorem turnSlotVal_turnSlotVal {c : ℕ} (s : Slot c) :
    turnSlotVal (turnSlotVal s) = s := by
  cases s with | none => rfl | some card => cases card; simp [turnSlotVal]
/-- The publicly visible state of a single table slot. -/
inductive VisSlot (c : ℕ) where | empty | faceDown | faceUp (suit : Fin c)
  deriving DecidableEq, Repr
/-- Projects a table slot to its publicly visible state. -/
def Slot.vis {c : ℕ} : Slot c → VisSlot c
  | none => .empty | some ⟨_, false⟩ => .faceDown | some ⟨s, true⟩ => .faceUp s
/-- Equivalence `Card c ≃ Fin c × Bool`. -/
def cardEquiv (c : ℕ) : Card c ≃ Fin c × Bool :=
  ⟨fun card => (card.suit, card.faceUp), fun p => ⟨p.1, p.2⟩,
   fun card => by cases card; rfl, fun p => by cases p; rfl⟩
/-- `Fintype` instance on `Card c`. -/
instance instFintypeCard (c : ℕ) : Fintype (Card c) := Fintype.ofEquiv (Fin c × Bool) (cardEquiv c).symm
/-- Exact cardinality of `Card c`: `2 * c`. -/
theorem card_card (c : ℕ) : Fintype.card (Card c) = 2 * c := by
  rw [Fintype.card_congr (cardEquiv c), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
/-- Exact cardinality of `Slot c`: `2 * c + 1`. -/
theorem card_slot (c : ℕ) : Fintype.card (Slot c) = 2 * c + 1 := by rw [Fintype.card_option, card_card]
/-- Equivalence `VisSlot c ≃ Option (Option (Fin c))`. -/
def visSlotEquiv (c : ℕ) : VisSlot c ≃ Option (Option (Fin c)) where
  toFun | .empty => none | .faceDown => some none | .faceUp s => some (some s)
  invFun | none => .empty | some none => .faceDown | some (some s) => .faceUp s
  left_inv v := by cases v <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl
/-- `Fintype` instance on `VisSlot c`. -/
instance instFintypeVisSlot (c : ℕ) : Fintype (VisSlot c) :=
  Fintype.ofEquiv (Option (Option (Fin c))) (visSlotEquiv c).symm
/-- Exact cardinality of `VisSlot c`: `c + 2`. -/
theorem card_visSlot (c : ℕ) : Fintype.card (VisSlot c) = c + 2 := by
  rw [Fintype.card_congr (visSlotEquiv c), Fintype.card_option, Fintype.card_option, Fintype.card_fin]
/-- Exact cardinality of a `w`-slot workspace: `(2 * c + 1) ^ w`. -/
theorem card_workspace (c w : ℕ) : Fintype.card (Fin w → Slot c) = (2 * c + 1) ^ w := by
  rw [Fintype.card_fun, card_slot, Fintype.card_fin]
/-- Exact cardinality of an `m`-slot visible table: `(c + 2) ^ m`. -/
theorem card_visTable (c m : ℕ) : Fintype.card (Fin m → VisSlot c) = (c + 2) ^ m := by
  rw [Fintype.card_fun, card_visSlot, Fintype.card_fin]
/-- Table configuration split into `inSlots` input slots and `workSlots` workspace slots. -/
structure TableState (c inSlots workSlots : ℕ) where
  -- Cards placed in the input region.
  inp : Fin inSlots → Slot c
  -- Cards placed in the workspace region.
  work : Fin workSlots → Slot c
  deriving DecidableEq
/-- Extensionality lemma for `TableState`. -/
@[ext] theorem TableState.ext {c inSlots workSlots : ℕ} {s₁ s₂ : TableState c inSlots workSlots}
    (hi : s₁.inp = s₂.inp) (hw : s₁.work = s₂.work) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hi; cases hw; rfl
/-- Publicly visible projection of a `TableState`. -/
structure VisState (c inSlots workSlots : ℕ) where
  -- Visible status of each input position.
  inpVis : Fin inSlots → VisSlot c
  -- Visible status of each workspace position.
  workVis : Fin workSlots → VisSlot c
  deriving DecidableEq
/-- Extensionality lemma for `VisState`. -/
@[ext] theorem VisState.ext {c inSlots workSlots : ℕ} {v₁ v₂ : VisState c inSlots workSlots}
    (hi : v₁.inpVis = v₂.inpVis) (hw : v₁.workVis = v₂.workVis) : v₁ = v₂ := by
  cases v₁; cases v₂; cases hi; cases hw; rfl
/-- Projects a full table state to its publicly visible state. -/
def TableState.vis {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots) :
    VisState c inSlots workSlots := ⟨fun i => (st.inp i).vis, fun j => (st.work j).vis⟩
/-- A table position is either an input position (`Sum.inl`) or a workspace position (`Sum.inr`). -/
abbrev Pos (inSlots workSlots : ℕ) := Fin inSlots ⊕ Fin workSlots
/-- Reads the slot at position `pos`. -/
def TableState.get {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots) :
    Pos inSlots workSlots → Slot c
  | .inl i => st.inp i | .inr j => st.work j
/-- Updates the slot at position `pos` to `val`. -/
def TableState.set {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots)
    (pos : Pos inSlots workSlots) (val : Slot c) : TableState c inSlots workSlots :=
  match pos with
  | .inl i => ⟨fun i' => if i' = i then val else st.inp i', st.work⟩
  | .inr j => ⟨st.inp, fun j' => if j' = j then val else st.work j'⟩
/-- Moves a card from `src` to `dst` when `src ≠ dst` and `dst` is empty; otherwise a no-op. -/
def TableState.moveSlot {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots)
    (src dst : Pos inSlots workSlots) : TableState c inSlots workSlots :=
  if src = dst then st
  else match st.get dst with
    | none => (st.set dst (st.get src)).set src none | some _ => st
/-- Turns the card at position `pos` over. -/
def TableState.turnAt {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots)
    (pos : Pos inSlots workSlots) : TableState c inSlots workSlots :=
  st.set pos (turnSlotVal (st.get pos))
/-- Applies permutation `π` to workspace positions (the card at `j` moves to `π j`). -/
def TableState.permWork {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots)
    (π : Equiv.Perm (Fin workSlots)) : TableState c inSlots workSlots :=
  ⟨st.inp, fun j => st.work (π⁻¹ j)⟩
/-- Left group action law for `TableState.permWork`. -/
theorem TableState.permWork_mul {c inSlots workSlots : ℕ} (st : TableState c inSlots workSlots)
    (π₁ π₂ : Equiv.Perm (Fin workSlots)) :
    (st.permWork π₁).permWork π₂ = st.permWork (π₂ * π₁) := by
  cases st; simp only [TableState.permWork, mul_inv_rev, Equiv.Perm.mul_apply]
/-- Identity permutation leaves the table state unchanged. -/
@[simp] theorem TableState.permWork_one {c inSlots workSlots : ℕ}
    (st : TableState c inSlots workSlots) : st.permWork 1 = st := by cases st; simp [TableState.permWork]
/-- Workspace turning commutes equivariantly with workspace permutations. -/
theorem TableState.permWork_turnAt {c inSlots w : ℕ} (st : TableState c inSlots w)
    (π : Equiv.Perm (Fin w)) (k : Fin w) :
    (st.permWork π).turnAt (.inr (π k)) = (st.turnAt (.inr k)).permWork π := by
  refine TableState.ext rfl ?_; funext j
  simp only [TableState.permWork, TableState.turnAt, TableState.set, TableState.get]
  by_cases hj : j = π k
  · subst hj; simp
  · have hne : π⁻¹ j ≠ k := fun h => hj (by rw [← h]; exact (Equiv.apply_symm_apply π j).symm)
    simp only [hj, hne, ↓reduceIte]
/-- Concatenates Alice's `n`-bit input and Bob's `n`-bit input into `Fin (2 * n) → Bool`. -/
def pairInput {n : ℕ} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩
/-- Standard 2-card commitment of `x : Fin m → Bool` into `2 * m` face-down input slots. -/
def encodeInput2Card {m : ℕ} (x : Fin m → Bool) : Fin (2 * m) → Slot 2 := fun i =>
  let b := x ⟨i.val / 2, by omega⟩
  faceDownSlot (if i.val % 2 = 0 then bitSuit b else bitSuit (!b))
/-- Two-party 2-card commitment of Alice's `x` and Bob's `y` into `4 * n` face-down input slots. -/
def encodeTwoParty2Card {n : ℕ} (x y : Fin n → Bool) : Fin (4 * n) → Slot 2 := fun i =>
  let b := pairInput x y ⟨i.val / 2, by omega⟩
  faceDownSlot (if i.val % 2 = 0 then bitSuit b else bitSuit (!b))
/-- 1-card commitment of `x : Fin m → Bool` into `m` face-down input slots. -/
def encodeInput1Card {m : ℕ} (x : Fin m → Bool) : Fin m → Slot 2 :=
  fun i => faceDownSlot (bitSuit (x i))
/-- Selection function `SEL(c, b, a) = a` if `c = false` (`0`), `b` if `c = true` (`1`). -/
def selBool (c b a : Bool) : Bool := if c then b else a

/-! ## Section 2: Exact Finite Rational Distributions & Compositional Security -/
/-- An explicit finite rational-weighted distribution represented as an association list. -/
structure FinDist (α : Type) where
  -- Weighted outcomes `(value, probability)`.
  entries : List (α × ℚ)

namespace FinDist

/-- Sums a rational-valued function over a list. -/
def sumQ {α : Type} : List α → (α → ℚ) → ℚ | [], _ => 0 | a :: t, f => f a + sumQ t f
private theorem sumQ_append {α : Type} (l₁ l₂ : List α) (f : α → ℚ) :
    sumQ (l₁ ++ l₂) f = sumQ l₁ f + sumQ l₂ f := by
  induction l₁ with | nil => simp [sumQ] | cons _ _ ih => simp [sumQ, ih, add_assoc]
private theorem sumQ_map {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    sumQ (l.map g) f = sumQ l (fun a => f (g a)) := by
  induction l with | nil => rfl | cons _ _ ih => simp [sumQ, ih]
private theorem sumQ_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    sumQ (l.flatMap g) f = sumQ l (fun a => sumQ (g a) f) := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, sumQ, sumQ_append, ih]
private theorem sumQ_mul_left {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    sumQ l (fun a => c * f a) = c * sumQ l f := by
  induction l with | nil => simp [sumQ] | cons _ _ ih => simp [sumQ, ih, mul_add]
private theorem sumQ_mul_right {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    sumQ l (fun a => f a * c) = sumQ l f * c := by
  induction l with | nil => simp [sumQ] | cons _ _ ih => simp [sumQ, ih, add_mul]
/-- Pointwise agreement on elements of `l` implies equal `sumQ`. -/
theorem sumQ_congr {α : Type} {l : List α} {f g : α → ℚ} (h : ∀ a ∈ l, f a = g a) :
    sumQ l f = sumQ l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumQ]; rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
private theorem sumQ_zero {α : Type} (l : List α) : sumQ l (fun _ => 0) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp [sumQ, ih]
private theorem sumQ_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → ℚ) :
    sumQ l₁ f = sumQ l₂ f := by
  induction h with
  | nil => rfl | cons _ _ ih => simp [sumQ, ih] | swap _ _ _ => simp only [sumQ]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Exact rational probability assigned to outcome `a` by `d`. -/
def prob {α : Type} [DecidableEq α] (d : FinDist α) (a : α) : ℚ :=
  sumQ d.entries (fun p => if p.1 = a then p.2 else 0)
/-- Point-mass distribution at `a`. -/
def pure {α : Type} (a : α) : FinDist α := ⟨[(a, 1)]⟩
/-- Pushforward of a distribution along `f`. -/
def map {α β : Type} (f : α → β) (d : FinDist α) : FinDist β :=
  ⟨d.entries.map (fun p => (f p.1, p.2))⟩
/-- Monadic bind of finite distributions. -/
def bind {α β : Type} (d : FinDist α) (f : α → FinDist β) : FinDist β :=
  ⟨d.entries.flatMap (fun p => (f p.1).entries.map (fun q => (q.1, p.2 * q.2)))⟩
/-- Uniform distribution over a list `xs`. -/
def uniform {α : Type} (xs : List α) : FinDist α :=
  ⟨xs.map (fun x => (x, (1 : ℚ) / (xs.length : ℚ)))⟩
/-- Uniform distribution over `Fin k`. -/
def uniformFin (k : ℕ) : FinDist (Fin k) := uniform (List.finRange k)
/-- Extensional equality of finite rational distributions. -/
def Equiv {α : Type} [DecidableEq α] (d₁ d₂ : FinDist α) : Prop := ∀ a : α, d₁.prob a = d₂.prob a
/-- Reflexivity of `FinDist.Equiv`. -/
theorem Equiv.refl {α : Type} [DecidableEq α] (d : FinDist α) : Equiv d d := fun _ => rfl
/-- Symmetry of `FinDist.Equiv`. -/
theorem Equiv.symm {α : Type} [DecidableEq α] {d₁ d₂ : FinDist α} (h : Equiv d₁ d₂) :
    Equiv d₂ d₁ := fun a => (h a).symm
/-- Transitivity of `FinDist.Equiv`. -/
theorem Equiv.trans {α : Type} [DecidableEq α] {d₁ d₂ d₃ : FinDist α}
    (h₁ : Equiv d₁ d₂) (h₂ : Equiv d₂ d₃) : Equiv d₁ d₃ := fun a => (h₁ a).trans (h₂ a)
/-- Probability formula for `FinDist.map`. -/
theorem prob_map {α β : Type} [DecidableEq β] (f : α → β) (d : FinDist α) (b : β) :
    (d.map f).prob b = sumQ d.entries (fun p => if f p.1 = b then p.2 else 0) := by
  simp [map, prob, sumQ_map]
/-- Probability formula for `FinDist.bind`. -/
theorem prob_bind {α β : Type} [DecidableEq β] (d : FinDist α) (f : α → FinDist β) (b : β) :
    (d.bind f).prob b = sumQ d.entries (fun p => p.2 * (f p.1).prob b) := by
  simp only [bind, prob, sumQ_flatMap, sumQ_map]
  exact sumQ_congr (fun p _ => by rw [← sumQ_mul_left]; exact sumQ_congr (fun _ _ => by split_ifs <;> ring))
/-- Composition law for `FinDist.map`. -/
theorem map_map {α β γ : Type} (g : β → γ) (f : α → β) (d : FinDist α) :
    (d.map f).map g = d.map (g ∘ f) := by simp [map, List.map_map, Function.comp_def]
/-- `map` distributes over `bind`. -/
theorem map_bind {α β γ : Type} (g : β → γ) (d : FinDist α) (f : α → FinDist β) :
    (d.bind f).map g = d.bind (fun a => (f a).map g) := by
  simp only [map, bind, List.map_flatMap, List.map_map]; rfl
/-- `bind` after `pure` reduces to `f a`. -/
theorem bind_pure_left {α β : Type} [DecidableEq β] (a : α) (f : α → FinDist β) :
    Equiv ((pure a).bind f) (f a) := fun b => by simp [prob_bind, pure, sumQ]
/-- `bind` after `map` fuses into `bind`. -/
theorem bind_map_left {α β γ : Type} [DecidableEq γ] (d : FinDist α) (g : α → β)
    (f : β → FinDist γ) : Equiv ((d.map g).bind f) (d.bind (fun a => f (g a))) := fun c => by
  simp [prob_bind, map, sumQ_map]
/-- Associativity of `FinDist.bind`. -/
theorem bind_assoc {α β γ : Type} [DecidableEq γ] (d : FinDist α) (f : α → FinDist β)
    (g : β → FinDist γ) : Equiv ((d.bind f).bind g) (d.bind (fun a => (f a).bind g)) := by
  intro c; rw [prob_bind, prob_bind]
  have hL : sumQ (d.bind f).entries (fun p => p.2 * (g p.1).prob c) =
      sumQ d.entries (fun p => sumQ (f p.1).entries (fun q => (p.2 * q.2) * (g q.1).prob c)) := by
    simp [bind, sumQ_flatMap, sumQ_map]
  rw [hL]; exact sumQ_congr (fun p _ => by
    rw [prob_bind, ← sumQ_mul_left]; exact sumQ_congr (fun _ _ => by ring))
private theorem sumQ_expect_eq_finset {α : Type} [DecidableEq α] (S : Finset α) (d : FinDist α)
    (f : α → ℚ) (hsub : ∀ p ∈ d.entries, p.1 ∈ S) :
    sumQ d.entries (fun p => p.2 * f p.1) = ∑ x ∈ S, d.prob x * f x := by
  rcases d with ⟨entries⟩
  induction entries with
  | nil => simp [prob, sumQ]
  | cons p t ih =>
    have hpS : p.1 ∈ S := hsub p List.mem_cons_self
    simp only [sumQ, prob] at ih ⊢; rw [ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))]
    have hsplit : ∑ x ∈ S, ((if p.1 = x then p.2 else 0) +
        sumQ t (fun q => if q.1 = x then q.2 else 0)) * f x =
        (∑ x ∈ S, if x = p.1 then p.2 * f p.1 else 0) +
        (∑ x ∈ S, sumQ t (fun q => if q.1 = x then q.2 else 0) * f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x = p.1
      · subst hx; simp [add_mul]
      · simp [hx, Ne.symm hx]
    rw [hsplit, Finset.sum_ite_eq']; simp [hpS]
/-- Pushing forward along any function preserves `FinDist.Equiv`. -/
theorem Equiv.pushforward {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β)
    {d₁ d₂ : FinDist α} (h : Equiv d₁ d₂) : Equiv (d₁.map g) (d₂.map g) := by
  intro b
  let S : Finset α := (d₁.entries.map Prod.fst ++ d₂.entries.map Prod.fst).toFinset
  have hrew : ∀ d : FinDist α, (∀ p ∈ d.entries, p.1 ∈ S) →
      (d.map g).prob b = ∑ x ∈ S, d.prob x * (if g x = b then 1 else 0) := fun d hsub => by
    rw [prob_map, ← sumQ_expect_eq_finset S d (fun x => if g x = b then 1 else 0) hsub]
    exact sumQ_congr (fun _ _ => by split_ifs <;> ring)
  rw [hrew d₁ (fun p hp => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hp))),
      hrew d₂ (fun p hp => List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hp)))]
  exact Finset.sum_congr rfl (fun x _ => by rw [h x])
/-- Pointwise equivalence of continuations preserves `FinDist.Equiv` under `bind`. -/
theorem bind_congr_right {α β : Type} [DecidableEq β] (d : FinDist α)
    {f g : α → FinDist β} (h : ∀ p ∈ d.entries, Equiv (f p.1) (g p.1)) :
    Equiv (d.bind f) (d.bind g) := fun b => by
  simp only [prob_bind]; exact sumQ_congr (fun p hp => by rw [h p hp b])
/-- Equivalence of outer distributions preserves `FinDist.Equiv` under `bind`. -/
theorem bind_congr_left {α β : Type} [DecidableEq α] [DecidableEq β]
    {d₁ d₂ : FinDist α} (h : Equiv d₁ d₂) (f : α → FinDist β) :
    Equiv (d₁.bind f) (d₂.bind f) := by
  intro b
  let S : Finset α := (d₁.entries.map Prod.fst ++ d₂.entries.map Prod.fst).toFinset
  rw [prob_bind, prob_bind,
    sumQ_expect_eq_finset S d₁ (fun x => (f x).prob b) (fun p hp =>
      List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hp))),
    sumQ_expect_eq_finset S d₂ (fun x => (f x).prob b) (fun p hp =>
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hp)))]
  exact Finset.sum_congr rfl (fun x _ => by rw [h x])
/-- Bijections on `Fin k` preserve the uniform distribution `uniformFin k`. -/
theorem uniformFin_equiv_of_perm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv ((uniformFin k).map π) (uniformFin k) := by
  intro a; rw [prob_map]; simp only [uniformFin, uniform, prob, sumQ_map]
  have hperm : ((List.finRange k).map π).Perm (List.finRange k) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map π.injective)
      (List.nodup_finRange k)).2 (fun x => by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨π⁻¹ x, Equiv.apply_symm_apply π x⟩)
  simpa [sumQ_map] using sumQ_perm hperm
    (fun x => if x = a then (1 : ℚ) / ((List.finRange k).length : ℚ) else 0)

/-- **Bijection Invariance under Uniform `Fin k` Sampling.** -/
theorem bind_uniformFin_perm {k : ℕ} {β : Type} [DecidableEq β]
    (π : Equiv.Perm (Fin k)) (f g : Fin k → FinDist β)
    (h : ∀ r : Fin k, Equiv (f r) (g (π r))) :
    Equiv ((uniformFin k).bind f) ((uniformFin k).bind g) :=
  (bind_congr_right (uniformFin k) (fun p _ => h p.1)).trans
    ((bind_map_left (uniformFin k) π g).symm.trans (bind_congr_left (uniformFin_equiv_of_perm π) g))
/-- Modular addition of `c : Fin k` as a permutation of `Fin k`. -/
def finAddPerm (k : ℕ) (c : Fin k) : Equiv.Perm (Fin k) where
  toFun r := ⟨(r.val + c.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩
  invFun r := ⟨(r.val + (k - c.val)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩
  left_inv r := by
    ext; dsimp only; have hc := c.isLt; have hr := r.isLt
    rw [Nat.mod_add_mod, show r.val + c.val + (k - c.val) = r.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv r := by
    ext; dsimp only; have hc := c.isLt; have hr := r.isLt
    rw [Nat.mod_add_mod, show r.val + (k - c.val) + c.val = r.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
/-- Double-shuffle invariance: adding any fixed shift preserves `uniformFin k`. -/
theorem uniformFin_add_equiv (k : ℕ) (c : Fin k) :
    Equiv ((uniformFin k).map (finAddPerm k c)) (uniformFin k) :=
  uniformFin_equiv_of_perm (finAddPerm k c)

/-- **Compositional Trace-Security Lemma:** concatenating `List`-valued traces (`t₁ ++ t₂`) of
fixed prefix length `L₁` preserves trace equivalence whenever the continuation's trace
distribution is constant on the intermediate invariant `Inv`. -/
theorem finDist_seq_list_equiv {S V : Type} [DecidableEq V]
    (Inv : S → Prop) (L₁ : ℕ) (d₁ d₂ : FinDist (S × List V))
    (hInv₁ : ∀ p ∈ d₁.entries, Inv p.1.1 ∧ p.1.2.length = L₁)
    (hInv₂ : ∀ p ∈ d₂.entries, Inv p.1.1 ∧ p.1.2.length = L₁)
    (hd : Equiv (d₁.map Prod.snd) (d₂.map Prod.snd))
    (step : S → FinDist (S × List V)) (tr₂ : FinDist (List V))
    (hstep : ∀ s, Inv s → Equiv ((step s).map Prod.snd) tr₂) :
    Equiv
      ((d₁.bind (fun st => (step st.1).map (fun st' => (st'.1, st.2 ++ st'.2)))).map Prod.snd)
      ((d₂.bind (fun st => (step st.1).map (fun st' => (st'.1, st.2 ++ st'.2)))).map Prod.snd) := by
  intro tr
  have hfact : ∀ d : FinDist (S × List V),
      (∀ p ∈ d.entries, Inv p.1.1 ∧ p.1.2.length = L₁) →
      ((d.bind (fun st => (step st.1).map (fun st' => (st'.1, st.2 ++ st'.2)))).map Prod.snd).prob
        tr =
      if L₁ ≤ tr.length then (d.map Prod.snd).prob (tr.take L₁) * tr₂.prob (tr.drop L₁) else 0 := by
    intro d hInv; rw [map_bind, prob_bind]
    have hcomp : ∀ (p : (S × List V) × ℚ),
        (((step p.1.1).map (fun st' => (st'.1, p.1.2 ++ st'.2))).map Prod.snd).prob tr =
        sumQ (step p.1.1).entries (fun q => if p.1.2 ++ q.1.2 = tr then q.2 else 0) := fun p => by
      rw [map_map, prob_map]; rfl
    by_cases hlen : L₁ ≤ tr.length
    · simp only [hlen, ↓reduceIte]; rw [prob_map, ← sumQ_mul_right]
      apply sumQ_congr; intro p hp; rw [hcomp p]; have hpL : p.1.2.length = L₁ := (hInv p hp).2
      by_cases htake : p.1.2 = tr.take L₁
      · have hinner : sumQ (step p.1.1).entries (fun q => if p.1.2 ++ q.1.2 = tr then q.2 else 0) =
            ((step p.1.1).map Prod.snd).prob (tr.drop L₁) := by
          rw [prob_map]; apply sumQ_congr; intro q _
          have hiff : p.1.2 ++ q.1.2 = tr ↔ q.1.2 = tr.drop L₁ :=
            ⟨fun heq => by simpa [List.drop_append, hpL] using congrArg (List.drop L₁) heq,
             fun heq => by rw [htake, heq, List.take_append_drop]⟩
          by_cases hq : q.1.2 = tr.drop L₁
          · have h1 : p.1.2 ++ q.1.2 = tr := hiff.mpr hq
            simp only [h1, ↓reduceIte]; simp only [hq, ↓reduceIte]
          · have h1 := mt hiff.mp hq; simp only [h1, hq, ↓reduceIte]
        rw [hinner, hstep p.1.1 (hInv p hp).1 (tr.drop L₁)]; simp [htake]
      · have hzero : sumQ (step p.1.1).entries (fun q => if p.1.2 ++ q.1.2 = tr then q.2 else 0) = 0 :=
          (sumQ_congr (fun q _ => by
            have hne : p.1.2 ++ q.1.2 ≠ tr := fun heq =>
              htake (by simpa [List.take_append, hpL] using congrArg (List.take L₁) heq)
            simp [hne])).trans (sumQ_zero _)
        rw [hzero]; simp [htake]
    · simp only [hlen, ↓reduceIte]
      refine (sumQ_congr (fun p hp => ?_)).trans (sumQ_zero _)
      rw [hcomp p]; have hpL : p.1.2.length = L₁ := (hInv p hp).2
      have hzero : sumQ (step p.1.1).entries (fun q => if p.1.2 ++ q.1.2 = tr then q.2 else 0) = 0 :=
        (sumQ_congr (fun q _ => by
          have hne : p.1.2 ++ q.1.2 ≠ tr := fun heq => by
            have := congrArg List.length heq; simp only [List.length_append, hpL] at this; omega
          simp [hne])).trans (sumQ_zero _)
      rw [hzero]; ring
  rw [hfact d₁ hInv₁, hfact d₂ hInv₂]; split_ifs
  · rw [hd (tr.take L₁)]
  · rfl

end FinDist

/-! ## Section 3: Oblivious Card Protocols, Subprotocols, and Workspace Lifting -/
/-- A nonempty finite list of workspace permutations sampled uniformly during a `shuffle`. -/
structure ShuffleSpec (workSlots : ℕ) where
  -- Allowed workspace permutations in the shuffle distribution.
  perms : List (Equiv.Perm (Fin workSlots))
  -- Non-emptiness guarantees well-defined uniform sampling and deterministic edge selection.
  nonempty : perms ≠ []
/-- Deterministic workspace rearrangement represented as a singleton `ShuffleSpec`. -/
def detPermSpec {w : ℕ} (π : Equiv.Perm (Fin w)) : ShuffleSpec w := ⟨[π], List.cons_ne_nil _ _⟩
/-- Basic card-protocol action (Section 2.1 of Dvořák–Koucký 2021). -/
inductive Action (inSlots workSlots : ℕ) where
  | move (p : Player) (src dst : Pos inSlots workSlots)
  | shuffle (p : Player) (spec : ShuffleSpec workSlots)
  | turn (p : Player) (pos : Pos inSlots workSlots)
/-- A composable oblivious card subprotocol executing `steps` actions determined solely by the
step index and publicly visible state. -/
structure SubProto (c inSlots workSlots : ℕ) where
  -- Fixed number of actions executed by the subprotocol.
  steps : ℕ
  -- Next action as a function of step index and current visible table state.
  action : Fin steps → VisState c inSlots workSlots → Action inSlots workSlots
/-- A complete oblivious card-based protocol with a prescribed auxiliary deck and output rule. -/
structure ObliviousProtocol (c inSlots workSlots : ℕ) extends SubProto c inSlots workSlots where
  -- Initial auxiliary deck configuration in the workspace.
  initDeck : Fin workSlots → Slot c
  -- Output bit extracted from the final table configuration.
  outputOf : TableState c inSlots workSlots → Bool
/-- Executes a single action on `st` as a finite rational distribution over successor states. -/
def stepActionDist {c inSlots workSlots : ℕ} (act : Action inSlots workSlots)
    (st : TableState c inSlots workSlots) : FinDist (TableState c inSlots workSlots) :=
  match act with
  | .move _ src dst => FinDist.pure (st.moveSlot src dst)
  | .turn _ pos => FinDist.pure (st.turnAt pos)
  | .shuffle _ spec => (FinDist.uniform spec.perms).map (fun π => st.permWork π)
/-- Executes a subprotocol `P` for `rem` remaining steps, recording the post-step visible state
(exact trace length `rem`). -/
def runSubProtoFrom {c inSlots workSlots : ℕ} (P : SubProto c inSlots workSlots) :
    (rem : ℕ) → (h : rem ≤ P.steps) → TableState c inSlots workSlots →
    FinDist (TableState c inSlots workSlots × List (VisState c inSlots workSlots))
  | 0, _, st => FinDist.pure (st, [])
  | rem + 1, h, st =>
    let act := P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis
    (stepActionDist act st).bind (fun st' =>
      (runSubProtoFrom P rem (by omega) st').map (fun p => (p.1, st'.vis :: p.2)))
/-- Runs a subprotocol `P` from step `0` on initial state `st`. -/
def runSubProto {c inSlots workSlots : ℕ} (P : SubProto c inSlots workSlots)
    (st : TableState c inSlots workSlots) :
    FinDist (TableState c inSlots workSlots × List (VisState c inSlots workSlots)) :=
  runSubProtoFrom P P.steps (Nat.le_refl _) st
/-- Runs a complete oblivious protocol on initial input `initInp`, prepending `st₀.vis`. -/
def runProtocol {c inSlots workSlots : ℕ} (proto : ObliviousProtocol c inSlots workSlots)
    (initInp : Fin inSlots → Slot c) :
    FinDist (TableState c inSlots workSlots × List (VisState c inSlots workSlots)) :=
  let st₀ : TableState c inSlots workSlots := ⟨initInp, proto.initDeck⟩
  (runSubProto proto.toSubProto st₀).map (fun p => (p.1, st₀.vis :: p.2))
/-- Every trace emitted by `runSubProtoFrom P rem h st` has exact length `rem`. -/
theorem runSubProtoFrom_trace_length {c inSlots workSlots : ℕ} (P : SubProto c inSlots workSlots) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState c inSlots workSlots)
      (p : (TableState c inSlots workSlots × List (VisState c inSlots workSlots)) × ℚ),
      p ∈ (runSubProtoFrom P rem h st).entries → p.1.2.length = rem
  | 0, _, _, p, hp => by simp only [runSubProtoFrom, FinDist.pure, List.mem_singleton] at hp; rw [hp]; rfl
  | rem + 1, h, st, p, hp => by
    simp only [runSubProtoFrom, FinDist.bind, FinDist.map, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, _, _, ⟨u, hu, rfl⟩, rfl⟩
    simp [runSubProtoFrom_trace_length P rem (by omega) q.1 u hu]
/-- Non-deterministic single-step reachability under an action. -/
inductive ActionStep {c inSlots workSlots : ℕ} :
    Action inSlots workSlots → TableState c inSlots workSlots →
    TableState c inSlots workSlots → Prop where
  | move (p : Player) (src dst : Pos inSlots workSlots) (st : TableState c inSlots workSlots) :
      ActionStep (.move p src dst) st (st.moveSlot src dst)
  | turn (p : Player) (pos : Pos inSlots workSlots) (st : TableState c inSlots workSlots) :
      ActionStep (.turn p pos) st (st.turnAt pos)
  | shuffle (p : Player) (spec : ShuffleSpec workSlots) (π : Equiv.Perm (Fin workSlots))
      (hπ : π ∈ spec.perms) (st : TableState c inSlots workSlots) :
      ActionStep (.shuffle p spec) st (st.permWork π)
/-- Reachability after `t` steps (`t ≤ P.steps`) of subprotocol `P` starting from `st₀`. -/
inductive ReachableAt {c inSlots workSlots : ℕ} (P : SubProto c inSlots workSlots)
    (st₀ : TableState c inSlots workSlots) : (t : ℕ) → TableState c inSlots workSlots → Prop where
  | zero : ReachableAt P st₀ 0 st₀
  | step {t : ℕ} (ht : t < P.steps) {st st' : TableState c inSlots workSlots} :
      ReachableAt P st₀ t st → ActionStep (P.action ⟨t, ht⟩ st.vis) st st' →
      ReachableAt P st₀ (t + 1) st'
/-- Every support entry of `stepActionDist` is an `ActionStep`. -/
theorem mem_stepActionDist_actionStep {c inSlots workSlots : ℕ}
    (act : Action inSlots workSlots) (st : TableState c inSlots workSlots)
    (p : TableState c inSlots workSlots × ℚ) (hp : p ∈ (stepActionDist act st).entries) :
    ActionStep act st p.1 := by
  cases act with
  | move pl src dst =>
    simp only [stepActionDist, FinDist.pure, List.mem_singleton] at hp; rw [hp]; exact .move pl src dst st
  | turn pl pos =>
    simp only [stepActionDist, FinDist.pure, List.mem_singleton] at hp; rw [hp]; exact .turn pl pos st
  | shuffle pl spec =>
    simp only [stepActionDist, FinDist.map, FinDist.uniform, List.mem_map] at hp
    rcases hp with ⟨_, ⟨π, hπ, rfl⟩, rfl⟩; exact .shuffle pl spec π hπ st
/-- Every support entry of `runSubProtoFrom` reaches its final state via `ReachableAt`. -/
theorem mem_runSubProto_reachable {c inSlots workSlots : ℕ}
    (P : SubProto c inSlots workSlots) (st₀ : TableState c inSlots workSlots) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState c inSlots workSlots),
      ReachableAt P st₀ (P.steps - rem) st →
      ∀ p ∈ (runSubProtoFrom P rem h st).entries, ReachableAt P st₀ P.steps p.1.1
  | 0, _, st, hreach, p, hp => by
    simp only [Nat.sub_zero] at hreach
    simp only [runSubProtoFrom, FinDist.pure, List.mem_singleton] at hp; rw [hp]; exact hreach
  | rem + 1, h, st, hreach, p, hp => by
    simp only [runSubProtoFrom, FinDist.bind, FinDist.map, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, _, ⟨u, hu, rfl⟩, rfl⟩
    have hnext : ReachableAt P st₀ (P.steps - rem) q.1 := by
      rw [show P.steps - rem = P.steps - (rem + 1) + 1 by omega]
      exact ReachableAt.step (by omega) hreach (mem_stepActionDist_actionStep _ st q hq)
    exact mem_runSubProto_reachable P st₀ rem (by omega) q.1 hnext u hu
/-- Protocol correctness: every reachable final state on input `x` outputs `f x`. -/
def Computes {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots)
    (encode : α → Fin inSlots → Slot c) (f : α → Bool) : Prop :=
  ∀ (x : α) (st : TableState c inSlots workSlots),
    ReachableAt proto.toSubProto ⟨encode x, proto.initDeck⟩ proto.steps st → proto.outputOf st = f x
/-- Committed-output security: exact rational visible-trace distribution is identical for all `x, x'`. -/
def CommittedSecure {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots) (encode : α → Fin inSlots → Slot c) : Prop :=
  ∀ x x' : α, FinDist.Equiv ((runProtocol proto (encode x)).map Prod.snd)
    ((runProtocol proto (encode x')).map Prod.snd)
/-- Revealed-output security: inputs with equal output induce the same visible-trace distribution. -/
def OutputSecure {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots)
    (encode : α → Fin inSlots → Slot c) (f : α → Bool) : Prop :=
  ∀ x x' : α, f x = f x' → FinDist.Equiv ((runProtocol proto (encode x)).map Prod.snd)
    ((runProtocol proto (encode x')).map Prod.snd)
/-- Committed-output security implies revealed-output security. -/
theorem committedSecure_implies_outputSecure {c inSlots workSlots : ℕ} {α : Type}
    {proto : ObliviousProtocol c inSlots workSlots} {encode : α → Fin inSlots → Slot c}
    {f : α → Bool} (h : CommittedSecure proto encode) : OutputSecure proto encode f :=
  fun x x' _ => h x x'
/-- Read-only condition (Section 2.1): any occupied input slot holds its original committed card. -/
def IsReadOnly {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots) (encode : α → Fin inSlots → Slot c) : Prop :=
  ∀ (x : α) (t : ℕ) (st : TableState c inSlots workSlots),
    ReachableAt proto.toSubProto ⟨encode x, proto.initDeck⟩ t st →
    ∀ (i : Fin inSlots) (card : Card c), st.inp i = some card → encode x i = some card
/-- Input-schedule obliviousness: input-region visibility at step `t` depends solely on `t`. -/
def InputScheduleOblivious {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots) (encode : α → Fin inSlots → Slot c) : Prop :=
  ∃ sched : Fin proto.steps → Fin inSlots → VisSlot c,
    ∀ (x : α) (t : Fin proto.steps) (st : TableState c inSlots workSlots),
      ReachableAt proto.toSubProto ⟨encode x, proto.initDeck⟩ t.val st → st.vis.inpVis = sched t
/-- Input-restoration condition (Section 4.1): at termination, every input slot holds its initial
card. -/
def IsInputRestoring {c inSlots workSlots : ℕ} {α : Type}
    (proto : ObliviousProtocol c inSlots workSlots) (encode : α → Fin inSlots → Slot c) : Prop :=
  ∀ (x : α) (st : TableState c inSlots workSlots),
    ReachableAt proto.toSubProto ⟨encode x, proto.initDeck⟩ proto.steps st → st.inp = encode x
/-- Empty zero-step subprotocol. -/
def SubProto.nil {c inSlots workSlots : ℕ} : SubProto c inSlots workSlots := ⟨0, Fin.elim0⟩
/-- Single-action subprotocol executing `act` unconditionally. -/
def SubProto.single {c inSlots workSlots : ℕ} (act : Action inSlots workSlots) :
    SubProto c inSlots workSlots := ⟨1, fun _ _ => act⟩
/-- Sequential composition of two oblivious subprotocols. -/
def SubProto.seq {c inSlots workSlots : ℕ}
    (P₁ P₂ : SubProto c inSlots workSlots) : SubProto c inSlots workSlots where
  steps := P₁.steps + P₂.steps
  action i vis :=
    if h : i.val < P₁.steps then P₁.action ⟨i.val, h⟩ vis
    else P₂.action ⟨i.val - P₁.steps, by omega⟩ vis
/-- Sequential composition of a list of subprotocols. -/
def SubProto.seqList {c inSlots workSlots : ℕ} :
    List (SubProto c inSlots workSlots) → SubProto c inSlots workSlots
  | [] => SubProto.nil | P :: Ps => P.seq (SubProto.seqList Ps)
/-- Suffix of `P₁.seq P₂` executes identically to `P₂`. -/
theorem runSubProtoFrom_seq_suffix {c inSlots workSlots : ℕ} (P₁ P₂ : SubProto c inSlots workSlots) :
    ∀ (rem : ℕ) (h : rem ≤ P₂.steps) (st : TableState c inSlots workSlots),
      runSubProtoFrom (P₁.seq P₂) rem (by dsimp [SubProto.seq]; omega) st =
      runSubProtoFrom P₂ rem h st
  | 0, _, _ => rfl
  | rem + 1, h, st => by
    simp only [runSubProtoFrom]
    have hact : (P₁.seq P₂).action ⟨(P₁.seq P₂).steps - (rem + 1), by dsimp [SubProto.seq]; omega⟩
        st.vis = P₂.action ⟨P₂.steps - (rem + 1), by omega⟩ st.vis := by
      dsimp only [SubProto.seq]
      have hnot : ¬ (P₁.steps + P₂.steps - (rem + 1) < P₁.steps) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    rw [hact]; congr 1; funext st'; rw [runSubProtoFrom_seq_suffix P₁ P₂ rem (by omega) st']

/-- **Exact Compositional Execution Law for `SubProto.seq`.** -/
theorem runSubProtoFrom_seq {c inSlots workSlots : ℕ} (P₁ P₂ : SubProto c inSlots workSlots) :
    ∀ (rem : ℕ) (h : rem ≤ P₁.steps) (st : TableState c inSlots workSlots),
      FinDist.Equiv
        (runSubProtoFrom (P₁.seq P₂) (rem + P₂.steps) (by dsimp [SubProto.seq]; omega) st)
        ((runSubProtoFrom P₁ rem h st).bind (fun p =>
          (runSubProto P₂ p.1).map (fun q => (q.1, p.2 ++ q.2))))
  | 0, _, st => by
    simp only [Nat.zero_add, runSubProtoFrom_seq_suffix P₁ P₂ P₂.steps (Nat.le_refl _) st,
      runSubProtoFrom]
    refine FinDist.Equiv.symm ((FinDist.bind_pure_left (st, []) _).trans ?_)
    intro x; rw [FinDist.prob_map]; simp [FinDist.prob, runSubProto]
  | rem + 1, h, st => by
    have hcast : ∀ (a b : ℕ) (ha : a ≤ (P₁.seq P₂).steps) (hb : b ≤ (P₁.seq P₂).steps),
        a = b → runSubProtoFrom (P₁.seq P₂) a ha st = runSubProtoFrom (P₁.seq P₂) b hb st := by
      intro a b _ _ hab; subst hab; rfl
    have hact : (P₁.seq P₂).action
        ⟨(P₁.seq P₂).steps - (rem + P₂.steps + 1), by dsimp [SubProto.seq]; omega⟩ st.vis =
        P₁.action ⟨P₁.steps - (rem + 1), by omega⟩ st.vis := by
      dsimp only [SubProto.seq]
      have hlt : P₁.steps + P₂.steps - (rem + P₂.steps + 1) < P₁.steps := by omega
      simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    rw [hcast (rem + 1 + P₂.steps) ((rem + P₂.steps) + 1) (by dsimp [SubProto.seq]; omega)
      (by dsimp [SubProto.seq]; omega) (by omega)]
    simp only [runSubProtoFrom, hact]
    let dStep := stepActionDist (P₁.action ⟨P₁.steps - (rem + 1), by omega⟩ st.vis) st
    have hR : FinDist.Equiv
        ((dStep.bind (fun st' =>
          (runSubProtoFrom P₁ rem (by omega) st').map (fun p => (p.1, st'.vis :: p.2)))).bind
          (fun p => (runSubProto P₂ p.1).map (fun q => (q.1, p.2 ++ q.2))))
        (dStep.bind (fun st' =>
          ((runSubProtoFrom P₁ rem (by omega) st').bind (fun p =>
            (runSubProto P₂ p.1).map (fun q => (q.1, p.2 ++ q.2)))).map
            (fun r => (r.1, st'.vis :: r.2)))) := by
      refine (FinDist.bind_assoc dStep _ _).trans (FinDist.bind_congr_right dStep (fun p _ => ?_))
      refine (FinDist.bind_map_left _ _ _).trans ?_; rw [FinDist.map_bind]
      exact FinDist.bind_congr_right _ (fun _ _ => by rw [FinDist.map_map]; exact FinDist.Equiv.refl _)
    exact (FinDist.bind_congr_right dStep (fun p _ =>
      FinDist.Equiv.pushforward _ (runSubProtoFrom_seq P₁ P₂ rem (by omega) p.1))).trans hR.symm

/-- **Compositional Trace-Security Theorem for `SubProto.seq`.** -/
theorem subProto_seq_trace_equiv {c inSlots workSlots : ℕ}
    (P₁ P₂ : SubProto c inSlots workSlots) (Inv : TableState c inSlots workSlots → Prop)
    (st₁ st₂ : TableState c inSlots workSlots)
    (hInv₁ : ∀ p ∈ (runSubProto P₁ st₁).entries, Inv p.1.1)
    (hInv₂ : ∀ p ∈ (runSubProto P₁ st₂).entries, Inv p.1.1)
    (hP₁ : FinDist.Equiv ((runSubProto P₁ st₁).map Prod.snd) ((runSubProto P₁ st₂).map Prod.snd))
    (tr₂ : FinDist (List (VisState c inSlots workSlots)))
    (hP₂ : ∀ s, Inv s → FinDist.Equiv ((runSubProto P₂ s).map Prod.snd) tr₂) :
    FinDist.Equiv ((runSubProto (P₁.seq P₂) st₁).map Prod.snd)
      ((runSubProto (P₁.seq P₂) st₂).map Prod.snd) :=
  ((FinDist.Equiv.pushforward Prod.snd
    (runSubProtoFrom_seq P₁ P₂ P₁.steps (Nat.le_refl _) st₁)).trans
    (FinDist.finDist_seq_list_equiv Inv P₁.steps (runSubProto P₁ st₁) (runSubProto P₁ st₂)
      (fun p hp => ⟨hInv₁ p hp, runSubProtoFrom_trace_length P₁ P₁.steps (Nat.le_refl _) st₁ p hp⟩)
      (fun p hp => ⟨hInv₂ p hp, runSubProtoFrom_trace_length P₁ P₁.steps (Nat.le_refl _) st₂ p hp⟩)
      hP₁ (runSubProto P₂) tr₂ hP₂)).trans
    (FinDist.Equiv.pushforward Prod.snd
      (runSubProtoFrom_seq P₁ P₂ P₁.steps (Nat.le_refl _) st₂)).symm
/-- Reachability splits across the prefix of `P₁.seq P₂`. -/
theorem reachableAt_seq_prefix {c inSlots workSlots : ℕ}
    (P₁ P₂ : SubProto c inSlots workSlots) (st₀ : TableState c inSlots workSlots) :
    ∀ {t : ℕ} (_ : t ≤ P₁.steps) {st : TableState c inSlots workSlots},
      ReachableAt (P₁.seq P₂) st₀ t st ↔ ReachableAt P₁ st₀ t st := by
  intro t; induction t with
  | zero => intro _ st; exact ⟨fun h => by cases h; exact .zero, fun h => by cases h; exact .zero⟩
  | succ t ih =>
    intro ht st; constructor
    · intro h; cases h with
      | step hlt hprev hact =>
        have hlt₁ : t < P₁.steps := by omega
        have heq : ∀ vis, (P₁.seq P₂).action ⟨t, hlt⟩ vis = P₁.action ⟨t, hlt₁⟩ vis := fun _ => by
          dsimp [SubProto.seq]; simp [hlt₁]
        rw [heq] at hact; exact ReachableAt.step hlt₁ ((ih (by omega)).mp hprev) hact
    · intro h; cases h with
      | step hlt₁ hprev₁ hact =>
        have hlt : t < (P₁.seq P₂).steps := by dsimp [SubProto.seq]; omega
        have heq : ∀ vis, (P₁.seq P₂).action ⟨t, hlt⟩ vis = P₁.action ⟨t, hlt₁⟩ vis := fun _ => by
          dsimp [SubProto.seq]; simp [hlt₁]
        exact ReachableAt.step hlt ((ih (by omega)).mpr hprev₁) (heq _ ▸ hact)
/-- Reachability in the suffix of `P₁.seq P₂` decomposes through step `P₁.steps`. -/
theorem reachableAt_seq_suffix {c inSlots workSlots : ℕ}
    (P₁ P₂ : SubProto c inSlots workSlots) (st₀ : TableState c inSlots workSlots) :
    ∀ {k : ℕ} (_ : k ≤ P₂.steps) {st : TableState c inSlots workSlots},
      ReachableAt (P₁.seq P₂) st₀ (P₁.steps + k) st ↔
      ∃ stMid, ReachableAt P₁ st₀ P₁.steps stMid ∧ ReachableAt P₂ stMid k st := by
  intro k; induction k with
  | zero =>
    intro _ st; simp only [Nat.add_zero]
    exact ⟨fun h => ⟨st, (reachableAt_seq_prefix P₁ P₂ st₀ (Nat.le_refl _)).mp h, .zero⟩,
           fun ⟨_, h₁, h₂⟩ => by cases h₂; exact (reachableAt_seq_prefix P₁ P₂ st₀ (Nat.le_refl _)).mpr h₁⟩
  | succ k ih =>
    intro hk st; constructor
    · intro h; cases h with
      | step hlt hprev hact =>
        obtain ⟨stMid, h₁, h₂⟩ := (ih (by omega)).mp hprev
        have hlt₂ : k < P₂.steps := by omega
        have hact' : ActionStep ((P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ _) _ st := hact
        have heq : ∀ vis, (P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ vis = P₂.action ⟨k, hlt₂⟩ vis :=
          fun _ => by
            dsimp [SubProto.seq]; have hnot : ¬ (P₁.steps + k < P₁.steps) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        rw [heq] at hact'; exact ⟨stMid, h₁, ReachableAt.step hlt₂ h₂ hact'⟩
    · rintro ⟨stMid, h₁, h₂⟩; cases h₂ with
      | step hlt₂ hprev₂ hact =>
        have hlt : P₁.steps + k < (P₁.seq P₂).steps := by dsimp [SubProto.seq]; omega
        have heq : ∀ vis, (P₁.seq P₂).action ⟨P₁.steps + k, hlt⟩ vis = P₂.action ⟨k, hlt₂⟩ vis :=
          fun _ => by
            dsimp [SubProto.seq]; have hnot : ¬ (P₁.steps + k < P₁.steps) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        exact ReachableAt.step hlt ((ih (by omega)).mpr ⟨stMid, h₁, hprev₂⟩) (heq _ ▸ hact)
/-- Deterministic single-step execution of a deterministic action. -/
def detStep {c inSlots w : ℕ} (act : Action inSlots w) (st : TableState c inSlots w) :
    TableState c inSlots w :=
  match act with
  | .move _ src dst => st.moveSlot src dst | .turn _ pos => st.turnAt pos
  | .shuffle _ spec => st.permWork (spec.perms.head spec.nonempty)
/-- Predicate stating every `shuffle` action in `P` is a singleton deterministic permutation. -/
def IsDetSubProto {c inSlots w : ℕ} (P : SubProto c inSlots w) : Prop :=
  ∀ (t : Fin P.steps) (vis : VisState c inSlots w) p spec,
    P.action t vis = .shuffle p spec → spec.perms.length = 1
/-- Deterministic state execution of a deterministic `SubProto` for `t ≤ P.steps` steps. -/
def detExecFrom {c inSlots w : ℕ} (P : SubProto c inSlots w) :
    (t : ℕ) → (ht : t ≤ P.steps) → TableState c inSlots w → TableState c inSlots w
  | 0, _, st => st
  | t + 1, ht, st =>
    let stPrev := detExecFrom P t (by omega) st
    detStep (P.action ⟨t, by omega⟩ stPrev.vis) stPrev
/-- Deterministic visible trace of a deterministic `SubProto` for `rem ≤ P.steps` steps. -/
def detTraceFrom {c inSlots w : ℕ} (P : SubProto c inSlots w) :
    (rem : ℕ) → (h : rem ≤ P.steps) → TableState c inSlots w → List (VisState c inSlots w)
  | 0, _, _ => []
  | rem + 1, h, st =>
    let st' := detStep (P.action ⟨P.steps - (rem + 1), by omega⟩ st.vis) st
    st'.vis :: detTraceFrom P rem (by omega) st'
/-- Every reachable state of a deterministic subprotocol equals `detExecFrom`. -/
theorem reachableAt_detExecFrom {c inSlots w : ℕ} (P : SubProto c inSlots w) (hdet : IsDetSubProto P) :
    ∀ {t : ℕ} (ht : t ≤ P.steps) {st₀ st : TableState c inSlots w},
      ReachableAt P st₀ t st → st = detExecFrom P t ht st₀
  | 0, _, _, _, h => by cases h; rfl
  | t + 1, ht, st₀, st, h => by
    cases h with
    | step hlt hprev hact =>
      rw [reachableAt_detExecFrom P hdet (by omega) hprev] at hact
      simp only [detExecFrom, detStep]
      cases hA : P.action ⟨t, hlt⟩ (detExecFrom P t (by omega) st₀).vis with
      | move _ _ _ => rw [hA] at hact; cases hact; rfl
      | turn _ _ => rw [hA] at hact; cases hact; rfl
      | shuffle p spec =>
        rw [hA] at hact; have hlen := hdet ⟨t, hlt⟩ _ p spec hA
        cases hact with
        | shuffle _ _ π hπ _ =>
          rcases spec with ⟨perms, hne⟩
          cases perms with
          | nil => exact absurd rfl hne
          | cons π₀ rest =>
            cases rest with
            | nil => simp only [List.mem_singleton] at hπ; subst hπ; rfl
            | cons _ _ => simp at hlen
/-- For a deterministic subprotocol, `runSubProtoFrom` emits the exact point mass on `detTraceFrom`. -/
theorem runSubProtoFrom_of_det {c inSlots w : ℕ} (P : SubProto c inSlots w) (hdet : IsDetSubProto P) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (st : TableState c inSlots w),
      FinDist.Equiv ((runSubProtoFrom P rem h st).map Prod.snd) (FinDist.pure (detTraceFrom P rem h st))
  | 0, _, _ => FinDist.Equiv.refl _
  | rem + 1, h, st => by
    have hlt : P.steps - (rem + 1) < P.steps := by omega
    have hstepCons : ∀ (st' : TableState c inSlots w),
        FinDist.Equiv
          (((runSubProtoFrom P rem (by omega) st').map (fun p => (p.1, st'.vis :: p.2))).map Prod.snd)
          (FinDist.pure (st'.vis :: detTraceFrom P rem (by omega) st')) := fun st' => by
      have hL : ((runSubProtoFrom P rem (by omega) st').map (fun p => (p.1, st'.vis :: p.2))).map Prod.snd =
          ((runSubProtoFrom P rem (by omega) st').map Prod.snd).map (List.cons st'.vis) := by
        simp only [FinDist.map_map]; rfl
      rw [hL]
      exact FinDist.Equiv.pushforward (List.cons st'.vis)
        (runSubProtoFrom_of_det P hdet rem (by omega) st')
    simp only [runSubProtoFrom, detTraceFrom]
    cases hA : P.action ⟨P.steps - (rem + 1), hlt⟩ st.vis with
    | move _ src dst =>
      rw [FinDist.map_bind]; exact (FinDist.bind_pure_left _ _).trans (hstepCons (st.moveSlot src dst))
    | turn _ pos =>
      rw [FinDist.map_bind]; exact (FinDist.bind_pure_left _ _).trans (hstepCons (st.turnAt pos))
    | shuffle p spec =>
      have hlen := hdet ⟨P.steps - (rem + 1), hlt⟩ st.vis p spec hA
      rcases spec with ⟨perms, hne⟩
      cases perms with
      | nil => exact absurd rfl hne
      | cons π₀ rest =>
        cases rest with
        | nil =>
          have hpure : stepActionDist (.shuffle p ⟨[π₀], hne⟩) st = FinDist.pure (st.permWork π₀) := by
            simp [stepActionDist, FinDist.uniform, FinDist.map, FinDist.pure]
          rw [hpure, FinDist.map_bind]
          exact (FinDist.bind_pure_left _ _).trans (hstepCons (st.permWork π₀))
        | cons _ _ => simp at hlen
/-- Two initial states with identical `detTraceFrom` have equivalent traces under a deterministic `P`. -/
theorem runSubProto_det_trace_equiv {c inSlots w : ℕ} (P : SubProto c inSlots w)
    (hdet : IsDetSubProto P) {st₁ st₂ : TableState c inSlots w}
    (hEq : detTraceFrom P P.steps (Nat.le_refl _) st₁ = detTraceFrom P P.steps (Nat.le_refl _) st₂) :
    FinDist.Equiv ((runSubProto P st₁).map Prod.snd) ((runSubProto P st₂).map Prod.snd) := by
  refine (runSubProtoFrom_of_det P hdet P.steps (Nat.le_refl _) st₁).trans ?_
  rw [hEq]; exact (runSubProtoFrom_of_det P hdet P.steps (Nat.le_refl _) st₂).symm
/-- Partial inverse of an embedding `emb : Fin wLocal ↪ Fin wBig`. -/
def embIdx? {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig) (j : Fin wBig) : Option (Fin wLocal) :=
  (List.finRange wLocal).find? (fun i => decide (emb i = j))
/-- `embIdx? emb (emb k) = some k`. -/
@[simp] theorem embIdx?_emb {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig) (k : Fin wLocal) :
    embIdx? emb (emb k) = some k := by
  unfold embIdx?
  cases hf : (List.finRange wLocal).find? (fun i => decide (emb i = emb k)) with
  | none => have := List.find?_eq_none.mp hf k (List.mem_finRange k); simp at this
  | some i => have ht := List.find?_some hf; simp only [decide_eq_true_eq] at ht; rw [emb.injective ht]
private theorem emb_of_embIdx?_some {wLocal wBig : ℕ} {emb : Fin wLocal ↪ Fin wBig}
    {j : Fin wBig} {k : Fin wLocal} (h : embIdx? emb j = some k) : emb k = j := by
  have ht := List.find?_some h; simp only [decide_eq_true_eq] at ht; exact ht
private theorem ne_of_embIdx?_none {wLocal wBig : ℕ} {emb : Fin wLocal ↪ Fin wBig}
    {j : Fin wBig} (h : embIdx? emb j = none) (i : Fin wLocal) : emb i ≠ j := by
  intro hi; rw [← hi, embIdx?_emb] at h; cases h
/-- Lifts a permutation `π` on `Fin wLocal` along `emb : Fin wLocal ↪ Fin wBig`. -/
def liftPerm {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (π : Equiv.Perm (Fin wLocal)) : Equiv.Perm (Fin wBig) where
  toFun j := match embIdx? emb j with | some i => emb (π i) | none => j
  invFun j := match embIdx? emb j with | some i => emb (π⁻¹ i) | none => j
  left_inv j := by
    dsimp only; cases hf : embIdx? emb j with
    | none => simp [hf]
    | some i => simp [emb_of_embIdx?_some hf]
  right_inv j := by
    dsimp only; cases hf : embIdx? emb j with
    | none => simp [hf]
    | some i =>
      dsimp only; rw [embIdx?_emb]; dsimp only
      rw [show π (π⁻¹ i) = i from Equiv.apply_symm_apply π i, emb_of_embIdx?_some hf]
/-- On embedded indices, `liftPerm emb π (emb i) = emb (π i)`. -/
@[simp] theorem liftPerm_apply_emb {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (π : Equiv.Perm (Fin wLocal)) (i : Fin wLocal) : liftPerm emb π (emb i) = emb (π i) := by
  dsimp only [liftPerm, Equiv.coe_fn_mk]; rw [embIdx?_emb]
/-- Lifting along `Function.Embedding.refl` is the identity. -/
@[simp] theorem liftPerm_refl {w : ℕ} (π : Equiv.Perm (Fin w)) :
    liftPerm (Function.Embedding.refl (Fin w)) π = π :=
  Equiv.Perm.ext (fun j => liftPerm_apply_emb (Function.Embedding.refl (Fin w)) π j)
/-- Multiplicative homomorphism law for `liftPerm`. -/
theorem liftPerm_mul {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (π₁ π₂ : Equiv.Perm (Fin wLocal)) :
    liftPerm emb (π₂ * π₁) = liftPerm emb π₂ * liftPerm emb π₁ := by
  refine Equiv.Perm.ext (fun j => ?_)
  cases hf : embIdx? emb j with
  | none => simp only [Equiv.Perm.mul_apply, liftPerm, Equiv.coe_fn_mk, hf]
  | some i => rw [← emb_of_embIdx?_some hf]; simp [Equiv.Perm.mul_apply]
/-- Lifts a workspace-only `ShuffleSpec` along `emb`. -/
def liftShuffleSpec {wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (spec : ShuffleSpec wLocal) : ShuffleSpec wBig :=
  ⟨spec.perms.map (liftPerm emb), fun h => spec.nonempty (List.map_eq_nil_iff.mp h)⟩
/-- Lifts a local workspace-only action along `emb`. -/
def liftAction {inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig) :
    Action 0 wLocal → Action inSlots wBig
  | .move _ (.inl i) _ => Fin.elim0 i | .move _ _ (.inl j) => Fin.elim0 j
  | .move p (.inr i) (.inr j) => .move p (.inr (emb i)) (.inr (emb j))
  | .turn _ (.inl i) => Fin.elim0 i | .turn p (.inr i) => .turn p (.inr (emb i))
  | .shuffle p spec => .shuffle p (liftShuffleSpec emb spec)
/-- Projects a big visible state onto the `wLocal` embedded workspace slots. -/
def restrictVis {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (vis : VisState c inSlots wBig) : VisState c 0 wLocal := ⟨Fin.elim0, fun i => vis.workVis (emb i)⟩
/-- Projects a big table state onto the `wLocal` embedded workspace slots. -/
def restrictState {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (st : TableState c inSlots wBig) : TableState c 0 wLocal := ⟨Fin.elim0, fun i => st.work (emb i)⟩
/-- Patches a local workspace state back into `base` along `emb`. -/
def patchState {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) : TableState c inSlots wBig :=
  ⟨base.inp, fun j => match embIdx? emb j with | some i => loc.work i | none => base.work j⟩
/-- Patches a local visible state back into `baseVis` along `emb`. -/
def patchVis {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (baseVis : VisState c inSlots wBig) (locVis : VisState c 0 wLocal) : VisState c inSlots wBig :=
  ⟨baseVis.inpVis, fun j => match embIdx? emb j with | some i => locVis.workVis i | none => baseVis.workVis j⟩
/-- `(patchState emb base loc).vis = patchVis emb base.vis loc.vis`. -/
theorem vis_patchState {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) :
    (patchState emb base loc).vis = patchVis emb base.vis loc.vis := by
  refine VisState.ext rfl ?_; funext j; simp only [TableState.vis, patchState, patchVis]
  cases embIdx? emb j <;> rfl
/-- `restrictVis emb (patchState emb base loc).vis = loc.vis`. -/
theorem restrictVis_patchState {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) :
    restrictVis emb (patchState emb base loc).vis = loc.vis := by
  refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_
  funext i; simp [restrictVis, patchState, TableState.vis]
/-- Patching a restricted state back into `base` recovers `base`. -/
theorem patchState_restrictState {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) : patchState emb base (restrictState emb base) = base := by
  refine TableState.ext rfl ?_; funext j; simp only [patchState, restrictState]
  cases hf : embIdx? emb j with | none => rfl | some k => dsimp only; rw [emb_of_embIdx?_some hf]
/-- Lifts a local workspace-only subprotocol `P` to act on `emb` inside a larger table. -/
def liftSubProto {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (P : SubProto c 0 wLocal) : SubProto c inSlots wBig :=
  ⟨P.steps, fun t vis => liftAction emb (P.action t (restrictVis emb vis))⟩
private theorem patchState_moveSlot {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) (i j : Fin wLocal) :
    (patchState emb base loc).moveSlot (.inr (emb i)) (.inr (emb j)) =
    patchState emb base (loc.moveSlot (.inr i) (.inr j)) := by
  have hinp : ((patchState emb base loc).moveSlot (.inr (emb i)) (.inr (emb j))).inp = base.inp := by
    simp only [TableState.moveSlot, TableState.get, TableState.set, patchState]
    split_ifs <;> cases (match embIdx? emb (emb j) with | some k => loc.work k | none => base.work (emb j)) <;> rfl
  refine TableState.ext hinp ?_; funext u
  simp only [TableState.moveSlot, TableState.get, TableState.set, patchState, embIdx?_emb]
  by_cases hij : i = j
  · subst hij; simp
  · have h1 : (Sum.inr (emb i) : Pos inSlots wBig) ≠ Sum.inr (emb j) :=
      fun h => hij (emb.injective (Sum.inr.inj h))
    have h2 : (Sum.inr i : Pos 0 wLocal) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
    simp only [h1, h2, ↓reduceIte]
    cases loc.work j with
    | some _ => rfl
    | none =>
      dsimp only; cases hf : embIdx? emb u with
      | none => simp [(ne_of_embIdx?_none hf i).symm, (ne_of_embIdx?_none hf j).symm]
      | some k =>
        rw [← emb_of_embIdx?_some hf]; dsimp only
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
private theorem patchState_turnAt {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) (i : Fin wLocal) :
    (patchState emb base loc).turnAt (.inr (emb i)) = patchState emb base (loc.turnAt (.inr i)) := by
  refine TableState.ext rfl ?_; funext u
  simp only [TableState.turnAt, TableState.get, TableState.set, patchState, embIdx?_emb]
  cases hf : embIdx? emb u with
  | none => simp [(ne_of_embIdx?_none hf i).symm]
  | some k =>
    rw [← emb_of_embIdx?_some hf]; dsimp only
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
private theorem patchState_permWork {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) (π : Equiv.Perm (Fin wLocal)) :
    (patchState emb base loc).permWork (liftPerm emb π) = patchState emb base (loc.permWork π) := by
  refine TableState.ext rfl ?_; funext u
  have hinv : (liftPerm emb π)⁻¹ = liftPerm emb π⁻¹ := rfl
  simp only [TableState.permWork, patchState, hinv]
  cases hf : embIdx? emb u with
  | none => simp only [liftPerm, Equiv.coe_fn_mk, hf]
  | some k => rw [← emb_of_embIdx?_some hf, liftPerm_apply_emb, embIdx?_emb]

/-- **Fundamental Lifting Theorem (`runSubProtoFrom_lift`).** -/
theorem runSubProtoFrom_lift {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (P : SubProto c 0 wLocal) (base : TableState c inSlots wBig) :
    ∀ (rem : ℕ) (h : rem ≤ P.steps) (loc : TableState c 0 wLocal),
      runSubProtoFrom (liftSubProto emb P) rem h (patchState emb base loc) =
      (runSubProtoFrom P rem h loc).map
        (fun p => (patchState emb base p.1, p.2.map (patchVis emb base.vis)))
  | 0, _, _ => rfl
  | rem + 1, h, loc => by
    have hstep : ∀ (act : Action 0 wLocal) (l : TableState c 0 wLocal),
        stepActionDist (liftAction emb act) (patchState emb base l) =
        (stepActionDist act l).map (patchState emb base) := fun act l => by
      cases act with
      | move _ src dst =>
        rcases src with i | i; · exact Fin.elim0 i
        rcases dst with j | j; · exact Fin.elim0 j
        simp [liftAction, stepActionDist, FinDist.pure, FinDist.map, patchState_moveSlot]
      | turn _ pos =>
        rcases pos with i | i; · exact Fin.elim0 i
        simp [liftAction, stepActionDist, FinDist.pure, FinDist.map, patchState_turnAt]
      | shuffle _ spec =>
        simp only [liftAction, liftShuffleSpec, stepActionDist, FinDist.map, FinDist.uniform,
          List.map_map, List.length_map]
        congr 1; exact List.map_congr_left (fun π _ => Prod.ext (patchState_permWork emb base l π) rfl)
    have hact : (liftSubProto (inSlots := inSlots) emb P).action
        ⟨(liftSubProto (inSlots := inSlots) emb P).steps - (rem + 1), by dsimp [liftSubProto]; omega⟩
        (patchState emb base loc).vis =
        liftAction emb (P.action ⟨P.steps - (rem + 1), by omega⟩ loc.vis) := by
      dsimp only [liftSubProto]; rw [restrictVis_patchState]
    simp only [runSubProtoFrom, hact, hstep, FinDist.map_bind]
    simp only [FinDist.bind, FinDist.map, List.flatMap_map, List.map_map]
    congr 1; apply List.flatMap_congr; intro p _
    rw [runSubProtoFrom_lift emb P base rem (by omega) p.1]
    simp only [FinDist.map, List.map_map, vis_patchState]; rfl
/-- Top-level lifting theorem for `runSubProto`. -/
theorem runSubProto_lift {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (P : SubProto c 0 wLocal) (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) :
    runSubProto (liftSubProto emb P) (patchState emb base loc) =
    (runSubProto P loc).map (fun p => (patchState emb base p.1, p.2.map (patchVis emb base.vis))) :=
  runSubProtoFrom_lift emb P base P.steps (Nat.le_refl _) loc
/-- Trace-security lifting lemma for `liftSubProto`. -/
theorem subProto_lift_trace_equiv {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (P : SubProto c 0 wLocal) {base₁ base₂ : TableState c inSlots wBig}
    {loc₁ loc₂ : TableState c 0 wLocal} (hvis : base₁.vis = base₂.vis)
    (hloc : FinDist.Equiv ((runSubProto P loc₁).map Prod.snd) ((runSubProto P loc₂).map Prod.snd)) :
    FinDist.Equiv
      ((runSubProto (liftSubProto emb P) (patchState emb base₁ loc₁)).map Prod.snd)
      ((runSubProto (liftSubProto emb P) (patchState emb base₂ loc₂)).map Prod.snd) := by
  rw [runSubProto_lift, runSubProto_lift, hvis, FinDist.map_map, FinDist.map_map]
  have h1 : ∀ (b : TableState c inSlots wBig) (l : TableState c 0 wLocal),
      ((runSubProto P l).map (Prod.snd ∘ fun p =>
        (patchState emb b p.1, p.2.map (patchVis emb base₂.vis)))) =
      ((runSubProto P l).map Prod.snd).map (List.map (patchVis emb base₂.vis)) := fun _ _ => by
    simp only [FinDist.map_map]; rfl
  rw [h1 base₁ loc₁, h1 base₂ loc₂]; exact FinDist.Equiv.pushforward _ hloc
/-- Lifted subprotocol reachability preserves `inp` and non-embedded slots, restricting to `P`. -/
theorem reachableAt_lift {c inSlots wLocal wBig : ℕ} (emb : Fin wLocal ↪ Fin wBig)
    (P : SubProto c 0 wLocal) (base : TableState c inSlots wBig) (loc : TableState c 0 wLocal) :
    ∀ {t : ℕ} {st : TableState c inSlots wBig},
      ReachableAt (liftSubProto emb P) (patchState emb base loc) t st →
      ∃ loc', st = patchState emb base loc' ∧ ReachableAt P loc t loc' := by
  intro t st h
  induction h with
  | zero => exact ⟨loc, rfl, .zero⟩
  | step ht _ hact ih =>
    rcases ih with ⟨locMid, rfl, hlocMid⟩
    dsimp only [liftSubProto] at hact; rw [restrictVis_patchState] at hact
    have htP : _ < P.steps := ht
    cases hA : P.action ⟨_, htP⟩ locMid.vis with
    | move p src dst =>
      rcases src with i | i; · exact Fin.elim0 i
      rcases dst with j | j; · exact Fin.elim0 j
      rw [hA] at hact; cases hact
      exact ⟨locMid.moveSlot (.inr i) (.inr j), patchState_moveSlot emb base locMid i j,
        ReachableAt.step (P := P) htP hlocMid (hA ▸ ActionStep.move p (.inr i) (.inr j) locMid)⟩
    | turn p pos =>
      rcases pos with i | i; · exact Fin.elim0 i
      rw [hA] at hact; cases hact
      exact ⟨locMid.turnAt (.inr i), patchState_turnAt emb base locMid i,
        ReachableAt.step (P := P) htP hlocMid (hA ▸ ActionStep.turn p (.inr i) locMid)⟩
    | shuffle p spec =>
      rw [hA] at hact
      cases hact with
      | shuffle _ _ π hπ _ =>
        rcases List.mem_map.mp hπ with ⟨π₀, hπ₀, rfl⟩
        exact ⟨locMid.permWork π₀, patchState_permWork emb base locMid π₀,
          ReachableAt.step (P := P) htP hlocMid (hA ▸ ActionStep.shuffle p spec π₀ hπ₀ locMid)⟩

/-! ## Section 4: Double Cyclic Shuffles, Basic Bit Gadgets, and Theorem 3 -/
/-- Cyclic shift permutation `j ↦ (j + r) mod m` on `Fin m`. -/
def cyclicShiftPerm (m : ℕ) (r : Fin m) : Equiv.Perm (Fin m) := FinDist.finAddPerm m r
/-- Group composition law for `cyclicShiftPerm`. -/
theorem cyclicShiftPerm_mul (m : ℕ) (r₁ r₂ : Fin m) :
    cyclicShiftPerm m r₂ * cyclicShiftPerm m r₁ =
    cyclicShiftPerm m ⟨(r₁.val + r₂.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt)⟩ := by
  ext j; simp only [Equiv.Perm.mul_apply, cyclicShiftPerm, FinDist.finAddPerm, Equiv.coe_fn_mk]
  exact (Nat.ModEq.add_right r₂.val (Nat.mod_modEq (j.val + r₁.val) m)).trans
    (Nat.add_assoc j.val r₁.val r₂.val ▸ (Nat.ModEq.add_left j.val (Nat.mod_modEq (r₁.val + r₂.val) m)).symm)
/-- Uniform cyclic-shift `ShuffleSpec` over an embedded tuple of `m` workspace slots. -/
def cyclicEmbShuffleSpec {w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w) : ShuffleSpec w where
  perms := (List.finRange m).map (fun r => liftPerm emb (cyclicShiftPerm m r))
  nonempty := fun h => by
    have := congrArg List.length h; simp only [List.length_map, List.length_finRange, List.length_nil] at this; omega
/-- Two-step double cyclic shuffle (Alice then Bob) on `emb`, guaranteeing active robustness. -/
def doubleCyclicSubProto {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w) :
    SubProto c inSlots w :=
  (SubProto.single (.shuffle .alice (cyclicEmbShuffleSpec hm emb))).seq
    (SubProto.single (.shuffle .bob (cyclicEmbShuffleSpec hm emb)))
/-- Reachability across `doubleCyclicSubProto` reduces to a single net cyclic shift `r : Fin m`. -/
theorem reachableAt_doubleCyclic {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w)
    (st₀ st : TableState c inSlots w)
    (h : ReachableAt (doubleCyclicSubProto hm emb) st₀ 2 st) :
    ∃ r : Fin m, st = st₀.permWork (liftPerm emb (cyclicShiftPerm m r)) := by
  obtain ⟨st1, h1, h2'⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt ((SubProto.single _).seq (SubProto.single _)) st₀ (1 + 1) st from h)
  rcases h1 with _ | ⟨_, h0, ha0⟩; cases h0
  rcases h2' with _ | ⟨_, h0, ha1⟩; cases h0
  cases ha0 with | shuffle _ _ π₁ hπ₁ _ =>
  cases ha1 with | shuffle _ _ π₂ hπ₂ _ =>
  simp only [cyclicEmbShuffleSpec, List.mem_map, List.mem_finRange, true_and] at hπ₁ hπ₂
  rcases hπ₁ with ⟨r₁, rfl⟩; rcases hπ₂ with ⟨r₂, rfl⟩
  refine ⟨⟨(r₁.val + r₂.val) % m, Nat.mod_lt _ hm⟩, ?_⟩
  rw [TableState.permWork_mul, ← liftPerm_mul, cyclicShiftPerm_mul]
/-- Exact two-step expansion of `(doubleCyclicSubProto hm emb).seq rest`. -/
theorem runSubProto_doubleCyclic_expand {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w)
    (rest : SubProto c inSlots w) (st : TableState c inSlots w) :
    FinDist.Equiv
      ((runSubProto ((doubleCyclicSubProto hm emb).seq rest) st).map Prod.snd)
      ((FinDist.uniformFin m).bind (fun r₁ =>
        (FinDist.uniformFin m).bind (fun r₂ =>
          let s₁ := st.permWork (liftPerm emb (cyclicShiftPerm m r₁))
          let s₂ := st.permWork (liftPerm emb (cyclicShiftPerm m (FinDist.finAddPerm m r₁ r₂)))
          ((runSubProto rest s₂).map Prod.snd).map (fun tr => s₁.vis :: s₂.vis :: tr)))) := by
  refine (FinDist.Equiv.pushforward Prod.snd
    (runSubProtoFrom_seq (doubleCyclicSubProto hm emb) rest 2 (Nat.le_refl _) st)).trans ?_
  have h2step : (runSubProtoFrom (doubleCyclicSubProto hm emb) 2 (Nat.le_refl _) st).entries =
      ((FinDist.uniformFin m).bind (fun r₁ =>
        (FinDist.uniformFin m).map (fun r₂ =>
          let s₁ := st.permWork (liftPerm emb (cyclicShiftPerm m r₁))
          let s₂ := s₁.permWork (liftPerm emb (cyclicShiftPerm m r₂))
          (s₂, [s₁.vis, s₂.vis])))).entries := by
    have ha : ∀ (k : Fin (doubleCyclicSubProto (c := c) (inSlots := inSlots) hm emb).steps) vis,
        (doubleCyclicSubProto (c := c) (inSlots := inSlots) hm emb).action k vis =
        if k.val = 0 then .shuffle .alice (cyclicEmbShuffleSpec hm emb)
        else .shuffle .bob (cyclicEmbShuffleSpec hm emb) := fun k _ => by
      rcases k with ⟨k, hk⟩; change k < 1 + 1 at hk
      dsimp [doubleCyclicSubProto, SubProto.seq, SubProto.single]
      by_cases h0 : k = 0
      · subst h0; rfl
      · have h1 : ¬ (k < 1) := by omega
        simp only [h0, h1, ↓reduceDIte, ↓reduceIte]
    have hsteps : (doubleCyclicSubProto (c := c) (inSlots := inSlots) hm emb).steps = 2 := rfl
    have hflat : ∀ {α β : Type} (f : α → β) (l : List α), l.flatMap (fun x => [f x]) = l.map f := by
      intro α β f l; induction l with | nil => rfl | cons a t ih => simp [ih]
    simp only [runSubProtoFrom, ha, hsteps, show 2 - (1 + 1) = 0 from rfl,
      show 2 - (0 + 1) = 1 from rfl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, stepActionDist,
      cyclicEmbShuffleSpec, FinDist.uniformFin, FinDist.uniform, FinDist.bind, FinDist.map,
      FinDist.pure, List.length_map, List.length_finRange, List.map_map, List.flatMap_map,
      List.map_cons, List.map_nil, mul_one, hflat]; rfl
  intro tr; rw [FinDist.map_bind, FinDist.prob_bind, h2step, FinDist.prob_bind]
  have hL : FinDist.sumQ ((FinDist.uniformFin m).bind (fun r₁ =>
      (FinDist.uniformFin m).map (fun r₂ =>
        let s₁ := st.permWork (liftPerm emb (cyclicShiftPerm m r₁))
        let s₂ := s₁.permWork (liftPerm emb (cyclicShiftPerm m r₂))
        (s₂, [s₁.vis, s₂.vis])))).entries
      (fun p => p.2 * (((runSubProto rest p.1.1).map (fun q => (q.1, p.1.2 ++ q.2))).map
        Prod.snd).prob tr) =
      FinDist.sumQ (FinDist.uniformFin m).entries (fun r₁ =>
        FinDist.sumQ (FinDist.uniformFin m).entries (fun r₂ =>
          (r₁.2 * r₂.2) *
            (((runSubProto rest ((st.permWork (liftPerm emb (cyclicShiftPerm m r₁.1))).permWork
              (liftPerm emb (cyclicShiftPerm m r₂.1)))).map (fun q =>
                (q.1, [(st.permWork (liftPerm emb (cyclicShiftPerm m r₁.1))).vis,
                  ((st.permWork (liftPerm emb (cyclicShiftPerm m r₁.1))).permWork
                    (liftPerm emb (cyclicShiftPerm m r₂.1))).vis] ++ q.2))).map Prod.snd).prob tr)) := by
    simp only [FinDist.bind, FinDist.map, FinDist.sumQ_flatMap, FinDist.sumQ_map]
  rw [hL]; apply FinDist.sumQ_congr; intro r₁ _; rw [FinDist.prob_bind, ← FinDist.sumQ_mul_left]
  apply FinDist.sumQ_congr; intro r₂ _; rw [mul_assoc]; congr 1
  have hmul : (st.permWork (liftPerm emb (cyclicShiftPerm m r₁.1))).permWork
      (liftPerm emb (cyclicShiftPerm m r₂.1)) =
      st.permWork (liftPerm emb (cyclicShiftPerm m (FinDist.finAddPerm m r₁.1 r₂.1))) := by
    rw [TableState.permWork_mul, ← liftPerm_mul, cyclicShiftPerm_mul]
    congr 3; ext; simp [FinDist.finAddPerm, Nat.add_comm]
  rw [hmul]; simp only [FinDist.map_map, FinDist.prob_map, Function.comp_def, List.cons_append, List.nil_append]

/-- **Double-Cyclic Collapse Theorem:** visibility-preserving double cyclic shuffles collapse to a
single uniform net shift `r : Fin m`. -/
theorem runSubProto_doubleCyclic_trace {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w)
    (rest : SubProto c inSlots w) (st : TableState c inSlots w)
    (hvis : ∀ r : Fin m, (st.permWork (liftPerm emb (cyclicShiftPerm m r))).vis = st.vis) :
    FinDist.Equiv
      ((runSubProto ((doubleCyclicSubProto hm emb).seq rest) st).map Prod.snd)
      ((FinDist.uniformFin m).bind (fun r =>
        ((runSubProto rest (st.permWork (liftPerm emb (cyclicShiftPerm m r)))).map Prod.snd).map
          (fun tr => st.vis :: st.vis :: tr))) := by
  refine (runSubProto_doubleCyclic_expand hm emb rest st).trans ?_
  intro tr; rw [FinDist.prob_bind]
  have hrew : ∀ r₁ : Fin m,
      ((FinDist.uniformFin m).bind (fun r₂ =>
        let s₁ := st.permWork (liftPerm emb (cyclicShiftPerm m r₁))
        let s₂ := st.permWork (liftPerm emb (cyclicShiftPerm m (FinDist.finAddPerm m r₁ r₂)))
        ((runSubProto rest s₂).map Prod.snd).map (fun t => s₁.vis :: s₂.vis :: t))).prob tr =
      ((FinDist.uniformFin m).bind (fun r =>
        ((runSubProto rest (st.permWork (liftPerm emb (cyclicShiftPerm m r)))).map Prod.snd).map
          (fun t => st.vis :: st.vis :: t))).prob tr := fun r₁ =>
    FinDist.bind_uniformFin_perm (FinDist.finAddPerm m r₁) _ _
      (fun r₂ => by dsimp only; rw [hvis r₁, hvis (FinDist.finAddPerm m r₁ r₂)]; exact FinDist.Equiv.refl _) tr
  rw [FinDist.sumQ_congr (fun p _ => by rw [hrew p.1]), FinDist.sumQ_mul_right]
  have hmass : FinDist.sumQ (FinDist.uniformFin m).entries (fun p => p.2) = 1 := by
    simp only [FinDist.uniformFin, FinDist.uniform, FinDist.sumQ_map, List.length_finRange]
    have hlen : ∀ l : List (Fin m),
        FinDist.sumQ l (fun _ => (1 : ℚ) / (m : ℚ)) = (l.length : ℚ) * ((1 : ℚ) / (m : ℚ)) := by
      intro l; induction l with
      | nil => simp [FinDist.sumQ]
      | cons _ _ ih => simp only [FinDist.sumQ, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring
    rw [hlen, List.length_finRange, mul_one_div, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))]
  rw [hmass, one_mul]

/-- **Active-Cheating Robustness of Double Cyclic Shuffles.** -/
theorem doubleCyclic_active_robust {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w)
    (rest : SubProto c inSlots w) (st : TableState c inSlots w) (rAdv : Fin m)
    (hvis : ∀ r : Fin m, (st.permWork (liftPerm emb (cyclicShiftPerm m r))).vis = st.vis) :
    FinDist.Equiv
      ((FinDist.uniformFin m).bind (fun rHonest =>
        let rNet : Fin m := FinDist.finAddPerm m rAdv rHonest
        ((runSubProto rest (st.permWork (liftPerm emb (cyclicShiftPerm m rNet)))).map Prod.snd).map
          (fun tr => st.vis :: st.vis :: tr)))
      ((runSubProto ((doubleCyclicSubProto hm emb).seq rest) st).map Prod.snd) :=
  (FinDist.bind_uniformFin_perm (FinDist.finAddPerm m rAdv) _ _ (fun _ => FinDist.Equiv.refl _)).trans
    (runSubProto_doubleCyclic_trace hm emb rest st hvis).symm
/-- Embedding `[0, 1, 2, 3] ↪ Fin 8`. -/
def emb4in8 : Fin 4 ↪ Fin 8 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Embedding `[2, 3, 4, 5, 6, 7] ↪ Fin 8`. -/
def emb6in8 : Fin 6 ↪ Fin 8 :=
  ⟨fun i => ⟨i.val + 2, by omega⟩, fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
/-- 1-step oblivious 2-card negation subprotocol (`NOT`). -/
def not2SubProto : SubProto 2 0 2 := SubProto.single (.shuffle .alice (detPermSpec (Equiv.swap 0 1)))
/-- Initial 2-slot state for `not2SubProto` and `discard2SubProto`. -/
def bit2Init (b : Bool) : TableState 2 0 2 :=
  ⟨Fin.elim0, fun | ⟨0, _⟩ => faceDownSlot (bitSuit b) | ⟨1, _⟩ => faceDownSlot (bitSuit (!b))⟩
/-- Correctness of `not2SubProto`. -/
theorem not2SubProto_correct (b : Bool) (st : TableState 2 0 2)
    (h : ReachableAt not2SubProto (bit2Init b) 1 st) : st = bit2Init (!b) := by
  rw [reachableAt_detExecFrom not2SubProto (fun _ _ _ _ heq => by cases heq; rfl) (Nat.le_refl _) h]
  cases b <;> (refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
/-- Exact `ℚ` committed-output security of `not2SubProto`. -/
theorem not2SubProto_secure :
    FinDist.Equiv ((runSubProto not2SubProto (bit2Init false)).map Prod.snd)
      ((runSubProto not2SubProto (bit2Init true)).map Prod.snd) := by
  refine runSubProto_det_trace_equiv not2SubProto (fun _ _ _ _ h => by cases h; rfl) ?_
  simp only [detTraceFrom, detStep, not2SubProto, SubProto.single, List.cons.injEq, and_true]
  refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide
/-- Deterministic reveal-and-sort suffix of `discard2SubProto` (3 steps). -/
def discard2Det : SubProto 2 0 2 where
  steps := 3
  action t vis := match t with
    | ⟨0, _⟩ => .turn .alice (.inr 0) | ⟨1, _⟩ => .turn .alice (.inr 1)
    | ⟨2, _⟩ =>
      if vis.workVis 0 = .faceUp clubSuit then .shuffle .alice (detPermSpec (Equiv.swap 0 1))
      else .shuffle .alice (detPermSpec 1)
/-- 5-step uniformly secure 2-card recycling subprotocol (`discard2SubProto`). -/
def discard2SubProto : SubProto 2 0 2 :=
  (doubleCyclicSubProto (by decide) (Function.Embedding.refl (Fin 2))).seq discard2Det
/-- Canonical recycled 2-card state `(faceUp ♡, faceUp ♣)`. -/
def discard2Final : TableState 2 0 2 :=
  ⟨Fin.elim0, fun | ⟨0, _⟩ => faceUpSlot heartSuit | ⟨1, _⟩ => faceUpSlot clubSuit⟩
private theorem isDetSubProto_discard2Det : IsDetSubProto discard2Det := fun t _ _ _ h => by
  fin_cases t <;> dsimp [discard2Det] at h
  · cases h
  · cases h
  · split_ifs at h <;> cases h <;> rfl
/-- Correctness of `discard2SubProto`. -/
theorem discard2SubProto_correct (b : Bool) (st : TableState 2 0 2)
    (h : ReachableAt discard2SubProto (bit2Init b) 5 st) : st = discard2Final := by
  obtain ⟨_, hshuf, hdet⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt ((doubleCyclicSubProto (by decide) _).seq discard2Det) (bit2Init b) (2 + 3) st from h)
  obtain ⟨r, rfl⟩ := reachableAt_doubleCyclic (by decide) _ _ _ hshuf
  rw [reachableAt_detExecFrom discard2Det isDetSubProto_discard2Det (Nat.le_refl _) hdet]
  cases b <;> fin_cases r <;> (
    refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
/-- Exact `ℚ` committed-output security of `discard2SubProto`. -/
theorem discard2SubProto_secure :
    FinDist.Equiv ((runSubProto discard2SubProto (bit2Init false)).map Prod.snd)
      ((runSubProto discard2SubProto (bit2Init true)).map Prod.snd) := by
  let emb := Function.Embedding.refl (Fin 2)
  have hvis : ∀ b r, ((bit2Init b).permWork (liftPerm emb (cyclicShiftPerm 2 r))).vis =
      (bit2Init b).vis := fun b r => by
    cases b <;> fin_cases r <;> (
      refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
  have hvis_eq : (bit2Init false).vis = (bit2Init true).vis := by
    refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> rfl
  refine (runSubProto_doubleCyclic_trace (by decide) emb discard2Det (bit2Init false) (hvis false)).trans
    ((FinDist.bind_uniformFin_perm (FinDist.finAddPerm 2 1) _ _ (fun r => by
      have hst : (bit2Init false).permWork (liftPerm emb (cyclicShiftPerm 2 r)) =
          (bit2Init true).permWork (liftPerm emb (cyclicShiftPerm 2 (FinDist.finAddPerm 2 1 r))) := by
        fin_cases r <;> (
          refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
      rw [hst, hvis_eq]; exact FinDist.Equiv.refl _)).trans
      (runSubProto_doubleCyclic_trace (by decide) emb discard2Det (bit2Init true) (hvis true)).symm)
/-- Cheat detection in `discard2SubProto`: identical suits `(s, s)` reveal `(s, s)` at step `4`. -/
theorem discard2SubProto_cheat_detected (s : Fin 2) (st : TableState 2 0 2)
    (h : ReachableAt discard2SubProto ⟨Fin.elim0, fun _ => faceDownSlot s⟩ 4 st) :
    st.vis.workVis 0 = .faceUp s ∧ st.vis.workVis 1 = .faceUp s := by
  obtain ⟨_, hshuf, hdet⟩ := (reachableAt_seq_suffix _ _ _ (by decide)).mp (show
    ReachableAt ((doubleCyclicSubProto (by decide) _).seq discard2Det) _ (2 + 2) st from h)
  obtain ⟨r, rfl⟩ := reachableAt_doubleCyclic (by decide) _ _ _ hshuf
  rw [reachableAt_detExecFrom discard2Det isDetSubProto_discard2Det (by decide) hdet]
  fin_cases s <;> fin_cases r <;> decide

/-! ### Theorem 3: 8-Card Oblivious Copy Protocol (`copy8SubProto`) -/
/-- Initial 8-slot state for **Theorem 3**: bit `b` at `0..1`, face-up deck `♡♣♡♣♡♣` at `2..7`. -/
def copy8Init (b : Bool) : TableState 2 0 8 :=
  ⟨Fin.elim0, fun
    | ⟨0, _⟩ => faceDownSlot (bitSuit b) | ⟨1, _⟩ => faceDownSlot (bitSuit (!b))
    | ⟨2, _⟩ => faceUpSlot heartSuit | ⟨3, _⟩ => faceUpSlot clubSuit
    | ⟨4, _⟩ => faceUpSlot heartSuit | ⟨5, _⟩ => faceUpSlot clubSuit
    | ⟨6, _⟩ => faceUpSlot heartSuit | ⟨7, _⟩ => faceUpSlot clubSuit⟩
/-- Expected final 8-slot state of **Theorem 3**: `♡♣♡♣` at `0..3` and two copies of `b` at `4..7`. -/
def copy8Final (b : Bool) : TableState 2 0 8 :=
  ⟨Fin.elim0, fun
    | ⟨0, _⟩ => faceUpSlot heartSuit | ⟨1, _⟩ => faceUpSlot clubSuit
    | ⟨2, _⟩ => faceUpSlot heartSuit | ⟨3, _⟩ => faceUpSlot clubSuit
    | ⟨4, _⟩ => faceDownSlot (bitSuit b) | ⟨5, _⟩ => faceDownSlot (bitSuit (!b))
    | ⟨6, _⟩ => faceDownSlot (bitSuit b) | ⟨7, _⟩ => faceDownSlot (bitSuit (!b))⟩
/-- Step 2a of Theorem 3: turn auxiliary cards `2..7` face-down (6 steps). -/
def copy8TurnAuxDown : SubProto 2 0 8 := ⟨6, fun t _ => .turn .alice (.inr ⟨t.val + 2, by omega⟩)⟩
/-- Permutation conditionally negating `4..7` and sorting face-up leftovers `0..3` to `♡♣♡♣`. -/
def copy8FixPerm (vis : VisState 2 0 8) : Equiv.Perm (Fin 8) :=
  let negCopies : Equiv.Perm (Fin 8) :=
    if vis.workVis 0 ≠ vis.workVis 2 then Equiv.swap 4 5 * Equiv.swap 6 7 else 1
  let sort03 : Equiv.Perm (Fin 8) :=
    if vis.workVis 0 = .faceUp heartSuit ∧ vis.workVis 1 = .faceUp clubSuit then
      if vis.workVis 2 = .faceUp clubSuit then Equiv.swap 2 3 else 1
    else if vis.workVis 0 = .faceUp heartSuit ∧ vis.workVis 1 = .faceUp heartSuit then Equiv.swap 1 2
    else if vis.workVis 0 = .faceUp clubSuit ∧ vis.workVis 1 = .faceUp clubSuit then Equiv.swap 0 3
    else if vis.workVis 2 = .faceUp clubSuit then Equiv.swap 0 1 * Equiv.swap 2 3
    else Equiv.swap 0 1
  sort03 * negCopies
/-- Step 4 of Theorem 3: turn cards `0..3` face-up and apply `copy8FixPerm` (5 steps). -/
def copy8RevealAndFix : SubProto 2 0 8 where
  steps := 5
  action t vis := match t with
    | ⟨0, _⟩ => .turn .alice (.inr 0) | ⟨1, _⟩ => .turn .alice (.inr 1)
    | ⟨2, _⟩ => .turn .alice (.inr 2) | ⟨3, _⟩ => .turn .alice (.inr 3)
    | ⟨4, _⟩ => .shuffle .alice (detPermSpec (copy8FixPerm vis))

/-- **Theorem 3 (8-Card Oblivious Copy Protocol):** 15-step oblivious protocol producing two
committed 2-card copies of `b` and canonical face-up leftovers `♡ ♣ ♡ ♣`. -/
def copy8SubProto : SubProto 2 0 8 :=
  copy8TurnAuxDown.seq
    ((doubleCyclicSubProto (by decide) emb6in8).seq
      ((doubleCyclicSubProto (by decide) emb4in8).seq copy8RevealAndFix))
private def copy8AfterTurnDown (b : Bool) : TableState 2 0 8 :=
  ⟨Fin.elim0, fun
    | ⟨0, _⟩ => faceDownSlot (bitSuit b) | ⟨1, _⟩ => faceDownSlot (bitSuit (!b))
    | ⟨2, _⟩ => faceDownSlot heartSuit | ⟨3, _⟩ => faceDownSlot clubSuit
    | ⟨4, _⟩ => faceDownSlot heartSuit | ⟨5, _⟩ => faceDownSlot clubSuit
    | ⟨6, _⟩ => faceDownSlot heartSuit | ⟨7, _⟩ => faceDownSlot clubSuit⟩
private theorem copy8TurnAuxDown_det : IsDetSubProto copy8TurnAuxDown := fun _ _ _ _ h => by cases h
private theorem copy8RevealAndFix_det : IsDetSubProto copy8RevealAndFix :=
  fun t _ _ _ h => by fin_cases t <;> cases h; rfl

/-- **Theorem 3 (Correctness).** -/
theorem theorem3_copy8_correct (b : Bool) (st : TableState 2 0 8)
    (h : ReachableAt copy8SubProto (copy8Init b) 15 st) : st = copy8Final b := by
  obtain ⟨st1, h1, hrest1⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt (copy8TurnAuxDown.seq _) (copy8Init b) (6 + 9) st from h)
  have hst1 : st1 = copy8AfterTurnDown b := by
    rw [reachableAt_detExecFrom copy8TurnAuxDown copy8TurnAuxDown_det (Nat.le_refl _) h1]
    cases b <;> (refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
  subst hst1
  obtain ⟨_, hshuf1, hrest2⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt ((doubleCyclicSubProto (by decide) emb6in8).seq _) _ (2 + 7) st from hrest1)
  obtain ⟨s₁, rfl⟩ := reachableAt_doubleCyclic (by decide) emb6in8 _ _ hshuf1
  obtain ⟨_, hshuf2, hdet⟩ := (reachableAt_seq_suffix _ _ _ (Nat.le_refl _)).mp (show
    ReachableAt ((doubleCyclicSubProto (by decide) emb4in8).seq _) _ (2 + 5) st from hrest2)
  obtain ⟨s₂, rfl⟩ := reachableAt_doubleCyclic (by decide) emb4in8 _ _ hshuf2
  rw [reachableAt_detExecFrom copy8RevealAndFix copy8RevealAndFix_det (Nat.le_refl _) hdet]
  cases b <;> fin_cases s₁ <;> fin_cases s₂ <;> (
    refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)

/-- **Theorem 3 (Exact `ℚ` Committed-Output Security).** -/
theorem theorem3_copy8_secure :
    FinDist.Equiv ((runSubProto copy8SubProto (copy8Init false)).map Prod.snd)
      ((runSubProto copy8SubProto (copy8Init true)).map Prod.snd) := by
  have hturn_vis : FinDist.Equiv ((runSubProto copy8TurnAuxDown (copy8Init false)).map Prod.snd)
      ((runSubProto copy8TurnAuxDown (copy8Init true)).map Prod.snd) :=
    runSubProto_det_trace_equiv copy8TurnAuxDown copy8TurnAuxDown_det (by
      simp only [detTraceFrom, detStep, copy8TurnAuxDown, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
        refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide))
  have hshuf_equiv : FinDist.Equiv
      ((runSubProto ((doubleCyclicSubProto (by decide) emb6in8).seq
        ((doubleCyclicSubProto (by decide) emb4in8).seq copy8RevealAndFix))
        (copy8AfterTurnDown false)).map Prod.snd)
      ((runSubProto ((doubleCyclicSubProto (by decide) emb6in8).seq
        ((doubleCyclicSubProto (by decide) emb4in8).seq copy8RevealAndFix))
        (copy8AfterTurnDown true)).map Prod.snd) := by
    have hvis6 : ∀ b r, ((copy8AfterTurnDown b).permWork (liftPerm emb6in8 (cyclicShiftPerm 6 r))).vis =
        (copy8AfterTurnDown b).vis := fun b r => by
      cases b <;> fin_cases r <;> (
        refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
    have hvis4 : ∀ b r₁ r₂,
        (((copy8AfterTurnDown b).permWork (liftPerm emb6in8 (cyclicShiftPerm 6 r₁))).permWork
          (liftPerm emb4in8 (cyclicShiftPerm 4 r₂))).vis =
        ((copy8AfterTurnDown b).permWork (liftPerm emb6in8 (cyclicShiftPerm 6 r₁))).vis := fun b r₁ r₂ => by
      cases b <;> fin_cases r₁ <;> fin_cases r₂ <;> (
        refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)
    have hvis_eq : (copy8AfterTurnDown false).vis = (copy8AfterTurnDown true).vis := by
      refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> rfl
    refine (runSubProto_doubleCyclic_trace (by decide) emb6in8 _ (copy8AfterTurnDown false)
      (hvis6 false)).trans (FinDist.Equiv.trans ?_
        (runSubProto_doubleCyclic_trace (by decide) emb6in8 _ (copy8AfterTurnDown true)
          (hvis6 true)).symm)
    refine FinDist.bind_uniformFin_perm (FinDist.finAddPerm 6 1) _ _ (fun r₁ => ?_)
    rw [hvis_eq]; apply FinDist.Equiv.pushforward
    refine (runSubProto_doubleCyclic_trace (by decide) emb4in8 copy8RevealAndFix _
      (hvis4 false r₁)).trans (FinDist.Equiv.trans ?_
        (runSubProto_doubleCyclic_trace (by decide) emb4in8 copy8RevealAndFix _
          (hvis4 true (FinDist.finAddPerm 6 1 r₁))).symm)
    let shift4 : Fin 4 := if r₁.val % 2 = 0 then 2 else 1
    refine FinDist.bind_uniformFin_perm (FinDist.finAddPerm 4 shift4) _ _ (fun r₂ => ?_)
    rw [hvis6 false, hvis6 true, hvis_eq]; apply FinDist.Equiv.pushforward
    refine runSubProto_det_trace_equiv copy8RevealAndFix copy8RevealAndFix_det ?_
    fin_cases r₁ <;> fin_cases r₂ <;> (
      dsimp only [shift4, detTraceFrom, detStep, copy8RevealAndFix]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
        refine VisState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide))
  exact subProto_seq_trace_equiv copy8TurnAuxDown _
    (fun s => s = copy8AfterTurnDown false ∨ s = copy8AfterTurnDown true)
    (copy8Init false) (copy8Init true)
    (fun p hp => Or.inl (by
      rw [reachableAt_detExecFrom copy8TurnAuxDown copy8TurnAuxDown_det (Nat.le_refl _)
        (mem_runSubProto_reachable copy8TurnAuxDown _ 6 (Nat.le_refl _) _ .zero p hp)]
      refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide))
    (fun p hp => Or.inr (by
      rw [reachableAt_detExecFrom copy8TurnAuxDown copy8TurnAuxDown_det (Nat.le_refl _)
        (mem_runSubProto_reachable copy8TurnAuxDown _ 6 (Nat.le_refl _) _ .zero p hp)]
      refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide))
    hturn_vis
    ((runSubProto ((doubleCyclicSubProto (by decide) emb6in8).seq
      ((doubleCyclicSubProto (by decide) emb4in8).seq copy8RevealAndFix))
      (copy8AfterTurnDown false)).map Prod.snd)
    (fun s hs => by rcases hs with rfl | rfl; exact FinDist.Equiv.refl _; exact hshuf_equiv.symm)
/-- Cheating initial state for Theorem 3 with two identical-suit cards `(s, s)`. -/
def copy8CheatInit (s : Fin 2) : TableState 2 0 8 :=
  ⟨Fin.elim0, fun
    | ⟨0, _⟩ => faceDownSlot s | ⟨1, _⟩ => faceDownSlot s
    | ⟨2, _⟩ => faceUpSlot heartSuit | ⟨3, _⟩ => faceUpSlot clubSuit
    | ⟨4, _⟩ => faceUpSlot heartSuit | ⟨5, _⟩ => faceUpSlot clubSuit
    | ⟨6, _⟩ => faceUpSlot heartSuit | ⟨7, _⟩ => faceUpSlot clubSuit⟩
/-- Count of revealed `heartSuit` cards among slots `0..3`. -/
def countFirst4Hearts (vis : VisState 2 0 8) : ℕ :=
  (if vis.workVis 0 = .faceUp heartSuit then 1 else 0) +
  (if vis.workVis 1 = .faceUp heartSuit then 1 else 0) +
  (if vis.workVis 2 = .faceUp heartSuit then 1 else 0) +
  (if vis.workVis 3 = .faceUp heartSuit then 1 else 0)

/-- **Theorem 3 (100% Wrong-Suit Cheat Detection).** -/
theorem theorem3_copy8_cheat_detected :
    (∀ (b : Bool) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8Init b) 14 st → countFirst4Hearts st.vis = 2) ∧
    (∀ (s : Fin 2) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8CheatInit s) 14 st → countFirst4Hearts st.vis ≠ 2) := by
  have hcheck : ∀ (init mid : TableState 2 0 8),
      detExecFrom copy8TurnAuxDown copy8TurnAuxDown.steps (Nat.le_refl _) init = mid →
      ∀ st, ReachableAt copy8SubProto init 14 st → ∃ (s₁ : Fin 6) (s₂ : Fin 4),
        st = detExecFrom copy8RevealAndFix 4 (by decide)
          ((mid.permWork (liftPerm emb6in8 (cyclicShiftPerm 6 s₁))).permWork
            (liftPerm emb4in8 (cyclicShiftPerm 4 s₂))) := by
    intro init mid hmid st h
    obtain ⟨_, h1, hrest1⟩ := (reachableAt_seq_suffix _ _ _ (by decide)).mp (show
      ReachableAt (copy8TurnAuxDown.seq _) init (6 + 8) st from h)
    rw [reachableAt_detExecFrom copy8TurnAuxDown copy8TurnAuxDown_det (Nat.le_refl _) h1, hmid] at hrest1
    obtain ⟨_, hshuf1, hrest2⟩ := (reachableAt_seq_suffix _ _ _ (by decide)).mp (show
      ReachableAt ((doubleCyclicSubProto (by decide) emb6in8).seq _) mid (2 + 6) st from hrest1)
    obtain ⟨s₁, rfl⟩ := reachableAt_doubleCyclic (by decide) emb6in8 _ _ hshuf1
    obtain ⟨_, hshuf2, hdet⟩ := (reachableAt_seq_suffix _ _ _ (by decide)).mp (show
      ReachableAt ((doubleCyclicSubProto (by decide) emb4in8).seq _) _ (2 + 4) st from hrest2)
    obtain ⟨s₂, rfl⟩ := reachableAt_doubleCyclic (by decide) emb4in8 _ _ hshuf2
    exact ⟨s₁, s₂, reachableAt_detExecFrom copy8RevealAndFix copy8RevealAndFix_det (by decide) hdet⟩
  refine ⟨fun b st h => ?_, fun s st h => ?_⟩
  · obtain ⟨s₁, s₂, rfl⟩ := hcheck _ (copy8AfterTurnDown b) (by
      cases b <;> (refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)) st h
    cases b <;> fin_cases s₁ <;> fin_cases s₂ <;> decide
  · let midC : TableState 2 0 8 := ⟨Fin.elim0, fun
      | ⟨0, _⟩ => faceDownSlot s | ⟨1, _⟩ => faceDownSlot s
      | ⟨2, _⟩ => faceDownSlot heartSuit | ⟨3, _⟩ => faceDownSlot clubSuit
      | ⟨4, _⟩ => faceDownSlot heartSuit | ⟨5, _⟩ => faceDownSlot clubSuit
      | ⟨6, _⟩ => faceDownSlot heartSuit | ⟨7, _⟩ => faceDownSlot clubSuit⟩
    obtain ⟨s₁, s₂, rfl⟩ := hcheck _ midC (by
      fin_cases s <;> (refine TableState.ext (funext (fun i => Fin.elim0 i)) ?_; funext i; fin_cases i <;> decide)) st h
    fin_cases s <;> fin_cases s₁ <;> fin_cases s₂ <;> decide

end PNP.DvorakKoucky21CardModelCore
