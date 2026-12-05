/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kuroda64CSGToNLBACore
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Reverse Simulation (`NLBA → CSG`), Kuroda's Theorem, Decidability, and `CFL ⊊ CSL`

This module completes the formalization of S.-Y. Kuroda's paper *"Classes of languages and
linear-bounded automata"* (*Information and Control* **7**(2):207–223, June 1964,
`doi:10.1016/s0019-9958(64)90120-2`):

1. **Reverse Simulation (`nlbaToCSG` & `kuroda64_nlba_to_csg`):**
   Given any finite `NLBA M`, we construct an explicit Kuroda Normal Form grammar
   `nlbaToCSG M` (hence automatically monotonic and equivalent to a context-sensitive grammar)
   using Kuroda's two-track composite symbol encoding `[orig, work, isLeft, isRight, head]`
   across three phases:
   - **Generation phase:** generates `n ≥ 1` initialized two-track cells with boundary flags
     and wakes the initial LBA head `onLeft M.start` at cell `1`.
   - **Simulation phase:** simulates every interior and endmarker LBA transition on the bottom
     track via length-1 (`A → B`) and length-2 (`A B → C D`) Kuroda Normal Form rules without
     ever altering string length or the top-track input word.
   - **Cleanup phase:** once an accepting state appears on any cell, propagates an erasure
     signal left and right and projects the top track to terminals `a_1 ... a_n`.
2. **Flagship Theorem 1 (`kuroda64_csg_eq_nlba`):**
   `IsCSL L ↔ IsMonotonicLang L ↔ IsKurodaNFLang L ↔ IsNLBALang L` over finite alphabets.
3. **Computable Membership Decidability (`kuroda64_csg_membership_decidable`):**
   Bounded reachability closure (`reachFinset`) over the finite configuration graph of exact
   cardinality `|Q| · (|w| + 2) · |Γ|^{|w|}` yields a computable `DecidablePred` for every
   `NLBA` and every Kuroda Normal Form grammar.
4. **Strict Separation `CFL ⊊ CSL = NLBA` (`kuroda64_decidability_and_strict_cfl_separation`):**
   - Full `ε`-elimination via parse trees proves `CFL ⊆ CSL` for all nonempty-word context-free
     languages (against Mathlib's `Language.IsContextFree`).
   - Explicit 13-rule Kuroda Normal Form grammar `anbncnCSG` generates `{ a^n b^n c^n | n ≥ 1 }`,
     paired with kernel-verified derivation and `NLBA` acceptance/rejection witnesses.
   - General Bar-Hillel pumping lemma on minimum-node-count parse trees proves
     `¬ Language.IsContextFree anbncn`, establishing **`CFL ⊊ CSL = NLBA`**.
-/

namespace PNP.Kuroda64NLBAToCSGTheorem

open PNP.Kuroda64CSGAndLBACore
open PNP.Kuroda64CSGToNLBACore

/-! ## Section 1: Reverse Direction (`nlbaToCSG M`) via Kuroda's 2-Track Encoding -/

section NLBAToCSG

/-- Position of the LBA head relative to a composite two-track cell:
- `onLeft q`: head is on the left endmarker `⊢` in state `q` (carried by cell `0` with `isLeft = true`).
- `onCell q`: head is directly on this interior cell in state `q`.
- `onRight q`: head is on the right endmarker `⊣` in state `q` (carried by cell `n-1` with `isRight = true`). -/
inductive HeadLoc (Q : Type) where
  -- Head sits on `⊢` in state `q`.
  | onLeft (q : Q) : HeadLoc Q
  -- Head sits on this tape cell in state `q`.
  | onCell (q : Q) : HeadLoc Q
  -- Head sits on `⊣` in state `q`.
  | onRight (q : Q) : HeadLoc Q
  deriving DecidableEq, Repr

/-- Control state carried by a `HeadLoc`. -/
def HeadLoc.state {Q : Type} : HeadLoc Q → Q
  | .onLeft q => q
  | .onCell q => q
  | .onRight q => q

/-- Equivalence proving finiteness of `HeadLoc Q`. -/
def HeadLoc.equivSum (Q : Type) : HeadLoc Q ≃ Q ⊕ Q ⊕ Q where
  toFun
    | .onLeft q => .inl q
    | .onCell q => .inr (.inl q)
    | .onRight q => .inr (.inr q)
  invFun
    | .inl q => .onLeft q
    | .inr (.inl q) => .onCell q
    | .inr (.inr q) => .onRight q
  left_inv h := by cases h <;> rfl
  right_inv x := by rcases x with q | q | q <;> rfl

instance {Q : Type} [Fintype Q] : Fintype (HeadLoc Q) :=
  Fintype.ofEquiv _ (HeadLoc.equivSum Q).symm

/-- Kuroda's two-track composite cell symbol: immutable top track `orig : T`, mutable LBA work
track `work : Γ`, endmarker adjacency flags `isLeft`/`isRight`, and optional head marker. -/
structure TrackCell (Q Γ T : Type) where
  -- Immutable top-track original input symbol.
  orig : T
  -- Mutable bottom-track LBA work-tape symbol.
  work : Γ
  -- True iff this is the leftmost cell (immediately right of `⊢`).
  isLeft : Bool
  -- True iff this is the rightmost cell (immediately left of `⊣`).
  isRight : Bool
  -- Optional head location and control state.
  head : Option (HeadLoc Q)
  deriving DecidableEq, Repr

/-- Equivalence proving finiteness of `TrackCell Q Γ T`. -/
def TrackCell.equivProd (Q Γ T : Type) :
    TrackCell Q Γ T ≃ T × Γ × Bool × Bool × Option (HeadLoc Q) where
  toFun c := (c.orig, c.work, c.isLeft, c.isRight, c.head)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl

instance {Q Γ T : Type} [Fintype Q] [Fintype Γ] [Fintype T] : Fintype (TrackCell Q Γ T) :=
  Fintype.ofEquiv _ (TrackCell.equivProd Q Γ T).symm

/-- Nonterminals of the Kuroda Normal Form grammar `nlbaToCSG M`. -/
inductive NLBANT (Q Γ T : Type) where
  -- Grammar start symbol.
  | start : NLBANT Q Γ T
  -- Right-growing generator symbol for words of length `n ≥ 2`.
  | genMid : NLBANT Q Γ T
  -- Unwoken generated cell carrying input symbol `a` and `isLeft` flag.
  | genCell (a : T) (isLeft : Bool) : NLBANT Q Γ T
  -- Leftward wake signal carrying input symbol `a` and `isRight` flag.
  | wakeCell (a : T) (isRight : Bool) : NLBANT Q Γ T
  -- Active two-track simulation cell.
  | cell (c : TrackCell Q Γ T) : NLBANT Q Γ T
  -- Cleaned cell ready to emit terminal `a`.
  | clean (a : T) : NLBANT Q Γ T
  deriving DecidableEq, Repr

/-- Equivalence proving finiteness of `NLBANT Q Γ T`. -/
def NLBANT.equivSum (Q Γ T : Type) :
    NLBANT Q Γ T ≃ (Unit ⊕ Unit) ⊕ (T × Bool) ⊕ (T × Bool) ⊕ TrackCell Q Γ T ⊕ T where
  toFun
    | .start => .inl (.inl ())
    | .genMid => .inl (.inr ())
    | .genCell a b => .inr (.inl (a, b))
    | .wakeCell a b => .inr (.inr (.inl (a, b)))
    | .cell c => .inr (.inr (.inr (.inl c)))
    | .clean a => .inr (.inr (.inr (.inr a)))
  invFun
    | .inl (.inl ()) => .start
    | .inl (.inr ()) => .genMid
    | .inr (.inl (a, b)) => .genCell a b
    | .inr (.inr (.inl (a, b))) => .wakeCell a b
    | .inr (.inr (.inr (.inl c))) => .cell c
    | .inr (.inr (.inr (.inr a))) => .clean a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨⟩ | ⟨⟩) | ⟨_, _⟩ | ⟨_, _⟩ | c | a <;> rfl

instance {Q Γ T : Type} [Fintype Q] [Fintype Γ] [Fintype T] : Fintype (NLBANT Q Γ T) :=
  Fintype.ofEquiv _ (NLBANT.equivSum Q Γ T).symm

/-- Predicate characterizing every valid Kuroda Normal Form rule of `nlbaToCSG M`. -/
def isNLBARule {Q Γ T : Type} (M : NLBA Q Γ T) : KurodaRule T (NLBANT Q Γ T) → Prop
  -- Phase 1 (Generation & Wake):
  | .unit .start (.cell c) =>
      c = ⟨c.orig, M.embed c.orig, true, true, some (.onLeft M.start)⟩
  | .bin .start (.genCell _ true) .genMid => True
  | .bin .genMid (.genCell _ false) .genMid => True
  | .unit .genMid (.wakeCell _ true) => True
  | .swap (.genCell a false) (.wakeCell b isR) (.wakeCell a' false) (.cell c) =>
      a' = a ∧ c = ⟨b, M.embed b, false, isR, none⟩
  | .swap (.genCell a true) (.wakeCell b isR) (.cell c1) (.cell c2) =>
      c1 = ⟨a, M.embed a, true, false, some (.onLeft M.start)⟩ ∧
      c2 = ⟨b, M.embed b, false, isR, none⟩
  -- Phase 2 (In-place Simulation):
  | .unit (.cell c) (.cell c') =>
      c'.orig = c.orig ∧ c'.isLeft = c.isLeft ∧ c'.isRight = c.isRight ∧
      ( (c.isLeft = true ∧ ∃ q q' mv, c.head = some (.onLeft q) ∧ (q', mv) ∈ M.deltaLeft q ∧
          c'.work = c.work ∧ c'.head = some (if mv then .onCell q' else .onLeft q')) ∨
        (c.isRight = true ∧ ∃ q q' mv, c.head = some (.onRight q) ∧ (q', mv) ∈ M.deltaRight q ∧
          c'.work = c.work ∧ c'.head = some (if mv then .onCell q' else .onRight q')) ∨
        (∃ q q' y, c.head = some (.onCell q) ∧ (q', y, .stay) ∈ M.deltaCell q c.work ∧
          c'.work = y ∧ c'.head = some (.onCell q')) ∨
        (c.isLeft = true ∧ ∃ q q' y, c.head = some (.onCell q) ∧
          (q', y, .left) ∈ M.deltaCell q c.work ∧ c'.work = y ∧ c'.head = some (.onLeft q')) ∨
        (c.isRight = true ∧ ∃ q q' y, c.head = some (.onCell q) ∧
          (q', y, .right) ∈ M.deltaCell q c.work ∧ c'.work = y ∧ c'.head = some (.onRight q')) )
  | .swap (.cell cL) (.cell cR) (.cell cL') (.cell cR') =>
      cL'.orig = cL.orig ∧ cL'.isLeft = cL.isLeft ∧ cL'.isRight = cL.isRight ∧
      cR'.orig = cR.orig ∧ cR'.isLeft = cR.isLeft ∧ cR'.isRight = cR.isRight ∧
      ( (cL.isRight = false ∧ cR.isLeft = false ∧ cR.head = none ∧
          ∃ q q' y, cL.head = some (.onCell q) ∧ (q', y, .right) ∈ M.deltaCell q cL.work ∧
            cL'.work = y ∧ cL'.head = none ∧ cR'.work = cR.work ∧ cR'.head = some (.onCell q')) ∨
        (cL.isRight = false ∧ cR.isLeft = false ∧ cL.head = none ∧
          ∃ q q' y, cR.head = some (.onCell q) ∧ (q', y, .left) ∈ M.deltaCell q cR.work ∧
            cL'.work = cL.work ∧ cL'.head = some (.onCell q') ∧ cR'.work = y ∧ cR'.head = none) )
  -- Phase 3 (Accept-triggered Cleanup):
  | .unit (.cell c) (.clean a) =>
      a = c.orig ∧ ∃ hl, c.head = some hl ∧ M.accept hl.state = true
  | .swap (.cell c) (.clean b) (.clean a') (.clean b') =>
      a' = c.orig ∧ b' = b
  | .swap (.clean a) (.cell c) (.clean a') (.clean b') =>
      a' = a ∧ b' = c.orig
  | .term (.clean a) a' => a' = a
  | _ => False

/-- Finite equivalence for `KurodaRule T N` so `nlbaToCSG` enumerates all valid rules cleanly. -/
def KurodaRule.equivSum (T N : Type) :
    KurodaRule T N ≃ (N × T) ⊕ (N × N) ⊕ (N × N × N) ⊕ (N × N × N × N) where
  toFun
    | .term A a => .inl (A, a)
    | .unit A B => .inr (.inl (A, B))
    | .bin A B C => .inr (.inr (.inl (A, B, C)))
    | .swap A B C D => .inr (.inr (.inr (A, B, C, D)))
  invFun
    | .inl (A, a) => .term A a
    | .inr (.inl (A, B)) => .unit A B
    | .inr (.inr (.inl (A, B, C))) => .bin A B C
    | .inr (.inr (.inr (A, B, C, D))) => .swap A B C D
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl

instance {T N : Type} [Fintype T] [Fintype N] : Fintype (KurodaRule T N) :=
  Fintype.ofEquiv _ (KurodaRule.equivSum T N).symm

/-- Construct the Kuroda Normal Form grammar `nlbaToCSG M` recognizing `M.lang`. -/
noncomputable def nlbaToCSG {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) : KurodaNFGrammar T (NLBANT Q Γ T) where
  start := .start
  rules := by
    classical
    exact (Finset.univ.filter (isNLBARule M)).toList

/-- Membership characterization for rules of `nlbaToCSG M`. -/
theorem mem_nlbaToCSG_rules {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (r : KurodaRule T (NLBANT Q Γ T)) :
    r ∈ (nlbaToCSG M).rules ↔ isNLBARule M r := by
  classical
  simp [nlbaToCSG]

/-! ### Encoding LBA Configurations as Two-Track Cell Lists -/

/-- Head-location field for cell `i : Fin n` when the LBA is in state `q` at head position `pos`. -/
def encodeHead {Q : Type} (n : ℕ) (q : Q) (pos : Fin (n + 2)) (i : Fin n) : Option (HeadLoc Q) :=
  if pos.val = 0 then
    if i.val = 0 then some (.onLeft q) else none
  else if pos.val = n + 1 then
    if i.val + 1 = n then some (.onRight q) else none
  else if pos.val = i.val + 1 then
    some (.onCell q)
  else none

/-- `encodeHead` when head is on `⊢` and `i = 0`. -/
theorem encodeHead_zero_self {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h0 : pos.val = 0) (hi : i.val = 0) : encodeHead n q pos i = some (.onLeft q) := by
  simp [encodeHead, h0, hi]

/-- `encodeHead` when head is on `⊢` and `i ≠ 0`. -/
theorem encodeHead_zero_ne {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h0 : pos.val = 0) (hi : i.val ≠ 0) : encodeHead n q pos i = none := by
  simp [encodeHead, h0, hi]

/-- `encodeHead` when head is on `⊣` and `i` is the rightmost cell. -/
theorem encodeHead_right_self {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (hR : pos.val = n + 1) (hi : i.val + 1 = n) : encodeHead n q pos i = some (.onRight q) := by
  simp [encodeHead, hR, hi]

/-- `encodeHead` when head is on `⊣` and `i` is not the rightmost cell. -/
theorem encodeHead_right_ne {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (hR : pos.val = n + 1) (hi : i.val + 1 ≠ n) : encodeHead n q pos i = none := by
  simp [encodeHead, hR, hi]

/-- `encodeHead` when head sits directly on interior cell `i`. -/
theorem encodeHead_cell_self {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h : pos.val = i.val + 1) : encodeHead n q pos i = some (.onCell q) := by
  have hne : i.val ≠ n := Nat.ne_of_lt i.isLt
  simp [encodeHead, h, hne]

/-- `encodeHead` when head is on an interior cell distinct from `i`. -/
theorem encodeHead_cell_ne {Q : Type} {n : ℕ} {q : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h0 : pos.val ≠ 0) (hR : pos.val ≠ n + 1) (hne : pos.val ≠ i.val + 1) :
    encodeHead n q pos i = none := by
  simp [encodeHead, h0, hR, hne]

/-- Inversion for `encodeHead = some (.onLeft q₀)`. -/
theorem encodeHead_eq_onLeft {Q : Type} {n : ℕ} {q q₀ : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h : encodeHead n q pos i = some (.onLeft q₀)) :
    pos.val = 0 ∧ i.val = 0 ∧ q₀ = q := by
  unfold encodeHead at h
  by_cases h0 : pos.val = 0
  · simp only [h0, ↓reduceIte] at h
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h; exact ⟨h0, hi, rfl⟩
    · simp only [hi, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hR : pos.val = n + 1
    · simp only [hR, ↓reduceIte] at h
      by_cases hi : i.val + 1 = n
      · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h
      · simp only [hi, ↓reduceIte] at h; cases h
    · simp only [hR, ↓reduceIte] at h
      by_cases hc : pos.val = i.val + 1
      · simp only [hc, ↓reduceIte] at h; cases Option.some.inj h
      · simp only [hc, ↓reduceIte] at h; cases h

/-- Inversion for `encodeHead = some (.onRight q₀)`. -/
theorem encodeHead_eq_onRight {Q : Type} {n : ℕ} {q q₀ : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h : encodeHead n q pos i = some (.onRight q₀)) :
    pos.val = n + 1 ∧ i.val + 1 = n ∧ q₀ = q := by
  unfold encodeHead at h
  by_cases h0 : pos.val = 0
  · simp only [h0, ↓reduceIte] at h
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h
    · simp only [hi, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hR : pos.val = n + 1
    · simp only [hR, ↓reduceIte] at h
      by_cases hi : i.val + 1 = n
      · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h; exact ⟨hR, hi, rfl⟩
      · simp only [hi, ↓reduceIte] at h; cases h
    · simp only [hR, ↓reduceIte] at h
      by_cases hc : pos.val = i.val + 1
      · simp only [hc, ↓reduceIte] at h; cases Option.some.inj h
      · simp only [hc, ↓reduceIte] at h; cases h

/-- Inversion for `encodeHead = some (.onCell q₀)`. -/
theorem encodeHead_eq_onCell {Q : Type} {n : ℕ} {q q₀ : Q} {pos : Fin (n + 2)} {i : Fin n}
    (h : encodeHead n q pos i = some (.onCell q₀)) :
    pos.val = i.val + 1 ∧ q₀ = q := by
  unfold encodeHead at h
  by_cases h0 : pos.val = 0
  · simp only [h0, ↓reduceIte] at h
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h
    · simp only [hi, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hR : pos.val = n + 1
    · simp only [hR, ↓reduceIte] at h
      by_cases hi : i.val + 1 = n
      · simp only [hi, ↓reduceIte] at h; cases Option.some.inj h
      · simp only [hi, ↓reduceIte] at h; cases h
    · simp only [hR, ↓reduceIte] at h
      by_cases hc : pos.val = i.val + 1
      · simp only [hc, ↓reduceIte] at h; cases Option.some.inj h; exact ⟨hc, rfl⟩
      · simp only [hc, ↓reduceIte] at h; cases h

/-- Encode an `LBAConfig Q Γ w.length` (for `w ≠ []`) as a list of `w.length` two-track cells. -/
def encodeConfig {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length) :
    List (TrackCell Q Γ T) :=
  List.ofFn fun i : Fin w.length =>
    ⟨w[i.val], c.tape i, decide (i.val = 0), decide (i.val + 1 = w.length),
      encodeHead w.length c.state c.head i⟩

/-- Sentential form corresponding to an encoded LBA configuration. -/
def encodeSentential {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length) :
    List (GSym T (NLBANT Q Γ T)) :=
  (encodeConfig w c).map (fun tc => .nonterminal (.cell tc))

/-- The top-track symbols of `encodeConfig w c` recover `w`. -/
theorem map_orig_encodeConfig {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length) :
    (encodeConfig w c).map TrackCell.orig = w := by
  apply List.ext_getElem
  · simp [encodeConfig]
  · intro i hi _; simp [encodeConfig]

/-- Length of `encodeConfig w c` equals `w.length`. -/
@[simp] theorem length_encodeConfig {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length) :
    (encodeConfig w c).length = w.length := by
  simp [encodeConfig]

/-- Element at index `i` of `encodeConfig w c`. -/
theorem getElem_encodeConfig {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length)
    (i : Fin w.length) :
    (encodeConfig w c)[i.val]'(by simp) =
      ⟨w[i.val], c.tape i, decide (i.val = 0), decide (i.val + 1 = w.length),
        encodeHead w.length c.state c.head i⟩ := by
  simp [encodeConfig]

/-- Element at natural index `i < w.length` of `encodeConfig w c`. -/
theorem getElem_encodeConfig_nat {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length)
    (i : ℕ) (hi : i < w.length) :
    (encodeConfig w c)[i]'(by simp [hi]) =
      ⟨w[i], c.tape ⟨i, hi⟩, decide (i = 0), decide (i + 1 = w.length),
        encodeHead w.length c.state c.head ⟨i, hi⟩⟩ := by
  simp [encodeConfig]

/-- Extract the top-track terminal symbol carried by any Phase-2/Phase-3 symbol (`cell`, `clean`,
or `terminal`), returning `none` on Phase-1 generator symbols (`start`, `genMid`, `genCell`,
`wakeCell`). -/
def symOrig? {Q Γ T : Type} : GSym T (NLBANT Q Γ T) → Option T
  | .terminal a => some a
  | .nonterminal (.clean a) => some a
  | .nonterminal (.cell c) => some c.orig
  | _ => none

/-- A sentential form `s` consists strictly of Phase-2/Phase-3 symbols whose top track is `w`. -/
def HasTopTrack {Q Γ T : Type} (s : List (GSym T (NLBANT Q Γ T))) (w : List T) : Prop :=
  s.map symOrig? = w.map some

/-- Every `encodeSentential w c` has top track `w`. -/
theorem hasTopTrack_encodeSentential {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length) :
    HasTopTrack (encodeSentential w c) w := by
  unfold HasTopTrack encodeSentential
  rw [List.map_map]
  have : (symOrig? ∘ fun tc : TrackCell Q Γ T => GSym.nonterminal (NLBANT.cell tc)) =
      (some ∘ TrackCell.orig) := by funext tc; rfl
  rw [this, ← List.map_map, map_orig_encodeConfig]

/-- Phase invariant for `nlbaToCSG M`: every sentential form reachable from `[.nonterminal .start]`
lies in one of five disjoint structural phases. -/
inductive NLBAPhase {Q Γ T : Type} (M : NLBA Q Γ T) :
    List (GSym T (NLBANT Q Γ T)) → Prop where
  -- Initial `[start]`.
  | start : NLBAPhase M [.nonterminal .start]
  -- Growing prefix of `genCell`s (first `true`, rest `false`) followed by `[genMid]`.
  | grow (a : T) (mid : List T) :
      NLBAPhase M ([.nonterminal (.genCell a true)] ++
        mid.map (fun b => .nonterminal (.genCell b false)) ++ [.nonterminal .genMid])
  -- Leftward wake signal sweeping across `genCell`s into initialized unheaded `cell`s.
  | wake (a : T) (leftMid : List T) (b : T) (rightTail : List T) :
      NLBAPhase M ([.nonterminal (.genCell a true)] ++
        leftMid.map (fun x => .nonterminal (.genCell x false)) ++
        [.nonterminal (.wakeCell b (decide (rightTail = [])))] ++
        (List.ofFn fun i : Fin rightTail.length =>
          .nonterminal (.cell ⟨rightTail[i.val], M.embed rightTail[i.val], false,
            decide (i.val + 1 = rightTail.length), none⟩)))
  -- Active simulation encoding a reachable LBA configuration `c` on nonempty `w`.
  | sim (w : List T) (hw : w ≠ []) (c : LBAConfig Q Γ w.length)
      (hreach : M.Reaches w.length (M.initConfig w) c) :
      NLBAPhase M (encodeSentential w c)
  -- Post-acceptance cleanup: `w ≠ []`, `M.accepts w`, and every symbol carries top track `w`.
  | accepted (w : List T) (hw : w ≠ []) (hacc : M.accepts w)
      (s : List (GSym T (NLBANT Q Γ T))) (htop : HasTopTrack s w) :
      NLBAPhase M s

/-- Every Phase-2/Phase-3 rule of `nlbaToCSG M` (those whose LHS contains only `cell`/`clean`)
preserves `symOrig?` on its LHS and RHS! -/
theorem nlbaRule_preserves_symOrig {Q Γ T : Type} (M : NLBA Q Γ T)
    {r : KurodaRule T (NLBANT Q Γ T)} (hr : isNLBARule M r)
    (hclosed : ∀ s ∈ r.toPSRule.lhs, (symOrig? s).isSome) :
    r.toPSRule.lhs.map symOrig? = r.toPSRule.rhs.map symOrig? := by
  cases r with
  | term A a =>
    cases A <;> simp [isNLBARule, KurodaRule.toPSRule, symOrig?] at hr hclosed ⊢
    exact hr.symm
  | unit A B =>
    cases A <;> cases B <;> simp [isNLBARule, KurodaRule.toPSRule, symOrig?] at hr hclosed ⊢
    · exact hr.1.symm
    · exact hr.1.symm
  | bin A B C =>
    cases A <;> cases B <;> cases C <;> simp [isNLBARule, KurodaRule.toPSRule, symOrig?] at hr hclosed
  | swap A B C D =>
    cases A <;> cases B <;> cases C <;> cases D <;>
      simp [isNLBARule, KurodaRule.toPSRule, symOrig?] at hr hclosed ⊢
    · exact ⟨hr.1.symm, hr.2.2.2.1.symm⟩
    · exact ⟨hr.1.symm, hr.2.symm⟩
    · exact ⟨hr.1.symm, hr.2.symm⟩

/-- Helper: if `l = p ++ a ++ q` and `l` consists strictly of `cell` symbols with `encodeSentential`,
recovering the exact index `p.length` in `w`. -/
theorem encodeSentential_getElem {Q Γ T : Type} (w : List T) (c : LBAConfig Q Γ w.length)
    (k : ℕ) (hk : k < w.length) :
    (encodeSentential w c)[k]'(by simp [encodeSentential, hk]) =
      .nonterminal (.cell ((encodeConfig w c)[k]'(by simp [hk]))) := by
  simp [encodeSentential]

/-- Helper: replacing one entry of `encodeConfig w c` at index `i` matches updating `c`
when `c'` agrees with `c` on all other cells. -/
theorem encodeSentential_eq_of_getElem {Q Γ T : Type} (w : List T)
    (c' : LBAConfig Q Γ w.length) (s : List (GSym T (NLBANT Q Γ T)))
    (hlen : s.length = w.length)
    (hget : ∀ i : Fin w.length, s[i.val]'(by omega) =
      (encodeSentential w c')[i.val]'(by simp [encodeSentential])) :
    s = encodeSentential w c' := by
  apply List.ext_getElem
  · simp [encodeSentential, hlen]
  · intro i hi _
    exact hget ⟨i, by omega⟩

/-- Every single derivation step of `nlbaToCSG M` preserves `NLBAPhase M`. -/
theorem nlbaPhase_step {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T)
    {u v : List (GSym T (NLBANT Q Γ T))}
    (hph : NLBAPhase M u) (hstep : (nlbaToCSG M).toPSGrammar.DerivesStep u v) :
    NLBAPhase M v := by
  rcases hstep with ⟨pr, hpr, p, q, heq, rfl⟩
  rcases List.mem_map.mp hpr with ⟨kr, hkr, rfl⟩
  rw [mem_nlbaToCSG_rules] at hkr
  cases hph with
  | start =>
    -- `[.nonterminal .start] = p ++ kr.toPSRule.lhs ++ q`
    have hlen := congrArg List.length heq
    cases kr with
    | term A a =>
      have hmem : GSym.nonterminal (T := T) A ∈ ([GSym.nonterminal (NLBANT.start (Q := Q) (Γ := Γ) (T := T))]) := by
        rw [heq]; simp [KurodaRule.toPSRule]
      simp only [List.mem_singleton, GSym.nonterminal.injEq] at hmem
      subst hmem; simp [isNLBARule] at hkr
    | unit A B =>
      simp only [KurodaRule.toPSRule, List.length_append, List.length_singleton] at hlen
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      simp only [KurodaRule.toPSRule, List.nil_append, List.append_nil, List.cons.injEq,
        GSym.nonterminal.injEq, and_true] at heq
      subst heq
      cases B with
      | cell c =>
        simp only [isNLBARule] at hkr
        have hinit : [.nonterminal (.cell c)] = encodeSentential [c.orig] (M.initConfig [c.orig]) := by
          simp only [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig, List.ofFn_succ,
            List.ofFn_zero, List.map_cons, List.map_nil, List.cons.injEq, GSym.nonterminal.injEq,
            NLBANT.cell.injEq, Fin.val_zero, ↓reduceIte, and_true]
          simpa using hkr
        simp only [KurodaRule.toPSRule, List.nil_append, List.append_nil]
        rw [hinit]
        exact .sim [c.orig] (by simp) (M.initConfig [c.orig]) .refl
      | _ => simp [isNLBARule] at hkr
    | bin A B C =>
      simp only [KurodaRule.toPSRule, List.length_append, List.length_singleton] at hlen
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      simp only [KurodaRule.toPSRule, List.nil_append, List.append_nil, List.cons.injEq,
        GSym.nonterminal.injEq, and_true] at heq
      subst heq
      cases B with
      | genCell a isL =>
        cases isL with
        | false => simp [isNLBARule] at hkr
        | true =>
          cases C with
          | genMid =>
            simpa [KurodaRule.toPSRule] using (NLBAPhase.grow (M := M) a [])
          | _ => simp [isNLBARule] at hkr
      | _ => simp [isNLBARule] at hkr
    | swap A B C D =>
      simp only [KurodaRule.toPSRule, List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  | grow a mid =>
    -- Only `genMid` rules can match `[genCell a true] ++ mid.map (genCell · false) ++ [genMid]`!
    have hno_cell : ∀ s ∈ ([.nonterminal (.genCell a true)] ++
        mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) ++
        [.nonterminal .genMid] : List (GSym T (NLBANT Q Γ T))),
        (∀ c, s ≠ .nonterminal (.cell c)) ∧ (∀ x, s ≠ .nonterminal (.clean x)) ∧
        (∀ x b, s ≠ .nonterminal (.wakeCell x b)) ∧ s ≠ .nonterminal .start := by
      intro s hs
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hs
      rcases hs with ((rfl | ⟨b, _, rfl⟩) | rfl) <;> simp
    have hmem_lhs : ∀ s ∈ kr.toPSRule.lhs, s ∈ ([.nonterminal (.genCell a true)] ++
        mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) ++
        [.nonterminal .genMid] : List (GSym T (NLBANT Q Γ T))) := by
      intro s hs; rw [heq]; simp [hs]
    -- `genMid` occurs strictly at the last position!
    have hgenMid_last : ∀ p' q',
        ([.nonterminal (.genCell a true)] ++
          mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) ++
          [.nonterminal .genMid] : List (GSym T (NLBANT Q Γ T))) =
        p' ++ [.nonterminal .genMid] ++ q' →
        p' = [.nonterminal (.genCell a true)] ++
          mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) ∧ q' = [] := by
      intro p' q' h
      have hq'nil : q' = [] := by
        by_contra hne
        have hlen_lt : p'.length < ([.nonterminal (.genCell a true)] ++
            mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) :
            List (GSym T (NLBANT Q Γ T))).length := by
          have := congrArg List.length h
          have hpos : 0 < q'.length := List.length_pos_of_ne_nil hne
          simp only [List.length_append, List.length_singleton, List.length_map] at this ⊢
          omega
        have hget1 : (p' ++ [.nonterminal .genMid] ++ q')[p'.length]'(by simp) =
            .nonterminal .genMid := by simp
        have hget2 : (([.nonterminal (.genCell a true)] ++
            mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false))) ++
            [.nonterminal .genMid])[p'.length]'(by rw [List.length_append]; omega) =
            ([.nonterminal (.genCell a true)] ++
              mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)))[p'.length]'hlen_lt := by
          rw [List.getElem_append_left hlen_lt]
        have hmem_pre : (GSym.nonterminal (T := T) (NLBANT.genMid (Q := Q) (Γ := Γ))) ∈
            [.nonterminal (.genCell a true)] ++
              mid.map (fun b => GSym.nonterminal (NLBANT.genCell b false)) := by
          have h0 := congrArg (fun l => l[p'.length]?) h
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by simp)] at h0
          rw [hget1, hget2] at h0
          have h0' := Option.some.inj h0
          rw [← h0']; exact List.getElem_mem hlen_lt
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at hmem_pre
        rcases hmem_pre with h1 | ⟨_, _, h2⟩
        · simp at h1
        · simp at h2
      subst hq'nil
      simp only [List.append_nil] at h
      exact ⟨(List.append_inj_left' h rfl).symm, rfl⟩
    cases kr with
    | term A _ =>
      cases A with
      | clean x => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.1 x)
      | _ => simp [isNLBARule] at hkr
    | unit A B =>
      cases A with
      | start => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.2)
      | genMid =>
        cases B with
        | wakeCell b isR =>
          cases isR with
          | false => simp [isNLBARule] at hkr
          | true =>
            obtain ⟨rfl, rfl⟩ := hgenMid_last p q (by simpa [KurodaRule.toPSRule] using heq)
            simpa [KurodaRule.toPSRule, List.append_assoc] using (NLBAPhase.wake (M := M) a mid b [])
        | _ => simp [isNLBARule] at hkr
      | cell c => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).1 c)
      | _ => simp [isNLBARule] at hkr
    | bin A B C =>
      cases A with
      | start => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.2)
      | genMid =>
        cases B with
        | genCell b isL =>
          cases isL with
          | true => simp [isNLBARule] at hkr
          | false =>
            cases C with
            | genMid =>
              obtain ⟨rfl, rfl⟩ := hgenMid_last p q (by simpa [KurodaRule.toPSRule] using heq)
              have hrew := NLBAPhase.grow (M := M) a (mid ++ [b])
              simpa [KurodaRule.toPSRule, List.map_append, List.append_assoc] using hrew
            | _ => simp [isNLBARule] at hkr
        | _ => simp [isNLBARule] at hkr
      | _ => simp [isNLBARule] at hkr
    | swap A B C D =>
      cases A with
      | genCell _ _ =>
        cases B with
        | wakeCell x isR =>
          exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.1 x isR)
        | _ => simp [isNLBARule] at hkr
      | cell c => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).1 c)
      | clean x => exact absurd rfl ((hno_cell _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.1 x)
      | _ => simp [isNLBARule] at hkr
  | wake a leftMid b rightTail =>
    -- Every cell in `rightTail` has `head = none`, and there is no `start`/`genMid`/`clean`,
    -- so ONLY `swap (genCell _ _) (wakeCell _ _) _ _` can fire at the unique `wakeCell`!
    let rightCells : List (GSym T (NLBANT Q Γ T)) :=
      List.ofFn fun i : Fin rightTail.length =>
        .nonterminal (.cell ⟨rightTail[i.val], M.embed rightTail[i.val], false,
          decide (i.val + 1 = rightTail.length), none⟩)
    let leftGen : List (GSym T (NLBANT Q Γ T)) :=
      [.nonterminal (.genCell a true)] ++ leftMid.map (fun x => .nonterminal (.genCell x false))
    have hno_head_or_clean : ∀ s ∈ (leftGen ++ [.nonterminal (.wakeCell b (decide (rightTail = [])))] ++
        rightCells : List (GSym T (NLBANT Q Γ T))),
        (∀ c, s = .nonterminal (.cell c) → c.head = none) ∧
        (∀ x, s ≠ .nonterminal (.clean x)) ∧
        s ≠ .nonterminal .start ∧ s ≠ .nonterminal .genMid := by
      intro s hs
      simp only [leftGen, rightCells, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_ofFn] at hs
      rcases hs with (((rfl | ⟨_, _, rfl⟩) | rfl) | ⟨i, rfl⟩) <;> simp
    have hmem_lhs : ∀ s ∈ kr.toPSRule.lhs, s ∈ leftGen ++
        [.nonterminal (.wakeCell b (decide (rightTail = [])))] ++ rightCells := by
      intro s hs; rw [heq]; simp [hs]
    cases kr with
    | term A _ =>
      cases A with
      | clean x => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.1 x)
      | _ => simp [isNLBARule] at hkr
    | unit A B =>
      cases A with
      | start => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.1)
      | genMid => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.2)
      | cell c =>
        have hc_none := (hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).1 c rfl
        cases B <;> simp [isNLBARule, hc_none] at hkr
      | _ => simp [isNLBARule] at hkr
    | bin A B C =>
      cases A with
      | start => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.1)
      | genMid => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.2.2)
      | _ => simp [isNLBARule] at hkr
    | swap A B C D =>
      cases A with
      | clean x => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.1 x)
      | cell cL =>
        cases B with
        | clean x => exact absurd rfl ((hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).2.1 x)
        | cell cR =>
          have hL := (hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).1 cL rfl
          have hR := (hno_head_or_clean _ (hmem_lhs _ (by simp [KurodaRule.toPSRule]))).1 cR rfl
          cases C <;> cases D <;> simp [isNLBARule, hL, hR] at hkr
        | _ => simp [isNLBARule] at hkr
      | genCell x isL =>
        cases B with
        | wakeCell y isR =>
          -- The unique `wakeCell` sits at index `leftGen.length`, so `p.length + 1 = leftGen.length`!
          have hno_wake_L : ∀ s ∈ leftGen, ∀ z r, s ≠ .nonterminal (.wakeCell z r) := by
            intro s hs z r
            simp only [leftGen, List.mem_append, List.mem_singleton, List.mem_map] at hs
            rcases hs with rfl | ⟨_, _, rfl⟩ <;> simp
          have hno_wake_R : ∀ s ∈ rightCells, ∀ z r, s ≠ .nonterminal (.wakeCell z r) := by
            intro s hs z r
            simp only [rightCells, List.mem_ofFn] at hs
            rcases hs with ⟨_, rfl⟩; simp
          have hpos : p.length + 1 = leftGen.length := by
            have heq' : leftGen ++
                [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++ rightCells =
                p ++ [GSym.nonterminal (NLBANT.genCell x isL),
                  GSym.nonterminal (NLBANT.wakeCell y isR)] ++ q := by
              simpa [leftGen, rightCells, KurodaRule.toPSRule] using heq
            have hidx : p.length + 1 < (leftGen ++
                [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++
                rightCells).length := by
              rw [heq']; simp
            have hget : (leftGen ++ [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++
                rightCells)[p.length + 1]'hidx = .nonterminal (.wakeCell y isR) := by
              simp [heq']
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt] at hget
              exact hno_wake_L _ (List.getElem_mem hlt) y isR hget
            · have hge : (leftGen ++
                  [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))]).length ≤
                  p.length + 1 := by simp; omega
              rw [List.getElem_append_right hge] at hget
              exact hno_wake_R _ (List.getElem_mem _) y isR hget
          have hq_eq : q = rightCells := by
            have heq' : leftGen ++
                [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++ rightCells =
                p ++ [GSym.nonterminal (NLBANT.genCell x isL),
                  GSym.nonterminal (NLBANT.wakeCell y isR)] ++ q := by
              simpa [leftGen, rightCells, KurodaRule.toPSRule] using heq
            have hdrop := congrArg (List.drop (leftGen.length + 1)) heq'
            have hL1 : (leftGen ++
                [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))]).length =
                leftGen.length + 1 := by simp
            rw [List.drop_left' hL1] at hdrop
            have hR1 : (p ++ [GSym.nonterminal (NLBANT.genCell x isL),
                GSym.nonterminal (NLBANT.wakeCell y isR)]).length = leftGen.length + 1 := by
              simp; omega
            rw [List.drop_left' hR1] at hdrop
            exact hdrop.symm
          have hy_eq : y = b ∧ isR = decide (rightTail = []) := by
            have hget := congrArg (fun l => l[leftGen.length]?) heq
            have h1 : (leftGen ++ [GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++
                rightCells)[leftGen.length]? =
                some (GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))) := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have h2 : (p ++ [GSym.nonterminal (NLBANT.genCell x isL),
                GSym.nonterminal (NLBANT.wakeCell y isR)] ++
                q)[leftGen.length]? = some (GSym.nonterminal (NLBANT.wakeCell y isR)) := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)]
              have hsub : leftGen.length - p.length = 1 := by omega
              simp [hsub]
            simp only [KurodaRule.toPSRule] at hget
            rw [h1, h2] at hget
            simp only [Option.some.injEq, GSym.nonterminal.injEq, NLBANT.wakeCell.injEq] at hget
            exact ⟨hget.1.symm, hget.2.symm⟩
          rcases hy_eq with ⟨hy_eq, hisR_eq⟩
          subst y; subst isR
          have hleft_eq : leftGen = p ++ [GSym.nonterminal (NLBANT.genCell x isL)] := by
            have htake := congrArg (List.take leftGen.length) heq
            rw [List.append_assoc, List.take_left] at htake
            have h2 : (p ++ [GSym.nonterminal (NLBANT.genCell x isL),
                GSym.nonterminal (NLBANT.wakeCell b (decide (rightTail = [])))] ++
                q).take leftGen.length =
                p ++ [GSym.nonterminal (NLBANT.genCell x isL)] := by
              rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
              have hsub : leftGen.length - p.length = 1 := by omega
              rw [hsub]; rfl
            simp only [KurodaRule.toPSRule] at htake
            rw [h2] at htake
            exact htake
          cases isL with
          | false =>
            cases C with
            | wakeCell a' isL' =>
              cases isL' with
              | true => simp [isNLBARule] at hkr
              | false =>
                cases D with
                | cell c =>
                  simp only [isNLBARule] at hkr
                  rcases hkr with ⟨ha', hc⟩
                  subst a'; subst c
                  -- `leftMid` must be nonempty and end with `x`!
                  have hmid_ne : leftMid ≠ [] := by
                    intro hnil
                    subst hnil
                    have hlast := congrArg List.getLast? hleft_eq
                    simp [leftGen] at hlast
                  have hmid_split : leftMid = leftMid.dropLast ++ [leftMid.getLast hmid_ne] :=
                    (List.dropLast_append_getLast hmid_ne).symm
                  have hleft_split : p = [.nonterminal (.genCell a true)] ++
                      leftMid.dropLast.map (fun z => .nonterminal (.genCell z false)) ∧
                      x = leftMid.getLast hmid_ne := by
                    have htmp : ([.nonterminal (.genCell a true)] ++
                        leftMid.dropLast.map (fun z => GSym.nonterminal (NLBANT.genCell z false))) ++
                        [.nonterminal (.genCell (leftMid.getLast hmid_ne) false)] =
                        p ++ [.nonterminal (.genCell x false)] := by
                      have := hleft_eq
                      simp only [leftGen] at this
                      rw [hmid_split, List.map_append, List.map_singleton] at this
                      simpa [List.append_assoc] using this
                    exact ⟨(List.append_inj_left' htmp (by simp)).symm,
                      by simpa using (List.append_inj_right' htmp (by simp)).symm⟩
                  rcases hleft_split with ⟨hp_eq, hx_eq⟩
                  subst p; subst x; subst q
                  have hgoal := NLBAPhase.wake (M := M) a leftMid.dropLast
                    (leftMid.getLast hmid_ne) (b :: rightTail)
                  have hrhs_eq :
                      ([.nonterminal (.genCell a true)] ++
                        leftMid.dropLast.map (fun z => GSym.nonterminal (NLBANT.genCell z false))) ++
                        [.nonterminal (.wakeCell (leftMid.getLast hmid_ne) false),
                          .nonterminal (.cell ⟨b, M.embed b, false, decide (rightTail = []), none⟩)] ++
                        rightCells =
                      [.nonterminal (.genCell a true)] ++
                        leftMid.dropLast.map (fun z => GSym.nonterminal (NLBANT.genCell z false)) ++
                        [.nonterminal (.wakeCell (leftMid.getLast hmid_ne) (decide (b :: rightTail = [])))] ++
                        (List.ofFn fun i : Fin (b :: rightTail).length =>
                          .nonterminal (.cell ⟨(b :: rightTail)[i.val],
                            M.embed (b :: rightTail)[i.val], false,
                            decide (i.val + 1 = (b :: rightTail).length), none⟩)) := by
                    simp only [List.append_assoc, List.cons_append, List.nil_append,
                      List.cons_ne_nil, decide_false]
                    congr 2; congr 2
                    rw [List.ofFn_succ]
                    simp only [Fin.val_zero, List.getElem_cons_zero, List.length_cons,
                      Nat.add_right_cancel_iff, List.cons.injEq]
                    refine ⟨?_, ?_⟩
                    · have hnil_iff : (0 = rightTail.length) ↔ (rightTail = []) := by
                        constructor
                        · intro h0; exact List.eq_nil_of_length_eq_zero h0.symm
                        · intro h0; simp [h0]
                      simp [hnil_iff]
                    · simp [rightCells]
                  simp only [KurodaRule.toPSRule]
                  rw [hrhs_eq]
                  exact hgoal
                | _ => simp [isNLBARule] at hkr
            | _ => simp [isNLBARule] at hkr
          | true =>
            cases C with
            | cell c1 =>
              cases D with
              | cell c2 =>
                simp only [isNLBARule] at hkr
                rcases hkr with ⟨hc1, hc2⟩
                subst c1; subst c2
                -- `p = []` and `leftMid = []` and `x = a`!
                have hmid_nil : leftMid = [] := by
                  by_contra hne
                  have hlast := congrArg List.getLast? hleft_eq
                  have hLlast : leftGen.getLast? =
                      some (.nonterminal (.genCell (leftMid.getLast hne) false)) := by
                    simp only [leftGen]
                    rw [List.getLast?_append_of_ne_nil _ (by simp [hne])]
                    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]
                    rfl
                  rw [hLlast] at hlast
                  simp at hlast
                subst leftMid
                have hpx : p = [] ∧ x = a := by
                  simp only [leftGen, List.map_nil, List.append_nil] at hleft_eq
                  cases p with
                  | nil => simpa using hleft_eq.symm
                  | cons hd tl =>
                    have := congrArg List.length hleft_eq
                    simp at this
                rcases hpx with ⟨hp_eq, hx_eq⟩
                subst p; subst x; subst q
                let w := a :: b :: rightTail
                have hw_eq : ([GSym.nonterminal (NLBANT.cell ⟨a, M.embed a, true, false, some (.onLeft M.start)⟩),
                    GSym.nonterminal (NLBANT.cell ⟨b, M.embed b, false, decide (rightTail = []), none⟩)] ++
                    rightCells) = encodeSentential w (M.initConfig w) := by
                  refine encodeSentential_eq_of_getElem w (M.initConfig w) _ ?_ ?_
                  · simp [w, rightCells]
                  · intro i
                    rcases i with ⟨idx, hidx⟩
                    cases idx with
                    | zero =>
                      simp [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig, w]
                    | succ k =>
                      cases k with
                      | zero =>
                        simp [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig, w,
                          eq_comm, List.length_eq_zero_iff]
                      | succ m =>
                        simp [rightCells, encodeSentential, encodeConfig, encodeHead,
                          NLBA.initConfig, w]
                simp only [KurodaRule.toPSRule, List.nil_append]
                rw [hw_eq]
                exact .sim w (by simp [w]) (M.initConfig w) .refl
              | _ => simp [isNLBARule] at hkr
            | _ => simp [isNLBARule] at hkr
        | _ => simp [isNLBARule] at hkr
      | _ => simp [isNLBARule] at hkr
  | sim w hw c hreach =>
    -- Every symbol in `encodeSentential w c` is `.nonterminal (.cell _)`,
    -- so only Phase-2 simulation rules (`unit cell cell`, `swap cell cell cell cell`)
    -- or the Phase-3 accept trigger (`unit cell clean`) can match!
    have honly_cell : ∀ s ∈ encodeSentential w c, ∃ tc, s = .nonterminal (.cell tc) := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨tc, _, rfl⟩
      exact ⟨tc, rfl⟩
    have hmem_lhs : ∀ s ∈ kr.toPSRule.lhs, ∃ tc, s = .nonterminal (.cell tc) :=
      fun s hs => honly_cell s (by rw [heq]; simp [hs])
    cases kr with
    | term A a =>
      cases A with
      | clean x =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.clean x)) (by simp [KurodaRule.toPSRule])
        cases h
      | _ => simp [isNLBARule] at hkr
    | bin A B C =>
      cases A <;> simp [isNLBARule] at hkr
      · obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .start) (by simp [KurodaRule.toPSRule]); cases h
      · obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .genMid) (by simp [KurodaRule.toPSRule]); cases h
    | unit A B =>
      cases A with
      | cell tc =>
        -- Cell `tc` sits at index `i = p.length < w.length`!
        have hi_lt : p.length < w.length := by
          have := congrArg List.length heq
          simp only [encodeSentential, List.length_map, length_encodeConfig, KurodaRule.toPSRule,
            List.length_append, List.length_singleton] at this
          omega
        let idx : Fin w.length := ⟨p.length, hi_lt⟩
        have htc_eq : tc = (encodeConfig w c)[idx.val]'(by simp) := by
          have hget := congrArg (fun l => l[p.length]?) heq
          have h1 : (encodeSentential w c)[p.length]? =
              some (.nonterminal (.cell ((encodeConfig w c)[idx.val]'(by simp)))) := by
            rw [List.getElem?_eq_getElem (by simp [encodeSentential, hi_lt])]
            simp [encodeSentential, idx]
          have h2 : (p ++ [.nonterminal (.cell tc)] ++ q)[p.length]? =
              some (.nonterminal (.cell tc)) := by
            rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
          simp only [KurodaRule.toPSRule] at hget
          rw [h1, h2] at hget
          simpa using hget.symm
        cases B with
        | clean a =>
          simp only [isNLBARule] at hkr
          rcases hkr with ⟨rfl, hl, hhead, hacc_hl⟩
          -- From `tc.head = some hl`, we deduce `hl.state = c.state`!
          have hst_eq : hl.state = c.state := by
            rw [htc_eq, getElem_encodeConfig] at hhead
            dsimp only at hhead
            cases hl with
            | onLeft q0 => exact (encodeHead_eq_onLeft hhead).2.2
            | onCell q0 => exact (encodeHead_eq_onCell hhead).2
            | onRight q0 => exact (encodeHead_eq_onRight hhead).2.2
          have hM_acc : M.accepts w := ⟨c, hreach, by rw [← hst_eq]; exact hacc_hl⟩
          refine .accepted w hw hM_acc (p ++ [.nonterminal (.clean tc.orig)] ++ q) ?_
          have htop0 := hasTopTrack_encodeSentential w c
          unfold HasTopTrack at htop0 ⊢
          rw [heq] at htop0
          simpa [KurodaRule.toPSRule, symOrig?] using htop0
        | cell tc' =>
          simp only [isNLBARule] at hkr
          rcases hkr with ⟨horig, hisL, hisR, hcases⟩
          -- Analyze the 5 single-cell LBA transitions!
          have hhead_cases := htc_eq
          rw [getElem_encodeConfig] at hhead_cases
          -- Helper: show `p ++ [.nonterminal (.cell tc')] ++ q = encodeSentential w c'`
          have mk_sim : ∀ (c' : LBAConfig Q Γ w.length),
              M.Step w.length c c' →
              (encodeConfig w c')[idx.val]'(by simp) = tc' →
              (∀ j : Fin w.length, j ≠ idx →
                (encodeConfig w c')[j.val]'(by simp) = (encodeConfig w c)[j.val]'(by simp)) →
              NLBAPhase M (p ++ [.nonterminal (.cell tc')] ++ q) := by
            intro c' hst hAt hOther
            have heq_s : p ++ [.nonterminal (.cell tc')] ++ q = encodeSentential w c' := by
              refine encodeSentential_eq_of_getElem w c' _ ?_ ?_
              · have := congrArg List.length heq
                simp only [encodeSentential, List.length_map, length_encodeConfig,
                  KurodaRule.toPSRule, List.length_append, List.length_singleton] at this ⊢
                omega
              · intro j
                by_cases hj : j = idx
                · subst hj
                  have h1 : (p ++ [.nonterminal (.cell tc')] ++ q)[idx.val]'(by
                      simp only [List.length_append, List.length_singleton, idx]; omega) =
                      .nonterminal (.cell tc') := by
                    rw [List.getElem_append_left (by simp [idx]),
                      List.getElem_append_right (by simp [idx])]
                    simp [idx]
                  rw [h1, encodeSentential_getElem w c' idx.val idx.isLt, hAt]
                · have hne_v : j.val ≠ p.length := fun h => hj (Fin.ext h)
                  have h1 : (p ++ [.nonterminal (.cell tc')] ++ q)[j.val]'(by
                      have := congrArg List.length heq
                      simp only [encodeSentential, List.length_map, length_encodeConfig,
                        KurodaRule.toPSRule, List.length_append, List.length_singleton] at this ⊢
                      omega) = (p ++ [.nonterminal (.cell tc)] ++ q)[j.val]'(by
                      have := congrArg List.length heq
                      simp only [encodeSentential, List.length_map, length_encodeConfig,
                        KurodaRule.toPSRule, List.length_append, List.length_singleton] at this ⊢
                      omega) := by
                    rcases Nat.lt_or_gt_of_ne hne_v with hlt | hgt
                    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
                        List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                    · rw [List.getElem_append_right (by simp; omega),
                        List.getElem_append_right (by simp; omega)]
                      simp
                  rw [h1]
                  have h2 : (p ++ [.nonterminal (.cell tc)] ++ q)[j.val]'(by
                      have h' : p ++ [.nonterminal (.cell tc)] ++ q = encodeSentential w c := by
                        simpa [KurodaRule.toPSRule] using heq.symm
                      rw [h']; simp [encodeSentential]) =
                      (encodeSentential w c)[j.val]'(by simp [encodeSentential]) := by
                    have h' : p ++ [.nonterminal (.cell tc)] ++ q = encodeSentential w c := by
                      simpa [KurodaRule.toPSRule] using heq.symm
                    simp [h']
                  rw [h2, encodeSentential_getElem w c j.val j.isLt,
                    encodeSentential_getElem w c' j.val j.isLt, hOther j hj]
            rw [heq_s]
            exact .sim w hw c' (hreach.tail hst)
          rcases hcases with ⟨hLtrue, q0, q', mv, hhd, htr, hwk, hhd'⟩ |
            ⟨hRtrue, q0, q', mv, hhd, htr, hwk, hhd'⟩ |
            ⟨q0, q', y, hhd, htr, hwk, hhd'⟩ |
            ⟨hLtrue, q0, q', y, hhd, htr, hwk, hhd'⟩ |
            ⟨hRtrue, q0, q', y, hhd, htr, hwk, hhd'⟩
          · -- Left endmarker transition
            rw [hhead_cases] at hhd hLtrue hwk
            dsimp only at hhd hLtrue hwk
            obtain ⟨hc0, hidx0, rfl⟩ := encodeHead_eq_onLeft hhd
            let c' : LBAConfig Q Γ w.length :=
              ⟨q', if mv then ⟨1, by omega⟩ else ⟨0, by omega⟩, c.tape⟩
            apply mk_sim c' (NLBA.step_left hc0 htr)
            · rw [getElem_encodeConfig]
              cases tc' with
              | mk o' w' l' r' h' =>
                rw [hhead_cases] at horig hisL hisR
                dsimp only at horig hisL hisR hwk hhd'
                subst horig; subst hisL; subst hisR; subst hwk; subst hhd'
                cases mv with
                | false => exact congrArg _ (encodeHead_zero_self rfl hidx0)
                | true => exact congrArg _ (encodeHead_cell_self (by simp [c', hidx0]))
            · intro j hj
              have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega))
              rw [getElem_encodeConfig, getElem_encodeConfig]
              congr 1
              rw [encodeHead_zero_ne hc0 hj0]
              cases mv with
              | false => exact encodeHead_zero_ne rfl hj0
              | true => exact encodeHead_cell_ne (by simp [c']) (by simp [c']; omega) (by simp [c']; omega)
          · -- Right endmarker transition
            rw [hhead_cases] at hhd hRtrue hwk
            dsimp only at hhd hRtrue hwk
            obtain ⟨hcR, hidxR, rfl⟩ := encodeHead_eq_onRight hhd
            let c' : LBAConfig Q Γ w.length :=
              ⟨q', if mv then ⟨w.length, by omega⟩ else ⟨w.length + 1, by omega⟩, c.tape⟩
            apply mk_sim c' (NLBA.step_right hcR htr)
            · rw [getElem_encodeConfig]
              cases tc' with
              | mk o' w' l' r' h' =>
                rw [hhead_cases] at horig hisL hisR
                dsimp only at horig hisL hisR hwk hhd'
                subst horig; subst hisL; subst hisR; subst hwk; subst hhd'
                cases mv with
                | false => exact congrArg _ (encodeHead_right_self rfl hidxR)
                | true => exact congrArg _ (encodeHead_cell_self (by dsimp [c']; omega))
            · intro j hj
              have hjR : j.val + 1 ≠ w.length := fun h => hj (Fin.ext (by omega))
              rw [getElem_encodeConfig, getElem_encodeConfig]
              congr 1
              rw [encodeHead_right_ne hcR hjR]
              cases mv with
              | false => exact encodeHead_right_ne rfl hjR
              | true => exact encodeHead_cell_ne (by dsimp [c']; omega) (by dsimp [c']; omega) (by dsimp [c']; omega)
          · -- Interior cell `stay` transition
            rw [hhead_cases] at hhd htr
            dsimp only at hhd htr
            obtain ⟨hc_at, rfl⟩ := encodeHead_eq_onCell hhd
            have hlo : 1 ≤ c.head.val := by omega
            have hhi : c.head.val ≤ w.length := by omega
            have hfin : (⟨c.head.val - 1, by omega⟩ : Fin w.length) = idx := by ext; dsimp; omega
            let c' : LBAConfig Q Γ w.length :=
              ⟨q', NLBA.moveInterior c.head hlo hhi .stay, updateTape c.tape idx y⟩
            have hst : M.Step w.length c c' := by
              have h := NLBA.step_cell hlo hhi (by rw [hfin]; exact htr)
              simpa [c', hfin] using h
            apply mk_sim c' hst
            · rw [getElem_encodeConfig]
              cases tc' with
              | mk o' w' l' r' h' =>
                rw [hhead_cases] at horig hisL hisR
                dsimp only at horig hisL hisR hwk hhd'
                subst horig; subst hisL; subst hisR; subst hwk; subst hhd'
                simp only [c', NLBA.moveInterior, updateTape_self]
                exact congrArg _ (encodeHead_cell_self hc_at)
            · intro j hj
              have hnej : j.val ≠ idx.val := fun h => hj (Fin.ext h)
              rw [getElem_encodeConfig, getElem_encodeConfig]
              simp only [c', NLBA.moveInterior, updateTape_ne _ hj]
              congr 1
              rw [encodeHead_cell_ne (by omega) (by omega) (by omega),
                encodeHead_cell_ne (by omega) (by omega) (by omega)]
          · -- Interior cell `left` onto `⊢` (`isLeft = true`)
            rw [hhead_cases] at hhd htr hLtrue
            dsimp only at hhd htr hLtrue
            have hidx0 : idx.val = 0 := of_decide_eq_true hLtrue
            obtain ⟨hc_at, rfl⟩ := encodeHead_eq_onCell hhd
            have hlo : 1 ≤ c.head.val := by omega
            have hhi : c.head.val ≤ w.length := by omega
            have hfin : (⟨c.head.val - 1, by omega⟩ : Fin w.length) = idx := by ext; dsimp; omega
            let c' : LBAConfig Q Γ w.length :=
              ⟨q', NLBA.moveInterior c.head hlo hhi .left, updateTape c.tape idx y⟩
            have hst : M.Step w.length c c' := by
              have h := NLBA.step_cell hlo hhi (by rw [hfin]; exact htr)
              simpa [c', hfin] using h
            apply mk_sim c' hst
            · rw [getElem_encodeConfig]
              cases tc' with
              | mk o' w' l' r' h' =>
                rw [hhead_cases] at horig hisL hisR
                dsimp only at horig hisL hisR hwk hhd'
                subst horig; subst hisL; subst hisR; subst hwk; subst hhd'
                simp only [c', NLBA.moveInterior, updateTape_self]
                exact congrArg _ (encodeHead_zero_self (by dsimp; omega) hidx0)
            · intro j hj
              have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega))
              rw [getElem_encodeConfig, getElem_encodeConfig]
              simp only [c', NLBA.moveInterior, updateTape_ne _ hj]
              congr 1
              rw [encodeHead_zero_ne (by dsimp; omega) hj0,
                encodeHead_cell_ne (by omega) (by omega) (by omega)]
          · -- Interior cell `right` onto `⊣` (`isRight = true`)
            rw [hhead_cases] at hhd htr hRtrue
            dsimp only at hhd htr hRtrue
            have hidxR : idx.val + 1 = w.length := of_decide_eq_true hRtrue
            obtain ⟨hc_at, rfl⟩ := encodeHead_eq_onCell hhd
            have hlo : 1 ≤ c.head.val := by omega
            have hhi : c.head.val ≤ w.length := by omega
            have hfin : (⟨c.head.val - 1, by omega⟩ : Fin w.length) = idx := by ext; dsimp; omega
            let c' : LBAConfig Q Γ w.length :=
              ⟨q', NLBA.moveInterior c.head hlo hhi .right, updateTape c.tape idx y⟩
            have hst : M.Step w.length c c' := by
              have h := NLBA.step_cell hlo hhi (by rw [hfin]; exact htr)
              simpa [c', hfin] using h
            apply mk_sim c' hst
            · rw [getElem_encodeConfig]
              cases tc' with
              | mk o' w' l' r' h' =>
                rw [hhead_cases] at horig hisL hisR
                dsimp only at horig hisL hisR hwk hhd'
                subst horig; subst hisL; subst hisR; subst hwk; subst hhd'
                simp only [c', NLBA.moveInterior, updateTape_self]
                exact congrArg _ (encodeHead_right_self (by dsimp; omega) hidxR)
            · intro j hj
              have hjR : j.val + 1 ≠ w.length := fun h => hj (Fin.ext (by omega))
              rw [getElem_encodeConfig, getElem_encodeConfig]
              simp only [c', NLBA.moveInterior, updateTape_ne _ hj]
              congr 1
              rw [encodeHead_right_ne (by dsimp; omega) hjR,
                encodeHead_cell_ne (by omega) (by omega) (by omega)]
        | _ => simp [isNLBARule] at hkr
      | start =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .start) (by simp [KurodaRule.toPSRule]); cases h
      | genMid =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .genMid) (by simp [KurodaRule.toPSRule]); cases h
      | genCell x b =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.genCell x b)) (by simp [KurodaRule.toPSRule]); cases h
      | wakeCell x b =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.wakeCell x b)) (by simp [KurodaRule.toPSRule]); cases h
      | clean x =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.clean x)) (by simp [KurodaRule.toPSRule]); cases h
    | swap A B C D =>
      cases A with
      | cell tcL =>
        cases B with
        | cell tcR =>
          cases C with
          | cell tcL' =>
            cases D with
            | cell tcR' =>
              simp only [isNLBARule] at hkr
              rcases hkr with ⟨hoL, hiLL, hiRL, hoR, hiLR, hiRR, hmove⟩
              have hi_lt : p.length + 1 < w.length := by
                have := congrArg List.length heq
                simp only [encodeSentential, List.length_map, length_encodeConfig,
                  KurodaRule.toPSRule, List.length_append, List.length_cons, List.length_nil] at this
                omega
              let iL : Fin w.length := ⟨p.length, by omega⟩
              let iR : Fin w.length := ⟨p.length + 1, hi_lt⟩
              have htcL_eq : tcL = (encodeConfig w c)[iL.val]'(by simp) := by
                have hget := congrArg (fun l => l[p.length]?) heq
                have h1 : (encodeSentential w c)[p.length]? =
                    some (.nonterminal (.cell ((encodeConfig w c)[iL.val]'(by simp)))) := by
                  rw [List.getElem?_eq_getElem (by simp [encodeSentential]; omega)]
                  simp [encodeSentential, iL]
                have h2 : (p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++ q)[p.length]? =
                    some (.nonterminal (.cell tcL)) := by
                  rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
                simp only [KurodaRule.toPSRule] at hget
                rw [h1, h2] at hget; simpa using hget.symm
              have htcR_eq : tcR = (encodeConfig w c)[iR.val]'(by simp) := by
                have hget := congrArg (fun l => l[p.length + 1]?) heq
                have h1 : (encodeSentential w c)[p.length + 1]? =
                    some (.nonterminal (.cell ((encodeConfig w c)[iR.val]'(by simp)))) := by
                  rw [List.getElem?_eq_getElem (by simp [encodeSentential]; omega)]
                  simp [encodeSentential, iR]
                have h2 : (p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++
                    q)[p.length + 1]? = some (.nonterminal (.cell tcR)) := by
                  rw [List.append_assoc, List.getElem?_append_right (by omega)]
                  have hsub : p.length + 1 - p.length = 1 := by omega
                  simp [hsub]
                simp only [KurodaRule.toPSRule] at hget
                rw [h1, h2] at hget; simpa using hget.symm
              have mk_sim2 : ∀ (c' : LBAConfig Q Γ w.length),
                  M.Step w.length c c' →
                  (encodeConfig w c')[iL.val]'(by simp) = tcL' →
                  (encodeConfig w c')[iR.val]'(by simp) = tcR' →
                  (∀ j : Fin w.length, j ≠ iL → j ≠ iR →
                    (encodeConfig w c')[j.val]'(by simp) = (encodeConfig w c)[j.val]'(by simp)) →
                  NLBAPhase M (p ++ [.nonterminal (.cell tcL'), .nonterminal (.cell tcR')] ++ q) := by
                intro c' hst hAtL hAtR hOther
                have heq_s : p ++ [.nonterminal (.cell tcL'), .nonterminal (.cell tcR')] ++ q =
                    encodeSentential w c' := by
                  refine encodeSentential_eq_of_getElem w c' _ ?_ ?_
                  · have := congrArg List.length heq
                    simp only [encodeSentential, List.length_map, length_encodeConfig,
                      KurodaRule.toPSRule, List.length_append, List.length_cons,
                      List.length_nil] at this ⊢
                    omega
                  · intro j
                    by_cases hjL : j = iL
                    · subst hjL
                      have h1 : (p ++ [.nonterminal (.cell tcL'), .nonterminal (.cell tcR')] ++
                          q)[iL.val]'(by simp [iL]) = .nonterminal (.cell tcL') := by
                        rw [List.getElem_append_left (by simp [iL]),
                          List.getElem_append_right (by simp [iL])]
                        simp [iL]
                      rw [h1, encodeSentential_getElem w c' iL.val iL.isLt, hAtL]
                    · by_cases hjR : j = iR
                      · subst hjR
                        have h1 : (p ++ [.nonterminal (.cell tcL'), .nonterminal (.cell tcR')] ++
                            q)[iR.val]'(by simp [iR]) = .nonterminal (.cell tcR') := by
                          rw [List.getElem_append_left (by simp [iR]),
                            List.getElem_append_right (by simp [iR])]
                          have hsub : p.length + 1 - p.length = 1 := by omega
                          simp [iR, hsub]
                        rw [h1, encodeSentential_getElem w c' iR.val iR.isLt, hAtR]
                      · have hneL : j.val ≠ p.length := fun h => hjL (Fin.ext h)
                        have hneR : j.val ≠ p.length + 1 := fun h => hjR (Fin.ext h)
                        have h1 : (p ++ [.nonterminal (.cell tcL'), .nonterminal (.cell tcR')] ++
                            q)[j.val]'(by
                              have := congrArg List.length heq
                              simp only [encodeSentential, List.length_map, length_encodeConfig,
                                KurodaRule.toPSRule, List.length_append, List.length_cons,
                                List.length_nil] at this ⊢
                              omega) =
                            (p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++ q)[j.val]'(by
                              have := congrArg List.length heq
                              simp only [encodeSentential, List.length_map, length_encodeConfig,
                                KurodaRule.toPSRule, List.length_append, List.length_cons,
                                List.length_nil] at this ⊢
                              omega) := by
                          rcases Nat.lt_or_gt_of_ne hneL with hlt | hgt
                          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
                              List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
                          · rw [List.getElem_append_right (by simp; omega),
                              List.getElem_append_right (by simp; omega)]
                            simp
                        rw [h1]
                        have h2 : (p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++
                            q)[j.val]'(by
                              have h' : p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++ q =
                                  encodeSentential w c := by
                                simpa [KurodaRule.toPSRule] using heq.symm
                              rw [h']; simp [encodeSentential]) =
                            (encodeSentential w c)[j.val]'(by simp [encodeSentential]) := by
                          have h' : p ++ [.nonterminal (.cell tcL), .nonterminal (.cell tcR)] ++ q =
                              encodeSentential w c := by
                            simpa [KurodaRule.toPSRule] using heq.symm
                          simp [h']
                        rw [h2, encodeSentential_getElem w c j.val j.isLt,
                          encodeSentential_getElem w c' j.val j.isLt, hOther j hjL hjR]
                rw [heq_s]
                exact .sim w hw c' (hreach.tail hst)
              rw [getElem_encodeConfig] at htcL_eq htcR_eq
              rcases hmove with ⟨_, _, _, q0, q', y, hhdL, htr, hwkL, hhdL', hwkR, hhdR'⟩ |
                ⟨_, _, _, q0, q', y, hhdR, htr, hwkL, hhdL', hwkR, hhdR'⟩
              · -- Move right from `iL` to `iR`
                rw [htcL_eq] at hhdL htr
                dsimp only at hhdL htr
                obtain ⟨hc_at, rfl⟩ := encodeHead_eq_onCell hhdL
                have hlo : 1 ≤ c.head.val := by omega
                have hhi : c.head.val ≤ w.length := by omega
                have hfin : (⟨c.head.val - 1, by omega⟩ : Fin w.length) = iL := by
                  ext; simp only [iL] at hc_at ⊢; omega
                let c' : LBAConfig Q Γ w.length :=
                  ⟨q', NLBA.moveInterior c.head hlo hhi .right, updateTape c.tape iL y⟩
                have hst : M.Step w.length c c' := by
                  have h := NLBA.step_cell hlo hhi (by rw [hfin]; exact htr)
                  simpa [c', hfin] using h
                have hne_iR_iL : iR ≠ iL := by intro h; have := congrArg Fin.val h; simp [iL, iR] at this
                apply mk_sim2 c' hst
                · rw [getElem_encodeConfig]
                  cases tcL' with
                  | mk o' w' l' r' h' =>
                    rw [htcL_eq] at hoL hiLL hiRL
                    dsimp only at hoL hiLL hiRL hwkL hhdL'
                    subst hoL; subst hiLL; subst hiRL; subst hwkL; subst hhdL'
                    simp only [c', NLBA.moveInterior, updateTape_self]
                    exact congrArg _ (encodeHead_cell_ne (by dsimp; omega)
                      (by simp only [iL] at hc_at ⊢; omega) (by simp only [iL] at hc_at ⊢; omega))
                · rw [getElem_encodeConfig]
                  cases tcR' with
                  | mk o' w' l' r' h' =>
                    rw [htcR_eq] at hoR hiLR hiRR hwkR
                    dsimp only at hoR hiLR hiRR hwkR hhdR'
                    subst hoR; subst hiLR; subst hiRR; subst hwkR; subst hhdR'
                    simp only [c', NLBA.moveInterior, updateTape_ne _ hne_iR_iL]
                    exact congrArg _ (encodeHead_cell_self (by simp only [iL, iR] at hc_at ⊢; omega))
                · intro j hjL hjR
                  have hneL : j.val ≠ iL.val := fun h => hjL (Fin.ext h)
                  have hneR : j.val ≠ iR.val := fun h => hjR (Fin.ext h)
                  rw [getElem_encodeConfig, getElem_encodeConfig]
                  simp only [c', NLBA.moveInterior, updateTape_ne _ hjL]
                  congr 1
                  rw [encodeHead_cell_ne (by dsimp; omega) (by simp only [iL] at hc_at ⊢; omega)
                      (by simp only [iL, iR] at hc_at hneR ⊢; omega),
                    encodeHead_cell_ne (by omega) (by omega) (by omega)]
              · -- Move left from `iR` to `iL`
                rw [htcR_eq] at hhdR htr
                dsimp only at hhdR htr
                obtain ⟨hc_at, rfl⟩ := encodeHead_eq_onCell hhdR
                have hlo : 1 ≤ c.head.val := by omega
                have hhi : c.head.val ≤ w.length := by omega
                have hfin : (⟨c.head.val - 1, by omega⟩ : Fin w.length) = iR := by
                  ext; simp only [iR] at hc_at ⊢; omega
                let c' : LBAConfig Q Γ w.length :=
                  ⟨q', NLBA.moveInterior c.head hlo hhi .left, updateTape c.tape iR y⟩
                have hst : M.Step w.length c c' := by
                  have h := NLBA.step_cell hlo hhi (by rw [hfin]; exact htr)
                  simpa [c', hfin] using h
                have hne_iL_iR : iL ≠ iR := by intro h; have := congrArg Fin.val h; simp [iL, iR] at this
                apply mk_sim2 c' hst
                · rw [getElem_encodeConfig]
                  cases tcL' with
                  | mk o' w' l' r' h' =>
                    rw [htcL_eq] at hoL hiLL hiRL hwkL
                    dsimp only at hoL hiLL hiRL hwkL hhdL'
                    subst hoL; subst hiLL; subst hiRL; subst hwkL; subst hhdL'
                    simp only [c', NLBA.moveInterior, updateTape_ne _ hne_iL_iR]
                    exact congrArg _ (encodeHead_cell_self (by simp only [iL, iR] at hc_at ⊢; omega))
                · rw [getElem_encodeConfig]
                  cases tcR' with
                  | mk o' w' l' r' h' =>
                    rw [htcR_eq] at hoR hiLR hiRR
                    dsimp only at hoR hiLR hiRR hwkR hhdR'
                    subst hoR; subst hiLR; subst hiRR; subst hwkR; subst hhdR'
                    simp only [c', NLBA.moveInterior, updateTape_self]
                    exact congrArg _ (encodeHead_cell_ne (by simp only [iR] at hc_at ⊢; omega)
                      (by dsimp; omega) (by simp only [iR] at hc_at ⊢; omega))
                · intro j hjL hjR
                  have hneL : j.val ≠ iL.val := fun h => hjL (Fin.ext h)
                  have hneR : j.val ≠ iR.val := fun h => hjR (Fin.ext h)
                  rw [getElem_encodeConfig, getElem_encodeConfig]
                  simp only [c', NLBA.moveInterior, updateTape_ne _ hjR]
                  congr 1
                  rw [encodeHead_cell_ne (by simp only [iR] at hc_at ⊢; omega) (by dsimp; omega)
                      (by simp only [iL, iR] at hc_at hneL ⊢; omega),
                    encodeHead_cell_ne (by omega) (by omega) (by omega)]
            | _ => simp [isNLBARule] at hkr
          | _ => simp [isNLBARule] at hkr
        | start =>
          obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .start) (by simp [KurodaRule.toPSRule]); cases h
        | genMid =>
          obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .genMid) (by simp [KurodaRule.toPSRule]); cases h
        | genCell x b =>
          obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.genCell x b)) (by simp [KurodaRule.toPSRule]); cases h
        | wakeCell x b =>
          obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.wakeCell x b)) (by simp [KurodaRule.toPSRule]); cases h
        | clean x =>
          obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.clean x)) (by simp [KurodaRule.toPSRule]); cases h
      | start =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .start) (by simp [KurodaRule.toPSRule]); cases h
      | genMid =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal .genMid) (by simp [KurodaRule.toPSRule]); cases h
      | genCell x b =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.genCell x b)) (by simp [KurodaRule.toPSRule]); cases h
      | wakeCell x b =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.wakeCell x b)) (by simp [KurodaRule.toPSRule]); cases h
      | clean x =>
        obtain ⟨_, h⟩ := hmem_lhs (.nonterminal (.clean x)) (by simp [KurodaRule.toPSRule]); cases h
  | accepted w hw hacc _ htop =>
    refine .accepted w hw hacc (p ++ kr.toPSRule.rhs ++ q) ?_
    unfold HasTopTrack at htop ⊢
    have hclosed : ∀ sym ∈ kr.toPSRule.lhs, (symOrig? sym).isSome := by
      intro sym hsym
      have hmem_s : sym ∈ u := by rw [heq]; simp [hsym]
      have hmem_map : symOrig? sym ∈ u.map symOrig? := List.mem_map.mpr ⟨sym, hmem_s, rfl⟩
      rw [htop] at hmem_map
      rcases List.mem_map.mp hmem_map with ⟨a, _, ha⟩
      rw [← ha]; rfl
    have hpres := nlbaRule_preserves_symOrig M hkr hclosed
    rw [heq] at htop
    simpa [List.map_append, hpres] using htop

/-- **Soundness of `nlbaToCSG`:** Every word derived by `nlbaToCSG M` belongs to `M.lang`. -/
theorem nlbaToCSG_sound {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (w : List T)
    (hw : w ∈ (nlbaToCSG M).lang) : w ∈ M.lang := by
  have hall : ∀ s, (nlbaToCSG M).toPSGrammar.Derives [.nonterminal .start] s → NLBAPhase M s := by
    intro s hder
    induction hder with
    | refl => exact .start
    | tail _ hstep ih => exact nlbaPhase_step M ih hstep
  have hph : NLBAPhase M (w.map .terminal) := hall (w.map .terminal) hw
  generalize hs : w.map GSym.terminal = s at hph
  cases hph with
  | start =>
    cases w with
    | nil => simp at hs
    | cons a _ => simp at hs
  | grow a mid =>
    have hmem : GSym.nonterminal (NLBANT.genMid (Q := Q) (Γ := Γ) (T := T)) ∈ w.map GSym.terminal := by
      rw [hs]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  | wake a leftMid b rightTail =>
    have hmem : GSym.nonterminal (NLBANT.genCell (Q := Q) (Γ := Γ) a true) ∈ w.map GSym.terminal := by
      rw [hs]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  | sim w' hw' c _ =>
    cases w' with
    | nil => exact absurd rfl hw'
    | cons a rest =>
      have hmem : GSym.nonterminal (NLBANT.cell ((encodeConfig (a :: rest) c)[0]'(by simp))) ∈
          w.map GSym.terminal := by
        rw [hs]; simp [encodeSentential]
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  | accepted w' hw' hacc _ htop =>
    unfold HasTopTrack at htop
    rw [← hs] at htop
    have hmap : (w.map (GSym.terminal (N := NLBANT Q Γ T))).map symOrig? = w.map some := by
      simp [List.map_map, Function.comp_def, symOrig?]
    rw [hmap] at htop
    have hweq : w = w' := List.map_injective_iff.mpr (Option.some_injective T) htop
    subst hweq
    exact ⟨hw', hacc⟩

/-! ### Completeness of `nlbaToCSG` -/

/-- Phase 1 completeness: `[start]` derives `encodeSentential w (M.initConfig w)` for every
nonempty word `w`. -/
theorem nlbaToCSG_gen {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (w : List T) (hw : w ≠ []) :
    (nlbaToCSG M).toPSGrammar.Derives [.nonterminal .start]
      (encodeSentential w (M.initConfig w)) := by
  have ruleStep : ∀ kr : KurodaRule T (NLBANT Q Γ T), isNLBARule M kr →
      (nlbaToCSG M).toPSGrammar.DerivesStep kr.toPSRule.lhs kr.toPSRule.rhs :=
    fun kr hkr => PSGrammar.derivesStep_of_mem
      (List.mem_map.mpr ⟨kr, (mem_nlbaToCSG_rules M kr).mpr hkr, rfl⟩)
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest =>
    cases rest with
    | nil =>
      -- `n = 1`: single rule `start → cell ⟨a, M.embed a, true, true, some (.onLeft M.start)⟩`
      let c0 : TrackCell Q Γ T := ⟨a, M.embed a, true, true, some (.onLeft M.start)⟩
      have hs := ruleStep (.unit .start (.cell c0)) (by simp [isNLBARule, c0])
      have heq : encodeSentential [a] (M.initConfig [a]) = [.nonterminal (.cell c0)] := by
        simp [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig, c0]
      rw [heq]
      exact .single hs
    | cons b tail =>
      -- `n ≥ 2`: split `b :: tail` into `mid ++ [last]`!
      have hne_bt : b :: tail ≠ [] := List.cons_ne_nil b tail
      let mid := (b :: tail).dropLast
      let last := (b :: tail).getLast hne_bt
      have hbt : b :: tail = mid ++ [last] := (List.dropLast_append_getLast hne_bt).symm
      -- Step 1a: `start →* [genCell a true] ++ mid.map (genCell · false) ++ [genMid]`
      have hgrow : ∀ m : List T, (nlbaToCSG M).toPSGrammar.Derives [.nonterminal .start]
          ([.nonterminal (.genCell a true)] ++
            m.map (fun x => .nonterminal (.genCell x false)) ++ [.nonterminal .genMid]) := by
        intro m
        induction m using List.reverseRecOn with
        | nil =>
          simpa [KurodaRule.toPSRule] using
            Relation.ReflTransGen.single (ruleStep (.bin .start (.genCell a true) .genMid)
              (by simp [isNLBARule]))
        | append_singleton m' x ih =>
          have hs := (ruleStep (.bin .genMid (.genCell x false) .genMid)
            (by simp [isNLBARule])).append_left
            ([.nonterminal (.genCell a true)] ++ m'.map (fun z => .nonterminal (.genCell z false)))
          exact ih.trans (.single (by simpa [KurodaRule.toPSRule, List.map_append,
            List.append_assoc] using hs))
      let mkWakeCells (rt : List T) : List (GSym T (NLBANT Q Γ T)) :=
        List.ofFn fun i : Fin rt.length =>
          .nonterminal (.cell ⟨rt[i.val], M.embed rt[i.val], false,
            decide (i.val + 1 = rt.length), none⟩)
      -- Step 1b: turn `genMid` into `wakeCell last true`
      have hto_wake : (nlbaToCSG M).toPSGrammar.Derives
          ([.nonterminal (.genCell a true)] ++
            mid.map (fun x => .nonterminal (.genCell x false)) ++ [.nonterminal .genMid])
          ([.nonterminal (.genCell a true)] ++
            mid.map (fun x => .nonterminal (.genCell x false)) ++
            [.nonterminal (.wakeCell last (decide (([] : List T) = [])))] ++
            mkWakeCells []) := by
        have hs := (ruleStep (.unit .genMid (.wakeCell last true)) (by simp [isNLBARule])).append_left
          ([.nonterminal (.genCell a true)] ++ mid.map (fun x => .nonterminal (.genCell x false)))
        exact .single (by simpa [KurodaRule.toPSRule, mkWakeCells] using hs)
      -- Step 1c: sweep `wakeCell` leftward across `mid`!
      have hwake_sweep : ∀ (l r : List T) (x : T),
          (nlbaToCSG M).toPSGrammar.Derives
            ([.nonterminal (.genCell a true)] ++
              l.map (fun z => .nonterminal (.genCell z false)) ++
              [.nonterminal (.wakeCell x (decide (r = [])))] ++
              mkWakeCells r)
            ([.nonterminal (.genCell a true)] ++
              [.nonterminal (.wakeCell (if h : l = [] then x else l[0]'(List.length_pos_of_ne_nil h))
                (decide ((l.drop 1 ++ (if l = [] then [] else [x]) ++ r) = [])))] ++
              mkWakeCells (l.drop 1 ++ (if l = [] then [] else [x]) ++ r)) := by
        intro l
        induction l using List.reverseRecOn with
        | nil =>
          intro r x
          simp only [↓reduceDIte, ↓reduceIte, List.drop_nil, List.nil_append, List.map_nil,
            List.append_nil]
          exact .refl
        | append_singleton l' y ih =>
          intro r x
          have hs := ((ruleStep (.swap (.genCell y false) (.wakeCell x (decide (r = [])))
            (.wakeCell y false) (.cell ⟨x, M.embed x, false, decide (r = []), none⟩))
            (by simp [isNLBARule])).append_left
            ([.nonterminal (.genCell a true)] ++ l'.map (fun z => .nonterminal (.genCell z false)))).append_right
            (mkWakeCells r)
          have hstep1 : (nlbaToCSG M).toPSGrammar.DerivesStep
              ([.nonterminal (.genCell a true)] ++
                (l' ++ [y]).map (fun z => .nonterminal (.genCell z false)) ++
                [.nonterminal (.wakeCell x (decide (r = [])))] ++
                mkWakeCells r)
              ([.nonterminal (.genCell a true)] ++
                l'.map (fun z => .nonterminal (.genCell z false)) ++
                [.nonterminal (.wakeCell y (decide (x :: r = [])))] ++
                mkWakeCells (x :: r)) := by
            have hcons : mkWakeCells (x :: r) =
                .nonterminal (.cell ⟨x, M.embed x, false, decide (r = []), none⟩) ::
                  mkWakeCells r := by
              simp only [mkWakeCells, List.length_cons, List.ofFn_succ, Fin.val_zero,
                List.getElem_cons_zero, Nat.add_right_cancel_iff, List.cons.injEq]
              refine ⟨?_, by simp⟩
              have hnil_iff : (0 = r.length) ↔ (r = []) :=
                ⟨fun h0 => List.eq_nil_of_length_eq_zero h0.symm, fun h0 => by simp [h0]⟩
              simp [hnil_iff]
            simpa [KurodaRule.toPSRule, List.map_append, List.append_assoc, hcons] using hs
          have hnext := ih (x :: r) y
          have hmatch :
              (if h : l' = [] then y else l'[0]'(List.length_pos_of_ne_nil h)) =
              (if h : l' ++ [y] = [] then x else (l' ++ [y])[0]'(List.length_pos_of_ne_nil h)) := by
            cases l' with
            | nil => simp
            | cons z zs => simp
          have htail_eq : l'.drop 1 ++ (if l' = [] then [] else [y]) ++ (x :: r) =
              (l' ++ [y]).drop 1 ++ (if l' ++ [y] = [] then [] else [x]) ++ r := by
            cases l' with
            | nil => simp
            | cons z zs => simp [List.append_assoc]
          refine .head hstep1 ?_
          rw [← hmatch, ← htail_eq]
          exact hnext
      -- Step 1d: final wake at `genCell a true`!
      have h123 := ((hgrow mid).trans hto_wake).trans (hwake_sweep mid [] last)
      have hhead_bt : (if h : mid = [] then last else mid[0]'(List.length_pos_of_ne_nil h)) = b := by
        cases hmid : mid with
        | nil =>
          rw [hmid] at hbt
          simp only [List.nil_append, List.cons.injEq] at hbt
          exact hbt.1.symm
        | cons z zs =>
          rw [hmid] at hbt
          simp only [List.cons_append, List.cons.injEq] at hbt
          simp [hbt.1]
      have htail_bt : mid.drop 1 ++ (if mid = [] then [] else [last]) ++ [] = tail := by
        cases hmid : mid with
        | nil =>
          rw [hmid] at hbt
          simp only [List.nil_append, List.cons.injEq] at hbt
          simpa using hbt.2.symm
        | cons z zs =>
          rw [hmid] at hbt
          simp only [List.cons_append, List.cons.injEq] at hbt
          simpa [List.append_assoc] using hbt.2.symm
      rw [hhead_bt, htail_bt] at h123
      have hfin_step := (ruleStep (.swap (.genCell a true) (.wakeCell b (decide (tail = [])))
        (.cell ⟨a, M.embed a, true, false, some (.onLeft M.start)⟩)
        (.cell ⟨b, M.embed b, false, decide (tail = []), none⟩))
        (by simp [isNLBARule])).append_right (mkWakeCells tail)
      have hfin_eq :
          ([.nonterminal (.cell ⟨a, M.embed a, true, false, some (.onLeft M.start)⟩),
            .nonterminal (.cell ⟨b, M.embed b, false, decide (tail = []), none⟩)] ++
            mkWakeCells tail) =
          encodeSentential (a :: b :: tail) (M.initConfig (a :: b :: tail)) := by
        refine encodeSentential_eq_of_getElem (a :: b :: tail) (M.initConfig (a :: b :: tail)) _ ?_ ?_
        · simp [mkWakeCells]
        · intro i
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => simp [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig]
          | succ k =>
            cases k with
            | zero =>
              simp [encodeSentential, encodeConfig, encodeHead, NLBA.initConfig,
                eq_comm, List.length_eq_zero_iff]
            | succ m =>
              simp [mkWakeCells, encodeSentential, encodeConfig, encodeHead, NLBA.initConfig]
      rw [← hfin_eq]
      exact h123.trans (.single (by simpa [KurodaRule.toPSRule] using hfin_step))

/-- Phase 2 completeness: every single LBA step `M.Step w.length c₁ c₂` is simulated in one
derivation step of `nlbaToCSG M`. -/
theorem nlbaToCSG_sim_step {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (w : List T) (hw : w ≠ [])
    {c₁ c₂ : LBAConfig Q Γ w.length} (hstep : M.Step w.length c₁ c₂) :
    (nlbaToCSG M).toPSGrammar.DerivesStep (encodeSentential w c₁) (encodeSentential w c₂) := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  have ruleStep : ∀ kr : KurodaRule T (NLBANT Q Γ T), isNLBARule M kr →
      (nlbaToCSG M).toPSGrammar.DerivesStep kr.toPSRule.lhs kr.toPSRule.rhs :=
    fun kr hkr => PSGrammar.derivesStep_of_mem
      (List.mem_map.mpr ⟨kr, (mem_nlbaToCSG_rules M kr).mpr hkr, rfl⟩)
  -- Helper for single-cell replacement at index `idx`
  have oneCellStep : ∀ (idx : Fin w.length),
      isNLBARule M (.unit (.cell ((encodeConfig w c₁)[idx.val]'(by simp)))
        (.cell ((encodeConfig w c₂)[idx.val]'(by simp)))) →
      (∀ j : Fin w.length, j ≠ idx →
        (encodeConfig w c₁)[j.val]'(by simp) = (encodeConfig w c₂)[j.val]'(by simp)) →
      (nlbaToCSG M).toPSGrammar.DerivesStep (encodeSentential w c₁) (encodeSentential w c₂) := by
    intro idx hkr hOther
    let p := (encodeSentential w c₁).take idx.val
    let q := (encodeSentential w c₁).drop (idx.val + 1)
    have hsplit1 : encodeSentential w c₁ =
        p ++ [.nonterminal (.cell ((encodeConfig w c₁)[idx.val]'(by simp)))] ++ q := by
      have hi : idx.val < (encodeSentential w c₁).length := by simp [encodeSentential]
      have h1 : (encodeSentential w c₁).take (idx.val + 1) =
          p ++ [.nonterminal (.cell ((encodeConfig w c₁)[idx.val]'(by simp)))] := by
        rw [List.take_succ_eq_append_getElem hi, encodeSentential_getElem w c₁ idx.val idx.isLt]
      rw [← h1]
      exact (List.take_append_drop (idx.val + 1) (encodeSentential w c₁)).symm
    have hsplit2 : encodeSentential w c₂ =
        p ++ [.nonterminal (.cell ((encodeConfig w c₂)[idx.val]'(by simp)))] ++ q := by
      symm
      refine encodeSentential_eq_of_getElem w c₂ _ ?_ ?_
      · simp [p, q, encodeSentential]; omega
      · intro j
        have hp_len : p.length = idx.val := by simp [p, encodeSentential]
        by_cases hj : j = idx
        · subst j
          rw [List.getElem_append_left (by simp [hp_len]),
            List.getElem_append_right (by omega)]
          simp [hp_len, encodeSentential_getElem w c₂ idx.val idx.isLt]
        · have hne : j.val ≠ idx.val := fun h => hj (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rw [List.getElem_append_left (by simp [hp_len]; omega),
              List.getElem_append_left (by omega)]
            simp only [p, List.getElem_take]
            rw [encodeSentential_getElem w c₁ j.val j.isLt,
              encodeSentential_getElem w c₂ j.val j.isLt, hOther j hj]
          · rw [List.getElem_append_right (by simp [hp_len]; omega)]
            simp only [q, List.getElem_drop, List.length_append, hp_len, List.length_singleton]
            have hidx_eq : idx.val + 1 + (j.val - (idx.val + 1)) = j.val := by omega
            rw [encodeSentential_getElem w c₁ _ (by omega),
              encodeSentential_getElem w c₂ j.val j.isLt]
            simp only [hidx_eq, hOther j hj]
    rw [hsplit1, hsplit2]
    exact ((ruleStep _ hkr).append_left p).append_right q
  -- Helper for adjacent-pair replacement at `iL, iR = iL + 1`
  have twoCellStep : ∀ (iL iR : Fin w.length) (hsucc : iR.val = iL.val + 1),
      isNLBARule M (.swap (.cell ((encodeConfig w c₁)[iL.val]'(by simp)))
        (.cell ((encodeConfig w c₁)[iR.val]'(by simp)))
        (.cell ((encodeConfig w c₂)[iL.val]'(by simp)))
        (.cell ((encodeConfig w c₂)[iR.val]'(by simp)))) →
      (∀ j : Fin w.length, j ≠ iL → j ≠ iR →
        (encodeConfig w c₁)[j.val]'(by simp) = (encodeConfig w c₂)[j.val]'(by simp)) →
      (nlbaToCSG M).toPSGrammar.DerivesStep (encodeSentential w c₁) (encodeSentential w c₂) := by
    intro iL iR hsucc hkr hOther
    let p := (encodeSentential w c₁).take iL.val
    let q := (encodeSentential w c₁).drop (iR.val + 1)
    have hsplit1 : encodeSentential w c₁ =
        p ++ [.nonterminal (.cell ((encodeConfig w c₁)[iL.val]'(by simp))),
          .nonterminal (.cell ((encodeConfig w c₁)[iR.val]'(by simp)))] ++ q := by
      symm
      refine encodeSentential_eq_of_getElem w c₁ _ ?_ ?_
      · simp [p, q, encodeSentential]; omega
      · intro j
        have hp_len : p.length = iL.val := by simp [p, encodeSentential]
        by_cases hjL : j = iL
        · subst j
          rw [List.getElem_append_left (by simp [hp_len]),
            List.getElem_append_right (by omega)]
          simp [hp_len, encodeSentential_getElem w c₁ iL.val iL.isLt]
        · by_cases hjR : j = iR
          · subst j
            rw [List.getElem_append_left (by simp [hp_len, hsucc]),
              List.getElem_append_right (by omega)]
            have hsub : iR.val - p.length = 1 := by omega
            simp [hsub, encodeSentential_getElem w c₁ iR.val iR.isLt]
          · have hneL : j.val ≠ iL.val := fun h => hjL (Fin.ext h)
            have hneR : j.val ≠ iR.val := fun h => hjR (Fin.ext h)
            rcases Nat.lt_or_gt_of_ne hneL with hlt | hgt
            · rw [List.getElem_append_left (by simp [hp_len]; omega),
                List.getElem_append_left (by omega)]
              simp [p]
            · rw [List.getElem_append_right (by simp [hp_len]; omega)]
              simp only [q, List.getElem_drop, List.length_append, hp_len, List.length_cons,
                List.length_nil]
              have hidx_eq : iR.val + 1 + (j.val - (iL.val + 2)) = j.val := by omega
              simp only [hidx_eq]
    have hsplit2 : encodeSentential w c₂ =
        p ++ [.nonterminal (.cell ((encodeConfig w c₂)[iL.val]'(by simp))),
          .nonterminal (.cell ((encodeConfig w c₂)[iR.val]'(by simp)))] ++ q := by
      symm
      refine encodeSentential_eq_of_getElem w c₂ _ ?_ ?_
      · simp [p, q, encodeSentential]; omega
      · intro j
        have hp_len : p.length = iL.val := by simp [p, encodeSentential]
        by_cases hjL : j = iL
        · subst j
          rw [List.getElem_append_left (by simp [hp_len]),
            List.getElem_append_right (by omega)]
          simp [hp_len, encodeSentential_getElem w c₂ iL.val iL.isLt]
        · by_cases hjR : j = iR
          · subst j
            rw [List.getElem_append_left (by simp [hp_len, hsucc]),
              List.getElem_append_right (by omega)]
            have hsub : iR.val - p.length = 1 := by omega
            simp [hsub, encodeSentential_getElem w c₂ iR.val iR.isLt]
          · have hneL : j.val ≠ iL.val := fun h => hjL (Fin.ext h)
            have hneR : j.val ≠ iR.val := fun h => hjR (Fin.ext h)
            rcases Nat.lt_or_gt_of_ne hneL with hlt | hgt
            · rw [List.getElem_append_left (by simp [hp_len]; omega),
                List.getElem_append_left (by omega)]
              simp only [p, List.getElem_take]
              rw [encodeSentential_getElem w c₁ j.val j.isLt,
                encodeSentential_getElem w c₂ j.val j.isLt, hOther j hjL hjR]
            · rw [List.getElem_append_right (by simp [hp_len]; omega)]
              simp only [q, List.getElem_drop, List.length_append, hp_len, List.length_cons,
                List.length_nil]
              have hidx_eq : iR.val + 1 + (j.val - (iL.val + 2)) = j.val := by omega
              rw [encodeSentential_getElem w c₁ _ (by omega),
                encodeSentential_getElem w c₂ j.val j.isLt]
              simp only [hidx_eq, hOther j hjL hjR]
    rw [hsplit1, hsplit2]
    exact ((ruleStep _ hkr).append_left p).append_right q
  unfold NLBA.Step NLBA.nextConfigs at hstep
  split_ifs at hstep with h0 hR
  · -- Left endmarker `⊢`
    rcases List.mem_map.mp hstep with ⟨⟨q', mv⟩, htr, rfl⟩
    let i0 : Fin w.length := ⟨0, hw_pos⟩
    apply oneCellStep i0
    · rw [getElem_encodeConfig, getElem_encodeConfig]
      simp only [isNLBARule, i0, decide_true, true_and]
      left
      refine ⟨c₁.state, q', mv, encodeHead_zero_self h0 rfl, htr, ?_⟩
      cases mv with
      | false => exact encodeHead_zero_self rfl rfl
      | true => exact encodeHead_cell_self rfl
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [getElem_encodeConfig, getElem_encodeConfig]
      congr 1
      rw [encodeHead_zero_ne h0 hj0]
      cases mv with
      | false => exact (encodeHead_zero_ne rfl hj0).symm
      | true => exact (encodeHead_cell_ne (by simp) (by simp; omega) (by simp; omega)).symm
  · -- Right endmarker `⊣`
    rcases List.mem_map.mp hstep with ⟨⟨q', mv⟩, htr, rfl⟩
    let iEnd : Fin w.length := ⟨w.length - 1, by omega⟩
    apply oneCellStep iEnd
    · rw [getElem_encodeConfig, getElem_encodeConfig]
      simp only [isNLBARule, true_and]
      have hlast : iEnd.val + 1 = w.length := by simp [iEnd]; omega
      right; left
      refine ⟨by simp [hlast], c₁.state, q', mv, encodeHead_right_self hR hlast, htr, ?_⟩
      cases mv with
      | false => exact encodeHead_right_self rfl hlast
      | true => exact encodeHead_cell_self (by simp [iEnd]; omega)
    · intro j hj
      have hjR : j.val + 1 ≠ w.length := fun h => hj (Fin.ext (by simp [iEnd]; omega))
      rw [getElem_encodeConfig, getElem_encodeConfig]
      congr 1
      rw [encodeHead_right_ne hR hjR]
      cases mv with
      | false => exact (encodeHead_right_ne rfl hjR).symm
      | true => exact (encodeHead_cell_ne (by simp; omega) (by simp) (by simp; omega)).symm
  · -- Interior cell `i = c₁.head.val - 1`
    rcases List.mem_map.mp hstep with ⟨⟨q', y, d⟩, htr, rfl⟩
    set idx : Fin w.length := ⟨c₁.head.val - 1, by omega⟩
    have hlo : 1 ≤ c₁.head.val := by omega
    have hhi : c₁.head.val ≤ w.length := by omega
    have hidx_eq : c₁.head.val = idx.val + 1 := by simp [idx]; omega
    cases d with
    | stay =>
      apply oneCellStep idx
      · rw [getElem_encodeConfig, getElem_encodeConfig]
        simp only [isNLBARule, NLBA.moveInterior, true_and, updateTape_self]
        right; right; left
        exact ⟨c₁.state, q', y, encodeHead_cell_self hidx_eq, htr, rfl, encodeHead_cell_self hidx_eq⟩
      · intro j hj
        have hnej : j.val ≠ idx.val := fun h => hj (Fin.ext h)
        rw [getElem_encodeConfig, getElem_encodeConfig]
        simp only [NLBA.moveInterior, updateTape_ne _ hj]
        congr 1
        rw [encodeHead_cell_ne h0 hR (by omega), encodeHead_cell_ne h0 hR (by omega)]
    | left =>
      by_cases hidx0 : idx.val = 0
      · -- Move left onto `⊢`
        apply oneCellStep idx
        · rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [isNLBARule, NLBA.moveInterior, hidx0, decide_true, true_and, updateTape_self]
          right; right; right; left
          exact ⟨c₁.state, q', y, encodeHead_cell_self hidx_eq, htr, rfl,
            encodeHead_zero_self (by dsimp; omega) hidx0⟩
        · intro j hj
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega))
          rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [NLBA.moveInterior, updateTape_ne _ hj]
          congr 1
          rw [encodeHead_cell_ne h0 hR (by omega), encodeHead_zero_ne (by dsimp; omega) hj0]
      · -- Move left from `idx` to `iL = idx - 1`
        let iL : Fin w.length := ⟨idx.val - 1, by omega⟩
        have hsucc : idx.val = iL.val + 1 := by simp [iL]; omega
        have hne_LR : iL ≠ idx := by intro h; have := congrArg Fin.val h; simp [iL] at this; omega
        apply twoCellStep iL idx hsucc
        · rw [getElem_encodeConfig, getElem_encodeConfig, getElem_encodeConfig, getElem_encodeConfig]
          simp only [isNLBARule, NLBA.moveInterior, true_and, updateTape_self, updateTape_ne _ hne_LR]
          right
          have hiLR : decide (iL.val + 1 = w.length) = false := by
            simp only [decide_eq_false_iff_not]; omega
          have hiRL : decide (idx.val = 0) = false := by
            simp only [decide_eq_false_iff_not]; exact hidx0
          refine ⟨hiLR, hiRL, encodeHead_cell_ne h0 hR (by omega), c₁.state, q', y,
            encodeHead_cell_self hidx_eq, htr,
            encodeHead_cell_self (by simp [iL]; omega), rfl,
            encodeHead_cell_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩
        · intro j hjL hjR
          have hneL : j.val ≠ iL.val := fun h => hjL (Fin.ext h)
          have hneR : j.val ≠ idx.val := fun h => hjR (Fin.ext h)
          rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [NLBA.moveInterior, updateTape_ne _ hjR]
          congr 1
          rw [encodeHead_cell_ne h0 hR (by omega),
            encodeHead_cell_ne (by dsimp; omega) (by dsimp; omega) (by simp only [iL] at hneL; omega)]
    | right =>
      by_cases hidxR : idx.val + 1 = w.length
      · -- Move right onto `⊣`
        apply oneCellStep idx
        · rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [isNLBARule, NLBA.moveInterior, hidxR, decide_true, true_and, updateTape_self]
          right; right; right; right
          exact ⟨c₁.state, q', y, encodeHead_cell_self hidx_eq, htr, rfl,
            encodeHead_right_self (by dsimp; omega) hidxR⟩
        · intro j hj
          have hjR : j.val + 1 ≠ w.length := fun h => hj (Fin.ext (by omega))
          rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [NLBA.moveInterior, updateTape_ne _ hj]
          congr 1
          rw [encodeHead_cell_ne h0 hR (by omega), encodeHead_right_ne (by dsimp; omega) hjR]
      · -- Move right from `idx` to `iR = idx + 1`
        let iR : Fin w.length := ⟨idx.val + 1, by omega⟩
        have hsucc : iR.val = idx.val + 1 := rfl
        have hne_RL : iR ≠ idx := by intro h; have := congrArg Fin.val h; simp [iR] at this
        apply twoCellStep idx iR hsucc
        · rw [getElem_encodeConfig, getElem_encodeConfig, getElem_encodeConfig, getElem_encodeConfig]
          simp only [isNLBARule, NLBA.moveInterior, true_and, updateTape_self, updateTape_ne _ hne_RL]
          left
          have hiLR : decide (idx.val + 1 = w.length) = false := by
            simp only [decide_eq_false_iff_not]; exact hidxR
          have hiRL : decide (iR.val = 0) = false := by
            simp only [decide_eq_false_iff_not]; simp [iR]
          refine ⟨hiLR, hiRL, encodeHead_cell_ne h0 hR (by simp [iR]; omega), c₁.state, q', y,
            encodeHead_cell_self hidx_eq, htr, rfl,
            encodeHead_cell_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
            encodeHead_cell_self (by simp [iR]; omega)⟩
        · intro j hjL hjR
          have hneL : j.val ≠ idx.val := fun h => hjL (Fin.ext h)
          have hneR : j.val ≠ iR.val := fun h => hjR (Fin.ext h)
          rw [getElem_encodeConfig, getElem_encodeConfig]
          simp only [NLBA.moveInterior, updateTape_ne _ hjL]
          congr 1
          have hneR' : j.val ≠ idx.val + 1 := by simpa [iR] using hneR
          rw [encodeHead_cell_ne h0 hR (by omega),
            encodeHead_cell_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]

/-- Phase 3 completeness: from any accepting encoded configuration `encodeSentential w c`,
`nlbaToCSG M` cleans all cells and derives `w.map GSym.terminal`. -/
theorem nlbaToCSG_cleanup {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (w : List T) (hw : w ≠ [])
    (c : LBAConfig Q Γ w.length) (hacc : M.accept c.state = true) :
    (nlbaToCSG M).toPSGrammar.Derives (encodeSentential w c) (w.map .terminal) := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  have ruleStep : ∀ kr : KurodaRule T (NLBANT Q Γ T), isNLBARule M kr →
      (nlbaToCSG M).toPSGrammar.DerivesStep kr.toPSRule.lhs kr.toPSRule.rhs :=
    fun kr hkr => PSGrammar.derivesStep_of_mem
      (List.mem_map.mpr ⟨kr, (mem_nlbaToCSG_rules M kr).mpr hkr, rfl⟩)
  -- Find the cell carrying the head `c.state`
  have hhead_cell : ∃ (idx : Fin w.length) (hl : HeadLoc Q),
      ((encodeConfig w c)[idx.val]'(by simp)).head = some hl ∧ hl.state = c.state := by
    by_cases h0 : c.head.val = 0
    · exact ⟨⟨0, hw_pos⟩, .onLeft c.state, by rw [getElem_encodeConfig]; exact encodeHead_zero_self h0 rfl, rfl⟩
    · by_cases hR : c.head.val = w.length + 1
      · exact ⟨⟨w.length - 1, by omega⟩, .onRight c.state,
          by rw [getElem_encodeConfig]; exact encodeHead_right_self hR (by dsimp; omega), rfl⟩
      · exact ⟨⟨c.head.val - 1, by omega⟩, .onCell c.state,
          by rw [getElem_encodeConfig]; exact encodeHead_cell_self (by dsimp; omega), rfl⟩
  obtain ⟨idx, hl, hhd, hst⟩ := hhead_cell
  -- Step 3a: trigger `cell → clean` at `idx`
  let cells := encodeConfig w c
  let leftC := cells.take idx.val
  let rightC := cells.drop (idx.val + 1)
  have hsplit_cells : cells = leftC ++ [cells[idx.val]'(by simp [cells])] ++ rightC := by
    have hi : idx.val < cells.length := by simp [cells]
    have h1 : cells.take (idx.val + 1) = leftC ++ [cells[idx.val]'hi] :=
      List.take_succ_eq_append_getElem hi
    calc cells = cells.take (idx.val + 1) ++ rightC := (List.take_append_drop _ _).symm
      _ = leftC ++ [cells[idx.val]'hi] ++ rightC := by rw [h1]
  have htrig : (nlbaToCSG M).toPSGrammar.DerivesStep (encodeSentential w c)
      (leftC.map (fun tc => .nonterminal (.cell tc)) ++
        [.nonterminal (.clean (cells[idx.val]'(by simp [cells])).orig)] ++
        rightC.map (fun tc => .nonterminal (.cell tc))) := by
    have hs := ((ruleStep (.unit (.cell (cells[idx.val]'(by simp [cells])))
      (.clean (cells[idx.val]'(by simp [cells])).orig))
      (by simp [isNLBARule]; exact ⟨hl, hhd, by rw [hst]; exact hacc⟩)).append_left
      (leftC.map (fun tc => .nonterminal (.cell tc)))).append_right
      (rightC.map (fun tc => .nonterminal (.cell tc)))
    have hL : encodeSentential w c = leftC.map (fun tc => .nonterminal (.cell tc)) ++
        [.nonterminal (.cell (cells[idx.val]'(by simp [cells])))] ++
        rightC.map (fun tc => .nonterminal (.cell tc)) := by
      unfold encodeSentential
      conv_lhs => rw [show encodeConfig w c = cells from rfl, hsplit_cells]
      simp [List.map_append]
    rw [hL]
    simpa [KurodaRule.toPSRule] using hs
  -- Step 3b: spread `clean` leftward across `leftC`
  have hspreadL : ∀ (ls : List (TrackCell Q Γ T)) (a : T),
      (nlbaToCSG M).toPSGrammar.Derives
        (ls.map (fun tc => .nonterminal (.cell tc)) ++ [.nonterminal (.clean a)])
        (ls.map (fun tc => .nonterminal (.clean tc.orig)) ++ [.nonterminal (.clean a)]) := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => intro _; exact .refl
    | append_singleton ls' tc ih =>
      intro a
      have hs := (ruleStep (.swap (.cell tc) (.clean a) (.clean tc.orig) (.clean a))
        (by simp [isNLBARule])).append_left (ls'.map (fun c => .nonterminal (.cell c)))
      have hrest := (ih tc.orig).append_right [.nonterminal (.clean a)]
      exact .head (by simpa [KurodaRule.toPSRule, List.map_append, List.append_assoc] using hs)
        (by simpa [List.map_append, List.append_assoc] using hrest)
  -- Step 3c: spread `clean` rightward across `rightC`
  have hspreadR : ∀ (rs : List (TrackCell Q Γ T)) (a : T),
      (nlbaToCSG M).toPSGrammar.Derives
        ([.nonterminal (.clean a)] ++ rs.map (fun tc => .nonterminal (.cell tc)))
        ([.nonterminal (.clean a)] ++ rs.map (fun tc => .nonterminal (.clean tc.orig))) := by
    intro rs
    induction rs with
    | nil => intro _; exact .refl
    | cons tc rs' ih =>
      intro a
      have hs := (ruleStep (.swap (.clean a) (.cell tc) (.clean a) (.clean tc.orig))
        (by simp [isNLBARule])).append_right (rs'.map (fun c => .nonterminal (.cell c)))
      have hrest := (ih tc.orig).append_left [.nonterminal (.clean a)]
      exact .head (by simpa [KurodaRule.toPSRule, List.append_assoc] using hs)
        (by simpa [List.append_assoc] using hrest)
  -- Step 3d: convert every `clean a` to `terminal a`
  have hterm : ∀ v : List T,
      (nlbaToCSG M).toPSGrammar.Derives
        (v.map (fun a => .nonterminal (.clean a))) (v.map .terminal) := by
    intro v
    induction v with
    | nil => exact .refl
    | cons a vs ih =>
      have hs := (ruleStep (.term (.clean a) a) (by simp [isNLBARule])).append_right
        (vs.map (fun b => .nonterminal (.clean b)))
      exact .head (by simpa [KurodaRule.toPSRule] using hs)
        (by simpa using ih.append_left [.terminal a])
  have hL_der := (hspreadL leftC (cells[idx.val]'(by simp [cells])).orig).append_right
    (rightC.map (fun tc => .nonterminal (.cell tc)))
  have hR_der := (hspreadR rightC (cells[idx.val]'(by simp [cells])).orig).append_left
    (leftC.map (fun tc => .nonterminal (.clean tc.orig)))
  have hall_clean :
      leftC.map (fun tc => GSym.nonterminal (T := T) (NLBANT.clean (Q := Q) (Γ := Γ) tc.orig)) ++
      ([GSym.nonterminal (T := T) (.clean (cells[idx.val]'(by simp [cells])).orig)] ++
        rightC.map (fun tc => GSym.nonterminal (T := T) (.clean tc.orig))) =
      w.map (fun a => GSym.nonterminal (T := T) (.clean a)) := by
    have hmap_w : w = (leftC ++ [cells[idx.val]'(by simp [cells])] ++ rightC).map TrackCell.orig := by
      rw [← hsplit_cells]
      exact (map_orig_encodeConfig w c).symm
    conv_rhs => rw [hmap_w]
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  have hstep123 : (nlbaToCSG M).toPSGrammar.Derives (encodeSentential w c)
      (w.map (fun a => GSym.nonterminal (T := T) (.clean a))) := by
    refine .head htrig (hL_der.trans ?_)
    have hrew : (leftC.map (fun tc => GSym.nonterminal (T := T) (NLBANT.clean (Q := Q) (Γ := Γ) tc.orig)) ++
        [GSym.nonterminal (T := T) (.clean (cells[idx.val]'(by simp [cells])).orig)]) ++
        rightC.map (fun tc => GSym.nonterminal (T := T) (.cell tc)) =
        leftC.map (fun tc => GSym.nonterminal (T := T) (.clean tc.orig)) ++
        ([GSym.nonterminal (T := T) (.clean (cells[idx.val]'(by simp [cells])).orig)] ++
          rightC.map (fun tc => GSym.nonterminal (T := T) (.cell tc))) := by simp [List.append_assoc]
    rw [hrew, ← hall_clean]
    exact hR_der
  exact hstep123.trans (hterm w)

/-- **Completeness of `nlbaToCSG`:** Every word in `M.lang` is generated by `nlbaToCSG M`. -/
theorem nlbaToCSG_complete {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) (w : List T)
    (hw : w ∈ M.lang) : w ∈ (nlbaToCSG M).lang := by
  rcases hw with ⟨hne, c, hreach, hacc⟩
  have hgen := nlbaToCSG_gen M w hne
  have hsim : ∀ c', M.Reaches w.length (M.initConfig w) c' →
      (nlbaToCSG M).toPSGrammar.Derives
        (encodeSentential w (M.initConfig w)) (encodeSentential w c') := by
    intro c' hr
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (nlbaToCSG_sim_step M w hne hstep)
  exact (hgen.trans (hsim c hreach)).trans (nlbaToCSG_cleanup M w hne c hacc)

/-- **Exact Reverse Simulation Theorem (`nlbaToCSG_lang_eq`):**
The Kuroda Normal Form grammar `nlbaToCSG M` generates the exact nonempty-word language
`M.lang` of the `NLBA` `M`. -/
theorem nlbaToCSG_lang_eq {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    [Fintype T] [DecidableEq T] (M : NLBA Q Γ T) :
    (nlbaToCSG M).lang = M.lang := by
  ext w
  exact ⟨nlbaToCSG_sound M w, nlbaToCSG_complete M w⟩

/-- **Reverse Kuroda Theorem (`kuroda64_nlba_to_kuroda_nf`):** Every `NLBA` language is
generated by a Kuroda Normal Form grammar. -/
theorem kuroda64_nlba_to_kuroda_nf {T : Type} [Fintype T] [DecidableEq T] {L : Set (List T)}
    (h : IsNLBALang L) : IsKurodaNFLang L := by
  obtain ⟨Q, Γ, hFQ, hDQ, hFΓ, hDΓ, M, rfl⟩ := h
  exact ⟨NLBANT Q Γ T, inferInstance, inferInstance, nlbaToCSG M, nlbaToCSG_lang_eq M⟩

/-- **Reverse Kuroda Theorem (`kuroda64_nlba_to_csg`, Kuroda 1964, Theorem 2):**
Every `NLBA` language over a finite alphabet `T` is generated by a Context-Sensitive Grammar. -/
theorem kuroda64_nlba_to_csg {T : Type} [Fintype T] [DecidableEq T] {L : Set (List T)}
    (h : IsNLBALang L) : IsCSL L :=
  (kuroda64_csg_iff_kuroda_nf L).mpr (kuroda64_nlba_to_kuroda_nf h)

/-! ## Section 2: Flagship Theorem 1 (`CSG = Monotonic = KurodaNF = NLBA`) & Decidability -/

/-- **Flagship Theorem 1 (`kuroda64_csg_eq_nlba`, Kuroda 1964, Theorems 1–2):**
Over any finite alphabet `T`, a nonempty-word language is generated by a Context-Sensitive
Grammar iff it is generated by a Monotonic Grammar iff it is generated by a Kuroda Normal
Form Grammar iff it is accepted by a Nondeterministic Linear-Bounded Automaton. -/
theorem kuroda64_csg_eq_nlba {T : Type} [Fintype T] [DecidableEq T] (L : Set (List T)) :
    (IsCSL L ↔ IsMonotonicLang L) ∧
    (IsMonotonicLang L ↔ IsKurodaNFLang L) ∧
    (IsKurodaNFLang L ↔ IsNLBALang L) ∧
    (IsCSL L ↔ IsNLBALang L) := by
  have h1 := kuroda64_csg_iff_monotonic L
  have h2 := kuroda64_monotonic_iff_kuroda_nf L
  have h3 : IsKurodaNFLang L ↔ IsNLBALang L :=
    ⟨kuroda64_kuroda_nf_to_nlba, kuroda64_nlba_to_kuroda_nf⟩
  exact ⟨h1, h2, h3, h1.trans (h2.trans h3)⟩

/-- One BFS expansion step on a `Finset` of `LBAConfig`s. -/
def stepFrontier {Q Γ T : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NLBA Q Γ T) (n : ℕ) (S : Finset (LBAConfig Q Γ n)) : Finset (LBAConfig Q Γ n) :=
  S ∪ S.biUnion (fun c => (M.nextConfigs n c).toFinset)

/-- Bounded BFS reachability set: `Fintype.card (LBAConfig Q Γ w.length)` iterations of
`stepFrontier` from `{M.initConfig w}`. -/
def reachFinset {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : NLBA Q Γ T) (w : List T) : Finset (LBAConfig Q Γ w.length) :=
  (stepFrontier M w.length)^[Fintype.card (LBAConfig Q Γ w.length)] {M.initConfig w}

/-- Computable Boolean membership decider for an `NLBA` via bounded BFS over the finite
configuration graph of cardinality `|Q| · (|w| + 2) · |Γ|^{|w|}`. -/
def decideAcceptsBool {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : NLBA Q Γ T) (w : List T) : Bool :=
  decide (∃ c ∈ reachFinset M w, M.accept c.state = true)

/-- Exact characterization of `(stepFrontier M n)^[k] {c₀}`: contains precisely configurations
reachable from `c₀` in at most `k` steps. -/
theorem mem_stepFrontier_iterate {Q Γ T : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NLBA Q Γ T) (n : ℕ) (c₀ : LBAConfig Q Γ n) :
    ∀ k c, c ∈ (stepFrontier M n)^[k] {c₀} ↔ ∃ m ≤ k, M.ReachIn n m c₀ c
  | 0, c => by
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, .zero _⟩
    · rintro ⟨_, rfl, hr⟩; cases hr; rfl
  | k + 1, c => by
    rw [Function.iterate_succ_apply']
    simp only [stepFrontier, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    rw [mem_stepFrontier_iterate M n c₀ k]
    constructor
    · rintro (⟨m, hm, hr⟩ | ⟨mid, hmid, hstep⟩)
      · exact ⟨m, by omega, hr⟩
      · obtain ⟨m, hm, hr⟩ := (mem_stepFrontier_iterate M n c₀ k mid).mp hmid
        exact ⟨m + 1, by omega, hr.trans (.step hstep (.zero _))⟩
    · rintro ⟨m, hm, hr⟩
      by_cases hmk : m ≤ k
      · exact Or.inl ⟨m, hmk, hr⟩
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        -- Split off the last step of `hr : M.ReachIn n (k + 1) c₀ c`
        have hsplit : ∀ {r : ℕ} {a b : LBAConfig Q Γ n},
            M.ReachIn n (r + 1) a b → ∃ mid, M.ReachIn n r a mid ∧ M.Step n mid b := by
          intro r
          induction r with
          | zero =>
            intro a b h
            cases h with
            | step hs h0 => cases h0; exact ⟨a, .zero a, hs⟩
          | succ r' ih =>
            intro a b h
            cases h with
            | step hs hrest =>
              obtain ⟨mid, h1, h2⟩ := ih hrest
              exact ⟨mid, .step hs h1, h2⟩
        obtain ⟨mid, hr', hst⟩ := hsplit hr
        exact Or.inr ⟨mid, (mem_stepFrontier_iterate M n c₀ k mid).mpr ⟨k, le_rfl, hr'⟩, hst⟩

/-- Path vertex indexing for a `k`-step `NLBA` computation `M.ReachIn n k c₁ c₂`. -/
theorem reachIn_path_vertices {Q Γ T : Type} (M : NLBA Q Γ T) (n : ℕ) :
    ∀ {k : ℕ} {c₁ c₂ : LBAConfig Q Γ n}, M.ReachIn n k c₁ c₂ →
      ∃ f : Fin (k + 1) → LBAConfig Q Γ n,
        f ⟨0, by omega⟩ = c₁ ∧ f ⟨k, by omega⟩ = c₂ ∧
        ∀ i j : Fin (k + 1), i.val ≤ j.val → M.ReachIn n (j.val - i.val) (f i) (f j)
  | 0, c₁, c₂, h => by
    cases h
    refine ⟨fun _ => c₁, rfl, rfl, fun i j _ => ?_⟩
    have h0 : j.val - i.val = 0 := by omega
    rw [h0]; exact .zero c₁
  | k + 1, c₁, c₂, h => by
    cases h with
    | step hs hrest =>
      obtain ⟨f', hf0, hfk, hseg⟩ := reachIn_path_vertices M n hrest
      let f : Fin (k + 2) → LBAConfig Q Γ n := fun i =>
        if h : i.val = 0 then c₁ else f' ⟨i.val - 1, by omega⟩
      refine ⟨f, by simp [f], by simp [f, hfk], fun i j hij => ?_⟩
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · simp only [f, hi0, hj0, ↓reduceDIte, Nat.sub_self]; exact .zero c₁
        · have hj_pos : 1 ≤ j.val := by omega
          have hsub : j.val - i.val = (j.val - 1) + 1 := by omega
          rw [hsub]
          simp only [f, hi0, hj0, ↓reduceDIte]
          have hseg' := hseg ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp)
          simp only [Nat.sub_zero, hf0] at hseg'
          exact .step hs hseg'
      · have hj0 : j.val ≠ 0 := by omega
        simp only [f, hi0, hj0, ↓reduceDIte]
        have hsub : j.val - i.val = (j.val - 1) - (i.val - 1) := by omega
        rw [hsub]
        exact hseg ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)

/-- **Pigeonhole Short-Path Bound:** Any reachable configuration of an `NLBA` is reachable in
strictly fewer than `Fintype.card (LBAConfig Q Γ n)` (hence at most `card`) steps! -/
theorem reaches_iff_reachIn_le_card {Q Γ T : Type} [Fintype Q] [Fintype Γ]
    (M : NLBA Q Γ T) (n : ℕ) (c₁ c₂ : LBAConfig Q Γ n) :
    M.Reaches n c₁ c₂ ↔ ∃ m ≤ Fintype.card (LBAConfig Q Γ n), M.ReachIn n m c₁ c₂ := by
  constructor
  · intro hr
    obtain ⟨k, hk⟩ := NLBA.reaches_iff_exists_reachIn.mp hr
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hle : k ≤ Fintype.card (LBAConfig Q Γ n)
      · exact ⟨k, hle, hk⟩
      · obtain ⟨f, hf0, hfk, hseg⟩ := reachIn_path_vertices M n hk
        have hlt : Fintype.card (LBAConfig Q Γ n) < Fintype.card (Fin (k + 1)) := by
          simp; omega
        obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt_ij | hgt_ij
        · have h1 := hseg ⟨0, by omega⟩ i (by simp)
          have h2 := hseg j ⟨k, by omega⟩ (by dsimp; omega)
          simp only [Nat.sub_zero, hf0, hfk] at h1 h2
          rw [← hfij] at h2
          exact ih (i.val + (k - j.val)) (by omega) (h1.trans h2)
        · have h1 := hseg ⟨0, by omega⟩ j (by simp)
          have h2 := hseg i ⟨k, by omega⟩ (by dsimp; omega)
          simp only [Nat.sub_zero, hf0, hfk] at h1 h2
          rw [hfij] at h2
          exact ih (j.val + (k - i.val)) (by omega) (h1.trans h2)
  · rintro ⟨_, _, hk⟩
    exact hk.toReaches

/-- Correctness of the computable BFS decider `decideAcceptsBool`. -/
theorem decideAcceptsBool_iff {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : NLBA Q Γ T) (w : List T) :
    decideAcceptsBool M w = true ↔ M.accepts w := by
  unfold decideAcceptsBool reachFinset NLBA.accepts
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hacc⟩
    obtain ⟨m, _, hr⟩ := (mem_stepFrontier_iterate M w.length (M.initConfig w) _ c).mp hc
    exact ⟨c, hr.toReaches, hacc⟩
  · rintro ⟨c, hr, hacc⟩
    obtain ⟨m, hm, hrm⟩ := (reaches_iff_reachIn_le_card M w.length _ c).mp hr
    exact ⟨c, (mem_stepFrontier_iterate M w.length (M.initConfig w) _ c).mpr ⟨m, hm, hrm⟩, hacc⟩

/-- Computable `DecidablePred` for `NLBA` acceptance. -/
@[instance_reducible]
def kuroda64_nlba_decidable {Q Γ T : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : NLBA Q Γ T) : DecidablePred M.accepts :=
  fun w => decidable_of_iff (decideAcceptsBool M w = true) (decideAcceptsBool_iff M w)

/-- **Computable CSG Membership Decidability (`kuroda64_csg_membership_decidable`):**
Every Kuroda Normal Form grammar (and hence every context-sensitive / monotonic grammar) has
a computable membership decider via bounded BFS over `csgToNLBA G`'s finite configuration
graph of cardinality `|Q| · (|w| + 2) · |Γ|^{|w|}`. -/
@[instance_reducible]
def kuroda64_csg_membership_decidable {T N : Type} [Fintype T] [DecidableEq T]
    [Fintype N] [DecidableEq N] (G : KurodaNFGrammar T N) : DecidablePred G.lang :=
  fun w =>
    letI : Decidable ((csgToNLBA G).accepts w) := kuroda64_nlba_decidable (csgToNLBA G) w
    decidable_of_iff ((csgToNLBA G).accepts w) (csgToNLBA_accepts_iff G w)

end NLBAToCSG

/-! ## Section 3: Explicit `{ a^n b^n c^n | n ≥ 1 }` Grammar and Kernel-Verified Witnesses -/

section AnBnCn

/-- Three-letter terminal alphabet `{a, b, c}` for the classic non-context-free CSL. -/
inductive ABC where
  -- Symbol `a`.
  | a : ABC
  -- Symbol `b`.
  | b : ABC
  -- Symbol `c`.
  | c : ABC
  deriving DecidableEq, Repr

/-- Equivalence proving finiteness of `ABC`. -/
def ABC.equivFin3 : ABC ≃ Fin 3 where
  toFun
    | .a => ⟨0, by omega⟩
    | .b => ⟨1, by omega⟩
    | .c => ⟨2, by omega⟩
  invFun i := match i.val with
    | 0 => .a
    | 1 => .b
    | _ => .c
  left_inv x := by cases x <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

instance : Fintype ABC := Fintype.ofEquiv (Fin 3) ABC.equivFin3.symm

/-- Canonical language `{ a^n b^n c^n | n ≥ 1 }` over `ABC`. -/
def anbncn : Language ABC :=
  { w : List ABC | ∃ n : ℕ, 1 ≤ n ∧
      w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c }

/-- Nonterminals for the explicit 13-rule Kuroda Normal Form grammar generating `anbncn`. -/
inductive AnBnCnNT where
  -- Start symbol `S`.
  | S : AnBnCnNT
  -- Uncommitted `a`-generator `A`.
  | A : AnBnCnNT
  -- Unsorted `b`-symbol `B`.
  | B : AnBnCnNT
  -- Unsorted `c`-symbol `C`.
  | C : AnBnCnNT
  -- Pair generator `Y → B C`.
  | Y : AnBnCnNT
  -- Recursion helper `Z → S Y`.
  | Z : AnBnCnNT
  -- Locked terminal-ready `a` (`Ta`).
  | Ta : AnBnCnNT
  -- Locked terminal-ready `b` (`Tb`).
  | Tb : AnBnCnNT
  -- Locked terminal-ready `c` (`Tc`).
  | Tc : AnBnCnNT
  deriving DecidableEq, Repr

/-- Equivalence proving finiteness of `AnBnCnNT`. -/
def AnBnCnNT.equivFin9 : AnBnCnNT ≃ Fin 9 where
  toFun
    | .S => ⟨0, by omega⟩
    | .A => ⟨1, by omega⟩
    | .B => ⟨2, by omega⟩
    | .C => ⟨3, by omega⟩
    | .Y => ⟨4, by omega⟩
    | .Z => ⟨5, by omega⟩
    | .Ta => ⟨6, by omega⟩
    | .Tb => ⟨7, by omega⟩
    | .Tc => ⟨8, by omega⟩
  invFun i := match i.val with
    | 0 => .S
    | 1 => .A
    | 2 => .B
    | 3 => .C
    | 4 => .Y
    | 5 => .Z
    | 6 => .Ta
    | 7 => .Tb
    | _ => .Tc
  left_inv x := by cases x <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl

instance : Fintype AnBnCnNT := Fintype.ofEquiv (Fin 9) AnBnCnNT.equivFin9.symm

/-- Explicit 13-rule Kuroda Normal Form grammar generating `{ a^n b^n c^n | n ≥ 1 }`:
`S → A Y | A Z`, `Z → S Y`, `Y → B C`, `C B → B C`, `A → Ta`,
`Ta B → Ta Tb`, `Tb B → Tb Tb`, `Tb C → Tb Tc`, `Tc C → Tc Tc`,
`Ta → a`, `Tb → b`, `Tc → c`. -/
def anbncnCSG : KurodaNFGrammar ABC AnBnCnNT where
  start := .S
  rules := [
    .bin .S .A .Y,
    .bin .S .A .Z,
    .bin .Z .S .Y,
    .bin .Y .B .C,
    .swap .C .B .B .C,
    .unit .A .Ta,
    .swap .Ta .B .Ta .Tb,
    .swap .Tb .B .Tb .Tb,
    .swap .Tb .C .Tb .Tc,
    .swap .Tc .C .Tc .Tc,
    .term .Ta .a,
    .term .Tb .b,
    .term .Tc .c
  ]

/-- Indicator of the `a`-family `{A, Ta, a}` for count-balance soundness. -/
def isAFam : GSym ABC AnBnCnNT → Bool
  | .nonterminal .A | .nonterminal .Ta | .terminal .a => true
  | _ => false

/-- Indicator of the `b/YZ`-family `{Y, Z, B, Tb, b}` for count-balance soundness. -/
def isBYZFam : GSym ABC AnBnCnNT → Bool
  | .nonterminal .Y | .nonterminal .Z | .nonterminal .B
  | .nonterminal .Tb | .terminal .b => true
  | _ => false

/-- Indicator of the `b`-family `{B, Tb, b}` for count-balance soundness. -/
def isBFam : GSym ABC AnBnCnNT → Bool
  | .nonterminal .B | .nonterminal .Tb | .terminal .b => true
  | _ => false

/-- Indicator of the `c`-family `{C, Tc, c}` for count-balance soundness. -/
def isCFam : GSym ABC AnBnCnNT → Bool
  | .nonterminal .C | .nonterminal .Tc | .terminal .c => true
  | _ => false

/-- Indicator of active generator symbols `{S, Z}`. -/
def isSZ : GSym ABC AnBnCnNT → Bool
  | .nonterminal .S | .nonterminal .Z => true
  | _ => false

/-- Three-tier order (`0` for `{A, Ta, a}`, `1` for `{S, Z}`, `2` for everything else). -/
def anbncnTier : GSym ABC AnBnCnNT → ℕ
  | .nonterminal .A | .nonterminal .Ta | .terminal .a => 0
  | .nonterminal .S | .nonterminal .Z => 1
  | _ => 2

/-- Symbols in `{S, Z, Y, C, Tc, c}` that may never precede `{Tb, b}`. -/
def isCBlock : GSym ABC AnBnCnNT → Bool
  | .nonterminal .S | .nonterminal .Z | .nonterminal .Y
  | .nonterminal .C | .nonterminal .Tc | .terminal .c => true
  | _ => false

/-- Locked `b`-output symbols `{Tb, b}`. -/
def isBOut : GSym ABC AnBnCnNT → Bool
  | .nonterminal .Tb | .terminal .b => true
  | _ => false

/-- Combined inductive invariant satisfied by every sentential form derived by `anbncnCSG`. -/
def AnBnCnInv (s : List (GSym ABC AnBnCnNT)) : Prop :=
  s ≠ [] ∧
  s.countP isAFam = s.countP isBYZFam ∧
  s.countP isBFam = s.countP isCFam ∧
  s.countP isSZ ≤ 1 ∧
  s.Pairwise (fun x y => anbncnTier x ≤ anbncnTier y) ∧
  s.Pairwise (fun x y => isCBlock x = true → isBOut y = false)

/-- Helper: `List.Pairwise` across `p ++ m ++ q` when replacing `m` by `m'`. -/
theorem pairwise_replace {α : Type} {R : α → α → Prop} {p m m' q : List α}
    (hpq : (p ++ m ++ q).Pairwise R)
    (hm' : m'.Pairwise R)
    (hpm' : ∀ x ∈ p, ∀ y ∈ m', R x y)
    (hm'q : ∀ x ∈ m', ∀ y ∈ q, R x y) :
    (p ++ m' ++ q).Pairwise R := by
  rw [List.append_assoc, List.pairwise_append] at hpq ⊢
  rw [List.pairwise_append] at hpq ⊢
  refine ⟨hpq.1, ⟨hm', hpq.2.1.2.1, hm'q⟩, ?_⟩
  intro x hx y hy
  rcases List.mem_append.mp hy with hy' | hy'
  · exact hpm' x hx y hy'
  · exact hpq.2.2 x hx y (List.mem_append_right m hy')

/-- Equivalence proving finiteness of `GSym ABC AnBnCnNT`. -/
def anbncnSymEquiv : GSym ABC AnBnCnNT ≃ ABC ⊕ AnBnCnNT where
  toFun
    | .terminal t => .inl t
    | .nonterminal nt => .inr nt
  invFun
    | .inl t => .terminal t
    | .inr nt => .nonterminal nt
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (GSym ABC AnBnCnNT) := Fintype.ofEquiv _ anbncnSymEquiv.symm

/-- Every single derivation step of `anbncnCSG` preserves `AnBnCnInv`. -/
theorem anbncnInv_step {u v : List (GSym ABC AnBnCnNT)}
    (hu : AnBnCnInv u) (hstep : anbncnCSG.toPSGrammar.DerivesStep u v) : AnBnCnInv v := by
  rcases hu with ⟨_, hAB, hBC, hSZ, hTier, hNoBad⟩
  rcases hstep with ⟨pr, hpr, p, q, rfl, rfl⟩
  rcases List.mem_map.mp hpr with ⟨kr, hkr, rfl⟩
  simp only [anbncnCSG, List.mem_cons, List.not_mem_nil, or_false] at hkr
  have hrule_basic :
      kr.toPSRule.rhs ≠ [] ∧
      kr.toPSRule.lhs.countP isAFam + kr.toPSRule.rhs.countP isBYZFam =
        kr.toPSRule.lhs.countP isBYZFam + kr.toPSRule.rhs.countP isAFam ∧
      kr.toPSRule.lhs.countP isBFam + kr.toPSRule.rhs.countP isCFam =
        kr.toPSRule.lhs.countP isCFam + kr.toPSRule.rhs.countP isBFam ∧
      kr.toPSRule.rhs.countP isSZ ≤ kr.toPSRule.lhs.countP isSZ ∧
      kr.toPSRule.rhs.Pairwise (fun x y => anbncnTier x ≤ anbncnTier y) ∧
      kr.toPSRule.rhs.Pairwise (fun x y => isCBlock x = true → isBOut y = false) := by
    rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hr_pT : ∀ x : GSym ABC AnBnCnNT,
      (∀ z ∈ kr.toPSRule.lhs, anbncnTier x ≤ anbncnTier z) →
      (kr.toPSRule.lhs.countP isSZ = 1 → isSZ x = false) →
      ∀ y ∈ kr.toPSRule.rhs, anbncnTier x ≤ anbncnTier y := by
    intro x
    rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x with
      | terminal t => cases t <;> decide
      | nonterminal nt => cases nt <;> decide
  have hr_sT : ∀ y : GSym ABC AnBnCnNT,
      (∀ z ∈ kr.toPSRule.lhs, anbncnTier z ≤ anbncnTier y) →
      (kr.toPSRule.lhs.countP isSZ = 1 → isSZ y = false) →
      ∀ x ∈ kr.toPSRule.rhs, anbncnTier x ≤ anbncnTier y := by
    intro y
    rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases y with
      | terminal t => cases t <;> decide
      | nonterminal nt => cases nt <;> decide
  have hr_pB : ∀ x : GSym ABC AnBnCnNT,
      (∀ z ∈ kr.toPSRule.lhs, anbncnTier x ≤ anbncnTier z) →
      (∀ z ∈ kr.toPSRule.lhs, isCBlock x = true → isBOut z = false) →
      ∀ y ∈ kr.toPSRule.rhs, isCBlock x = true → isBOut y = false := by
    intro x
    rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x with
      | terminal t => cases t <;> decide
      | nonterminal nt => cases nt <;> decide
  have hr_sB : ∀ y : GSym ABC AnBnCnNT,
      (∀ z ∈ kr.toPSRule.lhs, isCBlock z = true → isBOut y = false) →
      ∀ x ∈ kr.toPSRule.rhs, isCBlock x = true → isBOut y = false := by
    intro y
    rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases y with
      | terminal t => cases t <;> decide
      | nonterminal nt => cases nt <;> decide
  rcases hrule_basic with ⟨hr_ne, hr_AB, hr_BC, hr_SZ, hr_T, hr_B⟩
  simp only [List.countP_append] at hAB hBC hSZ
  have hne' : p ++ kr.toPSRule.rhs ++ q ≠ [] := by
    intro h; simp only [List.append_eq_nil_iff] at h; exact hr_ne h.1.2
  have hAB' : (p ++ kr.toPSRule.rhs ++ q).countP isAFam =
      (p ++ kr.toPSRule.rhs ++ q).countP isBYZFam := by simp only [List.countP_append]; omega
  have hBC' : (p ++ kr.toPSRule.rhs ++ q).countP isBFam =
      (p ++ kr.toPSRule.rhs ++ q).countP isCFam := by simp only [List.countP_append]; omega
  have hSZ' : (p ++ kr.toPSRule.rhs ++ q).countP isSZ ≤ 1 := by
    simp only [List.countP_append]; omega
  have hTier_split :
      (∀ x ∈ p, ∀ y ∈ kr.toPSRule.lhs, anbncnTier x ≤ anbncnTier y) ∧
      (∀ x ∈ kr.toPSRule.lhs, ∀ y ∈ q, anbncnTier x ≤ anbncnTier y) := by
    have hP := hTier
    rw [List.append_assoc, List.pairwise_append] at hP
    rw [List.pairwise_append] at hP
    exact ⟨fun x hx y hy => hP.2.2 x hx y (List.mem_append_left q hy), hP.2.1.2.2⟩
  have hBad_split :
      (∀ x ∈ p, ∀ y ∈ kr.toPSRule.lhs, isCBlock x = true → isBOut y = false) ∧
      (∀ x ∈ kr.toPSRule.lhs, ∀ y ∈ q, isCBlock x = true → isBOut y = false) := by
    have hP := hNoBad
    rw [List.append_assoc, List.pairwise_append] at hP
    rw [List.pairwise_append] at hP
    exact ⟨fun x hx y hy => hP.2.2 x hx y (List.mem_append_left q hy), hP.2.1.2.2⟩
  have hSZ_zero : kr.toPSRule.lhs.countP isSZ = 1 →
      (∀ x ∈ p, isSZ x = false) ∧ (∀ y ∈ q, isSZ y = false) := by
    intro h1
    have hp0 : p.countP isSZ = 0 := by omega
    have hq0 : q.countP isSZ = 0 := by omega
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · by_contra h; simp only [Bool.not_eq_false] at h
      have := List.countP_pos_iff.mpr ⟨x, hx, h⟩; omega
    · by_contra h; simp only [Bool.not_eq_false] at h
      have := List.countP_pos_iff.mpr ⟨y, hy, h⟩; omega
  exact ⟨hne', hAB', hBC', hSZ',
    pairwise_replace hTier hr_T
      (fun x hx y hy => hr_pT x (hTier_split.1 x hx) (fun h1 => (hSZ_zero h1).1 x hx) y hy)
      (fun x hx y hy => hr_sT y (fun z hz => hTier_split.2 z hz y hy)
        (fun h1 => (hSZ_zero h1).2 y hy) x hx),
    pairwise_replace hNoBad hr_B
      (fun x hx y hy => hr_pB x (hTier_split.1 x hx) (hBad_split.1 x hx) y hy)
      (fun x hx y hy => hr_sB y (fun z hz => hBad_split.2 z hz y hy) x hx)⟩

/-- Any list over `ABC` with all `a`s before `b`s and `c`s, and all `b`s before `c`s, equals
`a^{count a} b^{count b} c^{count c}`. -/
theorem abc_sorted_eq_replicate (w : List ABC)
    (h1 : w.Pairwise (fun x y => ABC.equivFin3 x ≤ ABC.equivFin3 y)) :
    w = List.replicate (w.count .a) .a ++ List.replicate (w.count .b) .b ++
      List.replicate (w.count .c) .c := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h1
    have hxs := ih h1.2
    cases x with
    | a =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : ABC.a ≠ .b),
        List.count_cons_of_ne (by decide : ABC.a ≠ .c), List.replicate_succ, List.cons_append]
      exact congrArg (.a :: ·) hxs
    | b =>
      have hnoA : xs.count .a = 0 := by
        rw [List.count_eq_zero]
        intro hmem; have := h1.1 .a hmem; exact absurd this (by decide)
      simp only [List.count_cons_of_ne (by decide : ABC.b ≠ .a), List.count_cons_self,
        List.count_cons_of_ne (by decide : ABC.b ≠ .c), hnoA, List.replicate_zero,
        List.nil_append, List.replicate_succ, List.cons_append]
      rw [hnoA] at hxs
      simpa using congrArg (.b :: ·) hxs
    | c =>
      have hnoA : xs.count .a = 0 := by
        rw [List.count_eq_zero]
        intro hmem; have := h1.1 .a hmem; exact absurd this (by decide)
      have hnoB : xs.count .b = 0 := by
        rw [List.count_eq_zero]
        intro hmem; have := h1.1 .b hmem; exact absurd this (by decide)
      simp only [List.count_cons_of_ne (by decide : ABC.c ≠ .a),
        List.count_cons_of_ne (by decide : ABC.c ≠ .b), List.count_cons_self,
        hnoA, hnoB, List.replicate_zero, List.nil_append, List.replicate_succ]
      rw [hnoA, hnoB] at hxs
      simpa using congrArg (.c :: ·) hxs

/-- Helper: bubble-sorting `C`s past `B`s using the rule `C B → B C`. -/
theorem anbncnCSG_bubble_sort (k : ℕ) :
    anbncnCSG.toPSGrammar.Derives
      (List.replicate k (.nonterminal .C) ++ [.nonterminal .B])
      ([.nonterminal .B] ++ List.replicate k (.nonterminal .C)) := by
  induction k with
  | zero => simp; exact .refl
  | succ k ih =>
    have hstep : anbncnCSG.toPSGrammar.DerivesStep
        (List.replicate k (.nonterminal .C) ++ [.nonterminal .C, .nonterminal .B])
        (List.replicate k (.nonterminal .C) ++ [.nonterminal .B, .nonterminal .C]) := by
      have hr : (KurodaRule.swap .C .B .B .C).toPSRule ∈ anbncnCSG.toPSGrammar.rules :=
        List.mem_map.mpr ⟨.swap .C .B .B .C, by simp [anbncnCSG], rfl⟩
      exact (PSGrammar.derivesStep_of_mem hr).append_left (List.replicate k (.nonterminal .C))
    have h1 : List.replicate (k + 1) (GSym.nonterminal (T := ABC) AnBnCnNT.C) ++
        [.nonterminal .B] =
        List.replicate k (.nonterminal .C) ++ [.nonterminal .C, .nonterminal .B] := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have h2 : List.replicate k (GSym.nonterminal (T := ABC) AnBnCnNT.C) ++
        [.nonterminal .B, .nonterminal .C] =
        (List.replicate k (.nonterminal .C) ++ [.nonterminal .B]) ++ [.nonterminal .C] := by
      simp [List.append_assoc]
    have h3 : ([GSym.nonterminal (T := ABC) AnBnCnNT.B] ++
        List.replicate k (.nonterminal .C)) ++ [.nonterminal .C] =
        [.nonterminal .B] ++ List.replicate (k + 1) (.nonterminal .C) := by
      rw [List.append_assoc, List.replicate_succ']
    rw [h1]
    exact .head hstep (by rw [h2, ← h3]; exact ih.append_right [.nonterminal .C])

/-- Helper: converting `Y^n` to `B^n C^n` in `anbncnCSG`. -/
theorem anbncnCSG_expand_Y (n : ℕ) :
    anbncnCSG.toPSGrammar.Derives
      (List.replicate n (.nonterminal .Y))
      (List.replicate n (.nonterminal .B) ++ List.replicate n (.nonterminal .C)) := by
  induction n with
  | zero => simp; exact .refl
  | succ n ih =>
    have hY : (KurodaRule.bin .Y .B .C).toPSRule ∈ anbncnCSG.toPSGrammar.rules :=
      List.mem_map.mpr ⟨.bin .Y .B .C, by simp [anbncnCSG], rfl⟩
    have h1 : anbncnCSG.toPSGrammar.Derives
        (List.replicate (n + 1) (.nonterminal .Y))
        (List.replicate n (.nonterminal .Y) ++ [.nonterminal .B, .nonterminal .C]) := by
      rw [List.replicate_succ']
      exact .single ((PSGrammar.derivesStep_of_mem hY).append_left _)
    have h2 : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .Y) ++ [.nonterminal .B, .nonterminal .C])
        ((List.replicate n (.nonterminal .B) ++ List.replicate n (.nonterminal .C)) ++
          [.nonterminal .B, .nonterminal .C]) := ih.append_right _
    have h3 : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .B) ++
          (List.replicate n (.nonterminal .C) ++ [.nonterminal .B]) ++ [.nonterminal .C])
        (List.replicate n (.nonterminal .B) ++
          ([.nonterminal .B] ++ List.replicate n (.nonterminal .C)) ++ [.nonterminal .C]) :=
      ((anbncnCSG_bubble_sort n).append_left _).append_right _
    refine (h1.trans h2).trans ?_
    have heqL : (List.replicate n (GSym.nonterminal (T := ABC) AnBnCnNT.B) ++
        List.replicate n (.nonterminal .C)) ++ [.nonterminal .B, .nonterminal .C] =
        List.replicate n (.nonterminal .B) ++
          (List.replicate n (.nonterminal .C) ++ [.nonterminal .B]) ++ [.nonterminal .C] := by
      simp [List.append_assoc]
    have heqR : List.replicate n (GSym.nonterminal (T := ABC) AnBnCnNT.B) ++
        ([.nonterminal .B] ++ List.replicate n (.nonterminal .C)) ++ [.nonterminal .C] =
        List.replicate (n + 1) (.nonterminal .B) ++ List.replicate (n + 1) (.nonterminal .C) := by
      simp only [List.replicate_succ', List.append_assoc]
    rw [heqL, ← heqR]
    exact h3

/-- Helper: mapping a single-symbol derivation rule over `List.replicate k`. -/
theorem anbncnCSG_map_replicate {x y : GSym ABC AnBnCnNT}
    (hstep : anbncnCSG.toPSGrammar.DerivesStep [x] [y]) (k : ℕ) :
    anbncnCSG.toPSGrammar.Derives (List.replicate k x) (List.replicate k y) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    simp only [List.replicate_succ]
    exact (Relation.ReflTransGen.single (hstep.append_right _)).trans
      (by simpa [List.singleton_append] using ih.append_left [y])

/-- Helper: propagating a left-to-right lock `L X → L R` across `X^k`. -/
theorem anbncnCSG_lock_sweep {L X R : AnBnCnNT}
    (h1 : (KurodaRule.swap L X L R).toPSRule ∈ anbncnCSG.toPSGrammar.rules)
    (h2 : (KurodaRule.swap R X R R).toPSRule ∈ anbncnCSG.toPSGrammar.rules) (k : ℕ) :
    anbncnCSG.toPSGrammar.Derives
      ([.nonterminal L] ++ List.replicate k (.nonterminal X))
      ([.nonterminal L] ++ List.replicate k (.nonterminal R)) := by
  cases k with
  | zero => exact .refl
  | succ m =>
    have hfirst : anbncnCSG.toPSGrammar.DerivesStep
        ([.nonterminal L] ++ List.replicate (m + 1) (.nonterminal X))
        ([.nonterminal L, .nonterminal R] ++ List.replicate m (.nonterminal X)) := by
      simpa [KurodaRule.toPSRule, List.replicate_succ, List.append_assoc] using
        (PSGrammar.derivesStep_of_mem h1).append_right (List.replicate m (.nonterminal X))
    have hrest : ∀ j : ℕ, anbncnCSG.toPSGrammar.Derives
        ([.nonterminal R] ++ List.replicate j (.nonterminal X))
        ([.nonterminal R] ++ List.replicate j (.nonterminal R)) := by
      intro j
      induction j with
      | zero => exact .refl
      | succ j ih =>
        have hs : anbncnCSG.toPSGrammar.DerivesStep
            ([.nonterminal R] ++ List.replicate (j + 1) (.nonterminal X))
            ([.nonterminal R] ++ ([.nonterminal R] ++ List.replicate j (.nonterminal X))) := by
          simpa [KurodaRule.toPSRule, List.replicate_succ, List.append_assoc] using
            (PSGrammar.derivesStep_of_mem h2).append_right (List.replicate j (.nonterminal X))
        refine Relation.ReflTransGen.head hs ?_
        simpa [List.replicate_succ, List.append_assoc] using ih.append_left [.nonterminal R]
    refine Relation.ReflTransGen.head hfirst ?_
    simpa [List.replicate_succ, List.append_assoc] using
      (hrest m).append_left [.nonterminal L]

/-- **Exact Language Theorem for `anbncnCSG`:** `anbncnCSG.lang = { a^n b^n c^n | n ≥ 1 }`. -/
theorem anbncnCSG_lang : anbncnCSG.lang = anbncn := by
  ext w
  constructor
  · -- Soundness via `AnBnCnInv`
    intro hw
    have hall : ∀ s, anbncnCSG.toPSGrammar.Derives [.nonterminal .S] s → AnBnCnInv s := by
      intro s hd
      induction hd with
      | refl => exact ⟨by simp, rfl, rfl, by decide, by decide, by decide⟩
      | tail _ hs ih => exact anbncnInv_step ih hs
    obtain ⟨hne, hAB, hBC, _, hTier, hNoBad⟩ := hall (w.map .terminal) hw
    have hca : (w.map (GSym.terminal (N := AnBnCnNT))).countP isAFam = w.count .a := by
      rw [List.countP_map, List.count_eq_countP]
      congr 1; funext x; cases x <;> rfl
    have hcb1 : (w.map (GSym.terminal (N := AnBnCnNT))).countP isBYZFam = w.count .b := by
      rw [List.countP_map, List.count_eq_countP]
      congr 1; funext x; cases x <;> rfl
    have hcb2 : (w.map (GSym.terminal (N := AnBnCnNT))).countP isBFam = w.count .b := by
      rw [List.countP_map, List.count_eq_countP]
      congr 1; funext x; cases x <;> rfl
    have hcc : (w.map (GSym.terminal (N := AnBnCnNT))).countP isCFam = w.count .c := by
      rw [List.countP_map, List.count_eq_countP]
      congr 1; funext x; cases x <;> rfl
    rw [hca, hcb1] at hAB
    rw [hcb2, hcc] at hBC
    have hsort : w.Pairwise (fun x y => ABC.equivFin3 x ≤ ABC.equivFin3 y) := by
      rw [List.pairwise_map] at hTier hNoBad
      have hpair := List.Pairwise.and hTier hNoBad
      exact hpair.imp (by
        intro x y ⟨ht, hb⟩
        cases x <;> cases y <;> simp [ABC.equivFin3, anbncnTier, isCBlock, isBOut] at ht hb ⊢)
    have hweq := abc_sorted_eq_replicate w hsort
    rw [← hBC, ← hAB] at hweq
    refine ⟨w.count .a, ?_, hweq⟩
    by_contra h0
    have hzero : w.count .a = 0 := by omega
    rw [hzero] at hweq
    simp at hweq
    exact hne (by simp [hweq])
  · -- Completeness: derive `a^n b^n c^n` for every `n ≥ 1`
    rintro ⟨n, hn, rfl⟩
    have hgenAY : ∀ k : ℕ, 1 ≤ k →
        anbncnCSG.toPSGrammar.Derives [.nonterminal .S]
          (List.replicate k (.nonterminal .A) ++ List.replicate k (.nonterminal .Y)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have h1 : (KurodaRule.bin .S .A .Y).toPSRule ∈ anbncnCSG.toPSGrammar.rules :=
            List.mem_map.mpr ⟨.bin .S .A .Y, by simp [anbncnCSG], rfl⟩
          exact .single (PSGrammar.derivesStep_of_mem h1)
        | succ m =>
          have h1 : (KurodaRule.bin .S .A .Z).toPSRule ∈ anbncnCSG.toPSGrammar.rules :=
            List.mem_map.mpr ⟨.bin .S .A .Z, by simp [anbncnCSG], rfl⟩
          have h2 : (KurodaRule.bin .Z .S .Y).toPSRule ∈ anbncnCSG.toPSGrammar.rules :=
            List.mem_map.mpr ⟨.bin .Z .S .Y, by simp [anbncnCSG], rfl⟩
          have hs1 : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .S]
              [.nonterminal .A, .nonterminal .Z] := PSGrammar.derivesStep_of_mem h1
          have hs2 : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .A, .nonterminal .Z]
              ([.nonterminal .A] ++ [.nonterminal .S] ++ [.nonterminal .Y]) := by
            simpa [KurodaRule.toPSRule] using
              (PSGrammar.derivesStep_of_mem h2).append_left [.nonterminal .A]
          have hih := ((ih (by omega)).append_left [.nonterminal .A]).append_right [.nonterminal .Y]
          refine (Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.single hs2)).trans ?_
          have hrepA : List.replicate (m + 2) (GSym.nonterminal (T := ABC) AnBnCnNT.A) =
              [.nonterminal .A] ++ List.replicate (m + 1) (.nonterminal .A) := by
            rw [List.replicate_succ]; rfl
          have hrepY : List.replicate (m + 2) (GSym.nonterminal (T := ABC) AnBnCnNT.Y) =
              List.replicate (m + 1) (.nonterminal .Y) ++ [.nonterminal .Y] :=
            List.replicate_succ'
          rw [hrepA, hrepY]
          simpa [List.append_assoc] using hih
    have hstepA : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .A] [.nonterminal .Ta] :=
      PSGrammar.derivesStep_of_mem (G := anbncnCSG.toPSGrammar)
        (r := (KurodaRule.unit (T := ABC) AnBnCnNT.A .Ta).toPSRule)
        (List.mem_map.mpr ⟨KurodaRule.unit .A .Ta, by simp [anbncnCSG], rfl⟩)
    have hstepTa : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .Ta] [.terminal .a] :=
      PSGrammar.derivesStep_of_mem (G := anbncnCSG.toPSGrammar)
        (r := (KurodaRule.term (T := ABC) AnBnCnNT.Ta .a).toPSRule)
        (List.mem_map.mpr ⟨KurodaRule.term .Ta .a, by simp [anbncnCSG], rfl⟩)
    have hstepTb : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .Tb] [.terminal .b] :=
      PSGrammar.derivesStep_of_mem (G := anbncnCSG.toPSGrammar)
        (r := (KurodaRule.term (T := ABC) AnBnCnNT.Tb .b).toPSRule)
        (List.mem_map.mpr ⟨KurodaRule.term .Tb .b, by simp [anbncnCSG], rfl⟩)
    have hstepTc : anbncnCSG.toPSGrammar.DerivesStep [.nonterminal .Tc] [.terminal .c] :=
      PSGrammar.derivesStep_of_mem (G := anbncnCSG.toPSGrammar)
        (r := (KurodaRule.term (T := ABC) AnBnCnNT.Tc .c).toPSRule)
        (List.mem_map.mpr ⟨KurodaRule.term .Tc .c, by simp [anbncnCSG], rfl⟩)
    have hA_Ta := anbncnCSG_map_replicate hstepA n
    have hTa_a := anbncnCSG_map_replicate hstepTa n
    have hTb_b := anbncnCSG_map_replicate hstepTb n
    have hTc_c := anbncnCSG_map_replicate hstepTc n
    have hTa_B : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .Ta) ++ List.replicate n (.nonterminal .B))
        (List.replicate n (.nonterminal .Ta) ++ List.replicate n (.nonterminal .Tb)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [List.replicate_succ', List.append_assoc, List.append_assoc]
      exact (anbncnCSG_lock_sweep
        (List.mem_map.mpr ⟨.swap .Ta .B .Ta .Tb, by simp [anbncnCSG], rfl⟩)
        (List.mem_map.mpr ⟨.swap .Tb .B .Tb .Tb, by simp [anbncnCSG], rfl⟩) (m + 1)).append_left _
    have hTb_C : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .Tb) ++ List.replicate n (.nonterminal .C))
        (List.replicate n (.nonterminal .Tb) ++ List.replicate n (.nonterminal .Tc)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [List.replicate_succ', List.append_assoc, List.append_assoc]
      exact (anbncnCSG_lock_sweep
        (List.mem_map.mpr ⟨.swap .Tb .C .Tb .Tc, by simp [anbncnCSG], rfl⟩)
        (List.mem_map.mpr ⟨.swap .Tc .C .Tc .Tc, by simp [anbncnCSG], rfl⟩) (m + 1)).append_left _
    change anbncnCSG.toPSGrammar.Derives [.nonterminal .S]
      ((List.replicate n ABC.a ++ List.replicate n ABC.b ++ List.replicate n ABC.c).map .terminal)
    simp only [List.map_append, List.map_replicate]
    have d1 := (hgenAY n hn).trans ((anbncnCSG_expand_Y n).append_left _)
    have d2 := d1.trans (hA_Ta.append_right _)
    have d3 : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .Ta) ++
          (List.replicate n (.nonterminal .B) ++ List.replicate n (.nonterminal .C)))
        (List.replicate n (.nonterminal .Ta) ++
          (List.replicate n (.nonterminal .Tb) ++ List.replicate n (.nonterminal .C))) := by
      simpa [List.append_assoc] using hTa_B.append_right (List.replicate n (.nonterminal .C))
    have d4 : anbncnCSG.toPSGrammar.Derives
        (List.replicate n (.nonterminal .Ta) ++
          (List.replicate n (.nonterminal .Tb) ++ List.replicate n (.nonterminal .C)))
        (List.replicate n (.nonterminal .Ta) ++
          (List.replicate n (.nonterminal .Tb) ++ List.replicate n (.nonterminal .Tc))) :=
      hTb_C.append_left _
    have d5 := ((d2.trans d3).trans d4).trans (hTa_a.append_right _)
    have d6 := d5.trans ((hTb_b.append_right _).append_left _)
    have d7 := d6.trans ((hTc_c.append_left _).append_left _)
    simpa [List.append_assoc] using d7

/-- `{ a^n b^n c^n | n ≥ 1 }` is a context-sensitive language. -/
theorem anbncn_in_csl : IsCSL anbncn :=
  (kuroda64_csg_iff_kuroda_nf anbncn).mpr
    ⟨AnBnCnNT, inferInstance, inferInstance, anbncnCSG, anbncnCSG_lang⟩

/-- `{ a^n b^n c^n | n ≥ 1 }` is accepted by an `NLBA` (`csgToNLBA anbncnCSG`). -/
theorem anbncn_in_nlba : IsNLBALang anbncn :=
  (kuroda64_csg_eq_nlba anbncn).2.2.2.mp anbncn_in_csl

/-- Concrete kernel-verified witness: `a b c ∈ anbncnCSG.lang`. -/
theorem anbncnCSG_derives_abc : [.a, .b, .c] ∈ anbncnCSG.lang := by
  rw [anbncnCSG_lang]
  exact ⟨1, le_rfl, rfl⟩

/-- Concrete kernel-verified witness: `a a b b c c ∈ anbncnCSG.lang`. -/
theorem anbncnCSG_derives_aabbcc : [.a, .a, .b, .b, .c, .c] ∈ anbncnCSG.lang := by
  rw [anbncnCSG_lang]
  exact ⟨2, by omega, rfl⟩

/-- Concrete kernel-verified witness: `csgToNLBA anbncnCSG` accepts `a b c`. -/
theorem anbncnNLBA_accepts_abc : [.a, .b, .c] ∈ (csgToNLBA anbncnCSG).lang := by
  rw [csgToNLBA_lang]
  exact anbncnCSG_derives_abc

/-- Concrete kernel-verified witness: `csgToNLBA anbncnCSG` accepts `a a b b c c`. -/
theorem anbncnNLBA_accepts_aabbcc : [.a, .a, .b, .b, .c, .c] ∈ (csgToNLBA anbncnCSG).lang := by
  rw [csgToNLBA_lang]
  exact anbncnCSG_derives_aabbcc

/-- Concrete kernel-verified rejection witness: `csgToNLBA anbncnCSG` rejects `a b`. -/
theorem anbncnNLBA_rejects_ab : [.a, .b] ∉ (csgToNLBA anbncnCSG).lang := by
  rw [csgToNLBA_lang, anbncnCSG_lang]
  rintro ⟨n, hn, heq⟩
  have := congrArg List.length heq
  simp at this
  omega

/-- Concrete kernel-verified rejection witness: `csgToNLBA anbncnCSG` rejects the empty word `[]`. -/
theorem anbncnNLBA_rejects_nil : [] ∉ (csgToNLBA anbncnCSG).lang := by
  rw [csgToNLBA_lang, anbncnCSG_lang]
  rintro ⟨n, hn, heq⟩
  have := congrArg List.length heq
  simp at this
  omega

end AnBnCn

/-! ## Section 4: Strict Separation `CFL ⊊ CSL = NLBA` and Flagship Theorem 2 -/

section CFLSeparation

/-- **`{ a^n b^n c^n | n ≥ 1 }` is NOT context-free (`anbncn_not_cfl`):**
Direct consequence of the Bar-Hillel pumping lemma `bar_hillel_pumping_lemma`. -/
theorem anbncn_not_cfl : ¬ anbncn.IsContextFree := by
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := bar_hillel_pumping_lemma hcf
  let w : List ABC := List.replicate p .a ++ List.replicate p .b ++ List.replicate p .c
  have hw_mem : w ∈ anbncn := ⟨p, hp1, rfl⟩
  have hw_len : p ≤ w.length := by simp [w]
  obtain ⟨u, v, x, y, z, hw_eq, hvy_ne, hvxy_le, hall⟩ := hpump w hw_mem hw_len
  -- Step 1: `v ++ x ++ y` cannot contain both `.a` and `.c` because `(v ++ x ++ y).length ≤ p`!
  have hno_ac : ¬ (ABC.a ∈ v ++ x ++ y ∧ ABC.c ∈ v ++ x ++ y) := by
    rintro ⟨ha, hc⟩
    obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha
    obtain ⟨ic, hic, hc_eq⟩ := List.getElem_of_mem hc
    have hw_idx : ∀ (k : ℕ) (hk : k < w.length),
        (w[k] = .a → k < p) ∧ (w[k] = .c → 2 * p ≤ k) := by
      intro k hk
      constructor
      · intro hka
        by_contra hge
        have hge' : p ≤ k := by omega
        have : w[k] = (List.replicate p .b ++ List.replicate p .c)[k - p]'(by simp [w] at hk ⊢; omega) := by
          simp only [w, List.append_assoc]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [this] at hka
        by_cases hlt2 : k - p < p
        · rw [List.getElem_append_left (by simp; omega)] at hka
          simp at hka
        · rw [List.getElem_append_right (by simp; omega)] at hka
          simp at hka
      · intro hkc
        by_contra hlt2
        have : w[k] = (List.replicate p .a ++ List.replicate p .b)[k]'(by simp; omega) := by
          simp only [w]
          rw [List.getElem_append_left (by simp; omega)]
        rw [this] at hkc
        by_cases hlt1 : k < p
        · rw [List.getElem_append_left (by simp; omega)] at hkc
          simp at hkc
        · rw [List.getElem_append_right (by simp; omega)] at hkc
          simp at hkc
    have hsplit_eq : w = u ++ (v ++ x ++ y) ++ z := by simpa [List.append_assoc] using hw_eq
    have hia' : ia < v.length + x.length + y.length := by
      have := hia; simp only [List.length_append] at this; omega
    have hic' : ic < v.length + x.length + y.length := by
      have := hic; simp only [List.length_append] at this; omega
    have hka : w[u.length + ia]'(by rw [hsplit_eq]; simp; omega) = .a := by
      have h1 : (u ++ (v ++ x ++ y) ++ z)[u.length + ia]'(by simp; omega) = (v ++ x ++ y)[ia] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp
      have h2 := h1.trans ha_eq
      simpa [hsplit_eq] using h2
    have hkc : w[u.length + ic]'(by rw [hsplit_eq]; simp; omega) = .c := by
      have h1 : (u ++ (v ++ x ++ y) ++ z)[u.length + ic]'(by simp; omega) = (v ++ x ++ y)[ic] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp
      have h2 := h1.trans hc_eq
      simpa [hsplit_eq] using h2
    have h1 := (hw_idx (u.length + ia) (by rw [hsplit_eq]; simp; omega)).1 hka
    have h2 := (hw_idx (u.length + ic) (by rw [hsplit_eq]; simp; omega)).2 hkc
    omega
  -- Step 2: Pumping `i = 2` forces equal counts of `a, b, c` in `v ++ y`, hence both `a` and `c`!
  have hw2 := hall 2
  rcases hw2 with ⟨m, _, hm_eq⟩
  have hcount_rep : ∀ (n : ℕ) (sym : ABC),
      (List.replicate n ABC.a ++ List.replicate n ABC.b ++ List.replicate n ABC.c).count sym = n := by
    intro n sym
    cases sym <;> simp [List.count_replicate]
  have hca : (u ++ repeatList v 2 ++ x ++ repeatList y 2 ++ z).count .a = m := by
    rw [hm_eq]; exact hcount_rep m .a
  have hcb : (u ++ repeatList v 2 ++ x ++ repeatList y 2 ++ z).count .b = m := by
    rw [hm_eq]; exact hcount_rep m .b
  have hcc : (u ++ repeatList v 2 ++ x ++ repeatList y 2 ++ z).count .c = m := by
    rw [hm_eq]; exact hcount_rep m .c
  have hwa : (u ++ v ++ x ++ y ++ z).count .a = p := by rw [← hw_eq]; exact hcount_rep p .a
  have hwb : (u ++ v ++ x ++ y ++ z).count .b = p := by rw [← hw_eq]; exact hcount_rep p .b
  have hwc : (u ++ v ++ x ++ y ++ z).count .c = p := by rw [← hw_eq]; exact hcount_rep p .c
  simp only [repeatList, List.append_nil, List.count_append] at hca hcb hcc hwa hwb hwc
  have hvy_a : (v ++ y).count .a = (v ++ y).count .b := by
    simp only [List.count_append]; omega
  have hvy_c : (v ++ y).count .c = (v ++ y).count .b := by
    simp only [List.count_append]; omega
  have hsum : ∀ l : List ABC, l.count .a + l.count .b + l.count .c = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      cases hd <;> simp only [List.count_cons, List.length_cons, beq_iff_eq, reduceCtorEq,
        ↓reduceIte] <;> omega
  have hvy_pos : 0 < (v ++ y).length := List.length_pos_of_ne_nil hvy_ne
  have hsum_vy := hsum (v ++ y)
  have ha_pos : 0 < (v ++ y).count .a := by omega
  have hc_pos : 0 < (v ++ y).count .c := by omega
  have ha_mem : ABC.a ∈ v ++ x ++ y := by
    have hm : ABC.a ∈ v ++ y := List.count_pos_iff.mp ha_pos
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left y (List.mem_append_left x h)
    · exact List.mem_append_right (v ++ x) h
  have hc_mem : ABC.c ∈ v ++ x ++ y := by
    have hm : ABC.c ∈ v ++ y := List.count_pos_iff.mp hc_pos
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left y (List.mem_append_left x h)
    · exact List.mem_append_right (v ++ x) h
  exact hno_ac ⟨ha_mem, hc_mem⟩

/-- **Strict Separation `CFL ⊊ CSL = NLBA` (`kuroda64_anbncn_in_csl_not_cfl`):**
`{ a^n b^n c^n | n ≥ 1 }` is context-sensitive (and accepted by an `NLBA`), yet NOT context-free. -/
theorem kuroda64_anbncn_in_csl_not_cfl :
    IsCSL anbncn ∧ IsNLBALang anbncn ∧ ¬ anbncn.IsContextFree :=
  ⟨anbncn_in_csl, anbncn_in_nlba, anbncn_not_cfl⟩

/-- **Flagship Theorem 2 (`kuroda64_decidability_and_strict_cfl_separation`):**
Combines all four consequences of Kuroda (1964):
1. Computable membership decidability for every Kuroda Normal Form grammar (and `NLBA`),
2. Inclusion `CFL ⊆ CSL = NLBA` for all nonempty-word context-free languages over finite alphabets,
3. Strict separation `CFL ⊊ CSL = NLBA` witnessed by `anbncn = { a^n b^n c^n | n ≥ 1 }`,
4. Kernel-verified acceptance and rejection witnesses on `anbncnCSG` and `csgToNLBA anbncnCSG`. -/
theorem kuroda64_decidability_and_strict_cfl_separation :
    (∀ (T N : Type) [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
      (G : KurodaNFGrammar T N), Nonempty (DecidablePred G.lang)) ∧
    (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Language T),
      L.IsContextFree → [] ∉ L → IsCSL L ∧ IsNLBALang L) ∧
    (IsCSL anbncn ∧ IsNLBALang anbncn ∧ ¬ anbncn.IsContextFree) ∧
    ([.a, .b, .c] ∈ anbncnCSG.lang ∧ [.a, .a, .b, .b, .c, .c] ∈ anbncnCSG.lang ∧
      [.a, .b, .c] ∈ (csgToNLBA anbncnCSG).lang ∧ [.a, .b] ∉ (csgToNLBA anbncnCSG).lang) := by
  refine ⟨fun T N _ _ _ _ G => ⟨kuroda64_csg_membership_decidable G⟩, ?_,
    kuroda64_anbncn_in_csl_not_cfl,
    ⟨anbncnCSG_derives_abc, anbncnCSG_derives_aabbcc,
      anbncnNLBA_accepts_abc, anbncnNLBA_rejects_ab⟩⟩
  intro T _ _ L hcf hne
  have hcsl := kuroda64_cfl_subset_csl hcf hne
  exact ⟨hcsl, (kuroda64_csg_eq_nlba L).2.2.2.mp hcsl⟩

end CFLSeparation

end PNP.Kuroda64NLBAToCSGTheorem
