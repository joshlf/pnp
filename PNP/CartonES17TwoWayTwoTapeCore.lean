/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.RS59FiniteAutomataCore
import PNP.Sipser80BackwardDFSCore

/-!
# Two-Way Two-Tape Automata, Finite-Attractor Determinacy, and Boolean Closure (`CartonES17`)

Formalizes the foundational model, zero-black-box finite-attractor rejection certificates, and
Boolean/lattice closure properties (`Lemma 4`) of Olivier Carton, Léo Exibard, and Olivier Serre,
*"Two-way Two-tape Automata"* (`arXiv:1710.00213v1` / *DLT 2017*,
`doi:10.1007/978-3-319-62809-7_10`):

1. **Tape Addressing & Three-Way Moves (`Move3`, `tapeAt`, `Cfg`, Section 1):**
   Endmarked tape symbols `PNP.RS59FiniteAutomataCore.TapeSym` (`⊢`, input letters, `⊣`) at
   positions `Fin (w.length + 2)`, three-way moves `L | Stay | R` with boundary safety, and
   position-order monotonicity (`stepPos_lt_of_lt`).
2. **Two-Way Two-Tape Automata (`TwoWayTwoTapeAFA`, `TwoWayTwoTapeNFA`, `TwoWayTwoTapeDFA`,
   Section 2):**
   Alternating, nondeterministic, and deterministic two-way two-tape finite automata with finite
   accepting run trees (`AcceptsFrom`), canonical embeddings `2D2TA ⊆ 2N2TA ⊆ 2A2TA`, and
   exact reachability/run characterizations.
3. **Zero-Black-Box Monotone Finite Attractor & Rejection Certificates (`attractorBool`,
   `ProofOfReject`, `accepts_iff_no_proofOfReject`, Section 3):**
   Replaces the manuscript's external positional-determinacy game citation internally via the
   computable monotone attractor `W_t` stabilizing by `t = |Cfg|` (`attractorBool_stabilizes`),
   yielding direct extraction of positional `ProofOfReject` certificates and exact single-slice
   cardinality bounds `((|Δ| + 2) ^ |Q|) ^ (m + 2)`.
4. **Closure Under Union, Intersection, and `2D2TA` Halting / Complementation (`Lemma 4`,
   Section 4):**
   - `2A2TA` and `2N2TA` closure under union and intersection (`unionAFA`, `interAFA`,
     `unionNFA`, `interNFA`);
   - `2D2TA` normalization to a unique accepting sink `(q_acc, 0, 0)` (`norm2D2TA`), local
     `3 × 3` head-offset implementation of `Sipser80BackwardDFSCore.TreeLocalOps` and
     `sipserStep` (`halting2D2TA`), unconditional halting (`halting2D2TA_alwaysHalts`), and full
     Boolean-algebra closure of `2D2TA` (`compl2D2TA`, `union2D2TA`, `inter2D2TA`).
-/

set_option autoImplicit false

namespace PNP.CartonES17TwoWayTwoTapeCore

open PNP.RS59FiniteAutomataCore
open PNP.Sipser80ConfigTreeCore
open PNP.Sipser80BackwardDFSCore

/-! ## Section 1: Tape Addressing, Three-Way Moves, and Configurations -/

/-- Three-way head movement on an endmarked tape: left (`L`), stationary (`Stay`), or right (`R`). -/
inductive Move3 where
  -- Move head one cell left (`-1`).
  | L
  -- Keep head stationary (`0`).
  | Stay
  -- Move head one cell right (`+1`).
  | R
  deriving DecidableEq, Repr

namespace Move3

/-- Opposite head direction (`L ↔ R`, `Stay ↔ Stay`). -/
def opp : Move3 → Move3
  | .L => .R
  | .Stay => .Stay
  | .R => .L

/-- Involution law for `Move3.opp`. -/
@[simp] theorem opp_opp (d : Move3) : d.opp.opp = d := by cases d <;> rfl

/-- Numeric index of `Move3` in `0..2` (`L = 0, Stay = 1, R = 2`). -/
def toNat : Move3 → ℕ
  | .L => 0
  | .Stay => 1
  | .R => 2

/-- Decoding `0, 1, 2` back into `Move3`. -/
def fromNat : ℕ → Move3
  | 0 => .L
  | 1 => .Stay
  | _ => .R

/-- `toNat` is strictly less than `3`. -/
theorem toNat_lt (d : Move3) : d.toNat < 3 := by cases d <;> decide

/-- Left inverse `fromNat (toNat d) = d`. -/
@[simp] theorem fromNat_toNat (d : Move3) : fromNat d.toNat = d := by cases d <;> rfl

/-- Right inverse `toNat (fromNat k) = k` for `k < 3`. -/
theorem toNat_fromNat {k : ℕ} (hk : k < 3) : (fromNat k).toNat = k := by
  rcases k with _ | _ | _ | k <;> first | rfl | omega

/-- Injectivity of `Move3.toNat`. -/
theorem toNat_injective : Function.Injective toNat := fun _ _ h => by
  simpa using congrArg fromNat h

/-- Computable `Fintype` instance for `Move3` (cardinality `3`). -/
instance instFintype : Fintype Move3 :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i => fromNat i.val, fun d => ⟨d.toNat, d.toNat_lt⟩,
     fun i => Fin.ext (toNat_fromNat i.isLt), fun d => fromNat_toNat d⟩

/-- `Fintype.card Move3 = 3`. -/
@[simp] theorem card_move3 : Fintype.card Move3 = 3 := by
  let e : Move3 ≃ Fin 3 :=
    ⟨fun d => ⟨d.toNat, d.toNat_lt⟩, fun i => fromNat i.val,
     fun d => fromNat_toNat d, fun i => Fin.ext (toNat_fromNat i.isLt)⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Linear order on `Move3` induced by `L < Stay < R`. -/
instance instLinearOrder : LinearOrder Move3 :=
  LinearOrder.lift' toNat toNat_injective

/-- Boundary-safety predicate: `L` is forbidden at `⊢` and `R` is forbidden at `⊣`. -/
def validFor {α : Type} : TapeSym α → Move3 → Bool
  | .leftEnd, .L => false
  | .rightEnd, .R => false
  | _, _ => true

/-- Applies a `Move3` offset to a tape position `i : Fin (n + 2)`, returning `none` iff the move
would cross a tape boundary. -/
def stepPos (n : ℕ) (i : Fin (n + 2)) : Move3 → Option (Fin (n + 2))
  | .L => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none
  | .Stay => some i
  | .R => if h : i.val + 1 < n + 2 then some ⟨i.val + 1, h⟩ else none

/-- Stepping by `d` and then by `d.opp` returns to the starting position. -/
theorem stepPos_opp {n : ℕ} {i j : Fin (n + 2)} {d : Move3}
    (h : stepPos n i d = some j) : stepPos n j d.opp = some i := by
  cases d <;> simp only [stepPos, opp] at h ⊢
  · split at h
    · cases h
      have hlt : i.val - 1 + 1 < n + 2 := by omega
      simp only [hlt, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp only; omega)
    · cases h
  · cases h; rfl
  · split at h
    · cases h
      have hpos : 0 < i.val + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp only; omega)
    · cases h

/-- Stepping from a common position `i` preserves strict `Move3` order (`L < Stay < R`). -/
theorem stepPos_lt_of_lt {n : ℕ} {i j₁ j₂ : Fin (n + 2)} {d₁ d₂ : Move3}
    (h₁ : stepPos n i d₁ = some j₁) (h₂ : stepPos n i d₂ = some j₂) (hlt : d₁ < d₂) :
    j₁ < j₂ := by
  have hnat : d₁.toNat < d₂.toNat := hlt
  cases d₁ <;> cases d₂ <;> simp only [toNat] at hnat
  · omega
  · simp only [stepPos] at h₁ h₂
    split at h₁
    · cases h₁; cases h₂; exact Fin.mk_lt_mk.mpr (by omega)
    · cases h₁
  · simp only [stepPos] at h₁ h₂
    split at h₁
    · split at h₂
      · cases h₁; cases h₂; exact Fin.mk_lt_mk.mpr (by omega)
      · cases h₂
    · cases h₁
  · omega
  · omega
  · simp only [stepPos] at h₁ h₂
    split at h₂
    · cases h₁; cases h₂; exact Fin.mk_lt_mk.mpr (by omega)
    · cases h₂
  · omega
  · omega
  · omega

/-- If `stepPos n i d₁ = some j` and `stepPos n i d₂ = some j`, then `d₁ = d₂`. -/
theorem stepPos_inj_dir {n : ℕ} {i j : Fin (n + 2)} {d₁ d₂ : Move3}
    (h₁ : stepPos n i d₁ = some j) (h₂ : stepPos n i d₂ = some j) : d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exact absurd (stepPos_lt_of_lt h₁ h₂ hlt) (lt_irrefl _)
  · exact heq
  · exact absurd (stepPos_lt_of_lt h₂ h₁ hgt) (lt_irrefl _)

/-- Every single-step move changes the numeric head position by at most `1`. -/
theorem stepPos_dist_le_one {n : ℕ} {i j : Fin (n + 2)} {d : Move3}
    (h : stepPos n i d = some j) : j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := by
  cases d <;> simp only [stepPos] at h
  · split at h
    · cases h; dsimp only; omega
    · cases h
  · cases h; omega
  · split at h
    · cases h; dsimp only; omega
    · cases h

end Move3

/-- Symbol at position `i : Fin (w.length + 2)` on the endmarked tape `⊢ w ⊣`
(`0 ↦ ⊢`, `1 ≤ i ≤ |w| ↦ w[i - 1]`, `|w| + 1 ↦ ⊣`). -/
def tapeAt {α : Type} (w : List α) (i : Fin (w.length + 2)) : TapeSym α :=
  if h0 : i.val = 0 then .leftEnd
  else if h1 : i.val ≤ w.length then .sym (w[i.val - 1]'(by omega))
  else .rightEnd

/-- Cell `0` always holds the left endmarker `⊢`. -/
@[simp] theorem tapeAt_zero {α : Type} (w : List α) :
    tapeAt w ⟨0, Nat.succ_pos _⟩ = .leftEnd := by simp [tapeAt]

/-- Cell `|w| + 1` always holds the right endmarker `⊣`. -/
@[simp] theorem tapeAt_last {α : Type} (w : List α) :
    tapeAt w ⟨w.length + 1, Nat.lt_succ_self _⟩ = .rightEnd := by
  unfold tapeAt
  have h1 : ¬ (w.length + 1 ≤ w.length) := by omega
  simp [h1]

/-- Interior cell `1 ≤ i ≤ |w|` holds `.sym w[i - 1]`. -/
theorem tapeAt_interior {α : Type} (w : List α) {i : Fin (w.length + 2)}
    (hpos : 0 < i.val) (hle : i.val ≤ w.length) :
    tapeAt w i = .sym (w[i.val - 1]'(by omega)) := by
  unfold tapeAt
  have h0 : i.val ≠ 0 := by omega
  simp [h0, hle]

/-- `tapeAt w i = .leftEnd` if and only if `i.val = 0`. -/
theorem tapeAt_eq_leftEnd_iff {α : Type} (w : List α) (i : Fin (w.length + 2)) :
    tapeAt w i = .leftEnd ↔ i.val = 0 := by
  unfold tapeAt
  split <;> rename_i h0
  · simp [h0]
  · split <;> simp [h0]

/-- `tapeAt w i = .rightEnd` if and only if `i.val = w.length + 1`. -/
theorem tapeAt_eq_rightEnd_iff {α : Type} (w : List α) (i : Fin (w.length + 2)) :
    tapeAt w i = .rightEnd ↔ i.val = w.length + 1 := by
  unfold tapeAt
  have hlt := i.isLt
  split <;> rename_i h0
  · constructor <;> intro h <;> first | cases h | omega
  · split <;> rename_i h1
    · constructor <;> intro h <;> first | cases h | omega
    · constructor <;> intro _ <;> first | omega | rfl

/-- `d.validFor (tapeAt w i) = true` holds iff `Move3.stepPos w.length i d` succeeds. -/
theorem validFor_tapeAt_iff_isSome {α : Type} (w : List α) (i : Fin (w.length + 2)) (d : Move3) :
    d.validFor (tapeAt w i) = true ↔ (Move3.stepPos w.length i d).isSome = true := by
  have hlt := i.isLt
  cases d
  · simp only [Move3.stepPos]
    by_cases h0 : i.val = 0
    · rw [(tapeAt_eq_leftEnd_iff w i).mpr h0]; simp [Move3.validFor, h0]
    · have hpos : 0 < i.val := by omega
      have hne : tapeAt w i ≠ .leftEnd := fun h => h0 ((tapeAt_eq_leftEnd_iff w i).mp h)
      cases hs : tapeAt w i
      · exact absurd hs hne
      · simp [Move3.validFor, hpos]
      · simp [Move3.validFor, hpos]
  · cases tapeAt w i <;> simp [Move3.validFor, Move3.stepPos]
  · simp only [Move3.stepPos]
    by_cases hlast : i.val = w.length + 1
    · rw [(tapeAt_eq_rightEnd_iff w i).mpr hlast]
      have hnot : ¬ (i.val + 1 < w.length + 2) := by omega
      simp [Move3.validFor, hnot]
    · have hok : i.val + 1 < w.length + 2 := by omega
      have hne : tapeAt w i ≠ .rightEnd := fun h => hlast ((tapeAt_eq_rightEnd_iff w i).mp h)
      cases hs : tapeAt w i
      · simp [Move3.validFor, hok]
      · simp [Move3.validFor, hok]
      · exact absurd hs hne

/-- Unwrapping `Move3.stepPos` under a boundary-safety proof `d.validFor (tapeAt w i) = true`. -/
def stepPosOfValid {α : Type} (w : List α) (i : Fin (w.length + 2)) (d : Move3)
    (hv : d.validFor (tapeAt w i) = true) : Fin (w.length + 2) :=
  (Move3.stepPos w.length i d).get ((validFor_tapeAt_iff_isSome w i d).mp hv)

/-- `Move3.stepPos w.length i d = some (stepPosOfValid w i d hv)`. -/
theorem stepPos_eq_some_ofValid {α : Type} (w : List α) (i : Fin (w.length + 2)) (d : Move3)
    (hv : d.validFor (tapeAt w i) = true) :
    Move3.stepPos w.length i d = some (stepPosOfValid w i d hv) :=
  (Option.some_get _).symm

/-- Configuration `(q, i, j)` of a two-way two-tape automaton on tapes of lengths `m` and `n`. -/
structure Cfg (Q : Type) (m n : ℕ) where
  -- Current control state.
  q : Q
  -- First-tape head position (`0 = ⊢`, `m + 1 = ⊣`).
  i : Fin (m + 2)
  -- Second-tape head position (`0 = ⊢`, `n + 1 = ⊣`).
  j : Fin (n + 2)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Cfg Q m n`. -/
instance instFintypeCfg (Q : Type) [Fintype Q] (m n : ℕ) : Fintype (Cfg Q m n) :=
  Fintype.ofEquiv (Q × Fin (m + 2) × Fin (n + 2))
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun c => (c.q, c.i, c.j), fun _ => rfl, fun _ => rfl⟩

/-- Exact cardinality of `Cfg Q m n`: `|Q| * (m + 2) * (n + 2)`. -/
theorem card_cfg (Q : Type) [Fintype Q] (m n : ℕ) :
    Fintype.card (Cfg Q m n) = Fintype.card Q * (m + 2) * (n + 2) := by
  let e : Cfg Q m n ≃ Q × Fin (m + 2) × Fin (n + 2) :=
    ⟨fun c => (c.q, c.i, c.j), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]

/-- Initial head configuration `(q, 0, 0)` on tapes of lengths `m` and `n`. -/
def initCfg {Q : Type} (m n : ℕ) (q : Q) : Cfg Q m n :=
  ⟨q, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩

/-- `Fintype` instance for `TapeSym α` whenever `α` is finite. -/
instance instFintypeTapeSym (α : Type) [Fintype α] : Fintype (TapeSym α) :=
  Fintype.ofEquiv (Option (Option α))
    ⟨fun x => match x with | none => .leftEnd | some none => .rightEnd | some (some a) => .sym a,
     fun s => match s with | .leftEnd => none | .rightEnd => some none | .sym a => some (some a),
     fun x => by rcases x with _ | _ | a <;> rfl,
     fun s => by cases s <;> rfl⟩

/-! ## Section 2: Two-Way Two-Tape Alternating, Nondeterministic, and Deterministic Automata -/

/-- Alternation polarity of a control state (`exist` or `univ`). -/
inductive StateKind where
  -- Existential branching state (`Q_∃`).
  | exist
  -- Universal branching state (`Q_∀`).
  | univ
  deriving DecidableEq, Repr

/-- A two-way two-tape alternating finite automaton (`2A2TA`) over states `Q` and alphabet `α`. -/
structure TwoWayTwoTapeAFA (Q α : Type) where
  -- Partition of states into existential (`Q_∃`) and universal (`Q_∀`).
  kind : Q → StateKind
  -- Initial-state predicate (`I ⊆ Q`).
  init : Q → Bool
  -- Accepting-state predicate (`F ⊆ Q`).
  accept : Q → Bool
  -- Transition list `Δ(q, a₁, a₂)` returning target states and head moves `(q', d₁, d₂)`.
  step : Q → TapeSym α → TapeSym α → List (Q × Move3 × Move3)
  -- Boundary safety: transitions never move `L` on `⊢` or `R` on `⊣`.
  boundary_safe : ∀ q a₁ a₂ q' d₁ d₂,
    (q', d₁, d₂) ∈ step q a₁ a₂ → d₁.validFor a₁ = true ∧ d₂.validFor a₂ = true

namespace TwoWayTwoTapeAFA

variable {Q α : Type}

/-- Computes the successor configuration list of `c` on input `(u, v)`. -/
def succs (A : TwoWayTwoTapeAFA Q α) (u v : List α) (c : Cfg Q u.length v.length) :
    List (Cfg Q u.length v.length) :=
  (A.step c.q (tapeAt u c.i) (tapeAt v c.j)).filterMap fun tr =>
    match Move3.stepPos u.length c.i tr.2.1, Move3.stepPos v.length c.j tr.2.2 with
    | some i', some j' => some ⟨tr.1, i', j'⟩
    | _, _ => none

/-- Exact membership characterization of `A.succs u v c`. -/
theorem mem_succs_iff (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (c c' : Cfg Q u.length v.length) :
    c' ∈ A.succs u v c ↔
      ∃ d₁ d₂ : Move3,
        (c'.q, d₁, d₂) ∈ A.step c.q (tapeAt u c.i) (tapeAt v c.j) ∧
        Move3.stepPos u.length c.i d₁ = some c'.i ∧
        Move3.stepPos v.length c.j d₂ = some c'.j := by
  unfold succs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q', d₁, d₂⟩, hmem, hsome⟩
    cases h1 : Move3.stepPos u.length c.i d₁ with
    | none => simp [h1] at hsome
    | some i' =>
        cases h2 : Move3.stepPos v.length c.j d₂ with
        | none => simp [h1, h2] at hsome
        | some j' =>
            simp only [h1, h2, Option.some.injEq] at hsome
            subst hsome
            exact ⟨d₁, d₂, hmem, h1, h2⟩
  · rintro ⟨d₁, d₂, hmem, h1, h2⟩
    refine ⟨(c'.q, d₁, d₂), hmem, ?_⟩
    cases c'; simp [h1, h2]

/-- Every transition in `A.step c.q (tapeAt u c.i) (tapeAt v c.j)` produces a valid successor
in `A.succs u v c` thanks to `A.boundary_safe`. -/
theorem step_mem_succs (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (c : Cfg Q u.length v.length) {q' : Q} {d₁ d₂ : Move3}
    (h : (q', d₁, d₂) ∈ A.step c.q (tapeAt u c.i) (tapeAt v c.j)) :
    ∃ i' j', Move3.stepPos u.length c.i d₁ = some i' ∧
      Move3.stepPos v.length c.j d₂ = some j' ∧
      (⟨q', i', j'⟩ : Cfg Q u.length v.length) ∈ A.succs u v c := by
  have ⟨hv₁, hv₂⟩ := A.boundary_safe _ _ _ _ _ _ h
  refine ⟨stepPosOfValid u c.i d₁ hv₁, stepPosOfValid v c.j d₂ hv₂,
    stepPos_eq_some_ofValid u c.i d₁ hv₁, stepPos_eq_some_ofValid v c.j d₂ hv₂, ?_⟩
  exact (A.mem_succs_iff u v c _).mpr ⟨d₁, d₂, h,
    stepPos_eq_some_ofValid u c.i d₁ hv₁, stepPos_eq_some_ofValid v c.j d₂ hv₂⟩

/-- Finite accepting run tree of `A` on `(u, v)` rooted at configuration `c` (inductive least fixed
point: accepting leaves or universal leaves with no successors; infinite branches reject). -/
inductive AcceptsFrom (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    Cfg Q u.length v.length → Prop where
  -- Any accepting configuration forms a valid leaf.
  | acc {c} : A.accept c.q = true → AcceptsFrom A u v c
  -- Existential state branches to one accepting successor.
  | exist {c c'} : A.kind c.q = .exist → c' ∈ A.succs u v c →
      AcceptsFrom A u v c' → AcceptsFrom A u v c
  -- Universal state requires every successor to accept (vacuously true if none).
  | univ {c} : A.kind c.q = .univ →
      (∀ c', c' ∈ A.succs u v c → AcceptsFrom A u v c') → AcceptsFrom A u v c

/-- Relation acceptance: `(u, v)` is accepted iff some initial state `q ∈ I` has a finite accepting
run tree from `(q, 0, 0)`. -/
def Accepts (A : TwoWayTwoTapeAFA Q α) (u v : List α) : Prop :=
  ∃ q : Q, A.init q = true ∧ A.AcceptsFrom u v (initCfg u.length v.length q)

end TwoWayTwoTapeAFA

/-- Generic state-embedding invariance for `AcceptsFrom`: if `f : Q₁ → Q₂` preserves `kind`,
`accept`, and `step` into a closed sub-automaton of `B`, then `B.AcceptsFrom` on `f`-images
matches `A.AcceptsFrom` identically. -/
theorem embedAFA_acceptsFrom {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeAFA Q₁ α) (B : TwoWayTwoTapeAFA Q₂ α) (f : Q₁ → Q₂)
    (hkind : ∀ q, B.kind (f q) = A.kind q)
    (hacc : ∀ q, B.accept (f q) = A.accept q)
    (hstep : ∀ q a₁ a₂, B.step (f q) a₁ a₂ = (A.step q a₁ a₂).map fun tr => (f tr.1, tr.2.1, tr.2.2))
    (u v : List α) (c : Cfg Q₁ u.length v.length) :
    B.AcceptsFrom u v ⟨f c.q, c.i, c.j⟩ ↔ A.AcceptsFrom u v c := by
  have hsucc : ∀ (x : Cfg Q₁ u.length v.length) (y : Cfg Q₂ u.length v.length),
      y ∈ B.succs u v ⟨f x.q, x.i, x.j⟩ ↔
      ∃ x' : Cfg Q₁ u.length v.length, y = ⟨f x'.q, x'.i, x'.j⟩ ∧ x' ∈ A.succs u v x := by
    intro x y
    rw [TwoWayTwoTapeAFA.mem_succs_iff]
    constructor
    · rintro ⟨d₁, d₂, hst, h1, h2⟩
      rw [hstep, List.mem_map] at hst
      obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := hst
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hqy, rfl, rfl⟩
      refine ⟨⟨r, y.i, y.j⟩, ?_, (A.mem_succs_iff u v x _).mpr ⟨e₁, e₂, hr, h1, h2⟩⟩
      rcases y with ⟨yq, yi, yj⟩; dsimp only at hqy; rw [hqy]
    · rintro ⟨x', rfl, hm⟩
      obtain ⟨d₁, d₂, hr, h1, h2⟩ := (A.mem_succs_iff u v x x').mp hm
      exact ⟨d₁, d₂, by rw [hstep]; exact List.mem_map.mpr ⟨(x'.q, d₁, d₂), hr, rfl⟩, h1, h2⟩
  constructor
  · intro h
    generalize heq : (⟨f c.q, c.i, c.j⟩ : Cfg Q₂ u.length v.length) = z at h
    induction h generalizing c with
    | acc ha => subst heq; exact .acc (by rwa [hacc] at ha)
    | exist hk hm _ ih =>
        subst heq
        obtain ⟨x', rfl, hmx⟩ := (hsucc c _).mp hm
        exact .exist (by rwa [hkind] at hk) hmx (ih x' rfl)
    | univ hk _ ih =>
        subst heq
        exact .univ (by rwa [hkind] at hk) fun x' hmx => ih _ ((hsucc c _).mpr ⟨x', rfl, hmx⟩) x' rfl
  · intro h
    induction h with
    | acc ha => exact .acc (by rw [hacc]; exact ha)
    | exist hk hm _ ih => exact .exist (by rw [hkind]; exact hk) ((hsucc _ _).mpr ⟨_, rfl, hm⟩) ih
    | univ hk _ ih =>
        refine .univ (by rw [hkind]; exact hk) fun y hy => ?_
        obtain ⟨x', rfl, hmx⟩ := (hsucc _ y).mp hy
        exact ih x' hmx

/-- A two-way two-tape nondeterministic finite automaton (`2N2TA`), corresponding to `Q_∀ = ∅`. -/
structure TwoWayTwoTapeNFA (Q α : Type) where
  -- Initial-state predicate (`I ⊆ Q`).
  init : Q → Bool
  -- Accepting-state predicate (`F ⊆ Q`).
  accept : Q → Bool
  -- Transition list `Δ(q, a₁, a₂)`.
  step : Q → TapeSym α → TapeSym α → List (Q × Move3 × Move3)
  -- Boundary safety: transitions never move `L` on `⊢` or `R` on `⊣`.
  boundary_safe : ∀ q a₁ a₂ q' d₁ d₂,
    (q', d₁, d₂) ∈ step q a₁ a₂ → d₁.validFor a₁ = true ∧ d₂.validFor a₂ = true

namespace TwoWayTwoTapeNFA

variable {Q α : Type}

/-- Canonical embedding of a `2N2TA` as a purely existential `2A2TA`. -/
def toAFA (N : TwoWayTwoTapeNFA Q α) : TwoWayTwoTapeAFA Q α where
  kind := fun _ => .exist
  init := N.init
  accept := N.accept
  step := N.step
  boundary_safe := N.boundary_safe

/-- Finite-step nondeterministic reachability from `c` to `c'` in `N` on `(u, v)`. -/
inductive ReachesNFA (N : TwoWayTwoTapeNFA Q α) (u v : List α) :
    Cfg Q u.length v.length → Cfg Q u.length v.length → Prop where
  -- Zero-step reachability.
  | refl (c) : ReachesNFA N u v c c
  -- One nondeterministic step followed by a finite path.
  | step {c c₁ c₂} : c₁ ∈ N.toAFA.succs u v c → ReachesNFA N u v c₁ c₂ →
      ReachesNFA N u v c c₂

/-- Transitivity of `ReachesNFA`. -/
theorem reachesNFA_trans {N : TwoWayTwoTapeNFA Q α} {u v : List α}
    {c₁ c₂ c₃ : Cfg Q u.length v.length}
    (h₁ : N.ReachesNFA u v c₁ c₂) (h₂ : N.ReachesNFA u v c₂ c₃) :
    N.ReachesNFA u v c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Acceptance predicate of a `2N2TA`: existence of a finite run from an initial configuration to
an accepting configuration. -/
def Accepts (N : TwoWayTwoTapeNFA Q α) (u v : List α) : Prop :=
  ∃ q : Q, N.init q = true ∧ ∃ c : Cfg Q u.length v.length,
    N.ReachesNFA u v (initCfg u.length v.length q) c ∧ N.accept c.q = true

/-- `N.toAFA.AcceptsFrom u v c` holds iff `c` reaches an accepting configuration via `ReachesNFA`. -/
theorem toAFA_acceptsFrom_iff_reaches (N : TwoWayTwoTapeNFA Q α) (u v : List α)
    (c : Cfg Q u.length v.length) :
    N.toAFA.AcceptsFrom u v c ↔
      ∃ c' : Cfg Q u.length v.length, N.ReachesNFA u v c c' ∧ N.accept c'.q = true := by
  constructor
  · intro h
    induction h with
    | acc hacc => exact ⟨_, .refl _, hacc⟩
    | exist _ hstep _ ih => obtain ⟨c₂, hr, hacc⟩ := ih; exact ⟨c₂, .step hstep hr, hacc⟩
    | univ hk _ => cases hk
  · rintro ⟨c', hr, hacc⟩
    induction hr with
    | refl => exact .acc hacc
    | step hs _ ih => exact .exist rfl hs (ih hacc)

/-- `2N2TA` acceptance coincides identically with `N.toAFA.Accepts`. -/
theorem accepts_iff_toAFA (N : TwoWayTwoTapeNFA Q α) (u v : List α) :
    N.Accepts u v ↔ N.toAFA.Accepts u v := by
  unfold Accepts TwoWayTwoTapeAFA.Accepts
  constructor
  · rintro ⟨q, hi, c, hr, hacc⟩; exact ⟨q, hi, (N.toAFA_acceptsFrom_iff_reaches u v _).mpr ⟨c, hr, hacc⟩⟩
  · rintro ⟨q, hi, ha⟩
    obtain ⟨c, hr, hacc⟩ := (N.toAFA_acceptsFrom_iff_reaches u v _).mp ha
    exact ⟨q, hi, c, hr, hacc⟩

end TwoWayTwoTapeNFA

/-- A two-way two-tape deterministic finite automaton (`2D2TA`). -/
structure TwoWayTwoTapeDFA (Q α : Type) where
  -- Single initial state.
  start : Q
  -- Accepting-state predicate (`F ⊆ Q`).
  accept : Q → Bool
  -- Deterministic partial transition function `δ(q, a₁, a₂)`.
  step : Q → TapeSym α → TapeSym α → Option (Q × Move3 × Move3)
  -- Boundary safety: transitions never move `L` on `⊢` or `R` on `⊣`.
  boundary_safe : ∀ q a₁ a₂ q' d₁ d₂,
    step q a₁ a₂ = some (q', d₁, d₂) → d₁.validFor a₁ = true ∧ d₂.validFor a₂ = true

namespace TwoWayTwoTapeDFA

variable {Q α : Type}

/-- Single deterministic configuration step on input `(u, v)`. -/
def stepCfg (D : TwoWayTwoTapeDFA Q α) (u v : List α) (c : Cfg Q u.length v.length) :
    Option (Cfg Q u.length v.length) :=
  match D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
  | none => none
  | some (q', d₁, d₂) =>
      match Move3.stepPos u.length c.i d₁, Move3.stepPos v.length c.j d₂ with
      | some i', some j' => some ⟨q', i', j'⟩
      | _, _ => none

/-- Exact characterization of `D.stepCfg u v c = some c'`. -/
theorem stepCfg_eq_some_iff (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    (c c' : Cfg Q u.length v.length) :
    D.stepCfg u v c = some c' ↔
      ∃ d₁ d₂ : Move3,
        D.step c.q (tapeAt u c.i) (tapeAt v c.j) = some (c'.q, d₁, d₂) ∧
        Move3.stepPos u.length c.i d₁ = some c'.i ∧
        Move3.stepPos v.length c.j d₂ = some c'.j := by
  unfold stepCfg
  cases hs : D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
  | none => simp
  | some tr =>
      rcases tr with ⟨q', d₁, d₂⟩
      have ⟨hv₁, hv₂⟩ := D.boundary_safe _ _ _ _ _ _ hs
      have h1 := stepPos_eq_some_ofValid u c.i d₁ hv₁
      have h2 := stepPos_eq_some_ofValid v c.j d₂ hv₂
      dsimp only; rw [h1, h2]
      constructor
      · intro heq; simp only [Option.some.injEq] at heq; subst heq
        exact ⟨d₁, d₂, rfl, h1, h2⟩
      · rintro ⟨d₁', d₂', heq, h1', h2'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨hq', rfl, rfl⟩
        rw [h1, Option.some.injEq] at h1'; rw [h2, Option.some.injEq] at h2'
        rcases c' with ⟨cq', ci', cj'⟩; dsimp only at hq' h1' h2'
        rw [hq', h1', h2']

/-- `D.stepCfg u v c = none` iff `D.step c.q (tapeAt u c.i) (tapeAt v c.j) = none`. -/
theorem stepCfg_eq_none_iff (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    (c : Cfg Q u.length v.length) :
    D.stepCfg u v c = none ↔ D.step c.q (tapeAt u c.i) (tapeAt v c.j) = none := by
  unfold stepCfg
  cases hs : D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
  | none => simp
  | some tr =>
      rcases tr with ⟨q', d₁, d₂⟩
      have ⟨hv₁, hv₂⟩ := D.boundary_safe _ _ _ _ _ _ hs
      dsimp only
      rw [stepPos_eq_some_ofValid u c.i d₁ hv₁, stepPos_eq_some_ofValid v c.j d₂ hv₂]
      simp

/-- Multi-step partial deterministic run from configuration `c`. -/
def runFrom (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    ℕ → Cfg Q u.length v.length → Option (Cfg Q u.length v.length)
  | 0, c => some c
  | t + 1, c => (D.stepCfg u v c).bind (D.runFrom u v t)

/-- `runFrom` composition law `t₁ + t₂`. -/
theorem runFrom_add (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    ∀ (t₁ t₂ : ℕ) (c : Cfg Q u.length v.length),
      D.runFrom u v (t₁ + t₂) c = (D.runFrom u v t₁ c).bind (D.runFrom u v t₂)
  | 0, _, _ => by simp [runFrom]
  | t₁ + 1, t₂, c => by
      rw [Nat.succ_add, runFrom, runFrom]
      cases D.stepCfg u v c with
      | none => rfl
      | some c₁ => exact D.runFrom_add u v t₁ t₂ c₁

/-- `ReachesIn (D.stepCfg u v) t c c'` holds iff `D.runFrom u v t c = some c'`. -/
theorem reachesIn_iff_runFrom (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    ∀ (t : ℕ) (c c' : Cfg Q u.length v.length),
      ReachesIn (D.stepCfg u v) t c c' ↔ D.runFrom u v t c = some c'
  | 0, c, c' => ⟨fun h => by cases h; rfl, fun h => by cases h; exact .refl c⟩
  | t + 1, c, c' => by
      constructor
      · intro h
        cases h with
        | step hs hr => simp only [runFrom, hs, Option.bind_some]; exact (D.reachesIn_iff_runFrom u v t _ _).mp hr
      · intro h
        simp only [runFrom] at h
        cases hs : D.stepCfg u v c with
        | none => rw [hs] at h; cases h
        | some c₁ => rw [hs, Option.bind_some] at h; exact .step hs ((D.reachesIn_iff_runFrom u v t c₁ c').mpr h)

/-- Deterministic acceptance: starting from `(D.start, 0, 0)`, some step visits an accepting state. -/
def Accepts (D : TwoWayTwoTapeDFA Q α) (u v : List α) : Prop :=
  ∃ t : ℕ, ∃ c : Cfg Q u.length v.length,
    D.runFrom u v t (initCfg u.length v.length D.start) = some c ∧ D.accept c.q = true

/-- Deterministic halting: from `(D.start, 0, 0)`, the machine reaches a halting configuration
(with `stepCfg = none`) in finitely many steps. -/
def HaltsOn (D : TwoWayTwoTapeDFA Q α) (u v : List α) : Prop :=
  ∃ t : ℕ, ∃ c : Cfg Q u.length v.length,
    D.runFrom u v t (initCfg u.length v.length D.start) = some c ∧ D.stepCfg u v c = none

/-- Always-halting predicate on a `2D2TA`. -/
def AlwaysHalts (D : TwoWayTwoTapeDFA Q α) : Prop :=
  ∀ u v : List α, D.HaltsOn u v

/-- Canonical embedding of a `2D2TA` into a `2N2TA` (requires `[DecidableEq Q]`). -/
def toNFA [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) : TwoWayTwoTapeNFA Q α where
  init := fun q => decide (q = D.start)
  accept := D.accept
  step := fun q a₁ a₂ => (D.step q a₁ a₂).toList
  boundary_safe := fun q a₁ a₂ q' d₁ d₂ h => D.boundary_safe q a₁ a₂ q' d₁ d₂ (Option.mem_toList.mp h)

/-- Canonical embedding of a `2D2TA` into a `2A2TA`. -/
def toAFA [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) : TwoWayTwoTapeAFA Q α :=
  D.toNFA.toAFA

/-- Successor list of `D.toAFA` matches `D.stepCfg`. -/
theorem mem_toAFA_succs_iff [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    (c c' : Cfg Q u.length v.length) :
    c' ∈ D.toAFA.succs u v c ↔ D.stepCfg u v c = some c' := by
  rw [TwoWayTwoTapeAFA.mem_succs_iff, D.stepCfg_eq_some_iff]
  simp [toAFA, TwoWayTwoTapeNFA.toAFA, toNFA, Option.mem_toList]

/-- `ReachesNFA` on `D.toNFA` coincides with `Reaches (D.stepCfg u v)`. -/
theorem reachesNFA_iff_reaches [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    (c c' : Cfg Q u.length v.length) :
    D.toNFA.ReachesNFA u v c c' ↔ Reaches (D.stepCfg u v) c c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .refl _⟩
    | step hs _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .step ((D.mem_toAFA_succs_iff u v _ _).mp hs) hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact .refl _
    | step hs _ ih => exact .step ((D.mem_toAFA_succs_iff u v _ _).mpr hs) ih

/-- `D.Accepts u v` coincides with `D.toNFA.Accepts u v`. -/
theorem accepts_iff_toNFA [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    D.Accepts u v ↔ D.toNFA.Accepts u v := by
  unfold Accepts TwoWayTwoTapeNFA.Accepts
  constructor
  · rintro ⟨t, c, hr, hacc⟩
    exact ⟨D.start, by simp [toNFA], c,
      (D.reachesNFA_iff_reaches u v _ _).mpr ⟨t, (D.reachesIn_iff_runFrom u v t _ _).mpr hr⟩, hacc⟩
  · rintro ⟨q, hi, c, hr, hacc⟩
    have hq : q = D.start := by simpa [toNFA] using hi
    subst hq
    obtain ⟨t, ht⟩ := (D.reachesNFA_iff_reaches u v _ _).mp hr
    exact ⟨t, c, (D.reachesIn_iff_runFrom u v t _ _).mp ht, hacc⟩

/-- `D.Accepts u v` coincides with `D.toAFA.Accepts u v`. -/
theorem accepts_iff_toAFA [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    D.Accepts u v ↔ D.toAFA.Accepts u v := by
  rw [D.accepts_iff_toNFA, TwoWayTwoTapeNFA.accepts_iff_toAFA]; rfl

end TwoWayTwoTapeDFA

/-- Class of binary word relations recognized by a finite-state `2D2TA`. -/
def In2D2TA {α : Type} (R : List α → List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (D : TwoWayTwoTapeDFA Q α),
    ∀ u v, D.Accepts u v ↔ R u v

/-- Class of binary word relations recognized by a finite-state `2N2TA`. -/
def In2N2TA {α : Type} (R : List α → List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (N : TwoWayTwoTapeNFA Q α),
    ∀ u v, N.Accepts u v ↔ R u v

/-- Class of binary word relations recognized by a finite-state `2A2TA`. -/
def In2A2TA {α : Type} (R : List α → List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : TwoWayTwoTapeAFA Q α),
    ∀ u v, A.Accepts u v ↔ R u v

/-- Class `co-2A2TA`: binary word relations whose complement is in `2A2TA`. -/
def InCo2A2TA {α : Type} (R : List α → List α → Prop) : Prop :=
  In2A2TA (fun u v => ¬ R u v)

/-- Inclusion `2D2TA ⊆ 2N2TA`. -/
theorem in2D2TA_subset_in2N2TA {α : Type} {R : List α → List α → Prop}
    (h : In2D2TA R) : In2N2TA R := by
  obtain ⟨Q, _, _, D, hD⟩ := h
  exact ⟨Q, inferInstance, inferInstance, D.toNFA, fun u v => (D.accepts_iff_toNFA u v).symm.trans (hD u v)⟩

/-- Inclusion `2N2TA ⊆ 2A2TA`. -/
theorem in2N2TA_subset_in2A2TA {α : Type} {R : List α → List α → Prop}
    (h : In2N2TA R) : In2A2TA R := by
  obtain ⟨Q, _, _, N, hN⟩ := h
  exact ⟨Q, inferInstance, inferInstance, N.toAFA, fun u v => (N.accepts_iff_toAFA u v).symm.trans (hN u v)⟩

/-- Inclusion `2D2TA ⊆ 2A2TA`. -/
theorem in2D2TA_subset_in2A2TA {α : Type} {R : List α → List α → Prop}
    (h : In2D2TA R) : In2A2TA R :=
  in2N2TA_subset_in2A2TA (in2D2TA_subset_in2N2TA h)

/-! ## Section 3: Zero-Black-Box Monotone Finite Attractor & Rejection Certificates -/

/-- Computable `t`-step monotone finite attractor `W_t` on the configuration graph of `A` on
`(u, v)`: `attractorBool A u v t c = true` iff `c` has a finite accepting run tree of height
`< t`. -/
def attractorBool {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    ℕ → Cfg Q u.length v.length → Bool
  | 0, _ => false
  | t + 1, c =>
      A.accept c.q ||
      match A.kind c.q with
      | .exist => (A.succs u v c).any (attractorBool A u v t)
      | .univ => (A.succs u v c).all (attractorBool A u v t)

/-- Monotonicity of `attractorBool` in `t`: one extra step preserves acceptance. -/
theorem attractorBool_mono_succ {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    ∀ (t : ℕ) (c : Cfg Q u.length v.length),
      attractorBool A u v t c = true → attractorBool A u v (t + 1) c = true
  | 0, _, h => by cases h
  | t + 1, c, h => by
      simp only [attractorBool, Bool.or_eq_true] at h ⊢
      rcases h with hacc | hbr
      · exact Or.inl hacc
      · right
        cases hk : A.kind c.q
        · rw [hk] at hbr; rw [List.any_eq_true] at hbr ⊢
          obtain ⟨c', hm, ht⟩ := hbr
          exact ⟨c', hm, attractorBool_mono_succ A u v t c' ht⟩
        · rw [hk] at hbr; rw [List.all_eq_true] at hbr ⊢
          exact fun c' hm => attractorBool_mono_succ A u v t c' (hbr c' hm)

/-- Monotonicity of `attractorBool` for any `t₁ ≤ t₂`. -/
theorem attractorBool_mono {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {c : Cfg Q u.length v.length}
    (h : attractorBool A u v t₁ c = true) : attractorBool A u v t₂ c = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact attractorBool_mono_succ A u v (t₁ + d) c ih

/-- Soundness of the finite attractor: `attractorBool A u v t c = true` implies
`A.AcceptsFrom u v c`. -/
theorem attractorBool_sound {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    ∀ (t : ℕ) (c : Cfg Q u.length v.length),
      attractorBool A u v t c = true → A.AcceptsFrom u v c
  | 0, _, h => by cases h
  | t + 1, c, h => by
      simp only [attractorBool, Bool.or_eq_true] at h
      rcases h with hacc | hbr
      · exact .acc hacc
      · cases hk : A.kind c.q
        · rw [hk, List.any_eq_true] at hbr
          obtain ⟨c', hm, ht⟩ := hbr
          exact .exist hk hm (attractorBool_sound A u v t c' ht)
        · rw [hk, List.all_eq_true] at hbr
          exact .univ hk fun c' hm => attractorBool_sound A u v t c' (hbr c' hm)

private theorem list_uniform_attractor {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    ∀ L : List (Cfg Q u.length v.length),
      (∀ x ∈ L, ∃ t, attractorBool A u v t x = true) →
      ∃ T, ∀ x ∈ L, attractorBool A u v T x = true
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | x :: xs, hall => by
      obtain ⟨t₁, ht₁⟩ := hall x (List.mem_cons_self ..)
      obtain ⟨T₂, hT₂⟩ := list_uniform_attractor A u v xs fun y hy => hall y (List.mem_cons_of_mem x hy)
      refine ⟨max t₁ T₂, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hys
      · exact attractorBool_mono A u v (le_max_left _ _) ht₁
      · exact attractorBool_mono A u v (le_max_right _ _) (hT₂ y hys)

/-- Completeness of the unbounded attractor: every finite accepting run tree has some finite height
`t` witnessed by `attractorBool`. -/
theorem acceptsFrom_implies_exists_attractorBool {Q α : Type}
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) {c : Cfg Q u.length v.length}
    (h : A.AcceptsFrom u v c) :
    ∃ t : ℕ, attractorBool A u v t c = true := by
  induction h with
  | acc hacc => exact ⟨1, by simp [attractorBool, hacc]⟩
  | exist hk hm _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, by simp only [attractorBool, hk, Bool.or_eq_true]; exact Or.inr (List.any_eq_true.mpr ⟨_, hm, ht⟩)⟩
  | univ hk _ ih =>
      obtain ⟨T, hT⟩ := list_uniform_attractor A u v (A.succs u v _) ih
      exact ⟨T + 1, by simp only [attractorBool, hk, Bool.or_eq_true]; exact Or.inr (List.all_eq_true.mpr hT)⟩

/-- Finite attractor set `W_t` as a `Finset` of configurations. -/
def attractorSet {Q α : Type} [Fintype Q] (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (t : ℕ) : Finset (Cfg Q u.length v.length) :=
  Finset.univ.filter fun c => attractorBool A u v t c = true

private theorem attractorBool_fixed_add {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {t : ℕ} (hfix : ∀ c, attractorBool A u v (t + 1) c = attractorBool A u v t c) :
    ∀ d c, attractorBool A u v (t + d) c = attractorBool A u v t c
  | 0, _ => rfl
  | d + 1, c => by
      have ih := attractorBool_fixed_add A u v hfix d
      have hstep : attractorBool A u v (t + (d + 1)) c = attractorBool A u v (t + 1) c := by
        rw [show t + (d + 1) = (t + d) + 1 by omega]
        simp only [attractorBool]
        congr 1
        cases A.kind c.q
        · apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, List.any_eq_true]
          exact ⟨fun ⟨x, hx, hxt⟩ => ⟨x, hx, by rwa [ih x] at hxt⟩,
                 fun ⟨x, hx, hxt⟩ => ⟨x, hx, by rwa [ih x]⟩⟩
        · apply Bool.eq_iff_iff.mpr
          rw [List.all_eq_true, List.all_eq_true]
          exact ⟨fun hall x hx => by rw [← ih x]; exact hall x hx,
                 fun hall x hx => by rw [ih x]; exact hall x hx⟩
      rw [hstep, hfix c]

/-- **Finite-Space Stabilization (`W_{|Cfg| + 1} = W_{|Cfg|}`):**
Since `W_0 = ∅ ⊆ W_1 ⊆ ... ⊆ univ` inside the finite space `Cfg Q |u| |v|`, the monotone
attractor stabilizes at or before `t = Fintype.card (Cfg Q |u| |v|)`. -/
theorem attractorBool_stabilizes {Q α : Type} [Fintype Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    ∀ c : Cfg Q u.length v.length,
      attractorBool A u v (Fintype.card (Cfg Q u.length v.length) + 1) c =
        attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) c := by
  set N := Fintype.card (Cfg Q u.length v.length)
  have hsub : ∀ t, attractorSet A u v t ⊆ attractorSet A u v (t + 1) := fun t c hc => by
    simp only [attractorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact attractorBool_mono_succ A u v t c hc
  have hgrowth : ∀ k, (∃ t ≤ k, ∀ c, attractorBool A u v (t + 1) c = attractorBool A u v t c) ∨
      k ≤ (attractorSet A u v k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
        rcases ih with ⟨t, ht, hfix⟩ | hcard
        · exact Or.inl ⟨t, Nat.le_succ_of_le ht, hfix⟩
        · by_cases heq : attractorSet A u v k = attractorSet A u v (k + 1)
          · left
            refine ⟨k, Nat.le_succ k, fun c => ?_⟩
            have hm : c ∈ attractorSet A u v k ↔ c ∈ attractorSet A u v (k + 1) := by rw [heq]
            simp only [attractorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            cases h1 : attractorBool A u v (k + 1) c <;> cases h0 : attractorBool A u v k c
            · rfl
            · exact absurd (hm.mp h0) (by rw [h1]; decide)
            · exact absurd (hm.mpr h1) (by rw [h0]; decide)
            · rfl
          · right
            have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, heq⟩)
            omega
  rcases hgrowth N with ⟨t, hle, hfix⟩ | hcard
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    intro c
    rw [hd, show t + d + 1 = t + (d + 1) by omega,
      attractorBool_fixed_add A u v hfix (d + 1) c, attractorBool_fixed_add A u v hfix d c]
  · have huniv : attractorSet A u v N = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    intro c
    have htrue : attractorBool A u v N c = true := by
      have : c ∈ attractorSet A u v N := by rw [huniv]; exact Finset.mem_univ c
      simpa [attractorSet] using this
    rw [htrue, attractorBool_mono_succ A u v N c htrue]

/-- Exact finite-horizon characterization of `AcceptsFrom`: `A.AcceptsFrom u v c` iff
`attractorBool A u v |Cfg| c = true`. -/
theorem acceptsFrom_iff_attractorBool_card {Q α : Type} [Fintype Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) (c : Cfg Q u.length v.length) :
    A.AcceptsFrom u v c ↔
      attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) c = true := by
  set N := Fintype.card (Cfg Q u.length v.length)
  constructor
  · intro h
    obtain ⟨t, ht⟩ := acceptsFrom_implies_exists_attractorBool A u v h
    by_cases hle : t ≤ N
    · exact attractorBool_mono A u v hle ht
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show N ≤ t by omega)
      rw [hd] at ht
      rwa [attractorBool_fixed_add A u v (attractorBool_stabilizes A u v) d c] at ht
  · exact attractorBool_sound A u v N c

/-- Entry of a positional rejection certificate `τ(q, i, j)` (`⊥`, `⊤`, or a chosen universal
transition `(q', d₁, d₂)`). -/
inductive RejectCell (Q : Type) where
  -- Configuration `(q, i, j)` is unreachable under the rejection strategy (`⊥`).
  | bot
  -- Existential configuration `(q, i, j)` is reachable (`⊤`).
  | top
  -- Universal configuration `(q, i, j)` is reachable with chosen move `(q', d₁, d₂)`.
  | strat (q' : Q) (d₁ d₂ : Move3)
  deriving DecidableEq, Repr

/-- Positional rejection certificate (`ProofOfReject`, CartonES17 pp. 9–10 conditions 1–4)
certifying that `A` has no accepting run tree on `(u, v)`. -/
structure ProofOfReject {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) where
  -- Cell annotation `τ(q, i, j)` for every configuration `(q, i, j)`.
  cell : Cfg Q u.length v.length → RejectCell Q
  -- Condition 1: every initial configuration `(q, 0, 0)` with `q ∈ I` is allowed (`≠ ⊥`).
  init_allowed : ∀ q : Q, A.init q = true → cell (initCfg u.length v.length q) ≠ .bot
  -- Condition 2: no accepting configuration (`q ∈ F`) is allowed (`= ⊥`).
  accept_bot : ∀ c : Cfg Q u.length v.length, A.accept c.q = true → cell c = .bot
  -- Condition 3: every allowed existential configuration is `⊤` and all its successors are allowed.
  exist_closed : ∀ c : Cfg Q u.length v.length,
    A.kind c.q = .exist → cell c ≠ .bot →
      cell c = .top ∧ ∀ c' ∈ A.succs u v c, cell c' ≠ .bot
  -- Condition 4: every allowed universal configuration selects a valid transition whose target is
  -- allowed.
  univ_closed : ∀ c : Cfg Q u.length v.length,
    A.kind c.q = .univ → cell c ≠ .bot →
      ∃ q' d₁ d₂ i' j',
        cell c = .strat q' d₁ d₂ ∧
        (q', d₁, d₂) ∈ A.step c.q (tapeAt u c.i) (tapeAt v c.j) ∧
        Move3.stepPos u.length c.i d₁ = some i' ∧
        Move3.stepPos v.length c.j d₂ = some j' ∧
        cell ⟨q', i', j'⟩ ≠ .bot

/-- Soundness of `ProofOfReject`: any allowed configuration cannot have a finite accepting run. -/
theorem proofOfReject_not_acceptsFrom {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    (P : ProofOfReject A u v) {c : Cfg Q u.length v.length}
    (ha : A.AcceptsFrom u v c) : P.cell c = .bot := by
  induction ha with
  | acc hacc => exact P.accept_bot _ hacc
  | exist hk hm _ ih => by_contra hne; exact (P.exist_closed _ hk hne).2 _ hm ih
  | univ hk _ ih =>
      by_contra hne
      obtain ⟨q', d₁, d₂, i', j', _, hst, h1, h2, hall⟩ := P.univ_closed _ hk hne
      exact hall (ih _ ((A.mem_succs_iff u v _ _).mpr ⟨d₁, d₂, hst, h1, h2⟩))

/-- Soundness of `ProofOfReject`: existence of a rejection certificate implies `¬ A.Accepts u v`. -/
theorem proofOfReject_implies_not_accepts {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    (P : ProofOfReject A u v) : ¬ A.Accepts u v := fun ⟨q, hi, ha⟩ =>
  P.init_allowed q hi (proofOfReject_not_acceptsFrom P ha)

/-- Computably picks the first transition `(q', d₁, d₂)` in `L` whose target lies outside the
attractor `W_N`. -/
def pickRejectStep {Q α : Type} [Fintype Q] (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (c : Cfg Q u.length v.length) : List (Q × Move3 × Move3) → RejectCell Q
  | [] => .bot
  | (q', d₁, d₂) :: rest =>
      match Move3.stepPos u.length c.i d₁, Move3.stepPos v.length c.j d₂ with
      | some i', some j' =>
          if attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨q', i', j'⟩ == false then
            .strat q' d₁ d₂
          else
            pickRejectStep A u v c rest
      | _, _ => pickRejectStep A u v c rest

private theorem pickRejectStep_spec {Q α : Type} [Fintype Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) (c : Cfg Q u.length v.length) :
    ∀ L : List (Q × Move3 × Move3),
      (∃ tr ∈ L, ∃ i' j',
        Move3.stepPos u.length c.i tr.2.1 = some i' ∧
        Move3.stepPos v.length c.j tr.2.2 = some j' ∧
        attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨tr.1, i', j'⟩ = false) →
      ∃ q' d₁ d₂ i' j',
        pickRejectStep A u v c L = .strat q' d₁ d₂ ∧
        (q', d₁, d₂) ∈ L ∧
        Move3.stepPos u.length c.i d₁ = some i' ∧
        Move3.stepPos v.length c.j d₂ = some j' ∧
        attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨q', i', j'⟩ = false
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | (q', d₁, d₂) :: rest, hex => by
      have htail : ∀ (hnot : ¬ ∃ i' j', Move3.stepPos u.length c.i d₁ = some i' ∧
          Move3.stepPos v.length c.j d₂ = some j' ∧
          attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨q', i', j'⟩ = false),
          ∃ q₁ e₁ e₂ i₁ j₁, pickRejectStep A u v c rest = .strat q₁ e₁ e₂ ∧
            (q₁, e₁, e₂) ∈ (q', d₁, d₂) :: rest ∧ Move3.stepPos u.length c.i e₁ = some i₁ ∧
            Move3.stepPos v.length c.j e₂ = some j₁ ∧
            attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨q₁, i₁, j₁⟩ = false := fun hnot => by
        obtain ⟨tr, hm, i'', j'', ht1, ht2, hf⟩ := hex
        have hmem_rest : tr ∈ rest := by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact absurd ⟨i'', j'', ht1, ht2, hf⟩ hnot
          · exact hr
        obtain ⟨q₁, e₁, e₂, i₁, j₁, hp, hm', h1', h2', hf'⟩ :=
          pickRejectStep_spec A u v c rest ⟨tr, hmem_rest, i'', j'', ht1, ht2, hf⟩
        exact ⟨q₁, e₁, e₂, i₁, j₁, hp, List.mem_cons_of_mem _ hm', h1', h2', hf'⟩
      unfold pickRejectStep
      cases h1 : Move3.stepPos u.length c.i d₁ with
      | none => exact htail fun ⟨_, _, ht1, _, _⟩ => by rw [h1] at ht1; cases ht1
      | some i' =>
          cases h2 : Move3.stepPos v.length c.j d₂ with
          | none => exact htail fun ⟨_, _, _, ht2, _⟩ => by rw [h2] at ht2; cases ht2
          | some j' =>
              dsimp only
              cases hval : attractorBool A u v (Fintype.card (Cfg Q u.length v.length)) ⟨q', i', j'⟩
              · simp only [beq_self_eq_true, ↓reduceIte]
                exact ⟨q', d₁, d₂, i', j', rfl, List.mem_cons_self .., h1, h2, hval⟩
              · simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
                exact htail fun ⟨i'', j'', ht1, ht2, hf'⟩ => by
                  rw [h1, Option.some.injEq] at ht1; rw [h2, Option.some.injEq] at ht2
                  subst ht1; subst ht2; rw [hval] at hf'; cases hf'

/-- **Zero-Black-Box Positional Rejection Certificate Extraction:**
Directly constructs a computable `ProofOfReject A u v` from the complement of the stabilized
monotone attractor `W_{|Cfg|}` whenever `¬ A.Accepts u v` (eliminating external positional game
determinacy). -/
def extractProofOfReject {Q α : Type} [Fintype Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) (hrej : ¬ A.Accepts u v) :
    ProofOfReject A u v :=
  let N := Fintype.card (Cfg Q u.length v.length)
  let cellFn : Cfg Q u.length v.length → RejectCell Q := fun c =>
    if attractorBool A u v N c then .bot
    else match A.kind c.q with
      | .exist => .top
      | .univ => pickRejectStep A u v c (A.step c.q (tapeAt u c.i) (tapeAt v c.j))
  have huniv_witness : ∀ c, attractorBool A u v N c = false → A.kind c.q = .univ →
      ∃ c' ∈ A.succs u v c, attractorBool A u v N c' = false := by
    intro c hf hk
    have hfix := attractorBool_stabilizes A u v c
    rw [hf] at hfix
    have hall_false : (A.succs u v c).all (attractorBool A u v N) = false := by
      simp only [attractorBool, hk] at hfix
      cases hacc : A.accept c.q <;> simp [hacc] at hfix ⊢; exact hfix
    by_contra hno
    have hall : (A.succs u v c).all (attractorBool A u v N) = true := List.all_eq_true.mpr fun c' hm => by
      cases hb : attractorBool A u v N c'
      · exact absurd ⟨c', hm, hb⟩ hno
      · rfl
    rw [hall] at hall_false; cases hall_false
  have hcell_ne_bot : ∀ c, attractorBool A u v N c = false → cellFn c ≠ .bot := by
    intro c hf
    dsimp only [cellFn]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases hk : A.kind c.q
    · intro h; cases h
    · obtain ⟨c', hm, hcf⟩ := huniv_witness c hf hk
      obtain ⟨d₁, d₂, hst, h1, h2⟩ := (A.mem_succs_iff u v c c').mp hm
      obtain ⟨q', d₁', d₂', i', j', hp, _, _, _, _⟩ :=
        pickRejectStep_spec A u v c _ ⟨(c'.q, d₁, d₂), hst, c'.i, c'.j, h1, h2, hcf⟩
      rw [hp]; intro h; cases h
  have hcell_bot_of_true : ∀ c, attractorBool A u v N c = true → cellFn c = .bot := fun c ht => by
    dsimp only [cellFn]; simp [ht]
  { cell := cellFn
    init_allowed := fun q hi => by
      have hf : attractorBool A u v N (initCfg u.length v.length q) = false := by
        cases hb : attractorBool A u v N (initCfg u.length v.length q)
        · rfl
        · exact absurd ⟨q, hi, (acceptsFrom_iff_attractorBool_card A u v _).mpr hb⟩ hrej
      exact hcell_ne_bot _ hf
    accept_bot := fun c hacc => by
      have hfix := attractorBool_stabilizes A u v c
      have h1 : attractorBool A u v (N + 1) c = true := by simp [attractorBool, hacc]
      rw [h1] at hfix; exact hcell_bot_of_true c hfix.symm
    exist_closed := fun c hk hne => by
      have hf : attractorBool A u v N c = false := by
        cases hb : attractorBool A u v N c
        · rfl
        · exact absurd (hcell_bot_of_true c hb) hne
      have hfix := attractorBool_stabilizes A u v c
      rw [hf] at hfix
      refine ⟨by dsimp only [cellFn]; simp [hf, hk], fun c' hm => ?_⟩
      have hcf : attractorBool A u v N c' = false := by
        cases hb' : attractorBool A u v N c'
        · rfl
        · exfalso
          have h1 : attractorBool A u v (N + 1) c = true := by
            simp only [attractorBool, hk, Bool.or_eq_true]
            exact Or.inr (List.any_eq_true.mpr ⟨c', hm, hb'⟩)
          rw [h1] at hfix; cases hfix
      exact hcell_ne_bot c' hcf
    univ_closed := fun c hk hne => by
      have hf : attractorBool A u v N c = false := by
        cases hb : attractorBool A u v N c
        · rfl
        · exact absurd (hcell_bot_of_true c hb) hne
      obtain ⟨c', hm, hcf⟩ := huniv_witness c hf hk
      obtain ⟨d₁, d₂, hst, h1, h2⟩ := (A.mem_succs_iff u v c c').mp hm
      obtain ⟨q', d₁', d₂', i', j', hp, hst', h1', h2', hcf'⟩ :=
        pickRejectStep_spec A u v c _ ⟨(c'.q, d₁, d₂), hst, c'.i, c'.j, h1, h2, hcf⟩
      exact ⟨q', d₁', d₂', i', j', by dsimp only [cellFn]; simp [hf, hk, hp], hst', h1', h2',
        hcell_ne_bot _ hcf'⟩ }

/-- **Zero-Black-Box Acceptance/Rejection Duality:**
For any finite-state `2A2TA` `A`, `A` rejects `(u, v)` iff there exists a positional
`ProofOfReject A u v`. -/
theorem accepts_iff_no_proofOfReject {Q α : Type} [Fintype Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    A.Accepts u v ↔ IsEmpty (ProofOfReject A u v) :=
  ⟨fun ha => ⟨fun P => proofOfReject_implies_not_accepts P ha⟩,
   fun hne => by by_contra hrej; exact hne.false (extractProofOfReject A u v hrej)⟩

/-- Full transition set `Δ ⊆ Q × Σ_⊢⊣ × Σ_⊢⊣ × Q × Move3 × Move3` as a `Finset`. -/
def deltaFinset {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) :
    Finset (Q × TapeSym α × TapeSym α × Q × Move3 × Move3) :=
  Finset.univ.filter fun t => (t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) ∈ A.step t.1 t.2.1 t.2.2.1

/-- Transition-relation cardinality `|Δ|` of a finite-state `2A2TA`. -/
def deltaSize {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) : ℕ :=
  (deltaFinset A).card

/-- Single-cell codomain `{⊥, ⊤} ∪ Δ` for bounding the number of distinct tape-2 slices `τ_M`
(`|SliceCell A| = |Δ| + 2`, avoiding the `|Δ| = 0` off-by-one bug). -/
abbrev SliceCell {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) : Type :=
  Option (Option { t // t ∈ deltaFinset A })

/-- Exact cardinality of a single slice cell: `|Δ| + 2`. -/
theorem card_sliceCell {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) :
    Fintype.card (SliceCell A) = deltaSize A + 2 := by
  unfold SliceCell deltaSize
  simp only [Fintype.card_option, Fintype.card_coe]

/-- Single tape-2 slice `τ_M : Fin (m + 2) → Q → SliceCell A` for a tape-1 word of length `m`. -/
abbrev Tape2Slice {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) (m : ℕ) : Type :=
  Fin (m + 2) → Q → SliceCell A

/-- Exact cardinality of the single-slice space: `((|Δ| + 2) ^ |Q|) ^ (m + 2)`. -/
theorem card_tape2Slice {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayTwoTapeAFA Q α) (m : ℕ) :
    Fintype.card (Tape2Slice A m) = ((deltaSize A + 2) ^ Fintype.card Q) ^ (m + 2) := by
  unfold Tape2Slice
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, card_sliceCell]

/-- Encodes the single tape-2 slice `j` of a `ProofOfReject A u v` into `Tape2Slice A u.length`. -/
def proofSlice {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayTwoTapeAFA Q α} {u v : List α} (P : ProofOfReject A u v)
    (j : Fin (v.length + 2)) : Tape2Slice A u.length :=
  fun i q =>
    match P.cell ⟨q, i, j⟩ with
    | .bot => none
    | .top => some none
    | .strat q' d₁ d₂ =>
        if hmem : (q, tapeAt u i, tapeAt v j, q', d₁, d₂) ∈ deltaFinset A then
          some (some ⟨(q, tapeAt u i, tapeAt v j, q', d₁, d₂), hmem⟩)
        else none

/-- If two rejection certificates for inputs sharing tape 1 `u` have the same encoded `proofSlice`
at `j₁`/`j₂`, then their `cell` values coincide on that slice. -/
theorem proofSlice_eq_implies_cell_eq {Q α : Type} [Fintype Q] [Fintype α]
    [DecidableEq Q] [DecidableEq α] {A : TwoWayTwoTapeAFA Q α} {u v₁ v₂ : List α}
    (P₁ : ProofOfReject A u v₁) (P₂ : ProofOfReject A u v₂)
    (j₁ : Fin (v₁.length + 2)) (j₂ : Fin (v₂.length + 2))
    (hslice : proofSlice P₁ j₁ = proofSlice P₂ j₂) :
    ∀ (i : Fin (u.length + 2)) (q : Q), P₁.cell ⟨q, i, j₁⟩ = P₂.cell ⟨q, i, j₂⟩ := by
  have hvalid : ∀ {v : List α} (P : ProofOfReject A u v) (j : Fin (v.length + 2))
      (i : Fin (u.length + 2)) (q q' : Q) (d₁ d₂ : Move3),
      P.cell ⟨q, i, j⟩ = .strat q' d₁ d₂ →
      (q, tapeAt u i, tapeAt v j, q', d₁, d₂) ∈ deltaFinset A := by
    intro v P j i q q' d₁ d₂ hcell
    cases hk : A.kind q
    · have htop := (P.exist_closed ⟨q, i, j⟩ hk (by rw [hcell]; intro h; cases h)).1
      rw [hcell] at htop; cases htop
    · obtain ⟨q₁, d₁', d₂', _, _, hst, hmem, _, _, _⟩ :=
        P.univ_closed ⟨q, i, j⟩ hk (by rw [hcell]; intro h; cases h)
      rw [hcell] at hst; cases hst
      simp [deltaFinset, hmem]
  intro i q
  have heq := congrFun (congrFun hslice i) q
  dsimp only [proofSlice] at heq
  cases h₁ : P₁.cell ⟨q, i, j₁⟩ with
  | bot =>
      cases h₂ : P₂.cell ⟨q, i, j₂⟩ with
      | bot => rfl
      | top => simp [h₁, h₂] at heq
      | strat q₂ d₁₂ d₂₂ =>
          have hm₂ := hvalid P₂ j₂ i q q₂ d₁₂ d₂₂ h₂
          simp [h₁, h₂, hm₂] at heq
  | top =>
      cases h₂ : P₂.cell ⟨q, i, j₂⟩ with
      | bot => simp [h₁, h₂] at heq
      | top => rfl
      | strat q₂ d₁₂ d₂₂ =>
          have hm₂ := hvalid P₂ j₂ i q q₂ d₁₂ d₂₂ h₂
          simp [h₁, h₂, hm₂] at heq
  | strat q₁ d₁₁ d₂₁ =>
      have hm₁ := hvalid P₁ j₁ i q q₁ d₁₁ d₂₁ h₁
      cases h₂ : P₂.cell ⟨q, i, j₂⟩ with
      | bot => simp [h₁, h₂, hm₁] at heq
      | top => simp [h₁, h₂, hm₁] at heq
      | strat q₂ d₁₂ d₂₂ =>
          have hm₂ := hvalid P₂ j₂ i q q₂ d₁₂ d₂₂ h₂
          simp only [h₁, h₂, hm₁, hm₂, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at heq
          rcases heq with ⟨_, _, _, rfl, rfl, rfl⟩
          rfl

/-- **Single-Slice Gluing of Rejection Certificates (`[CES17-E2]`):**
Splices `P₁ : ProofOfReject A u (v₁ ++ [c] ++ w₁)` on `j ≤ v₁.length + 1` with
`P₂ : ProofOfReject A u (v₂ ++ [c] ++ w₂)` on `j > v₁.length + 1` when half lengths match and the
cells agree on the single separator slice `M = v₁.length + 1`. -/
def glueProofOfReject {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v₁ v₂ w₁ w₂ : List α} {c : α}
    (hv : v₁.length = v₂.length) (hw : w₁.length = w₂.length)
    (P₁ : ProofOfReject A u (v₁ ++ [c] ++ w₁)) (P₂ : ProofOfReject A u (v₂ ++ [c] ++ w₂))
    (hagree : ∀ (i : Fin (u.length + 2)) (q : Q),
      P₁.cell ⟨q, i, ⟨v₁.length + 1, by simp; omega⟩⟩ =
        P₂.cell ⟨q, i, ⟨v₂.length + 1, by simp; omega⟩⟩) :
    ProofOfReject A u (v₁ ++ [c] ++ w₂) :=
  let v := v₁ ++ [c] ++ w₂
  let M := v₁.length + 1
  have hlen1 : (v₁ ++ [c] ++ w₁).length = v.length := by simp [v, hw]
  have hlen2 : (v₂ ++ [c] ++ w₂).length = v.length := by simp [v, hv]
  let c₁ : Fin (v.length + 2) → Fin ((v₁ ++ [c] ++ w₁).length + 2) := fun j => ⟨j.val, by omega⟩
  let c₂ : Fin (v.length + 2) → Fin ((v₂ ++ [c] ++ w₂).length + 2) := fun j => ⟨j.val, by omega⟩
  let cellFn : Cfg Q u.length v.length → RejectCell Q := fun cfg =>
    if cfg.j.val ≤ M then P₁.cell ⟨cfg.q, cfg.i, c₁ cfg.j⟩ else P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩
  have hcell_ge : ∀ q i j, M ≤ j.val → cellFn ⟨q, i, j⟩ = P₂.cell ⟨q, i, c₂ j⟩ := fun q i j hge => by
    dsimp only [cellFn]
    by_cases hle : j.val ≤ M
    · simp only [hle, ↓reduceIte]
      rw [show c₁ j = ⟨v₁.length + 1, by simp; omega⟩ from Fin.ext (by dsimp only [c₁]; omega),
        show c₂ j = ⟨v₂.length + 1, by simp; omega⟩ from Fin.ext (by dsimp only [c₂]; omega)]
      exact hagree i q
    · simp only [hle, ↓reduceIte]
  have htp1 : ∀ j : Fin (v.length + 2), j.val ≤ M → tapeAt v j = tapeAt (v₁ ++ [c] ++ w₁) (c₁ j) := fun j hle => by
    by_cases h0 : j.val = 0
    · rw [(tapeAt_eq_leftEnd_iff v j).mpr h0, (tapeAt_eq_leftEnd_iff _ (c₁ j)).mpr h0]
    · rw [tapeAt_interior v (by omega) (by dsimp only [v]; simp; omega),
        tapeAt_interior (v₁ ++ [c] ++ w₁) (by dsimp only [c₁]; omega) (by dsimp only [c₁]; simp; omega)]
      congr 1
      rw [List.getElem_append_left (as := v₁ ++ [c]) (by simp; omega),
        List.getElem_append_left (as := v₁ ++ [c]) (by dsimp only [c₁]; simp; omega)]
  have htp2 : ∀ j : Fin (v.length + 2), M ≤ j.val → tapeAt v j = tapeAt (v₂ ++ [c] ++ w₂) (c₂ j) := fun j hge => by
    by_cases hlast : j.val = v.length + 1
    · rw [(tapeAt_eq_rightEnd_iff v j).mpr hlast, (tapeAt_eq_rightEnd_iff _ (c₂ j)).mpr (by dsimp only [c₂]; omega)]
    · have hle : j.val ≤ v.length := by have := j.isLt; omega
      rw [tapeAt_interior v (by omega) hle,
        tapeAt_interior (v₂ ++ [c] ++ w₂) (by dsimp only [c₂]; omega) (by dsimp only [c₂]; omega)]
      congr 1
      by_cases heq : j.val = M
      · rw [List.getElem_append_left (as := v₁ ++ [c]) (by simp; omega), List.getElem_append_right (by omega),
          List.getElem_append_left (as := v₂ ++ [c]) (by dsimp only [c₂]; simp; omega),
          List.getElem_append_right (by dsimp only [c₂]; omega)]
        simp [heq, M, hv]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by dsimp only [c₂]; simp; omega)]
        congr 1; dsimp only [c₂]; simp [hv]
  have hstep_eq : ∀ (w' : List α) (hlen : w'.length = v.length)
      (cf : Fin (v.length + 2) → Fin (w'.length + 2))
      (hcf : ∀ j, (cf j).val = j.val) (j j' : Fin (v.length + 2)) (d : Move3),
      Move3.stepPos v.length j d = some j' ↔ Move3.stepPos w'.length (cf j) d = some (cf j') := by
    intro w' hlen cf hcf j j' d
    cases d <;> simp only [Move3.stepPos, hcf, hlen, Fin.ext_iff, Option.some.injEq]
    · by_cases h : 0 < j.val <;> simp [h, hcf, Fin.ext_iff]
    · by_cases h : j.val + 1 < v.length + 2 <;> simp [h, hcf, Fin.ext_iff]
  have hstep1 := hstep_eq (v₁ ++ [c] ++ w₁) hlen1 c₁ (fun _ => rfl)
  have hstep2 := hstep_eq (v₂ ++ [c] ++ w₂) hlen2 c₂ (fun _ => rfl)
  { cell := cellFn
    init_allowed := fun q hi => by
      dsimp only [cellFn, initCfg]; simp only [Nat.zero_le, ↓reduceIte]; exact P₁.init_allowed q hi
    accept_bot := fun cfg ha => by dsimp only [cellFn]; split <;> [exact P₁.accept_bot _ ha; exact P₂.accept_bot _ ha]
    exist_closed := fun cfg hk hne => by
      by_cases hle : cfg.j.val ≤ M
      · have hne1 : P₁.cell ⟨cfg.q, cfg.i, c₁ cfg.j⟩ ≠ .bot := by
          dsimp only [cellFn] at hne; simp only [hle, ↓reduceIte] at hne; exact hne
        refine ⟨by dsimp only [cellFn]; simp only [hle, ↓reduceIte]; exact (P₁.exist_closed _ hk hne1).1,
          fun cfg' hmem => ?_⟩
        obtain ⟨d₁, d₂, hst, hi, hj⟩ := (A.mem_succs_iff u v cfg cfg').mp hmem
        have hdist := Move3.stepPos_dist_le_one hj
        by_cases hle' : cfg'.j.val ≤ M
        · dsimp only [cellFn]; simp only [hle', ↓reduceIte]; rw [htp1 cfg.j hle] at hst
          exact (P₁.exist_closed _ hk hne1).2 ⟨cfg'.q, cfg'.i, c₁ cfg'.j⟩
            ((A.mem_succs_iff u _ _ _).mpr ⟨d₁, d₂, hst, hi, (hstep1 _ _ _).mp hj⟩)
        · have hge : M ≤ cfg.j.val := by omega
          have hne2 : P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩ ≠ .bot := by rw [← hcell_ge _ _ _ hge]; exact hne
          rw [hcell_ge _ _ _ (by omega)]; rw [htp2 cfg.j hge] at hst
          exact (P₂.exist_closed _ hk hne2).2 ⟨cfg'.q, cfg'.i, c₂ cfg'.j⟩
            ((A.mem_succs_iff u _ _ _).mpr ⟨d₁, d₂, hst, hi, (hstep2 _ _ _).mp hj⟩)
      · have hge : M ≤ cfg.j.val := by omega
        have hne2 : P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩ ≠ .bot := by rw [← hcell_ge _ _ _ hge]; exact hne
        refine ⟨by rw [hcell_ge _ _ _ hge]; exact (P₂.exist_closed _ hk hne2).1, fun cfg' hmem => ?_⟩
        obtain ⟨d₁, d₂, hst, hi, hj⟩ := (A.mem_succs_iff u v cfg cfg').mp hmem
        have hdist := Move3.stepPos_dist_le_one hj
        rw [hcell_ge _ _ _ (by omega)]; rw [htp2 cfg.j hge] at hst
        exact (P₂.exist_closed _ hk hne2).2 ⟨cfg'.q, cfg'.i, c₂ cfg'.j⟩
          ((A.mem_succs_iff u _ _ _).mpr ⟨d₁, d₂, hst, hi, (hstep2 _ _ _).mp hj⟩)
    univ_closed := fun cfg hk hne => by
      by_cases hle : cfg.j.val ≤ M
      · have hne1 : P₁.cell ⟨cfg.q, cfg.i, c₁ cfg.j⟩ ≠ .bot := by
          dsimp only [cellFn] at hne; simp only [hle, ↓reduceIte] at hne; exact hne
        obtain ⟨q', d₁, d₂, i', j₁', hst1, hstep1', hi1, hj1, hall1⟩ := P₁.univ_closed _ hk hne1
        let j' : Fin (v.length + 2) := ⟨j₁'.val, by omega⟩
        have hj' : Move3.stepPos v.length cfg.j d₂ = some j' := (hstep1 cfg.j j' d₂).mpr hj1
        have hdist := Move3.stepPos_dist_le_one hj'
        refine ⟨q', d₁, d₂, i', j', by dsimp only [cellFn]; simp only [hle, ↓reduceIte]; exact hst1,
          by rw [htp1 cfg.j hle]; exact hstep1', hi1, hj', ?_⟩
        by_cases hle' : j'.val ≤ M
        · dsimp only [cellFn]; simp only [hle', ↓reduceIte]; exact hall1
        · have hge : M ≤ cfg.j.val := by omega
          have hne2 : P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩ ≠ .bot := by rw [← hcell_ge _ _ _ hge]; exact hne
          obtain ⟨q₂', e₁, e₂, i₂', j₂', hst2, _, hi2, hj2, hall2⟩ := P₂.univ_closed _ hk hne2
          have hceq : P₁.cell ⟨cfg.q, cfg.i, c₁ cfg.j⟩ = P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩ := by
            have := hcell_ge cfg.q cfg.i cfg.j hge
            dsimp only [cellFn] at this; simp only [hle, ↓reduceIte] at this; exact this
          rw [hst1, hst2] at hceq; injection hceq with hqeq hd1eq hd2eq; subst hqeq; subst hd1eq; subst hd2eq
          have hi_eq : i' = i₂' := Option.some.inj (hi1.symm.trans hi2)
          have hj_eq : c₂ j' = j₂' := Option.some.inj (((hstep2 cfg.j j' d₂).mp hj').symm.trans hj2)
          rw [hcell_ge q' i' j' (by omega), hi_eq, hj_eq]; exact hall2
      · have hge : M ≤ cfg.j.val := by omega
        have hne2 : P₂.cell ⟨cfg.q, cfg.i, c₂ cfg.j⟩ ≠ .bot := by rw [← hcell_ge _ _ _ hge]; exact hne
        obtain ⟨q', d₁, d₂, i', j₂', hst2, hstep2', hi2, hj2, hall2⟩ := P₂.univ_closed _ hk hne2
        let j' : Fin (v.length + 2) := ⟨j₂'.val, by omega⟩
        have hj' : Move3.stepPos v.length cfg.j d₂ = some j' := (hstep2 cfg.j j' d₂).mpr hj2
        have hdist := Move3.stepPos_dist_le_one hj'
        refine ⟨q', d₁, d₂, i', j', by rw [hcell_ge _ _ _ hge]; exact hst2,
          by rw [htp2 cfg.j hge]; exact hstep2', hi2, hj', by rw [hcell_ge _ _ _ (by omega)]; exact hall2⟩ }

/-- Deterministic stepping equivalence for `TwoWayTwoTapeDFA.runFrom`. -/
theorem dfa_accepts_step_iff {Q α : Type} (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    {c c₁ : Cfg Q u.length v.length} (hna : D.accept c.q = false) (hs : D.stepCfg u v c = some c₁) :
    (∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true) ↔
      (∃ t c', D.runFrom u v t c₁ = some c' ∧ D.accept c'.q = true) :=
  ⟨fun ⟨t, c', hr, ha⟩ => by
      cases t with
      | zero => cases hr; rw [hna] at ha; cases ha
      | succ t' => simp only [TwoWayTwoTapeDFA.runFrom, hs, Option.bind_some] at hr; exact ⟨t', c', hr, ha⟩,
   fun ⟨t', c', hr', ha⟩ => ⟨t' + 1, c', by simp [TwoWayTwoTapeDFA.runFrom, hs, hr'], ha⟩⟩

/-- Dead-end rejection lemma for `TwoWayTwoTapeDFA.runFrom`. -/
theorem dfa_not_accepts_of_none {Q α : Type} (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    {c : Cfg Q u.length v.length} (hna : D.accept c.q = false) (hs : D.stepCfg u v c = none) :
    ¬ ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true := fun ⟨t, c', hr, ha⟩ => by
  cases t with | zero => cases hr; rw [hna] at ha; cases ha | succ _ => simp [TwoWayTwoTapeDFA.runFrom, hs] at hr

/-- Deterministic singleton-successor stepping lemma for `TwoWayTwoTapeAFA.AcceptsFrom`. -/
theorem afa_accepts_det_iff {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c c' : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hs : A.succs u v c = [c']) :
    A.AcceptsFrom u v c ↔ A.AcceptsFrom u v c' :=
  ⟨fun h => by cases h with
      | acc ha => rw [hna] at ha; cases ha
      | exist _ hm hr => rw [hs, List.mem_singleton] at hm; subst hm; exact hr
      | univ _ hall => exact hall c' (by rw [hs]; exact List.mem_singleton_self _),
   fun hr => by cases hk : A.kind c.q with
      | exist => exact .exist hk (by rw [hs]; exact List.mem_singleton_self _) hr
      | univ => exact .univ hk fun x hx => by rw [hs, List.mem_singleton] at hx; subst hx; exact hr⟩

/-- Universal binary-branch stepping lemma for `TwoWayTwoTapeAFA.AcceptsFrom`. -/
theorem afa_accepts_univ2_iff {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c c₁ c₂ : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hku : A.kind c.q = .univ)
    (hs : A.succs u v c = [c₁, c₂]) :
    A.AcceptsFrom u v c ↔ A.AcceptsFrom u v c₁ ∧ A.AcceptsFrom u v c₂ :=
  ⟨fun h => by cases h with
      | acc ha => rw [hna] at ha; cases ha
      | exist hk _ _ => rw [hku] at hk; cases hk
      | univ _ hall => exact ⟨hall c₁ (by rw [hs]; simp), hall c₂ (by rw [hs]; simp)⟩,
   fun ⟨h1, h2⟩ => .univ hku fun x hx => by
      rw [hs] at hx; rcases List.mem_cons.mp hx with rfl | hr
      · exact h1
      · rw [List.mem_singleton] at hr; subst hr; exact h2⟩

/-- Existential binary-branch stepping lemma for `TwoWayTwoTapeAFA.AcceptsFrom`. -/
theorem afa_accepts_exist2_iff {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c c₁ c₂ : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hke : A.kind c.q = .exist)
    (hs : A.succs u v c = [c₁, c₂]) :
    A.AcceptsFrom u v c ↔ A.AcceptsFrom u v c₁ ∨ A.AcceptsFrom u v c₂ := by
  constructor
  · intro h; cases h with
    | acc ha => rw [hna] at ha; cases ha
    | univ hk _ => rw [hke] at hk; cases hk
    | exist _ hm hr =>
        rw [hs] at hm; rcases List.mem_cons.mp hm with rfl | ht
        · exact Or.inl hr
        · rw [List.mem_singleton] at ht; subst ht; exact Or.inr hr
  · exact fun h => h.elim (fun h1 => .exist hke (by rw [hs]; simp) h1) (fun h2 => .exist hke (by rw [hs]; simp) h2)

/-- Dead-end existential rejection lemma for `TwoWayTwoTapeAFA.AcceptsFrom`. -/
theorem afa_not_accepts_empty {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hke : A.kind c.q = .exist)
    (hs : A.succs u v c = []) : ¬ A.AcceptsFrom u v c := fun h => by
  cases h with
  | acc ha => rw [hna] at ha; cases ha
  | univ hk _ => rw [hke] at hk; cases hk
  | exist _ hm _ => rw [hs] at hm; cases hm

/-- Computes `A.succs u v c` when `A.step` returns a singleton transition. -/
theorem afa_succs_singleton {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c : Cfg Q u.length v.length} {q' : Q} {d₁ d₂ : Move3}
    {i' : Fin (u.length + 2)} {j' : Fin (v.length + 2)}
    (hst : A.step c.q (tapeAt u c.i) (tapeAt v c.j) = [(q', d₁, d₂)])
    (hi : Move3.stepPos u.length c.i d₁ = some i') (hj : Move3.stepPos v.length c.j d₂ = some j') :
    A.succs u v c = [⟨q', i', j'⟩] := by simp [TwoWayTwoTapeAFA.succs, hst, hi, hj]

/-- Computes `A.succs u v c` when `A.step` returns a pair of transitions. -/
theorem afa_succs_pair {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c : Cfg Q u.length v.length} {q₁ q₂ : Q} {d₁ d₂ e₁ e₂ : Move3}
    {i₁ i₂ : Fin (u.length + 2)} {j₁ j₂ : Fin (v.length + 2)}
    (hst : A.step c.q (tapeAt u c.i) (tapeAt v c.j) = [(q₁, d₁, d₂), (q₂, e₁, e₂)])
    (hi₁ : Move3.stepPos u.length c.i d₁ = some i₁) (hj₁ : Move3.stepPos v.length c.j d₂ = some j₁)
    (hi₂ : Move3.stepPos u.length c.i e₁ = some i₂) (hj₂ : Move3.stepPos v.length c.j e₂ = some j₂) :
    A.succs u v c = [⟨q₁, i₁, j₁⟩, ⟨q₂, i₂, j₂⟩] := by
  simp [TwoWayTwoTapeAFA.succs, hst, hi₁, hj₁, hi₂, hj₂]

/-! ## Section 4: `Lemma 4` — Union, Intersection, & `2D2TA` Halting / Boolean Closure -/

/-! ### 4.1 `2A2TA` Union and Intersection -/

/-- Union of two `2A2TA`s via disjoint sum of state spaces. -/
def unionAFA {Q₁ Q₂ α : Type} (A : TwoWayTwoTapeAFA Q₁ α) (B : TwoWayTwoTapeAFA Q₂ α) :
    TwoWayTwoTapeAFA (Q₁ ⊕ Q₂) α where
  kind := Sum.elim A.kind B.kind
  init := Sum.elim A.init B.init
  accept := Sum.elim A.accept B.accept
  step := fun q a₁ a₂ =>
    match q with
    | .inl q₁ => (A.step q₁ a₁ a₂).map fun tr => (.inl tr.1, tr.2.1, tr.2.2)
    | .inr q₂ => (B.step q₂ a₁ a₂).map fun tr => (.inr tr.1, tr.2.1, tr.2.2)
  boundary_safe := fun q a₁ a₂ q' d₁ d₂ h => by
    cases q with
    | inl q₁ =>
        rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact A.boundary_safe q₁ a₁ a₂ r e₁ e₂ hr
    | inr q₂ =>
        rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact B.boundary_safe q₂ a₁ a₂ r e₁ e₂ hr

/-- `unionAFA A B` accepts `(u, v)` iff `A` accepts `(u, v)` or `B` accepts `(u, v)`. -/
theorem unionAFA_accepts_iff {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeAFA Q₁ α) (B : TwoWayTwoTapeAFA Q₂ α) (u v : List α) :
    (unionAFA A B).Accepts u v ↔ A.Accepts u v ∨ B.Accepts u v := by
  have hinl := embedAFA_acceptsFrom A (unionAFA A B) Sum.inl (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) u v
  have hinr := embedAFA_acceptsFrom B (unionAFA A B) Sum.inr (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) u v
  unfold TwoWayTwoTapeAFA.Accepts
  constructor
  · rintro ⟨q, hi, ha⟩
    cases q with
    | inl q₁ => exact Or.inl ⟨q₁, hi, (hinl (initCfg u.length v.length q₁)).mp ha⟩
    | inr q₂ => exact Or.inr ⟨q₂, hi, (hinr (initCfg u.length v.length q₂)).mp ha⟩
  · rintro (⟨q₁, hi, ha⟩ | ⟨q₂, hi, ha⟩)
    · exact ⟨.inl q₁, hi, (hinl (initCfg u.length v.length q₁)).mpr ha⟩
    · exact ⟨.inr q₂, hi, (hinr (initCfg u.length v.length q₂)).mpr ha⟩

/-- Control state space for intersection of two `2A2TA`s (universal root splitting to two
existential initial-state dispatchers). -/
inductive InterAFAState (Q₁ Q₂ : Type) where
  -- Universal start state spawning both branches at `(0, 0)`.
  | root
  -- Existential dispatcher picking an initial state of `A`.
  | pickA
  -- Existential dispatcher picking an initial state of `B`.
  | pickB
  -- Running inside `A`.
  | inA (q : Q₁)
  -- Running inside `B`.
  | inB (q : Q₂)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `InterAFAState Q₁ Q₂`. -/
instance instFintypeInterAFAState (Q₁ Q₂ : Type) [Fintype Q₁] [Fintype Q₂] :
    Fintype (InterAFAState Q₁ Q₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Q₁ ⊕ Q₂))
    ⟨fun x => match x with
      | .inl ⟨0, _⟩ => .root | .inl ⟨1, _⟩ => .pickA | .inl ⟨2, _⟩ => .pickB
      | .inr (.inl q) => .inA q | .inr (.inr q) => .inB q,
     fun s => match s with
      | .root => .inl ⟨0, by decide⟩ | .pickA => .inl ⟨1, by decide⟩ | .pickB => .inl ⟨2, by decide⟩
      | .inA q => .inr (.inl q) | .inB q => .inr (.inr q),
     fun x => by
       rcases x with ⟨v, hv⟩ | (q | q)
       · rcases v with _ | _ | _ | k <;> first | rfl | omega
       · rfl
       · rfl,
     fun s => by cases s <;> rfl⟩

/-- Intersection of two `2A2TA`s via a universal root state at `(0, 0)`. -/
def interAFA {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeAFA Q₁ α) (B : TwoWayTwoTapeAFA Q₂ α)
    (initA : List Q₁) (initB : List Q₂) :
    TwoWayTwoTapeAFA (InterAFAState Q₁ Q₂) α where
  kind := fun s => match s with
    | .root => .univ | .pickA => .exist | .pickB => .exist
    | .inA q => A.kind q | .inB q => B.kind q
  init := fun s => match s with | .root => true | _ => false
  accept := fun s => match s with | .inA q => A.accept q | .inB q => B.accept q | _ => false
  step := fun s a₁ a₂ => match s with
    | .root => [(.pickA, .Stay, .Stay), (.pickB, .Stay, .Stay)]
    | .pickA => initA.map fun q => (.inA q, .Stay, .Stay)
    | .pickB => initB.map fun q => (.inB q, .Stay, .Stay)
    | .inA q => (A.step q a₁ a₂).map fun tr => (.inA tr.1, tr.2.1, tr.2.2)
    | .inB q => (B.step q a₁ a₂).map fun tr => (.inB tr.1, tr.2.1, tr.2.2)
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | root =>
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
    | pickA =>
        rw [List.mem_map] at h; obtain ⟨_, _, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
    | pickB =>
        rw [List.mem_map] at h; obtain ⟨_, _, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
    | inA q =>
        rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact A.boundary_safe q a₁ a₂ r e₁ e₂ hr
    | inB q =>
        rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact B.boundary_safe q a₁ a₂ r e₁ e₂ hr

/-- `interAFA A B initA initB` accepts `(u, v)` iff both `A` and `B` accept `(u, v)` whenever
`initA`/`initB` enumerate the initial states of `A`/`B`. -/
theorem interAFA_accepts_iff {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeAFA Q₁ α) (B : TwoWayTwoTapeAFA Q₂ α)
    (initA : List Q₁) (initB : List Q₂)
    (hA : ∀ q, q ∈ initA ↔ A.init q = true) (hB : ∀ q, q ∈ initB ↔ B.init q = true)
    (u v : List α) :
    (interAFA A B initA initB).Accepts u v ↔ A.Accepts u v ∧ B.Accepts u v := by
  let M := interAFA A B initA initB
  have hinA := embedAFA_acceptsFrom A M .inA (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) u v
  have hinB := embedAFA_acceptsFrom B M .inB (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) u v
  have hpickA : M.AcceptsFrom u v (initCfg u.length v.length .pickA) ↔ A.Accepts u v := by
    constructor
    · intro h
      cases h with
      | acc hacc => cases hacc
      | univ hk _ => cases hk
      | @exist _ c' _ hm hnext =>
          obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.mem_succs_iff u v _ c').mp hm
          simp only [M, interAFA, initCfg, List.mem_map] at hst
          obtain ⟨q, hq, heq⟩ := hst
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hcq, rfl, rfl⟩
          simp only [Move3.stepPos, Option.some.injEq] at h1 h2
          rcases c' with ⟨cq', ci', cj'⟩; dsimp only at hcq h1 h2
          subst hcq; subst h1; subst h2
          exact ⟨q, (hA q).mp hq, (hinA (initCfg u.length v.length q)).mp hnext⟩
    · rintro ⟨q, hq, ha⟩
      refine .exist rfl ?_ ((hinA (initCfg u.length v.length q)).mpr ha)
      exact (M.mem_succs_iff u v _ _).mpr
        ⟨.Stay, .Stay, List.mem_map.mpr ⟨q, (hA q).mpr hq, rfl⟩, rfl, rfl⟩
  have hpickB : M.AcceptsFrom u v (initCfg u.length v.length .pickB) ↔ B.Accepts u v := by
    constructor
    · intro h
      cases h with
      | acc hacc => cases hacc
      | univ hk _ => cases hk
      | @exist _ c' _ hm hnext =>
          obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.mem_succs_iff u v _ c').mp hm
          simp only [M, interAFA, initCfg, List.mem_map] at hst
          obtain ⟨q, hq, heq⟩ := hst
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hcq, rfl, rfl⟩
          simp only [Move3.stepPos, Option.some.injEq] at h1 h2
          rcases c' with ⟨cq', ci', cj'⟩; dsimp only at hcq h1 h2
          subst hcq; subst h1; subst h2
          exact ⟨q, (hB q).mp hq, (hinB (initCfg u.length v.length q)).mp hnext⟩
    · rintro ⟨q, hq, ha⟩
      refine .exist rfl ?_ ((hinB (initCfg u.length v.length q)).mpr ha)
      exact (M.mem_succs_iff u v _ _).mpr
        ⟨.Stay, .Stay, List.mem_map.mpr ⟨q, (hB q).mpr hq, rfl⟩, rfl, rfl⟩
  unfold TwoWayTwoTapeAFA.Accepts
  constructor
  · rintro ⟨s, hs, hroot⟩
    cases s
    · cases hroot with
      | acc hacc => cases hacc
      | exist hk _ _ => cases hk
      | univ _ hall =>
          have h1 : initCfg u.length v.length .pickA ∈ M.succs u v (initCfg u.length v.length .root) :=
            (M.mem_succs_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [M, interAFA, initCfg], rfl, rfl⟩
          have h2 : initCfg u.length v.length .pickB ∈ M.succs u v (initCfg u.length v.length .root) :=
            (M.mem_succs_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [M, interAFA, initCfg], rfl, rfl⟩
          exact ⟨hpickA.mp (hall _ h1), hpickB.mp (hall _ h2)⟩
    · cases hs
    · cases hs
    · cases hs
    · cases hs
  · rintro ⟨haccA, haccB⟩
    refine ⟨.root, rfl, .univ rfl fun c' hc' => ?_⟩
    obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.mem_succs_iff u v _ c').mp hc'
    simp only [M, interAFA, initCfg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hst
    rcases c' with ⟨cq', ci', cj'⟩; dsimp only at hst h1 h2
    rcases hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Move3.stepPos, Option.some.injEq] at h1 h2; subst h1; subst h2; exact hpickA.mpr haccA
    · simp only [Move3.stepPos, Option.some.injEq] at h1 h2; subst h1; subst h2; exact hpickB.mpr haccB

/-- `2A2TA` is closed under union. -/
theorem in2A2TA_union {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2A2TA R₁) (h₂ : In2A2TA R₂) : In2A2TA (fun u v => R₁ u v ∨ R₂ u v) := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁; obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, inferInstance, unionAFA A B, fun u v => by rw [unionAFA_accepts_iff, hA, hB]⟩

/-- `2A2TA` is closed under intersection. -/
theorem in2A2TA_inter {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2A2TA R₁) (h₂ : In2A2TA R₂) : In2A2TA (fun u v => R₁ u v ∧ R₂ u v) := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁; obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  obtain ⟨l₁, hl₁⟩ := Finset.exists_list_nodup_eq (Finset.univ.filter fun q : Q₁ => A.init q = true)
  obtain ⟨l₂, hl₂⟩ := Finset.exists_list_nodup_eq (Finset.univ.filter fun q : Q₂ => B.init q = true)
  have hmem₁ : ∀ q, q ∈ l₁ ↔ A.init q = true := fun q => by
    simpa [List.mem_toFinset] using congrArg (q ∈ ·) hl₁.2
  have hmem₂ : ∀ q, q ∈ l₂ ↔ B.init q = true := fun q => by
    simpa [List.mem_toFinset] using congrArg (q ∈ ·) hl₂.2
  exact ⟨InterAFAState Q₁ Q₂, inferInstance, inferInstance, interAFA A B l₁ l₂,
    fun u v => by rw [interAFA_accepts_iff A B l₁ l₂ hmem₁ hmem₂, hA, hB]⟩

/-! ### 4.2 `2N2TA` Union and Intersection -/

/-- Union of two `2N2TA`s via disjoint sum of state spaces. -/
def unionNFA {Q₁ Q₂ α : Type} (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α) :
    TwoWayTwoTapeNFA (Q₁ ⊕ Q₂) α where
  init := Sum.elim A.init B.init
  accept := Sum.elim A.accept B.accept
  step := fun q a₁ a₂ =>
    match q with
    | .inl q₁ => (A.step q₁ a₁ a₂).map fun tr => (.inl tr.1, tr.2.1, tr.2.2)
    | .inr q₂ => (B.step q₂ a₁ a₂).map fun tr => (.inr tr.1, tr.2.1, tr.2.2)
  boundary_safe := (unionAFA A.toAFA B.toAFA).boundary_safe

/-- `unionNFA A B` accepts `(u, v)` iff `A` accepts `(u, v)` or `B` accepts `(u, v)`. -/
theorem unionNFA_accepts_iff {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α) (u v : List α) :
    (unionNFA A B).Accepts u v ↔ A.Accepts u v ∨ B.Accepts u v := by
  have hto : (unionNFA A B).toAFA = unionAFA A.toAFA B.toAFA := by
    cases A; cases B; unfold unionNFA unionAFA TwoWayTwoTapeNFA.toAFA
    congr 1; funext q; cases q <;> rfl
  rw [TwoWayTwoTapeNFA.accepts_iff_toAFA, hto, unionAFA_accepts_iff,
    ← TwoWayTwoTapeNFA.accepts_iff_toAFA, ← TwoWayTwoTapeNFA.accepts_iff_toAFA]

/-- Control states for sequential `2N2TA` intersection (run `A`, rewind heads to `(0, 0)`, run `B`). -/
inductive InterNFAState (Q₁ Q₂ : Type) where
  -- Simulating `A`.
  | inA (q : Q₁)
  -- Rewinding first tape head to `⊢`.
  | rewind1
  -- Rewinding second tape head to `⊢` and launching `B`.
  | rewind2
  -- Simulating `B`.
  | inB (q : Q₂)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `InterNFAState Q₁ Q₂`. -/
instance instFintypeInterNFAState (Q₁ Q₂ : Type) [Fintype Q₁] [Fintype Q₂] :
    Fintype (InterNFAState Q₁ Q₂) :=
  Fintype.ofEquiv (Bool ⊕ (Q₁ ⊕ Q₂))
    ⟨fun x => match x with
      | .inl false => .rewind1
      | .inl true => .rewind2
      | .inr (.inl q) => .inA q
      | .inr (.inr q) => .inB q,
     fun s => match s with
      | .rewind1 => .inl false
      | .rewind2 => .inl true
      | .inA q => .inr (.inl q)
      | .inB q => .inr (.inr q),
     fun x => by
       rcases x with b | (q | q)
       · cases b <;> rfl
       · rfl
       · rfl,
     fun s => by cases s <;> rfl⟩

/-- Intersection of two `2N2TA`s by simulating `A`, nondeterministically rewinding both heads
upon reaching an accepting state of `A`, and then launching `B` from `(0, 0)`. -/
def interNFA {Q₁ Q₂ α : Type} (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α)
    (initB : List Q₂) : TwoWayTwoTapeNFA (InterNFAState Q₁ Q₂) α where
  init := fun s => match s with | .inA q => A.init q | _ => false
  accept := fun s => match s with | .inB q => B.accept q | _ => false
  step := fun s a₁ a₂ => match s with
    | .inA q =>
        let base := (A.step q a₁ a₂).map fun tr => (.inA tr.1, tr.2.1, tr.2.2)
        if A.accept q then (.rewind1, .Stay, .Stay) :: base else base
    | .rewind1 => match a₁ with | .leftEnd => [(.rewind2, .Stay, .Stay)] | _ => [(.rewind1, .L, .Stay)]
    | .rewind2 => match a₂ with | .leftEnd => initB.map fun q₂ => (.inB q₂, .Stay, .Stay) | _ => [(.rewind2, .Stay, .L)]
    | .inB q => (B.step q a₁ a₂).map fun tr => (.inB tr.1, tr.2.1, tr.2.2)
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | inA q =>
        dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with heq | hmem
          · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
          · rw [List.mem_map] at hmem; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := hmem
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            exact A.boundary_safe q a₁ a₂ r e₁ e₂ hr
        · rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
          exact A.boundary_safe q a₁ a₂ r e₁ e₂ hr
    | rewind1 =>
        cases a₁ <;> simp only [List.mem_singleton, Prod.mk.injEq] at h <;>
          rcases h with ⟨_, rfl, rfl⟩ <;> cases a₂ <;> simp [Move3.validFor]
    | rewind2 =>
        cases a₂ with
        | leftEnd =>
            rw [List.mem_map] at h; obtain ⟨_, _, heq⟩ := h
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            cases a₁ <;> simp [Move3.validFor]
        | sym _ =>
            simp only [List.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
        | rightEnd =>
            simp only [List.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
    | inB q =>
        rw [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact B.boundary_safe q a₁ a₂ r e₁ e₂ hr

private theorem rewind1_reaches_origin {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α) (initB : List Q₂)
    (u v : List α) (i : Fin (u.length + 2)) (j : Fin (v.length + 2)) :
    (interNFA A B initB).ReachesNFA u v ⟨.rewind1, i, j⟩ ⟨.rewind2, ⟨0, Nat.succ_pos _⟩, j⟩ := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero =>
      exact .step (((interNFA A B initB).toAFA.mem_succs_iff u v
        ⟨.rewind1, ⟨0, hiv⟩, j⟩ ⟨.rewind2, ⟨0, Nat.succ_pos _⟩, j⟩).mpr
        ⟨.Stay, .Stay, by simp [TwoWayTwoTapeNFA.toAFA, interNFA, tapeAt], rfl, rfl⟩) (.refl _)
  | succ k ih =>
      have hne : tapeAt u ⟨k + 1, hiv⟩ ≠ .leftEnd := fun h => by
        have := (tapeAt_eq_leftEnd_iff u ⟨k + 1, hiv⟩).mp h; dsimp only at this; omega
      have hstep : (⟨.rewind1, ⟨k, by omega⟩, j⟩ : Cfg (InterNFAState Q₁ Q₂) u.length v.length) ∈
          (interNFA A B initB).toAFA.succs u v ⟨.rewind1, ⟨k + 1, hiv⟩, j⟩ := by
        apply ((interNFA A B initB).toAFA.mem_succs_iff u v _ _).mpr
        refine ⟨.L, .Stay, ?_, by simp [Move3.stepPos], rfl⟩
        simp only [TwoWayTwoTapeNFA.toAFA, interNFA]
        cases ht : tapeAt u ⟨k + 1, hiv⟩
        · exact absurd ht hne
        · simp
        · simp
      exact .step hstep (ih (by omega))

private theorem rewind2_reaches_origin {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α) (initB : List Q₂)
    (u v : List α) (i : Fin (u.length + 2)) (j : Fin (v.length + 2)) :
    (interNFA A B initB).ReachesNFA u v ⟨.rewind2, i, j⟩ ⟨.rewind2, i, ⟨0, Nat.succ_pos _⟩⟩ := by
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => exact .refl _
  | succ k ih =>
      have hne : tapeAt v ⟨k + 1, hjv⟩ ≠ .leftEnd := fun h => by
        have := (tapeAt_eq_leftEnd_iff v ⟨k + 1, hjv⟩).mp h; dsimp only at this; omega
      have hstep : (⟨.rewind2, i, ⟨k, by omega⟩⟩ : Cfg (InterNFAState Q₁ Q₂) u.length v.length) ∈
          (interNFA A B initB).toAFA.succs u v ⟨.rewind2, i, ⟨k + 1, hjv⟩⟩ := by
        apply ((interNFA A B initB).toAFA.mem_succs_iff u v _ _).mpr
        refine ⟨.Stay, .L, ?_, rfl, by simp [Move3.stepPos]⟩
        simp only [TwoWayTwoTapeNFA.toAFA, interNFA]
        cases ht : tapeAt v ⟨k + 1, hjv⟩
        · exact absurd ht hne
        · simp
        · simp
      exact .step hstep (ih (by omega))

/-- `interNFA A B initB` accepts `(u, v)` iff both `A` and `B` accept `(u, v)`. -/
theorem interNFA_accepts_iff {Q₁ Q₂ α : Type}
    (A : TwoWayTwoTapeNFA Q₁ α) (B : TwoWayTwoTapeNFA Q₂ α) (initB : List Q₂)
    (hB : ∀ q, q ∈ initB ↔ B.init q = true) (u v : List α) :
    (interNFA A B initB).Accepts u v ↔ A.Accepts u v ∧ B.Accepts u v := by
  let M := interNFA A B initB
  have hliftA : ∀ {c₁ c₂ : Cfg Q₁ u.length v.length},
      A.ReachesNFA u v c₁ c₂ → M.ReachesNFA u v ⟨.inA c₁.q, c₁.i, c₁.j⟩ ⟨.inA c₂.q, c₂.i, c₂.j⟩ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact .refl _
    | step hs _ ih =>
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (A.toAFA.mem_succs_iff u v _ _).mp hs
        refine .step ((M.toAFA.mem_succs_iff u v _ _).mpr ⟨d₁, d₂, ?_, h1, h2⟩) ih
        simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA]
        split
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(_, d₁, d₂), hst, rfl⟩)
        · exact List.mem_map.mpr ⟨(_, d₁, d₂), hst, rfl⟩
  have hliftB : ∀ {c₁ c₂ : Cfg Q₂ u.length v.length},
      B.ReachesNFA u v c₁ c₂ → M.ReachesNFA u v ⟨.inB c₁.q, c₁.i, c₁.j⟩ ⟨.inB c₂.q, c₂.i, c₂.j⟩ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact .refl _
    | step hs _ ih =>
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (B.toAFA.mem_succs_iff u v _ _).mp hs
        exact .step ((M.toAFA.mem_succs_iff u v _ _).mpr
          ⟨d₁, d₂, List.mem_map.mpr ⟨(_, d₁, d₂), hst, rfl⟩, h1, h2⟩) ih
  have hfromB : ∀ {c₁ c₂ : Cfg (InterNFAState Q₁ Q₂) u.length v.length},
      M.ReachesNFA u v c₁ c₂ → ∀ q₁ : Q₂, c₁.q = .inB q₁ → M.accept c₂.q = true →
      ∃ c₂' : Cfg Q₂ u.length v.length, B.ReachesNFA u v ⟨q₁, c₁.i, c₁.j⟩ c₂' ∧ B.accept c₂'.q = true := by
    intro c₁ c₂ hr
    induction hr with
    | refl c => intro q₁ hq hacc; rw [hq] at hacc; exact ⟨⟨q₁, c.i, c.j⟩, .refl _, hacc⟩
    | step hs _ ih =>
        rename_i x y z _
        intro q₁ hq hacc
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.toAFA.mem_succs_iff u v x y).mp hs
        rw [hq] at hst
        simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA, List.mem_map] at hst
        obtain ⟨⟨r, e₁, e₂⟩, hr', heq⟩ := hst
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hyq, rfl, rfl⟩
        obtain ⟨c₂', hrB, haccB⟩ := ih r hyq.symm hacc
        exact ⟨c₂', .step ((B.toAFA.mem_succs_iff u v _ _).mpr ⟨e₁, e₂, hr', h1, h2⟩) hrB, haccB⟩
  have hfromRew2 : ∀ {c₁ c₂ : Cfg (InterNFAState Q₁ Q₂) u.length v.length},
      M.ReachesNFA u v c₁ c₂ → c₁.q = .rewind2 → c₁.i.val = 0 → M.accept c₂.q = true → B.Accepts u v := by
    intro c₁ c₂ hr
    induction hr with
    | refl c => intro hq _ hacc; rw [hq] at hacc; cases hacc
    | step hs _ ih =>
        rename_i x y z _
        intro hq hi0 hacc
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.toAFA.mem_succs_iff u v x y).mp hs
        rw [hq] at hst
        simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA] at hst
        cases ht : tapeAt v x.j with
        | leftEnd =>
            rw [ht] at hst; simp only [List.mem_map] at hst
            obtain ⟨q₂, hq₂, heq⟩ := hst
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hyq, rfl, rfl⟩
            simp only [Move3.stepPos, Option.some.injEq] at h1 h2
            have hj0 : x.j.val = 0 := (tapeAt_eq_leftEnd_iff v x.j).mp ht
            obtain ⟨c₂', hrB, haccB⟩ := hfromB ‹_› q₂ hyq.symm hacc
            refine ⟨q₂, (hB q₂).mp hq₂, c₂', ?_, haccB⟩
            have h00 : (⟨q₂, y.i, y.j⟩ : Cfg Q₂ u.length v.length) = initCfg u.length v.length q₂ := by
              rw [← h1, ← h2]; exact congrArg₂ (Cfg.mk q₂) (Fin.ext hi0) (Fin.ext hj0)
            rwa [h00] at hrB
        | sym _ | rightEnd =>
            rw [ht] at hst; simp only [List.mem_singleton, Prod.mk.injEq] at hst
            rcases hst with ⟨hyq, rfl, rfl⟩
            simp only [Move3.stepPos, Option.some.injEq] at h1
            exact ih hyq (by rw [← h1]; exact hi0) hacc
  have hfromRew1 : ∀ {c₁ c₂ : Cfg (InterNFAState Q₁ Q₂) u.length v.length},
      M.ReachesNFA u v c₁ c₂ → c₁.q = .rewind1 → M.accept c₂.q = true → B.Accepts u v := by
    intro c₁ c₂ hr
    induction hr with
    | refl c => intro hq hacc; rw [hq] at hacc; cases hacc
    | step hs _ ih =>
        rename_i x y z _
        intro hq hacc
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.toAFA.mem_succs_iff u v x y).mp hs
        rw [hq] at hst; simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA] at hst
        cases ht : tapeAt u x.i with
        | leftEnd =>
            rw [ht] at hst; simp only [List.mem_singleton, Prod.mk.injEq] at hst
            rcases hst with ⟨hyq, rfl, rfl⟩
            simp only [Move3.stepPos, Option.some.injEq] at h1
            exact hfromRew2 ‹_› hyq (by rw [← h1]; exact (tapeAt_eq_leftEnd_iff u x.i).mp ht) hacc
        | sym _ | rightEnd =>
            rw [ht] at hst; simp only [List.mem_singleton, Prod.mk.injEq] at hst; exact ih hst.1 hacc
  have hfromA : ∀ {c₁ c₂ : Cfg (InterNFAState Q₁ Q₂) u.length v.length},
      M.ReachesNFA u v c₁ c₂ → ∀ q₁ : Q₁, c₁.q = .inA q₁ → M.accept c₂.q = true →
      (∃ cA : Cfg Q₁ u.length v.length, A.ReachesNFA u v ⟨q₁, c₁.i, c₁.j⟩ cA ∧ A.accept cA.q = true) ∧
      B.Accepts u v := by
    intro c₁ c₂ hr
    induction hr with
    | refl c => intro q₁ hq hacc; rw [hq] at hacc; cases hacc
    | step hs _ ih =>
        rename_i x y z _
        intro q₁ hq hacc
        obtain ⟨d₁, d₂, hst, h1, h2⟩ := (M.toAFA.mem_succs_iff u v x y).mp hs
        rw [hq] at hst; simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA] at hst
        cases haccA : A.accept q₁
        · simp only [haccA, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hst
          obtain ⟨⟨r, e₁, e₂⟩, hr', heq⟩ := hst
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hyq, rfl, rfl⟩
          obtain ⟨⟨cA, hrA, haccA'⟩, haccB⟩ := ih r hyq.symm hacc
          exact ⟨⟨cA, .step ((A.toAFA.mem_succs_iff u v _ _).mpr ⟨e₁, e₂, hr', h1, h2⟩) hrA, haccA'⟩, haccB⟩
        · simp only [haccA, ↓reduceIte, List.mem_cons] at hst
          rcases hst with heq | hmem
          · simp only [Prod.mk.injEq] at heq
            exact ⟨⟨⟨q₁, x.i, x.j⟩, .refl _, haccA⟩, hfromRew1 ‹_› heq.1 hacc⟩
          · rw [List.mem_map] at hmem; obtain ⟨⟨r, e₁, e₂⟩, hr', heq⟩ := hmem
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hyq, rfl, rfl⟩
            obtain ⟨⟨cA, hrA, haccA'⟩, haccB⟩ := ih r hyq.symm hacc
            exact ⟨⟨cA, .step ((A.toAFA.mem_succs_iff u v _ _).mpr ⟨e₁, e₂, hr', h1, h2⟩) hrA, haccA'⟩, haccB⟩
  constructor
  · rintro ⟨s, hs, c₂, hr, hacc⟩
    cases s with
    | inA q₁ => obtain ⟨⟨cA, hrA, haccA⟩, haccB⟩ := hfromA hr q₁ rfl hacc; exact ⟨⟨q₁, hs, cA, hrA, haccA⟩, haccB⟩
    | rewind1 => cases hs
    | rewind2 => cases hs
    | inB _ => cases hs
  · rintro ⟨⟨q₁, hq₁, cA, hrA, haccA⟩, ⟨q₂, hq₂, cB, hrB, haccB⟩⟩
    refine ⟨.inA q₁, hq₁, ⟨.inB cB.q, cB.i, cB.j⟩, ?_, haccB⟩
    have h2 : M.ReachesNFA u v ⟨.inA cA.q, cA.i, cA.j⟩ ⟨.rewind1, cA.i, cA.j⟩ :=
      .step ((M.toAFA.mem_succs_iff u v ⟨.inA cA.q, cA.i, cA.j⟩ ⟨.rewind1, cA.i, cA.j⟩).mpr
        ⟨.Stay, .Stay, by
          dsimp only [M, TwoWayTwoTapeNFA.toAFA, interNFA]
          simp only [haccA, ↓reduceIte]
          exact List.mem_cons_self .., rfl, rfl⟩) (.refl _)
    have h5 : M.ReachesNFA u v ⟨.rewind2, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩
        ⟨.inB q₂, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
      .step ((M.toAFA.mem_succs_iff u v
          ⟨.rewind2, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩
          ⟨.inB q₂, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩).mpr
        ⟨.Stay, .Stay, by
          simp only [M, TwoWayTwoTapeNFA.toAFA, interNFA, tapeAt_zero]
          exact List.mem_map.mpr ⟨q₂, (hB q₂).mpr hq₂, rfl⟩, rfl, rfl⟩) (.refl _)
    exact M.reachesNFA_trans (hliftA hrA) (M.reachesNFA_trans h2
      (M.reachesNFA_trans (rewind1_reaches_origin A B initB u v cA.i cA.j)
        (M.reachesNFA_trans (rewind2_reaches_origin A B initB u v ⟨0, Nat.succ_pos _⟩ cA.j)
          (M.reachesNFA_trans h5 (hliftB hrB)))))

/-- `2N2TA` is closed under union. -/
theorem in2N2TA_union {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2N2TA R₁) (h₂ : In2N2TA R₂) : In2N2TA (fun u v => R₁ u v ∨ R₂ u v) := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁; obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, inferInstance, unionNFA A B, fun u v => by rw [unionNFA_accepts_iff, hA, hB]⟩

/-- `2N2TA` is closed under intersection. -/
theorem in2N2TA_inter {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2N2TA R₁) (h₂ : In2N2TA R₂) : In2N2TA (fun u v => R₁ u v ∧ R₂ u v) := by
  obtain ⟨Q₁, _, _, A, hA⟩ := h₁; obtain ⟨Q₂, _, _, B, hB⟩ := h₂
  obtain ⟨l₂, hl₂⟩ := Finset.exists_list_nodup_eq (Finset.univ.filter fun q : Q₂ => B.init q = true)
  have hmem₂ : ∀ q, q ∈ l₂ ↔ B.init q = true := fun q => by
    simpa [List.mem_toFinset] using congrArg (q ∈ ·) hl₂.2
  exact ⟨InterNFAState Q₁ Q₂, inferInstance, inferInstance, interNFA A B l₂,
    fun u v => by rw [interNFA_accepts_iff A B l₂ hmem₂, hA, hB]⟩

/-! ### 4.3 `2D2TA` Normalization and Sipser (1980) Zero-Stack Halting -/

/-- Normalized state space for a `2D2TA` over `Fin k`:
`0..k-1` simulate `D`, `k` rewinds head 1, `k+1` rewinds head 2, `k+2` is the unique accepting
sink `q_acc` (reached only at `(0, 0)`), and `k+3` is a non-accepting rejecting loop `q_dead`. -/
abbrev NormQ (k : ℕ) : Type := Fin (k + 4)

/-- Embeds a `2D2TA` over `Q` into `Fin k` via an explicit bijection `e : Q ≃ Fin k`. -/
def reindex2D2TA {Q α : Type} {k : ℕ} (e : Q ≃ Fin k) (D : TwoWayTwoTapeDFA Q α) :
    TwoWayTwoTapeDFA (Fin k) α where
  start := e D.start
  accept := fun i => D.accept (e.symm i)
  step := fun i a₁ a₂ => (D.step (e.symm i) a₁ a₂).map fun tr => (e tr.1, tr.2.1, tr.2.2)
  boundary_safe := fun i a₁ a₂ q' d₁ d₂ h => by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
    exact D.boundary_safe (e.symm i) a₁ a₂ r e₁ e₂ hr

/-- `reindex2D2TA` preserves acceptance identically. -/
theorem reindex2D2TA_accepts_iff {Q α : Type} {k : ℕ} (e : Q ≃ Fin k)
    (D : TwoWayTwoTapeDFA Q α) (u v : List α) :
    (reindex2D2TA e D).Accepts u v ↔ D.Accepts u v := by
  have hstep : ∀ c : Cfg Q u.length v.length,
      (reindex2D2TA e D).stepCfg u v ⟨e c.q, c.i, c.j⟩ =
        (D.stepCfg u v c).map fun c' => ⟨e c'.q, c'.i, c'.j⟩ := by
    intro c
    unfold TwoWayTwoTapeDFA.stepCfg reindex2D2TA
    simp only [Equiv.symm_apply_apply]
    cases D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
    | none => rfl
    | some tr =>
        rcases tr with ⟨q', d₁, d₂⟩
        dsimp only [Option.map]
        cases Move3.stepPos u.length c.i d₁ <;> cases Move3.stepPos v.length c.j d₂ <;> rfl
  have hrun : ∀ t (c : Cfg Q u.length v.length),
      (reindex2D2TA e D).runFrom u v t ⟨e c.q, c.i, c.j⟩ =
        (D.runFrom u v t c).map fun c' => ⟨e c'.q, c'.i, c'.j⟩ := by
    intro t
    induction t with
    | zero => intro c; rfl
    | succ t ih =>
        intro c; simp only [TwoWayTwoTapeDFA.runFrom, hstep]
        cases D.stepCfg u v c with
        | none => rfl
        | some c₁ => exact ih c₁
  unfold TwoWayTwoTapeDFA.Accepts
  constructor
  · rintro ⟨t, c', hr, hacc⟩
    change (reindex2D2TA e D).runFrom u v t ⟨e (initCfg u.length v.length D.start).q,
      (initCfg u.length v.length D.start).i, (initCfg u.length v.length D.start).j⟩ = some c' at hr
    rw [hrun, Option.map_eq_some_iff] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    exact ⟨t, c, hc, by simpa [reindex2D2TA] using hacc⟩
  · rintro ⟨t, c, hc, hacc⟩
    refine ⟨t, ⟨e c.q, c.i, c.j⟩, ?_, by simpa [reindex2D2TA] using hacc⟩
    change (reindex2D2TA e D).runFrom u v t ⟨e (initCfg u.length v.length D.start).q,
      (initCfg u.length v.length D.start).i, (initCfg u.length v.length D.start).j⟩ = _
    rw [hrun, hc]; rfl

/-- Normalizes a `2D2TA` over `Fin k` so that acceptance always rewinds both heads to `(0, 0)`
and halts at the unique sink `c_acc = (⟨k + 2, _⟩, 0, 0)` (while non-accepting dead ends loop
at `k + 3`). -/
def norm2D2TA {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) :
    TwoWayTwoTapeDFA (NormQ k) α where
  start := ⟨D.start.val, by omega⟩
  accept := fun q => decide (q.val = k + 2)
  step := fun q a₁ a₂ =>
    if h : q.val < k then
      let q0 : Fin k := ⟨q.val, h⟩
      if D.accept q0 then some (⟨k, by omega⟩, .Stay, .Stay)
      else match D.step q0 a₁ a₂ with
        | some (q', d₁, d₂) => some (⟨q'.val, by omega⟩, d₁, d₂)
        | none => some (⟨k + 3, by omega⟩, .Stay, .Stay)
    else if q.val = k then
      match a₁ with | .leftEnd => some (⟨k + 1, by omega⟩, .Stay, .Stay) | _ => some (⟨k, by omega⟩, .L, .Stay)
    else if q.val = k + 1 then
      match a₂ with | .leftEnd => some (⟨k + 2, by omega⟩, .Stay, .Stay) | _ => some (⟨k + 1, by omega⟩, .Stay, .L)
    else if q.val = k + 2 then none
    else some (⟨k + 3, by omega⟩, .Stay, .Stay)
  boundary_safe := fun q a₁ a₂ q' d₁ d₂ h => by
    dsimp only at h
    split at h
    · split at h
      · cases h; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
      · cases hst : D.step ⟨q.val, ‹_›⟩ a₁ a₂ with
        | none => rw [hst] at h; cases h; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
        | some tr =>
            rw [hst] at h; rcases tr with ⟨r, e₁, e₂⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
            exact D.boundary_safe _ a₁ a₂ r e₁ e₂ hst
    · split at h
      · cases a₁ <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
          rcases h with ⟨_, rfl, rfl⟩ <;> cases a₂ <;> simp [Move3.validFor]
      · split at h
        · cases a₂ <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
            rcases h with ⟨_, rfl, rfl⟩ <;> cases a₁ <;> simp [Move3.validFor]
        · split at h
          · cases h
          · cases h; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]

/-- Unique accepting sink configuration `c_acc = (⟨k + 2, _⟩, 0, 0)` of `norm2D2TA D`. -/
def normAccCfg {k : ℕ} (m n : ℕ) : Cfg (NormQ k) m n :=
  initCfg m n ⟨k + 2, by omega⟩

/-- `normAccCfg` is a sink of `(norm2D2TA D).stepCfg u v`. -/
theorem norm2D2TA_step_acc {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) (u v : List α) :
    (norm2D2TA D).stepCfg u v (normAccCfg u.length v.length) = none := by
  rw [TwoWayTwoTapeDFA.stepCfg_eq_none_iff]
  unfold norm2D2TA normAccCfg initCfg
  have h1 : ¬ (k + 2 < k) := by omega
  have h2 : ¬ (k + 2 = k) := by omega
  have h3 : ¬ (k + 2 = k + 1) := by omega
  simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

private theorem norm_rewind_reaches {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) (i : Fin (u.length + 2)) (j : Fin (v.length + 2)) :
    Reaches ((norm2D2TA D).stepCfg u v) ⟨⟨k, by omega⟩, i, j⟩ (normAccCfg u.length v.length) := by
  have hr1 : ∀ (i₀ : Fin (u.length + 2)),
      Reaches ((norm2D2TA D).stepCfg u v)
        ⟨⟨k, by omega⟩, i₀, j⟩ ⟨⟨k + 1, by omega⟩, ⟨0, Nat.succ_pos _⟩, j⟩ := by
    intro i₀; rcases i₀ with ⟨iv, hiv⟩
    induction iv with
    | zero =>
        refine ⟨1, ReachesIn.step ?_ (ReachesIn.refl _)⟩
        rw [TwoWayTwoTapeDFA.stepCfg_eq_some_iff]
        refine ⟨.Stay, .Stay, ?_, rfl, rfl⟩
        unfold norm2D2TA; simp [tapeAt]
    | succ t ih =>
        have hne : tapeAt u ⟨t + 1, hiv⟩ ≠ .leftEnd := fun h => by
          have := (tapeAt_eq_leftEnd_iff u ⟨t + 1, hiv⟩).mp h; dsimp only at this; omega
        have hs : (norm2D2TA D).stepCfg u v ⟨⟨k, by omega⟩, ⟨t + 1, hiv⟩, j⟩ =
            some ⟨⟨k, by omega⟩, ⟨t, by omega⟩, j⟩ := by
          rw [TwoWayTwoTapeDFA.stepCfg_eq_some_iff]
          refine ⟨.L, .Stay, ?_, by simp [Move3.stepPos], rfl⟩
          unfold norm2D2TA; cases ht : tapeAt u ⟨t + 1, hiv⟩
          · exact absurd ht hne
          · simp
          · simp
        obtain ⟨r, hr⟩ := ih (by omega); exact ⟨r + 1, .step hs hr⟩
  have hr2 : ∀ (j₀ : Fin (v.length + 2)),
      Reaches ((norm2D2TA D).stepCfg u v)
        ⟨⟨k + 1, by omega⟩, ⟨0, Nat.succ_pos _⟩, j₀⟩ (normAccCfg u.length v.length) := by
    have h1 : ¬ (k + 1 < k) := by omega
    have h2 : ¬ (k + 1 = k) := by omega
    intro j₀; rcases j₀ with ⟨jv, hjv⟩
    induction jv with
    | zero =>
        refine ⟨1, ReachesIn.step ?_ (ReachesIn.refl _)⟩
        rw [TwoWayTwoTapeDFA.stepCfg_eq_some_iff]
        refine ⟨.Stay, .Stay, ?_, rfl, rfl⟩
        unfold norm2D2TA normAccCfg initCfg; simp [h1, tapeAt]
    | succ t ih =>
        have hne : tapeAt v ⟨t + 1, hjv⟩ ≠ .leftEnd := fun h => by
          have := (tapeAt_eq_leftEnd_iff v ⟨t + 1, hjv⟩).mp h; dsimp only at this; omega
        have hs : (norm2D2TA D).stepCfg u v ⟨⟨k + 1, by omega⟩, ⟨0, Nat.succ_pos _⟩, ⟨t + 1, hjv⟩⟩ =
            some ⟨⟨k + 1, by omega⟩, ⟨0, Nat.succ_pos _⟩, ⟨t, by omega⟩⟩ := by
          rw [TwoWayTwoTapeDFA.stepCfg_eq_some_iff]
          refine ⟨.Stay, .L, ?_, rfl, by simp [Move3.stepPos]⟩
          unfold norm2D2TA; cases ht : tapeAt v ⟨t + 1, hjv⟩
          · exact absurd ht hne
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        obtain ⟨r, hr⟩ := ih (by omega); exact ⟨r + 1, .step hs hr⟩
  obtain ⟨r₁, h₁⟩ := hr1 i; obtain ⟨r₂, h₂⟩ := hr2 j
  exact ⟨r₁ + r₂, reachesIn_trans h₁ h₂⟩

/-- `D.Accepts u v` holds iff the initial configuration of `norm2D2TA D` reaches `normAccCfg`. -/
theorem norm2D2TA_reaches_acc_iff {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) :
    Reaches ((norm2D2TA D).stepCfg u v)
      (initCfg u.length v.length (norm2D2TA D).start)
      (normAccCfg u.length v.length) ↔ D.Accepts u v := by
  have hdead : ∀ (t : ℕ) (c : Cfg (NormQ k) u.length v.length),
      c.q.val = k + 3 →
      ¬ ReachesIn ((norm2D2TA D).stepCfg u v) t c (normAccCfg u.length v.length) := by
    intro t; induction t with
    | zero => intro c hc hr; cases hr; simp [normAccCfg, initCfg] at hc
    | succ t ih =>
        intro c hc hr
        cases hr with
        | step hs hr' =>
            obtain ⟨_, _, hst, _, _⟩ := ((norm2D2TA D).stepCfg_eq_some_iff u v _ _).mp hs
            unfold norm2D2TA at hst
            have h1 : ¬ (c.q.val < k) := by omega
            have h2 : ¬ (c.q.val = k) := by omega
            have h3 : ¬ (c.q.val = k + 1) := by omega
            have h4 : ¬ (c.q.val = k + 2) := by omega
            simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            exact ih _ (by rw [← hst.1]) hr'
  constructor
  · rintro ⟨t, ht⟩
    have hgen : ∀ (t : ℕ) (c : Cfg (Fin k) u.length v.length),
        ReachesIn ((norm2D2TA D).stepCfg u v) t ⟨⟨c.q.val, by omega⟩, c.i, c.j⟩
          (normAccCfg u.length v.length) →
        ∃ r c', D.runFrom u v r c = some c' ∧ D.accept c'.q = true := by
      intro t; induction t with
      | zero =>
          intro c hr
          generalize hz : (⟨⟨c.q.val, by omega⟩, c.i, c.j⟩ : Cfg (NormQ k) u.length v.length) = z at hr
          cases hr
          have hq := congrArg (fun x => x.q.val) hz
          dsimp [normAccCfg, initCfg] at hq
          have := c.q.isLt; omega
      | succ t ih =>
          intro c hr
          cases hr with
          | step hs hr' =>
              rename_i c₁
              cases hacc : D.accept c.q
              · obtain ⟨d₁, d₂, hst, h1, h2⟩ := ((norm2D2TA D).stepCfg_eq_some_iff u v _ _).mp hs
                unfold norm2D2TA at hst
                simp only [c.q.isLt, ↓reduceDIte, Fin.eta, hacc, Bool.false_eq_true, ↓reduceIte] at hst
                cases hds : D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
                | none =>
                    rw [hds] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst
                    exact absurd hr' (hdead t _ (by rw [← hst.1]))
                | some tr =>
                    rcases tr with ⟨q', e₁, e₂⟩
                    rw [hds] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst
                    rcases hst with ⟨hq', rfl, rfl⟩
                    have hc₁ : c₁ = ⟨⟨q'.val, by omega⟩, c₁.i, c₁.j⟩ := by
                      rcases c₁ with ⟨q₁, i₁, j₁⟩; dsimp only at hq'; rw [hq']
                    rw [hc₁] at hr'
                    obtain ⟨r, c', hrun, hacc'⟩ := ih ⟨q', c₁.i, c₁.j⟩ hr'
                    have hstepD : D.stepCfg u v c = some ⟨q', c₁.i, c₁.j⟩ :=
                      (D.stepCfg_eq_some_iff u v c _).mpr ⟨e₁, e₂, hds, h1, h2⟩
                    exact ⟨r + 1, c', by simp [TwoWayTwoTapeDFA.runFrom, hstepD, hrun], hacc'⟩
              · exact ⟨0, c, rfl, hacc⟩
    exact hgen t (initCfg u.length v.length D.start) ht
  · rintro ⟨t, c, hr, hacc⟩
    have hgen : ∀ (t : ℕ) (c₀ c : Cfg (Fin k) u.length v.length),
        D.runFrom u v t c₀ = some c → D.accept c.q = true →
        Reaches ((norm2D2TA D).stepCfg u v)
          ⟨⟨c₀.q.val, by omega⟩, c₀.i, c₀.j⟩ (normAccCfg u.length v.length) := by
      intro t; induction t with
      | zero =>
          intro c₀ c hr hacc; cases hr
          have hs1 : (norm2D2TA D).stepCfg u v ⟨⟨c₀.q.val, by omega⟩, c₀.i, c₀.j⟩ =
              some ⟨⟨k, by omega⟩, c₀.i, c₀.j⟩ :=
            ((norm2D2TA D).stepCfg_eq_some_iff u v _ _).mpr
              ⟨.Stay, .Stay, by unfold norm2D2TA; simp [c₀.q.isLt, hacc], rfl, rfl⟩
          obtain ⟨r, hr'⟩ := norm_rewind_reaches D u v c₀.i c₀.j
          exact ⟨r + 1, .step hs1 hr'⟩
      | succ t ih =>
          intro c₀ c hr hacc
          cases hacc₀ : D.accept c₀.q
          · simp only [TwoWayTwoTapeDFA.runFrom] at hr
            cases hsD : D.stepCfg u v c₀ with
            | none => rw [hsD] at hr; cases hr
            | some c₁ =>
                rw [hsD, Option.bind_some] at hr
                obtain ⟨d₁, d₂, hst, h1, h2⟩ := (D.stepCfg_eq_some_iff u v c₀ c₁).mp hsD
                have hsN : (norm2D2TA D).stepCfg u v ⟨⟨c₀.q.val, by omega⟩, c₀.i, c₀.j⟩ =
                    some ⟨⟨c₁.q.val, by omega⟩, c₁.i, c₁.j⟩ :=
                  ((norm2D2TA D).stepCfg_eq_some_iff u v _ _).mpr
                    ⟨d₁, d₂, by unfold norm2D2TA; simp [c₀.q.isLt, hacc₀, hst], h1, h2⟩
                obtain ⟨r, hr'⟩ := ih c₁ c hr hacc
                exact ⟨r + 1, .step hsN hr'⟩
          · have hs1 : (norm2D2TA D).stepCfg u v ⟨⟨c₀.q.val, by omega⟩, c₀.i, c₀.j⟩ =
                some ⟨⟨k, by omega⟩, c₀.i, c₀.j⟩ :=
              ((norm2D2TA D).stepCfg_eq_some_iff u v _ _).mpr
                ⟨.Stay, .Stay, by unfold norm2D2TA; simp [c₀.q.isLt, hacc₀], rfl, rfl⟩
            obtain ⟨r, hr'⟩ := norm_rewind_reaches D u v c₀.i c₀.j
            exact ⟨r + 1, .step hs1 hr'⟩
    exact hgen t (initCfg u.length v.length D.start) c hr hacc

/-- Global lexicographic rank of `Cfg (Fin m) p r` ordered by `(i, j, q)` so that local `3 × 3`
head offsets `(d₁, d₂, q)` around any `(i_par, j_par)` agree strictly with the global order. -/
def cfgLexRank {m p r : ℕ} (c : Cfg (Fin m) p r) : ℕ :=
  (c.i.val * (r + 2) + c.j.val) * m + c.q.val

/-- Injectivity of `cfgLexRank`. -/
theorem cfgLexRank_injective {m p r : ℕ} : Function.Injective (cfgLexRank (m := m) (p := p) (r := r)) := by
  intro a b h
  have hqa := a.q.isLt; have hqb := b.q.isLt
  have hja := a.j.isLt; have hjb := b.j.isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hqa
  unfold cfgLexRank at h
  have hq : a.q.val = b.q.val := by
    have := congrArg (· % m) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hqa, Nat.mod_eq_of_lt hqb] using this
  have hij : a.i.val * (r + 2) + a.j.val = b.i.val * (r + 2) + b.j.val := by
    have := congrArg (· / m) h
    rw [Nat.mul_comm _ m, Nat.mul_comm _ m] at this
    simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt hqa, Nat.div_eq_of_lt hqb] using this
  have hj : a.j.val = b.j.val := by
    have := congrArg (· % (r + 2)) hij
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] using this
  have hi : a.i.val = b.i.val := by
    have := congrArg (· / (r + 2)) hij
    rw [Nat.mul_comm _ (r + 2), Nat.mul_comm _ (r + 2)] at this
    simpa [Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hja, Nat.div_eq_of_lt hjb] using this
  cases a; cases b; congr 1 <;> exact Fin.ext ‹_›

/-- Global `LinearOrder` on `Cfg (Fin m) p r` induced by `cfgLexRank` (ordered by `(i, j, q)`). -/
instance instLinearOrderCfgFin (m p r : ℕ) : LinearOrder (Cfg (Fin m) p r) :=
  LinearOrder.lift' cfgLexRank cfgLexRank_injective

/-- Local candidate index `idx : Fin (9 * m)` encoding `(d₁, d₂, q) ∈ Move3 × Move3 × Fin m`
in exact lexicographic order. -/
def encodeCand {m : ℕ} (d₁ d₂ : Move3) (q : Fin m) : Fin (9 * m) :=
  ⟨(d₁.toNat * 3 + d₂.toNat) * m + q.val, by
    have h1 := d₁.toNat_lt; have h2 := d₂.toNat_lt; have hq := q.isLt
    have h12 : d₁.toNat * 3 + d₂.toNat < 9 := by omega
    calc (d₁.toNat * 3 + d₂.toNat) * m + q.val
        < (d₁.toNat * 3 + d₂.toNat) * m + m := Nat.add_lt_add_left hq _
      _ = (d₁.toNat * 3 + d₂.toNat + 1) * m := by rw [Nat.succ_mul]
      _ ≤ 9 * m := Nat.mul_le_mul_right m h12⟩

/-- Decodes `idx : Fin (9 * m)` into `(d₁, d₂, q) ∈ Move3 × Move3 × Fin m`. -/
def decodeCand {m : ℕ} (hm : 0 < m) (idx : Fin (9 * m)) : Move3 × Move3 × Fin m :=
  (Move3.fromNat (idx.val / (3 * m)),
   Move3.fromNat ((idx.val / m) % 3),
   ⟨idx.val % m, Nat.mod_lt _ hm⟩)

/-- `decodeCand` is the left inverse of `encodeCand`. -/
theorem decodeCand_encodeCand {m : ℕ} (hm : 0 < m) (d₁ d₂ : Move3) (q : Fin m) :
    decodeCand hm (encodeCand d₁ d₂ q) = (d₁, d₂, q) := by
  unfold decodeCand encodeCand
  have h2 := d₂.toNat_lt; have hq := q.isLt; have h3m : 0 < 3 * m := by omega
  have hdiv1 : ((d₁.toNat * 3 + d₂.toNat) * m + q.val) / (3 * m) = d₁.toNat := by
    have heq : (d₁.toNat * 3 + d₂.toNat) * m + q.val = (3 * m) * d₁.toNat + (d₂.toNat * m + q.val) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d₁.toNat (3 * m), Nat.add_assoc]
    have hrem : d₂.toNat * m + q.val < 3 * m := calc
      d₂.toNat * m + q.val < d₂.toNat * m + m := Nat.add_lt_add_left hq _
      _ = (d₂.toNat + 1) * m := by rw [Nat.succ_mul]
      _ ≤ 3 * m := Nat.mul_le_mul_right m h2
    rw [heq, Nat.mul_add_div h3m, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hdiv2 : ((d₁.toNat * 3 + d₂.toNat) * m + q.val) / m = d₁.toNat * 3 + d₂.toNat := by
    rw [Nat.mul_comm (d₁.toNat * 3 + d₂.toNat) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod2 : (d₁.toNat * 3 + d₂.toNat) % 3 = d₂.toNat := by
    rw [Nat.mul_comm d₁.toNat 3, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hmod3 : ((d₁.toNat * 3 + d₂.toNat) * m + q.val) % m = q.val := by
    rw [Nat.mul_comm (d₁.toNat * 3 + d₂.toNat) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  simp only [hdiv1, hdiv2, hmod2, hmod3, Move3.fromNat_toNat, Fin.eta]

/-- `encodeCand` is the right inverse of `decodeCand`. -/
theorem encodeCand_decodeCand {m : ℕ} (hm : 0 < m) (idx : Fin (9 * m)) :
    let t := decodeCand hm idx
    encodeCand t.1 t.2.1 t.2.2 = idx := by
  apply Fin.ext
  dsimp only [decodeCand, encodeCand]
  have hlt := idx.isLt
  have h1 : idx.val / (3 * m) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have h2 : (idx.val / m) % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [Move3.toNat_fromNat h1, Move3.toNat_fromNat h2]
  have hdiv : idx.val / (3 * m) = (idx.val / m) / 3 := by rw [Nat.mul_comm 3 m, Nat.div_div_eq_div_mul]
  rw [hdiv, Nat.mul_comm ((idx.val / m) / 3) 3, Nat.div_add_mod (idx.val / m) 3,
    Nat.mul_comm (idx.val / m) m, Nat.div_add_mod idx.val m]

/-- Evaluates local candidate `idx` around `par`, returning `some pred` iff `pred` is a valid
in-bounds predecessor of `par` under `D.stepCfg u v`. -/
def testCand {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) (par : Cfg (Fin m) u.length v.length) (idx : Fin (9 * m)) :
    Option (Cfg (Fin m) u.length v.length) :=
  let (d₁, d₂, qp) := decodeCand hm idx
  match Move3.stepPos u.length par.i d₁, Move3.stepPos v.length par.j d₂ with
  | some ip, some jp =>
      if D.stepCfg u v ⟨qp, ip, jp⟩ = some par then some ⟨qp, ip, jp⟩ else none
  | _, _ => none

/-- If `testCand hm D u v par idx = some p`, then `D.stepCfg u v p = some par`. -/
theorem testCand_eq_some_step {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) {par p : Cfg (Fin m) u.length v.length} {idx : Fin (9 * m)}
    (ht : testCand hm D u v par idx = some p) : D.stepCfg u v p = some par := by
  unfold testCand at ht
  rcases hd : decodeCand hm idx with ⟨a, b, qp⟩
  rw [hd] at ht; dsimp only at ht
  cases ha : Move3.stepPos u.length par.i a with
  | none => rw [ha] at ht; cases ht
  | some ip =>
      cases hb : Move3.stepPos v.length par.j b with
      | none => rw [ha, hb] at ht; cases ht
      | some jp =>
          rw [ha, hb] at ht; dsimp only at ht
          by_cases hs : D.stepCfg u v ⟨qp, ip, jp⟩ = some par
          · simp only [hs, ↓reduceIte, Option.some.injEq] at ht; subst ht; exact hs
          · simp only [hs, ↓reduceIte] at ht; cases ht

/-- Exact agreement between local candidate order `idx₁ < idx₂` and global `Cfg` lexicographic
order `p₁ < p₂` around any fixed parent `par`. -/
theorem testCand_lt_of_lt {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) (par p₁ p₂ : Cfg (Fin m) u.length v.length)
    {idx₁ idx₂ : Fin (9 * m)}
    (h₁ : testCand hm D u v par idx₁ = some p₁)
    (h₂ : testCand hm D u v par idx₂ = some p₂)
    (hlt : idx₁ < idx₂) : p₁ < p₂ := by
  have hextract : ∀ {idx : Fin (9 * m)} {p : Cfg (Fin m) u.length v.length},
      testCand hm D u v par idx = some p →
      let t := decodeCand hm idx
      Move3.stepPos u.length par.i t.1 = some p.i ∧
      Move3.stepPos v.length par.j t.2.1 = some p.j ∧ t.2.2 = p.q := by
    intro idx p h
    unfold testCand at h; rcases hd : decodeCand hm idx with ⟨a, b, qp⟩; rw [hd] at h; dsimp only at h ⊢
    cases ha : Move3.stepPos u.length par.i a with
    | none => rw [ha] at h; cases h
    | some ip =>
        cases hb : Move3.stepPos v.length par.j b with
        | none => rw [ha, hb] at h; cases h
        | some jp =>
            rw [ha, hb] at h; dsimp only at h
            by_cases hs : D.stepCfg u v ⟨qp, ip, jp⟩ = some par
            · simp only [hs, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
            · simp only [hs, ↓reduceIte] at h; cases h
  rcases hd₁ : decodeCand hm idx₁ with ⟨a₁, b₁, q₁⟩
  rcases hd₂ : decodeCand hm idx₂ with ⟨a₂, b₂, q₂⟩
  obtain ⟨ha₁, hb₁, hq₁eq⟩ := hextract h₁; rw [hd₁] at ha₁ hb₁ hq₁eq
  obtain ⟨ha₂, hb₂, hq₂eq⟩ := hextract h₂; rw [hd₂] at ha₂ hb₂ hq₂eq
  have he₁ : encodeCand a₁ b₁ q₁ = idx₁ := by have := encodeCand_decodeCand hm idx₁; rwa [hd₁] at this
  have he₂ : encodeCand a₂ b₂ q₂ = idx₂ := by have := encodeCand_decodeCand hm idx₂; rwa [hd₂] at this
  have hlt' : (a₁.toNat * 3 + b₁.toNat) * m + q₁.val < (a₂.toNat * 3 + b₂.toNat) * m + q₂.val := by
    have := hlt; rw [← he₁, ← he₂] at this; exact this
  show cfgLexRank p₁ < cfgLexRank p₂
  unfold cfgLexRank
  rw [← hq₁eq, ← hq₂eq]
  have hq₁lt := q₁.isLt; have hq₂lt := q₂.isLt
  have hjp₁ := p₁.j.isLt; have hb₁lt := b₁.toNat_lt; have hb₂lt := b₂.toNat_lt
  by_cases ha : a₁ = a₂
  · subst ha; rw [ha₁, Option.some.injEq] at ha₂; rw [ha₂]
    by_cases hb : b₁ = b₂
    · subst hb; rw [hb₁, Option.some.injEq] at hb₂; rw [hb₂]
      exact Nat.add_lt_add_left (Nat.lt_of_add_lt_add_left hlt') _
    · have hblt : b₁ < b₂ := by
        rcases lt_or_gt_of_ne hb with h | h
        · exact h
        · exfalso
          have hgt : b₂.toNat < b₁.toNat := h
          have := Nat.mul_le_mul_right m (show a₁.toNat * 3 + b₂.toNat + 1 ≤ a₁.toNat * 3 + b₁.toNat by omega)
          rw [Nat.succ_mul] at this; omega
      have hjlt : p₁.j.val < p₂.j.val := Move3.stepPos_lt_of_lt hb₁ hb₂ hblt
      have hmul := Nat.mul_le_mul_right m (show p₂.i.val * (v.length + 2) + p₁.j.val + 1 ≤
        p₂.i.val * (v.length + 2) + p₂.j.val by omega)
      rw [Nat.succ_mul] at hmul; omega
  · have halt : a₁ < a₂ := by
      rcases lt_or_gt_of_ne ha with h | h
      · exact h
      · exfalso
        have hgt : a₂.toNat < a₁.toNat := h
        have := Nat.mul_le_mul_right m (show a₂.toNat * 3 + b₂.toNat + 1 ≤ a₁.toNat * 3 + b₁.toNat by omega)
        rw [Nat.succ_mul] at this; omega
    have hilt : p₁.i.val < p₂.i.val := Move3.stepPos_lt_of_lt ha₁ ha₂ halt
    have hbase : p₁.i.val * (v.length + 2) + p₁.j.val < p₂.i.val * (v.length + 2) + p₂.j.val := calc
      p₁.i.val * (v.length + 2) + p₁.j.val
        < p₁.i.val * (v.length + 2) + (v.length + 2) := Nat.add_lt_add_left hjp₁ _
      _ = (p₁.i.val + 1) * (v.length + 2) := by rw [Nat.succ_mul]
      _ ≤ p₂.i.val * (v.length + 2) := Nat.mul_le_mul_right _ hilt
      _ ≤ p₂.i.val * (v.length + 2) + p₂.j.val := Nat.le_add_right _ _
    have hmul := Nat.mul_le_mul_right m hbase
    rw [Nat.succ_mul] at hmul; omega

/-- Every predecessor `p` of `par` (`D.stepCfg u v p = some par`) appears at a unique local
candidate index `idx : Fin (9 * m)`. -/
theorem exists_testCand_of_step {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) {p par : Cfg (Fin m) u.length v.length}
    (hs : D.stepCfg u v p = some par) :
    ∃ idx : Fin (9 * m), testCand hm D u v par idx = some p := by
  obtain ⟨d₁, d₂, _, h1, h2⟩ := (D.stepCfg_eq_some_iff u v p par).mp hs
  refine ⟨encodeCand d₁.opp d₂.opp p.q, ?_⟩
  unfold testCand; rw [decodeCand_encodeCand hm]; dsimp only
  rw [Move3.stepPos_opp h1, Move3.stepPos_opp h2]; simp [hs]

/-- Scans local candidates from `startIdx` upward for the least valid predecessor of `par`. -/
def findCandFrom {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) (par : Cfg (Fin m) u.length v.length) (startIdx : ℕ) :
    Option (Cfg (Fin m) u.length v.length) :=
  if h : startIdx < 9 * m then
    match testCand hm D u v par ⟨startIdx, h⟩ with
    | some p => some p
    | none => findCandFrom hm D u v par (startIdx + 1)
  else none
termination_by 9 * m - startIdx

/-- Exact characterization of `findCandFrom = some p`. -/
theorem findCandFrom_some_iff {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) (par : Cfg (Fin m) u.length v.length) (startIdx : ℕ)
    (p : Cfg (Fin m) u.length v.length) :
    findCandFrom hm D u v par startIdx = some p ↔
      ∃ idx : Fin (9 * m), startIdx ≤ idx.val ∧ testCand hm D u v par idx = some p ∧
        ∀ idx' : Fin (9 * m), startIdx ≤ idx'.val → idx' < idx →
          testCand hm D u v par idx' = none := by
  have hgo : ∀ d s : ℕ, 9 * m - s = d →
      (findCandFrom hm D u v par s = some p ↔
        ∃ idx : Fin (9 * m), s ≤ idx.val ∧ testCand hm D u v par idx = some p ∧
          ∀ idx' : Fin (9 * m), s ≤ idx'.val → idx' < idx → testCand hm D u v par idx' = none) := by
    intro d; induction d with
    | zero =>
        intro s hs; have hge : ¬ (s < 9 * m) := by omega
        rw [findCandFrom]; simp only [hge, ↓reduceDIte]
        constructor
        · intro h; cases h
        · rintro ⟨idx, hle, _⟩; exact absurd (Nat.lt_of_le_of_lt hle idx.isLt) hge
    | succ d ih =>
        intro s hs; have hlt : s < 9 * m := by omega
        rw [findCandFrom]; simp only [hlt, ↓reduceDIte]
        cases ht : testCand hm D u v par ⟨s, hlt⟩ with
        | some p₀ =>
            simp only [Option.some.injEq]
            constructor
            · rintro rfl
              exact ⟨⟨s, hlt⟩, le_rfl, ht, fun _ hle hlt' => absurd (Nat.lt_of_le_of_lt hle hlt') (Nat.lt_irrefl _)⟩
            · rintro ⟨idx, hle, hti, hmin⟩
              by_cases heq : idx.val = s
              · have : idx = ⟨s, hlt⟩ := Fin.ext heq; rw [this, ht, Option.some.injEq] at hti; exact hti
              · have := hmin ⟨s, hlt⟩ le_rfl (Fin.mk_lt_mk.mpr (by omega)); rw [ht] at this; cases this
        | none =>
            rw [ih (s + 1) (by omega)]
            constructor
            · rintro ⟨idx, hle, hti, hmin⟩
              refine ⟨idx, by omega, hti, fun idx' hle' hlt' => ?_⟩
              by_cases heq : idx'.val = s
              · rw [show idx' = ⟨s, hlt⟩ from Fin.ext heq]; exact ht
              · exact hmin idx' (by omega) hlt'
            · rintro ⟨idx, hle, hti, hmin⟩
              have hne : idx.val ≠ s := fun heq => by
                rw [show idx = ⟨s, hlt⟩ from Fin.ext heq, ht] at hti; cases hti
              exact ⟨idx, by omega, hti, fun idx' hle' hlt' => hmin idx' (by omega) hlt'⟩
  exact hgo (9 * m - startIdx) startIdx rfl

/-- Exact characterization of `findCandFrom = none`. -/
theorem findCandFrom_none_iff {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) (par : Cfg (Fin m) u.length v.length) (startIdx : ℕ) :
    findCandFrom hm D u v par startIdx = none ↔
      ∀ idx : Fin (9 * m), startIdx ≤ idx.val → testCand hm D u v par idx = none := by
  constructor
  · intro hn idx hle
    cases ht : testCand hm D u v par idx with
    | none => rfl
    | some p =>
        have hgo : ∀ k : ℕ, ∀ idx₀ : Fin (9 * m), idx₀.val = k → startIdx ≤ idx₀.val →
            (testCand hm D u v par idx₀).isSome = true → False := by
          intro k; induction k using Nat.strong_induction_on with
          | h k ih =>
              intro idx₀ hval hle₀ hsome
              by_cases hex : ∃ idx' : Fin (9 * m), startIdx ≤ idx'.val ∧ idx' < idx₀ ∧
                  (testCand hm D u v par idx').isSome = true
              · obtain ⟨idx', hle', hlt', hs'⟩ := hex
                exact ih idx'.val (by rw [← hval]; exact hlt') idx' rfl hle' hs'
              · cases ht₀ : testCand hm D u v par idx₀ with
                | none => rw [ht₀] at hsome; cases hsome
                | some p₀ =>
                    have hmin : ∀ idx' : Fin (9 * m), startIdx ≤ idx'.val → idx' < idx₀ →
                        testCand hm D u v par idx' = none := fun idx' hle' hlt' => by
                      cases ht' : testCand hm D u v par idx' with
                      | none => rfl
                      | some _ => exact absurd ⟨idx', hle', hlt', by simp [ht']⟩ hex
                    have hfs := (findCandFrom_some_iff hm D u v par startIdx p₀).mpr ⟨idx₀, hle₀, ht₀, hmin⟩
                    rw [hn] at hfs; cases hfs
        exact False.elim (hgo idx.val idx rfl hle (by simp [ht]))
  · intro hall
    cases hf : findCandFrom hm D u v par startIdx with
    | none => rfl
    | some p =>
        obtain ⟨idx, hle, hti, _⟩ := (findCandFrom_some_iff hm D u v par startIdx p).mp hf
        rw [hall idx hle] at hti; cases hti

/-- `TreeLocalOps` instance for any `2D2TA` `D` over `Fin m` (`0 < m`), built purely from local
`3 × 3` head-offset candidate scanning. -/
def localOps2D2TA {m : ℕ} (hm : 0 < m) {α : Type} (D : TwoWayTwoTapeDFA (Fin m) α)
    (u v : List α) : TreeLocalOps (Cfg (Fin m) u.length v.length) where
  step := D.stepCfg u v
  firstPred := fun c => findCandFrom hm D u v c 0
  nextSibling := fun c =>
    match D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
    | none => none
    | some (qPar, d₁, d₂) =>
        match Move3.stepPos u.length c.i d₁, Move3.stepPos v.length c.j d₂ with
        | some iPar, some jPar =>
            findCandFrom hm D u v ⟨qPar, iPar, jPar⟩ ((encodeCand d₁.opp d₂.opp c.q).val + 1)
        | _, _ => none
  firstPred_some := fun c p => by
    rw [findCandFrom_some_iff]
    constructor
    · rintro ⟨idx, _, hti, hmin⟩
      refine ⟨testCand_eq_some_step hm D u v hti, fun q hq => ?_⟩
      obtain ⟨idxQ, htiQ⟩ := exists_testCand_of_step hm D u v hq
      rcases lt_trichotomy idx idxQ with hlt | rfl | hgt
      · exact le_of_lt (testCand_lt_of_lt hm D u v c p q hti htiQ hlt)
      · rw [hti] at htiQ; cases htiQ; exact le_rfl
      · have := hmin idxQ (Nat.zero_le _) hgt; rw [htiQ] at this; cases this
    · rintro ⟨hsp, hmin⟩
      obtain ⟨idx, hti⟩ := exists_testCand_of_step hm D u v hsp
      refine ⟨idx, Nat.zero_le _, hti, fun idx' _ hlt' => ?_⟩
      cases ht' : testCand hm D u v c idx' with
      | none => rfl
      | some q =>
          exact absurd (hmin q (testCand_eq_some_step hm D u v ht'))
            (not_le_of_gt (testCand_lt_of_lt hm D u v c q p ht' hti hlt'))
  firstPred_none := fun c => by
    rw [findCandFrom_none_iff]
    constructor
    · intro hall q hq; obtain ⟨idx, hti⟩ := exists_testCand_of_step hm D u v hq
      rw [hall idx (Nat.zero_le _)] at hti; cases hti
    · intro hno idx _
      cases ht : testCand hm D u v c idx with
      | none => rfl
      | some q => exact absurd (testCand_eq_some_step hm D u v ht) (hno q)
  nextSibling_some := fun c sib => by
    cases hst : D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
    | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, hpar, _⟩; rw [(D.stepCfg_eq_none_iff u v c).mpr hst] at hpar; cases hpar
    | some tr =>
        rcases tr with ⟨qPar, d₁, d₂⟩
        have ⟨hv₁, hv₂⟩ := D.boundary_safe _ _ _ _ _ _ hst
        have h1 := stepPos_eq_some_ofValid u c.i d₁ hv₁
        have h2 := stepPos_eq_some_ofValid v c.j d₂ hv₂
        set par : Cfg (Fin m) u.length v.length :=
          ⟨qPar, stepPosOfValid u c.i d₁ hv₁, stepPosOfValid v c.j d₂ hv₂⟩
        have hstepC : D.stepCfg u v c = some par :=
          (D.stepCfg_eq_some_iff u v c par).mpr ⟨d₁, d₂, hst, h1, h2⟩
        have hcIdx : testCand hm D u v par (encodeCand d₁.opp d₂.opp c.q) = some c := by
          unfold testCand; rw [decodeCand_encodeCand hm]; dsimp only
          rw [Move3.stepPos_opp h1, Move3.stepPos_opp h2]; simp [hstepC]
        dsimp only; rw [h1, h2, findCandFrom_some_iff]
        constructor
        · rintro ⟨idx, hle, hti, hmin⟩
          have hltC : encodeCand d₁.opp d₂.opp c.q < idx := Fin.lt_def.mpr (by omega)
          refine ⟨par, hstepC, testCand_eq_some_step hm D u v hti,
            testCand_lt_of_lt hm D u v par c sib hcIdx hti hltC, fun q hq hcq => ?_⟩
          obtain ⟨idxQ, htiQ⟩ := exists_testCand_of_step hm D u v hq
          have hidxQ_gt : encodeCand d₁.opp d₂.opp c.q < idxQ := by
            rcases lt_trichotomy (encodeCand d₁.opp d₂.opp c.q) idxQ with h | h | h
            · exact h
            · rw [← h, hcIdx] at htiQ; cases htiQ; exact absurd hcq (lt_irrefl _)
            · exact absurd (testCand_lt_of_lt hm D u v par q c htiQ hcIdx h) (lt_asymm hcq)
          rcases lt_trichotomy idx idxQ with hlt | rfl | hgt
          · exact le_of_lt (testCand_lt_of_lt hm D u v par sib q hti htiQ hlt)
          · rw [hti] at htiQ; cases htiQ; exact le_rfl
          · have := hmin idxQ hidxQ_gt hgt; rw [htiQ] at this; cases this
        · rintro ⟨par', hpc', hpsib', hcsib, hmin⟩
          rw [hstepC, Option.some.injEq] at hpc'; subst hpc'
          obtain ⟨idx, hti⟩ := exists_testCand_of_step hm D u v hpsib'
          have hgtC : encodeCand d₁.opp d₂.opp c.q < idx := by
            rcases lt_trichotomy (encodeCand d₁.opp d₂.opp c.q) idx with h | h | h
            · exact h
            · rw [← h, hcIdx] at hti; cases hti; exact absurd hcsib (lt_irrefl _)
            · exact absurd (testCand_lt_of_lt hm D u v par sib c hti hcIdx h) (lt_asymm hcsib)
          refine ⟨idx, hgtC, hti, fun idx' hle' hlt' => ?_⟩
          cases ht' : testCand hm D u v par idx' with
          | none => rfl
          | some q =>
              exact absurd (hmin q (testCand_eq_some_step hm D u v ht')
                (testCand_lt_of_lt hm D u v par c q hcIdx ht' hle'))
                (not_le_of_gt (testCand_lt_of_lt hm D u v par q sib ht' hti hlt'))
  nextSibling_none := fun c => by
    cases hst : D.step c.q (tapeAt u c.i) (tapeAt v c.j) with
    | none => exact ⟨fun _ => Or.inl ((D.stepCfg_eq_none_iff u v c).mpr hst), fun _ => rfl⟩
    | some tr =>
        rcases tr with ⟨qPar, d₁, d₂⟩
        have ⟨hv₁, hv₂⟩ := D.boundary_safe _ _ _ _ _ _ hst
        have h1 := stepPos_eq_some_ofValid u c.i d₁ hv₁
        have h2 := stepPos_eq_some_ofValid v c.j d₂ hv₂
        set par : Cfg (Fin m) u.length v.length :=
          ⟨qPar, stepPosOfValid u c.i d₁ hv₁, stepPosOfValid v c.j d₂ hv₂⟩
        have hstepC : D.stepCfg u v c = some par :=
          (D.stepCfg_eq_some_iff u v c par).mpr ⟨d₁, d₂, hst, h1, h2⟩
        have hcIdx : testCand hm D u v par (encodeCand d₁.opp d₂.opp c.q) = some c := by
          unfold testCand; rw [decodeCand_encodeCand hm]; dsimp only
          rw [Move3.stepPos_opp h1, Move3.stepPos_opp h2]; simp [hstepC]
        dsimp only; rw [h1, h2, findCandFrom_none_iff]
        constructor
        · intro hall
          refine Or.inr ⟨par, hstepC, fun q hcq hsq => ?_⟩
          obtain ⟨idxQ, htiQ⟩ := exists_testCand_of_step hm D u v hsq
          have hgtC : encodeCand d₁.opp d₂.opp c.q < idxQ := by
            rcases lt_trichotomy (encodeCand d₁.opp d₂.opp c.q) idxQ with h | h | h
            · exact h
            · rw [← h, hcIdx] at htiQ; cases htiQ; exact absurd hcq (lt_irrefl _)
            · exact absurd (testCand_lt_of_lt hm D u v par q c htiQ hcIdx h) (lt_asymm hcq)
          rw [hall idxQ hgtC] at htiQ; cases htiQ
        · rintro (hnone | ⟨par', hpc', hno⟩)
          · rw [hstepC] at hnone; cases hnone
          · rw [hstepC, Option.some.injEq] at hpc'; subst hpc'
            intro idx hle
            cases ht : testCand hm D u v par idx with
            | none => rfl
            | some q =>
                exact absurd (testCand_eq_some_step hm D u v ht)
                  (hno q (testCand_lt_of_lt hm D u v par c q hcIdx ht hle))

/-- Control states of Sipser's zero-stack halting `2D2TA` over an `m`-state normalized machine. -/
inductive HaltState (m : ℕ) where
  -- At configuration `(q, i, j)` with 1-bit DFS direction flag (`down` or `up`).
  | dfs (q : Fin m) (flag : DFSFlag)
  -- At parent `(qPar, i_par, j_par)` scanning local candidates from index `idx`.
  | scanFrom (qPar : Fin m) (idx : Fin (9 * m))
  -- Temporarily at candidate offset `par + (d₁, d₂)` probing predecessor transition.
  | probeAt (qPar : Fin m) (idx : Fin (9 * m))
  -- Unique accepting halting sink (`step = none`, `accept = true`).
  | haltAcc
  -- Unique rejecting halting sink (`step = none`, `accept = false`), entered only at `(0, 0)`.
  | haltRej
  deriving DecidableEq, Repr

/-- `Fintype` instance for `HaltState m`. -/
instance instFintypeHaltState (m : ℕ) : Fintype (HaltState m) :=
  Fintype.ofEquiv (Bool ⊕ (Fin m × DFSFlag) ⊕ (Fin m × Fin (9 * m)) ⊕ (Fin m × Fin (9 * m)))
    ⟨fun x => match x with
      | .inl true => .haltAcc | .inl false => .haltRej | .inr (.inl p) => .dfs p.1 p.2
      | .inr (.inr (.inl p)) => .scanFrom p.1 p.2 | .inr (.inr (.inr p)) => .probeAt p.1 p.2,
     fun s => match s with
      | .haltAcc => .inl true | .haltRej => .inl false | .dfs q f => .inr (.inl (q, f))
      | .scanFrom q i => .inr (.inr (.inl (q, i))) | .probeAt q i => .inr (.inr (.inr (q, i))),
     fun x => by
       rcases x with b | p | p | p
       · cases b <;> rfl
       · rfl
       · rfl
       · rfl,
     fun s => by cases s <;> rfl⟩

/-- **Sipser (1980) Halting `2D2TA` (`halting2D2TA`):**
Simulates `Sipser80BackwardDFSCore.sipserStep` directly using only the two read-only tape heads
and `O(m^2)` finite control states. -/
def halting2D2TA {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) :
    TwoWayTwoTapeDFA (HaltState (k + 4)) α where
  start := .dfs ⟨k + 2, by omega⟩ .down
  accept := fun s => match s with | .haltAcc => true | _ => false
  step := fun s a₁ a₂ =>
    match s with
    | .haltAcc => none
    | .haltRej => none
    | .dfs q .down =>
        if q == (norm2D2TA D).start && (match a₁ with | .leftEnd => true | _ => false) &&
            (match a₂ with | .leftEnd => true | _ => false) then
          some (.haltAcc, .Stay, .Stay)
        else some (.scanFrom q ⟨0, by omega⟩, .Stay, .Stay)
    | .dfs q .up =>
        if q == (norm2D2TA D).start && (match a₁ with | .leftEnd => true | _ => false) &&
            (match a₂ with | .leftEnd => true | _ => false) then
          some (.haltAcc, .Stay, .Stay)
        else match (norm2D2TA D).step q a₁ a₂ with
          | none => some (.haltRej, .Stay, .Stay)
          | some (qPar, d₁, d₂) =>
              let prev := encodeCand d₁.opp d₂.opp q
              if h : prev.val + 1 < 9 * (k + 4) then some (.scanFrom qPar ⟨prev.val + 1, h⟩, d₁, d₂)
              else some (.dfs qPar .up, d₁, d₂)
    | .scanFrom qPar idx =>
        let (d₁, d₂, _) := decodeCand (by omega : 0 < k + 4) idx
        if d₁.validFor a₁ && d₂.validFor a₂ then some (.probeAt qPar idx, d₁, d₂)
        else if h : idx.val + 1 < 9 * (k + 4) then some (.scanFrom qPar ⟨idx.val + 1, h⟩, .Stay, .Stay)
        else some (.dfs qPar .up, .Stay, .Stay)
    | .probeAt qPar idx =>
        let (d₁, d₂, qp) := decodeCand (by omega : 0 < k + 4) idx
        if (norm2D2TA D).step qp a₁ a₂ == some (qPar, d₁.opp, d₂.opp) then some (.dfs qp .down, .Stay, .Stay)
        else if d₁.opp.validFor a₁ && d₂.opp.validFor a₂ then
          if h : idx.val + 1 < 9 * (k + 4) then some (.scanFrom qPar ⟨idx.val + 1, h⟩, d₁.opp, d₂.opp)
          else some (.dfs qPar .up, d₁.opp, d₂.opp)
        else none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | haltAcc => cases h
    | haltRej => cases h
    | dfs q fl =>
        cases fl with
        | down =>
            dsimp only at h
            cases a₁ <;> cases a₂ <;> cases hq : (q == (norm2D2TA D).start) <;>
              simp only [hq, Bool.and_false, Bool.and_true,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
              (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        | up =>
            dsimp only at h
            cases a₁ <;> cases a₂ <;> cases hq : (q == (norm2D2TA D).start) <;>
              simp only [hq, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at h
            all_goals
              first
              | (simp only [Option.some.injEq, Prod.mk.injEq] at h
                 rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
              | (cases hst : (norm2D2TA D).step q _ _ with
                 | none =>
                     rw [hst] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                     rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
                 | some tr =>
                     rcases tr with ⟨qPar, e₁, e₂⟩; rw [hst] at h
                     by_cases hlt : (encodeCand e₁.opp e₂.opp q).val + 1 < 9 * (k + 4)
                     · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
                       rcases h with ⟨_, rfl, rfl⟩; exact (norm2D2TA D).boundary_safe q _ _ qPar _ _ hst
                     · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
                       rcases h with ⟨_, rfl, rfl⟩; exact (norm2D2TA D).boundary_safe q _ _ qPar _ _ hst)
    | scanFrom qPar idx =>
        dsimp only at h; rcases hdec : decodeCand (by omega : 0 < k + 4) idx with ⟨e₁, e₂, _⟩
        rw [hdec] at h; dsimp only at h
        cases hv : (e₁.validFor a₁ && e₂.validFor a₂)
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; exact Bool.and_eq_true_iff.mp hv
    | probeAt qPar idx =>
        dsimp only at h; rcases hdec : decodeCand (by omega : 0 < k + 4) idx with ⟨e₁, e₂, qp⟩
        rw [hdec] at h; dsimp only at h
        cases hhit : ((norm2D2TA D).step qp a₁ a₂ == some (qPar, e₁.opp, e₂.opp))
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at h
          cases hv : (e₁.opp.validFor a₁ && e₂.opp.validFor a₂)
          · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hv, ↓reduceIte] at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩; exact Bool.and_eq_true_iff.mp hv
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩; exact Bool.and_eq_true_iff.mp hv
        · simp only [hhit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]

private theorem scanFrom_sim {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) (u v : List α)
    (par : Cfg (NormQ k) u.length v.length) :
    ∀ (d : ℕ) (idx : Fin (9 * (k + 4))), 9 * (k + 4) - idx.val = d →
      ∃ t : ℕ, ∃ cEnd : Cfg (HaltState (k + 4)) u.length v.length,
        (halting2D2TA D).runFrom u v t ⟨.scanFrom par.q idx, par.i, par.j⟩ = some cEnd ∧
        (∀ r ≤ t, ∀ c', (halting2D2TA D).runFrom u v r ⟨.scanFrom par.q idx, par.i, par.j⟩ = some c' →
          (halting2D2TA D).accept c'.q = false) ∧
        match findCandFrom (by omega) (norm2D2TA D) u v par idx.val with
        | some p => cEnd = ⟨.dfs p.q .down, p.i, p.j⟩
        | none => cEnd = ⟨.dfs par.q .up, par.i, par.j⟩ := by
  have hm : 0 < k + 4 := by omega
  intro d; induction d with
  | zero => intro idx hd; omega
  | succ d ih =>
      intro idx hd
      rcases hdec : decodeCand hm idx with ⟨d₁, d₂, qp⟩
      have hfind_unfold : findCandFrom hm (norm2D2TA D) u v par idx.val =
          match testCand hm (norm2D2TA D) u v par idx with
          | some p => some p
          | none => findCandFrom hm (norm2D2TA D) u v par (idx.val + 1) := by
        have hlt : idx.val < 9 * (k + 4) := idx.isLt
        rw [findCandFrom]
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨idx.val, hlt⟩ : Fin (9 * (k + 4))) = idx := Fin.ext rfl
        rw [heq]
        cases testCand hm (norm2D2TA D) u v par idx <;> rfl
      cases hv : (d₁.validFor (tapeAt u par.i) && d₂.validFor (tapeAt v par.j))
      · have htc_none : testCand hm (norm2D2TA D) u v par idx = none := by
          unfold testCand; rw [hdec]; dsimp only
          have hnot : ¬ (d₁.validFor (tapeAt u par.i) = true ∧ d₂.validFor (tapeAt v par.j) = true) :=
            fun h => by rw [Bool.and_eq_true_iff.mpr h] at hv; cases hv
          cases h1 : Move3.stepPos u.length par.i d₁ with
          | none => rfl
          | some _ =>
              cases h2 : Move3.stepPos v.length par.j d₂ with
              | none => rfl
              | some _ =>
                  exact absurd ⟨(validFor_tapeAt_iff_isSome u par.i d₁).mpr (by simp [h1]),
                    (validFor_tapeAt_iff_isSome v par.j d₂).mpr (by simp [h2])⟩ hnot
        by_cases hnext : idx.val + 1 < 9 * (k + 4)
        · have hstep1 : (halting2D2TA D).stepCfg u v ⟨.scanFrom par.q idx, par.i, par.j⟩ =
              some ⟨.scanFrom par.q ⟨idx.val + 1, hnext⟩, par.i, par.j⟩ :=
            ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by
              dsimp only [halting2D2TA]; rw [hdec]; dsimp only
              simp only [hv, Bool.false_eq_true, ↓reduceIte, hnext, ↓reduceDIte], rfl, rfl⟩
          obtain ⟨t', cEnd, hrun', hnoacc', hmatch'⟩ := ih ⟨idx.val + 1, hnext⟩ (by dsimp only; omega)
          refine ⟨1 + t', cEnd, ?_, ?_, by rw [hfind_unfold, htc_none]; exact hmatch'⟩
          · rw [(halting2D2TA D).runFrom_add u v 1 t']; simp [TwoWayTwoTapeDFA.runFrom, hstep1, hrun']
          · intro r hr c' hrc
            rcases r with _ | r'
            · cases hrc; rfl
            · rw [show r' + 1 = 1 + r' by omega, (halting2D2TA D).runFrom_add u v 1 r'] at hrc
              simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc
              exact hnoacc' r' (by omega) c' hrc
        · have hstep1 : (halting2D2TA D).stepCfg u v ⟨.scanFrom par.q idx, par.i, par.j⟩ =
              some ⟨.dfs par.q .up, par.i, par.j⟩ :=
            ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by
              dsimp only [halting2D2TA]; rw [hdec]; dsimp only
              simp only [hv, Bool.false_eq_true, ↓reduceIte, hnext, ↓reduceDIte], rfl, rfl⟩
          refine ⟨1, ⟨.dfs par.q .up, par.i, par.j⟩, by simp [TwoWayTwoTapeDFA.runFrom, hstep1], ?_, ?_⟩
          · intro r hr c' hrc
            rcases r with _ | _ | r
            · cases hrc; rfl
            · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
            · omega
          · rw [hfind_unfold, htc_none, findCandFrom]; simp only [hnext, ↓reduceDIte]
      · have ⟨hv₁, hv₂⟩ := Bool.and_eq_true_iff.mp hv
        have hp₁ := stepPos_eq_some_ofValid u par.i d₁ hv₁
        have hp₂ := stepPos_eq_some_ofValid v par.j d₂ hv₂
        set ip := stepPosOfValid u par.i d₁ hv₁; set jp := stepPosOfValid v par.j d₂ hv₂
        have hstep1 : (halting2D2TA D).stepCfg u v ⟨.scanFrom par.q idx, par.i, par.j⟩ =
            some ⟨.probeAt par.q idx, ip, jp⟩ :=
          ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, d₂, by
            dsimp only [halting2D2TA]; rw [hdec]; dsimp only
            simp only [hv, ↓reduceIte], hp₁, hp₂⟩
        have hopp₁ := Move3.stepPos_opp hp₁; have hopp₂ := Move3.stepPos_opp hp₂
        have hvopp₁ : d₁.opp.validFor (tapeAt u ip) = true :=
          (validFor_tapeAt_iff_isSome u ip d₁.opp).mpr (by simp [hopp₁])
        have hvopp₂ : d₂.opp.validFor (tapeAt v jp) = true :=
          (validFor_tapeAt_iff_isSome v jp d₂.opp).mpr (by simp [hopp₂])
        have htc : testCand hm (norm2D2TA D) u v par idx =
            if (norm2D2TA D).stepCfg u v ⟨qp, ip, jp⟩ = some par then some ⟨qp, ip, jp⟩ else none := by
          unfold testCand; rw [hdec]; dsimp only; rw [hp₁, hp₂]
        have hstep_match : ((norm2D2TA D).step qp (tapeAt u ip) (tapeAt v jp) == some (par.q, d₁.opp, d₂.opp)) = true ↔
            (norm2D2TA D).stepCfg u v ⟨qp, ip, jp⟩ = some par := by
          rw [beq_iff_eq, (norm2D2TA D).stepCfg_eq_some_iff]
          exact ⟨fun hs => ⟨d₁.opp, d₂.opp, hs, hopp₁, hopp₂⟩,
            fun ⟨e₁, e₂, hs, he₁, he₂⟩ => by
              rw [Move3.stepPos_inj_dir he₁ hopp₁, Move3.stepPos_inj_dir he₂ hopp₂] at hs; exact hs⟩
        cases hbeq : ((norm2D2TA D).step qp (tapeAt u ip) (tapeAt v jp) == some (par.q, d₁.opp, d₂.opp))
        · have hhit : ¬ ((norm2D2TA D).stepCfg u v ⟨qp, ip, jp⟩ = some par) := fun h => by
            rw [hstep_match.mpr h] at hbeq; cases hbeq
          have htc_none : testCand hm (norm2D2TA D) u v par idx = none := by simp only [htc, hhit, ↓reduceIte]
          by_cases hnext : idx.val + 1 < 9 * (k + 4)
          · have hstep2 : (halting2D2TA D).stepCfg u v ⟨.probeAt par.q idx, ip, jp⟩ =
                some ⟨.scanFrom par.q ⟨idx.val + 1, hnext⟩, par.i, par.j⟩ :=
              ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨d₁.opp, d₂.opp, by
                dsimp only [halting2D2TA]; rw [hdec]; dsimp only
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte,
                  hvopp₁, hvopp₂, Bool.and_self, hnext, ↓reduceDIte], hopp₁, hopp₂⟩
            obtain ⟨t', cEnd, hrun', hnoacc', hmatch'⟩ := ih ⟨idx.val + 1, hnext⟩ (by dsimp only; omega)
            refine ⟨2 + t', cEnd, ?_, ?_, by rw [hfind_unfold, htc_none]; exact hmatch'⟩
            · rw [(halting2D2TA D).runFrom_add u v 2 t']; simp [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2, hrun']
            · intro r hr c' hrc
              rcases r with _ | _ | r'
              · cases hrc; rfl
              · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
              · rw [show r' + 2 = 2 + r' by omega, (halting2D2TA D).runFrom_add u v 2 r'] at hrc
                simp only [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2, Option.bind_some] at hrc
                exact hnoacc' r' (by omega) c' hrc
          · have hstep2 : (halting2D2TA D).stepCfg u v ⟨.probeAt par.q idx, ip, jp⟩ =
                some ⟨.dfs par.q .up, par.i, par.j⟩ :=
              ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨d₁.opp, d₂.opp, by
                dsimp only [halting2D2TA]; rw [hdec]; dsimp only
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte,
                  hvopp₁, hvopp₂, Bool.and_self, hnext, ↓reduceDIte], hopp₁, hopp₂⟩
            refine ⟨2, ⟨.dfs par.q .up, par.i, par.j⟩, by simp [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2], ?_, ?_⟩
            · intro r hr c' hrc
              rcases r with _ | _ | _ | r
              · cases hrc; rfl
              · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
              · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2, Option.bind_some] at hrc; cases hrc; rfl
              · omega
            · rw [hfind_unfold, htc_none, findCandFrom]; simp only [hnext, ↓reduceDIte]
        · have hhit : (norm2D2TA D).stepCfg u v ⟨qp, ip, jp⟩ = some par := hstep_match.mp hbeq
          have hstep2 : (halting2D2TA D).stepCfg u v ⟨.probeAt par.q idx, ip, jp⟩ = some ⟨.dfs qp .down, ip, jp⟩ :=
            ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by
              dsimp only [halting2D2TA]; rw [hdec]; dsimp only
              simp only [hbeq, ↓reduceIte], rfl, rfl⟩
          refine ⟨2, ⟨.dfs qp .down, ip, jp⟩, by simp [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2], ?_, ?_⟩
          · intro r hr c' hrc
            rcases r with _ | _ | _ | r
            · cases hrc; rfl
            · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
            · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, hstep2, Option.bind_some] at hrc; cases hrc; rfl
            · omega
          · rw [hfind_unfold, htc]; simp only [hhit, ↓reduceIte]

private theorem dfs_check_init {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) (u v : List α)
    (c : Cfg (NormQ k) u.length v.length) :
    (c.q == (norm2D2TA D).start && (match tapeAt u c.i with | .leftEnd => true | _ => false) &&
      (match tapeAt v c.j with | .leftEnd => true | _ => false)) = true ↔
      c = initCfg u.length v.length (norm2D2TA D).start := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hq, hi⟩, hj⟩
    have hi0 : c.i.val = 0 := by
      cases ht : tapeAt u c.i
      · exact (tapeAt_eq_leftEnd_iff u c.i).mp ht
      · rw [ht] at hi; cases hi
      · rw [ht] at hi; cases hi
    have hj0 : c.j.val = 0 := by
      cases ht : tapeAt v c.j
      · exact (tapeAt_eq_leftEnd_iff v c.j).mp ht
      · rw [ht] at hj; cases hj
      · rw [ht] at hj; cases hj
    cases c; simp only [initCfg]; congr 1
    · exact Fin.ext hi0
    · exact Fin.ext hj0
  · rintro rfl; simp only [initCfg, tapeAt_zero, and_self]

private theorem dfs_macro_step_init {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) (f : DFSFlag) :
    let cInit := initCfg u.length v.length (norm2D2TA D).start
    (halting2D2TA D).stepCfg u v ⟨.dfs cInit.q f, cInit.i, cInit.j⟩ =
      some ⟨.haltAcc, cInit.i, cInit.j⟩ := by
  intro cInit
  have hc := (dfs_check_init D u v cInit).mpr rfl
  exact ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr
    ⟨.Stay, .Stay, by cases f <;> (dsimp only [halting2D2TA]; simp only [hc, ↓reduceIte]), rfl, rfl⟩

private theorem dfs_macro_step_ne {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) (st : DFSState (Cfg (NormQ k) u.length v.length))
    (hne : st.cfg ≠ initCfg u.length v.length (norm2D2TA D).start) :
    let ops := localOps2D2TA (by omega : 0 < k + 4) (norm2D2TA D) u v
    ∃ t : ℕ, ∃ cEnd : Cfg (HaltState (k + 4)) u.length v.length,
      (halting2D2TA D).runFrom u v t ⟨.dfs st.cfg.q st.flag, st.cfg.i, st.cfg.j⟩ = some cEnd ∧
      (∀ r ≤ t, ∀ c', (halting2D2TA D).runFrom u v r ⟨.dfs st.cfg.q st.flag, st.cfg.i, st.cfg.j⟩ = some c' →
        (halting2D2TA D).accept c'.q = false) ∧
      match sipserStep ops st with
      | some st' => cEnd = ⟨.dfs st'.cfg.q st'.flag, st'.cfg.i, st'.cfg.j⟩
      | none => cEnd = ⟨.haltRej, st.cfg.i, st.cfg.j⟩ := by
  intro ops
  have hm : 0 < k + 4 := by omega
  have hc : (st.cfg.q == (norm2D2TA D).start &&
      (match tapeAt u st.cfg.i with | .leftEnd => true | _ => false) &&
      (match tapeAt v st.cfg.j with | .leftEnd => true | _ => false)) = false := by
    cases hb : (st.cfg.q == (norm2D2TA D).start &&
        (match tapeAt u st.cfg.i with | .leftEnd => true | _ => false) &&
        (match tapeAt v st.cfg.j with | .leftEnd => true | _ => false))
    · rfl
    · exact absurd ((dfs_check_init D u v st.cfg).mp hb) hne
  cases hfl : st.flag with
  | down =>
      have hstep1 : (halting2D2TA D).stepCfg u v ⟨.dfs st.cfg.q .down, st.cfg.i, st.cfg.j⟩ =
          some ⟨.scanFrom st.cfg.q ⟨0, by omega⟩, st.cfg.i, st.cfg.j⟩ :=
        ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr
          ⟨.Stay, .Stay, by dsimp only [halting2D2TA]; simp only [hc, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
      obtain ⟨t', cEnd, hrun', hnoacc', hmatch'⟩ :=
        scanFrom_sim D u v st.cfg (9 * (k + 4)) ⟨0, by omega⟩ (by dsimp only; omega)
      refine ⟨1 + t', cEnd, ?_, ?_, ?_⟩
      · rw [(halting2D2TA D).runFrom_add u v 1 t']; simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some]
        exact hrun'
      · intro r hr c' hrc
        rcases r with _ | r'
        · cases hrc; rfl
        · rw [show r' + 1 = 1 + r' by omega, (halting2D2TA D).runFrom_add u v 1 r'] at hrc
          simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc
          exact hnoacc' r' (by omega) c' hrc
      · simp only [sipserStep, hfl, ops, localOps2D2TA]
        cases hf : findCandFrom hm (norm2D2TA D) u v st.cfg 0 <;> simpa [hf] using hmatch'
  | up =>
      cases hds : (norm2D2TA D).step st.cfg.q (tapeAt u st.cfg.i) (tapeAt v st.cfg.j) with
      | none =>
          have hstep1 : (halting2D2TA D).stepCfg u v ⟨.dfs st.cfg.q .up, st.cfg.i, st.cfg.j⟩ =
              some ⟨.haltRej, st.cfg.i, st.cfg.j⟩ :=
            ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by
              dsimp only [halting2D2TA]; simp only [hc, Bool.false_eq_true, ↓reduceIte, hds], rfl, rfl⟩
          have hstep_none : (norm2D2TA D).stepCfg u v st.cfg = none :=
            ((norm2D2TA D).stepCfg_eq_none_iff u v st.cfg).mpr hds
          refine ⟨1, ⟨.haltRej, st.cfg.i, st.cfg.j⟩, by simp [TwoWayTwoTapeDFA.runFrom, hstep1], ?_, ?_⟩
          · intro r hr c' hrc
            rcases r with _ | _ | r
            · cases hrc; rfl
            · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
            · omega
          · simp only [sipserStep, hfl, ops, localOps2D2TA, hds, hstep_none, Option.map_none]
      | some tr =>
          rcases tr with ⟨qPar, d₁, d₂⟩
          have ⟨hv₁, hv₂⟩ := (norm2D2TA D).boundary_safe _ _ _ _ _ _ hds
          have hp₁ := stepPos_eq_some_ofValid u st.cfg.i d₁ hv₁
          have hp₂ := stepPos_eq_some_ofValid v st.cfg.j d₂ hv₂
          set par : Cfg (NormQ k) u.length v.length :=
            ⟨qPar, stepPosOfValid u st.cfg.i d₁ hv₁, stepPosOfValid v st.cfg.j d₂ hv₂⟩
          have hstepPar : (norm2D2TA D).stepCfg u v st.cfg = some par :=
            ((norm2D2TA D).stepCfg_eq_some_iff u v st.cfg par).mpr ⟨d₁, d₂, hds, hp₁, hp₂⟩
          set prev := encodeCand d₁.opp d₂.opp st.cfg.q
          by_cases hlt : prev.val + 1 < 9 * (k + 4)
          · have hstep1 : (halting2D2TA D).stepCfg u v ⟨.dfs st.cfg.q .up, st.cfg.i, st.cfg.j⟩ =
                some ⟨.scanFrom qPar ⟨prev.val + 1, hlt⟩, par.i, par.j⟩ :=
              ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, d₂, by
                dsimp only [halting2D2TA]
                simp only [hc, Bool.false_eq_true, ↓reduceIte, hds, prev, hlt, ↓reduceDIte], hp₁, hp₂⟩
            obtain ⟨t', cEnd, hrun', hnoacc', hmatch'⟩ :=
              scanFrom_sim D u v par (9 * (k + 4) - (prev.val + 1)) ⟨prev.val + 1, hlt⟩ rfl
            refine ⟨1 + t', cEnd, ?_, ?_, ?_⟩
            · rw [(halting2D2TA D).runFrom_add u v 1 t']; simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some]
              exact hrun'
            · intro r hr c' hrc
              rcases r with _ | r'
              · cases hrc; rfl
              · rw [show r' + 1 = 1 + r' by omega, (halting2D2TA D).runFrom_add u v 1 r'] at hrc
                simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc
                exact hnoacc' r' (by omega) c' hrc
            · simp only [sipserStep, hfl, ops, localOps2D2TA, hds, hp₁, hp₂, hstepPar]
              cases hf : findCandFrom hm (norm2D2TA D) u v par (prev.val + 1) <;>
                simpa [hf, par, prev] using hmatch'
          · have hstep1 : (halting2D2TA D).stepCfg u v ⟨.dfs st.cfg.q .up, st.cfg.i, st.cfg.j⟩ =
                some ⟨.dfs qPar .up, par.i, par.j⟩ :=
              ((halting2D2TA D).stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, d₂, by
                dsimp only [halting2D2TA]
                simp only [hc, Bool.false_eq_true, ↓reduceIte, hds, prev, hlt, ↓reduceDIte], hp₁, hp₂⟩
            refine ⟨1, ⟨.dfs qPar .up, par.i, par.j⟩, by simp [TwoWayTwoTapeDFA.runFrom, hstep1], ?_, ?_⟩
            · intro r hr c' hrc
              rcases r with _ | _ | r
              · cases hrc; rfl
              · simp only [TwoWayTwoTapeDFA.runFrom, hstep1, Option.bind_some] at hrc; cases hrc; rfl
              · omega
            · simp only [sipserStep, hfl, ops, localOps2D2TA, hds, hp₁, hp₂, hstepPar]
              have hfnone : findCandFrom hm (norm2D2TA D) u v par (prev.val + 1) = none := by
                rw [findCandFrom]; simp only [hlt, ↓reduceDIte]
              rw [show (⟨qPar, stepPosOfValid u st.cfg.i d₁ hv₁, stepPosOfValid v st.cfg.j d₂ hv₂⟩ :
                Cfg (NormQ k) u.length v.length) = par from rfl, hfnone]; rfl

private theorem halting2D2TA_sim_prefix {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) :
    let H := halting2D2TA D
    let ops := localOps2D2TA (by omega : 0 < k + 4) (norm2D2TA D) u v
    let root := normAccCfg (k := k) u.length v.length
    let cInit := initCfg u.length v.length (norm2D2TA D).start
    ∀ j : ℕ, j < 2 * (ReachTree ops.step root).card →
      (∀ i < j, ∀ st, sipserRunFrom ops ⟨root, .down⟩ i = some st → st.cfg ≠ cInit) →
      ∃ T : ℕ, ∃ st : DFSState (Cfg (NormQ k) u.length v.length),
        sipserRunFrom ops ⟨root, .down⟩ j = some st ∧
        H.runFrom u v T (initCfg u.length v.length H.start) =
          some ⟨.dfs st.cfg.q st.flag, st.cfg.i, st.cfg.j⟩ ∧
        (∀ r ≤ T, ∀ c', H.runFrom u v r (initCfg u.length v.length H.start) = some c' →
          H.accept c'.q = false) := by
  intro H ops root cInit j
  have hroot : ops.step root = none := norm2D2TA_step_acc D u v
  induction j with
  | zero =>
      intro _ _
      refine ⟨0, ⟨root, .down⟩, rfl, rfl, fun r hr c' hrc => ?_⟩
      have hr0 : r = 0 := by omega
      subst hr0; cases hrc; rfl
  | succ j ih =>
      intro hj hno
      obtain ⟨T, st, hrun_j, hH_j, hnoacc_j⟩ := ih (by omega) fun i hi => hno i (by omega)
      obtain ⟨dt, cEnd, hdt, hnoacc_dt, hmatch⟩ :=
        dfs_macro_step_ne D u v st (hno j (Nat.lt_succ_self j) st hrun_j)
      obtain ⟨st', hrun_succ, _, _⟩ := sipserRunFrom_exact ops root hroot (j + 1) hj
      have hstep_eq : sipserStep ops st = some st' := by simpa [sipserRunFrom, hrun_j] using hrun_succ
      rw [hstep_eq] at hmatch; subst hmatch
      refine ⟨T + dt, st', hrun_succ, by rw [H.runFrom_add u v T dt, hH_j]; exact hdt, ?_⟩
      intro r hr c' hrc
      by_cases hle : r ≤ T
      · exact hnoacc_j r hle c' hrc
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ r by omega)
        rw [H.runFrom_add u v T d, hH_j] at hrc; exact hnoacc_dt d (by omega) c' hrc

/-- **Main Sipser-Halting Result for `2D2TA` (`halting2D2TA_spec`):**
1. If `D.Accepts u v`, then `halting2D2TA D` reaches `haltAcc` (halting and accepting);
2. If `¬ D.Accepts u v`, then `halting2D2TA D` reaches `(haltRej, 0, 0)` without ever accepting. -/
theorem halting2D2TA_spec {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) (u v : List α) :
    (D.Accepts u v →
      ∃ T c, (halting2D2TA D).runFrom u v T (initCfg u.length v.length (halting2D2TA D).start) = some c ∧
        c.q = .haltAcc ∧ (halting2D2TA D).stepCfg u v c = none) ∧
    (¬ D.Accepts u v →
      ∃ T, (halting2D2TA D).runFrom u v T (initCfg u.length v.length (halting2D2TA D).start) =
        some (initCfg u.length v.length .haltRej) ∧
        (halting2D2TA D).stepCfg u v (initCfg u.length v.length .haltRej) = none ∧
        ∀ t c, (halting2D2TA D).runFrom u v t (initCfg u.length v.length (halting2D2TA D).start) = some c →
          (halting2D2TA D).accept c.q = false) := by
  set H := halting2D2TA D
  set ops := localOps2D2TA (by omega : 0 < k + 4) (norm2D2TA D) u v
  set root := normAccCfg (k := k) u.length v.length
  set cInit := initCfg u.length v.length (norm2D2TA D).start
  have hroot : ops.step root = none := norm2D2TA_step_acc D u v
  have hpos : 1 ≤ (ReachTree ops.step root).card :=
    Finset.card_pos.mpr ⟨root, root_mem_reachTree ops.step root⟩
  constructor
  · intro hacc
    have hmem : cInit ∈ ReachTree ops.step root :=
      mem_reachTree_iff.mpr ((norm2D2TA_reaches_acc_iff D u v).mpr hacc)
    obtain ⟨j₀, hj₀, f₀, hrun₀⟩ := (sipserDFS_visits_exact ops root hroot cInit).mpr hmem
    have hex : ∃ j, j < 2 * (ReachTree ops.step root).card ∧
        ∃ f, sipserRunFrom ops ⟨root, .down⟩ j = some ⟨cInit, f⟩ := ⟨j₀, hj₀, f₀, hrun₀⟩
    classical
    let j := Nat.find hex
    obtain ⟨hj, f, hrun_j⟩ := Nat.find_spec hex
    have hno : ∀ i < j, ∀ st, sipserRunFrom ops ⟨root, .down⟩ i = some st → st.cfg ≠ cInit := by
      intro i hi st hrun_i heq
      rcases st with ⟨scfg, sfl⟩; dsimp only at heq; subst heq
      exact Nat.find_min hex hi ⟨by omega, sfl, hrun_i⟩
    obtain ⟨T, st, hrun_j', hH_j, _⟩ := halting2D2TA_sim_prefix D u v j hj hno
    rw [hrun_j, Option.some.injEq] at hrun_j'; subst hrun_j'
    have hmac := dfs_macro_step_init D u v f
    dsimp only at hmac
    exact ⟨T + 1, ⟨.haltAcc, cInit.i, cInit.j⟩,
      by rw [H.runFrom_add u v T 1, hH_j]; simp only [TwoWayTwoTapeDFA.runFrom, H, Option.bind_some, cInit, hmac],
      rfl, by rw [TwoWayTwoTapeDFA.stepCfg_eq_none_iff]; rfl⟩
  · intro hrej
    have hnotmem : cInit ∉ ReachTree ops.step root := fun hmem =>
      hrej ((norm2D2TA_reaches_acc_iff D u v).mp (mem_reachTree_iff.mp hmem))
    have hno : ∀ i < 2 * (ReachTree ops.step root).card, ∀ st,
        sipserRunFrom ops ⟨root, .down⟩ i = some st → st.cfg ≠ cInit := by
      intro i hi st hrun_i heq
      rcases st with ⟨scfg, sfl⟩; dsimp only at heq; subst heq
      exact hnotmem ((sipserDFS_visits_exact ops root hroot cInit).mp ⟨i, hi, sfl, hrun_i⟩)
    set lastIdx := 2 * (ReachTree ops.step root).card - 1
    have hlastLt : lastIdx < 2 * (ReachTree ops.step root).card := by dsimp [lastIdx]; omega
    obtain ⟨T, st, hrun_last, hH_last, hnoacc_last⟩ :=
      halting2D2TA_sim_prefix D u v lastIdx hlastLt fun i hi => hno i (by omega)
    have hlast_eq := (sipserRunFrom_none_at_2card ops root hroot).1
    rw [hlast_eq, Option.some.injEq] at hrun_last; subst hrun_last
    obtain ⟨dt, cEnd, hdt, hnoacc_dt, hmatch⟩ :=
      dfs_macro_step_ne D u v ⟨root, .up⟩ (hno lastIdx hlastLt ⟨root, .up⟩ hlast_eq)
    have hstep_none : sipserStep ops ⟨root, .up⟩ = none := by
      have h2 := (sipserRunFrom_none_at_2card ops root hroot).2
      rw [show 2 * (ReachTree ops.step root).card = lastIdx + 1 by omega, sipserRunFrom, hlast_eq] at h2
      exact h2
    rw [hstep_none] at hmatch; subst hmatch
    have hstepRej : H.stepCfg u v (initCfg u.length v.length .haltRej) = none := by
      rw [TwoWayTwoTapeDFA.stepCfg_eq_none_iff]; rfl
    have hreach : H.runFrom u v (T + dt) (initCfg u.length v.length H.start) =
        some (initCfg u.length v.length .haltRej) := by
      rw [H.runFrom_add u v T dt, hH_last]; exact hdt
    refine ⟨T + dt, hreach, hstepRej, fun t c hrt => ?_⟩
    by_cases hle : t ≤ T + dt
    · by_cases hleT : t ≤ T
      · exact hnoacc_last t hleT c hrt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
        rw [H.runFrom_add u v T d, hH_last] at hrt; exact hnoacc_dt d (by omega) c hrt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T + dt + 1 ≤ t by omega)
      rw [show T + dt + 1 + d = (T + dt) + (d + 1) by omega,
        H.runFrom_add u v (T + dt) (d + 1), hreach, Option.bind_some] at hrt
      simp [TwoWayTwoTapeDFA.runFrom, hstepRej] at hrt

/-- `halting2D2TA D` always halts on every input `(u, v)`. -/
theorem halting2D2TA_alwaysHalts {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) :
    (halting2D2TA D).AlwaysHalts := fun u v => by
  by_cases h : D.Accepts u v
  · obtain ⟨T, c, hr, _, hnone⟩ := (halting2D2TA_spec D u v).1 h; exact ⟨T, c, hr, hnone⟩
  · obtain ⟨T, hr, hnone, _⟩ := (halting2D2TA_spec D u v).2 h; exact ⟨T, initCfg u.length v.length .haltRej, hr, hnone⟩

/-- `halting2D2TA D` recognizes the exact same relation as `D`. -/
theorem halting2D2TA_accepts_iff {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) :
    (halting2D2TA D).Accepts u v ↔ D.Accepts u v := by
  constructor
  · rintro ⟨t, c, hr, hc⟩
    by_contra hrej
    obtain ⟨_, _, _, hnoacc⟩ := (halting2D2TA_spec D u v).2 hrej
    have hf := hnoacc t c hr
    rw [hc] at hf; cases hf
  · intro hacc
    obtain ⟨T, c, hr, hq, _⟩ := (halting2D2TA_spec D u v).1 hacc
    exact ⟨T, c, hr, by rw [hq]; rfl⟩

/-- Complementation of a `2D2TA` over `Fin k`: run `halting2D2TA D` and accept at `haltRej`. -/
def compl2D2TA {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α) :
    TwoWayTwoTapeDFA (HaltState (k + 4)) α where
  start := (halting2D2TA D).start
  accept := fun s => match s with | .haltRej => true | _ => false
  step := (halting2D2TA D).step
  boundary_safe := (halting2D2TA D).boundary_safe

/-- `compl2D2TA D` accepts `(u, v)` if and only if `¬ D.Accepts u v`. -/
theorem compl2D2TA_accepts_iff {k : ℕ} {α : Type} (D : TwoWayTwoTapeDFA (Fin k) α)
    (u v : List α) :
    (compl2D2TA D).Accepts u v ↔ ¬ D.Accepts u v := by
  have hrun_eq : ∀ t c, (compl2D2TA D).runFrom u v t c = (halting2D2TA D).runFrom u v t c := by
    intro t; induction t with
    | zero => intro c; rfl
    | succ t ih =>
        intro c; unfold TwoWayTwoTapeDFA.runFrom
        change ((halting2D2TA D).stepCfg u v c).bind _ = _
        cases (halting2D2TA D).stepCfg u v c with | none => rfl | some c₁ => exact ih c₁
  constructor
  · rintro ⟨t, c, hr, hacc⟩ hD
    rw [hrun_eq] at hr
    change (halting2D2TA D).runFrom u v t (initCfg u.length v.length (halting2D2TA D).start) = some c at hr
    have hq_rej : c.q = .haltRej := by cases hq : c.q <;> simp [compl2D2TA, hq] at hacc; rfl
    obtain ⟨T, cAcc, hT, hqAcc, hnoneAcc⟩ := (halting2D2TA_spec D u v).1 hD
    by_cases hle : t ≤ T
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [(halting2D2TA D).runFrom_add u v t d, hr, Option.bind_some] at hT
      cases d with
      | zero => cases hT; rw [hqAcc] at hq_rej; cases hq_rej
      | succ d =>
          have hnoneRej : (halting2D2TA D).stepCfg u v c = none := by
            rw [TwoWayTwoTapeDFA.stepCfg_eq_none_iff, hq_rej]; rfl
          simp [TwoWayTwoTapeDFA.runFrom, hnoneRej] at hT
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T + 1 ≤ t by omega)
      rw [show T + 1 + d = T + (d + 1) by omega,
        (halting2D2TA D).runFrom_add u v T (d + 1), hT, Option.bind_some] at hr
      simp [TwoWayTwoTapeDFA.runFrom, hnoneAcc] at hr
  · intro hrej
    obtain ⟨T, hT, _, _⟩ := (halting2D2TA_spec D u v).2 hrej
    exact ⟨T, initCfg u.length v.length .haltRej, by rw [hrun_eq]; exact hT, rfl⟩

/-- Union of two `2D2TA`s `D₁` (over `Fin k₁`) and `D₂` (over `Q₂`): run `halting2D2TA D₁`,
accept on `haltAcc`, and upon reaching `(haltRej, 0, 0)` transition directly to `(D₂.start, 0, 0)`. -/
def union2D2TA {k₁ : ℕ} {Q₂ α : Type}
    (D₁ : TwoWayTwoTapeDFA (Fin k₁) α) (D₂ : TwoWayTwoTapeDFA Q₂ α) :
    TwoWayTwoTapeDFA (HaltState (k₁ + 4) ⊕ Q₂) α where
  start := .inl (halting2D2TA D₁).start
  accept := fun s => match s with | .inl .haltAcc => true | .inr q₂ => D₂.accept q₂ | _ => false
  step := fun s a₁ a₂ => match s with
    | .inl .haltRej => some (.inr D₂.start, .Stay, .Stay)
    | .inl h => ((halting2D2TA D₁).step h a₁ a₂).map fun tr => (.inl tr.1, tr.2.1, tr.2.2)
    | .inr q₂ => (D₂.step q₂ a₁ a₂).map fun tr => (.inr tr.1, tr.2.1, tr.2.2)
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | inl hs =>
        cases hs with
        | haltRej => cases h; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
        | haltAcc => cases h
        | dfs _ _ =>
            simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            exact (halting2D2TA D₁).boundary_safe _ a₁ a₂ r e₁ e₂ hr
        | scanFrom _ _ =>
            simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            exact (halting2D2TA D₁).boundary_safe _ a₁ a₂ r e₁ e₂ hr
        | probeAt _ _ =>
            simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
            exact (halting2D2TA D₁).boundary_safe _ a₁ a₂ r e₁ e₂ hr
    | inr q₂ =>
        simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨r, e₁, e₂⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl, rfl⟩
        exact D₂.boundary_safe q₂ a₁ a₂ r e₁ e₂ hr

/-- `union2D2TA D₁ D₂` accepts `(u, v)` iff `D₁.Accepts u v ∨ D₂.Accepts u v`. -/
theorem union2D2TA_accepts_iff {k₁ : ℕ} {Q₂ α : Type}
    (D₁ : TwoWayTwoTapeDFA (Fin k₁) α) (D₂ : TwoWayTwoTapeDFA Q₂ α) (u v : List α) :
    (union2D2TA D₁ D₂).Accepts u v ↔ D₁.Accepts u v ∨ D₂.Accepts u v := by
  set U := union2D2TA D₁ D₂; set H := halting2D2TA D₁
  have hstep_inr : ∀ c : Cfg Q₂ u.length v.length,
      U.stepCfg u v ⟨.inr c.q, c.i, c.j⟩ = (D₂.stepCfg u v c).map fun c' => ⟨.inr c'.q, c'.i, c'.j⟩ := by
    intro c; unfold TwoWayTwoTapeDFA.stepCfg U union2D2TA
    cases hs : D₂.step c.q (tapeAt u c.i) (tapeAt v c.j) with
    | none => simp [hs]
    | some tr =>
        rcases tr with ⟨q', d₁, d₂⟩; simp only [hs, Option.map]
        cases Move3.stepPos u.length c.i d₁ <;> cases Move3.stepPos v.length c.j d₂ <;> rfl
  have hrun_inr : ∀ t (c : Cfg Q₂ u.length v.length),
      U.runFrom u v t ⟨.inr c.q, c.i, c.j⟩ = (D₂.runFrom u v t c).map fun c' => ⟨.inr c'.q, c'.i, c'.j⟩ := by
    intro t; induction t with
    | zero => intro c; rfl
    | succ t ih =>
        intro c; simp only [TwoWayTwoTapeDFA.runFrom, hstep_inr]
        cases D₂.stepCfg u v c with | none => rfl | some c₁ => exact ih c₁
  have hstep_inl : ∀ c : Cfg (HaltState (k₁ + 4)) u.length v.length, c.q ≠ .haltRej →
      U.stepCfg u v ⟨.inl c.q, c.i, c.j⟩ = (H.stepCfg u v c).map fun c' => ⟨.inl c'.q, c'.i, c'.j⟩ := by
    intro c hne; unfold TwoWayTwoTapeDFA.stepCfg U union2D2TA
    rcases c with ⟨cq, ci, cj⟩; dsimp only at hne ⊢
    cases cq with
    | haltRej => exact absurd rfl hne
    | haltAcc => simp [H, halting2D2TA]
    | dfs _ _ | scanFrom _ _ | probeAt _ _ =>
        cases hs : H.step _ (tapeAt u ci) (tapeAt v cj) with
        | none => simp [H, hs]
        | some tr =>
            rcases tr with ⟨q', d₁, d₂⟩; simp only [H] at hs; simp only [hs, Option.map]
            cases Move3.stepPos u.length ci d₁ <;> cases Move3.stepPos v.length cj d₂ <;> rfl
  have hrun_inl : ∀ t (c c' : Cfg (HaltState (k₁ + 4)) u.length v.length),
      H.runFrom u v t c = some c' →
      U.runFrom u v t ⟨.inl c.q, c.i, c.j⟩ = some ⟨.inl c'.q, c'.i, c'.j⟩ := by
    intro t; induction t with
    | zero => intro c c' h; cases h; rfl
    | succ t ih =>
        intro c c' h; simp only [TwoWayTwoTapeDFA.runFrom] at h ⊢
        cases hs : H.stepCfg u v c with
        | none => rw [hs] at h; cases h
        | some c₁ =>
            rw [hs, Option.bind_some] at h
            have hne : c.q ≠ .haltRej := fun hq => by
              have : H.stepCfg u v c = none := by rw [TwoWayTwoTapeDFA.stepCfg_eq_none_iff, hq]; rfl
              rw [this] at hs; cases hs
            rw [hstep_inl c hne, hs]; exact ih c₁ c' h
  have hstep_jump : U.stepCfg u v (initCfg u.length v.length (.inl .haltRej)) =
      some (initCfg u.length v.length (.inr D₂.start)) :=
    (U.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, rfl, rfl, rfl⟩
  constructor
  · intro hU
    by_cases h1 : D₁.Accepts u v
    · exact Or.inl h1
    · right
      obtain ⟨T, hT, _, hnoacc⟩ := (halting2D2TA_spec D₁ u v).2 h1
      have hU_T : U.runFrom u v T (initCfg u.length v.length U.start) =
          some (initCfg u.length v.length (.inl .haltRej)) := hrun_inl T _ _ hT
      obtain ⟨t, c, ht, hacc⟩ := hU
      by_cases hle : t ≤ T
      · have hex : ∃ cH, H.runFrom u v t (initCfg u.length v.length H.start) = some cH := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [H.runFrom_add u v t d] at hT
          cases hr : H.runFrom u v t (initCfg u.length v.length H.start) with
          | none => rw [hr] at hT; cases hT
          | some cH => exact ⟨cH, rfl⟩
        obtain ⟨cH, hcH⟩ := hex
        have hU_t : U.runFrom u v t (initCfg u.length v.length U.start) = some ⟨.inl cH.q, cH.i, cH.j⟩ :=
          hrun_inl t _ _ hcH
        rw [ht, Option.some.injEq] at hU_t
        have hna := hnoacc t cH hcH
        have : U.accept c.q = H.accept cH.q := by rw [hU_t]; cases cH.q <;> rfl
        rw [this, hna] at hacc; cases hacc
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T + 1 ≤ t by omega)
        rw [show T + 1 + d = T + (1 + d) by omega,
          U.runFrom_add u v T (1 + d), hU_T, Option.bind_some, U.runFrom_add u v 1 d] at ht
        simp only [TwoWayTwoTapeDFA.runFrom, hstep_jump, Option.bind_some] at ht
        have hrr := hrun_inr d (initCfg u.length v.length D₂.start)
        change U.runFrom u v d (initCfg u.length v.length (.inr D₂.start)) = _ at hrr
        rw [hrr, Option.map_eq_some_iff] at ht
        obtain ⟨c₂, hc₂, rfl⟩ := ht
        exact ⟨d, c₂, hc₂, hacc⟩
  · rintro (h1 | h2)
    · obtain ⟨T, c, hT, hq, _⟩ := (halting2D2TA_spec D₁ u v).1 h1
      exact ⟨T, ⟨.inl c.q, c.i, c.j⟩, hrun_inl T _ _ hT, by simp [U, union2D2TA, hq]⟩
    · by_cases h1 : D₁.Accepts u v
      · obtain ⟨T, c, hT, hq, _⟩ := (halting2D2TA_spec D₁ u v).1 h1
        exact ⟨T, ⟨.inl c.q, c.i, c.j⟩, hrun_inl T _ _ hT, by simp [U, union2D2TA, hq]⟩
      · obtain ⟨T, hT, _, _⟩ := (halting2D2TA_spec D₁ u v).2 h1
        obtain ⟨t₂, c₂, ht₂, hacc₂⟩ := h2
        have hU_T : U.runFrom u v T (initCfg u.length v.length U.start) =
            some (initCfg u.length v.length (.inl .haltRej)) := hrun_inl T _ _ hT
        refine ⟨T + 1 + t₂, ⟨.inr c₂.q, c₂.i, c₂.j⟩, ?_, hacc₂⟩
        rw [show T + 1 + t₂ = T + (1 + t₂) by omega,
          U.runFrom_add u v T (1 + t₂), hU_T, Option.bind_some, U.runFrom_add u v 1 t₂]
        simp only [TwoWayTwoTapeDFA.runFrom, hstep_jump, Option.bind_some]
        have hrr := hrun_inr t₂ (initCfg u.length v.length D₂.start)
        change U.runFrom u v t₂ (initCfg u.length v.length (.inr D₂.start)) = _ at hrr
        rw [hrr, ht₂]; rfl

/-- **`2D2TA` Halting Theorem (Sipser 1980 applied to `2D2TA`):**
Every `2D2TA`-recognizable relation is recognized by an always-halting `2D2TA`. -/
theorem in2D2TA_exists_alwaysHalts {α : Type} {R : List α → List α → Prop}
    (h : In2D2TA R) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (H : TwoWayTwoTapeDFA Q α),
      H.AlwaysHalts ∧ ∀ u v, H.Accepts u v ↔ R u v := by
  obtain ⟨Q, _, _, D, hD⟩ := h; obtain ⟨e⟩ := Fintype.truncEquivFin Q
  let Df := reindex2D2TA e D
  exact ⟨HaltState (Fintype.card Q + 4), inferInstance, inferInstance, halting2D2TA Df,
    halting2D2TA_alwaysHalts Df, fun u v => by rw [halting2D2TA_accepts_iff, reindex2D2TA_accepts_iff, hD]⟩

/-- `2D2TA` is closed under complementation (`Lemma 4` remark, CartonES17 p. 11). -/
theorem in2D2TA_compl {α : Type} {R : List α → List α → Prop}
    (h : In2D2TA R) : In2D2TA (fun u v => ¬ R u v) := by
  obtain ⟨Q, _, _, D, hD⟩ := h; obtain ⟨e⟩ := Fintype.truncEquivFin Q
  let Df := reindex2D2TA e D
  exact ⟨HaltState (Fintype.card Q + 4), inferInstance, inferInstance, compl2D2TA Df,
    fun u v => by rw [compl2D2TA_accepts_iff, reindex2D2TA_accepts_iff, hD]⟩

/-- `2D2TA` is closed under union (`Lemma 4`, CartonES17 pp. 10–11). -/
theorem in2D2TA_union {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2D2TA R₁) (h₂ : In2D2TA R₂) : In2D2TA (fun u v => R₁ u v ∨ R₂ u v) := by
  obtain ⟨Q₁, _, _, D₁, hD₁⟩ := h₁; obtain ⟨Q₂, _, _, D₂, hD₂⟩ := h₂
  obtain ⟨e₁⟩ := Fintype.truncEquivFin Q₁
  let Df₁ := reindex2D2TA e₁ D₁
  exact ⟨HaltState (Fintype.card Q₁ + 4) ⊕ Q₂, inferInstance, inferInstance, union2D2TA Df₁ D₂,
    fun u v => by rw [union2D2TA_accepts_iff, reindex2D2TA_accepts_iff, hD₁, hD₂]⟩

/-- `2D2TA` is closed under intersection (via De Morgan from complementation and union). -/
theorem in2D2TA_inter {α : Type} {R₁ R₂ : List α → List α → Prop}
    (h₁ : In2D2TA R₁) (h₂ : In2D2TA R₂) : In2D2TA (fun u v => R₁ u v ∧ R₂ u v) := by
  obtain ⟨Q, _, _, D, hD⟩ := in2D2TA_compl (in2D2TA_union (in2D2TA_compl h₁) (in2D2TA_compl h₂))
  refine ⟨Q, inferInstance, inferInstance, D, fun u v => ?_⟩
  rw [hD u v]; by_cases ha : R₁ u v <;> by_cases hb : R₂ u v <;> simp [ha, hb]

/-- **Bundled `Lemma 4` (CartonES17, Section 5.1):**
`2D2TA` admits always-halting machines and forms a Boolean algebra (closed under complementation,
union, and intersection), while `2N2TA` and `2A2TA` are closed under union and intersection. -/
theorem lemma4_closure_properties {α : Type} :
    (∀ R : List α → List α → Prop, In2D2TA R →
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (H : TwoWayTwoTapeDFA Q α),
        H.AlwaysHalts ∧ ∀ u v, H.Accepts u v ↔ R u v) ∧
    (∀ R : List α → List α → Prop, In2D2TA R → In2D2TA (fun u v => ¬ R u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2D2TA R₁ → In2D2TA R₂ →
      In2D2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2D2TA R₁ → In2D2TA R₂ →
      In2D2TA (fun u v => R₁ u v ∧ R₂ u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2N2TA R₁ → In2N2TA R₂ →
      In2N2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2N2TA R₁ → In2N2TA R₂ →
      In2N2TA (fun u v => R₁ u v ∧ R₂ u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2A2TA R₁ → In2A2TA R₂ →
      In2A2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
    (∀ R₁ R₂ : List α → List α → Prop, In2A2TA R₁ → In2A2TA R₂ →
      In2A2TA (fun u v => R₁ u v ∧ R₂ u v)) :=
  ⟨fun _ => in2D2TA_exists_alwaysHalts, fun _ => in2D2TA_compl, fun _ _ => in2D2TA_union,
   fun _ _ => in2D2TA_inter, fun _ _ => in2N2TA_union, fun _ _ => in2N2TA_inter,
   fun _ _ => in2A2TA_union, fun _ _ => in2A2TA_inter⟩

end PNP.CartonES17TwoWayTwoTapeCore
