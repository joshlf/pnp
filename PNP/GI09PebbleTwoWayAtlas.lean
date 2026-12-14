/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GI09PebbleTwoWayCore
import PNP.GI09PebbleUnaryLowerBound
import PNP.GI09PebbleLinearTransTheorem

/-!
# Geffert–Ištoňová (2009) Pebble Two-Way Automata Atlas

Unified theorem package and kernel-checked executable witnesses for Viliam Geffert and
Ľubomíra Ištoňová, *"Translation from Classical Two-Way Automata to Pebble Two-Way Automata"*,
*EPTCS* 3:131–140 (2009), `doi:10.4204/EPTCS.3.12`:

1. **Unified Paper Package (`Section 1`):**
   `GI09PebbleTwoWayPackage` and `gi09_pebble_two_way_atlas` assemble all six numbered results of
   the paper (Theorems 1–5 and Corollary 6), the inline `(4n - 2)`-state halting `2DFA`
   complementation theorem via backward configuration-tree DFS, the elementary `ℕ`-only Chebyshev
   and primorial bounds (purely in natural-number arithmetic, without real numbers, rationals, or
   measure theory), and the embedding of Rabin–Scott (1959) two-way and one-way automata into
   `Classical2FA`.
2. **Kernel-Checked Executable Witnesses (`Section 2`):**
   - Segment encoding `P(w)` boundary and stopper-glyph witnesses (`P(ε) = [stopR, stopL]`,
     `|P(ab)| = 14`, bijection `decodeCell ∘ encodeCell = id`).
   - Concrete `7`-state (`m = 2, p₀ = 2, p₁ = 3, M = 6`) deterministic `pebble-2DFA` verified by
     `decide` to accept `1^ℓ` for `ℓ < 6` (including `ε` and direct `+1•` advance on odd-indexed
     prime mismatch at `ℓ = 2`) and reject `1^6, 1^7`.
   - Concrete `3`-state `Det2DFA` exhibiting both an infinite spatial ping-pong loop (on `[]`) and
     an infinite stationary `d = 0` cycle (on `[false]`) while accepting `[true]`, verified by
     `decide` to be halted and complemented cleanly by `compl2DFA` (`10 = 4 · 3 - 2` states),
     alongside refutation of naive `F`-flipping.
-/

set_option autoImplicit false

namespace PNP.GI09PebbleTwoWayAtlas

open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.GI09PebbleTwoWayCore
open PNP.GI09PebbleUnaryLowerBound
open PNP.GI09PebbleLinearTransTheorem

/-! ## Section 1: Unified Theorem Package for Geffert–Ištoňová (2009) -/

/-- Unified statement package bundling Theorems 1–5, Corollary 6, the inline `(4n - 2)`-state
halting `2DFA` complementation theorem, the elementary `ℕ`-only prime bounds, and the
Rabin–Scott (1959) public-anchor bridge. -/
structure GI09PebbleTwoWayPackage : Prop where
  -- Theorem 1: exponential unary separation between `pebble-2DFA` and classical `2NFA`.
  theorem1 :
    ∀ (m : ℕ) (hm : 1 ≤ m),
      (unaryPebbleAut m hm).IsDet ∧
      (∀ w, (unaryPebbleAut m hm).Accepts w ↔ unaryLang m w) ∧
      Fintype.card (UnaryState m) = 2 + primeSum m ∧
      Fintype.card (UnaryState m) ≤ 2 + 2 * m * m * (Nat.log 2 (m + 2) + 4) ∧
      (∀ (Q : Type) [Fintype Q] (A : Classical2FA Q Unit),
        (∀ w, A.Accepts w ↔ unaryLang m w) →
          primorial m - 1 ≤ Fintype.card Q ∧ m.factorial ≤ Fintype.card Q) ∧
      (2 ≤ m → 2 ^ ((m / 2) * Nat.log 2 (m / 2)) ≤ primorial m - 1)
  -- Clarification of the paper's primorial-product vs sixth-prime subscript slip.
  primorial_subscript_witness :
    nthPrime 0 * nthPrime 1 * nthPrime 2 = 30 ∧ nthPrime 5 = 13
  -- Theorem 2: `3m`-state linear translation `pebble-2FA → 2FA` over `P(w)`.
  theorem2 :
    ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
      Fintype.card (Trans2State Q) = 3 * Fintype.card Q ∧
      (M.IsDet → (pebbleToClassical M).IsDet) ∧
      ∀ w, (pebbleToClassical M).Accepts (segEncodeP w) ↔ M.Accepts w
  -- Theorem 3: `5n`-state linear translation `2FA → pebble-2FA` over `P(w)`.
  theorem3 :
    ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] (N : Classical2FA Q (SegSym α)),
      Fintype.card (Trans3State Q) = 5 * Fintype.card Q ∧
      (N.IsDet → (classicalToPebble N).IsDet) ∧
      ∀ w, (classicalToPebble N).Accepts w ↔ N.Accepts (segEncodeP w)
  -- Theorem 4: Sakoda–Sipser upward determinization collapse (`f n ↦ 5 f(3m)`).
  theorem4 :
    ∀ (f : ℕ → ℕ),
      (∀ (β : Type) (n : ℕ) (A : Classical2FA (Fin n) β),
        ∃ (k : ℕ) (B : Classical2FA (Fin k) β),
          k ≤ f n ∧ B.IsDet ∧ ∀ v, B.Accepts v ↔ A.Accepts v) →
      ∀ (α Q : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
        ∃ (k : ℕ) (M' : Pebble2FA (Fin k) α),
          k ≤ 5 * f (3 * Fintype.card Q) ∧ M'.IsDet ∧ ∀ w, M'.Accepts w ↔ M.Accepts w
  -- Theorem 4 polynomial-degree preservation (`c n^d ↦ (5 c 3^d) m^d`).
  theorem4_poly_degree :
    ∀ (f : ℕ → ℕ) (c d m : ℕ),
      (∀ n, f n ≤ c * n ^ d) → 5 * f (3 * m) ≤ (5 * c * 3 ^ d) * m ^ d
  -- Theorem 5: upward nondeterministic complementation collapse (`f n ↦ 5 f(3m)`).
  theorem5 :
    ∀ (f : ℕ → ℕ),
      (∀ (β : Type) (n : ℕ) (A : Classical2FA (Fin n) β),
        ∃ (k : ℕ) (B : Classical2FA (Fin k) β),
          k ≤ f n ∧ ∀ v, B.Accepts v ↔ ¬ A.Accepts v) →
      ∀ (α Q : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
        ∃ (k : ℕ) (M' : Pebble2FA (Fin k) α),
          k ≤ 5 * f (3 * Fintype.card Q) ∧ ∀ w, M'.Accepts w ↔ ¬ M.Accepts w
  -- Inline halting `2DFA` complementation (`≤ max 1 (4n - 2) ≤ 4n` states, independent of `|α|`).
  classical_2dfa_complement :
    ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] (A : Classical2FA Q α),
      A.IsDet →
      ∃ (k : ℕ) (A_compl : Classical2FA (Fin k) α),
        k ≤ max 1 (4 * Fintype.card Q - 2) ∧
        k ≤ 4 * Fintype.card Q ∧
        A_compl.IsDet ∧
        (∀ w, A_compl.Halts w) ∧
        (∀ w, A_compl.Accepts w ↔ ¬ A.Accepts w)
  -- Corollary 6: `≤ 60m`-state alphabet-independent `pebble-2DFA` complementation.
  corollary6 :
    ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
      M.IsDet →
      ∃ (k : ℕ) (M_compl : Pebble2FA (Fin k) α),
        k ≤ 60 * Fintype.card Q ∧
        M_compl.IsDet ∧
        ∀ w, M_compl.Accepts w ↔ ¬ M.Accepts w
  -- Rabin–Scott (1959) bridge: every `TwoWayDFA` and `RecognizedBy1DFA` language embeds into
  -- deterministic `Classical2FA`.
  rs59_bridge :
    (∀ (Q α : Type) [DecidableEq Q] (M : TwoWayDFA Q α) (w : List α),
      (rs59ToClassical2FA M).Accepts w ↔ M.accepts w) ∧
    (∀ (α : Type) (L : List α → Prop), RecognizedBy1DFA L →
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : Classical2FA Q α),
        A.IsDet ∧ ∀ w, A.Accepts w ↔ L w)

/-- Master atlas theorem assembling the complete Geffert–Ištoňová (2009) formalization. -/
theorem gi09_pebble_two_way_atlas : GI09PebbleTwoWayPackage where
  theorem1 := theorem1_exponential_unary_separation
  primorial_subscript_witness := gi09_e1_subscript_erratum_witness
  theorem2 := fun _ _ _ _ M => theorem2_pebble_to_classical M
  theorem3 := fun _ _ _ _ N => theorem3_classical_to_pebble N
  theorem4 := theorem4_sakoda_sipser_upward_collapse
  theorem4_poly_degree := fun _ _ _ _ hf => theorem4_poly_degree_preserved hf
  theorem5 := theorem5_complementation_upward_collapse
  classical_2dfa_complement := fun _ _ _ _ A hDet => classical2DFA_complement_4n A hDet
  corollary6 := fun _ _ _ _ M hDet => corollary6_pebble_2dfa_complement_60m M hDet
  rs59_bridge := ⟨fun _ _ _ M w => rs59ToClassical2FA_accepts M w,
    fun _ _ hL => recognizedBy1DFA_to_classical2FA hL⟩

/-! ## Section 2: Kernel-Checked Executable Witnesses -/

/-- Executable witnesses for `segEncodeP`: `P(ε) = [stopR, stopL]`, `|P([true, false])| = 14`,
exact layout of `P([true, false])`, and distinct left/right stopper glyphs. -/
theorem segEncodeP_boundary_and_stopper_witness :
    segEncodeP ([] : List Bool) = [.stopR, .stopL] ∧
    (segEncodeP [true, false]).length = 14 ∧
    segEncodeP [true, false] =
      [.plain true, .plain false, .stopR, .stopL,
       .boxed true, .plain false, .stopR, .stopL,
       .plain true, .boxed false, .stopR, .stopL,
       .plain true, .plain false] ∧
    encodeCell (.leftEnd : TapeSym Bool) false = .sym .stopL ∧
    encodeCell (.rightEnd : TapeSym Bool) false = .sym .stopR ∧
    encodeCell (.leftEnd : TapeSym Bool) false ≠ encodeCell (.rightEnd : TapeSym Bool) false ∧
    decodeCell (encodeCell (.sym true) true) = (.sym true, true) ∧
    decodeCell (encodeCell (.sym false) false) = (.sym false, false) := by
  decide

/-- Concrete computable `7`-state (`2 + p₀ + p₁ = 2 + 2 + 3 = 7`) state space for the `m = 2`
Theorem 1 `pebble-2DFA` recognizing `{1^ℓ : ℓ < 6}`. -/
inductive UnaryM2State where
  -- Initial / pebble-search state `q_I`.
  | init
  -- Accepting sink state `q_F`.
  | acc
  -- Remainder state for prime `p₀ = 2` (`0`-indexed even prime, right-to-left sweep).
  | r0 (r : Fin 2)
  -- Remainder state for prime `p₁ = 3` (`0`-indexed odd prime, left-to-right sweep).
  | r1 (r : Fin 3)
  deriving DecidableEq, Repr

/-- Computable transition table for the `m = 2` (`M = 6`) Theorem 1 `pebble-2DFA`, instantiating
`unaryPebbleStep 2` with explicit `w = ε` acceptance and direct `+1•` advance on odd-indexed
prime (`p₁ = 3`) mismatch. -/
def unaryM2Step : UnaryM2State → TapeSym Unit → Bool → Option (UnaryM2State × PebbleMove)
  | .init, .leftEnd, true => some (.r0 ⟨0, by omega⟩, .rightPeb)
  | .init, .leftEnd, false => some (.init, .right)
  | .init, .sym (), false => some (.init, .right)
  | .init, .sym (), true => some (.r0 ⟨0, by omega⟩, .rightPeb)
  | .init, .rightEnd, _ => none
  | .acc, _, _ => none
  | .r0 r, .rightEnd, true => if r.val = 0 then some (.acc, .stay) else none
  | .r0 _, .rightEnd, false => none
  | .r0 r, .sym (), _ => some (.r0 ⟨(r.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, .left)
  | .r0 r, .leftEnd, false =>
      if r.val ≠ 0 then some (.init, .right)
      else some (.r1 ⟨1, by omega⟩, .right)
  | .r0 _, .leftEnd, true => none
  | .r1 r, .sym (), false => some (.r1 ⟨(r.val + 1) % 3, Nat.mod_lt _ (by omega)⟩, .right)
  | .r1 r, .sym (), true =>
      if r.val ≠ 0 then some (.r0 ⟨0, by omega⟩, .rightPeb)
      else none
  | .r1 _, .leftEnd, _ => none
  | .r1 _, .rightEnd, _ => none

/-- Accepting predicate for `UnaryM2State`. -/
def unaryM2Accept : UnaryM2State → Bool
  | .acc => true
  | _ => false

/-- Kernel-checked `decide` witness verifying the `7`-state `m = 2` (`M = 6`) `pebble-2DFA`
accepts `1^0, 1^1, 1^2, 1^3, 1^4, 1^5`, rejects `1^6, 1^7`, and executes a direct `+1•` pebble
advance when the odd-indexed prime `p₁ = 3` finds a nonzero remainder at `x = 2`. -/
theorem unaryM2_pebble_decide_witness :
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), (), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), (), (), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), (), (), (), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some true ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), (), (), (), (), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some false ∧
    Pebble2FA.detRunOutcome unaryM2Accept unaryM2Step [(), (), (), (), (), (), ()] 200
      (.init, ⟨0, by omega⟩, ⟨0, by omega⟩) = some false ∧
    unaryM2Step (.r1 ⟨2, by omega⟩) (.sym ()) true = some (.r0 ⟨0, by omega⟩, .rightPeb) := by
  decide

/-- Executable bounded trace outcome (`some true` = accepted, `some false` = halted rejecting,
`none` = non-halting within `fuel` steps) for a deterministic partial `2DFA`. -/
def det2DFARunOutcome {Q α : Type} (accept : Q → Bool)
    (step : Q → TapeSym α → Option (Q × MoveDir)) (w : List α) :
    ℕ → Q × Fin (w.length + 2) → Option Bool
  | 0, c => if accept c.1 then some true else none
  | fuel + 1, c =>
      if accept c.1 then some true
      else match Classical2FA.detCfgStep step w c with
      | none => some false
      | some c' => det2DFARunOutcome accept step w fuel c'

/-- Concrete `3`-state `Det2DFA 3 Bool` combining:
1. an infinite spatial ping-pong loop between `⊢` and `⊣` on `w = []`,
2. an infinite stationary (`d = 0`) cycle `0 ↔ 1` on `w = [false]`, and
3. acceptance in state `2` on `w = [true]`. -/
def loopStay2DFA : Det2DFA 3 Bool where
  start := ⟨0, by omega⟩
  accept q := decide (q.val = 2)
  step q s :=
    match q.val, s with
    | 0, .leftEnd => some (⟨0, by omega⟩, .right)
    | 0, .rightEnd => some (⟨0, by omega⟩, .left)
    | 0, .sym false => some (⟨1, by omega⟩, .stay)
    | 1, .sym false => some (⟨0, by omega⟩, .stay)
    | 0, .sym true => some (⟨2, by omega⟩, .stay)
    | _, _ => none
  validLeft q q' := by
    rcases q with ⟨v, hv⟩
    match v with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  validRight q q' := by
    rcases q with ⟨v, hv⟩
    match v with
    | 0 => simp
    | 1 => simp
    | 2 => simp

/-- Reduced non-accepting subsystem (`n₀ = 2`) for `loopStay2DFA`. -/
def loopStaySub : NonAccSub 3 Bool loopStay2DFA :=
  buildNonAccSub loopStay2DFA rfl ⟨⟨2, by omega⟩, rfl⟩

/-- Accepting predicate for `compl2DFA loopStaySub`. -/
def loopStayComplAccept : ComplState loopStaySub.n₀ → Bool
  | .acc => true
  | _ => false

/-- Kernel-checked `decide` witness proving:
1. `loopStaySub.n₀ = 2` (so `compl2DFA loopStaySub` has `4 · 2 + 2 = 10 = 4 · 3 - 2` states);
2. `loopStay2DFA` loops (`none` at fuel `40`) on both `[]` (spatial ping-pong) and `[false]`
   (stationary `d = 0` cycle), while accepting `[true]`;
3. `compl2DFA loopStaySub` halts accepting (`some true`) on both `[]` and `[false]`, and halts
   rejecting (`some false`) on `[true]`;
4. naive `F`-flipping fails: flipping all states accepts `[true]` immediately (since `start`
   becomes accepting), and flipping only non-start states still loops (`none`) on `[]`. -/
theorem compl2DFA_loop_stay_and_naive_flip_witness :
    loopStaySub.n₀ = 2 ∧
    det2DFARunOutcome loopStay2DFA.accept loopStay2DFA.step [] 40
      (loopStay2DFA.start, ⟨0, by omega⟩) = none ∧
    det2DFARunOutcome loopStay2DFA.accept loopStay2DFA.step [false] 40
      (loopStay2DFA.start, ⟨0, by omega⟩) = none ∧
    det2DFARunOutcome loopStay2DFA.accept loopStay2DFA.step [true] 10
      (loopStay2DFA.start, ⟨0, by omega⟩) = some true ∧
    det2DFARunOutcome loopStayComplAccept (complStep loopStaySub) [] 200
      (.scan, ⟨0, by omega⟩) = some true ∧
    det2DFARunOutcome loopStayComplAccept (complStep loopStaySub) [false] 200
      (.scan, ⟨0, by omega⟩) = some true ∧
    det2DFARunOutcome loopStayComplAccept (complStep loopStaySub) [true] 200
      (.scan, ⟨0, by omega⟩) = some false ∧
    det2DFARunOutcome (fun q => !loopStay2DFA.accept q) loopStay2DFA.step [true] 10
      (loopStay2DFA.start, ⟨0, by omega⟩) = some true ∧
    det2DFARunOutcome (fun q => decide (q.val = 1)) loopStay2DFA.step [] 40
      (loopStay2DFA.start, ⟨0, by omega⟩) = none := by
  decide

/-- Machine-checked link between the executable `loopStaySub` witness and the general halting
complementation theorem `compl2DFA_correct`. -/
theorem loopStay2DFA_compl_correct (w : List Bool) :
    (compl2DFA loopStaySub).Halts w ∧
    ((compl2DFA loopStaySub).Accepts w ↔ ¬ loopStay2DFA.toClassical2FA.Accepts w) :=
  compl2DFA_correct loopStaySub w

end PNP.GI09PebbleTwoWayAtlas
