import PNP.PrimitiveProofPredicate
import PNP.HeytingKleeneSlash

/-!
# Unextractable `k`-Induction Depth vs. Constructive Weakest-Precondition Invariants

This module exhibits a sharp proof-theoretic phase transition between two
standard verification artifacts for a single primitive-recursive 3-mode state
machine `M_inv`:

1. **Concrete transition system `M_inv` (§1):** States have a mode
   (`safeIdle`, `counting`, `crash`), a parameter `d`, and a counter `c`.
   Initial states start in `safeIdle` with `c = 0` and remain in `safeIdle`
   forever, so the system is unconditionally safe. Unreachable `counting` states
   whose `d` is the least `Peano` proof code of `⊥` count up from `c = 1` to
   `d + 1` and then transition to `crash` for one step before resetting to
   `safeIdle`. Thus `M_inv` is 1-inductive iff `Peano` is consistent, and
   `(d₀ + 2)`-inductive if `d₀` is the least contradiction proof.
2. **Internal `𝗜𝚺₁` / `Peano` representation (§2–§3):** Encodes `M_inv` and its
   closed-form `k`-step transition graph `iterStepDef` as `𝚺ᴬ₁` relations and
   proves standard-model correspondence on `Nat`.
3. **`Π₁⁰` conservation for reachable safety and Cook's weakest-precondition
   invariant (§4):** Both reachable safety (`mInvSafe`) and the 1-inductive
   weakest-precondition invariant `mode = safeIdle` (`wpInvDef`) are provable
   unconditionally in `𝗜𝚺₁`, `Peano`, `Heyting`, and `OpenHeyting`
   (`mInv_unconditional_safety`, `mInv_wpInv_conservation`).
4. **`Σ₂⁰` unextractability of `k`-induction depth (§5):** Classical `𝗜𝚺₁` and
   `Peano` unconditionally prove `∃¹ kInductiveDef` (via a case split on
   consistency: `k = 1` if consistent, `k = d₀ + 2` if `d₀` is the least proof
   of `⊥`), yet under `Consistent Peano` no standard `k : Nat` can be certified
   in `Peano`, and `Heyting` / `OpenHeyting` cannot prove
   `∃¹ intuitionisticReading kInductiveDef` or its double-negation stability
   (`mInv_no_certified_k_induction_depth`, `mInv_heyting_k_induction_unextractable`,
   `mInv_invariant_phase_transition`).

**Scope boundary.** The machine `M_inv` is a synthetic primitive-recursive
transition system designed to isolate the difference between `Π₁⁰` inductive
invariants and `Σ₂⁰` `k`-induction depth extraction.
-/

namespace PNP.UnextractableInvariants

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ComputablePeanoProof PNP.PrimitiveProofPredicate PNP.ArithmeticCoding
open PNP.BoundedTranslation PNP.StandardRoot PNP.HeytingKleeneSlash
open PNP.ReadingTranslation PNP.OpenInduction PNP.LJPropositional

/-! ### 1. External Transition System `M_inv` (`Nat` Semantics & `Primrec`) -/

/-- Control modes of the 3-mode transition system `M_inv`: reachable `safeIdle`,
unreachable `counting` gadget, and bad state `crash`. -/
inductive InvMode | safeIdle | counting | crash deriving DecidableEq
/-- State of `M_inv`: current `mode`, proof-code parameter `d`, and countdown
counter `c`. -/
structure InvState where
  mode : InvMode
  d : Nat
  c : Nat
  deriving DecidableEq

/-- Initial-state predicate: starts in `safeIdle` with counter `c = 0`. -/
def invInit (s : InvState) : Prop := s.mode = .safeIdle ∧ s.c = 0
/-- Bad-state predicate: `true` iff the machine is in mode `crash`. -/
def invBad (s : InvState) : Bool := decide (s.mode = .crash)
/-- Single-step transition function parameterized by a trigger predicate
`leastHit`: `safeIdle` stays `safeIdle`, `crash` resets to `safeIdle`, and
`counting` advances `c` up to `d + 1` (then enters `crash`) when `leastHit d`
holds and `1 ≤ c ≤ d + 1`. -/
def invStep (leastHit : Nat → Bool) (s : InvState) : InvState := match s.mode with
  | .safeIdle => ⟨.safeIdle, s.d, 0⟩
  | .crash => ⟨.safeIdle, 0, 0⟩
  | .counting => if leastHit s.d && decide (1 ≤ s.c ∧ s.c ≤ s.d + 1) then
      if s.c = s.d + 1 then ⟨.crash, s.d, 0⟩ else ⟨.counting, s.d, s.c + 1⟩ else ⟨.safeIdle, 0, 0⟩
/-- `k`-fold iteration of `invStep leastHit`. -/
def iterStep (leastHit : Nat → Bool) : Nat → InvState → InvState
  | 0, s => s | k + 1, s => invStep leastHit (iterStep leastHit k s)
/-- Closed-form `O(1)` formula for `iterStep leastHit k s`, avoiding unbounded
recursion when arithmetized in `𝗜𝚺₁`. -/
def iterStepClosed (leastHit : Nat → Bool) (k : Nat) (s : InvState) : InvState :=
  if k = 0 then s else match s.mode with
  | .safeIdle => ⟨.safeIdle, s.d, 0⟩
  | .crash => ⟨.safeIdle, 0, 0⟩
  | .counting => if leastHit s.d && decide (1 ≤ s.c ∧ s.c ≤ s.d + 1) then
      if s.c + k ≤ s.d + 1 then ⟨.counting, s.d, s.c + k⟩
      else if s.c + k = s.d + 2 then ⟨.crash, s.d, 0⟩ else ⟨.safeIdle, 0, 0⟩ else ⟨.safeIdle, 0, 0⟩
/-- Standard `k`-induction property for `M_inv`: every initial state avoids
`invBad` for steps `0..k-1`, and any state avoiding `invBad` for steps `0..k-1`
also avoids `invBad` at step `k`. -/
def kInductive (leastHit : Nat → Bool) (k : Nat) : Prop :=
  (∀ s, invInit s → ∀ j < k, invBad (iterStep leastHit j s) = false) ∧
  (∀ s, (∀ j < k, invBad (iterStep leastHit j s) = false) → invBad (iterStep leastHit k s) = false)

/-- Choice-free `Primrec` least `Peano` contradiction-proof trigger (`13 = ⌜⊥⌝`). -/
def concreteLeastHit (d : Nat) : Bool := leastProofBool d
/-- Encode `InvMode` into `{0, 1, 2}`. -/
def encodeMode : InvMode → Nat | .safeIdle => 0 | .counting => 1 | .crash => 2
/-- Decode a natural number into `InvMode` (defaulting to `safeIdle`). -/
def decodeMode : Nat → InvMode | 1 => .counting | 2 => .crash | _ => .safeIdle
/-- Encode an `InvState` as the nested Cantor pair `Nat.pair mode (Nat.pair d c)`. -/
def encodeState (s : InvState) : Nat := Nat.pair (encodeMode s.mode) (Nat.pair s.d s.c)
/-- Decode a natural number back into `InvState`. -/
def decodeState (n : Nat) : InvState := ⟨decodeMode n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2⟩
/-- Numeric transition function on encoded `InvState`s. -/
def invStepNat (leastHit : Nat → Bool) (n : Nat) : Nat := encodeState (invStep leastHit (decodeState n))

/-- `concreteLeastHit` is primitive recursive. -/
theorem concreteLeastHit_primrec : Primrec concreteLeastHit := leastProofBool_primrec
/-- Left inverse law `decodeState (encodeState s) = s`. -/
theorem decodeState_encodeState (s : InvState) : decodeState (encodeState s) = s := by
  cases s with | mk m d c => cases m <;> simp [encodeState, decodeState, encodeMode, decodeMode]

private lemma nat_pair_0_0 : Nat.pair 0 0 = 0 := rfl
private lemma decodeMode_other {m : Nat} (h1 : m ≠ 1) (h2 : m ≠ 2) : decodeMode m = .safeIdle := by
  rcases m with _ | _ | _ | m <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- `invStepNat leastHit` is primitive recursive whenever `leastHit` is. -/
theorem invStepNat_primrec {leastHit : Nat → Bool} (hl : Primrec leastHit) : Primrec (invStepNat leastHit) := by
  have hpm := Primrec.fst.comp Primrec.unpair; have hpr := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hpd := Primrec.fst.comp hpr; have hpc := Primrec.snd.comp hpr; have hd1 := Primrec.succ.comp hpd
  have mk (m : Nat) {fc : Nat → Nat} (hc : Primrec fc) := Primrec₂.natPair.comp (Primrec.const m) (Primrec₂.natPair.comp hpd hc)
  have hgood := (Primrec.eq.comp (hl.comp hpd) (Primrec.const true)).and
    ((Primrec.nat_le.comp (Primrec.const 1) hpc).and (Primrec.nat_le.comp hpc hd1))
  refine (Primrec.ite (Primrec.eq.comp hpm (Primrec.const 1))
    (Primrec.ite hgood (Primrec.ite (Primrec.eq.comp hpc hd1) (mk 2 (Primrec.const 0)) (mk 1 (Primrec.succ.comp hpc))) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp hpm (Primrec.const 2)) (Primrec.const 0) (mk 0 (Primrec.const 0)))).of_eq fun n => ?_
  dsimp only [invStepNat, decodeState, invStep]
  by_cases hm1 : n.unpair.1 = 1
  · simp only [hm1, ↓reduceIte, decodeMode]
    by_cases hg : leastHit n.unpair.2.unpair.1 = true ∧ 1 ≤ n.unpair.2.unpair.2 ∧ n.unpair.2.unpair.2 ≤ n.unpair.2.unpair.1 + 1
    · by_cases he : n.unpair.2.unpair.2 = n.unpair.2.unpair.1 + 1 <;> simp [hg.1, hg.2.1, hg.2.2, he, encodeState, encodeMode]
    · simp [hg, encodeState, encodeMode, nat_pair_0_0]
  · by_cases hm2 : n.unpair.1 = 2
    · simp [hm2, decodeMode, encodeState, encodeMode, nat_pair_0_0]
    · simp [hm1, hm2, decodeMode_other hm1 hm2, encodeState, encodeMode]

/-- The concrete transition function `invStepNat concreteLeastHit` is primitive recursive. -/
theorem invStep_primrec : Primrec (invStepNat concreteLeastHit) := invStepNat_primrec concreteLeastHit_primrec

/-- Step recurrence for the closed-form trajectory `iterStepClosed`. -/
theorem iterStepClosed_succ (leastHit : Nat → Bool) (k : Nat) (s : InvState) :
    iterStepClosed leastHit (k + 1) s = invStep leastHit (iterStepClosed leastHit k s) := by
  cases hm : s.mode with
  | safeIdle | crash => cases k <;> simp [iterStepClosed, invStep, hm]
  | counting =>
      by_cases hg : leastHit s.d = true ∧ 1 ≤ s.c ∧ s.c ≤ s.d + 1
      · obtain ⟨hld, hc1, hc2⟩ := hg
        have hrepr : ∀ t, iterStepClosed leastHit t s =
            if s.c + t ≤ s.d + 1 then ⟨.counting, s.d, s.c + t⟩
            else if s.c + t = s.d + 2 then ⟨.crash, s.d, 0⟩ else ⟨.safeIdle, 0, 0⟩ := fun t => by
          cases t with
          | zero => cases s; simp at hm; subst hm; simp [iterStepClosed, hc2]
          | succ t => simp [iterStepClosed, hm, hld, hc1, hc2]
        rw [hrepr (k + 1), hrepr k]
        by_cases h1 : s.c + k ≤ s.d + 1
        · by_cases heq : s.c + k = s.d + 1
          · simp [invStep, hld, heq, show s.c + (k + 1) = s.d + 2 by omega]
          · simp [h1, invStep, hld, heq, show s.c + (k + 1) ≤ s.d + 1 by omega, show 1 ≤ s.c + k by omega, Nat.add_assoc]
        · by_cases h2 : s.c + k = s.d + 2 <;>
            simp [h1, h2, show ¬(s.c + (k + 1) ≤ s.d + 1) by omega, show s.c + (k + 1) ≠ s.d + 2 by omega, invStep]
      · cases k <;> simp [iterStepClosed, invStep, hm, hg]

/-- Equivalence between iterated stepping `iterStep` and closed form `iterStepClosed`. -/
theorem iterStep_eq_closed (leastHit : Nat → Bool) (k : Nat) (s : InvState) :
    iterStep leastHit k s = iterStepClosed leastHit k s := by
  induction k with | zero => rfl | succ k ih => rw [iterStep, ih, iterStepClosed_succ]

/-- Exact characterization of when `iterStep leastHit k s` lands in `crash`. -/
theorem invBad_iterStep_iff (leastHit : Nat → Bool) (k : Nat) (s : InvState) :
    invBad (iterStep leastHit k s) = true ↔
      (k = 0 ∧ s.mode = .crash) ∨
      (0 < k ∧ s.mode = .counting ∧ leastHit s.d = true ∧ 1 ≤ s.c ∧ s.c ≤ s.d + 1 ∧ s.c + k = s.d + 2) := by
  rw [iterStep_eq_closed]; cases k with
  | zero => simp [iterStepClosed, invBad]
  | succ k => cases hm : s.mode with
      | safeIdle | crash => simp [iterStepClosed, hm, invBad]
      | counting =>
          by_cases hg : leastHit s.d = true ∧ 1 ≤ s.c ∧ s.c ≤ s.d + 1
          · simp only [iterStepClosed, Nat.succ_ne_zero, ↓reduceIte, hm, hg.1, hg.2.1, hg.2.2,
              and_self, decide_true, Bool.and_self, Nat.zero_lt_succ, true_and, invBad]
            by_cases h1 : s.c + (k + 1) ≤ s.d + 1; · simp [h1]; omega
            by_cases h2 : s.c + (k + 1) = s.d + 2 <;> simp [h1, h2]
          · simp [iterStepClosed, hm, invBad, hg]; exact fun h1 h2 h3 => (hg ⟨h1, h2, h3⟩).elim

/-- Any trajectory starting from an initial state remains in `safeIdle` at every step `t`. -/
theorem inv_always_safe_from_init (leastHit : Nat → Bool) (t : Nat) (s : InvState) (hi : invInit s) :
    (iterStep leastHit t s).mode = .safeIdle := by
  induction t with | zero => exact hi.1 | succ t ih => simp [iterStep, invStep, ih]

/-- No initial state ever reaches `invBad` at any step `t`. -/
theorem invBad_false_from_init (leastHit : Nat → Bool) (t : Nat) (s : InvState) (hi : invInit s) :
    invBad (iterStep leastHit t s) = false := by simp [invBad, inv_always_safe_from_init leastHit t s hi]

/-- `M_inv` is 1-inductive iff `leastHit` is identically `false`. -/
theorem inv_one_inductive_iff_no_hit (leastHit : Nat → Bool) : kInductive leastHit 1 ↔ ∀ d, leastHit d = false := by
  refine ⟨fun ⟨_, hstep⟩ d => Bool.eq_false_iff.mpr fun hld => ?_, fun hno =>
    ⟨fun s hi j _ => invBad_false_from_init leastHit j s hi, fun s _ => by cases hm : s.mode <;> simp [iterStep, invStep, hm, hno s.d, invBad]⟩⟩
  have h1 := hstep ⟨.counting, d, d + 1⟩ fun j hj => by obtain rfl : j = 0 := (by omega); simp [iterStep, invBad]
  simp [iterStep, invStep, hld, invBad] at h1

/-- If `leastHit` holds at most at a unique code `d₀`, then `M_inv` is
`(d₀ + 2)`-inductive (every active countdown finishes in at most `d₀ + 1` steps). -/
theorem inv_kInductive_at_hit (leastHit : Nat → Bool) (d₀ : Nat) (huniq : ∀ d, leastHit d = true → d = d₀) :
    kInductive leastHit (d₀ + 2) := by
  refine ⟨fun s hi j _ => invBad_false_from_init leastHit j s hi, fun s _ => Bool.eq_false_iff.mpr fun hb => ?_⟩
  rcases (invBad_iterStep_iff leastHit (d₀ + 2) s).mp hb with ⟨_, _⟩ | ⟨_, _, hld, _, _, _⟩
  · omega
  · have := huniq s.d hld; omega

/-- For the concrete trigger `concreteLeastHit`, 1-inductiveness of `M_inv` in
`Nat` is equivalent to `Entailment.Consistent Peano`. -/
theorem mInv_one_inductive_iff_consistent : kInductive concreteLeastHit 1 ↔ Entailment.Consistent Peano := by
  rw [inv_one_inductive_iff_no_hit, ← standard_consistent Peano]
  refine ⟨fun h ⟨p, hp⟩ => by
    classical
    have hex : ∃ q, Proof Peano q (⌜(⊥ : ArithmeticSentence)⌝ : Nat) := ⟨p, hp⟩
    have ht := (leastProofBool_iff (Nat.find hex)).mpr ((PNP.FiniteObstruction.leastProof_eval _).mpr ⟨Nat.find_spec hex, fun _ hq => Nat.find_min hex hq⟩)
    exact absurd (ht.symm.trans (h _)) (by decide),
    fun hcon d => Bool.eq_false_iff.mpr fun hd => hcon ⟨d, ((PNP.FiniteObstruction.leastProof_eval d).mp ((leastProofBool_iff d).mp hd)).1⟩⟩

/-! ### 2. Internal `𝗜𝚺₁` / `Peano` Representation & Closed-Form Recurrence -/

/-- `𝚺ᴬ₀` formula defining `invInit` (`mode = 0 ∧ c = 0`). -/
def invInitDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma “s. !programDef.val 0 s ∧ !exponentDef.val 0 s”
/-- `𝚺ᴬ₀` formula defining `invBad` (`mode = 2`). -/
def invBadDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma “s. !programDef.val 2 s”
/-- `𝚺ᴬ₀` weakest-precondition inductive invariant formula (`mode = 0`, i.e., `safeIdle`). -/
def wpInvDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma “s. !programDef.val 0 s”
/-- Computable `𝚺ᴬ₁` closed-form `k`-step trajectory graph `y = iterStep k s`. -/
def iterStepDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y k s. ∃ m <⁺ s, ∃ d <⁺ s, ∃ c <⁺ s, !programDef.val m s ∧ !coefficientDef.val d s ∧ !exponentDef.val c s ∧
    ((k = 0 ∧ y = s) ∨ (k ≠ 0 ∧
      (((m = 1 ∧ !leastProofSigmaComp.val d ∧ 1 ≤ c ∧ c ≤ d + 1) ∧
        ((c + k ≤ d + 1 ∧ !packDef.val y 1 d (c + k)) ∨
         (d + 1 < c + k ∧ c + k = d + 2 ∧ !packDef.val y 2 d 0) ∨
         (d + 1 < c + k ∧ c + k ≠ d + 2 ∧ y = 0))) ∨
       (((m = 1 ∧ ¬(!leastProofPiComp.val d ∧ 1 ≤ c ∧ c ≤ d + 1)) ∨ m = 2) ∧ y = 0) ∨
       (m ≠ 1 ∧ m ≠ 2 ∧ !packDef.val y 0 d 0))))”
/-- Computable `𝚺ᴬ₁` single-step transition graph `y = invStep s` (`iterStep 1 s`). -/
def invStepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y s. !iterStepDef.val y 1 s”

/-- `𝚷ᴬ₁` sentence asserting reachable safety of `M_inv` from all initial states. -/
def mInvSafePi : 𝚷ᴬ₁.Sentence := .mkPi “∀ s, !invInitDef.val s → ∀ t, ∀ s', !iterStepDef.val s' t s → ¬!invBadDef.val s'”
/-- `PrenexBounded` normal form of `mInvSafePi` via `collectPi1`. -/
def mInvSafe : ArithmeticSentence := ∀¹ (PNP.ConstructivePrenex.collectPi1 mInvSafePi.val)
/-- `𝚷ᴬ₁` sentence asserting that `I` is a 1-inductive safety invariant for `M_inv`
(initiation, consecution under `invStepDef`, and safety `I → ¬invBadDef`). -/
def isInductiveInvariantPi (I : 𝚺ᴬ₀.Semisentence 1) : 𝚷ᴬ₁.Sentence := .mkPi
  “((∀ s, !invInitDef.val s → !I.val s) ∧ (∀ s, ∀ s', !I.val s → !invStepDef.val s' s → !I.val s')) ∧ (∀ s, !I.val s → ¬!invBadDef.val s)”
/-- `PrenexBounded` normal form of `isInductiveInvariantPi I`. -/
def isInductiveInvariant (I : 𝚺ᴬ₀.Semisentence 1) : ArithmeticSentence :=
  ∀¹ (PNP.ConstructivePrenex.collectPi1 (isInductiveInvariantPi I).val)
/-- `𝚷ᴬ₁` predicate asserting that `k` is a valid `k`-induction depth for `M_inv`. -/
def kInductivePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “k. (∀ s, !invInitDef.val s → ∀ j < k, ∀ s', !iterStepDef.val s' j s → ¬!invBadDef.val s') ∧
      (∀ s, (∀ j < k, ∃ s', !iterStepDef.val s' j s ∧ ¬!invBadDef.val s') → ∀ s', !iterStepDef.val s' k s → ¬!invBadDef.val s')”
/-- `PrenexBounded` normal form of `kInductivePi`. -/
def kInductiveDef : ArithmeticSemisentence 1 := ∀¹ (PNP.ConstructivePrenex.collectPi1 kInductivePi.val)

/-- `mInvSafe` is syntactically `PrenexBounded`. -/
theorem mInvSafe_prenexBounded : PrenexBounded mInvSafe := PNP.ConstructivePrenex.collectPi1_prenexBounded mInvSafePi.pi_prop
/-- `isInductiveInvariant I` is syntactically `PrenexBounded`. -/
theorem isInductiveInvariant_prenexBounded (I : 𝚺ᴬ₀.Semisentence 1) : PrenexBounded (isInductiveInvariant I) :=
  PNP.ConstructivePrenex.collectPi1_prenexBounded (isInductiveInvariantPi I).pi_prop
/-- `kInductiveDef` is syntactically `PrenexBounded`. -/
theorem kInductiveDef_prenexBounded : PrenexBounded kInductiveDef := PNP.ConstructivePrenex.collectPi1_prenexBounded kInductivePi.pi_prop

section ModelSemantics
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def leastHitV (d : V) : Prop := PNP.FiniteObstruction.leastProof.val.Evalb ![d]
private def activeV (s : V) : Prop := program s = 1 ∧ leastHitV (coefficient s) ∧ 1 ≤ exponent s ∧ exponent s ≤ coefficient s + 1
-- Semantic single-step and closed-form `k`-step transition functions inside an arbitrary model `V ⊧ 𝗜𝚺₁`.
open Classical in noncomputable def invStepV (s : V) : V :=
  if activeV s then if exponent s = coefficient s + 1 then pack 2 (coefficient s) 0 else pack 1 (coefficient s) (exponent s + 1)
  else if program s = 1 ∨ program s = 2 then 0 else pack 0 (coefficient s) 0
open Classical in noncomputable def iterStepV (k s : V) : V :=
  if k = 0 then s
  else if activeV s then
    if exponent s + k ≤ coefficient s + 1 then pack 1 (coefficient s) (exponent s + k)
    else if exponent s + k = coefficient s + 2 then pack 2 (coefficient s) 0 else 0
  else if program s = 1 ∨ program s = 2 then 0 else pack 0 (coefficient s) 0

private lemma pack_zero_zero_zero : pack (0 : V) 0 0 = 0 := by simp [pack, pair]
private lemma program_zero : program (0 : V) = 0 := by simpa [pack_zero_zero_zero] using program_pack (0 : V) 0 0
private lemma zero_ne_two_V : (0 : V) ≠ 2 := ne_of_lt (by exact_mod_cast (by decide : (0 : Nat) < 2))
private lemma one_ne_two_V : (1 : V) ≠ 2 := ne_of_lt (by exact_mod_cast (by decide : (1 : Nat) < 2))
private lemma add_one_lt_add_two (x : V) : x + 1 < x + 2 := by rw [← one_add_one_eq_two, ← add_assoc]; exact lt_add_one _

/-- Evaluation of `invInitDef` in `V`. -/
@[simp] theorem invInitDef_eval (s : V) : invInitDef.val.Evalb ![s] ↔ program s = 0 ∧ exponent s = 0 := by simp [invInitDef, eq_comm]
/-- Evaluation of `invBadDef` in `V`. -/
@[simp] theorem invBadDef_eval (s : V) : invBadDef.val.Evalb ![s] ↔ program s = 2 := by simp [invBadDef, eq_comm]
/-- Evaluation of `wpInvDef` in `V`. -/
@[simp] theorem wpInvDef_eval (s : V) : wpInvDef.val.Evalb ![s] ↔ program s = 0 := by simp [wpInvDef, eq_comm]
/-- Base case `iterStepV 0 s = s`. -/
theorem iterStepV_zero (s : V) : iterStepV 0 s = s := by simp [iterStepV]

/-- Step recurrence `iterStepV (k + 1) s = invStepV (iterStepV k s)` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem iterStepV_succ (k s : V) : iterStepV (k + 1) s = invStepV (iterStepV k s) := by
  classical
  have hk1 : k + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le k) (lt_add_one k))
  have hstep0 : invStepV (0 : V) = 0 := by rw [← pack_zero_zero_zero]; simp [invStepV, activeV, zero_ne_one]
  by_cases ha : activeV s
  · have hrepr : ∀ t : V, iterStepV t s =
        if exponent s + t ≤ coefficient s + 1 then pack 1 (coefficient s) (exponent s + t)
        else if exponent s + t = coefficient s + 2 then pack 2 (coefficient s) 0 else 0 := fun t => by
      by_cases ht : t = 0
      · subst ht; simp only [iterStepV_zero, add_zero, ha.2.2.2, ↓reduceIte]; conv_lhs => rw [← pack_projections s, ha.1]
      · simp [iterStepV, ht, ha]
    rw [hrepr (k + 1), hrepr k]
    by_cases h1 : exponent s + k ≤ coefficient s + 1
    · have ha' : activeV (pack 1 (coefficient s) (exponent s + k)) :=
        ⟨by simp, by simpa using ha.2.1, by simpa using le_trans ha.2.2.1 le_self_add, by simpa using h1⟩
      simp only [h1, ↓reduceIte, invStepV, ha', coefficient_pack, exponent_pack]
      by_cases heq : exponent s + k = coefficient s + 1
      · simp [heq, show exponent s + (k + 1) = coefficient s + 2 by rw [← add_assoc, heq, add_assoc, one_add_one_eq_two]]
      · simp [heq, show exponent s + (k + 1) ≤ coefficient s + 1 by rw [← add_assoc]; exact succ_le_iff_lt.mpr (lt_of_le_of_ne h1 heq), add_assoc]
    · have hlt1 : coefficient s + 1 < exponent s + k := lt_of_not_ge h1
      have hstep : exponent s + k < exponent s + (k + 1) := by rw [← add_assoc]; exact lt_add_one _
      have h1' : ¬(exponent s + (k + 1) ≤ coefficient s + 1) := not_le_of_gt (lt_trans hlt1 hstep)
      have hle2 : coefficient s + 2 ≤ exponent s + k := by rw [← one_add_one_eq_two, ← add_assoc]; exact succ_le_iff_lt.mpr hlt1
      have h2' : exponent s + (k + 1) ≠ coefficient s + 2 := ne_of_gt (lt_of_le_of_lt hle2 hstep)
      by_cases h2 : exponent s + k = coefficient s + 2
      · simp [h2, h1', h2', invStepV, activeV, one_ne_two_V.symm]
      · simp [h1, h2, h1', h2', hstep0]
  · by_cases hk0 : k = 0
    · subst hk0; simp [iterStepV, invStepV, ha]
    · by_cases hm : program s = 1 ∨ program s = 2
      · simp [iterStepV, hk1, hk0, ha, hm, hstep0]
      · simp only [iterStepV, hk1, hk0, ha, hm, ↓reduceIte]; simp [invStepV, activeV, zero_ne_one]

/-- Evaluation correctness of `iterStepDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem iterStepDef_eval (y k s : V) : iterStepDef.val.Evalb ![y, k, s] ↔ y = iterStepV k s := by
  classical
  have hp : program s ≤ s ∧ coefficient s ≤ s ∧ exponent s ≤ s :=
    ⟨pi₁_le_self s, le_trans (pi₁_le_self _) (pi₂_le_self s), le_trans (pi₂_le_self _) (pi₂_le_self s)⟩
  have h01 : exponent s = 0 ↔ ¬(1 ≤ exponent s) :=
    ⟨fun h0 h1 => ne_of_lt (lt_of_lt_of_le _root_.zero_lt_one h1) h0.symm,
     fun hn => (zero_or_succ (exponent s)).elim id fun ⟨_, he⟩ => absurd (he ▸ le_add_self) hn⟩
  have hneg : (¬PNP.FiniteObstruction.leastProof.val.Evalb ![coefficient s] ∨ exponent s = 0 ∨ coefficient s + 1 < exponent s) ↔
      ¬(PNP.FiniteObstruction.leastProof.val.Evalb ![coefficient s] ∧ 1 ≤ exponent s ∧ exponent s ≤ coefficient s + 1) := by
    rw [h01, ← not_le (a := exponent s), ← not_and_or, ← not_and_or]
  simp [iterStepDef, Semiformula.Evalb, hp]; unfold iterStepV activeV leastHitV
  by_cases hk0 : k = 0; · simp [hk0]
  simp only [hk0, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  by_cases hm1 : program s = 1
  · by_cases hg : PNP.FiniteObstruction.leastProof.val.Evalb ![coefficient s] ∧ 1 ≤ exponent s ∧ exponent s ≤ coefficient s + 1
    · have hne0 : exponent s ≠ 0 := fun h0 => h01.mp h0 hg.2.1; simp [hm1, hg, hne0, not_lt_of_ge hg.2.2]
      by_cases h1 : exponent s + k ≤ coefficient s + 1
      · simp [h1, not_lt_of_ge h1]
      · by_cases h2 : exponent s + k = coefficient s + 2 <;> simp [h1, lt_of_not_ge h1, h2]
    · simp [hm1, hg, hneg]
  · by_cases hm2 : program s = 2 <;> simp [hm1, hm2]

/-- Evaluation correctness of `invStepDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem invStepDef_eval (y s : V) : invStepDef.val.Evalb ![y, s] ↔ y = invStepV s := by
  have h1 : iterStepV 1 s = invStepV s := by rw [← zero_add (1 : V), iterStepV_succ, iterStepV_zero]
  simp [invStepDef, h1]

/-- Any `safeIdle` state (`program s = 0`) stays `safeIdle` after any `t` steps in `V`. -/
theorem iterStepV_safe_of_init (t s : V) (hi : program s = 0) : program (iterStepV t s) = 0 := by
  by_cases ht : t = 0
  · subst ht; simpa [iterStepV_zero] using hi
  · simp [iterStepV, activeV, ht, hi, zero_ne_one]

/-- Exact characterization of when `iterStepV k s` hits `crash` (`program = 2`) in `V`. -/
theorem iterStepV_bad_iff (k s : V) :
    program (iterStepV k s) = 2 ↔ (k = 0 ∧ program s = 2) ∨ (0 < k ∧ activeV s ∧ exponent s + k = coefficient s + 2) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; simp [iterStepV_zero]
  · simp only [iterStepV, hk0, pos_iff_ne_zero.mpr hk0, ↓reduceIte, false_and, false_or, true_and]
    by_cases ha : activeV s
    · simp only [ha, ↓reduceIte, true_and]
      by_cases h1 : exponent s + k ≤ coefficient s + 1
      · simp [h1, ne_of_lt (lt_of_le_of_lt h1 (add_one_lt_add_two _))]
      · by_cases h2 : exponent s + k = coefficient s + 2 <;> simp [h1, h2, program_zero]
    · by_cases hm : program s = 1 ∨ program s = 2 <;> simp [ha, hm, program_zero]

/-- Model-level evaluation of `kInductivePi` in `V`. -/
theorem kInductivePi_eval (k : V) :
    kInductivePi.val.Evalb ![k] ↔
      (∀ s : V, program s = 0 ∧ exponent s = 0 → ∀ j < k, program (iterStepV j s) ≠ 2) ∧
      (∀ s : V, (∀ j < k, program (iterStepV j s) ≠ 2) → program (iterStepV k s) ≠ 2) := by simp [kInductivePi, Semiformula.Evalb]

/-- Model-level equivalence between `kInductiveDef` and `kInductivePi` in `V`. -/
theorem kInductiveDef_eval (k : V) : kInductiveDef.Evalb ![k] ↔ kInductivePi.val.Evalb ![k] := by
  have hs := Theory.Proof.sound (PNP.ConstructivePrenex.collectPi1_provable_iSigma1 kInductivePi.pi_prop) (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff] at hs; exact (hs ![k]).symm

end ModelSemantics

/-! ### 3. Internal Step Recurrence & Standard `Nat` Correspondence -/

/-- `𝗜𝚺₁` proves that `iterStepDef` satisfies the 0-step and `(k + 1)`-step
transition recurrence with respect to `invStepDef`. -/
theorem isigma1_iterStep_recurrence :
    𝗜𝚺₁ ⊢ (“∀ s, !iterStepDef.val s 0 s ∧ ∀ k y z, !iterStepDef.val y k s → !invStepDef.val z y → !iterStepDef.val z (k + 1) s” : ArithmeticSentence) :=
  complete.{0} 𝗜𝚺₁ _ fun _ _ _ => by simp [models_iff, iterStepV_zero, iterStepV_succ]

private lemma oring_le_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : V) : a ≤ b ↔ a = b ∨ a < b := le_iff_eq_or_lt
private lemma fle_iff {a b : Nat} : @LE.le Nat instLE_foundation a b ↔ a ≤ b :=
  (oring_le_iff (V := Nat) a b).trans ⟨fun | Or.inl h => Nat.le_of_eq h | Or.inr h => Nat.le_of_lt h, Nat.eq_or_lt_of_le⟩
private lemma activeV_nat_iff (n : Nat) :
    activeV (V := Nat) n ↔ n.unpair.1 = 1 ∧ concreteLeastHit n.unpair.2.unpair.1 = true ∧
      1 ≤ n.unpair.2.unpair.2 ∧ n.unpair.2.unpair.2 ≤ n.unpair.2.unpair.1 + 1 := by
  simp [activeV, leastHitV, concreteLeastHit, program, coefficient, exponent, pi_one_nat, pi_two_nat, ← leastProofBool_iff, fle_iff]

/-- Standard-model agreement of `invStepV` with `invStepNat concreteLeastHit`. -/
theorem invStepV_nat (n : Nat) : invStepV (V := Nat) n = invStepNat concreteLeastHit n := by
  classical
  have hpack : ∀ a b c : Nat, pack (V := Nat) a b c = Nat.pair a (Nat.pair b c) := fun _ _ _ => by simp [pack, nat_pair_eq]
  unfold invStepV invStepNat decodeState invStep; rw [activeV_nat_iff]; simp only [program, coefficient, exponent, pi_one_nat, pi_two_nat]
  rcases n.unpair.1 with _ | _ | _ | m
  · simp [decodeMode, encodeState, encodeMode, hpack]
  · simp only [decodeMode]
    by_cases hg : concreteLeastHit n.unpair.2.unpair.1 = true ∧ 1 ≤ n.unpair.2.unpair.2 ∧ n.unpair.2.unpair.2 ≤ n.unpair.2.unpair.1 + 1
    · by_cases he : n.unpair.2.unpair.2 = n.unpair.2.unpair.1 + 1 <;> simp [hg.1, hg.2.1, hg.2.2, he, encodeState, encodeMode, hpack]
    · simp [hg, encodeState, encodeMode, nat_pair_0_0]
  · simp [decodeMode, encodeState, encodeMode, nat_pair_0_0]
  · simp [decodeMode, encodeState, encodeMode, hpack]

/-- Standard-model agreement of `iterStepV` on encoded states with `iterStep concreteLeastHit`. -/
theorem iterStepV_encodeState_nat (k : Nat) (s : InvState) :
    iterStepV (V := Nat) k (encodeState s) = encodeState (iterStep concreteLeastHit k s) := by
  induction k with
  | zero => exact iterStepV_zero (V := Nat) (encodeState s)
  | succ k ih => rw [show (k + 1 : Nat) = (k : Nat) + 1 from rfl, iterStepV_succ (V := Nat), ih, invStepV_nat, invStepNat, decodeState_encodeState]; rfl

/-- Standard-model bad-state correspondence between `iterStepV` and `invBad (iterStep ...)`. -/
theorem iterStepV_bad_nat (k n : Nat) :
    program (V := Nat) (iterStepV (V := Nat) k n) = 2 ↔ invBad (iterStep concreteLeastHit k (decodeState n)) = true := by
  refine (iterStepV_bad_iff (V := Nat) k n).trans ?_
  rw [invBad_iterStep_iff, activeV_nat_iff, program, coefficient, exponent, pi_one_nat, pi_two_nat, pi_one_nat, pi_two_nat]
  dsimp only [decodeState]; rcases n.unpair.1 with _ | _ | _ | m <;> simp [decodeMode, and_assoc]; intro _ _ _ _; rfl

/-- Standard-model faithfulness of `kInductiveDef` relative to `kInductive concreteLeastHit`. -/
theorem kInductiveDef_eval_nat (k : Nat) : kInductiveDef.Evalb (M := Nat) ![k] ↔ kInductive concreteLeastHit k := by
  have nbad (j n : Nat) : program (V := Nat) (iterStepV (V := Nat) j n) ≠ 2 ↔
      invBad (iterStep concreteLeastHit j (decodeState n)) = false := by rw [ne_eq, iterStepV_bad_nat, Bool.eq_false_iff]
  rw [kInductiveDef_eval (V := Nat), kInductivePi_eval (V := Nat)]
  refine ⟨fun ⟨hb, hs⟩ => ⟨fun s hi j hj => (by
      simpa only [decodeState_encodeState] using (nbad j (encodeState s)).mp
        (hb _ (by simp [program, exponent, encodeState, hi.1, hi.2, encodeMode, pi_one_nat, pi_two_nat]) j hj)),
    fun s h => (by
      simpa only [decodeState_encodeState] using (nbad k (encodeState s)).mp
        (hs _ fun j hj => (nbad j (encodeState s)).mpr (by simpa only [decodeState_encodeState] using h j hj)))⟩,
    fun ⟨hb, hs⟩ => ⟨fun n hn j hj => (nbad j n).mpr (hb (decodeState n) ⟨by
        have h1 : n.unpair.1 = 0 := by simpa [program, pi_one_nat] using hn.1
        simp [decodeState, h1, decodeMode], by simpa [decodeState, exponent, pi_two_nat] using hn.2⟩ j hj),
      fun n h => (nbad k n).mpr (hs (decodeState n) fun j hj => (nbad j n).mp (h j hj))⟩⟩

/-! ### 4. Headline Theorems 1 & 2: Unconditional Safety & Cook `WP` Invariant Conservation (`Π₁⁰`) -/

private theorem constructive_pi1_conservation {φ : ArithmeticSentence} (hpre : PrenexBounded φ) (hi : 𝗜𝚺₁ ⊢ φ) :
    (𝗜𝚺₁ ⊢ φ) ∧ (Peano ⊢ φ) ∧ (Heyting ⊢ intuitionisticReading φ) ∧ (OpenHeyting ⊢ intuitionisticReading φ) :=
  let hpa := Entailment.WeakerThan.pbl hi; let hha := (reading_provable_iff_pa φ hpre).mpr hpa
  ⟨hi, hpa, hha, (openHeyting_provable_iff _).mpr hha⟩

/-- `𝗜𝚺₁` unconditionally proves reachable safety `mInvSafe`. -/
theorem isigma1_mInvSafe : 𝗜𝚺₁ ⊢ mInvSafe :=
  (Entailment.iff_of_E (PNP.ConstructivePrenex.collectPi1_provable_iSigma1 mInvSafePi.pi_prop)).mp <|
    complete.{0} 𝗜𝚺₁ _ fun _ _ _ => by simp [models_iff, mInvSafePi]; rintro s hm0 _ t; rw [iterStepV_safe_of_init t s hm0]; exact zero_ne_two_V

/-- Headline Theorem 1: Unconditional reachable safety across `𝗜𝚺₁`, `Peano`, `Heyting`, `OpenHeyting`. -/
theorem mInv_unconditional_safety :
    (𝗜𝚺₁ ⊢ mInvSafe) ∧ (Peano ⊢ mInvSafe) ∧ (Heyting ⊢ intuitionisticReading mInvSafe) ∧ (OpenHeyting ⊢ intuitionisticReading mInvSafe) :=
  constructive_pi1_conservation mInvSafe_prenexBounded isigma1_mInvSafe
/-- `Peano` unconditionally proves reachable safety `mInvSafe`. -/
theorem pa_mInvSafe : Peano ⊢ mInvSafe := mInv_unconditional_safety.2.1
/-- `Heyting` unconditionally proves `intuitionisticReading mInvSafe`. -/
theorem heyting_mInvSafe : Heyting ⊢ intuitionisticReading mInvSafe := mInv_unconditional_safety.2.2.1
/-- `OpenHeyting` unconditionally proves `intuitionisticReading mInvSafe`. -/
theorem openHeyting_mInvSafe : OpenHeyting ⊢ intuitionisticReading mInvSafe := mInv_unconditional_safety.2.2.2

/-- Soundness of arbitrary `Δ₀` inductive invariants for reachable safety inside `𝗜𝚺₁`. -/
theorem isigma1_inductiveInvariant_implies_safe (I : 𝚺ᴬ₀.Semisentence 1) : 𝗜𝚺₁ ⊢ isInductiveInvariant I 🡒 mInvSafe :=
  Entailment.C_trans (Entailment.C_of_E_mpr (PNP.ConstructivePrenex.collectPi1_provable_iSigma1 (isInductiveInvariantPi I).pi_prop))
    (Entailment.C_trans (complete.{0} 𝗜𝚺₁ _ fun V _ _ => by
      simp only [models_iff, LogicalConnective.HomClass.map_imply]; intro hI
      simp [isInductiveInvariantPi] at hI; obtain ⟨⟨hinit, hcons⟩, hsafe⟩ := hI
      simp [mInvSafePi]; intro s hm0 hc0 t; refine hsafe (iterStepV t s) ?_
      by_cases ht : t = 0
      · subst ht; rw [iterStepV_zero]; exact hinit s hm0 hc0
      · rw [show iterStepV t s = invStepV s by simp [iterStepV, invStepV, activeV, ht, hm0, zero_ne_one]]; exact hcons s (hinit s hm0 hc0))
      (Entailment.C_of_E_mp (PNP.ConstructivePrenex.collectPi1_provable_iSigma1 mInvSafePi.pi_prop)))

/-- `𝗜𝚺₁` unconditionally proves that `wpInvDef` (`mode = safeIdle`) is a
1-inductive safety invariant for `M_inv`. -/
theorem isigma1_wpInv_inductive : 𝗜𝚺₁ ⊢ isInductiveInvariant wpInvDef :=
  (Entailment.iff_of_E (PNP.ConstructivePrenex.collectPi1_provable_iSigma1 (isInductiveInvariantPi wpInvDef).pi_prop)).mp <|
    complete.{0} 𝗜𝚺₁ _ fun _ _ _ => by
      simp [models_iff, isInductiveInvariantPi]
      exact ⟨⟨fun _ hm0 _ => hm0, fun _ hm0 => by simp [invStepV, activeV, hm0, zero_ne_one]⟩, fun _ hm0 => hm0 ▸ zero_ne_two_V⟩

/-- Headline Theorem 2: Cook weakest-precondition invariant (`mode = safeIdle`) is constructively provable. -/
theorem mInv_wpInv_conservation :
    (𝗜𝚺₁ ⊢ isInductiveInvariant wpInvDef) ∧ (Peano ⊢ isInductiveInvariant wpInvDef) ∧
    (Heyting ⊢ intuitionisticReading (isInductiveInvariant wpInvDef)) ∧ (OpenHeyting ⊢ intuitionisticReading (isInductiveInvariant wpInvDef)) :=
  constructive_pi1_conservation (isInductiveInvariant_prenexBounded wpInvDef) isigma1_wpInv_inductive

attribute [irreducible] mInvSafe isInductiveInvariant kInductiveDef

/-! ### 5. Headline Theorems 3, 4 & 5: Unextractable `k`-Induction Depth (`Σ₂⁰`) -/

/-- Headline Theorem 3a: Unconditional `𝗜𝚺₁` existence of a valid `k`-induction depth (zero `[Consistent Peano]`). -/
theorem isigma1_exists_kInductive : 𝗜𝚺₁ ⊢ ∃¹ kInductiveDef := by
  apply complete.{0} 𝗜𝚺₁ _; intro V _ _; classical
  simp only [models_iff, Semiformula.eval_ex]; change ∃ k : V, kInductiveDef.Evalb ![k]
  have hbase : ∀ (k s : V), program s = 0 ∧ exponent s = 0 → ∀ j < k, program (iterStepV j s) ≠ 2 :=
    fun _ s hs j _ => by rw [iterStepV_safe_of_init j s hs.1]; exact zero_ne_two_V
  by_cases hex : ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)
  · obtain ⟨p, hp⟩ := hex
    obtain ⟨d₀, hd₀, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
      (P := fun q : V => Proof Peano q (⌜(⊥ : ArithmeticSentence)⌝ : V)) (by definability) hp
    refine ⟨d₀ + 2, (kInductiveDef_eval (d₀ + 2)).mpr ((kInductivePi_eval (d₀ + 2)).mpr ⟨hbase _, fun s _ hbad => ?_⟩)⟩
    rcases (iterStepV_bad_iff (d₀ + 2) s).mp hbad with ⟨h0, _⟩ | ⟨_, ha, hsum⟩
    · exact (ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_trans (lt_add_one d₀) (add_one_lt_add_two d₀)))) h0
    · have hld := (PNP.FiniteObstruction.leastProof_eval (coefficient s)).mp ha.2.1
      have hdeq : coefficient s = d₀ := by
        rcases lt_trichotomy (coefficient s) d₀ with hlt | heq | hgt
        · exact False.elim (hmin _ hlt hld.1)
        · exact heq
        · exact False.elim (hld.2 d₀ hgt hd₀)
      rw [hdeq] at hsum; exact (ne_of_gt (by simpa using add_lt_add_left (lt_of_lt_of_le _root_.zero_lt_one ha.2.2.1) (d₀ + 2))) hsum
  · refine ⟨1, (kInductiveDef_eval 1).mpr ((kInductivePi_eval 1).mpr ⟨hbase _, fun s _ hbad => ?_⟩)⟩
    rcases (iterStepV_bad_iff 1 s).mp hbad with ⟨h0, _⟩ | ⟨_, ha, _⟩
    · exact zero_ne_one h0.symm
    · exact hex ⟨coefficient s, ((PNP.FiniteObstruction.leastProof_eval (coefficient s)).mp ha.2.1).1⟩

/-- `Peano` unconditionally proves `∃¹ kInductiveDef`. -/
theorem pa_exists_kInductive : Peano ⊢ ∃¹ kInductiveDef := Entailment.WeakerThan.pbl isigma1_exists_kInductive
/-- `Heyting` unconditionally proves double-negated existence
`∼∼(∃¹ intuitionisticReading kInductiveDef)`. -/
theorem heyting_doubleNeg_exists_kInductive : Heyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef) := by
  have hn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation kInductiveDef).mp pa_exists_kInductive
  have he : H ⊢ ((∃¹ kInductiveDefᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘 ((∃¹ intuitionisticReading kInductiveDef : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H) (heyting_existential_erasure kInductiveDef kInductiveDef_prenexBounded)
  exact OpenTheory.toTheory (T := H) (by
    simpa only [LogicalConnective.HomClass.map_neg] using Entailment.mdp (Entailment.CNNNN_of_C (Entailment.C_of_E_mp he))
      (by simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := H) hn))
/-- `OpenHeyting` unconditionally proves `∼∼(∃¹ intuitionisticReading kInductiveDef)`. -/
theorem openHeyting_doubleNeg_exists_kInductive : OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef) :=
  (openHeyting_provable_iff _).mpr heyting_doubleNeg_exists_kInductive

/-- Headline Theorem 3: Classical `k`-induction existence across `𝗜𝚺₁`, `Peano`, `Heyting`, `OpenHeyting`. -/
theorem mInv_classical_k_induction_exists :
    (𝗜𝚺₁ ⊢ ∃¹ kInductiveDef) ∧ (Peano ⊢ ∃¹ kInductiveDef) ∧
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef)) ∧ (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef)) :=
  ⟨isigma1_exists_kInductive, pa_exists_kInductive, heyting_doubleNeg_exists_kInductive, openHeyting_doubleNeg_exists_kInductive⟩

/-- Certifying any concrete depth `k : Nat` forces the least contradiction proof `≤ k`. -/
theorem isigma1_kInductiveDef_forces_firstProofAtMost (k : Nat) :
    𝗜𝚺₁ ⊢ kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)] 🡒 PNP.FiniteObstruction.firstProofAtMost k := by
  apply complete.{0} 𝗜𝚺₁ _; intro V _ _
  simp [models_iff, Semiformula.eval_substs, numeral_eq_natCast, PNP.FiniteObstruction.firstProofAtMost, PNP.FiniteObstruction.leastProof]
  intro hk d₀ hd₀ hmin
  have hki := (kInductivePi_eval (k : V)).mp ((kInductiveDef_eval (k : V)).mp (by simpa [Semiformula.Evalb] using hk))
  cases k with
  | zero => exact False.elim (hki.2 (pack 2 0 0) (fun j hj => False.elim (not_lt_of_ge (Arithmetic.zero_le j) hj)) (by simp [iterStepV_zero]))
  | succ k' =>
      by_contra hnot
      obtain ⟨r, hr⟩ := le_iff_exists_add.mp (le_trans (le_of_lt (lt_of_not_ge hnot)) (le_of_lt (lt_add_one d₀)))
      let c : V := r + 1; let s : V := pack 1 d₀ c
      have h1le_k : (1 : V) ≤ ((k' + 1 : Nat) : V) := by exact_mod_cast (Nat.succ_pos k')
      have hsum : c + ((k' + 1 : Nat) : V) = d₀ + 2 := by
        dsimp [c]; rw [add_right_comm, add_comm r, ← hr, add_assoc, one_add_one_eq_two]
      have hc2 : c ≤ d₀ + 1 := (add_le_add_right h1le_k r).trans (by rw [add_comm, ← hr])
      have hpre : ∀ j < ((k' + 1 : Nat) : V), program (iterStepV j s) ≠ 2 := fun j hj hbad => by
        rcases (iterStepV_bad_iff j s).mp hbad with ⟨_, hm2⟩ | ⟨_, _, hjsum⟩
        · simp [s] at hm2
        · simp only [s, coefficient_pack, exponent_pack] at hjsum; exact (ne_of_lt (hsum ▸ add_lt_add_right hj c)) hjsum
      exact hki.2 s hpre ((iterStepV_bad_iff _ s).mpr (Or.inr ⟨by exact_mod_cast (Nat.succ_pos k'),
        ⟨by simp [s], by simpa [s, leastHitV, PNP.FiniteObstruction.leastProof_eval] using ⟨hd₀, hmin⟩,
          by simp [s, c], by simpa [s] using hc2⟩, by simpa [s] using hsum⟩))

/-- `Peano`-level cutoff forcing lifted from `isigma1_kInductiveDef_forces_firstProofAtMost`. -/
theorem kInductiveDef_forces_firstProofAtMost (k : Nat) :
    Peano ⊢ kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)] 🡒 PNP.FiniteObstruction.firstProofAtMost k :=
  Entailment.WeakerThan.pbl (isigma1_kInductiveDef_forces_firstProofAtMost k)

/-- Headline Theorem 4: Under consistency, `Peano` certifies no standard `k`-induction depth for `M_inv`. -/
theorem mInv_no_certified_k_induction_depth [Entailment.Consistent Peano] (k : Nat) :
    Peano ⊬ kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.least_proof_obstruction _ k (kInductiveDef_forces_firstProofAtMost k)

/-- Headline Theorem 5: Constructive unextractability and Markov instability in `Heyting` and `OpenHeyting`. -/
theorem mInv_heyting_k_induction_unextractable [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef)) ∧ (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading kInductiveDef)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading kInductiveDef) ∧ (OpenHeyting ⊬ ∃¹ intuitionisticReading kInductiveDef) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading kInductiveDef) 🡒 ∃¹ intuitionisticReading kInductiveDef)) ∧
    (OpenHeyting ⊬ (∼∼(∃¹ intuitionisticReading kInductiveDef) 🡒 ∃¹ intuitionisticReading kInductiveDef)) :=
  let hnotH : Heyting ⊬ ∃¹ intuitionisticReading kInductiveDef := fun hh =>
    let ⟨k, hk⟩ := (existential_iff_pa_certificate kInductiveDef kInductiveDef_prenexBounded).mp hh
    mInv_no_certified_k_induction_depth k hk
  let hnotStabH := PNP.ObjectLogic.not_stable heyting_doubleNeg_exists_kInductive hnotH
  ⟨heyting_doubleNeg_exists_kInductive, openHeyting_doubleNeg_exists_kInductive,
    hnotH, fun ho => hnotH ((openHeyting_provable_iff _).mp ho),
    hnotStabH, fun hs => hnotStabH ((openHeyting_provable_iff _).mp hs)⟩

/-- Capstone contrast: `Π₁⁰` safety & Cook `WP` invariant are constructively provable,
whereas `Σ₂⁰` `k`-induction existence is classically provable yet constructively unextractable. -/
theorem mInv_invariant_phase_transition [Entailment.Consistent Peano] :
    kInductive concreteLeastHit 1 ∧ (OpenHeyting ⊢ intuitionisticReading mInvSafe) ∧
    (OpenHeyting ⊢ intuitionisticReading (isInductiveInvariant wpInvDef)) ∧ (𝗜𝚺₁ ⊢ ∃¹ kInductiveDef) ∧
    (∀ k : Nat, Peano ⊬ kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) ∧ (OpenHeyting ⊬ ∃¹ intuitionisticReading kInductiveDef) :=
  ⟨mInv_one_inductive_iff_consistent.mpr inferInstance, openHeyting_mInvSafe, mInv_wpInv_conservation.2.2.2,
    isigma1_exists_kInductive, mInv_no_certified_k_induction_depth, mInv_heyting_k_induction_unextractable.2.2.2.1⟩

end PNP.UnextractableInvariants
