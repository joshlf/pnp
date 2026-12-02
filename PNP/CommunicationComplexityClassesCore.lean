/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Babai–Frankl–Simon Communication Complexity Classes, Inclusions, and Aho–Ullman–Yannakakis Collapse

This module formalizes the finite quantitative communication complexity measures and the
Babai–Frankl–Simon (`polylog n`) communication complexity class landscape studied in Göös,
Pitassi, and Watson (*Computational Complexity* 27(2):245–304, 2018,
`doi:10.1007/s00037-018-0166-6`):

1. **Finite Quantitative Communication Measures:**
   - Deterministic protocols (`HasCCCost`), `1`- and `0`-monochromatic rectangle covers
     (`HasN1Cost`, `HasN0Cost`), disjoint unambiguous `1`- and `0`-monochromatic rectangle
     partitions (`HasU1Cost`, `HasU0Cost`), public-coin randomized protocols (`HasZPPCost`,
     `HasRPCost`, `HasCoRPCost`, `HasBPPCost`), interactive Merlin–Arthur and Arthur–Merlin
     protocols (`HasMACost`, `HasAMCost`), and two-level alternating protocol/rectangle
     hierarchies (`HasSigma2Cost`, `HasPi2Cost`).
2. **Aho–Ullman–Yannakakis (1983) / Lovász–Saks Deterministic Collapse:**
   - Proves `aho_ullman_yannakakis_collapse`: if `f : X → Y → Bool` admits a `1`-monochromatic
     rectangle cover of size `≤ 2 ^ c₁` and a `0`-monochromatic rectangle cover of size `≤ 2 ^ c₀`,
     then `HasCCCost f ((c₀ + 1) * (c₁ + 2))`.
3. **Elementary Majority Amplification, Babai's `MA ⊆ AM`, Newman Randomness Reduction, and
   Sipser–Gács–Lautemann:**
   - Proves pure natural-number majority amplification (`majority_amp_two_pow`) via the exact
     quadratic identity `9 * B * G ≤ 2 * R ^ 2` and `2 * 8 ^ 6 ≤ 9 ^ 6`.
   - Deduces Babai's `hasMA_to_hasAM` (`MA(f) ≤ (m, c) → AM(f) ≤ (m, 12 * (m + 2) * c)`).
   - Proves Newman's randomness-reduction theorem (`newman_sample_exists`, `hasAM_newman`) reducing
     any finite public-coin space `Fin R` to `O(log |X| + log |Y|)` random strings.
   - Proves `hasAM_to_hasPi2` (`AM ⊆ Π₂`) and `hasMA_to_hasSigma2` (`MA ⊆ Σ₂`).
4. **Babai–Frankl–Simon `polylog(n)` Classes & Fundamental Collapse:**
   - Defines `CommFamily`, `PartialCommFamily`, `PolylogCost`, and the classes `InPcc`, `InUPcc`,
     `InCoUPcc`, `InNPcc`, `InCoNPcc`, `InZPPcc`, `InRPcc`, `InCoRPcc`, `InBPPcc`, `InMAcc`,
     `InAMcc`, `InSigma2cc`, `InPi2cc`.
   - Proves every classical inclusion chain
     `P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ⊆ BPP^{cc} ⊆ MA^{cc} ⊆ AM^{cc} ⊆ Π₂^{cc}`,
     `P^{cc} ⊆ UP^{cc} ⊆ NP^{cc} ⊆ MA^{cc} ⊆ Σ₂^{cc} ∩ Π₂^{cc}`, and the exact collapse
     `P^{cc} = NP^{cc} ∩ coNP^{cc}` (`pcc_eq_npcc_inter_conpcc`).

## References

- László Babai, Peter Frankl, and Janos Simon (1986), *Complexity classes in communication
  complexity theory*, 27th IEEE FOCS, pp. 337–347.
- Alfred V. Aho, Jeffrey D. Ullman, and Mihalis Yannakakis (1983), *On notions of information
  transfer in VLSI circuits*, 15th ACM STOC, pp. 133–139.
- Ilan Newman (1991), *Private vs. common random bits in communication complexity*,
  Information Processing Letters 39(2):67–71.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *The landscape of communication
  complexity classes*, *Computational Complexity* 27(2):245–304,
  `doi:10.1007/s00037-018-0166-6`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CommunicationComplexityClassesCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  detComm_to_rectPartition)

/-! ## Section 1: Monochromatic Rectangle Covers, Partitions, and Finite Communication Measures -/

/-- A combinatorial rectangle `A × B` inside `X × Y` given by Boolean indicator functions. -/
structure BoolRect (X Y : Type) where
  -- Alice-side membership predicate.
  A : X → Bool
  -- Bob-side membership predicate.
  B : Y → Bool

/-- Membership test `(x, y) ∈ R` for a `BoolRect`. -/
def BoolRect.mem {X Y : Type} (R : BoolRect X Y) (x : X) (y : Y) : Bool :=
  R.A x && R.B y

/-- Predicate asserting that every pair in `R` evaluates `f` to `b`. -/
def BoolRect.IsMonochromatic {X Y : Type} (R : BoolRect X Y) (f : X → Y → Bool) (b : Bool) : Prop :=
  ∀ x y, R.mem x y = true → f x y = b

/-- A `b`-monochromatic rectangle cover of `f⁻¹(b)`. -/
structure MonoRectCover {X Y : Type} (f : X → Y → Bool) (b : Bool) where
  -- List of covering rectangles.
  rects : List (BoolRect X Y)
  -- Every rectangle in the cover is `b`-monochromatic for `f`.
  mono : ∀ r ∈ rects, r.IsMonochromatic f b
  -- Every input `(x, y)` with `f x y = b` lies in at least one covering rectangle.
  covers : ∀ x y, f x y = b → ∃ r ∈ rects, r.mem x y = true

/-- Number of rectangles in a monochromatic rectangle cover. -/
def MonoRectCover.size {X Y : Type} {f : X → Y → Bool} {b : Bool}
    (C : MonoRectCover f b) : Nat :=
  C.rects.length

/-- A disjoint `b`-monochromatic rectangle partition of `f⁻¹(b)` (unambiguous cover). -/
structure UnambigRectPartition {X Y : Type} (f : X → Y → Bool) (b : Bool) extends
    MonoRectCover f b where
  -- Distinct entries in `rects` are pairwise disjoint.
  disjoint : ∀ (i j : Nat) (hi : i < rects.length) (hj : j < rects.length),
    i ≠ j → ∀ x y, (rects[i]'hi).mem x y = true → (rects[j]'hj).mem x y = false

/-- Nondeterministic `1`-communication complexity bound `N¹(f) ≤ c`: there exists a
`1`-monochromatic rectangle cover of `f` of size at most `2 ^ c`. -/
def HasN1Cost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ C : MonoRectCover f true, C.size ≤ 2 ^ c

/-- Co-nondeterministic `0`-communication complexity bound `N⁰(f) ≤ c`: there exists a
`0`-monochromatic rectangle cover of `f` of size at most `2 ^ c`. -/
def HasN0Cost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ C : MonoRectCover f false, C.size ≤ 2 ^ c

/-- Unambiguous `1`-communication complexity bound `U¹(f) ≤ c`: there exists a pairwise-disjoint
`1`-monochromatic rectangle partition of `f⁻¹(true)` of size at most `2 ^ c`. -/
def HasU1Cost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : UnambigRectPartition f true, P.size ≤ 2 ^ c

/-- Unambiguous `0`-communication complexity bound `U⁰(f) ≤ c`: there exists a pairwise-disjoint
`0`-monochromatic rectangle partition of `f⁻¹(false)` of size at most `2 ^ c`. -/
def HasU0Cost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : UnambigRectPartition f false, P.size ≤ 2 ^ c

/-- Negation of a two-party Boolean function. -/
def negFn {X Y : Type} (f : X → Y → Bool) : X → Y → Bool :=
  fun x y => !f x y

/-- `N⁰(f) ≤ c` is identical to `N¹(¬f) ≤ c`. -/
theorem hasN0Cost_iff_hasN1Cost_neg {X Y : Type} (f : X → Y → Bool) (c : Nat) :
    HasN0Cost f c ↔ HasN1Cost (negFn f) c := by
  constructor
  · rintro ⟨C, hsz⟩
    refine ⟨{
      rects := C.rects
      mono := fun r hr x y hm => by simp [negFn, C.mono r hr x y hm]
      covers := fun x y hf => C.covers x y (by simpa [negFn] using hf)
    }, hsz⟩
  · rintro ⟨C, hsz⟩
    refine ⟨{
      rects := C.rects
      mono := fun r hr x y hm => by
        have h := C.mono r hr x y hm
        simpa [negFn] using h
      covers := fun x y hf => C.covers x y (by simp [negFn, hf])
    }, hsz⟩

/-- `U⁰(f) ≤ c` is identical to `U¹(¬f) ≤ c`. -/
theorem hasU0Cost_iff_hasU1Cost_neg {X Y : Type} (f : X → Y → Bool) (c : Nat) :
    HasU0Cost f c ↔ HasU1Cost (negFn f) c := by
  constructor
  · rintro ⟨P, hsz⟩
    refine ⟨{
      rects := P.rects
      mono := fun r hr x y hm => by simp [negFn, P.mono r hr x y hm]
      covers := fun x y hf => P.covers x y (by simpa [negFn] using hf)
      disjoint := P.disjoint
    }, hsz⟩
  · rintro ⟨P, hsz⟩
    refine ⟨{
      rects := P.rects
      mono := fun r hr x y hm => by
        have h := P.mono r hr x y hm
        simpa [negFn] using h
      covers := fun x y hf => P.covers x y (by simp [negFn, hf])
      disjoint := P.disjoint
    }, hsz⟩

/-- Public-coin randomized two-party communication protocol with `R > 0` equally likely random
strings and worst-case communication cost at most `cost`. -/
structure PubRandProtocol (X Y α : Type) where
  -- Number of public random outcomes (`0 < R`).
  R : Nat
  -- Witness that the random sample space is nonempty.
  hR : 0 < R
  -- Deterministic protocol executed on public random outcome `r : Fin R`.
  prot : Fin R → DetCommProtocol X Y α
  -- Worst-case communication cost bound across all random outcomes.
  cost : Nat
  -- Every deterministic branch has cost at most `cost`.
  cost_le : ∀ r : Fin R, (prot r).ccCost ≤ cost

/-- Number of random outcomes in `Fin R` satisfying a Boolean predicate `p`. -/
def countFin {R : Nat} (p : Fin R → Bool) : Nat :=
  (Finset.univ.filter fun r : Fin R => p r = true).card

/-- Zero-error randomized communication complexity bound `ZPP(f) ≤ c`: a public-coin protocol
outputting `Option Bool` that never errs and aborts (`none`) on at most `1 / 2` of outcomes. -/
def HasZPPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ π : PubRandProtocol X Y (Option Bool),
    π.cost ≤ c ∧
    (∀ r x y b, (π.prot r).eval x y = some b → b = f x y) ∧
    (∀ x y, 2 * countFin (fun r => ((π.prot r).eval x y).isNone) ≤ π.R)

/-- One-sided-error randomized communication bound `RP(f) ≤ c` (never accepts `0`-inputs, accepts
`1`-inputs with probability at least `2 / 3`). -/
def HasRPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ π : PubRandProtocol X Y Bool,
    π.cost ≤ c ∧
    (∀ x y, f x y = false → ∀ r, (π.prot r).eval x y = false) ∧
    (∀ x y, f x y = true → 2 * π.R ≤ 3 * countFin (fun r => (π.prot r).eval x y))

/-- Co-one-sided-error randomized communication bound `coRP(f) ≤ c` (always accepts `1`-inputs,
accepts `0`-inputs with probability at most `1 / 3`). -/
def HasCoRPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ π : PubRandProtocol X Y Bool,
    π.cost ≤ c ∧
    (∀ x y, f x y = true → ∀ r, (π.prot r).eval x y = true) ∧
    (∀ x y, f x y = false → 3 * countFin (fun r => (π.prot r).eval x y) ≤ π.R)

/-- Bounded-error public-coin randomized communication bound `R_{1/3}(f) ≤ c` (error at most `1/3`
on every input). -/
def HasBPPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ π : PubRandProtocol X Y Bool,
    π.cost ≤ c ∧
    ∀ x y, 3 * countFin (fun r => (π.prot r).eval x y != f x y) ≤ π.R

/-- Merlin–Arthur communication bound `MA(f) ≤ (m, c)`: Merlin sends an `m`-bit witness
`w : Fin (2 ^ m)` before Arthur's public coins `r : Fin R`, followed by a `≤ c`-bit protocol. -/
def HasMACost {X Y : Type} (f : X → Y → Bool) (m c : Nat) : Prop :=
  ∃ (R : Nat) (_hR : 0 < R) (prot : Fin (2 ^ m) → Fin R → DetCommProtocol X Y Bool),
    (∀ w r, (prot w r).ccCost ≤ c) ∧
    (∀ x y, f x y = true → ∃ w : Fin (2 ^ m),
      2 * R ≤ 3 * countFin (fun r => (prot w r).eval x y)) ∧
    (∀ x y, f x y = false → ∀ w : Fin (2 ^ m),
      3 * countFin (fun r => (prot w r).eval x y) ≤ R)

/-- Arthur–Merlin communication bound `AM(f) ≤ (m, c)`: Arthur reveals public coins `r : Fin R`,
then Merlin sends an `m`-bit witness `w : Fin (2 ^ m)` checked by a `≤ c`-bit protocol. -/
def HasAMCost {X Y : Type} (f : X → Y → Bool) (m c : Nat) : Prop :=
  ∃ (R : Nat) (_hR : 0 < R) (prot : Fin R → Fin (2 ^ m) → DetCommProtocol X Y Bool),
    (∀ r w, (prot r w).ccCost ≤ c) ∧
    (∀ x y, f x y = true →
      2 * R ≤ 3 * countFin (fun r => decide (∃ w : Fin (2 ^ m), (prot r w).eval x y = true))) ∧
    (∀ x y, f x y = false →
      3 * countFin (fun r => decide (∃ w : Fin (2 ^ m), (prot r w).eval x y = true)) ≤ R)

/-- Two-level `Σ₂` communication bound: `f x y = true ↔ ∃ u : Fin (2 ^ a), ∀ v : Fin (2 ^ b),
(prot u v).eval x y = true` with every protocol costing at most `c` bits. -/
def HasSigma2Cost {X Y : Type} (f : X → Y → Bool) (a b c : Nat) : Prop :=
  ∃ prot : Fin (2 ^ a) → Fin (2 ^ b) → DetCommProtocol X Y Bool,
    (∀ u v, (prot u v).ccCost ≤ c) ∧
    ∀ x y, f x y = true ↔ ∃ u : Fin (2 ^ a), ∀ v : Fin (2 ^ b), (prot u v).eval x y = true

/-- Two-level `Π₂` communication bound: `f x y = true ↔ ∀ u : Fin (2 ^ a), ∃ v : Fin (2 ^ b),
(prot u v).eval x y = true` with every protocol costing at most `c` bits. -/
def HasPi2Cost {X Y : Type} (f : X → Y → Bool) (a b c : Nat) : Prop :=
  ∃ prot : Fin (2 ^ a) → Fin (2 ^ b) → DetCommProtocol X Y Bool,
    (∀ u v, (prot u v).ccCost ≤ c) ∧
    ∀ x y, f x y = true ↔ ∀ u : Fin (2 ^ a), ∃ v : Fin (2 ^ b), (prot u v).eval x y = true

/-! ## Section 2: Protocol Combinators and Elementary Inclusions -/

/-- Map the output of a deterministic communication protocol through a pure function `h`. -/
def protMapOut {X Y α β : Type} (h : α → β) :
    DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf a => .leaf (h a)
  | .alice f l r => .alice f (protMapOut h l) (protMapOut h r)
  | .bob g l r => .bob g (protMapOut h l) (protMapOut h r)

/-- `protMapOut` evaluates by composing `h` with `DetCommProtocol.eval`. -/
theorem protMapOut_eval {X Y α β : Type} (h : α → β) :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y), (protMapOut h π).eval x y = h (π.eval x y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      dsimp only [protMapOut, DetCommProtocol.eval]
      cases f x <;> simp [protMapOut_eval h]
  | .bob g l r, x, y => by
      dsimp only [protMapOut, DetCommProtocol.eval]
      cases g y <;> simp [protMapOut_eval h]

/-- `protMapOut` preserves communication cost exactly. -/
theorem protMapOut_ccCost {X Y α β : Type} (h : α → β) :
    ∀ (π : DetCommProtocol X Y α), (protMapOut h π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      dsimp only [protMapOut, DetCommProtocol.ccCost]
      rw [protMapOut_ccCost h l, protMapOut_ccCost h r]
  | .bob _ l r => by
      dsimp only [protMapOut, DetCommProtocol.ccCost]
      rw [protMapOut_ccCost h l, protMapOut_ccCost h r]

/-- Sequentially compose `π₁` with a continuation `cont` depending on `π₁`'s output. -/
def protBind {X Y α β : Type} :
    DetCommProtocol X Y α → (α → DetCommProtocol X Y β) → DetCommProtocol X Y β
  | .leaf a, cont => cont a
  | .alice f l r, cont => .alice f (protBind l cont) (protBind r cont)
  | .bob g l r, cont => .bob g (protBind l cont) (protBind r cont)

/-- Exact evaluation semantics of `protBind`. -/
theorem protBind_eval {X Y α β : Type} :
    ∀ (π : DetCommProtocol X Y α) (cont : α → DetCommProtocol X Y β) (x : X) (y : Y),
      (protBind π cont).eval x y = (cont (π.eval x y)).eval x y
  | .leaf _, _, _, _ => rfl
  | .alice f l r, cont, x, y => by
      dsimp only [protBind, DetCommProtocol.eval]
      cases f x <;> simp [protBind_eval]
  | .bob g l r, cont, x, y => by
      dsimp only [protBind, DetCommProtocol.eval]
      cases g y <;> simp [protBind_eval]

/-- Additive communication cost bound for `protBind`. -/
theorem protBind_ccCost_le {X Y α β : Type} (k : Nat) :
    ∀ (π : DetCommProtocol X Y α) (cont : α → DetCommProtocol X Y β),
      (∀ a, (cont a).ccCost ≤ k) → (protBind π cont).ccCost ≤ π.ccCost + k
  | .leaf a, cont, hk => by simpa [protBind, DetCommProtocol.ccCost] using hk a
  | .alice _ l r, cont, hk => by
      dsimp only [protBind, DetCommProtocol.ccCost]
      have hl := protBind_ccCost_le k l cont hk
      have hr := protBind_ccCost_le k r cont hk
      omega
  | .bob _ l r, cont, hk => by
      dsimp only [protBind, DetCommProtocol.ccCost]
      have hl := protBind_ccCost_le k l cont hk
      have hr := protBind_ccCost_le k r cont hk
      omega

/-- Run a list of Boolean protocols sequentially and aggregate their outputs via `acc`. -/
def runProtocolList {X Y α : Type} :
    List (DetCommProtocol X Y Bool) → (List Bool → α) → DetCommProtocol X Y α
  | [], f => .leaf (f [])
  | p :: ps, f => protBind p fun b => runProtocolList ps fun bs => f (b :: bs)

/-- Exact evaluation semantics of `runProtocolList`. -/
theorem runProtocolList_eval {X Y α : Type} :
    ∀ (ps : List (DetCommProtocol X Y Bool)) (f : List Bool → α) (x : X) (y : Y),
      (runProtocolList ps f).eval x y = f (ps.map fun p => p.eval x y)
  | [], _, _, _ => rfl
  | p :: ps, f, x, y => by
      dsimp only [runProtocolList]
      rw [protBind_eval, runProtocolList_eval]
      rfl

/-- Communication cost upper bound for `runProtocolList`. -/
theorem runProtocolList_ccCost_le {X Y α : Type} (c : Nat) :
    ∀ (ps : List (DetCommProtocol X Y Bool)) (f : List Bool → α),
      (∀ p ∈ ps, p.ccCost ≤ c) → (runProtocolList ps f).ccCost ≤ ps.length * c
  | [], _, _ => by simp [runProtocolList, DetCommProtocol.ccCost]
  | p :: ps, f, hps => by
      dsimp only [runProtocolList]
      have hp := hps p List.mem_cons_self
      have hrest : ∀ b, (runProtocolList ps fun bs => f (b :: bs)).ccCost ≤ ps.length * c :=
        fun b => runProtocolList_ccCost_le c ps (fun bs => f (b :: bs)) fun q hq =>
          hps q (List.mem_cons_of_mem p hq)
      have hb := protBind_ccCost_le (ps.length * c) p _ hrest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Protocol testing membership in a single rectangle `R` in `2` bits (Alice sends `R.A x`,
Bob sends `R.B y`). -/
def rectTestProtocol {X Y : Type} (R : BoolRect X Y) : DetCommProtocol X Y Bool :=
  .alice R.A (.leaf false) (.bob R.B (.leaf false) (.leaf true))

/-- `rectTestProtocol R` computes `R.mem x y` exactly and has cost `2`. -/
theorem rectTestProtocol_spec {X Y : Type} (R : BoolRect X Y) :
    (rectTestProtocol R).ccCost ≤ 2 ∧
    ∀ x y, (rectTestProtocol R).eval x y = R.mem x y := by
  refine ⟨by simp [rectTestProtocol, DetCommProtocol.ccCost], fun x y => ?_⟩
  dsimp only [rectTestProtocol, DetCommProtocol.eval, BoolRect.mem]
  cases R.A x <;> cases R.B y <;> rfl

/-- Alice transmits a `b`-bit integer `idxOf x : Fin (2 ^ b)` to Bob in `b` bits and then
continues with `cont (idxOf x)`. -/
def sendFinAlice {X Y α : Type} :
    (b : Nat) → (X → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | b + 1, idxOf, cont =>
      .alice (fun x => decide (2 ^ b ≤ (idxOf x).val))
        (sendFinAlice b
          (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
            split_ifs with h
            · exact h
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩))
        (sendFinAlice b
          (fun x => ⟨if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0, by
            split_ifs with h
            · have hlt := (idxOf x).isLt
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨2 ^ b + lo.val, by
            have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
            have := lo.isLt; omega⟩))

/-- Exact evaluation semantics of `sendFinAlice`. -/
theorem sendFinAlice_eval {X Y α : Type} :
    ∀ (b : Nat) (idxOf : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (sendFinAlice b idxOf cont).eval x y = (cont (idxOf x)).eval x y
  | 0, idxOf, cont, x, y => by
      have h0 : idxOf x = ⟨0, by decide⟩ := Fin.ext (by have := (idxOf x).isLt; omega)
      simp [sendFinAlice, h0]
  | b + 1, idxOf, cont, x, y => by
      dsimp only [sendFinAlice, DetCommProtocol.eval]
      by_cases hge : 2 ^ b ≤ (idxOf x).val
      · simp only [hge, decide_true, ↓reduceIte]
        rw [sendFinAlice_eval b]
        have heq : (⟨2 ^ b + (if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0),
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have := (idxOf x).isLt
               split_ifs
               omega⟩ :
            Fin (2 ^ (b + 1))) = idxOf x := by
          apply Fin.ext; simp only [hge, ↓reduceIte]; omega
        rw [heq]
      · have hlt : (idxOf x).val < 2 ^ b := by omega
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [sendFinAlice_eval b]
        have heq : (⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0,
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have hp : 0 < 2 ^ b := Nat.one_le_two_pow
               split_ifs
               omega⟩ : Fin (2 ^ (b + 1))) = idxOf x := by
          apply Fin.ext; simp [hlt]
        rw [heq]

/-- Communication cost bound for `sendFinAlice`. -/
theorem sendFinAlice_ccCost_le {X Y α : Type} (k : Nat) :
    ∀ (b : Nat) (idxOf : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α),
      (∀ v, (cont v).ccCost ≤ k) → (sendFinAlice b idxOf cont).ccCost ≤ b + k
  | 0, _, cont, hk => by simpa [sendFinAlice] using hk ⟨0, by decide⟩
  | b + 1, idxOf, cont, hk => by
      dsimp only [sendFinAlice, DetCommProtocol.ccCost]
      have hle : max
          (sendFinAlice b (fun x => ⟨if (idxOf x).val < 2 ^ b then (idxOf x).val else 0, by
            split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
              (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)).ccCost
          (sendFinAlice b (fun x => ⟨if 2 ^ b ≤ (idxOf x).val then (idxOf x).val - 2 ^ b else 0, by
            split_ifs with h
            · have hlt := (idxOf x).isLt
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            · exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨2 ^ b + lo.val, by
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              have := lo.isLt; omega⟩)).ccCost ≤ b + k :=
        max_le
          (sendFinAlice_ccCost_le k b _ _ (fun lo => hk _))
          (sendFinAlice_ccCost_le k b _ _ (fun lo => hk _))
      omega

/-- Bob transmits a `b`-bit integer `idxOf y : Fin (2 ^ b)` to Alice in `b` bits and then
continues with `cont (idxOf y)`. -/
def sendFinBob {X Y α : Type} :
    (b : Nat) → (Y → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | b + 1, idxOf, cont =>
      .bob (fun y => decide (2 ^ b ≤ (idxOf y).val))
        (sendFinBob b
          (fun y => ⟨if (idxOf y).val < 2 ^ b then (idxOf y).val else 0, by
            split_ifs with h
            · exact h
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩))
        (sendFinBob b
          (fun y => ⟨if 2 ^ b ≤ (idxOf y).val then (idxOf y).val - 2 ^ b else 0, by
            split_ifs with h
            · have hlt := (idxOf y).isLt
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨2 ^ b + lo.val, by
            have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
            have := lo.isLt; omega⟩))

/-- Exact evaluation semantics of `sendFinBob`. -/
theorem sendFinBob_eval {X Y α : Type} :
    ∀ (b : Nat) (idxOf : Y → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (sendFinBob b idxOf cont).eval x y = (cont (idxOf y)).eval x y
  | 0, idxOf, cont, x, y => by
      have h0 : idxOf y = ⟨0, by decide⟩ := Fin.ext (by have := (idxOf y).isLt; omega)
      simp [sendFinBob, h0]
  | b + 1, idxOf, cont, x, y => by
      dsimp only [sendFinBob, DetCommProtocol.eval]
      by_cases hge : 2 ^ b ≤ (idxOf y).val
      · simp only [hge, decide_true, ↓reduceIte]
        rw [sendFinBob_eval b]
        have heq : (⟨2 ^ b + (if 2 ^ b ≤ (idxOf y).val then (idxOf y).val - 2 ^ b else 0),
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have := (idxOf y).isLt
               split_ifs
               omega⟩ :
            Fin (2 ^ (b + 1))) = idxOf y := by
          apply Fin.ext; simp only [hge, ↓reduceIte]; omega
        rw [heq]
      · have hlt : (idxOf y).val < 2 ^ b := by omega
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [sendFinBob_eval b]
        have heq : (⟨if (idxOf y).val < 2 ^ b then (idxOf y).val else 0,
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have hp : 0 < 2 ^ b := Nat.one_le_two_pow
               split_ifs
               omega⟩ : Fin (2 ^ (b + 1))) = idxOf y := by
          apply Fin.ext; simp [hlt]
        rw [heq]

/-- Communication cost bound for `sendFinBob`. -/
theorem sendFinBob_ccCost_le {X Y α : Type} (k : Nat) :
    ∀ (b : Nat) (idxOf : Y → Fin (2 ^ b)) (cont : Fin (2 ^ b) → DetCommProtocol X Y α),
      (∀ v, (cont v).ccCost ≤ k) → (sendFinBob b idxOf cont).ccCost ≤ b + k
  | 0, _, cont, hk => by simpa [sendFinBob] using hk ⟨0, by decide⟩
  | b + 1, idxOf, cont, hk => by
      dsimp only [sendFinBob, DetCommProtocol.ccCost]
      have hle : max
          (sendFinBob b (fun y => ⟨if (idxOf y).val < 2 ^ b then (idxOf y).val else 0, by
            split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
              (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)).ccCost
          (sendFinBob b (fun y => ⟨if 2 ^ b ≤ (idxOf y).val then (idxOf y).val - 2 ^ b else 0, by
            split_ifs with h
            · have hlt := (idxOf y).isLt
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            · exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨2 ^ b + lo.val, by
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              have := lo.isLt; omega⟩)).ccCost ≤ b + k :=
        max_le
          (sendFinBob_ccCost_le k b _ _ (fun lo => hk _))
          (sendFinBob_ccCost_le k b _ _ (fun lo => hk _))
      omega

/-- Helper lemma: complement counting on `Fin R`. -/
theorem countFin_add_countFin_not {R : Nat} (p : Fin R → Bool) :
    countFin p + countFin (fun r => !p r) = R := by
  classical
  dsimp only [countFin]
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin R => p r = true)
      (Finset.univ.filter fun r : Fin R => (!p r) = true) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    rw [h1] at h2
    cases h2
  have hunion :
      (Finset.univ.filter fun r : Fin R => p r = true) ∪
      (Finset.univ.filter fun r : Fin R => (!p r) = true) = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p r <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `countFin` under pointwise implication. -/
theorem countFin_le_of_imp {R : Nat} {p q : Fin R → Bool}
    (h : ∀ r, p r = true → q r = true) : countFin p ≤ countFin q := by
  dsimp only [countFin]
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact h r hr

/-- Every `c`-bit deterministic protocol computing `f` yields a disjoint `b`-monochromatic
rectangle partition of `f⁻¹(b)` of size at most `2 ^ c`. -/
theorem detComm_to_unambigRectPartition {X Y : Type} {f : X → Y → Bool} {c : Nat} (b : Bool)
    (hcc : HasCCCost f c) : ∃ P : UnambigRectPartition f b, P.size ≤ 2 ^ c := by
  obtain ⟨π, hcost, hcomp⟩ := hcc
  let P0 : MonoRectPartition f := detComm_to_rectPartition π hcomp
  let filtered := P0.parts.filter fun rc => rc.val == b
  have hsub_len : filtered.length ≤ P0.size := List.length_filter_le _ _
  have hP0_sz : P0.size ≤ 2 ^ c := by
    have h1 : P0.size ≤ 2 ^ π.ccCost := by
      dsimp only [P0]
      rw [PNP.DeterministicQueryLiftingCore.detComm_to_rectPartition_size]
      exact π.leafCount_le_two_pow_ccCost
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) hcost)
  let rects : List (BoolRect X Y) := filtered.map fun rc => { A := rc.A, B := rc.B }
  have hdisj : ∀ (i j : Nat) (hi : i < rects.length) (hj : j < rects.length),
      i ≠ j → ∀ x y, (rects[i]'hi).mem x y = true → (rects[j]'hj).mem x y = false := by
    intro i j hi hj hne x y hmi
    by_contra hmj
    have hmj' : (rects[j]'hj).mem x y = true := Bool.eq_true_of_not_eq_false hmj
    have hfi : i < filtered.length := by simpa [rects] using hi
    have hfj : j < filtered.length := by simpa [rects] using hj
    have hmem_filt : ∀ (l : List (MonoRect X Y Bool)) (p : MonoRect X Y Bool → Bool)
        (k₁ k₂ : Nat) (hk₁ : k₁ < (l.filter p).length) (hk₂ : k₂ < (l.filter p).length),
        k₁ ≠ k₂ →
        ∃ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
          a ≠ b ∧ l[a]'ha = (l.filter p).get ⟨k₁, hk₁⟩ ∧ l[b]'hb = (l.filter p).get ⟨k₂, hk₂⟩ := by
      intro l p
      induction l with
      | nil =>
          intro k₁ _ hk₁
          simp at hk₁
      | cons hd tl ih =>
          intro k₁ k₂ hk₁ hk₂ hne'
          cases hp : p hd with
          | false =>
              have hk₁' : k₁ < (tl.filter p).length := by simpa [List.filter_cons, hp] using hk₁
              have hk₂' : k₂ < (tl.filter p).length := by simpa [List.filter_cons, hp] using hk₂
              obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ := ih k₁ k₂ hk₁' hk₂' hne'
              refine ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
              · simpa [List.filter_cons, hp] using heqa
              · simpa [List.filter_cons, hp] using heqb
          | true =>
              cases k₁ with
              | zero =>
                  cases k₂ with
                  | zero => exact absurd rfl hne'
                  | succ k₂' =>
                      have hk₂' : k₂' < (tl.filter p).length := by
                        simpa [List.filter_cons, hp, List.length_cons] using hk₂
                      have hmem2 : (tl.filter p).get ⟨k₂', hk₂'⟩ ∈ tl :=
                        (List.mem_filter.mp (List.get_mem _ _)).1
                      obtain ⟨b, hb, hbeq⟩ := List.mem_iff_getElem.mp hmem2
                      refine ⟨0, b + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
                      · simp [List.filter_cons, hp]
                      · simpa [List.filter_cons, hp] using hbeq
              | succ k₁' =>
                  cases k₂ with
                  | zero =>
                      have hk₁' : k₁' < (tl.filter p).length := by
                        simpa [List.filter_cons, hp, List.length_cons] using hk₁
                      have hmem1 : (tl.filter p).get ⟨k₁', hk₁'⟩ ∈ tl :=
                        (List.mem_filter.mp (List.get_mem _ _)).1
                      obtain ⟨a, ha, haeq⟩ := List.mem_iff_getElem.mp hmem1
                      refine ⟨a + 1, 0, Nat.succ_lt_succ ha, Nat.zero_lt_succ _, by omega, ?_, ?_⟩
                      · simpa [List.filter_cons, hp] using haeq
                      · simp [List.filter_cons, hp]
                  | succ k₂' =>
                      have hk₁' : k₁' < (tl.filter p).length := by
                        simpa [List.filter_cons, hp, List.length_cons] using hk₁
                      have hk₂' : k₂' < (tl.filter p).length := by
                        simpa [List.filter_cons, hp, List.length_cons] using hk₂
                      obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ :=
                        ih k₁' k₂' hk₁' hk₂' (by omega)
                      refine ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
                      · simpa [List.filter_cons, hp] using heqa
                      · simpa [List.filter_cons, hp] using heqb
    obtain ⟨a, b', ha, hb', hab, heqa, heqb⟩ :=
      hmem_filt P0.parts (fun rc => rc.val == b) i j hfi hfj hne
    have hma : (P0.parts[a]'ha).mem x y = true := by
      have : (rects[i]'hi).mem x y = (filtered.get ⟨i, hfi⟩).mem x y := by
        simp [rects, BoolRect.mem, MonoRect.mem]
      rw [heqa, ← this]; exact hmi
    have hmb : (P0.parts[b']'hb').mem x y = true := by
      have : (rects[j]'hj).mem x y = (filtered.get ⟨j, hfj⟩).mem x y := by
        simp [rects, BoolRect.mem, MonoRect.mem]
      rw [heqb, ← this]; exact hmj'
    exact P0.disjoint a b' ha hb' hab x y ⟨hma, hmb⟩
  refine ⟨{
    rects := rects
    mono := fun r hr x y hm => by
      obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hr
      have ⟨hrc_in, hrc_val⟩ := List.mem_filter.mp hrc
      have hval : rc.val = b := eq_of_beq hrc_val
      have hmono := P0.monochromatic rc hrc_in x y hm
      rw [hmono, hval]
    covers := fun x y hf => by
      obtain ⟨rc, hrc, hmem⟩ := P0.covers x y
      have hval : rc.val = b := by
        have := P0.monochromatic rc hrc x y hmem
        rw [← this, hf]
      have hrc_f : rc ∈ filtered := List.mem_filter.mpr ⟨hrc, by simp [hval]⟩
      exact ⟨{ A := rc.A, B := rc.B }, List.mem_map.mpr ⟨rc, hrc_f, rfl⟩, hmem⟩
    disjoint := hdisj
  }, by
    dsimp only [MonoRectCover.size, rects]
    rw [List.length_map]
    exact Nat.le_trans hsub_len hP0_sz⟩

/-- `D(f) ≤ c → U¹(f) ≤ c`. -/
theorem hasCC_to_hasU1 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasCCCost f c) :
    HasU1Cost f c :=
  detComm_to_unambigRectPartition true h

/-- `D(f) ≤ c → U⁰(f) ≤ c`. -/
theorem hasCC_to_hasU0 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasCCCost f c) :
    HasU0Cost f c :=
  detComm_to_unambigRectPartition false h

/-- `U¹(f) ≤ c → N¹(f) ≤ c`. -/
theorem hasU1_to_hasN1 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasU1Cost f c) :
    HasN1Cost f c := by
  obtain ⟨P, hsz⟩ := h
  exact ⟨P.toMonoRectCover, hsz⟩

/-- `U⁰(f) ≤ c → N⁰(f) ≤ c`. -/
theorem hasU0_to_hasN0 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasU0Cost f c) :
    HasN0Cost f c := by
  obtain ⟨P, hsz⟩ := h
  exact ⟨P.toMonoRectCover, hsz⟩

/-- `D(f) ≤ c → ZPP(f) ≤ c`. -/
theorem hasCC_to_hasZPP {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasCCCost f c) :
    HasZPPCost f c := by
  obtain ⟨π, hcost, hcomp⟩ := h
  refine ⟨{
    R := 1
    hR := by decide
    prot := fun _ => protMapOut some π
    cost := c
    cost_le := fun _ => by rw [protMapOut_ccCost]; exact hcost
  }, Nat.le_refl c, ?_, ?_⟩
  · intro _ x y b hb
    rw [protMapOut_eval] at hb
    cases hb
    exact hcomp x y
  · intro x y
    dsimp only
    have h0 : countFin (fun _ : Fin 1 => ((protMapOut some π).eval x y).isNone) = 0 := by
      dsimp only [countFin]
      apply Finset.card_eq_zero.mpr
      ext r
      simp [protMapOut_eval]
    omega

/-- `RP(f) ≤ c ↔ coRP(¬f) ≤ c`. -/
theorem hasRP_iff_hasCoRP_neg {X Y : Type} (f : X → Y → Bool) (c : Nat) :
    HasRPCost f c ↔ HasCoRPCost (negFn f) c := by
  constructor
  · rintro ⟨π, hcost, hfalse, htrue⟩
    refine ⟨{
      R := π.R
      hR := π.hR
      prot := fun r => protMapOut (!·) (π.prot r)
      cost := π.cost
      cost_le := fun r => by rw [protMapOut_ccCost]; exact π.cost_le r
    }, hcost, ?_, ?_⟩
    · intro x y ht r
      rw [protMapOut_eval, hfalse x y (by simpa [negFn] using ht) r]; rfl
    · intro x y hf
      dsimp only
      have h1 := htrue x y (by simpa [negFn] using hf)
      have hcomp := countFin_add_countFin_not (fun r => (π.prot r).eval x y)
      have heq : countFin (fun r => (protMapOut (!·) (π.prot r)).eval x y) =
          countFin (fun r => !(π.prot r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, protMapOut_eval]
      rw [heq]; omega
  · rintro ⟨π, hcost, htrue, hfalse⟩
    refine ⟨{
      R := π.R
      hR := π.hR
      prot := fun r => protMapOut (!·) (π.prot r)
      cost := π.cost
      cost_le := fun r => by rw [protMapOut_ccCost]; exact π.cost_le r
    }, hcost, ?_, ?_⟩
    · intro x y hf r
      rw [protMapOut_eval, htrue x y (by simp [negFn, hf]) r]; rfl
    · intro x y ht
      dsimp only
      have h1 := hfalse x y (by simp [negFn, ht])
      have hcomp := countFin_add_countFin_not (fun r => (π.prot r).eval x y)
      have heq : countFin (fun r => (protMapOut (!·) (π.prot r)).eval x y) =
          countFin (fun r => !(π.prot r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, protMapOut_eval]
      rw [heq]; omega

/-- `ZPP(f) ≤ c → RP(f) ≤ 2 * c` (repeat twice and accept iff either run returns `some true`). -/
theorem hasZPP_to_hasRP {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasZPPCost f c) :
    HasRPCost f (2 * c) := by
  obtain ⟨π, hcost, hsound, habort⟩ := h
  have hR2 : 0 < π.R * π.R := Nat.mul_pos π.hR π.hR
  let split : Fin (π.R * π.R) → Fin π.R × Fin π.R := fun idx =>
    (⟨idx.val / π.R, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % π.R, Nat.mod_lt _ π.hR⟩)
  let prot2 : Fin (π.R * π.R) → DetCommProtocol X Y Bool := fun idx =>
    let p := split idx
    protBind (π.prot p.1) fun o1 =>
      protMapOut (fun o2 => (o1 == some true) || (o2 == some true)) (π.prot p.2)
  refine ⟨{
    R := π.R * π.R
    hR := hR2
    prot := prot2
    cost := 2 * c
    cost_le := fun idx => by
      dsimp only [prot2]
      have h1 := protBind_ccCost_le c (π.prot (split idx).1)
        (fun o1 => protMapOut (fun o2 => (o1 == some true) || (o2 == some true))
          (π.prot (split idx).2))
        (fun _ => by rw [protMapOut_ccCost]; exact Nat.le_trans (π.cost_le _) hcost)
      have h2 := Nat.le_trans (π.cost_le (split idx).1) hcost
      omega
  }, Nat.le_refl _, ?_, ?_⟩
  · intro x y hf idx
    dsimp only [prot2]
    rw [protBind_eval, protMapOut_eval]
    have hne1 : (π.prot (split idx).1).eval x y ≠ some true := fun h1 => by
      have := hsound _ x y true h1
      rw [hf] at this; cases this
    have hne2 : (π.prot (split idx).2).eval x y ≠ some true := fun h2 => by
      have := hsound _ x y true h2
      rw [hf] at this; cases this
    simp [hne1, hne2]
  · intro x y ht
    let bad := Finset.univ.filter fun r : Fin π.R => ((π.prot r).eval x y).isNone = true
    have hbad_le : 2 * bad.card ≤ π.R := habort x y
    have hfail_sub : (Finset.univ.filter fun idx : Fin (π.R * π.R) =>
        (!(prot2 idx).eval x y) = true).card ≤ bad.card * bad.card := by
      have hinj : Function.Injective split := by
        intro a b hab
        apply Fin.ext
        have h1 : a.val / π.R = b.val / π.R := congrArg (fun p => p.1.val) hab
        have h2 : a.val % π.R = b.val % π.R := congrArg (fun p => p.2.val) hab
        have ha := Nat.div_add_mod a.val π.R
        have hb := Nat.div_add_mod b.val π.R
        rw [← ha, ← hb, h1, h2]
      calc (Finset.univ.filter fun idx : Fin (π.R * π.R) =>
              (!(prot2 idx).eval x y) = true).card
          = ((Finset.univ.filter fun idx : Fin (π.R * π.R) =>
              (!(prot2 idx).eval x y) = true).image split).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (bad ×ˢ bad).card := by
            apply Finset.card_le_card
            intro p hp
            obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
            have hfalse : (prot2 idx).eval x y = false := by
              have h' := (Finset.mem_filter.mp hidx).2
              cases hval : (prot2 idx).eval x y <;> simp [hval] at h' ⊢
            dsimp only [prot2] at hfalse
            rw [protBind_eval, protMapOut_eval] at hfalse
            have hboth := Bool.or_eq_false_iff.mp hfalse
            have hnone : ∀ r : Fin π.R, ((π.prot r).eval x y == some true) = false →
                ((π.prot r).eval x y).isNone = true := by
              intro r hr
              cases hv : (π.prot r).eval x y with
              | none => rfl
              | some b =>
                  have hbt : b = true := (hsound r x y b hv).trans ht
                  subst hbt
                  simp [hv] at hr
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone _ hboth.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone _ hboth.2⟩⟩
        _ = bad.card * bad.card := Finset.card_product bad bad
    have hcomp_cnt := countFin_add_countFin_not (fun idx : Fin (π.R * π.R) => (prot2 idx).eval x y)
    have h4bad : 4 * (bad.card * bad.card) ≤ π.R * π.R := by
      calc 4 * (bad.card * bad.card)
          = (2 * bad.card) * (2 * bad.card) := by ring
        _ ≤ π.R * π.R := Nat.mul_le_mul hbad_le hbad_le
    dsimp only [countFin] at hcomp_cnt ⊢
    omega

/-- `ZPP(f) ≤ c → coRP(f) ≤ 2 * c`. -/
theorem hasZPP_to_hasCoRP {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasZPPCost f c) :
    HasCoRPCost f (2 * c) := by
  have hzneg : HasZPPCost (negFn f) c := by
    obtain ⟨π, hcost, hsound, habort⟩ := h
    refine ⟨{
      R := π.R
      hR := π.hR
      prot := fun r => protMapOut (Option.map (!·)) (π.prot r)
      cost := π.cost
      cost_le := fun r => by rw [protMapOut_ccCost]; exact π.cost_le r
    }, hcost, ?_, ?_⟩
    · intro r x y b hb
      rw [protMapOut_eval] at hb
      cases hv : (π.prot r).eval x y with
      | none => simp [hv] at hb
      | some b0 =>
          simp only [hv, Option.map_some, Option.some.injEq] at hb
          subst hb
          simp [negFn, hsound r x y b0 hv]
    · intro x y
      dsimp only
      have heq : countFin (fun r => ((protMapOut (Option.map (!·)) (π.prot r)).eval x y).isNone) =
          countFin (fun r => ((π.prot r).eval x y).isNone) := by
        dsimp only [countFin]; congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, protMapOut_eval]
        cases (π.prot r).eval x y <;> simp
      rw [heq]; exact habort x y
  have hrp := hasZPP_to_hasRP hzneg
  have hco := (hasRP_iff_hasCoRP_neg (negFn f) (2 * c)).mp hrp
  have hnn : negFn (negFn f) = f := by
    funext x y; simp [negFn]
  rwa [hnn] at hco

/-- `RP(f) ≤ c → BPP(f) ≤ c`. -/
theorem hasRP_to_hasBPP {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasRPCost f c) :
    HasBPPCost f c := by
  obtain ⟨π, hcost, hfalse, htrue⟩ := h
  refine ⟨π, hcost, fun x y => ?_⟩
  cases hf : f x y with
  | false =>
      have h0 : countFin (fun r => (π.prot r).eval x y != false) = 0 := by
        dsimp only [countFin]
        apply Finset.card_eq_zero.mpr
        ext r
        simp [hfalse x y hf r]
      omega
  | true =>
      have ht := htrue x y hf
      have hcomp := countFin_add_countFin_not (fun r => (π.prot r).eval x y)
      have heq : countFin (fun r => (π.prot r).eval x y != true) =
          countFin (fun r => !(π.prot r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r; cases (π.prot r).eval x y <;> simp
      rw [heq]; omega

/-- `coRP(f) ≤ c → BPP(f) ≤ c`. -/
theorem hasCoRP_to_hasBPP {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasCoRPCost f c) :
    HasBPPCost f c := by
  obtain ⟨π, hcost, htrue, hfalse⟩ := h
  refine ⟨π, hcost, fun x y => ?_⟩
  cases hf : f x y with
  | true =>
      have h0 : countFin (fun r => (π.prot r).eval x y != true) = 0 := by
        dsimp only [countFin]
        apply Finset.card_eq_zero.mpr
        ext r
        simp [htrue x y hf r]
      omega
  | false =>
      have hle := hfalse x y hf
      have heq : countFin (fun r => (π.prot r).eval x y != false) =
          countFin (fun r => (π.prot r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r; cases (π.prot r).eval x y <;> simp
      rw [heq]; exact hle

/-- `BPP(f) ≤ c` is closed under Boolean negation (`BPP(¬f) ≤ c`). -/
theorem hasBPP_neg {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasBPPCost f c) :
    HasBPPCost (negFn f) c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => protMapOut (!·) (π.prot r)
    cost := π.cost
    cost_le := fun r => by rw [protMapOut_ccCost]; exact π.cost_le r
  }, hcost, fun x y => ?_⟩
  dsimp only
  have heq : countFin (fun r => (protMapOut (!·) (π.prot r)).eval x y != negFn f x y) =
      countFin (fun r => (π.prot r).eval x y != f x y) := by
    dsimp only [countFin, negFn]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, protMapOut_eval]
    cases (π.prot r).eval x y <;> cases f x y <;> simp
  rw [heq]; exact herr x y

/-- `BPP(f) ≤ c → MA(f) ≤ (0, c)`. -/
theorem hasBPP_to_hasMA {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasBPPCost f c) :
    HasMACost f 0 c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨π.R, π.hR, fun _ r => π.prot r, fun _ r => Nat.le_trans (π.cost_le r) hcost, ?_, ?_⟩
  · intro x y ht
    refine ⟨⟨0, by decide⟩, ?_⟩
    dsimp only
    have h1 := herr x y
    rw [ht] at h1
    have hcomp := countFin_add_countFin_not (fun r => (π.prot r).eval x y)
    have heq : countFin (fun r => (π.prot r).eval x y != true) =
        countFin (fun r => !(π.prot r).eval x y) := by
      dsimp only [countFin]; congr 1; ext r; cases (π.prot r).eval x y <;> simp
    rw [heq] at h1; omega
  · intro x y hf _
    dsimp only
    have h1 := herr x y
    rw [hf] at h1
    have heq : countFin (fun r => (π.prot r).eval x y != false) =
        countFin (fun r => (π.prot r).eval x y) := by
      dsimp only [countFin]; congr 1; ext r; cases (π.prot r).eval x y <;> simp
    rw [heq] at h1; exact h1

/-- `N¹(f) ≤ c → MA(f) ≤ (c, 2)` (Merlin names a covering `1`-rectangle, Alice and Bob test it
in `2` bits). -/
theorem hasN1_to_hasMA {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasN1Cost f c) :
    HasMACost f c 2 := by
  obtain ⟨C, hsz⟩ := h
  let prot : Fin (2 ^ c) → Fin 1 → DetCommProtocol X Y Bool := fun w _ =>
    if hw : w.val < C.rects.length then rectTestProtocol (C.rects[w.val]'hw) else .leaf false
  refine ⟨1, by decide, prot, ?_, ?_, ?_⟩
  · intro w _
    dsimp only [prot]
    split_ifs with hw
    · exact (rectTestProtocol_spec _).1
    · simp [DetCommProtocol.ccCost]
  · intro x y ht
    obtain ⟨r, hr, hmem⟩ := C.covers x y ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hsz⟩, ?_⟩
    have h1 : countFin (fun r' : Fin 1 => (prot ⟨idx, Nat.lt_of_lt_of_le hidx hsz⟩ r').eval x y) = 1 := by
      dsimp only [countFin, prot]
      have hfilt : (Finset.univ.filter fun r' : Fin 1 =>
          (if hw : idx < C.rects.length then rectTestProtocol (C.rects[idx]'hw) else .leaf false).eval x y = true) =
          Finset.univ := by
        ext r'
        simp [hidx, (rectTestProtocol_spec _).2, hmem]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  · intro x y hf w
    have h0 : countFin (fun r : Fin 1 => (prot w r).eval x y) = 0 := by
      dsimp only [countFin]
      apply Finset.card_eq_zero.mpr
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      dsimp only [prot]
      split_ifs with hw
      · rw [(rectTestProtocol_spec _).2]
        intro hmem
        have htrue := C.mono (C.rects[w.val]'hw) (List.getElem_mem hw) x y hmem
        rw [hf] at htrue; cases htrue
      · simp [DetCommProtocol.eval]
    omega

/-- `N¹(f) ≤ c → Σ₂(f) ≤ (c, 0, 2)`. -/
theorem hasN1_to_hasSigma2 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasN1Cost f c) :
    HasSigma2Cost f c 0 2 := by
  obtain ⟨C, hsz⟩ := h
  refine ⟨fun u _ => if hu : u.val < C.rects.length then rectTestProtocol (C.rects[u.val]'hu)
      else .leaf false, ?_, ?_⟩
  · intro u _
    dsimp only
    split_ifs with hu
    · exact (rectTestProtocol_spec _).1
    · simp [DetCommProtocol.ccCost]
  · intro x y
    constructor
    · intro ht
      obtain ⟨r, hr, hmem⟩ := C.covers x y ht
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
      refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hsz⟩, fun _ => ?_⟩
      simp [hidx, (rectTestProtocol_spec _).2, hmem]
    · rintro ⟨u, hu⟩
      have h0 := hu ⟨0, by decide⟩
      dsimp only at h0
      split_ifs at h0 with hlt
      · rw [(rectTestProtocol_spec _).2] at h0
        exact C.mono _ (List.getElem_mem hlt) x y h0
      · simp [DetCommProtocol.eval] at h0

/-- `N⁰(f) ≤ c → Π₂(f) ≤ (c, 0, 2)`. -/
theorem hasN0_to_hasPi2 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasN0Cost f c) :
    HasPi2Cost f c 0 2 := by
  obtain ⟨C, hsz⟩ := h
  refine ⟨fun u _ => if hu : u.val < C.rects.length
      then protMapOut (!·) (rectTestProtocol (C.rects[u.val]'hu)) else .leaf true, ?_, ?_⟩
  · intro u _
    dsimp only
    split_ifs with hu
    · rw [protMapOut_ccCost]; exact (rectTestProtocol_spec _).1
    · simp [DetCommProtocol.ccCost]
  · intro x y
    constructor
    · intro ht u
      refine ⟨⟨0, by decide⟩, ?_⟩
      dsimp only
      split_ifs with hu
      · rw [protMapOut_eval, (rectTestProtocol_spec _).2]
        cases hm : (C.rects[u.val]'hu).mem x y with
        | false => rfl
        | true =>
            have hf := C.mono _ (List.getElem_mem hu) x y hm
            rw [ht] at hf; cases hf
      · rfl
    · intro hall
      cases hf : f x y with
      | true => rfl
      | false =>
          obtain ⟨r, hr, hmem⟩ := C.covers x y hf
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
          obtain ⟨_, hok⟩ := hall ⟨idx, Nat.lt_of_lt_of_le hidx hsz⟩
          simp only [hidx, ↓reduceDIte, protMapOut_eval,
            (rectTestProtocol_spec _).2, hmem] at hok
          cases hok

/-- `N⁰(f) ≤ c → Σ₂(f) ≤ (0, c, 2)` (dummy existential quantifier). -/
theorem hasN0_to_hasSigma2 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasN0Cost f c) :
    HasSigma2Cost f 0 c 2 := by
  obtain ⟨prot, hcost, hiff⟩ := hasN0_to_hasPi2 h
  refine ⟨fun _ v => prot v ⟨0, by decide⟩, fun _ v => hcost v ⟨0, by decide⟩, fun x y => ?_⟩
  rw [hiff x y]
  constructor
  · intro hall
    refine ⟨⟨0, by decide⟩, fun v => ?_⟩
    obtain ⟨w, hw⟩ := hall v
    have h0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega)
    rwa [h0] at hw
  · rintro ⟨_, hall⟩ v
    exact ⟨⟨0, by decide⟩, hall v⟩

/-- `N¹(f) ≤ c → Π₂(f) ≤ (0, c, 2)` (dummy universal quantifier). -/
theorem hasN1_to_hasPi2 {X Y : Type} {f : X → Y → Bool} {c : Nat} (h : HasN1Cost f c) :
    HasPi2Cost f 0 c 2 := by
  obtain ⟨prot, hcost, hiff⟩ := hasN1_to_hasSigma2 h
  refine ⟨fun _ v => prot v ⟨0, by decide⟩, fun _ v => hcost v ⟨0, by decide⟩, fun x y => ?_⟩
  rw [hiff x y]
  constructor
  · rintro ⟨u, hu⟩ _
    exact ⟨u, hu ⟨0, by decide⟩⟩
  · intro hall
    obtain ⟨u, hu⟩ := hall ⟨0, by decide⟩
    refine ⟨u, fun v => ?_⟩
    have h0 : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; omega)
    rwa [h0]

/-- `Σ₂` and `Π₂` are exact Boolean duals under negation. -/
theorem hasSigma2_iff_hasPi2_neg {X Y : Type} (f : X → Y → Bool) (a b c : Nat) :
    HasSigma2Cost f a b c ↔ HasPi2Cost (negFn f) a b c := by
  constructor
  · rintro ⟨prot, hcost, hiff⟩
    refine ⟨fun u v => protMapOut (!·) (prot u v),
      fun u v => by rw [protMapOut_ccCost]; exact hcost u v, fun x y => ?_⟩
    dsimp only [negFn]
    constructor
    · intro hnt u
      by_contra hno
      push Not at hno
      have hall : ∀ v, (prot u v).eval x y = true := fun v => by
        have hv := hno v
        rw [protMapOut_eval] at hv
        cases hval : (prot u v).eval x y <;> simp [hval] at hv ⊢
      have ht := (hiff x y).mpr ⟨u, hall⟩
      rw [ht] at hnt; cases hnt
    · intro hall
      cases hf : f x y with
      | false => rfl
      | true =>
          obtain ⟨u, hu⟩ := (hiff x y).mp hf
          obtain ⟨v, hv⟩ := hall u
          rw [protMapOut_eval, hu v] at hv
          cases hv
  · rintro ⟨prot, hcost, hiff⟩
    refine ⟨fun u v => protMapOut (!·) (prot u v),
      fun u v => by rw [protMapOut_ccCost]; exact hcost u v, fun x y => ?_⟩
    constructor
    · intro ht
      by_contra hno
      push Not at hno
      have hall : ∀ u, ∃ v, (prot u v).eval x y = true := fun u => by
        obtain ⟨v, hv⟩ := hno u
        rw [protMapOut_eval] at hv
        refine ⟨v, ?_⟩
        cases hval : (prot u v).eval x y <;> simp [hval] at hv ⊢
      have hnt := (hiff x y).mpr hall
      simp [negFn, ht] at hnt
    · rintro ⟨u, hu⟩
      cases hf : f x y with
      | true => rfl
      | false =>
          have hnt : negFn f x y = true := by simp [negFn, hf]
          obtain ⟨v, hv⟩ := (hiff x y).mp hnt u
          have h0 := hu v
          rw [protMapOut_eval, hv] at h0
          cases h0

/-! ## Section 3: Aho–Ullman–Yannakakis (1983) / Lovász–Saks Collapse (`D ≤ O(N¹ · N⁰)`) -/

section AhoUllmanYannakakis

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Boolean check whether two rectangles share a row (`∃ x : X, r₁.A x && r₀.A x`). -/
private def rowsMeet (r₁ r₀ : BoolRect X Y) : Bool :=
  decide (∃ x : X, r₁.A x = true ∧ r₀.A x = true)

/-- Boolean check whether two rectangles share a column (`∃ y : Y, r₁.B y && r₀.B y`). -/
private def colsMeet (r₁ r₀ : BoolRect X Y) : Bool :=
  decide (∃ y : Y, r₁.B y = true ∧ r₀.B y = true)

/-- If `r₁` is `1`-monochromatic and `r₀` is `0`-monochromatic for `f`, they cannot intersect in
both rows and columns. -/
private theorem mono_disjoint_rows_or_cols {f : X → Y → Bool}
    {r₁ r₀ : BoolRect X Y} (h1 : r₁.IsMonochromatic f true) (h0 : r₀.IsMonochromatic f false) :
    rowsMeet r₁ r₀ = false ∨ colsMeet r₁ r₀ = false := by
  by_cases hr : rowsMeet r₁ r₀ = true
  · right
    by_contra hc
    have hc' : colsMeet r₁ r₀ = true := Bool.eq_true_of_not_eq_false hc
    obtain ⟨x, hx1, hx0⟩ := decide_eq_true_eq.mp hr
    obtain ⟨y, hy1, hy0⟩ := decide_eq_true_eq.mp hc'
    have hf1 := h1 x y (by simp [BoolRect.mem, hx1, hy1])
    have hf0 := h0 x y (by simp [BoolRect.mem, hx0, hy0])
    rw [hf1] at hf0; cases hf0
  · left; exact Bool.eq_false_iff.mpr hr

/-- Predicate deciding if `r₁` is row-disjoint from at least half of `S₀`. -/
private def isRowHeavy (S₀ : List (BoolRect X Y)) (r₁ : BoolRect X Y) : Bool :=
  decide (S₀.length ≤ 2 * (S₀.filter fun r₀ => !rowsMeet r₁ r₀).length)

/-- Find the index of the first element in `l` satisfying `p`, returning `none` if none exists. -/
private def findIdxOpt {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | a :: as => if p a then some 0 else (findIdxOpt p as).map (· + 1)

private theorem findIdxOpt_eq_some {α : Type} (p : α → Bool) :
    ∀ (l : List α) {i : Nat}, findIdxOpt p l = some i →
      ∃ hi : i < l.length, p (l[i]'hi) = true
  | [], _, h => by simp [findIdxOpt] at h
  | a :: as, i, h => by
      dsimp only [findIdxOpt] at h
      split_ifs at h with ha
      · cases h; exact ⟨Nat.zero_lt_succ _, ha⟩
      · cases hf : findIdxOpt p as with
        | none => simp [hf] at h
        | some j =>
            simp only [hf, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hp⟩ := findIdxOpt_eq_some p as hf
            exact ⟨Nat.succ_lt_succ hj, hp⟩

private theorem findIdxOpt_eq_none {α : Type} (p : α → Bool) :
    ∀ (l : List α), findIdxOpt p l = none → ∀ a ∈ l, p a = false
  | [], _, _, ha => False.elim (List.not_mem_nil ha)
  | a :: as, h, b, hb => by
      dsimp only [findIdxOpt] at h
      by_cases ha : p a = true
      · simp [ha] at h
      · simp only [ha, ↓reduceIte] at h
        have hnone : findIdxOpt p as = none := by
          cases hf : findIdxOpt p as with
          | none => rfl
          | some j => rw [hf] at h; simp at h
        rcases List.mem_cons.mp hb with rfl | hbs
        · exact Bool.eq_false_iff.mpr ha
        · exact findIdxOpt_eq_none p as hnone b hbs

private theorem filter_len_add_filter_not_len {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

private theorem filter_len_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      simp only [List.filter_cons]
      have htail := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      cases hp : p a with
      | false =>
          cases hq : q a <;> simp <;> omega
      | true =>
          have hq : q a = true := h a List.mem_cons_self hp
          simp only [hq, ↓reduceIte, List.length_cons]
          omega

/-- Constructive Aho–Ullman–Yannakakis (1983) recursive protocol builder with fuel `k`
(`|S₀| ≤ 2 ^ k` and `|S₁| ≤ 2 ^ c₁`), reducing `|S₀|` by half at every round. -/
private def auyProtocol (c₁ : Nat) :
    (k : Nat) → List (BoolRect X Y) → List (BoolRect X Y) → DetCommProtocol X Y Bool
  | 0, S₁, S₀ =>
      match S₀ with
      | [] => .leaf true
      | _ :: _ =>
          match S₁ with
          | [] => .leaf false
          | _ =>
              -- When `k = 0` and `|S₀| ≤ 1`, one round reduces `|S₀|` to `0` or outputs `false`.
              let aliceIdx : X → Option Nat := fun x =>
                findIdxOpt (fun r₁ => r₁.A x && isRowHeavy S₀ r₁) S₁
              let S₁' := S₁.filter fun r₁ => !isRowHeavy S₀ r₁
              let bobIdx : Y → Option Nat := fun y => findIdxOpt (fun r₁ => r₁.B y) S₁'
              .alice (fun x => (aliceIdx x).isSome)
                (.bob (fun y => (bobIdx y).isSome)
                  (.leaf false)
                  (sendFinBob c₁
                    (fun y => ⟨if h : (bobIdx y).getD 0 < 2 ^ c₁ then (bobIdx y).getD 0 else 0, by
                      split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
                    (fun _ => .leaf true)))
                (sendFinAlice c₁
                  (fun x => ⟨if h : (aliceIdx x).getD 0 < 2 ^ c₁ then (aliceIdx x).getD 0 else 0, by
                    split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
                  (fun idx =>
                    if h : idx.val < S₁.length then
                      let r₁ := S₁[idx.val]'h
                      let S₀' := S₀.filter fun r₀ => rowsMeet r₁ r₀
                      if S₀'.isEmpty then .leaf true else .leaf false
                    else .leaf false))
  | k + 1, S₁, S₀ =>
      if S₀.isEmpty then .leaf true
      else if S₁.isEmpty then .leaf false
      else
        let aliceIdx : X → Option Nat := fun x =>
          findIdxOpt (fun r₁ => r₁.A x && isRowHeavy S₀ r₁) S₁
        let S₁' := S₁.filter fun r₁ => !isRowHeavy S₀ r₁
        let bobIdx : Y → Option Nat := fun y => findIdxOpt (fun r₁ => r₁.B y) S₁'
        .alice (fun x => (aliceIdx x).isSome)
          (.bob (fun y => (bobIdx y).isSome)
            (.leaf false)
            (sendFinBob c₁
              (fun y => ⟨if h : (bobIdx y).getD 0 < 2 ^ c₁ then (bobIdx y).getD 0 else 0, by
                split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
              (fun idx =>
                if h : idx.val < S₁'.length then
                  let r₁ := S₁'[idx.val]'h
                  auyProtocol c₁ k S₁' (S₀.filter fun r₀ => colsMeet r₁ r₀)
                else .leaf false)))
          (sendFinAlice c₁
            (fun x => ⟨if h : (aliceIdx x).getD 0 < 2 ^ c₁ then (aliceIdx x).getD 0 else 0, by
              split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
            (fun idx =>
              if h : idx.val < S₁.length then
                let r₁ := S₁[idx.val]'h
                auyProtocol c₁ k S₁ (S₀.filter fun r₀ => rowsMeet r₁ r₀)
              else .leaf false))

private theorem auyProtocol_ccCost_le (c₁ : Nat) :
    ∀ (k : Nat) (S₁ S₀ : List (BoolRect X Y)),
      (auyProtocol c₁ k S₁ S₀).ccCost ≤ (k + 1) * (c₁ + 2)
  | 0, S₁, S₀ => by
      dsimp only [auyProtocol]
      cases S₀ with
      | nil => simp [DetCommProtocol.ccCost]
      | cons hd tl =>
          cases S₁ with
          | nil => simp [DetCommProtocol.ccCost]
          | cons s1 ss1 =>
              dsimp only [DetCommProtocol.ccCost]
              have hstep : c₁ + 2 = (0 + 1) * (c₁ + 2) := by ring
              rw [← hstep]
              apply Nat.succ_le_succ
              refine max_le ?_ ?_
              · apply Nat.succ_le_succ
                refine max_le (by simp [DetCommProtocol.ccCost]) ?_
                exact Nat.le_trans (sendFinBob_ccCost_le 0 c₁ _ _ fun _ => by
                  simp [DetCommProtocol.ccCost]) (by omega)
              · exact Nat.le_trans (sendFinAlice_ccCost_le 0 c₁ _ _ fun idx => by
                  split_ifs <;> simp [DetCommProtocol.ccCost]) (by omega)
  | k + 1, S₁, S₀ => by
      dsimp only [auyProtocol]
      split_ifs
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · dsimp only [DetCommProtocol.ccCost]
        have hstep : (k + 1) * (c₁ + 2) + c₁ + 2 = (k + 1 + 1) * (c₁ + 2) := by ring
        rw [← hstep]
        apply Nat.succ_le_succ
        refine max_le ?_ ?_
        · apply Nat.succ_le_succ
          refine max_le (by simp [DetCommProtocol.ccCost]) ?_
          refine Nat.le_trans (sendFinBob_ccCost_le ((k + 1) * (c₁ + 2)) c₁ _ _ fun idx => ?_)
            (by omega)
          split_ifs
          · exact auyProtocol_ccCost_le c₁ k _ _
          · simp [DetCommProtocol.ccCost]
        · refine Nat.le_trans (sendFinAlice_ccCost_le ((k + 1) * (c₁ + 2)) c₁ _ _ fun idx => ?_)
            (by omega)
          split_ifs
          · exact auyProtocol_ccCost_le c₁ k _ _
          · simp [DetCommProtocol.ccCost]

private theorem auyProtocol_correct {f : X → Y → Bool} (c₁ : Nat) :
    ∀ (k : Nat) (S₁ S₀ : List (BoolRect X Y)),
      S₁.length ≤ 2 ^ c₁ →
      S₀.length ≤ 2 ^ k →
      (∀ r ∈ S₁, r.IsMonochromatic f true) →
      (∀ r ∈ S₀, r.IsMonochromatic f false) →
      ∀ (x : X) (y : Y),
        (f x y = true → ∃ r ∈ S₁, r.mem x y = true) →
        (f x y = false → ∃ r ∈ S₀, r.mem x y = true) →
        (auyProtocol c₁ k S₁ S₀).eval x y = f x y
  | 0, S₁, S₀, hS1len, hS0len, hm1, hm0, x, y, hcov1, hcov0 => by
      dsimp only [auyProtocol]
      cases hS0 : S₀ with
      | nil =>
          dsimp only [DetCommProtocol.eval]
          cases hf : f x y with
          | true => rfl
          | false =>
              obtain ⟨r, hr, _⟩ := hcov0 hf
              rw [hS0] at hr; cases hr
      | cons r00 tail0 =>
          have htail_nil : tail0 = [] := by
            rw [hS0] at hS0len
            cases tail0 with
            | nil => rfl
            | cons _ _ => simp at hS0len
          subst htail_nil
          cases hS1 : S₁ with
          | nil =>
              dsimp only [DetCommProtocol.eval]
              cases hf : f x y with
              | false => rfl
              | true =>
                  obtain ⟨r, hr, _⟩ := hcov1 hf
                  rw [hS1] at hr; cases hr
          | cons r10 tail1 =>
              dsimp only [DetCommProtocol.eval]
              rw [← hS1]
              rcases Option.eq_none_or_eq_some
                  (findIdxOpt (fun r₁ => r₁.A x && isRowHeavy [r00] r₁) S₁) with ha | ⟨idx, ha⟩
              · simp only [ha, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                let S₁' := S₁.filter fun r₁ => !isRowHeavy [r00] r₁
                rcases Option.eq_none_or_eq_some (findIdxOpt (fun r₁ => r₁.B y) S₁')
                    with hb | ⟨idx, hb⟩
                · have hb' : findIdxOpt (fun r₁ => r₁.B y)
                      (S₁.filter fun r₁ => !isRowHeavy [r00] r₁) = none := hb
                  simp only [hb', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  cases hf : f x y with
                  | false => rfl
                  | true =>
                      obtain ⟨r₁, hr₁, hmem⟩ := hcov1 hf
                      have hA : r₁.A x = true := (Bool.and_eq_true_iff.mp hmem).1
                      have hB : r₁.B y = true := (Bool.and_eq_true_iff.mp hmem).2
                      have hnoA := findIdxOpt_eq_none _ S₁ ha r₁ hr₁
                      have hnotH : isRowHeavy [r00] r₁ = false := by
                        cases hh : isRowHeavy [r00] r₁ with
                        | false => rfl
                        | true => simp [hA, hh] at hnoA
                      have hr₁' : r₁ ∈ S₁' := List.mem_filter.mpr ⟨hr₁, by simp [hnotH]⟩
                      have hnoB := findIdxOpt_eq_none _ S₁' hb r₁ hr₁'
                      rw [hB] at hnoB; cases hnoB
                · have hb' : findIdxOpt (fun r₁ => r₁.B y)
                      (S₁.filter fun r₁ => !isRowHeavy [r00] r₁) = some idx := hb
                  simp only [hb', Option.isSome_some, ↓reduceIte]
                  rw [sendFinBob_eval]
                  dsimp only [DetCommProtocol.eval]
                  obtain ⟨hidx, hB⟩ := findIdxOpt_eq_some _ S₁' hb
                  have hmem' : S₁'[idx]'hidx ∈ S₁' := List.getElem_mem hidx
                  have ⟨hmem1, hnotH'⟩ := List.mem_filter.mp hmem'
                  have hnotH : isRowHeavy [r00] (S₁'[idx]'hidx) = false := by
                    cases hh : isRowHeavy [r00] (S₁'[idx]'hidx) with
                    | false => rfl
                    | true => simp [hh] at hnotH'
                  have hrows : rowsMeet (S₁'[idx]'hidx) r00 = true := by
                    dsimp only [isRowHeavy] at hnotH
                    cases hrm : rowsMeet (S₁'[idx]'hidx) r00 with
                    | true => rfl
                    | false => simp [hrm] at hnotH
                  have hcols : colsMeet (S₁'[idx]'hidx) r00 = false := by
                    rcases mono_disjoint_rows_or_cols (hm1 _ hmem1)
                        (hm0 r00 (by rw [hS0]; exact List.mem_cons_self)) with h1 | h2
                    · rw [hrows] at h1; cases h1
                    · exact h2
                  cases hf : f x y with
                  | true => rfl
                  | false =>
                      obtain ⟨r, hr, hmem⟩ := hcov0 hf
                      rw [hS0] at hr
                      rcases List.mem_cons.mp hr with rfl | hnil
                      · have hr0B : r.B y = true := (Bool.and_eq_true_iff.mp hmem).2
                        have hmeet : colsMeet (S₁'[idx]'hidx) r = true :=
                          decide_eq_true_eq.mpr ⟨y, hB, hr0B⟩
                        rw [hcols] at hmeet; cases hmeet
                      · cases hnil
              · simp only [ha, Option.isSome_some, ↓reduceIte]
                rw [sendFinAlice_eval]
                obtain ⟨hidx, hpred⟩ := findIdxOpt_eq_some _ S₁ ha
                have hlt2 : idx < 2 ^ c₁ := Nat.lt_of_lt_of_le hidx hS1len
                have hA : (S₁[idx]'hidx).A x = true := (Bool.and_eq_true_iff.mp hpred).1
                have hH : isRowHeavy [r00] (S₁[idx]'hidx) = true :=
                  (Bool.and_eq_true_iff.mp hpred).2
                have hnotMeet : rowsMeet (S₁[idx]'hidx) r00 = false := by
                  dsimp only [isRowHeavy] at hH
                  have hle := decide_eq_true_eq.mp hH
                  cases hrm : rowsMeet (S₁[idx]'hidx) r00 with
                  | false => rfl
                  | true => simp [hrm] at hle
                have hfilt_nil : ([r00].filter fun r₀ => rowsMeet (S₁[idx]'hidx) r₀) = [] := by
                  simp [hnotMeet]
                simp only [ha, Option.getD_some, hlt2, ↓reduceDIte, hidx, hfilt_nil,
                  List.isEmpty_nil, ↓reduceIte, DetCommProtocol.eval]
                cases hf : f x y with
                | true => rfl
                | false =>
                    obtain ⟨r, hr, hmem⟩ := hcov0 hf
                    rw [hS0] at hr
                    rcases List.mem_cons.mp hr with rfl | hnil
                    · have hr0A : r.A x = true := (Bool.and_eq_true_iff.mp hmem).1
                      have hmeet : rowsMeet (S₁[idx]'hidx) r = true :=
                        decide_eq_true_eq.mpr ⟨x, hA, hr0A⟩
                      rw [hnotMeet] at hmeet; cases hmeet
                    · cases hnil
  | k + 1, S₁, S₀, hS1len, hS0len, hm1, hm0, x, y, hcov1, hcov0 => by
      dsimp only [auyProtocol]
      by_cases hS0e : S₀.isEmpty = true
      · simp only [hS0e, ↓reduceIte, DetCommProtocol.eval]
        have hnil : S₀ = [] := List.isEmpty_iff.mp hS0e
        cases hf : f x y with
        | true => rfl
        | false => obtain ⟨r, hr, _⟩ := hcov0 hf; rw [hnil] at hr; cases hr
      · by_cases hS1e : S₁.isEmpty = true
        · simp only [hS0e, hS1e, ↓reduceIte, DetCommProtocol.eval]
          have hnil : S₁ = [] := List.isEmpty_iff.mp hS1e
          cases hf : f x y with
          | false => rfl
          | true => obtain ⟨r, hr, _⟩ := hcov1 hf; rw [hnil] at hr; cases hr
        · simp only [hS0e, hS1e, Bool.false_eq_true, ↓reduceIte, DetCommProtocol.eval]
          rcases Option.eq_none_or_eq_some
              (findIdxOpt (fun r₁ => r₁.A x && isRowHeavy S₀ r₁) S₁) with ha | ⟨idx, ha⟩
          · simp only [ha, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            let S₁' := S₁.filter fun r₁ => !isRowHeavy S₀ r₁
            rcases Option.eq_none_or_eq_some (findIdxOpt (fun r₁ => r₁.B y) S₁')
                with hb | ⟨idx, hb⟩
            · have hb' : findIdxOpt (fun r₁ => r₁.B y)
                  (S₁.filter fun r₁ => !isRowHeavy S₀ r₁) = none := hb
              simp only [hb', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              cases hf : f x y with
              | false => rfl
              | true =>
                  obtain ⟨r₁, hr₁, hmem⟩ := hcov1 hf
                  have hA : r₁.A x = true := (Bool.and_eq_true_iff.mp hmem).1
                  have hB : r₁.B y = true := (Bool.and_eq_true_iff.mp hmem).2
                  have hnoA := findIdxOpt_eq_none _ S₁ ha r₁ hr₁
                  have hnotH : isRowHeavy S₀ r₁ = false := by
                    cases hh : isRowHeavy S₀ r₁ with
                    | false => rfl
                    | true => simp [hA, hh] at hnoA
                  have hr₁' : r₁ ∈ S₁' := List.mem_filter.mpr ⟨hr₁, by simp [hnotH]⟩
                  have hnoB := findIdxOpt_eq_none _ S₁' hb r₁ hr₁'
                  rw [hB] at hnoB; cases hnoB
            · have hb' : findIdxOpt (fun r₁ => r₁.B y)
                  (S₁.filter fun r₁ => !isRowHeavy S₀ r₁) = some idx := hb
              simp only [hb', Option.isSome_some, ↓reduceIte]
              rw [sendFinBob_eval]
              obtain ⟨hidx, hB⟩ := findIdxOpt_eq_some _ S₁' hb
              have hS1'len : S₁'.length ≤ 2 ^ c₁ :=
                Nat.le_trans (List.length_filter_le _ _) hS1len
              have hlt2 : idx < 2 ^ c₁ := Nat.lt_of_lt_of_le hidx hS1'len
              have hidx' : idx < (S₁.filter fun r₁ => !isRowHeavy S₀ r₁).length := hidx
              simp only [hb', Option.getD_some, hlt2, ↓reduceDIte, hidx']
              have hmem' : S₁'[idx]'hidx ∈ S₁' := List.getElem_mem hidx
              have ⟨hmem1, hnotH'⟩ := List.mem_filter.mp hmem'
              have hnotH : isRowHeavy S₀ (S₁'[idx]'hidx) = false := by
                cases hh : isRowHeavy S₀ (S₁'[idx]'hidx) with
                | false => rfl
                | true => simp [hh] at hnotH'
              apply auyProtocol_correct c₁ k S₁'
                (S₀.filter fun r₀ => colsMeet (S₁'[idx]'hidx) r₀)
                hS1'len ?_ (fun r hr => hm1 r (List.mem_filter.mp hr).1)
                (fun r hr => hm0 r (List.mem_filter.mp hr).1) x y ?_ ?_
              · have hcol_le_nred : (S₀.filter fun r₀ => colsMeet (S₁'[idx]'hidx) r₀).length ≤
                    (S₀.filter fun r₀ => !rowsMeet (S₁'[idx]'hidx) r₀).length := by
                  apply filter_len_le_of_imp
                  intro r₀ hr₀ hcm
                  rcases mono_disjoint_rows_or_cols (hm1 _ hmem1) (hm0 r₀ hr₀) with h1 | h2
                  · simp [h1]
                  · rw [hcm] at h2; cases h2
                have hlt_half : 2 * (S₀.filter fun r₀ => !rowsMeet (S₁'[idx]'hidx) r₀).length <
                    S₀.length := by
                  dsimp only [isRowHeavy] at hnotH
                  have hne := decide_eq_false_iff_not.mp hnotH
                  omega
                rw [Nat.pow_succ, Nat.mul_two] at hS0len
                omega
              · intro hf
                obtain ⟨r₁, hr₁, hmem⟩ := hcov1 hf
                have hA : r₁.A x = true := (Bool.and_eq_true_iff.mp hmem).1
                have hnoA := findIdxOpt_eq_none _ S₁ ha r₁ hr₁
                have hnotHr₁ : isRowHeavy S₀ r₁ = false := by
                  cases hh : isRowHeavy S₀ r₁ with
                  | false => rfl
                  | true => simp [hA, hh] at hnoA
                exact ⟨r₁, List.mem_filter.mpr ⟨hr₁, by simp [hnotHr₁]⟩, hmem⟩
              · intro hf
                obtain ⟨r₀, hr₀, hmem⟩ := hcov0 hf
                refine ⟨r₀, List.mem_filter.mpr ⟨hr₀, decide_eq_true_eq.mpr
                  ⟨y, hB, (Bool.and_eq_true_iff.mp hmem).2⟩⟩, hmem⟩
          · simp only [ha, Option.isSome_some, ↓reduceIte]
            rw [sendFinAlice_eval]
            obtain ⟨hidx, hpred⟩ := findIdxOpt_eq_some _ S₁ ha
            have hlt2 : idx < 2 ^ c₁ := Nat.lt_of_lt_of_le hidx hS1len
            have hA : (S₁[idx]'hidx).A x = true := (Bool.and_eq_true_iff.mp hpred).1
            have hH : isRowHeavy S₀ (S₁[idx]'hidx) = true := (Bool.and_eq_true_iff.mp hpred).2
            simp only [ha, Option.getD_some, hlt2, ↓reduceDIte, hidx]
            apply auyProtocol_correct c₁ k S₁ (S₀.filter fun r₀ => rowsMeet (S₁[idx]'hidx) r₀)
              hS1len ?_ hm1 (fun r hr => hm0 r (List.mem_filter.mp hr).1) x y hcov1 ?_
            · have hsplit := filter_len_add_filter_not_len S₀ (fun r₀ => rowsMeet (S₁[idx]'hidx) r₀)
              have hheavy := decide_eq_true_eq.mp hH
              rw [Nat.pow_succ, Nat.mul_two] at hS0len
              omega
            · intro hf
              obtain ⟨r₀, hr₀, hmem⟩ := hcov0 hf
              refine ⟨r₀, List.mem_filter.mpr ⟨hr₀, decide_eq_true_eq.mpr
                ⟨x, hA, (Bool.and_eq_true_iff.mp hmem).1⟩⟩, hmem⟩

/-- **Aho–Ullman–Yannakakis (1983) / Lovász–Saks Collapse (`aho_ullman_yannakakis_collapse`):**
If `f : X → Y → Bool` admits a `1`-monochromatic rectangle cover of size `≤ 2 ^ c₁` and a
`0`-monochromatic rectangle cover of size `≤ 2 ^ c₀`, then `f` has deterministic communication
complexity at most `(c₀ + 1) * (c₁ + 2)`. -/
theorem aho_ullman_yannakakis_collapse {f : X → Y → Bool} {c₁ c₀ : Nat}
    (h1 : HasN1Cost f c₁) (h0 : HasN0Cost f c₀) :
    HasCCCost f ((c₀ + 1) * (c₁ + 2)) := by
  obtain ⟨C₁, hsz1⟩ := h1
  obtain ⟨C₀, hsz0⟩ := h0
  refine ⟨auyProtocol c₁ c₀ C₁.rects C₀.rects,
    auyProtocol_ccCost_le c₁ c₀ C₁.rects C₀.rects,
    fun x y => auyProtocol_correct c₁ c₀ C₁.rects C₀.rects hsz1 hsz0 C₁.mono C₀.mono x y
      (C₁.covers x y) (C₀.covers x y)⟩

end AhoUllmanYannakakis

/-! ## Section 4: Majority Amplification, Babai's `MA ⊆ AM`, Newman, and Sipser–Gács–Lautemann -/

/-- Exact natural-number product bound: if `3 * B ≤ B + G`, then `9 * (B * G) ≤ 2 * (B + G) ^ 2`. -/
private theorem nine_mul_le_two_sq {B G : Nat} (h : 3 * B ≤ B + G) :
    9 * (B * G) ≤ 2 * (B + G) ^ 2 := by
  have h1 : 2 * B ≤ G := by omega
  have hdiff : (G - 2 * B) * (2 * G - B) + 9 * (B * G) = 2 * (B + G) ^ 2 := by
    have h2 : B ≤ 2 * G := by omega
    zify [h1, h2]
    ring
  omega

/-- Number of tuples `r : Fin t → Fin R` whose exact `bad`-set equals `S : Finset (Fin t)` is
`(countFin bad) ^ S.card * (R - countFin bad) ^ (t - S.card)`. -/
private theorem card_tuples_with_exact_bad_set {R t : Nat} (bad : Fin R → Bool)
    (S : Finset (Fin t)) :
    (Finset.univ.filter fun r : Fin t → Fin R =>
        (Finset.univ.filter fun j : Fin t => bad (r j) = true) = S).card =
      (countFin bad) ^ S.card * (countFin (fun a => !bad a)) ^ (t - S.card) := by
  classical
  let A : Fin t → Finset (Fin R) := fun j =>
    if j ∈ S then Finset.univ.filter (fun a : Fin R => bad a = true)
    else Finset.univ.filter (fun a : Fin R => (!bad a) = true)
  have heq : (Finset.univ.filter fun r : Fin t → Fin R =>
      (Finset.univ.filter fun j : Fin t => bad (r j) = true) = S) =
      Fintype.piFinset A := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro hS j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (Finset.ext_iff.mp hS j).mpr hj
        simpa using this
      · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnb : ¬(bad (r j) = true) := fun hb => hj ((Finset.ext_iff.mp hS j).mp (by simp [hb]))
        cases hval : bad (r j) <;> simp [hval] at hnb ⊢
    · intro hpi
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := hpi j
      by_cases hmem : j ∈ S
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj, hmem]
      · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hf : bad (r j) = false := by cases hval : bad (r j) <;> simp [hval] at hj ⊢
        simp [hf, hmem]
  rw [heq, Fintype.card_piFinset]
  have hsplit : (∏ j : Fin t, (A j).card) =
      (∏ j ∈ S, (A j).card) * (∏ j ∈ Sᶜ, (A j).card) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : (∏ j ∈ S, (A j).card) = (countFin bad) ^ S.card := by
    have : ∀ j ∈ S, (A j).card = countFin bad := fun j hj => by simp [A, hj, countFin]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  have h2 : (∏ j ∈ Sᶜ, (A j).card) = (countFin (fun a => !bad a)) ^ (t - S.card) := by
    have : ∀ j ∈ Sᶜ, (A j).card = countFin (fun a => !bad a) := fun j hj => by
      have hnj : j ∉ S := Finset.mem_compl.mp hj
      simp [A, hnj, countFin]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hcard : Sᶜ.card = t - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [hcard]
  rw [h1, h2]

/-- **Pure-`Nat` Majority Amplification Inequality (`majority_amp_pow`):**
If `3 * countFin bad ≤ R`, then among `R ^ (2 * k)` tuples `r : Fin (2 * k) → Fin R`, the number
of tuples hitting `bad` on at least `k` coordinates satisfies
`9 ^ k * #{r | k ≤ #{j | bad (r j)}} ≤ 8 ^ k * R ^ (2 * k)`. -/
theorem majority_amp_pow {R : Nat} (bad : Fin R → Bool) (hbad : 3 * countFin bad ≤ R) (k : Nat) :
    9 ^ k * (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
        k ≤ (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true).card).card ≤
      8 ^ k * R ^ (2 * k) := by
  classical
  let B := countFin bad
  let G := countFin (fun a => !bad a)
  have hBG : B + G = R := countFin_add_countFin_not bad
  have hB_le_G : B ≤ G := by omega
  have h9BG : 9 * (B * G) ≤ 2 * R ^ 2 := by
    rw [← hBG]; exact nine_mul_le_two_sq (by omega)
  let badSets := (Finset.univ : Finset (Finset (Fin (2 * k)))).filter fun S => k ≤ S.card
  have hpart : (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
      k ≤ (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true).card).card =
      ∑ S ∈ badSets, (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
        (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true) = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, badSets]
      constructor
      · intro hge
        exact ⟨Finset.univ.filter fun j => bad (r j) = true, hge, rfl⟩
      · rintro ⟨S, hS, rfl⟩
        exact hS
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_filter.mpr fun r _ h1 h2 => hne (h1.symm.trans h2)
  rw [hpart]
  have hterm : ∀ S ∈ badSets, B ^ S.card * G ^ (2 * k - S.card) ≤ B ^ k * G ^ k := by
    intro S hS
    have hkS : k ≤ S.card := (Finset.mem_filter.mp hS).2
    have hS2k : S.card ≤ 2 * k := by simpa using S.card_le_univ
    calc B ^ S.card * G ^ (2 * k - S.card)
        = B ^ k * (B ^ (S.card - k) * G ^ (2 * k - S.card)) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hkS]
      _ ≤ B ^ k * (G ^ (S.card - k) * G ^ (2 * k - S.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB_le_G _))
      _ = B ^ k * G ^ k := by
            rw [← Nat.pow_add, show S.card - k + (2 * k - S.card) = k by omega]
  have hsum_le : (∑ S ∈ badSets, (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
        (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true) = S).card) ≤
      4 ^ k * (B ^ k * G ^ k) := by
    calc (∑ S ∈ badSets, (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
            (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true) = S).card)
        = ∑ S ∈ badSets, B ^ S.card * G ^ (2 * k - S.card) :=
          Finset.sum_congr rfl fun S _ => card_tuples_with_exact_bad_set bad S
      _ ≤ ∑ _S ∈ badSets, B ^ k * G ^ k := Finset.sum_le_sum hterm
      _ = badSets.card * (B ^ k * G ^ k) := by simp
      _ ≤ 4 ^ k * (B ^ k * G ^ k) := by
          apply Nat.mul_le_mul_right
          have hcard : badSets.card ≤ (Finset.univ : Finset (Finset (Fin (2 * k)))).card :=
            Finset.card_filter_le _ _
          have huniv : (Finset.univ : Finset (Finset (Fin (2 * k)))).card = 4 ^ k := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.pow_mul]
          omega
  calc 9 ^ k * (∑ S ∈ badSets, (Finset.univ.filter fun r : Fin (2 * k) → Fin R =>
          (Finset.univ.filter fun j : Fin (2 * k) => bad (r j) = true) = S).card)
      ≤ 9 ^ k * (4 ^ k * (B ^ k * G ^ k)) := Nat.mul_le_mul_left _ hsum_le
    _ = 4 ^ k * (9 * (B * G)) ^ k := by
        rw [Nat.mul_pow, Nat.mul_pow]; ring
    _ ≤ 4 ^ k * (2 * R ^ 2) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9BG k)
    _ = 8 ^ k * R ^ (2 * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm 2 k]

/-- **Exponential Majority Amplification (`majority_amp_two_pow`):**
With `12 * s` trials (`k = 6 * s`), error `≤ 1 / 3` amplifies to at most `2 ^ (-s)`:
`2 ^ s * #{r : Fin (12 * s) → Fin R | 6 * s ≤ #{j | bad (r j)}} ≤ R ^ (12 * s)`. -/
theorem majority_amp_two_pow {R : Nat} (bad : Fin R → Bool) (hbad : 3 * countFin bad ≤ R) (s : Nat) :
    2 ^ s * (Finset.univ.filter fun r : Fin (12 * s) → Fin R =>
        6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) => bad (r j) = true).card).card ≤
      R ^ (12 * s) := by
  classical
  have h12 : 2 * (6 * s) = 12 * s := by omega
  have hamp := majority_amp_pow bad hbad (6 * s)
  have hcard_eq : (Finset.univ.filter fun r : Fin (12 * s) → Fin R =>
        6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) => bad (r j) = true).card).card =
      (Finset.univ.filter fun r : Fin (2 * (6 * s)) → Fin R =>
        6 * s ≤ (Finset.univ.filter fun j : Fin (2 * (6 * s)) => bad (r j) = true).card).card := by
    let eFin : Fin (12 * s) ≃ Fin (2 * (6 * s)) := finCongr h12.symm
    let eFun : (Fin (12 * s) → Fin R) ≃ (Fin (2 * (6 * s)) → Fin R) :=
      Equiv.arrowCongr eFin (Equiv.refl _)
    rw [← Finset.card_image_of_injective _ eFun.injective]
    congr 1; ext r'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    have hinner : ∀ r : Fin (12 * s) → Fin R,
        (Finset.univ.filter fun j : Fin (12 * s) => bad (r j) = true).card =
        (Finset.univ.filter fun j : Fin (2 * (6 * s)) => bad (eFun r j) = true).card := by
      intro r
      rw [← Finset.card_image_of_injective _ eFin.injective]
      congr 1; ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eFun]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ by simpa using ha,
        fun hj => ⟨eFin.symm j, by simpa using hj, eFin.apply_symm_apply j⟩⟩
    constructor
    · rintro ⟨r, hr, rfl⟩; rwa [← hinner r]
    · intro hr'; refine ⟨eFun.symm r', ?_, eFun.apply_symm_apply r'⟩
      rw [hinner, eFun.apply_symm_apply]; exact hr'
  have h289 : 2 ^ s * 8 ^ (6 * s) ≤ 9 ^ (6 * s) := by
    have hbase : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
    calc 2 ^ s * 8 ^ (6 * s)
        = (2 * 8 ^ 6) ^ s := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (9 ^ 6) ^ s := Nat.pow_le_pow_left hbase s
      _ = 9 ^ (6 * s) := (Nat.pow_mul 9 6 s).symm
  have hpos : 0 < 9 ^ (6 * s) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 9 ^ (6 * s) * (2 ^ s * (Finset.univ.filter fun r : Fin (12 * s) → Fin R =>
          6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) => bad (r j) = true).card).card)
      = 2 ^ s * (9 ^ (6 * s) * (Finset.univ.filter fun r : Fin (2 * (6 * s)) → Fin R =>
          6 * s ≤ (Finset.univ.filter fun j : Fin (2 * (6 * s)) => bad (r j) = true).card).card) := by
          rw [hcard_eq]; ac_rfl
    _ ≤ 2 ^ s * (8 ^ (6 * s) * R ^ (12 * s)) := by
        apply Nat.mul_le_mul_left
        simpa [h12] using hamp
    _ = (2 ^ s * 8 ^ (6 * s)) * R ^ (12 * s) := by ac_rfl
    _ ≤ 9 ^ (6 * s) * R ^ (12 * s) := Nat.mul_le_mul_right _ h289

/-- Canonical majority protocol repeating `ps : Fin t → DetCommProtocol X Y Bool` with threshold
`thresh`. -/
def majorityProtocol {X Y : Type} {t : Nat} (thresh : Nat)
    (ps : Fin t → DetCommProtocol X Y Bool) : DetCommProtocol X Y Bool :=
  runProtocolList ((List.finRange t).map ps) fun bs => decide (thresh ≤ (bs.filter id).length)

/-- Exact evaluation of `majorityProtocol`. -/
theorem majorityProtocol_eval {X Y : Type} {t : Nat} (thresh : Nat)
    (ps : Fin t → DetCommProtocol X Y Bool) (x : X) (y : Y) :
    (majorityProtocol thresh ps).eval x y =
      decide (thresh ≤ (Finset.univ.filter fun j : Fin t => (ps j).eval x y = true).card) := by
  dsimp only [majorityProtocol]
  rw [runProtocolList_eval, List.map_map]
  congr 1
  have hlen : (((List.finRange t).map ((fun p : DetCommProtocol X Y Bool => p.eval x y) ∘ ps)).filter id).length =
      (Finset.univ.filter fun j : Fin t => (ps j).eval x y = true).card := by
    rw [List.filter_map, List.length_map]
    have hnd : ((List.finRange t).filter (id ∘ (fun p : DetCommProtocol X Y Bool => p.eval x y) ∘ ps)).Nodup :=
      (List.nodup_finRange t).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext j
    simp [List.mem_finRange]
  rw [hlen]

/-- Communication cost upper bound for `majorityProtocol`. -/
theorem majorityProtocol_ccCost_le {X Y : Type} {t c : Nat} (thresh : Nat)
    (ps : Fin t → DetCommProtocol X Y Bool) (hc : ∀ j, (ps j).ccCost ≤ c) :
    (majorityProtocol thresh ps).ccCost ≤ t * c := by
  dsimp only [majorityProtocol]
  have h1 := runProtocolList_ccCost_le c ((List.finRange t).map ps)
    (fun bs => decide (thresh ≤ (bs.filter id).length))
    (fun q hq => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq; exact hc j)
  simpa [List.length_map, List.length_finRange] using h1

/-- Equivalence between `Fin (R ^ t)` and `Fin t → Fin R`. -/
noncomputable def finPowEquiv (R t : Nat) : Fin (R ^ t) ≃ (Fin t → Fin R) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- **Amplified `MA` Protocol (`hasMA_amplify`):**
Any `HasMACost f m c` protocol can be amplified to error `≤ 2 ^ (-s)` on both `0`- and `1`-inputs
by running `12 * s` independent Arthur repetitions (`cost = 12 * s * c`) without changing Merlin's
`m`-bit witness. -/
theorem hasMA_amplify {X Y : Type} {f : X → Y → Bool} {m c : Nat} (s : Nat) (_hs : 1 ≤ s)
    (h : HasMACost f m c) :
    ∃ (R' : Nat) (_hR' : 0 < R') (prot' : Fin (2 ^ m) → Fin R' → DetCommProtocol X Y Bool),
      (∀ w r, (prot' w r).ccCost ≤ 12 * s * c) ∧
      (∀ x y, f x y = true → ∃ w : Fin (2 ^ m),
        2 ^ s * countFin (fun r => !(prot' w r).eval x y) ≤ R') ∧
      (∀ x y, f x y = false → ∀ w : Fin (2 ^ m),
        2 ^ s * countFin (fun r => (prot' w r).eval x y) ≤ R') := by
  classical
  obtain ⟨R, hR, prot, hcost, htrue, hfalse⟩ := h
  let R' := R ^ (12 * s)
  have hR' : 0 < R' := Nat.pow_pos hR
  let e := finPowEquiv R (12 * s)
  let prot' : Fin (2 ^ m) → Fin R' → DetCommProtocol X Y Bool := fun w rIdx =>
    majorityProtocol (6 * s) (fun j => prot w (e rIdx j))
  refine ⟨R', hR', prot', ?_, ?_, ?_⟩
  · intro w rIdx
    exact majorityProtocol_ccCost_le (6 * s) _ fun j => hcost w (e rIdx j)
  · intro x y ht
    obtain ⟨w, hw⟩ := htrue x y ht
    refine ⟨w, ?_⟩
    have hcomp := countFin_add_countFin_not (fun r => (prot w r).eval x y)
    have hbad : 3 * countFin (fun r => !(prot w r).eval x y) ≤ R := by omega
    have hamp := majority_amp_two_pow (fun r => !(prot w r).eval x y) hbad s
    have hcard_le : countFin (fun rIdx => !(prot' w rIdx).eval x y) ≤
        (Finset.univ.filter fun tup : Fin (12 * s) → Fin R =>
          6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) =>
            (!(prot w (tup j)).eval x y) = true).card).card := by
      dsimp only [countFin]
      have hbi : (Finset.univ.filter fun rIdx : Fin R' => (!(prot' w rIdx).eval x y) = true).card =
          ((Finset.univ.filter fun rIdx : Fin R' => (!(prot' w rIdx).eval x y) = true).image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      rw [hbi]
      apply Finset.card_le_card
      intro tup htup
      obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
      have hneg := (Finset.mem_filter.mp hrIdx).2
      have hpe : (prot' w rIdx).eval x y = false := by
        cases hv : (prot' w rIdx).eval x y <;> simp [hv] at hneg ⊢
      dsimp only [prot'] at hpe
      rw [majorityProtocol_eval] at hpe
      have hlt : ¬ (6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) =>
          (prot w (e rIdx j)).eval x y = true).card) := decide_eq_false_iff_not.mp hpe
      have htot := countFin_add_countFin_not (fun j : Fin (12 * s) => (prot w (e rIdx j)).eval x y)
      dsimp only [countFin] at htot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hcard_le) hamp
  · intro x y hf w
    have hbad : 3 * countFin (fun r => (prot w r).eval x y) ≤ R := hfalse x y hf w
    have hamp := majority_amp_two_pow (fun r => (prot w r).eval x y) hbad s
    have hcard_eq : countFin (fun rIdx => (prot' w rIdx).eval x y) =
        (Finset.univ.filter fun tup : Fin (12 * s) → Fin R =>
          6 * s ≤ (Finset.univ.filter fun j : Fin (12 * s) =>
            (prot w (tup j)).eval x y = true).card).card := by
      dsimp only [countFin]
      have hbi : (Finset.univ.filter fun rIdx : Fin R' => (prot' w rIdx).eval x y = true).card =
          ((Finset.univ.filter fun rIdx : Fin R' => (prot' w rIdx).eval x y = true).image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      rw [hbi]
      congr 1
      ext tup
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rIdx, hr, rfl⟩
        dsimp only [prot'] at hr
        rw [majorityProtocol_eval] at hr
        exact decide_eq_true_eq.mp hr
      · intro hge
        refine ⟨e.symm tup, ?_, e.apply_symm_apply tup⟩
        dsimp only [prot']
        rw [majorityProtocol_eval, e.apply_symm_apply]
        exact decide_eq_true_eq.mpr hge
    rw [hcard_eq]
    exact hamp

/-- **Babai's `MA ⊆ AM` Inclusion (`hasMA_to_hasAM`):**
Amplifying Arthur's error to `2 ^ (-(m + 2))` allows swapping Merlin and Arthur via a union bound
over all `2 ^ m` witnesses: `HasMACost f m c → HasAMCost f m (12 * (m + 2) * c)`. -/
theorem hasMA_to_hasAM {X Y : Type} {f : X → Y → Bool} {m c : Nat} (h : HasMACost f m c) :
    HasAMCost f m (12 * (m + 2) * c) := by
  classical
  obtain ⟨R', hR', prot', hcost, htrue, hfalse⟩ := hasMA_amplify (m + 2) (by omega) h
  refine ⟨R', hR', fun r w => prot' w r, fun r w => hcost w r, ?_, ?_⟩
  · intro x y ht
    dsimp only
    obtain ⟨w, hw⟩ := htrue x y ht
    have hcomp := countFin_add_countFin_not (fun r => (prot' w r).eval x y)
    have hle : countFin (fun r => (prot' w r).eval x y) ≤
        countFin (fun r => decide (∃ w' : Fin (2 ^ m), (prot' w' r).eval x y = true)) :=
      countFin_le_of_imp fun r hr => by simp [decide_eq_true_eq]; exact ⟨w, hr⟩
    have h4 : 4 ≤ 2 ^ (m + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h4bad : 4 * countFin (fun r => !(prot' w r).eval x y) ≤ R' :=
      Nat.le_trans (Nat.mul_le_mul_right _ h4) hw
    omega
  · intro x y hf
    dsimp only
    have hunion : countFin (fun r => decide (∃ w : Fin (2 ^ m), (prot' w r).eval x y = true)) ≤
        ∑ w : Fin (2 ^ m), countFin (fun r => (prot' w r).eval x y) := by
      dsimp only [countFin]
      have hsub : (Finset.univ.filter fun r : Fin R' =>
            decide (∃ w : Fin (2 ^ m), (prot' w r).eval x y = true) = true) ⊆
          Finset.univ.biUnion fun w : Fin (2 ^ m) =>
            Finset.univ.filter fun r : Fin R' => (prot' w r).eval x y = true := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr
        obtain ⟨w, hw⟩ := hr
        exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, by simp [hw]⟩
      exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hsum : 2 ^ (m + 2) * (∑ w : Fin (2 ^ m), countFin (fun r => (prot' w r).eval x y)) ≤
        2 ^ m * R' := by
      rw [Finset.mul_sum]
      calc (∑ w : Fin (2 ^ m), 2 ^ (m + 2) * countFin (fun r => (prot' w r).eval x y))
          ≤ ∑ _w : Fin (2 ^ m), R' := Finset.sum_le_sum fun w _ => hfalse x y hf w
        _ = 2 ^ m * R' := by simp
    have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_add]; ring
    rw [hpow] at hsum
    have h4 : 4 * (∑ w : Fin (2 ^ m), countFin (fun r => (prot' w r).eval x y)) ≤ R' := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := m))
      have : 2 ^ m * (4 * ∑ w : Fin (2 ^ m), countFin (fun r => (prot' w r).eval x y)) =
          4 * 2 ^ m * ∑ w : Fin (2 ^ m), countFin (fun r => (prot' w r).eval x y) := by ac_rfl
      rw [this]; exact hsum
    omega

/-- **Newman's Randomness-Reduction Lemma (`newman_sample_exists`):**
Given a family of `N` bad events `bad : Fin N → Fin R → Bool` each occurring with probability at
most `1 / 10` (`10 * countFin (bad i) ≤ R`), there exists a sample `tup : Fin (3 * M) → Fin R`
(with `M = 4 * (Nat.log 2 (N + 1) + 2)`) hitting every `bad i` on strictly fewer than `M` out of
`3 * M` coordinates (`3 * countFin (fun j => bad i (tup j)) < 3 * M`). -/
theorem newman_sample_exists {N R : Nat} (hR : 0 < R) (bad : Fin N → Fin R → Bool)
    (hbad : ∀ i : Fin N, 10 * countFin (bad i) ≤ R) :
    let M := 4 * (Nat.log 2 (N + 1) + 2)
    ∃ tup : Fin (3 * M) → Fin R,
      ∀ i : Fin N, (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card < M := by
  classical
  intro M
  -- For a fixed `i`, count tuples hitting `bad i` at least `M` times via `powersetCard M`.
  have hsingle : ∀ i : Fin N,
      10 ^ M * (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
          M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card).card ≤
        8 ^ M * R ^ (3 * M) := by
    intro i
    let B := countFin (bad i)
    have hBi : 10 * B ≤ R := hbad i
    let sub : Finset (Fin (3 * M) → Fin R) :=
      Finset.univ.filter fun tup =>
        M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card
    have hcov : sub ⊆ (Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M)))).biUnion
        fun S => Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
          ∀ j ∈ S, bad i (tup j) = true := by
      intro tup htup
      have hge := (Finset.mem_filter.mp htup).2
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩⟩
      exact (Finset.mem_filter.mp (hSsub hj)).2
    have hcard_S : ∀ S ∈ Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M))),
        (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
          ∀ j ∈ S, bad i (tup j) = true).card = B ^ M * R ^ (2 * M) := by
      intro S hS
      have hScard : S.card = M := (Finset.mem_powersetCard.mp hS).2
      let A : Fin (3 * M) → Finset (Fin R) := fun j =>
        if j ∈ S then Finset.univ.filter (fun a : Fin R => bad i a = true) else Finset.univ
      have heq : (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
          ∀ j ∈ S, bad i (tup j) = true) = Fintype.piFinset A := by
        ext tup
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
        constructor
        · intro hall j
          by_cases hj : j ∈ S
          · simp [hj, hall j hj]
          · simp [hj]
        · intro hpi j hj
          have := hpi j
          simpa [hj] using this
      rw [heq, Fintype.card_piFinset]
      have hsplit : (∏ j : Fin (3 * M), (A j).card) =
          (∏ j ∈ S, (A j).card) * (∏ j ∈ Sᶜ, (A j).card) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hsplit]
      have h1 : (∏ j ∈ S, (A j).card) = B ^ M := by
        have : ∀ j ∈ S, (A j).card = B := fun j hj => by simp [A, hj, B, countFin]
        rw [Finset.prod_congr rfl this, Finset.prod_const, hScard]
      have h2 : (∏ j ∈ Sᶜ, (A j).card) = R ^ (2 * M) := by
        have : ∀ j ∈ Sᶜ, (A j).card = R := fun j hj => by
          have hnj : j ∉ S := Finset.mem_compl.mp hj
          simp [A, hnj]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
        have hc : Sᶜ.card = 2 * M := by
          rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
        rw [hc]
      rw [h1, h2]
    have hsub_card : sub.card ≤ 8 ^ M * (B ^ M * R ^ (2 * M)) := by
      calc sub.card
          ≤ ∑ S ∈ Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M))),
              (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
                ∀ j ∈ S, bad i (tup j) = true).card :=
            Nat.le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
        _ = ∑ _S ∈ Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M))),
              B ^ M * R ^ (2 * M) := Finset.sum_congr rfl hcard_S
        _ = (Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M)))).card *
              (B ^ M * R ^ (2 * M)) := by simp
        _ ≤ 8 ^ M * (B ^ M * R ^ (2 * M)) := by
            apply Nat.mul_le_mul_right
            have hle_all : (Finset.powersetCard M (Finset.univ : Finset (Fin (3 * M)))).card ≤
                (Finset.univ : Finset (Finset (Fin (3 * M)))).card :=
              Finset.card_le_card (Finset.subset_univ _)
            have hall : (Finset.univ : Finset (Finset (Fin (3 * M)))).card = 8 ^ M := by
              rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.pow_mul]
            omega
    calc 10 ^ M * sub.card
        ≤ 10 ^ M * (8 ^ M * (B ^ M * R ^ (2 * M))) := Nat.mul_le_mul_left _ hsub_card
      _ = 8 ^ M * ((10 * B) ^ M * R ^ (2 * M)) := by rw [Nat.mul_pow]; ring
      _ ≤ 8 ^ M * (R ^ M * R ^ (2 * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBi M))
      _ = 8 ^ M * R ^ (3 * M) := by rw [← Nat.pow_add, show M + 2 * M = 3 * M by omega]
  -- Sum over all `i : Fin N`: `10 ^ M * |Union_i bad_i| < 10 ^ M * R ^ (3 * M)`.
  let badAll : Finset (Fin (3 * M) → Fin R) :=
    Finset.univ.biUnion fun i : Fin N =>
      Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
        M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card
  have hN_lt : N * 8 ^ M < 10 ^ M := by
    have hlog : N + 1 < 2 ^ (Nat.log 2 (N + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (N + 1)
    have hstep : 2 * 8 ^ 4 ≤ 10 ^ 4 := by decide
    have hpow : 2 ^ (Nat.log 2 (N + 1) + 2) * 8 ^ M ≤ 10 ^ M := by
      dsimp only [M]
      calc 2 ^ (Nat.log 2 (N + 1) + 2) * 8 ^ (4 * (Nat.log 2 (N + 1) + 2))
          = (2 * 8 ^ 4) ^ (Nat.log 2 (N + 1) + 2) := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ (10 ^ 4) ^ (Nat.log 2 (N + 1) + 2) := Nat.pow_le_pow_left hstep _
        _ = 10 ^ (4 * (Nat.log 2 (N + 1) + 2)) := (Nat.pow_mul 10 4 _).symm
    have hN2 : N < 2 ^ (Nat.log 2 (N + 1) + 2) := by
      have : 2 ^ (Nat.log 2 (N + 1) + 1) ≤ 2 ^ (Nat.log 2 (N + 1) + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hN2 (Nat.pow_pos (by decide))) hpow
  have hbadAll_lt : badAll.card < R ^ (3 * M) := by
    have hmul : 10 ^ M * badAll.card < 10 ^ M * R ^ (3 * M) := by
      calc 10 ^ M * badAll.card
          ≤ 10 ^ M * ∑ i : Fin N, (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
              M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i : Fin N, 10 ^ M * (Finset.univ.filter fun tup : Fin (3 * M) → Fin R =>
              M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _i : Fin N, 8 ^ M * R ^ (3 * M) := Finset.sum_le_sum fun i _ => hsingle i
        _ = (N * 8 ^ M) * R ^ (3 * M) := by simp [Nat.mul_assoc]
        _ < 10 ^ M * R ^ (3 * M) := Nat.mul_lt_mul_of_pos_right hN_lt (Nat.pow_pos hR)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have huniv_card : (Finset.univ : Finset (Fin (3 * M) → Fin R)).card = R ^ (3 * M) := by
    simp
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (3 * M) → Fin R)) ⊆ badAll :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [huniv_card] at hle
    omega
  obtain ⟨tup, htup⟩ := hne
  have hnotbad : tup ∉ badAll := (Finset.mem_sdiff.mp htup).2
  refine ⟨tup, fun i => ?_⟩
  by_contra hge
  have hge' : M ≤ (Finset.univ.filter fun j : Fin (3 * M) => bad i (tup j) = true).card := by omega
  exact hnotbad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hge']⟩)

/-- **Newman's Randomness Reduction for `AM` (`hasAM_newman`):**
Any `HasAMCost f m c` protocol on finite domains `X, Y` reduces to an `AM` protocol with at most
`2 ^ rBits` random strings where `rBits = Nat.log 2 (12 * (Nat.log 2 (|X| * |Y| + 1) + 2)) + 1`,
at cost `(48 * m, 48 * c)` (first amplifying error from `1 / 3` to `1 / 16 ≤ 1 / 10` via `s = 4`). -/
theorem hasAM_newman {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {m c : Nat}
    (h : HasAMCost f m c) :
    let M := 4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2)
    ∃ (prot' : Fin (3 * M) → Fin (2 ^ (48 * m)) → DetCommProtocol X Y Bool),
      (∀ r w, (prot' r w).ccCost ≤ 48 * c) ∧
      (∀ x y, f x y = true →
        2 * (3 * M) ≤ 3 * countFin (fun r => decide (∃ w, (prot' r w).eval x y = true))) ∧
      (∀ x y, f x y = false →
        3 * countFin (fun r => decide (∃ w, (prot' r w).eval x y = true)) ≤ 3 * M) := by
  classical
  intro M
  obtain ⟨R, hR, prot, hcost, htrue, hfalse⟩ := h
  -- Step 1: Amplify `AM` by `48` independent repetitions (`s = 4`, so error `≤ 1 / 16 ≤ 1 / 10`).
  let R1 := R ^ 48
  have hR1 : 0 < R1 := Nat.pow_pos hR
  let eR := finPowEquiv R 48
  let eW := finPowEquiv (2 ^ m) 48
  have heqW : (2 ^ m) ^ 48 = 2 ^ (48 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
  let wDec : Fin (2 ^ (48 * m)) → (Fin 48 → Fin (2 ^ m)) := fun w => eW (Fin.cast heqW.symm w)
  let wEnc : (Fin 48 → Fin (2 ^ m)) → Fin (2 ^ (48 * m)) := fun ws => Fin.cast heqW (eW.symm ws)
  let prot1 : Fin R1 → Fin (2 ^ (48 * m)) → DetCommProtocol X Y Bool := fun rIdx w =>
    majorityProtocol 24 (fun j => prot (eR rIdx j) (wDec w j))
  have hcost1 : ∀ rIdx w, (prot1 rIdx w).ccCost ≤ 48 * c := fun rIdx w =>
    majorityProtocol_ccCost_le 24 _ fun j => hcost (eR rIdx j) (wDec w j)
  -- Check that `∃ w, (prot1 rIdx w).eval x y = true` iff at least `24` of the `48` coordinates accept.
  have hex_iff : ∀ rIdx x y,
      (∃ w : Fin (2 ^ (48 * m)), (prot1 rIdx w).eval x y = true) ↔
      24 ≤ (Finset.univ.filter fun j : Fin 48 =>
        decide (∃ w0 : Fin (2 ^ m), (prot (eR rIdx j) w0).eval x y = true) = true).card := by
    intro rIdx x y
    constructor
    · rintro ⟨w, hw⟩
      dsimp only [prot1] at hw
      rw [majorityProtocol_eval] at hw
      have hge := decide_eq_true_eq.mp hw
      refine Nat.le_trans hge (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      exact ⟨wDec w j, hj⟩
    · intro hge
      let ws : Fin 48 → Fin (2 ^ m) := fun j =>
        if h : ∃ w0 : Fin (2 ^ m), (prot (eR rIdx j) w0).eval x y = true then Classical.choose h
        else ⟨0, Nat.one_le_two_pow⟩
      refine ⟨wEnc ws, ?_⟩
      dsimp only [prot1]
      rw [majorityProtocol_eval, decide_eq_true_eq]
      refine Nat.le_trans hge (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      have hdec : wDec (wEnc ws) j = ws j := by
        dsimp only [wDec, wEnc]
        simp
      rw [hdec]
      dsimp only [ws]
      simp only [hj, ↓reduceDIte]
      exact Classical.choose_spec hj
  -- Step 2: Bound error probability on every `(x, y)` by `1 / 16 ≤ 1 / 10`.
  let N := Fintype.card X * Fintype.card Y
  let eXY : Fin N ≃ X × Y := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let bad : Fin N → Fin R1 → Bool := fun idx rIdx =>
    let xy := eXY idx
    decide (∃ w : Fin (2 ^ (48 * m)), (prot1 rIdx w).eval xy.1 xy.2 = true) != f xy.1 xy.2
  have hbad10 : ∀ idx : Fin N, 10 * countFin (bad idx) ≤ R1 := by
    intro idx
    let x := (eXY idx).1
    let y := (eXY idx).2
    let acc0 : Fin R → Bool := fun r => decide (∃ w0 : Fin (2 ^ m), (prot r w0).eval x y = true)
    have h16 : 16 * countFin (bad idx) ≤ R1 := by
      cases hf : f x y with
      | true =>
          have ht : 2 * R ≤ 3 * countFin acc0 := htrue x y hf
          have hcomp := countFin_add_countFin_not acc0
          have h3 : 3 * countFin (fun r => !acc0 r) ≤ R := by omega
          have hamp := majority_amp_two_pow (fun r => !acc0 r) h3 4
          have hle : countFin (bad idx) ≤
              (Finset.univ.filter fun tup : Fin 48 → Fin R =>
                24 ≤ (Finset.univ.filter fun j : Fin 48 => (!acc0 (tup j)) = true).card).card := by
            dsimp only [countFin]
            rw [← Finset.card_image_of_injective _ eR.injective]
            apply Finset.card_le_card
            intro tup htup
            obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
            have hbi := (Finset.mem_filter.mp hrIdx).2
            dsimp only [bad] at hbi
            change (decide (∃ w, (prot1 rIdx w).eval x y = true) != f x y) = true at hbi
            rw [hf] at hbi
            have hno : ¬ ∃ w, (prot1 rIdx w).eval x y = true := by
              intro hex; simp [hex] at hbi
            have hlt : ¬ (24 ≤ (Finset.univ.filter fun j : Fin 48 =>
                acc0 (eR rIdx j) = true).card) := fun hge => hno ((hex_iff rIdx x y).mpr hge)
            have htot := countFin_add_countFin_not (fun j : Fin 48 => acc0 (eR rIdx j))
            dsimp only [countFin] at htot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          exact Nat.le_trans (Nat.mul_le_mul_left 16 hle) hamp
      | false =>
          have h3 : 3 * countFin acc0 ≤ R := hfalse x y hf
          have hamp := majority_amp_two_pow acc0 h3 4
          have hle : countFin (bad idx) ≤
              (Finset.univ.filter fun tup : Fin 48 → Fin R =>
                24 ≤ (Finset.univ.filter fun j : Fin 48 => acc0 (tup j) = true).card).card := by
            dsimp only [countFin]
            rw [← Finset.card_image_of_injective _ eR.injective]
            apply Finset.card_le_card
            intro tup htup
            obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
            have hbi := (Finset.mem_filter.mp hrIdx).2
            dsimp only [bad] at hbi
            change (decide (∃ w, (prot1 rIdx w).eval x y = true) != f x y) = true at hbi
            rw [hf] at hbi
            have hex : ∃ w, (prot1 rIdx w).eval x y = true := by
              by_contra hno; simp [hno] at hbi
            have hge := (hex_iff rIdx x y).mp hex
            simpa [Finset.mem_filter, acc0] using hge
          exact Nat.le_trans (Nat.mul_le_mul_left 16 hle) hamp
    omega
  -- Step 3: Apply `newman_sample_exists`.
  obtain ⟨tup, htup⟩ := newman_sample_exists hR1 bad hbad10
  refine ⟨fun j w => prot1 (tup j) w, fun j w => hcost1 (tup j) w, ?_, ?_⟩
  · intro x y ht
    have hlt := htup (eXY.symm (x, y))
    have heq : (Finset.univ.filter fun j : Fin (3 * M) => bad (eXY.symm (x, y)) (tup j) = true) =
        Finset.univ.filter fun j : Fin (3 * M) =>
          (!decide (∃ w, (prot1 (tup j) w).eval x y = true)) = true := by
      ext j
      simp [bad, ht]
    rw [heq] at hlt
    have hcomp := countFin_add_countFin_not
      (fun j : Fin (3 * M) => decide (∃ w, (prot1 (tup j) w).eval x y = true))
    dsimp only [countFin, M, N] at hlt hcomp ⊢
    omega
  · intro x y hf
    have hlt := htup (eXY.symm (x, y))
    have heq : (Finset.univ.filter fun j : Fin (3 * M) => bad (eXY.symm (x, y)) (tup j) = true) =
        Finset.univ.filter fun j : Fin (3 * M) =>
          decide (∃ w, (prot1 (tup j) w).eval x y = true) = true := by
      ext j
      simp [bad, hf]
    rw [heq] at hlt
    dsimp only [countFin, M, N] at hlt ⊢
    omega

/-- Modular addition on `Fin N` for `0 < N`. -/
private def addModFin {N : Nat} (hN : 0 < N) (a b : Fin N) : Fin N :=
  ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩

/-- **Sipser–Gács–Lautemann Shifting Lemma (`sgl_shift_equiv`):**
For any `0 < N`, `k : Nat`, and subset `S : Finset (Fin N)`:
1. If `k * (N - S.card) < N`, then for every shift tuple `s : Fin k → Fin N` there exists
   `r : Fin N` such that `∀ i, addModFin hN r (s i) ∈ S`.
2. If `N * S.card ^ k < N ^ k`, then there exists `s : Fin k → Fin N` such that for every
   `r : Fin N`, `¬ ∀ i, addModFin hN r (s i) ∈ S`. -/
theorem sgl_shift_equiv {N k : Nat} (hN : 0 < N) (S : Finset (Fin N)) :
    (k * (N - S.card) < N →
      ∀ s : Fin k → Fin N, ∃ r : Fin N, ∀ i : Fin k, addModFin hN r (s i) ∈ S) ∧
    (N * S.card ^ k < N ^ k →
      ∃ s : Fin k → Fin N, ∀ r : Fin N, ¬ ∀ i : Fin k, addModFin hN r (s i) ∈ S) := by
  classical
  have hshift_bij : ∀ a : Fin N, Function.Bijective (fun b : Fin N => addModFin hN a b) := by
    intro a
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro b₁ b₂ h
    have hv := congrArg Fin.val h
    dsimp only [addModFin] at hv
    have hb1 := b₁.isLt; have hb2 := b₂.isLt; have ha := a.isLt
    apply Fin.ext
    by_cases h1 : a.val + b₁.val < N <;> by_cases h2 : a.val + b₂.val < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift_bij_left : ∀ b : Fin N, Function.Bijective (fun a : Fin N => addModFin hN a b) := by
    intro b
    have heq : (fun a : Fin N => addModFin hN a b) = (fun a => addModFin hN b a) := by
      funext a; apply Fin.ext; dsimp only [addModFin]; rw [Nat.add_comm]
    rw [heq]; exact hshift_bij b
  constructor
  · intro hsmall s
    let badR : Finset (Fin N) :=
      Finset.univ.biUnion fun i : Fin k =>
        Finset.univ.filter fun r : Fin N => addModFin hN r (s i) ∉ S
    have hbad_i : ∀ i : Fin k,
        (Finset.univ.filter fun r : Fin N => addModFin hN r (s i) ∉ S).card = N - S.card := by
      intro i
      let e := Equiv.ofBijective _ (hshift_bij_left (s i))
      have heq : (Finset.univ.filter fun r : Fin N => addModFin hN r (s i) ∉ S).card =
          (Finset.univ.filter fun u : Fin N => u ∉ S).card := by
        rw [← Finset.card_image_of_injective _ e.injective]
        congr 1; ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hu
          refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
          have happ : addModFin hN (e.symm u) (s i) = u := e.apply_symm_apply u
          rwa [happ]
      rw [heq]
      have hsc : (Finset.univ.filter fun u : Fin N => u ∉ S) = Sᶜ := by ext u; simp
      rw [hsc, Finset.card_compl, Fintype.card_fin]
    have hbad_lt : badR.card < N := by
      calc badR.card
          ≤ ∑ i : Fin k, (Finset.univ.filter fun r : Fin N => addModFin hN r (s i) ∉ S).card :=
            Finset.card_biUnion_le
        _ = k * (N - S.card) := by simp [hbad_i]
        _ < N := hsmall
    have hne : (Finset.univ \ badR).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨r, hr⟩ := hne
    have hnr : r ∉ badR := (Finset.mem_sdiff.mp hr).2
    refine ⟨r, fun i => ?_⟩
    by_contra hni
    exact hnr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hni]⟩)
  · intro hsmall
    let badS : Finset (Fin k → Fin N) :=
      Finset.univ.biUnion fun r : Fin N =>
        Finset.univ.filter fun s : Fin k → Fin N => ∀ i : Fin k, addModFin hN r (s i) ∈ S
    have hbad_r : ∀ r : Fin N,
        (Finset.univ.filter fun s : Fin k → Fin N =>
          ∀ i : Fin k, addModFin hN r (s i) ∈ S).card = S.card ^ k := by
      intro r
      let e := Equiv.ofBijective _ (hshift_bij r)
      let T : Finset (Fin N) := Finset.univ.filter fun u => e u ∈ S
      have hTcard : T.card = S.card := by
        rw [← Finset.card_image_of_injective _ e.injective]
        congr 1; ext v
        simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu,
          fun hv => ⟨e.symm v, by simpa using hv, e.apply_symm_apply v⟩⟩
      have heq : (Finset.univ.filter fun s : Fin k → Fin N =>
          ∀ i : Fin k, addModFin hN r (s i) ∈ S) = Fintype.piFinset (fun _ : Fin k => T) := by
        ext s; simp [T, e]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hTcard]
    have hbad_lt : badS.card < N ^ k := by
      calc badS.card
          ≤ ∑ r : Fin N, (Finset.univ.filter fun s : Fin k → Fin N =>
              ∀ i : Fin k, addModFin hN r (s i) ∈ S).card := Finset.card_biUnion_le
        _ = N * S.card ^ k := by simp [hbad_r]
        _ < N ^ k := hsmall
    have hne : (Finset.univ \ badS).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at hle
      omega
    obtain ⟨s, hs⟩ := hne
    have hns : s ∉ badS := (Finset.mem_sdiff.mp hs).2
    refine ⟨s, fun r hall => ?_⟩
    exact hns (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hall]⟩)

/-- Shared numeric bounds for Sipser–Gács–Lautemann amplification parameters. -/
private theorem sgl_numeric_bounds {r0 N : Nat} :
    let k := 12 * r0 + 1
    let t := 6 * (Nat.log 2 (k + 1) + 2)
    N ≤ 2 ^ (2 * t * r0) →
    k * 8 ^ t < 9 ^ t ∧ N * (8 ^ t) ^ k < (9 ^ t) ^ k := by
  intro k t hN_le
  constructor
  · have hlog : k + 1 < 2 ^ (Nat.log 2 (k + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (k + 1)
    have hbase : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
    have hpow : 2 ^ (Nat.log 2 (k + 1) + 2) * 8 ^ t ≤ 9 ^ t := by
      dsimp only [t]
      calc 2 ^ (Nat.log 2 (k + 1) + 2) * 8 ^ (6 * (Nat.log 2 (k + 1) + 2))
          = (2 * 8 ^ 6) ^ (Nat.log 2 (k + 1) + 2) := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ (9 ^ 6) ^ (Nat.log 2 (k + 1) + 2) := Nat.pow_le_pow_left hbase _
        _ = 9 ^ (6 * (Nat.log 2 (k + 1) + 2)) := (Nat.pow_mul 9 6 _).symm
    have hk2 : k < 2 ^ (Nat.log 2 (k + 1) + 2) := by
      have : 2 ^ (Nat.log 2 (k + 1) + 1) ≤ 2 ^ (Nat.log 2 (k + 1) + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk2 (Nat.pow_pos (by decide))) hpow
  · have ht_pos : 1 ≤ t := by dsimp only [t]; omega
    have h12 : 4 ^ r0 * 8 ^ (12 * r0) ≤ 9 ^ (12 * r0) := by
      have hstep : 4 * 8 ^ 12 ≤ 9 ^ 12 := by decide
      calc 4 ^ r0 * 8 ^ (12 * r0)
          = (4 * 8 ^ 12) ^ r0 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ (9 ^ 12) ^ r0 := Nat.pow_le_pow_left hstep r0
        _ = 9 ^ (12 * r0) := (Nat.pow_mul 9 12 r0).symm
    have h8lt9 : 8 ^ t < 9 ^ t := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4eq : 2 ^ (2 * t * r0) = (4 ^ r0) ^ t := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1; ring
    have h8eq : (8 ^ t) ^ k = (8 ^ (12 * r0)) ^ t * 8 ^ t := by
      dsimp only [k]
      rw [Nat.pow_succ, ← Nat.pow_mul, Nat.mul_comm t (12 * r0), Nat.pow_mul]
    calc N * (8 ^ t) ^ k
        ≤ 2 ^ (2 * t * r0) * (8 ^ t) ^ k := Nat.mul_le_mul_right _ hN_le
      _ = (4 ^ r0) ^ t * ((8 ^ (12 * r0)) ^ t * 8 ^ t) := by rw [h4eq, h8eq]
      _ = (4 ^ r0 * 8 ^ (12 * r0)) ^ t * 8 ^ t := by rw [Nat.mul_pow]; ring
      _ ≤ (9 ^ (12 * r0)) ^ t * 8 ^ t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h12 t)
      _ < (9 ^ (12 * r0)) ^ t * 9 ^ t :=
          Nat.mul_lt_mul_of_pos_left h8lt9 (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (9 ^ t) ^ k := by
          dsimp only [k]
          rw [Nat.pow_succ, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (12 * r0) t]

/-- Helper performing Sipser–Gács–Lautemann shifting for an `AM` protocol with `3 * M` random coins
using opaque numeric parameters `M, r0, k, t` to keep elaboration fast. -/
private theorem hasAM_to_hasPi2_aux {X Y : Type} {f : X → Y → Bool} {m1 c1 M r0 k t : Nat}
    (hMpos : 0 < 3 * M) (hlt_r0 : 3 * M < 2 ^ r0)
    (hk : k = 12 * r0 + 1) (ht : t = 6 * (Nat.log 2 (k + 1) + 2))
    (prot0 : Fin (3 * M) → Fin (2 ^ m1) → DetCommProtocol X Y Bool)
    (hcost0 : ∀ r w, (prot0 r w).ccCost ≤ c1)
    (htrue0 : ∀ x y, f x y = true →
      2 * (3 * M) ≤ 3 * countFin (fun r => decide (∃ w, (prot0 r w).eval x y = true)))
    (hfalse0 : ∀ x y, f x y = false →
      3 * countFin (fun r => decide (∃ w, (prot0 r w).eval x y = true)) ≤ 3 * M) :
    HasPi2Cost f (k * (2 * t * r0)) (2 * t * r0 + k * (2 * t * m1)) (k * (2 * t * c1)) := by
  classical
  let N := (3 * M) ^ (2 * t)
  have hNpos : 0 < N := Nat.pow_pos hMpos
  have hN_le : N ≤ 2 ^ (2 * t * r0) := by
    have hpow_le : (3 * M) ^ (2 * t) ≤ (2 ^ r0) ^ (2 * t) :=
      Nat.pow_le_pow_left (Nat.le_of_lt hlt_r0) (2 * t)
    have hpow_eq : (2 ^ r0) ^ (2 * t) = 2 ^ (2 * t * r0) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    exact hpow_eq ▸ hpow_le
  let eR := finPowEquiv (3 * M) (2 * t)
  let eW := finPowEquiv (2 ^ m1) (2 * t)
  have heqW1 : (2 ^ m1) ^ (2 * t) = 2 ^ (2 * t * m1) := by rw [← Nat.pow_mul, Nat.mul_comm]
  let wDec1 : Fin (2 ^ (2 * t * m1)) → (Fin (2 * t) → Fin (2 ^ m1)) :=
    fun w => eW (Fin.cast heqW1.symm w)
  let wEnc1 : (Fin (2 * t) → Fin (2 ^ m1)) → Fin (2 ^ (2 * t * m1)) :=
    fun ws => Fin.cast heqW1 (eW.symm ws)
  let prot1 : Fin N → Fin (2 ^ (2 * t * m1)) → DetCommProtocol X Y Bool := fun rIdx w =>
    majorityProtocol t (fun j => prot0 (eR rIdx j) (wDec1 w j))
  have hcost1 : ∀ rIdx w, (prot1 rIdx w).ccCost ≤ 2 * t * c1 := fun rIdx w =>
    majorityProtocol_ccCost_le t _ fun j => hcost0 (eR rIdx j) (wDec1 w j)
  have hex1_iff : ∀ rIdx x y,
      (∃ w : Fin (2 ^ (2 * t * m1)), (prot1 rIdx w).eval x y = true) ↔
      t ≤ (Finset.univ.filter fun j : Fin (2 * t) =>
        decide (∃ w0 : Fin (2 ^ m1), (prot0 (eR rIdx j) w0).eval x y = true) = true).card := by
    intro rIdx x y
    constructor
    · rintro ⟨w, hw⟩
      dsimp only [prot1] at hw
      rw [majorityProtocol_eval] at hw
      refine Nat.le_trans (decide_eq_true_eq.mp hw) (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      exact ⟨wDec1 w j, hj⟩
    · intro hge
      let ws : Fin (2 * t) → Fin (2 ^ m1) := fun j =>
        if h : ∃ w0 : Fin (2 ^ m1), (prot0 (eR rIdx j) w0).eval x y = true then Classical.choose h
        else ⟨0, Nat.one_le_two_pow⟩
      refine ⟨wEnc1 ws, ?_⟩
      dsimp only [prot1]
      rw [majorityProtocol_eval, decide_eq_true_eq]
      refine Nat.le_trans hge (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      have hdec : wDec1 (wEnc1 ws) j = ws j := by dsimp only [wDec1, wEnc1]; simp
      rw [hdec]; dsimp only [ws]; simp only [hj, ↓reduceDIte]; exact Classical.choose_spec hj
  let Ubits := 2 * t * r0
  let Wbits := 2 * t * m1
  have heqU : (2 ^ Ubits) ^ k = 2 ^ (k * Ubits) := by rw [← Nat.pow_mul, Nat.mul_comm]
  let eU := finPowEquiv (2 ^ Ubits) k
  let decU : Fin (2 ^ (k * Ubits)) → (Fin k → Fin N) := fun u i =>
    let raw := (eU (Fin.cast heqU.symm u) i).val
    ⟨raw % N, Nat.mod_lt _ hNpos⟩
  let encU : (Fin k → Fin N) → Fin (2 ^ (k * Ubits)) := fun s =>
    Fin.cast heqU (eU.symm fun i => ⟨(s i).val, Nat.lt_of_lt_of_le (s i).isLt hN_le⟩)
  have hdec_encU : ∀ s : Fin k → Fin N, decU (encU s) = s := by
    intro s; funext i; apply Fin.ext
    dsimp only [decU, encU]
    have hcast : Fin.cast heqU.symm (Fin.cast heqU (eU.symm fun j =>
        (⟨(s j).val, Nat.lt_of_lt_of_le (s j).isLt hN_le⟩ : Fin (2 ^ Ubits)))) =
        eU.symm fun j => ⟨(s j).val, Nat.lt_of_lt_of_le (s j).isLt hN_le⟩ := by
      apply Fin.ext; rfl
    rw [hcast, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt (s i).isLt
  have heqV : 2 ^ Ubits * (2 ^ Wbits) ^ k = 2 ^ (Ubits + k * Wbits) := by
    rw [← Nat.pow_mul, Nat.mul_comm Wbits k, ← Nat.pow_add]
  let eV : Fin (2 ^ (Ubits + k * Wbits)) ≃ Fin (2 ^ Ubits) × (Fin k → Fin (2 ^ Wbits)) :=
    (finCongr heqV.symm).trans
      ((finProdFinEquiv (m := 2 ^ Ubits) (n := (2 ^ Wbits) ^ k)).symm.trans
        (Equiv.prodCongr (Equiv.refl _) (finPowEquiv (2 ^ Wbits) k)))
  let protPi : Fin (2 ^ (k * Ubits)) → Fin (2 ^ (Ubits + k * Wbits)) → DetCommProtocol X Y Bool :=
    fun u v =>
      let s := decU u
      let pv := eV v
      let r : Fin N := ⟨pv.1.val % N, Nat.mod_lt _ hNpos⟩
      let ws := pv.2
      runProtocolList ((List.finRange k).map fun i => prot1 (addModFin hNpos r (s i)) (ws i))
        (fun bs => bs.all id)
  refine ⟨protPi, ?_, ?_⟩
  · intro u v
    dsimp only [protPi]
    have h1 := runProtocolList_ccCost_le (2 * t * c1)
      ((List.finRange k).map fun i =>
        prot1 (addModFin hNpos ⟨(eV v).1.val % N, Nat.mod_lt _ hNpos⟩ (decU u i)) ((eV v).2 i))
      (fun bs => bs.all id)
      (fun q hq => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq; exact hcost1 _ _)
    simpa [List.length_map, List.length_finRange] using h1
  · have ⟨hk89, hN89⟩ : k * 8 ^ t < 9 ^ t ∧ N * (8 ^ t) ^ k < (9 ^ t) ^ k := by
      subst hk; subst ht
      exact sgl_numeric_bounds (r0 := r0) (N := N) hN_le
    intro x y
    let S : Finset (Fin N) :=
      Finset.univ.filter fun r : Fin N =>
        ∃ w : Fin (2 ^ Wbits), (prot1 r w).eval x y = true
    have hprotPi_iff : ∀ u, (∃ v, (protPi u v).eval x y = true) ↔
        ∃ r : Fin N, ∀ i : Fin k, addModFin hNpos r (decU u i) ∈ S := by
      intro u
      constructor
      · rintro ⟨v, hv⟩
        dsimp only [protPi] at hv
        rw [runProtocolList_eval, List.map_map, List.all_eq_true] at hv
        refine ⟨⟨(eV v).1.val % N, Nat.mod_lt _ hNpos⟩, fun i => ?_⟩
        have hi := hv (prot1 (addModFin hNpos ⟨(eV v).1.val % N, Nat.mod_lt _ hNpos⟩ (decU u i))
            ((eV v).2 i) |>.eval x y)
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eV v).2 i, hi⟩⟩
      · rintro ⟨r, hr⟩
        let ws : Fin k → Fin (2 ^ Wbits) := fun i =>
          Classical.choose (Finset.mem_filter.mp (hr i)).2
        let rU : Fin (2 ^ Ubits) := ⟨r.val, Nat.lt_of_lt_of_le r.isLt hN_le⟩
        refine ⟨eV.symm (rU, ws), ?_⟩
        dsimp only [protPi]
        rw [runProtocolList_eval, List.map_map, List.all_eq_true]
        intro b hb
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
        simp only [Equiv.apply_symm_apply, rU, Nat.mod_eq_of_lt r.isLt]
        exact Classical.choose_spec (Finset.mem_filter.mp (hr i)).2
    let acc0 : Fin (3 * M) → Bool := fun r =>
      decide (∃ w0 : Fin (2 ^ m1), (prot0 r w0).eval x y = true)
    constructor
    · intro ht u
      rw [hprotPi_iff u]
      have hcomp := countFin_add_countFin_not acc0
      have h3 : 3 * countFin (fun r => !acc0 r) ≤ 3 * M := by
        have h0 : 2 * (3 * M) ≤ 3 * countFin acc0 := htrue0 x y ht
        omega
      have hamp := majority_amp_pow (fun r => !acc0 r) h3 t
      have hSc_le : 9 ^ t * (N - S.card) ≤ 8 ^ t * N := by
        have hSc_eq : N - S.card = (Finset.univ.filter fun r : Fin N => r ∉ S).card := by
          have : (Finset.univ.filter fun r : Fin N => r ∉ S) = Sᶜ := by ext r; simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [hSc_eq]
        have hle : (Finset.univ.filter fun r : Fin N => r ∉ S).card ≤
            (Finset.univ.filter fun tup : Fin (2 * t) → Fin (3 * M) =>
              t ≤ (Finset.univ.filter fun j : Fin (2 * t) => (!acc0 (tup j)) = true).card).card := by
          rw [← Finset.card_image_of_injective _ eR.injective]
          apply Finset.card_le_card
          intro tup htup
          obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
          have hnr : rIdx ∉ S := (Finset.mem_filter.mp hrIdx).2
          have hno : ¬ ∃ w, (prot1 rIdx w).eval x y = true := fun hex =>
            hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
          have hlt : ¬ (t ≤ (Finset.univ.filter fun j : Fin (2 * t) =>
              acc0 (eR rIdx j) = true).card) := fun hge => hno ((hex1_iff rIdx x y).mpr hge)
          have htot := countFin_add_countFin_not (fun j : Fin (2 * t) => acc0 (eR rIdx j))
          dsimp only [countFin] at htot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hamp
      have hsmall : k * (N - S.card) < N := by
        apply Nat.lt_of_mul_lt_mul_left (a := 9 ^ t)
        calc 9 ^ t * (k * (N - S.card))
            = k * (9 ^ t * (N - S.card)) := by ac_rfl
          _ ≤ k * (8 ^ t * N) := Nat.mul_le_mul_left k hSc_le
          _ = (k * 8 ^ t) * N := by ac_rfl
          _ < 9 ^ t * N := Nat.mul_lt_mul_of_pos_right hk89 hNpos
      exact (sgl_shift_equiv hNpos S).1 hsmall (decU u)
    · intro hall
      cases hf : f x y with
      | true => rfl
      | false =>
          have h3 : 3 * countFin acc0 ≤ 3 * M := hfalse0 x y hf
          have hamp := majority_amp_pow acc0 h3 t
          have hS_le : 9 ^ t * S.card ≤ 8 ^ t * N := by
            have hle : S.card ≤
                (Finset.univ.filter fun tup : Fin (2 * t) → Fin (3 * M) =>
                  t ≤ (Finset.univ.filter fun j : Fin (2 * t) => acc0 (tup j) = true).card).card := by
              rw [← Finset.card_image_of_injective _ eR.injective]
              apply Finset.card_le_card
              intro tup htup
              obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
              have hex := (Finset.mem_filter.mp hrIdx).2
              simpa [Finset.mem_filter, acc0] using (hex1_iff rIdx x y).mp hex
            exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hamp
          have hsmall : N * S.card ^ k < N ^ k := by
            apply Nat.lt_of_mul_lt_mul_left (a := (9 ^ t) ^ k)
            calc (9 ^ t) ^ k * (N * S.card ^ k)
                = N * (9 ^ t * S.card) ^ k := by rw [Nat.mul_pow]; ac_rfl
              _ ≤ N * (8 ^ t * N) ^ k := Nat.mul_le_mul_left N (Nat.pow_le_pow_left hS_le k)
              _ = (N * (8 ^ t) ^ k) * N ^ k := by rw [Nat.mul_pow]; ac_rfl
              _ < (9 ^ t) ^ k * N ^ k := Nat.mul_lt_mul_of_pos_right hN89 (Nat.pow_pos hNpos)
          obtain ⟨s, hs⟩ := (sgl_shift_equiv hNpos S).2 hsmall
          obtain ⟨r, hr⟩ := (hprotPi_iff (encU s)).mp (hall (encU s))
          rw [hdec_encU] at hr
          exact False.elim (hs r hr)

/-- **Sipser–Gács–Lautemann Simulation of `AM` in `Π₂` (`hasAM_to_hasPi2`):**
Every `HasAMCost f m c` protocol on finite domains `X, Y` simulates in `Π₂` with polylogarithmic
overhead in `log |X| + log |Y|`, `m`, and `c` (combining Newman randomness reduction, majority
amplification, and `sgl_shift_equiv`). -/
theorem hasAM_to_hasPi2 {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {m c : Nat}
    (h : HasAMCost f m c) :
    let M := 4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2)
    let r0 := Nat.log 2 (3 * M) + 1
    let k := 12 * r0 + 1
    let t := 6 * (Nat.log 2 (k + 1) + 2)
    HasPi2Cost f (k * (2 * t * r0)) (2 * t * r0 + k * (2 * t * (48 * m)))
      (k * (2 * t * (48 * c))) := by
  intro M r0 k t
  obtain ⟨prot0, hcost0, htrue0, hfalse0⟩ := hasAM_newman h
  exact hasAM_to_hasPi2_aux (M := M) (r0 := r0) (k := k) (t := t)
    (by dsimp only [M]; omega) (Nat.lt_pow_succ_log_self (by decide) (3 * M)) rfl rfl
    prot0 hcost0 htrue0 hfalse0

/-- **`BPP` Simulates in `Σ₂` (`hasBPP_to_hasSigma2`):**
Via negation closure of `BPP`, `BPP → AM → Π₂`, and `Σ₂ ↔ Π₂(¬f)`. -/
theorem hasBPP_to_hasSigma2 {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Nat}
    (h : HasBPPCost f c) :
    let M := 4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2)
    let r0 := Nat.log 2 (3 * M) + 1
    let k := 12 * r0 + 1
    let t := 6 * (Nat.log 2 (k + 1) + 2)
    HasSigma2Cost f (k * (2 * t * r0)) (2 * t * r0 + k * (2 * t * (48 * 0)))
      (k * (2 * t * (48 * (12 * (0 + 2) * c)))) := by
  have hneg : HasBPPCost (negFn f) c := hasBPP_neg h
  have hpi2 := hasAM_to_hasPi2 (hasMA_to_hasAM (hasBPP_to_hasMA hneg))
  exact (hasSigma2_iff_hasPi2_neg f _ _ _).mpr hpi2

/-- Helper performing Sipser–Gács–Lautemann shifting for `MA` with `3 * M` random coins using
opaque numeric parameters `M, r0, k, t` to avoid `whnf` blowups. -/
private theorem hasMA_to_hasSigma2_aux {X Y : Type} {f : X → Y → Bool} {m c1 M r0 k t : Nat}
    (hMpos : 0 < 3 * M) (hlt_r0 : 3 * M < 2 ^ r0)
    (hk : k = 12 * r0 + 1) (ht : t = 6 * (Nat.log 2 (k + 1) + 2))
    (prot2 : Fin (2 ^ m) → Fin (3 * M) → DetCommProtocol X Y Bool)
    (hcost2 : ∀ w j, (prot2 w j).ccCost ≤ c1)
    (htrue2 : ∀ x y, f x y = true → ∃ w : Fin (2 ^ m),
      3 * countFin (fun j : Fin (3 * M) => !(prot2 w j).eval x y) ≤ 3 * M)
    (hfalse2 : ∀ x y, f x y = false → ∀ w : Fin (2 ^ m),
      3 * countFin (fun j : Fin (3 * M) => (prot2 w j).eval x y) ≤ 3 * M) :
    HasSigma2Cost f (m + k * (2 * t * r0)) (2 * t * r0) (k * (2 * t * c1)) := by
  classical
  let N := (3 * M) ^ (2 * t)
  have hNpos : 0 < N := Nat.pow_pos hMpos
  have hN_le : N ≤ 2 ^ (2 * t * r0) := by
    have hpow_le : (3 * M) ^ (2 * t) ≤ (2 ^ r0) ^ (2 * t) :=
      Nat.pow_le_pow_left (Nat.le_of_lt hlt_r0) (2 * t)
    have hpow_eq : (2 ^ r0) ^ (2 * t) = 2 ^ (2 * t * r0) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    exact hpow_eq ▸ hpow_le
  let eR2 := finPowEquiv (3 * M) (2 * t)
  let prot3 : Fin (2 ^ m) → Fin N → DetCommProtocol X Y Bool := fun w rIdx =>
    majorityProtocol t (fun j => prot2 w (eR2 rIdx j))
  have hcost3 : ∀ w rIdx, (prot3 w rIdx).ccCost ≤ 2 * t * c1 := fun w rIdx =>
    majorityProtocol_ccCost_le t _ fun j => hcost2 w (eR2 rIdx j)
  let Ubits := 2 * t * r0
  have heqU : 2 ^ m * (2 ^ Ubits) ^ k = 2 ^ (m + k * Ubits) := by
    rw [← Nat.pow_mul, Nat.mul_comm Ubits k, ← Nat.pow_add]
  let eU : Fin (2 ^ (m + k * Ubits)) ≃ Fin (2 ^ m) × (Fin k → Fin (2 ^ Ubits)) :=
    (finCongr heqU.symm).trans
      ((finProdFinEquiv (m := 2 ^ m) (n := (2 ^ Ubits) ^ k)).symm.trans
        (Equiv.prodCongr (Equiv.refl _) (finPowEquiv (2 ^ Ubits) k)))
  let protSig : Fin (2 ^ (m + k * Ubits)) → Fin (2 ^ Ubits) → DetCommProtocol X Y Bool :=
    fun u v =>
      let pu := eU u
      let w := pu.1
      let s : Fin k → Fin N := fun i => ⟨(pu.2 i).val % N, Nat.mod_lt _ hNpos⟩
      let r : Fin N := ⟨v.val % N, Nat.mod_lt _ hNpos⟩
      runProtocolList ((List.finRange k).map fun i => prot3 w (addModFin hNpos r (s i)))
        (fun bs => bs.any id)
  refine ⟨protSig, ?_, ?_⟩
  · intro u v
    dsimp only [protSig]
    have h1 := runProtocolList_ccCost_le (2 * t * c1)
      ((List.finRange k).map fun i =>
        prot3 (eU u).1 (addModFin hNpos ⟨v.val % N, Nat.mod_lt _ hNpos⟩
          ⟨((eU u).2 i).val % N, Nat.mod_lt _ hNpos⟩))
      (fun bs => bs.any id)
      (fun q hq => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq; exact hcost3 _ _)
    simpa [List.length_map, List.length_finRange] using h1
  · have ⟨hk89, hN89⟩ : k * 8 ^ t < 9 ^ t ∧ N * (8 ^ t) ^ k < (9 ^ t) ^ k := by
      subst hk; subst ht
      exact sgl_numeric_bounds (r0 := r0) (N := N) hN_le
    intro x y
    constructor
    · intro ht
      obtain ⟨w, hbad2⟩ := htrue2 x y ht
      let Bset : Finset (Fin N) := Finset.univ.filter fun r : Fin N => (prot3 w r).eval x y = false
      have hB_le : 9 ^ t * Bset.card ≤ 8 ^ t * N := by
        have hamp := majority_amp_pow (fun j : Fin (3 * M) => !(prot2 w j).eval x y) hbad2 t
        have hle : Bset.card ≤
            (Finset.univ.filter fun tup : Fin (2 * t) → Fin (3 * M) =>
              t ≤ (Finset.univ.filter fun j : Fin (2 * t) =>
                (!(prot2 w (tup j)).eval x y) = true).card).card := by
          rw [← Finset.card_image_of_injective _ eR2.injective]
          apply Finset.card_le_card
          intro tup htup
          obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
          have hf3 := (Finset.mem_filter.mp hrIdx).2
          dsimp only [prot3] at hf3
          rw [majorityProtocol_eval] at hf3
          have hlt := decide_eq_false_iff_not.mp hf3
          have htot := countFin_add_countFin_not (fun j : Fin (2 * t) => (prot2 w (eR2 rIdx j)).eval x y)
          dsimp only [countFin] at htot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hamp
      have hsmall : N * Bset.card ^ k < N ^ k := by
        apply Nat.lt_of_mul_lt_mul_left (a := (9 ^ t) ^ k)
        calc (9 ^ t) ^ k * (N * Bset.card ^ k)
            = N * (9 ^ t * Bset.card) ^ k := by rw [Nat.mul_pow]; ac_rfl
          _ ≤ N * (8 ^ t * N) ^ k := Nat.mul_le_mul_left N (Nat.pow_le_pow_left hB_le k)
          _ = (N * (8 ^ t) ^ k) * N ^ k := by rw [Nat.mul_pow]; ac_rfl
          _ < (9 ^ t) ^ k * N ^ k := Nat.mul_lt_mul_of_pos_right hN89 (Nat.pow_pos hNpos)
      obtain ⟨s, hs⟩ := (sgl_shift_equiv hNpos Bset).2 hsmall
      let sU : Fin k → Fin (2 ^ Ubits) := fun i => ⟨(s i).val, Nat.lt_of_lt_of_le (s i).isLt hN_le⟩
      refine ⟨eU.symm (w, sU), fun v => ?_⟩
      dsimp only [protSig]
      rw [runProtocolList_eval, List.map_map, List.any_eq_true]
      simp only [Equiv.apply_symm_apply]
      let r : Fin N := ⟨v.val % N, Nat.mod_lt _ hNpos⟩
      have hnotall := hs r
      push Not at hnotall
      obtain ⟨i, hi⟩ := hnotall
      have htrue3 : (prot3 w (addModFin hNpos r (s i))).eval x y = true := by
        have hnf : (prot3 w (addModFin hNpos r (s i))).eval x y ≠ false := fun hf =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
        exact Bool.eq_true_of_not_eq_false hnf
      refine ⟨true, List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩, rfl⟩
      have hsi : (⟨(sU i).val % N, Nat.mod_lt _ hNpos⟩ : Fin N) = s i := by
        apply Fin.ext; dsimp only [sU]; exact Nat.mod_eq_of_lt (s i).isLt
      dsimp only [Function.comp_apply]
      rw [hsi]; exact htrue3
    · rintro ⟨u, hu⟩
      cases hf : f x y with
      | true => rfl
      | false =>
          let w := (eU u).1
          let s : Fin k → Fin N := fun i => ⟨((eU u).2 i).val % N, Nat.mod_lt _ hNpos⟩
          have hbad2 : 3 * countFin (fun j : Fin (3 * M) => (prot2 w j).eval x y) ≤ 3 * M :=
            hfalse2 x y hf w
          let Aset : Finset (Fin N) := Finset.univ.filter fun r : Fin N => (prot3 w r).eval x y = true
          have hA_le : 9 ^ t * Aset.card ≤ 8 ^ t * N := by
            have hamp := majority_amp_pow (fun j : Fin (3 * M) => (prot2 w j).eval x y) hbad2 t
            have hle : Aset.card ≤
                (Finset.univ.filter fun tup : Fin (2 * t) → Fin (3 * M) =>
                  t ≤ (Finset.univ.filter fun j : Fin (2 * t) =>
                    (prot2 w (tup j)).eval x y = true).card).card := by
              rw [← Finset.card_image_of_injective _ eR2.injective]
              apply Finset.card_le_card
              intro tup htup
              obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
              have ht3 := (Finset.mem_filter.mp hrIdx).2
              dsimp only [prot3] at ht3
              rw [majorityProtocol_eval] at ht3
              simpa [Finset.mem_filter] using decide_eq_true_eq.mp ht3
            exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hamp
          have hsmall : k * (N - Asetᶜ.card) < N := by
            have hcc : N - Asetᶜ.card = Aset.card := by
              rw [Finset.card_compl, Fintype.card_fin]
              have hleN : Aset.card ≤ N := by simpa using Aset.card_le_univ
              omega
            rw [hcc]
            apply Nat.lt_of_mul_lt_mul_left (a := 9 ^ t)
            calc 9 ^ t * (k * Aset.card)
                = k * (9 ^ t * Aset.card) := by ac_rfl
              _ ≤ k * (8 ^ t * N) := Nat.mul_le_mul_left k hA_le
              _ = (k * 8 ^ t) * N := by ac_rfl
              _ < 9 ^ t * N := Nat.mul_lt_mul_of_pos_right hk89 hNpos
          obtain ⟨r, hr⟩ := (sgl_shift_equiv hNpos Asetᶜ).1 hsmall s
          have hv := hu ⟨r.val, Nat.lt_of_lt_of_le r.isLt hN_le⟩
          dsimp only [protSig] at hv
          rw [runProtocolList_eval, List.map_map, List.any_eq_true] at hv
          obtain ⟨b, hb, hbt⟩ := hv
          subst hbt
          obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
          have hr_eq : (⟨r.val % N, Nat.mod_lt _ hNpos⟩ : Fin N) = r :=
            Fin.ext (Nat.mod_eq_of_lt r.isLt)
          rw [hr_eq] at hi
          have hnotA := Finset.mem_compl.mp (hr i)
          exact False.elim (hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

/-- **`MA` Simulates in `Σ₂` (`hasMA_to_hasSigma2`):**
Merlin's witness `w` merges with the outer existential quantifier of the `Σ₂` simulation of
Arthur's `BPP` verifier on `(x, y)` (for fixed `w`). -/
theorem hasMA_to_hasSigma2 {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {m c : Nat}
    (h : HasMACost f m c) :
    let M := 4 * (Nat.log 2 (2 ^ m * (Fintype.card X * Fintype.card Y) + 1) + 2)
    let r0 := Nat.log 2 (3 * M) + 1
    let k := 12 * r0 + 1
    let t := 6 * (Nat.log 2 (k + 1) + 2)
    HasSigma2Cost f (m + k * (2 * t * r0)) (2 * t * r0) (k * (2 * t * (48 * c))) := by
  classical
  intro M r0 k t
  obtain ⟨R, hR, prot, hcost, htrue, hfalse⟩ := h
  let R1 := R ^ 48
  have hR1 : 0 < R1 := Nat.pow_pos hR
  let eR := finPowEquiv R 48
  let prot1 : Fin (2 ^ m) → Fin R1 → DetCommProtocol X Y Bool := fun w rIdx =>
    majorityProtocol 24 (fun j => prot w (eR rIdx j))
  have hcost1 : ∀ w rIdx, (prot1 w rIdx).ccCost ≤ 48 * c := fun w rIdx =>
    majorityProtocol_ccCost_le 24 _ fun j => hcost w (eR rIdx j)
  let Nall := 2 ^ m * (Fintype.card X * Fintype.card Y)
  let eAll : Fin Nall ≃ Fin (2 ^ m) × (X × Y) := (Fintype.equivFinOfCardEq (by simp [Nall])).symm
  let isHigh : Fin Nall → Bool := fun idx =>
    let w := (eAll idx).1; let x := (eAll idx).2.1; let y := (eAll idx).2.2
    decide (2 * R ≤ 3 * countFin (fun r => (prot w r).eval x y))
  let isLow : Fin Nall → Bool := fun idx =>
    let w := (eAll idx).1; let x := (eAll idx).2.1; let y := (eAll idx).2.2
    decide (3 * countFin (fun r => (prot w r).eval x y) ≤ R)
  let bad : Fin Nall → Fin R1 → Bool := fun idx rIdx =>
    let w := (eAll idx).1; let x := (eAll idx).2.1; let y := (eAll idx).2.2
    if isHigh idx then !(prot1 w rIdx).eval x y
    else if isLow idx then (prot1 w rIdx).eval x y
    else false
  have hbad10 : ∀ idx : Fin Nall, 10 * countFin (bad idx) ≤ R1 := by
    intro idx
    let w := (eAll idx).1; let x := (eAll idx).2.1; let y := (eAll idx).2.2
    have h16 : 16 * countFin (bad idx) ≤ R1 := by
      dsimp only [bad]
      split_ifs with hH hL
      · have hhi : 2 * R ≤ 3 * countFin (fun r => (prot w r).eval x y) := by
          dsimp only [isHigh] at hH
          exact decide_eq_true_eq.mp hH
        have hcomp := countFin_add_countFin_not (fun r => (prot w r).eval x y)
        have h3 : 3 * countFin (fun r => !(prot w r).eval x y) ≤ R := by omega
        have hamp := majority_amp_two_pow (fun r => !(prot w r).eval x y) h3 4
        have hle : countFin (fun rIdx => !(prot1 w rIdx).eval x y) ≤
            (Finset.univ.filter fun tup : Fin 48 → Fin R =>
              24 ≤ (Finset.univ.filter fun j : Fin 48 =>
                (!(prot w (tup j)).eval x y) = true).card).card := by
          dsimp only [countFin]
          rw [← Finset.card_image_of_injective _ eR.injective]
          apply Finset.card_le_card
          intro tup htup
          obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
          have hneg := (Finset.mem_filter.mp hrIdx).2
          have hf0 : (prot1 w rIdx).eval x y = false := by
            cases hv : (prot1 w rIdx).eval x y <;> simp [hv] at hneg ⊢
          dsimp only [prot1] at hf0
          rw [majorityProtocol_eval] at hf0
          have hlt := decide_eq_false_iff_not.mp hf0
          have htot := countFin_add_countFin_not (fun j : Fin 48 => (prot w (eR rIdx j)).eval x y)
          dsimp only [countFin] at htot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact Nat.le_trans (Nat.mul_le_mul_left 16 hle) hamp
      · have hlo : 3 * countFin (fun r => (prot w r).eval x y) ≤ R := by
          dsimp only [isLow] at hL
          exact decide_eq_true_eq.mp hL
        have hamp := majority_amp_two_pow (fun r => (prot w r).eval x y) hlo 4
        have hle : countFin (fun rIdx => (prot1 w rIdx).eval x y) ≤
            (Finset.univ.filter fun tup : Fin 48 → Fin R =>
              24 ≤ (Finset.univ.filter fun j : Fin 48 =>
                (prot w (tup j)).eval x y = true).card).card := by
          dsimp only [countFin]
          rw [← Finset.card_image_of_injective _ eR.injective]
          apply Finset.card_le_card
          intro tup htup
          obtain ⟨rIdx, hrIdx, rfl⟩ := Finset.mem_image.mp htup
          have hpos := (Finset.mem_filter.mp hrIdx).2
          dsimp only [prot1] at hpos
          rw [majorityProtocol_eval] at hpos
          simpa [Finset.mem_filter] using decide_eq_true_eq.mp hpos
        exact Nat.le_trans (Nat.mul_le_mul_left 16 hle) hamp
      · have h0 : countFin (fun _ : Fin R1 => false) = 0 := by
          dsimp only [countFin]; simp
        rw [h0]; omega
    omega
  obtain ⟨tup, htup⟩ := newman_sample_exists hR1 bad hbad10
  refine hasMA_to_hasSigma2_aux (M := M) (r0 := r0) (k := k) (t := t)
    (by dsimp only [M]; omega) (Nat.lt_pow_succ_log_self (by decide) (3 * M)) rfl rfl
    (fun w j => prot1 w (tup j)) (fun w j => hcost1 w (tup j)) ?_ ?_
  · intro x y ht
    obtain ⟨w, hw⟩ := htrue x y ht
    refine ⟨w, ?_⟩
    have hidxH : isHigh (eAll.symm (w, (x, y))) = true := by dsimp only [isHigh]; simp [hw]
    have hltM := htup (eAll.symm (w, (x, y)))
    have heq : (Finset.univ.filter fun j : Fin (3 * M) =>
        bad (eAll.symm (w, (x, y))) (tup j) = true) =
        Finset.univ.filter fun j : Fin (3 * M) => (!(prot1 w (tup j)).eval x y) = true := by
      ext j; simp [bad, hidxH]
    rw [heq] at hltM
    dsimp only [countFin, M, Nall] at hltM ⊢; omega
  · intro x y hf w
    have hlo := hfalse x y hf w
    have hidxL : isLow (eAll.symm (w, (x, y))) = true := by dsimp only [isLow]; simp [hlo]
    have hidxNH : isHigh (eAll.symm (w, (x, y))) = false := by
      dsimp only [isHigh]
      have : ¬ (2 * R ≤ 3 * countFin (fun r => (prot w r).eval x y)) := by omega
      simp [this]
    have hltM := htup (eAll.symm (w, (x, y)))
    have heq : (Finset.univ.filter fun j : Fin (3 * M) =>
        bad (eAll.symm (w, (x, y))) (tup j) = true) =
        Finset.univ.filter fun j : Fin (3 * M) => (prot1 w (tup j)).eval x y = true := by
      ext j; simp [bad, hidxNH, hidxL]
    rw [heq] at hltM
    dsimp only [countFin, M, Nall] at hltM ⊢; omega

/-! ## Section 5: Babai–Frankl–Simon `polylog(n)` Classes and Fundamental Collapse -/

/-- A family of total two-party Boolean communication problems `F = {f_n : X_n × Y_n → Bool}`
with explicit input bit-length `inputBits n` bounding `|X_n|, |Y_n| ≤ 2 ^ (inputBits n)`. -/
structure CommFamily where
  -- Alice's input domain at index `n`.
  X : Nat → Type
  -- Bob's input domain at index `n`.
  Y : Nat → Type
  -- Finiteness of Alice's input domain.
  finX : ∀ n, Fintype (X n)
  -- Finiteness of Bob's input domain.
  finY : ∀ n, Fintype (Y n)
  -- Input bit-length parameter `n ↦ inputBits n` (used for `polylog` resource bounds).
  inputBits : Nat → Nat
  -- Alice's input domain has size at most `2 ^ (inputBits n)`.
  cardX_le : ∀ n, @Fintype.card (X n) (finX n) ≤ 2 ^ inputBits n
  -- Bob's input domain has size at most `2 ^ (inputBits n)`.
  cardY_le : ∀ n, @Fintype.card (Y n) (finY n) ≤ 2 ^ inputBits n
  -- The two-party Boolean function `f_n : X_n × Y_n → Bool`.
  fn : ∀ n, X n → Y n → Bool

attribute [instance] CommFamily.finX CommFamily.finY

/-- Negated communication problem family `¬F`. -/
def CommFamily.neg (F : CommFamily) : CommFamily where
  X := F.X
  Y := F.Y
  finX := F.finX
  finY := F.finY
  inputBits := F.inputBits
  cardX_le := F.cardX_le
  cardY_le := F.cardY_le
  fn n := negFn (F.fn n)

/-- A family of partial (promise) two-party Boolean communication problems
`F = {f_n : X_n × Y_n → Option Bool}` (returning `none` outside the promise domain). -/
structure PartialCommFamily where
  -- Alice's input domain at index `n`.
  X : Nat → Type
  -- Bob's input domain at index `n`.
  Y : Nat → Type
  -- Finiteness of Alice's input domain.
  finX : ∀ n, Fintype (X n)
  -- Finiteness of Bob's input domain.
  finY : ∀ n, Fintype (Y n)
  -- Input bit-length parameter `n ↦ inputBits n`.
  inputBits : Nat → Nat
  -- Partial Boolean function (`none` = outside promise).
  fn : ∀ n, X n → Y n → Option Bool

attribute [instance] PartialCommFamily.finX PartialCommFamily.finY

/-- Deterministic communication cost bound for a partial Boolean function `f : X → Y → Option Bool`
(agreement required only on promise inputs `f x y = some b`). -/
def HasPartialCCCost {X Y : Type} (f : X → Y → Option Bool) (c : Nat) : Prop :=
  ∃ π : DetCommProtocol X Y Bool,
    π.ccCost ≤ c ∧ ∀ x y b, f x y = some b → π.eval x y = b

/-- Unambiguous `1`-monochromatic rectangle partition for a partial Boolean function
`f : X → Y → Option Bool` (rectangles may overlap or cover arbitrary outputs outside the promise,
must be `1`-monochromatic on the promise, cover `f⁻¹(some true)`, and be pairwise disjoint on
`f⁻¹(some true)`). -/
structure PartialUnambigRectPartition {X Y : Type} (f : X → Y → Option Bool) where
  -- List of covering rectangles.
  rects : List (BoolRect X Y)
  -- On promise inputs, every rectangle never hits a `0`-input.
  mono : ∀ r ∈ rects, ∀ x y, r.mem x y = true → f x y ≠ some false
  -- Every promise `1`-input is covered by at least one rectangle.
  covers : ∀ x y, f x y = some true → ∃ r ∈ rects, r.mem x y = true
  -- Distinct rectangles are disjoint on promise `1`-inputs.
  disjoint : ∀ (i j : Nat) (hi : i < rects.length) (hj : j < rects.length),
    i ≠ j → ∀ x y, f x y = some true →
      (rects[i]'hi).mem x y = true → (rects[j]'hj).mem x y = false

/-- Unambiguous `1`-communication cost bound for a partial Boolean function. -/
def HasPartialU1Cost {X Y : Type} (f : X → Y → Option Bool) (c : Nat) : Prop :=
  ∃ P : PartialUnambigRectPartition f, P.rects.length ≤ 2 ^ c

/-- Nondeterministic `1`-communication cost bound for a partial Boolean function. -/
def HasPartialN1Cost {X Y : Type} (f : X → Y → Option Bool) (c : Nat) : Prop :=
  ∃ rects : List (BoolRect X Y),
    rects.length ≤ 2 ^ c ∧
    (∀ r ∈ rects, ∀ x y, r.mem x y = true → f x y ≠ some false) ∧
    (∀ x y, f x y = some true → ∃ r ∈ rects, r.mem x y = true)

/-- Polylogarithmic cost growth predicate `cost n ≤ C * (log₂ (inputBits n + 2) + 1) ^ k`. -/
def PolylogCost (inputBits cost : Nat → Nat) : Prop :=
  ∃ C k : Nat, ∀ n : Nat, cost n ≤ C * (Nat.log 2 (inputBits n + 2) + 1) ^ k

/-- Convenience base log factor `L(n) = Nat.log 2 (inputBits n + 2) + 1`. -/
def polylogBase (inputBits : Nat → Nat) (n : Nat) : Nat :=
  Nat.log 2 (inputBits n + 2) + 1

/-- `polylogBase` is always at least `1`. -/
theorem one_le_polylogBase (inputBits : Nat → Nat) (n : Nat) :
    1 ≤ polylogBase inputBits n := by
  dsimp only [polylogBase]; omega

/-- Constant functions are `PolylogCost`. -/
theorem polylogCost_const (inputBits : Nat → Nat) (c : Nat) :
    PolylogCost inputBits (fun _ => c) :=
  ⟨c, 0, fun n => by simp⟩

/-- `PolylogCost` is monotone downwards. -/
theorem polylogCost_of_le {inputBits f g : Nat → Nat} (hle : ∀ n, f n ≤ g n)
    (hg : PolylogCost inputBits g) : PolylogCost inputBits f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun n => Nat.le_trans (hle n) (hC n)⟩

/-- `PolylogCost` is closed under addition. -/
theorem polylogCost_add {inputBits f g : Nat → Nat}
    (hf : PolylogCost inputBits f) (hg : PolylogCost inputBits g) :
    PolylogCost inputBits (fun n => f n + g n) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 + C2, max k1 k2, fun n => ?_⟩
  have hb : 1 ≤ polylogBase inputBits n := one_le_polylogBase inputBits n
  have hp1 : polylogBase inputBits n ^ k1 ≤ polylogBase inputBits n ^ max k1 k2 :=
    Nat.pow_le_pow_right hb (Nat.le_max_left _ _)
  have hp2 : polylogBase inputBits n ^ k2 ≤ polylogBase inputBits n ^ max k1 k2 :=
    Nat.pow_le_pow_right hb (Nat.le_max_right _ _)
  calc f n + g n
      ≤ C1 * polylogBase inputBits n ^ k1 + C2 * polylogBase inputBits n ^ k2 :=
        Nat.add_le_add (h1 n) (h2 n)
    _ ≤ C1 * polylogBase inputBits n ^ max k1 k2 + C2 * polylogBase inputBits n ^ max k1 k2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
    _ = (C1 + C2) * polylogBase inputBits n ^ max k1 k2 := by ring

/-- `PolylogCost` is closed under multiplication. -/
theorem polylogCost_mul {inputBits f g : Nat → Nat}
    (hf : PolylogCost inputBits f) (hg : PolylogCost inputBits g) :
    PolylogCost inputBits (fun n => f n * g n) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 * C2, k1 + k2, fun n => ?_⟩
  calc f n * g n
      ≤ (C1 * polylogBase inputBits n ^ k1) * (C2 * polylogBase inputBits n ^ k2) :=
        Nat.mul_le_mul (h1 n) (h2 n)
    _ = (C1 * C2) * polylogBase inputBits n ^ (k1 + k2) := by rw [Nat.pow_add]; ring

/-- `PolylogCost` bounds `Nat.log 2 (inputBits n + 2) + 1`. -/
theorem polylogCost_log (inputBits : Nat → Nat) :
    PolylogCost inputBits (fun n => Nat.log 2 (inputBits n + 2) + 1) :=
  ⟨1, 1, fun n => by simp⟩

/-- For `|X| ≤ 2 ^ B` and `|Y| ≤ 2 ^ B`, `Nat.log 2 (|X| * |Y| + 1) ≤ 2 * B + 1`. -/
theorem log2_card_prod_le {B x y : Nat} (hx : x ≤ 2 ^ B) (hy : y ≤ 2 ^ B) :
    Nat.log 2 (x * y + 1) ≤ 2 * B + 1 := by
  have h1 : x * y + 1 < 2 ^ (2 * B + 2) := by
    have hmul : x * y ≤ 2 ^ (2 * B) := by
      calc x * y ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hx hy
        _ = 2 ^ (2 * B) := by rw [← Nat.pow_add, Nat.two_mul]
    have hpos : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
    have h4 : 2 ^ (2 * B + 2) = 4 * 2 ^ (2 * B) := by rw [Nat.pow_add]; ring
    omega
  by_contra hgt
  have hge : 2 * B + 2 ≤ Nat.log 2 (x * y + 1) := by omega
  have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
    (Nat.pow_log_le_self 2 (by omega : x * y + 1 ≠ 0))
  omega

/-- Deterministic communication class `P^{cc}` (`D(f_n) = polylog(inputBits n)`). -/
def InPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasCCCost (F.fn n) (cost n)

/-- Unambiguous communication class `UP^{cc}` (`U¹(f_n) = polylog(inputBits n)`). -/
def InUPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasU1Cost (F.fn n) (cost n)

/-- Co-unambiguous communication class `coUP^{cc}` (`U⁰(f_n) = polylog(inputBits n)`). -/
def InCoUPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasU0Cost (F.fn n) (cost n)

/-- Nondeterministic communication class `NP^{cc}` (`N¹(f_n) = polylog(inputBits n)`). -/
def InNPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasN1Cost (F.fn n) (cost n)

/-- Co-nondeterministic communication class `coNP^{cc}` (`N⁰(f_n) = polylog(inputBits n)`). -/
def InCoNPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasN0Cost (F.fn n) (cost n)

/-- Zero-error randomized communication class `ZPP^{cc}`. -/
def InZPPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasZPPCost (F.fn n) (cost n)

/-- One-sided-error randomized communication class `RP^{cc}`. -/
def InRPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasRPCost (F.fn n) (cost n)

/-- Co-one-sided-error randomized communication class `coRP^{cc}`. -/
def InCoRPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasCoRPCost (F.fn n) (cost n)

/-- Bounded-error public-coin randomized communication class `BPP^{cc}`. -/
def InBPPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasBPPCost (F.fn n) (cost n)

/-- Merlin–Arthur communication class `MA^{cc}`. -/
def InMAcc (F : CommFamily) : Prop :=
  ∃ m c : Nat → Nat, PolylogCost F.inputBits m ∧ PolylogCost F.inputBits c ∧
    ∀ n, HasMACost (F.fn n) (m n) (c n)

/-- Arthur–Merlin communication class `AM^{cc}`. -/
def InAMcc (F : CommFamily) : Prop :=
  ∃ m c : Nat → Nat, PolylogCost F.inputBits m ∧ PolylogCost F.inputBits c ∧
    ∀ n, HasAMCost (F.fn n) (m n) (c n)

/-- Second-level existential-universal communication class `Σ₂^{cc}`. -/
def InSigma2cc (F : CommFamily) : Prop :=
  ∃ a b c : Nat → Nat, PolylogCost F.inputBits a ∧ PolylogCost F.inputBits b ∧
    PolylogCost F.inputBits c ∧ ∀ n, HasSigma2Cost (F.fn n) (a n) (b n) (c n)

/-- Second-level universal-existential communication class `Π₂^{cc}`. -/
def InPi2cc (F : CommFamily) : Prop :=
  ∃ a b c : Nat → Nat, PolylogCost F.inputBits a ∧ PolylogCost F.inputBits b ∧
    PolylogCost F.inputBits c ∧ ∀ n, HasPi2Cost (F.fn n) (a n) (b n) (c n)

/-- Partial-function deterministic communication class `P^{cc}_{partial}`. -/
def InPartialPcc (F : PartialCommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPartialCCCost (F.fn n) (cost n)

/-- Partial-function unambiguous communication class `UP^{cc}_{partial}`. -/
def InPartialUPcc (F : PartialCommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPartialU1Cost (F.fn n) (cost n)

/-- Partial-function nondeterministic communication class `NP^{cc}_{partial}`. -/
def InPartialNPcc (F : PartialCommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧ ∀ n, HasPartialN1Cost (F.fn n) (cost n)

/-- Helper: `Nat.log 2 (12 * (4 * (2 * B + 1 + 2)) + 1) ≤ ...` is `O(log(B + 2) + 1)`. -/
private theorem log2_linear_le_log2_add (C a B : Nat) (hC : C ≤ 2 ^ a) :
    Nat.log 2 (C * (B + 2)) ≤ Nat.log 2 (B + 2) + a + 1 := by
  have hlt : C * (B + 2) < 2 ^ (Nat.log 2 (B + 2) + a + 2) := by
    have hB := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 2)
    calc C * (B + 2)
        ≤ 2 ^ a * (B + 2) := Nat.mul_le_mul_right _ hC
      _ < 2 ^ a * 2 ^ (Nat.log 2 (B + 2) + 1) :=
          Nat.mul_lt_mul_of_pos_left hB (Nat.pow_pos (by decide))
      _ = 2 ^ (Nat.log 2 (B + 2) + a + 1) := by rw [← Nat.pow_add]; congr 1; omega
      _ < 2 ^ (Nat.log 2 (B + 2) + a + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  by_contra hgt
  have hge : Nat.log 2 (B + 2) + a + 2 ≤ Nat.log 2 (C * (B + 2)) := by omega
  have hpos : C * (B + 2) ≠ 0 := by
    by_cases hC0 : C = 0
    · subst hC0; simp at hge
    · positivity
  have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
    (Nat.pow_log_le_self 2 hpos)
  omega

/-- `P^{cc} ⊆ UP^{cc}`. -/
theorem pcc_subset_upcc {F : CommFamily} (h : InPcc F) : InUPcc F := by
  obtain ⟨cost, hpl, hcc⟩ := h
  exact ⟨cost, hpl, fun n => hasCC_to_hasU1 (hcc n)⟩

/-- `P^{cc} ⊆ coUP^{cc}`. -/
theorem pcc_subset_coupcc {F : CommFamily} (h : InPcc F) : InCoUPcc F := by
  obtain ⟨cost, hpl, hcc⟩ := h
  exact ⟨cost, hpl, fun n => hasCC_to_hasU0 (hcc n)⟩

/-- `UP^{cc} ⊆ NP^{cc}`. -/
theorem upcc_subset_npcc {F : CommFamily} (h : InUPcc F) : InNPcc F := by
  obtain ⟨cost, hpl, hu⟩ := h
  exact ⟨cost, hpl, fun n => hasU1_to_hasN1 (hu n)⟩

/-- `coUP^{cc} ⊆ coNP^{cc}`. -/
theorem coupcc_subset_conpcc {F : CommFamily} (h : InCoUPcc F) : InCoNPcc F := by
  obtain ⟨cost, hpl, hu⟩ := h
  exact ⟨cost, hpl, fun n => hasU0_to_hasN0 (hu n)⟩

/-- `P^{cc} ⊆ ZPP^{cc}`. -/
theorem pcc_subset_zppcc {F : CommFamily} (h : InPcc F) : InZPPcc F := by
  obtain ⟨cost, hpl, hcc⟩ := h
  exact ⟨cost, hpl, fun n => hasCC_to_hasZPP (hcc n)⟩

/-- `ZPP^{cc} ⊆ RP^{cc}`. -/
theorem zppcc_subset_rpcc {F : CommFamily} (h : InZPPcc F) : InRPcc F := by
  obtain ⟨cost, hpl, hz⟩ := h
  exact ⟨fun n => 2 * cost n, polylogCost_mul (polylogCost_const _ 2) hpl,
    fun n => hasZPP_to_hasRP (hz n)⟩

/-- `ZPP^{cc} ⊆ coRP^{cc}`. -/
theorem zppcc_subset_corpcc {F : CommFamily} (h : InZPPcc F) : InCoRPcc F := by
  obtain ⟨cost, hpl, hz⟩ := h
  exact ⟨fun n => 2 * cost n, polylogCost_mul (polylogCost_const _ 2) hpl,
    fun n => hasZPP_to_hasCoRP (hz n)⟩

/-- `RP^{cc} ⊆ BPP^{cc}`. -/
theorem rpcc_subset_bppcc {F : CommFamily} (h : InRPcc F) : InBPPcc F := by
  obtain ⟨cost, hpl, hr⟩ := h
  exact ⟨cost, hpl, fun n => hasRP_to_hasBPP (hr n)⟩

/-- `coRP^{cc} ⊆ BPP^{cc}`. -/
theorem corpcc_subset_bppcc {F : CommFamily} (h : InCoRPcc F) : InBPPcc F := by
  obtain ⟨cost, hpl, hr⟩ := h
  exact ⟨cost, hpl, fun n => hasCoRP_to_hasBPP (hr n)⟩

/-- `BPP^{cc}` is closed under negation. -/
theorem bppcc_neg {F : CommFamily} (h : InBPPcc F) : InBPPcc F.neg := by
  obtain ⟨cost, hpl, hb⟩ := h
  exact ⟨cost, hpl, fun n => hasBPP_neg (hb n)⟩

/-- `coNP^{cc}` equals negated `NP^{cc}`. -/
theorem conpcc_iff_npcc_neg (F : CommFamily) : InCoNPcc F ↔ InNPcc F.neg := by
  constructor <;> rintro ⟨cost, hpl, h⟩
  · exact ⟨cost, hpl, fun n => (hasN0Cost_iff_hasN1Cost_neg (F.fn n) (cost n)).mp (h n)⟩
  · exact ⟨cost, hpl, fun n => (hasN0Cost_iff_hasN1Cost_neg (F.fn n) (cost n)).mpr (h n)⟩

/-- `BPP^{cc} ⊆ MA^{cc}`. -/
theorem bppcc_subset_macc {F : CommFamily} (h : InBPPcc F) : InMAcc F := by
  obtain ⟨cost, hpl, hb⟩ := h
  exact ⟨fun _ => 0, cost, polylogCost_const _ 0, hpl, fun n => hasBPP_to_hasMA (hb n)⟩

/-- `NP^{cc} ⊆ MA^{cc}`. -/
theorem npcc_subset_macc {F : CommFamily} (h : InNPcc F) : InMAcc F := by
  obtain ⟨cost, hpl, hn⟩ := h
  exact ⟨cost, fun _ => 2, hpl, polylogCost_const _ 2, fun n => hasN1_to_hasMA (hn n)⟩

/-- `MA^{cc} ⊆ AM^{cc}` (Babai). -/
theorem macc_subset_amcc {F : CommFamily} (h : InMAcc F) : InAMcc F := by
  obtain ⟨m, c, hm, hc, hma⟩ := h
  refine ⟨m, fun n => 12 * (m n + 2) * c n, hm, ?_, fun n => hasMA_to_hasAM (hma n)⟩
  exact polylogCost_mul
    (polylogCost_mul (polylogCost_const _ 12) (polylogCost_add hm (polylogCost_const _ 2))) hc

/-- `NP^{cc} ⊆ Σ₂^{cc}`. -/
theorem npcc_subset_sigma2cc {F : CommFamily} (h : InNPcc F) : InSigma2cc F := by
  obtain ⟨cost, hpl, hn⟩ := h
  exact ⟨cost, fun _ => 0, fun _ => 2, hpl, polylogCost_const _ 0, polylogCost_const _ 2,
    fun n => hasN1_to_hasSigma2 (hn n)⟩

/-- `coNP^{cc} ⊆ Π₂^{cc}`. -/
theorem conpcc_subset_pi2cc {F : CommFamily} (h : InCoNPcc F) : InPi2cc F := by
  obtain ⟨cost, hpl, hn⟩ := h
  exact ⟨cost, fun _ => 0, fun _ => 2, hpl, polylogCost_const _ 0, polylogCost_const _ 2,
    fun n => hasN0_to_hasPi2 (hn n)⟩

/-- `coNP^{cc} ⊆ Σ₂^{cc}`. -/
theorem conpcc_subset_sigma2cc {F : CommFamily} (h : InCoNPcc F) : InSigma2cc F := by
  obtain ⟨cost, hpl, hn⟩ := h
  exact ⟨fun _ => 0, cost, fun _ => 2, polylogCost_const _ 0, hpl, polylogCost_const _ 2,
    fun n => hasN0_to_hasSigma2 (hn n)⟩

/-- `NP^{cc} ⊆ Π₂^{cc}`. -/
theorem npcc_subset_pi2cc {F : CommFamily} (h : InNPcc F) : InPi2cc F := by
  obtain ⟨cost, hpl, hn⟩ := h
  exact ⟨fun _ => 0, cost, fun _ => 2, polylogCost_const _ 0, hpl, polylogCost_const _ 2,
    fun n => hasN1_to_hasPi2 (hn n)⟩

/-- `AM^{cc} ⊆ Π₂^{cc}` (Newman + Sipser–Gács–Lautemann). -/
theorem amcc_subset_pi2cc {F : CommFamily} (h : InAMcc F) : InPi2cc F := by
  obtain ⟨m, c, hm, hc, ham⟩ := h
  let M : Nat → Nat := fun n =>
    4 * (Nat.log 2 (Fintype.card (F.X n) * Fintype.card (F.Y n) + 1) + 2)
  let r0 : Nat → Nat := fun n => Nat.log 2 (3 * M n) + 1
  let k : Nat → Nat := fun n => 12 * r0 n + 1
  let t : Nat → Nat := fun n => 6 * (Nat.log 2 (k n + 1) + 2)
  have hr0_pl : PolylogCost F.inputBits r0 := by
    refine polylogCost_of_le (g := fun n => (Nat.log 2 (F.inputBits n + 2) + 1) + 7) ?_
      (polylogCost_add (polylogCost_log F.inputBits) (polylogCost_const _ 7))
    intro n
    have hcard : Nat.log 2 (Fintype.card (F.X n) * Fintype.card (F.Y n) + 1) ≤
        2 * F.inputBits n + 1 := log2_card_prod_le (F.cardX_le n) (F.cardY_le n)
    have h3M : 3 * M n ≤ 32 * (F.inputBits n + 2) := by
      dsimp only [M]; omega
    have hlog := Nat.log_mono_right (b := 2) h3M
    have hlin := log2_linear_le_log2_add 32 5 (F.inputBits n) (by decide)
    dsimp only [r0]; omega
  have hk_pl : PolylogCost F.inputBits k :=
    polylogCost_add (polylogCost_mul (polylogCost_const _ 12) hr0_pl) (polylogCost_const _ 1)
  have ht_pl : PolylogCost F.inputBits t := by
    refine polylogCost_of_le (g := fun n => 6 * (k n + 3)) ?_
      (polylogCost_mul (polylogCost_const _ 6) (polylogCost_add hk_pl (polylogCost_const _ 3)))
    intro n
    have hle : Nat.log 2 (k n + 1) ≤ k n + 1 := Nat.log_le_self 2 _
    dsimp only [t]; omega
  have h2tr0 : PolylogCost F.inputBits (fun n => 2 * t n * r0 n) :=
    polylogCost_mul (polylogCost_mul (polylogCost_const _ 2) ht_pl) hr0_pl
  refine ⟨fun n => k n * (2 * t n * r0 n),
    fun n => 2 * t n * r0 n + k n * (2 * t n * (48 * m n)),
    fun n => k n * (2 * t n * (48 * c n)),
    polylogCost_mul hk_pl h2tr0,
    polylogCost_add h2tr0
      (polylogCost_mul hk_pl
        (polylogCost_mul (polylogCost_mul (polylogCost_const _ 2) ht_pl)
          (polylogCost_mul (polylogCost_const _ 48) hm))),
    polylogCost_mul hk_pl
      (polylogCost_mul (polylogCost_mul (polylogCost_const _ 2) ht_pl)
        (polylogCost_mul (polylogCost_const _ 48) hc)),
    fun n => hasAM_to_hasPi2 (ham n)⟩

/-- `MA^{cc} ⊆ Σ₂^{cc}` (Newman + Sipser–Gács–Lautemann). -/
theorem macc_subset_sigma2cc {F : CommFamily} (h : InMAcc F) : InSigma2cc F := by
  obtain ⟨m, c, hm, hc, hma⟩ := h
  let M : Nat → Nat := fun n =>
    4 * (Nat.log 2 (2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n)) + 1) + 2)
  let r0 : Nat → Nat := fun n => Nat.log 2 (3 * M n) + 1
  let k : Nat → Nat := fun n => 12 * r0 n + 1
  let t : Nat → Nat := fun n => 6 * (Nat.log 2 (k n + 1) + 2)
  have hM_le : ∀ n, M n ≤ 4 * (m n + 2 * F.inputBits n + 4) := by
    intro n
    have hprod : 2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n)) + 1 <
        2 ^ (m n + 2 * F.inputBits n + 2) := by
      have hxy : Fintype.card (F.X n) * Fintype.card (F.Y n) ≤ 2 ^ (2 * F.inputBits n) := by
        calc Fintype.card (F.X n) * Fintype.card (F.Y n)
            ≤ 2 ^ F.inputBits n * 2 ^ F.inputBits n := Nat.mul_le_mul (F.cardX_le n) (F.cardY_le n)
          _ = 2 ^ (2 * F.inputBits n) := by rw [← Nat.pow_add, Nat.two_mul]
      have hmul : 2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n)) ≤
          2 ^ (m n + 2 * F.inputBits n) := by
        calc 2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n))
            ≤ 2 ^ m n * 2 ^ (2 * F.inputBits n) := Nat.mul_le_mul_left _ hxy
          _ = 2 ^ (m n + 2 * F.inputBits n) := (Nat.pow_add _ _ _).symm
      have hpos : 1 ≤ 2 ^ (m n + 2 * F.inputBits n) := Nat.one_le_two_pow
      have h4 : 2 ^ (m n + 2 * F.inputBits n + 2) = 4 * 2 ^ (m n + 2 * F.inputBits n) := by
        rw [Nat.pow_add]; ring
      omega
    have hlog : Nat.log 2 (2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n)) + 1) ≤
        m n + 2 * F.inputBits n + 1 := by
      by_contra hgt
      have hge : m n + 2 * F.inputBits n + 2 ≤
          Nat.log 2 (2 ^ m n * (Fintype.card (F.X n) * Fintype.card (F.Y n)) + 1) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
        (Nat.pow_log_le_self 2 (by omega))
      omega
    dsimp only [M]; omega
  have hr0_pl : PolylogCost F.inputBits r0 := by
    refine polylogCost_of_le (g := fun n => m n + ((Nat.log 2 (F.inputBits n + 2) + 1) + 11)) ?_
      (polylogCost_add hm
        (polylogCost_add (polylogCost_log F.inputBits) (polylogCost_const _ 11)))
    intro n
    have h3M : 3 * M n ≤ 32 * (m n + F.inputBits n + 2) := by
      have := hM_le n; omega
    have hlog1 : Nat.log 2 (3 * M n) ≤ Nat.log 2 (32 * (m n + F.inputBits n + 2)) :=
      Nat.log_mono_right h3M
    have hlin := log2_linear_le_log2_add 32 5 (m n + F.inputBits n) (by decide)
    -- Also `Nat.log 2 (m n + F.inputBits n + 2) ≤ m n + Nat.log 2 (F.inputBits n + 2) + 1`.
    have hsum_log : Nat.log 2 (m n + F.inputBits n + 2) ≤
        m n + Nat.log 2 (F.inputBits n + 2) + 1 := by
      have hlt : m n + F.inputBits n + 2 < 2 ^ (m n + Nat.log 2 (F.inputBits n + 2) + 2) := by
        have h1 : F.inputBits n + 2 < 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) _
        have h2 : m n < 2 ^ m n := Nat.lt_two_pow_self
        have hpos1 : 1 ≤ 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) := Nat.one_le_two_pow
        have hpos2 : 1 ≤ 2 ^ m n := Nat.one_le_two_pow
        have hprod : 2 ^ m n + 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) ≤
            2 * (2 ^ m n * 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1)) := by
          have : 2 ^ m n ≤ 2 ^ m n * 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) :=
            Nat.le_mul_of_pos_right _ hpos1
          have : 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) ≤
              2 ^ m n * 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1) :=
            Nat.le_mul_of_pos_left _ hpos2
          omega
        have hexp : 2 ^ (m n + Nat.log 2 (F.inputBits n + 2) + 2) =
            2 * (2 ^ m n * 2 ^ (Nat.log 2 (F.inputBits n + 2) + 1)) := by
          rw [show m n + Nat.log 2 (F.inputBits n + 2) + 2 =
            (m n + (Nat.log 2 (F.inputBits n + 2) + 1)) + 1 by omega,
            Nat.pow_succ, Nat.pow_add, Nat.mul_comm _ 2]
        omega
      by_contra hgt
      have hge : m n + Nat.log 2 (F.inputBits n + 2) + 2 ≤
          Nat.log 2 (m n + F.inputBits n + 2) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
        (Nat.pow_log_le_self 2 (by omega))
      omega
    dsimp only [r0]
    omega
  have hk_pl : PolylogCost F.inputBits k :=
    polylogCost_add (polylogCost_mul (polylogCost_const _ 12) hr0_pl) (polylogCost_const _ 1)
  have ht_pl : PolylogCost F.inputBits t := by
    refine polylogCost_of_le (g := fun n => 6 * (k n + 3)) ?_
      (polylogCost_mul (polylogCost_const _ 6) (polylogCost_add hk_pl (polylogCost_const _ 3)))
    intro n
    have hle : Nat.log 2 (k n + 1) ≤ k n + 1 := Nat.log_le_self 2 _
    dsimp only [t]; omega
  have h2tr0 : PolylogCost F.inputBits (fun n => 2 * t n * r0 n) :=
    polylogCost_mul (polylogCost_mul (polylogCost_const _ 2) ht_pl) hr0_pl
  refine ⟨fun n => m n + k n * (2 * t n * r0 n),
    fun n => 2 * t n * r0 n,
    fun n => k n * (2 * t n * (48 * c n)),
    polylogCost_add hm (polylogCost_mul hk_pl h2tr0),
    h2tr0,
    polylogCost_mul hk_pl
      (polylogCost_mul (polylogCost_mul (polylogCost_const _ 2) ht_pl)
        (polylogCost_mul (polylogCost_const _ 48) hc)),
    fun n => hasMA_to_hasSigma2 (hma n)⟩

/-- **Aho–Ullman–Yannakakis (1983) Class Collapse (`pcc_eq_npcc_inter_conpcc`):**
For every total communication problem family `F`, `F ∈ P^{cc} ↔ F ∈ NP^{cc} ∧ F ∈ coNP^{cc}`. -/
theorem pcc_eq_npcc_inter_conpcc (F : CommFamily) :
    InPcc F ↔ InNPcc F ∧ InCoNPcc F := by
  constructor
  · intro hp
    exact ⟨upcc_subset_npcc (pcc_subset_upcc hp), coupcc_subset_conpcc (pcc_subset_coupcc hp)⟩
  · rintro ⟨⟨c1, hpl1, hn1⟩, ⟨c0, hpl0, hn0⟩⟩
    refine ⟨fun n => (c0 n + 1) * (c1 n + 2),
      polylogCost_mul (polylogCost_add hpl0 (polylogCost_const _ 1))
        (polylogCost_add hpl1 (polylogCost_const _ 2)),
      fun n => aho_ullman_yannakakis_collapse (hn1 n) (hn0 n)⟩

/-- **Unambiguous Intersection Collapse (`pcc_eq_upcc_inter_coupcc`):**
For every total communication problem family `F`, `F ∈ P^{cc} ↔ F ∈ UP^{cc} ∧ F ∈ coUP^{cc}`. -/
theorem pcc_eq_upcc_inter_coupcc (F : CommFamily) :
    InPcc F ↔ InUPcc F ∧ InCoUPcc F := by
  constructor
  · intro hp
    exact ⟨pcc_subset_upcc hp, pcc_subset_coupcc hp⟩
  · rintro ⟨hu1, hu0⟩
    exact (pcc_eq_npcc_inter_conpcc F).mpr ⟨upcc_subset_npcc hu1, coupcc_subset_conpcc hu0⟩

/-- **Master Babai–Frankl–Simon Inclusion Chain (`bfs_inclusion_chain`):**
Packages the entire fundamental inclusion hierarchy for any total communication family `F`:
`P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ⊆ BPP^{cc} ⊆ MA^{cc} ⊆ AM^{cc} ⊆ Π₂^{cc}`,
`P^{cc} ⊆ UP^{cc} ⊆ NP^{cc} ⊆ MA^{cc} ⊆ Σ₂^{cc} ∩ Π₂^{cc}`, and
`P^{cc} = NP^{cc} ∩ coNP^{cc}`. -/
theorem bfs_inclusion_chain (F : CommFamily) :
    (InPcc F → InZPPcc F) ∧
    (InZPPcc F → InRPcc F) ∧
    (InZPPcc F → InCoRPcc F) ∧
    (InRPcc F → InBPPcc F) ∧
    (InCoRPcc F → InBPPcc F) ∧
    (InBPPcc F → InMAcc F) ∧
    (InMAcc F → InAMcc F) ∧
    (InAMcc F → InPi2cc F) ∧
    (InMAcc F → InSigma2cc F) ∧
    (InPcc F → InUPcc F) ∧
    (InUPcc F → InNPcc F) ∧
    (InNPcc F → InMAcc F) ∧
    (InNPcc F → InSigma2cc F) ∧
    (InCoNPcc F → InPi2cc F) ∧
    (InCoNPcc F → InSigma2cc F) ∧
    (InPcc F ↔ InNPcc F ∧ InCoNPcc F) :=
  ⟨pcc_subset_zppcc, zppcc_subset_rpcc, zppcc_subset_corpcc, rpcc_subset_bppcc, corpcc_subset_bppcc,
   bppcc_subset_macc, macc_subset_amcc, amcc_subset_pi2cc, macc_subset_sigma2cc,
   pcc_subset_upcc, upcc_subset_npcc, npcc_subset_macc, npcc_subset_sigma2cc,
   conpcc_subset_pi2cc, conpcc_subset_sigma2cc, pcc_eq_npcc_inter_conpcc F⟩

end PNP.CommunicationComplexityClassesCore
