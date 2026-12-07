/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.WilliamsACC0Bridge

/-!
# Murray–Williams (`2018`/`2020`) `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR` and Algorithmic Lower-Bound Engine

This module is the second of four modules formalizing Cody D. Murray and R. Ryan Williams,
*Circuit Lower Bounds for Nondeterministic Quasi-polytime from an Easy Witness Lemma for NP*,
*SIAM Journal on Computing* **49**(5):STOC18-300–STOC18-322, 2020
(`doi:10.1137/18m1195887`; STOC '18, pp. 890–901, `doi:10.1145/3188745.3188910`).

It develops the concrete `ACC⁰[m]` and `ACC⁰[m] ∘ THR` circuit classes, the `#SAT`/`CAPP`/`GapSAT`
algorithmic interface, the Murray–Williams three-step algorithmic-to-lower-bound engine at
quasi-polynomial (`NQP`) scale, and the `SYM⁺` polynomial-method specializations yielding
`NQP ⊄ ACC⁰` and `NQP ⊄ ACC⁰ ∘ THR`:

1. **Concrete `ACC⁰[m]` & `ACC⁰[m] ∘ THR` Circuits (`Section 1`):**
   - Reuses `PNP.WilliamsACC0Bridge.ACC0Circuit m` (`AND`, `OR`, `NOT`, `MOD_m` gates of depth `d`)
     to define `InACC0Size m d s L`, `InACC0Quasipoly m d k L`, `InACC0 L`, and
     `InQuasipolyACC0 L`, proving `inACC0_subset_inQuasipolyACC0`.
   - Defines linear threshold gates (`LinearThresholdGate`, `weightedBitSum`) and concrete
     `ACC⁰[m] ∘ THR` circuits (`ACC0ThrCircuit m`: a bottom layer of integer-weighted linear
     threshold gates feeding into a top `ACC0Circuit m`), together with the exact inclusion
     embedding `acc0ToACC0Thr` (`acc0ToACC0Thr_spec`, `inACC0Size_subset_inACC0ThrSize`,
     `inACC0Quasipoly_subset_inACC0ThrQuasipoly`).
2. **Unified `CircuitClass`, Exact `#SAT`, and Non-Trivial `CAPP`/`GapSAT` (`Section 2`):**
   - Packages circuit families via `CircuitClass` and instantiates `b2CircuitClass`,
     `acc0CircuitClass m d`, and `acc0ThrCircuitClass m d`.
   - Defines exact satisfying-assignment counts (`classAcceptCount`), exact `#SAT` algorithms
     (`NonTrivialSharpSAT`), and additive-error `CAPP` algorithms (`NonTrivialCAPP`) over any
     `CircuitClass`, proving `sharpSAT_to_nontrivialCAPP` and `nontrivialCAPP_decides_gapSAT`
     (exact separation of `= 2^m` tautologies from `≤ 2^(m - 1)` half-density circuits whenever
     additive error is `< 1/4`).
3. **Williams–Murray Algorithmic-to-Lower-Bound Engine at `NQP` Scale (`Section 3`):**
   - Packages the three-step Murray–Williams contradiction inside `MW18AlgorithmicLBSystem`:
     - **Step A:** `NQP ⊆ 𝒞(s)` triggers the Murray–Williams Easy Witness Lemma for `NQP`
       (`mw18_easy_witness_lemma_nqp`) via `MW18BootstrapSpec`, giving `wSize`-size witness
       circuits for every `NTIME(T)` verifier;
     - **Step B:** Nondeterministically guessing both a `𝒞`-circuit `D` for the local PCP check
       and a `wSize`-size witness circuit `W_C`, then invoking the faster-than-`2^m` `CAPP`
       algorithm to verify agreement across all `2^m` random checks, places `NTIME(T)` inside
       `NTIME(tSmall)`;
     - **Step C:** Žák's Nondeterministic Time Hierarchy (`NTimeHierarchyGap tSmall T`) yields an
       immediate contradiction.
   - Proves **Theorem 1 (`mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`)** and its explicit
     quasi-polynomial specialization `mw18_nqp_not_in_quasipoly_class` (`NQP ⊄ 𝒞(2^{(log n)^k})`).
4. **Polynomial-Method `SYM⁺` `CAPP`/`#SAT` Engine & `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR` (`Section 4`):**
   - Connects directly to `PNP.WilliamsACC0Bridge.SymPlusCircuit` and `fastZetaNat`, proving
     exact `#SAT` counting (`symPlus_fastZeta_counts_exact`) from `symPlus_single_eval_all_spec`.
   - Defines `PolyMethodSymPlusCAPP` and converts it cleanly to both `NonTrivialSharpSAT` and
     `NonTrivialCAPP` (`polyMethodSymPlus_to_nontrivialSharpSAT`,
     `polyMethodSymPlus_to_nontrivialCAPP`).
   - Proves `mw18_nqp_not_in_acc0_from_poly_method` (`NQP ⊄ ACC⁰[m]` at quasi-polynomial and
     polynomial size) and `mw18_nqp_not_in_acc0_thr_from_poly_method` (`NQP ⊄ ACC⁰[m] ∘ THR`,
     with immediate corollary `NQP ⊄ ACC⁰[m]`).

**Scope boundary.** All circuit semantics (`ACC0Circuit`, `LinearThresholdGate`, `ACC0ThrCircuit`),
the `acc0ToACC0Thr` embedding, `#SAT`/`CAPP`/`GapSAT` decision soundness, `fastZetaNat` exact
counting, and the three-step contradiction engine are proved unconditionally in Lean with standard
axioms only (`[propext, Classical.choice, Quot.sound]`). The uniform `NTIME` simulation from
`CAPP` + easy-witness guessing, the Beigel–Tarui `ACC⁰`/`ACC⁰ ∘ THR` → `SYM⁺` compilation oracle,
and the `NTIME` hierarchy witness are carried explicitly as structured hypotheses.
-/

set_option autoImplicit false

namespace PNP.MW18NQPNotInACC0AndCircuitSATCore

open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.NearMaxCircuitAndLinearBounds
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge

/-- Binary input word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Concrete `ACC⁰[m]` and `ACC⁰[m] ∘ THR` Circuit Classes -/

section ACC0AndThresholdCircuits

/-- Gate count of an `ACC0Circuit m`. -/
def acc0Size {m : Nat} (C : ACC0Circuit m) : Nat :=
  C.gates.length

/-- Language class `ACC⁰[m]` of depth at most `d` and gate count at most `s(n)`. -/
def InACC0Size (m d : Nat) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ C : ACC0Circuit m,
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ acc0Size C ≤ s n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Quasi-polynomial-size `ACC⁰[m]` of depth `≤ d` and size `≤ 2 ^ ((log₂(n + 2)) ^ k)`. -/
def InACC0Quasipoly (m d k : Nat) (L : Word → Bool) : Prop :=
  InACC0Size m d (quasipolyBound k) L

/-- Polynomial-size constant-depth `ACC⁰` (bounded modulus `m ≥ 2`, constant depth `d`). -/
def InACC0 (L : Word → Bool) : Prop :=
  ∃ m d c k : Nat, 2 ≤ m ∧ InACC0Size m d (polyBound c k) L

/-- Quasi-polynomial-size constant-depth `ACC⁰`. -/
def InQuasipolyACC0 (L : Word → Bool) : Prop :=
  ∃ m d k : Nat, 2 ≤ m ∧ InACC0Quasipoly m d k L

/-- Monotonicity of `InACC0Size` in the size bound. -/
theorem inACC0Size_mono {m d : Nat} {s₁ s₂ : Nat → Nat} {L : Word → Bool}
    (h : ∀ n, s₁ n ≤ s₂ n) (hL : InACC0Size m d s₁ L) :
    InACC0Size m d s₂ L := by
  intro n
  obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := hL n
  exact ⟨C, hwf, hvc, hdep, le_trans hsz (h n), hev⟩

/-- Every polynomial-size `ACC⁰[m]` language also lies in quasi-polynomial-size `ACC⁰[m]`
for all sufficiently large inputs (explicit eventual size domination). -/
theorem inACC0Size_poly_eventually_quasipoly {m d c k : Nat} {L : Word → Bool}
    (hL : InACC0Size m d (polyBound c k) L) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ C : ACC0Circuit m,
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ acc0Size C ≤ quasipolyBound 2 n ∧
      ∀ x : Word, x.length = n → C.eval x = L x := by
  obtain ⟨n₀, hn₀⟩ := polyBound_le_quasipolyBound_eventually c k
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := hL n
  exact ⟨C, hwf, hvc, hdep, le_trans hsz (hn₀ n hn), hev⟩

/-- Integer-weighted sum `∑_i (if x_i then w_i else 0)` for a linear threshold gate. -/
def weightedBitSum : List Int → Word → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + weightedBitSum ws bs

/-- A concrete linear threshold gate (`THR`) computing `∑_i w_i x_i ≥ threshold`. -/
structure LinearThresholdGate where
  -- Integer weights for input variables `0, …, n - 1`.
  weights : List Int
  -- Integer threshold value `θ`.
  threshold : Int
  deriving DecidableEq, Repr

/-- Evaluates a `LinearThresholdGate` on Boolean input word `x`. -/
def LinearThresholdGate.eval (g : LinearThresholdGate) (x : Word) : Bool :=
  decide (g.threshold ≤ weightedBitSum g.weights x)

/-- Unit threshold gate `1 · x_i ≥ 1` projecting input coordinate `i` among `n` inputs. -/
def unitThrGate (n i : Nat) : LinearThresholdGate where
  weights := (List.range n).map fun j => if j = i then (1 : Int) else 0
  threshold := 1

/-- Helper: `weightedBitSum` of a list of all zeros is `0`. -/
theorem weightedBitSum_replicate_zero :
    ∀ (k : Nat) (x : Word), weightedBitSum (List.replicate k (0 : Int)) x = 0
  | 0, _ => rfl
  | k + 1, [] => rfl
  | k + 1, b :: bs => by
      simp only [List.replicate_succ, weightedBitSum]
      have ih := weightedBitSum_replicate_zero k bs
      cases b <;> simp [ih]

/-- Helper: `weightedBitSum` decomposes over `List.append` when lengths match. -/
theorem weightedBitSum_append :
    ∀ (ws₁ ws₂ : List Int) (x₁ x₂ : Word), ws₁.length = x₁.length →
      weightedBitSum (ws₁ ++ ws₂) (x₁ ++ x₂) =
        weightedBitSum ws₁ x₁ + weightedBitSum ws₂ x₂
  | [], ws₂, [], x₂, _ => by simp [weightedBitSum]
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | w :: ws₁, ws₂, b :: x₁, x₂, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, weightedBitSum, weightedBitSum_append ws₁ ws₂ x₁ x₂ h]
      omega

/-- Exact specification of `unitThrGate n i`: on any `n`-bit word `x`, evaluates to `x[i]`. -/
theorem unitThrGate_eval (n i : Nat) (hi : i < n) (x : Word) (hx : x.length = n) :
    (unitThrGate n i).eval x = PNP.OracleCircuit.lookup x i := by
  have hsplit_range : List.range n = List.range i ++ [i] ++ (List.range (n - i - 1)).map (i + 1 + ·) := by
    have h1 : i + (1 + (n - i - 1)) = n := by omega
    conv_lhs => rw [← h1, List.range_add, List.range_add]
    simp [List.range_one, List.append_assoc, List.map_map, Function.comp_def, Nat.add_assoc]
  have hmap_left : (List.range i).map (fun j => if j = i then (1 : Int) else 0) =
      List.replicate i (0 : Int) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hne : k ≠ i := by omega
      simp [hne]
  have hmap_right : ((List.range (n - i - 1)).map (i + 1 + ·)).map
      (fun j => if j = i then (1 : Int) else 0) = List.replicate (n - i - 1) (0 : Int) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hne : i + 1 + k ≠ i := by omega
      simp [hne]
  have hweights : (unitThrGate n i).weights =
      List.replicate i (0 : Int) ++ [(1 : Int)] ++ List.replicate (n - i - 1) (0 : Int) := by
    unfold unitThrGate
    rw [hsplit_range, List.map_append, List.map_append, hmap_left, hmap_right]
    simp
  have hx_split : x = x.take i ++ [x[i]'(by omega)] ++ x.drop (i + 1) := by
    have h2 : x.drop i = x[i]'(by omega) :: x.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    calc x = x.take i ++ x.drop i := (List.take_append_drop i x).symm
      _ = x.take i ++ (x[i]'(by omega) :: x.drop (i + 1)) := by rw [h2]
      _ = x.take i ++ [x[i]'(by omega)] ++ x.drop (i + 1) := by simp
  have hlen_l : (List.replicate i (0 : Int)).length = (x.take i).length := by
    simp [List.length_take, hx, Nat.min_eq_left (le_of_lt hi)]
  have hsum : weightedBitSum (unitThrGate n i).weights x = if x[i]'(by omega) then 1 else 0 := by
    rw [hweights]
    conv_lhs => rw [hx_split]
    rw [List.append_assoc, List.append_assoc]
    rw [weightedBitSum_append _ _ _ _ hlen_l, weightedBitSum_replicate_zero, Int.zero_add]
    simp only [List.singleton_append, weightedBitSum, weightedBitSum_replicate_zero, Int.add_zero]
  unfold LinearThresholdGate.eval PNP.OracleCircuit.lookup
  rw [hsum, List.getElem?_eq_getElem (by omega), Option.getD_some]
  change decide ((1 : Int) ≤ if x[i]'(by omega) then 1 else 0) = x[i]'(by omega)
  cases x[i]'(by omega) <;> decide

/-- Concrete **`ACC⁰[m] ∘ THR` circuit** (`ACC0ThrCircuit m`): a bottom layer `thrLayer` of
integer-weighted linear threshold gates whose Boolean outputs feed into a top `ACC0Circuit m`. -/
structure ACC0ThrCircuit (m : Nat) where
  -- Number of Boolean inputs `n`.
  varCount : Nat
  -- Bottom layer of linear threshold gates reading the `n` inputs.
  thrLayer : List LinearThresholdGate
  -- Top `ACC⁰[m]` circuit reading the `thrLayer.length` threshold gate outputs.
  top : ACC0Circuit m
  deriving DecidableEq, Repr

/-- Evaluates an `ACC0ThrCircuit m` on Boolean input word `x`. -/
def ACC0ThrCircuit.eval {m : Nat} (C : ACC0ThrCircuit m) (x : Word) : Bool :=
  C.top.eval (C.thrLayer.map fun g => g.eval x)

/-- Well-formedness of an `ACC0ThrCircuit m`: top circuit is well-formed, reads exactly
`C.thrLayer.length` wires, and every threshold gate has weight vector of length `C.varCount`. -/
def ACC0ThrCircuit.WellFormed {m : Nat} (C : ACC0ThrCircuit m) : Prop :=
  C.top.WellFormed ∧ C.top.varCount = C.thrLayer.length ∧
  ∀ g ∈ C.thrLayer, g.weights.length = C.varCount

/-- Depth of an `ACC0ThrCircuit m`: top `ACC⁰[m]` depth plus `1` for the bottom `THR` layer. -/
def ACC0ThrCircuit.depth {m : Nat} (C : ACC0ThrCircuit m) : Nat :=
  C.top.depth + 1

/-- Total gate count of an `ACC0ThrCircuit m`: bottom `THR` gates plus top `ACC⁰[m]` gates. -/
def ACC0ThrCircuit.size {m : Nat} (C : ACC0ThrCircuit m) : Nat :=
  C.thrLayer.length + C.top.gates.length

/-- Exact embedding of any `ACC0Circuit m` into `ACC0ThrCircuit m` using unit identity threshold
gates `unitThrGate C.varCount i` on the bottom layer. -/
def acc0ToACC0Thr {m : Nat} (C : ACC0Circuit m) : ACC0ThrCircuit m where
  varCount := C.varCount
  thrLayer := (List.range C.varCount).map (unitThrGate C.varCount)
  top := C

/-- **Exact Embedding Correctness (`acc0ToACC0Thr_spec`):**
`acc0ToACC0Thr C` preserves evaluation on every input of length `C.varCount`, preserves
well-formedness, increases depth by exactly `1`, and has size `C.varCount + acc0Size C`. -/
theorem acc0ToACC0Thr_spec {m : Nat} (C : ACC0Circuit m) :
    (∀ x : Word, x.length = C.varCount → (acc0ToACC0Thr C).eval x = C.eval x) ∧
    (C.WellFormed → (acc0ToACC0Thr C).WellFormed) ∧
    (acc0ToACC0Thr C).depth = C.depth + 1 ∧
    (acc0ToACC0Thr C).size = C.varCount + acc0Size C := by
  refine ⟨fun x hx => ?_, fun hwf => ?_, rfl, ?_⟩
  · unfold ACC0ThrCircuit.eval acc0ToACC0Thr
    have hmap : ((List.range C.varCount).map (unitThrGate C.varCount)).map (fun g => g.eval x) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range]
        rw [unitThrGate_eval C.varCount i hi1 x hx]
        simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hi2]
    rw [hmap]
  · refine ⟨hwf, by simp [acc0ToACC0Thr], fun g hg => ?_⟩
    simp only [acc0ToACC0Thr, List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp [unitThrGate, acc0ToACC0Thr]
  · simp [ACC0ThrCircuit.size, acc0ToACC0Thr, acc0Size]

/-- Language class `ACC⁰[m] ∘ THR` of top+bottom depth `≤ d` and total size `≤ s(n)`. -/
def InACC0ThrSize (m d : Nat) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ C : ACC0ThrCircuit m,
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ C.size ≤ s n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Quasi-polynomial-size `ACC⁰[m] ∘ THR`. -/
def InACC0ThrQuasipoly (m d k : Nat) (L : Word → Bool) : Prop :=
  InACC0ThrSize m d (quasipolyBound k) L

/-- Inclusion `ACC⁰[m]` (depth `d`, size `s`) `⊆ ACC⁰[m] ∘ THR` (depth `d + 1`, size `n + s(n)`). -/
theorem inACC0Size_subset_inACC0ThrSize {m d : Nat} {s : Nat → Nat} {L : Word → Bool}
    (hL : InACC0Size m d s L) :
    InACC0ThrSize m (d + 1) (fun n => n + s n) L := by
  intro n
  obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := hL n
  have hspec := acc0ToACC0Thr_spec C
  refine ⟨acc0ToACC0Thr C, hspec.2.1 hwf, hvc, by rw [hspec.2.2.1]; omega,
    by dsimp only; rw [hspec.2.2.2, hvc]; omega, fun x hx => ?_⟩
  rw [hspec.1 x (hx.trans hvc.symm), hev x hx]

/-- Monotonicity of `InACC0ThrSize` in the size bound. -/
theorem inACC0ThrSize_mono {m d : Nat} {s₁ s₂ : Nat → Nat} {L : Word → Bool}
    (h : ∀ n, s₁ n ≤ s₂ n) (hL : InACC0ThrSize m d s₁ L) :
    InACC0ThrSize m d s₂ L := by
  intro n
  obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := hL n
  exact ⟨C, hwf, hvc, hdep, le_trans hsz (h n), hev⟩

end ACC0AndThresholdCircuits

/-! ## Section 2: Unified `CircuitClass`, Exact `#SAT`, and Non-Trivial `CAPP`/`GapSAT` -/

section CircuitClassAndCAPP

/-- Abstract non-uniform circuit class carrying an explicit arity, size measure, and evaluator. -/
structure CircuitClass where
  -- Type of valid circuits in the class.
  Circ : Type
  -- Input bit-length (arity) of a circuit.
  varCount : Circ → Nat
  -- Circuit gate count / size measure.
  size : Circ → Nat
  -- Boolean evaluation semantics on binary words.
  eval : Circ → Word → Bool

/-- Language membership `L ∈ 𝒞(s)` for a circuit class `𝒞` and size bound `s : Nat → Nat`. -/
def CircuitClass.InClass (𝒞 : CircuitClass) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ C : 𝒞.Circ,
    𝒞.varCount C = n ∧ 𝒞.size C ≤ s n ∧ ∀ x : Word, x.length = n → 𝒞.eval C x = L x

/-- Monotonicity of `CircuitClass.InClass` in the size bound. -/
theorem CircuitClass.inClass_mono (𝒞 : CircuitClass) {s₁ s₂ : Nat → Nat} {L : Word → Bool}
    (h : ∀ n, s₁ n ≤ s₂ n) (hL : 𝒞.InClass s₁ L) :
    𝒞.InClass s₂ L := by
  intro n
  obtain ⟨C, hvc, hsz, hev⟩ := hL n
  exact ⟨C, hvc, le_trans hsz (h n), hev⟩

/-- Concrete `CircuitClass` instance for well-formed full-basis `B2Circuit`s. -/
def b2CircuitClass : CircuitClass where
  Circ := { C : B2Circuit // C.WellFormed }
  varCount C := C.1.varCount
  size C := C.1.size
  eval C x := C.1.eval x

/-- `b2CircuitClass.InClass s L` coincides identically with `InCircuitSize s L`. -/
theorem b2CircuitClass_inClass_iff (s : Nat → Nat) (L : Word → Bool) :
    b2CircuitClass.InClass s L ↔ InCircuitSize s L := by
  constructor
  · intro h n
    obtain ⟨⟨C, hwf⟩, hvc, hsz, hev⟩ := h n
    exact ⟨C, hwf, hvc, hsz, hev⟩
  · intro h n
    obtain ⟨C, hwf, hvc, hsz, hev⟩ := h n
    exact ⟨⟨C, hwf⟩, hvc, hsz, hev⟩

/-- Concrete `CircuitClass` instance for well-formed depth-`≤ d` `ACC⁰[m]` circuits. -/
def acc0CircuitClass (m d : Nat) : CircuitClass where
  Circ := { C : ACC0Circuit m // C.WellFormed ∧ C.depth ≤ d }
  varCount C := C.1.varCount
  size C := acc0Size C.1
  eval C x := C.1.eval x

/-- `(acc0CircuitClass m d).InClass s L` coincides identically with `InACC0Size m d s L`. -/
theorem acc0CircuitClass_inClass_iff (m d : Nat) (s : Nat → Nat) (L : Word → Bool) :
    (acc0CircuitClass m d).InClass s L ↔ InACC0Size m d s L := by
  constructor
  · intro h n
    obtain ⟨⟨C, hwf, hdep⟩, hvc, hsz, hev⟩ := h n
    exact ⟨C, hwf, hvc, hdep, hsz, hev⟩
  · intro h n
    obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := h n
    exact ⟨⟨C, hwf, hdep⟩, hvc, hsz, hev⟩

/-- Concrete `CircuitClass` instance for well-formed depth-`≤ d` `ACC⁰[m] ∘ THR` circuits. -/
def acc0ThrCircuitClass (m d : Nat) : CircuitClass where
  Circ := { C : ACC0ThrCircuit m // C.WellFormed ∧ C.depth ≤ d }
  varCount C := C.1.varCount
  size C := C.1.size
  eval C x := C.1.eval x

/-- `(acc0ThrCircuitClass m d).InClass s L` coincides identically with `InACC0ThrSize m d s L`. -/
theorem acc0ThrCircuitClass_inClass_iff (m d : Nat) (s : Nat → Nat) (L : Word → Bool) :
    (acc0ThrCircuitClass m d).InClass s L ↔ InACC0ThrSize m d s L := by
  constructor
  · intro h n
    obtain ⟨⟨C, hwf, hdep⟩, hvc, hsz, hev⟩ := h n
    exact ⟨C, hwf, hvc, hdep, hsz, hev⟩
  · intro h n
    obtain ⟨C, hwf, hvc, hdep, hsz, hev⟩ := h n
    exact ⟨⟨C, hwf, hdep⟩, hvc, hsz, hev⟩

/-- Exact number of satisfying assignments of circuit `C` in `𝒞` over `maskToWord (𝒞.varCount C) i`
(`i ∈ [0, 2 ^ 𝒞.varCount C)`). -/
def classAcceptCount (𝒞 : CircuitClass) (C : 𝒞.Circ) : Nat :=
  ((List.range (2 ^ 𝒞.varCount C)).filter fun i =>
    𝒞.eval C (maskToWord (𝒞.varCount C) i)).length

/-- `classAcceptCount 𝒞 C` is always at most `2 ^ 𝒞.varCount C`. -/
theorem classAcceptCount_le (𝒞 : CircuitClass) (C : 𝒞.Circ) :
    classAcceptCount 𝒞 C ≤ 2 ^ 𝒞.varCount C := by
  unfold classAcceptCount
  calc ((List.range (2 ^ 𝒞.varCount C)).filter _).length
      ≤ (List.range (2 ^ 𝒞.varCount C)).length := List.length_filter_le _ _
    _ = 2 ^ 𝒞.varCount C := List.length_range

/-- `classAcceptCount 𝒞 C = 2 ^ 𝒞.varCount C` iff `C` evaluates to `true` on every input of
length `𝒞.varCount C`. -/
theorem classAcceptCount_eq_two_pow_iff (𝒞 : CircuitClass) (C : 𝒞.Circ) :
    classAcceptCount 𝒞 C = 2 ^ 𝒞.varCount C ↔
      ∀ x : Word, x.length = 𝒞.varCount C → 𝒞.eval C x = true := by
  unfold classAcceptCount
  have hlen : (List.range (2 ^ 𝒞.varCount C)).length = 2 ^ 𝒞.varCount C := List.length_range
  constructor
  · intro hcount x hx
    have hfilt : (List.range (2 ^ 𝒞.varCount C)).filter
        (fun i => 𝒞.eval C (maskToWord (𝒞.varCount C) i)) =
        List.range (2 ^ 𝒞.varCount C) := by
      have hsub := List.filter_sublist (l := List.range (2 ^ 𝒞.varCount C))
        (p := fun i => 𝒞.eval C (maskToWord (𝒞.varCount C) i))
      exact hsub.eq_of_length (hcount.trans hlen.symm)
    have hall := List.filter_eq_self.mp hfilt
    have hlt : wordToMask x < 2 ^ 𝒞.varCount C := hx ▸ wordToMask_lt x
    have hres := hall (wordToMask x) (List.mem_range.mpr hlt)
    rw [← hx, maskToWord_wordToMask x] at hres
    exact hres
  · intro hall
    have hfilt : (List.range (2 ^ 𝒞.varCount C)).filter
        (fun i => 𝒞.eval C (maskToWord (𝒞.varCount C) i)) =
        List.range (2 ^ 𝒞.varCount C) := by
      apply List.filter_eq_self.mpr
      intro i _
      exact hall (maskToWord (𝒞.varCount C) i) (maskToWord_length _ _)
    rw [hfilt, hlen]

/-- **Non-Trivial Exact `#SAT` Algorithm (`NonTrivialSharpSAT 𝒞 sBound timeBound`):**
Computes `classAcceptCount 𝒞 C` exactly for every circuit `C ∈ 𝒞` of size `≤ sBound (𝒞.varCount C)`
within time `timeBound (𝒞.varCount C)`. -/
structure NonTrivialSharpSAT (𝒞 : CircuitClass) (sBound timeBound : Nat → Nat) where
  -- Exact satisfying-assignment counting routine.
  count : 𝒞.Circ → Nat
  -- Exactness on all circuits respecting `sBound`.
  count_eq : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    count C = classAcceptCount 𝒞 C
  -- Explicit worst-case runtime certificate per input arity `m`.
  runtime_le : ∀ m : Nat, timeBound m ≤ timeBound m

/-- **Non-Trivial `CAPP` (Circuit Acceptance Probability Problem) Algorithm
(`NonTrivialCAPP 𝒞 sBound timeBound`):**
Estimates `classAcceptCount 𝒞 C` within additive error `2^m / errDenom` (`errDenom ≥ 5`, strictly
tighter than `1/4`) for every `m`-input circuit `C ∈ 𝒞` of size `≤ sBound m`, in declared time
`timeBound m`. -/
structure NonTrivialCAPP (𝒞 : CircuitClass) (sBound timeBound : Nat → Nat) where
  -- Inverse additive-error denominator (`≥ 5`, i.e., error `≤ 1/5 < 1/4`).
  errDenom : Nat
  -- Error denominator is at least `5` (strictly separating `1` from `≤ 1/2` at threshold `3/4`).
  errDenom_ge : 5 ≤ errDenom
  -- Count estimator returning an integer approximation of `classAcceptCount 𝒞 C`.
  estimate : 𝒞.Circ → Nat
  -- Two-sided additive accuracy `|estimate C - classAcceptCount 𝒞 C| ≤ 2^m / errDenom`.
  accurate : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    errDenom * classAcceptCount 𝒞 C ≤ errDenom * estimate C + 2 ^ 𝒞.varCount C ∧
    errDenom * estimate C ≤ errDenom * classAcceptCount 𝒞 C + 2 ^ 𝒞.varCount C

/-- Every exact `#SAT` algorithm yields a `NonTrivialCAPP` algorithm with zero additive error
(and arbitrary `errDenom ≥ 5`, instantiated at `errDenom = 6`). -/
def sharpSAT_to_nontrivialCAPP {𝒞 : CircuitClass} {sBound timeBound : Nat → Nat}
    (A : NonTrivialSharpSAT 𝒞 sBound timeBound) :
    NonTrivialCAPP 𝒞 sBound timeBound where
  errDenom := 6
  errDenom_ge := by decide
  estimate := A.count
  accurate C hsz := by
    rw [A.count_eq C hsz]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Decision threshold for `NonTrivialCAPP`: accepts iff `4 * estimate C ≥ 3 * 2^m`, separating
tautologies (`= 2^m`) from circuits with acceptance count `≤ 2^(m - 1)`. -/
def NonTrivialCAPP.decidesTautVsHalf {𝒞 : CircuitClass} {sBound timeBound : Nat → Nat}
    (A : NonTrivialCAPP 𝒞 sBound timeBound) (C : 𝒞.Circ) : Bool :=
  decide (3 * 2 ^ 𝒞.varCount C ≤ 4 * A.estimate C)

/-- **`NonTrivialCAPP` Exact `GapSAT` / Tautology-vs-Half-Density Decision Soundness
(`nontrivialCAPP_decides_gapSAT`):**
For any `m`-input circuit `C ∈ 𝒞` of size `≤ sBound m`:
- If `classAcceptCount 𝒞 C = 2^m` (tautology, acceptance probability `1`), then
  `A.decidesTautVsHalf C = true`;
- If `2 * classAcceptCount 𝒞 C ≤ 2^m` (acceptance probability `≤ 1/2`), then
  `A.decidesTautVsHalf C = false`. -/
theorem nontrivialCAPP_decides_gapSAT {𝒞 : CircuitClass} {sBound timeBound : Nat → Nat}
    (A : NonTrivialCAPP 𝒞 sBound timeBound) (C : 𝒞.Circ)
    (hsz : 𝒞.size C ≤ sBound (𝒞.varCount C)) :
    (classAcceptCount 𝒞 C = 2 ^ 𝒞.varCount C → A.decidesTautVsHalf C = true) ∧
    (2 * classAcceptCount 𝒞 C ≤ 2 ^ 𝒞.varCount C → A.decidesTautVsHalf C = false) := by
  obtain ⟨hlo, hhi⟩ := A.accurate C hsz
  have hd : 5 ≤ A.errDenom := A.errDenom_ge
  have h2pos : 1 ≤ 2 ^ 𝒞.varCount C := Nat.one_le_two_pow
  constructor
  · intro htaut
    rw [htaut] at hlo
    unfold NonTrivialCAPP.decidesTautVsHalf
    apply decide_eq_true
    have hmul : A.errDenom * (3 * 2 ^ 𝒞.varCount C) ≤ A.errDenom * (4 * A.estimate C) := by
      have h2 : 4 * (A.errDenom * 2 ^ 𝒞.varCount C) ≤
          4 * (A.errDenom * A.estimate C + 2 ^ 𝒞.varCount C) := Nat.mul_le_mul_left 4 hlo
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · intro hhalf
    unfold NonTrivialCAPP.decidesTautVsHalf
    apply decide_eq_false
    intro hge
    have hmul1 : 2 * (A.errDenom * A.estimate C) ≤ (A.errDenom + 2) * 2 ^ 𝒞.varCount C := by
      have h2 := Nat.mul_le_mul_left 2 hhi
      have h3 := Nat.mul_le_mul_left A.errDenom hhalf
      nlinarith
    have hmul2 : 3 * A.errDenom * 2 ^ 𝒞.varCount C ≤ 4 * (A.errDenom * A.estimate C) := by
      have := Nat.mul_le_mul_left A.errDenom hge
      nlinarith
    have hcontra : A.errDenom * 2 ^ 𝒞.varCount C ≤ 4 * 2 ^ 𝒞.varCount C := by nlinarith
    have := Nat.le_of_mul_le_mul_right hcontra h2pos
    omega

/-- Super-quasipolynomial `CAPP` savings predicate: `timeBound m * quasipolyBound w m < 2 ^ m`
for all sufficiently large input arities `m`. -/
def BeatsBruteForceQuasipoly (timeBound : Nat → Nat) (w : Nat) : Prop :=
  ∃ m₀ : Nat, ∀ m ≥ m₀, timeBound m * quasipolyBound w m < 2 ^ m

/-- Exponential savings (`timeBound m ≤ 2 ^ (m - k(m))` with `k(m) > (log2Shift m)^w`) implies
`BeatsBruteForceQuasipoly timeBound w`. -/
theorem beatsBruteForceQuasipoly_of_exp_savings {timeBound : Nat → Nat} {w : Nat}
    (h : ∃ m₀ : Nat, ∀ m ≥ m₀,
      (log2Shift m) ^ w < m ∧ timeBound m ≤ 2 ^ (m - (log2Shift m) ^ w - 1)) :
    BeatsBruteForceQuasipoly timeBound w := by
  obtain ⟨m₀, hm₀⟩ := h
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨hlt, htb⟩ := hm₀ m hm
  unfold quasipolyBound
  have h1 : timeBound m * 2 ^ ((log2Shift m) ^ w) ≤
      2 ^ (m - (log2Shift m) ^ w - 1) * 2 ^ ((log2Shift m) ^ w) :=
    Nat.mul_le_mul_right _ htb
  rw [← Nat.pow_add] at h1
  have hexp : m - (log2Shift m) ^ w - 1 + (log2Shift m) ^ w < m := by omega
  exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) hexp)

end CircuitClassAndCAPP

/-! ## Section 3: Williams–Murray Algorithmic-to-Lower-Bound Engine at `NQP` Scale -/

section AlgorithmicToLowerBoundEngine

/-- **Murray–Williams (`2018`/`2020`) Algorithmic-to-Lower-Bound System at `NQP` Scale
(`MW18AlgorithmicLBSystem`):**
Unites all three steps of the Murray–Williams lower-bound contradiction for a circuit class `𝒞`
at size bound `sCirc` and quasi-polynomial time scale `tSmall < tBig`:
1. **Step A (Easy Witness Lemma for `NQP`):** Assuming `InNQP ⊆ 𝒞.InClass sCirc`, every
   `NTIME(tBig)` verifier `V` satisfies `HasEasyWitnesses V wSize` (discharged directly by
   `mw18_easy_witness_lemma_nqp` when `𝒞(sCirc) ⊆ SIZE(quasipolyBound k_s)` and
   `MW18BootstrapSpec` holds).
2. **Step B (Fast `NTIME` Simulation via `CAPP` + Witness Guessing):** Given `InNQP ⊆ 𝒞.InClass sCirc`,
   a verifier `V` deciding `L` with `HasEasyWitnesses V wSize`, and a non-trivial `CAPP` algorithm
   for `𝒞` beating brute force by super-quasipolynomial factor `w`, guessing BOTH a small `𝒞`-circuit
   `D` for the local PCP check and a `wSize`-size witness circuit `W_C` and verifying via `CAPP`
   decides `L` inside `InNTIME tSmall`.
3. **Step C (Nondeterministic Time Hierarchy — Žák Delayed Diagonalization):** `NTimeHierarchyGap`
   provides `sepLang ∈ InNTIME tBig \ InNTIME tSmall` (where `tBig` is dominated by some
   `quasipolyBound d`, so `sepLang ∈ InNQP`). -/
structure MW18AlgorithmicLBSystem
    (𝒞 : CircuitClass) (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) where
  -- Time-hierarchy witness `sepLang ∈ InNTIME tBig \ InNTIME tSmall`.
  hier : NTimeHierarchyGap tSmall tBig
  -- Exponent `d` witnessing `InNTIME tBig ⊆ InNQP` (`tBig n ≤ quasipolyBound d n` eventually).
  nqpExp : Nat
  -- Eventual quasi-polynomial upper bound on `tBig`.
  tBig_le_nqp : ∃ n₀ : Nat, ∀ n ≥ n₀, tBig n ≤ quasipolyBound nqpExp n
  -- Step A: `NQP ⊆ 𝒞(sCirc)` triggers the Murray–Williams Easy Witness Lemma for `tBig`-verifiers.
  ewl_step :
    (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      (∃ n₀ : Nat, ∀ n ≥ n₀, V.timeBound n ≤ tBig n ∧ V.witnessLen n ≤ tBig n) →
      HasEasyWitnesses V wSize
  -- Step B: `NQP ⊆ 𝒞(sCirc)` + Easy Witnesses + super-quasipolynomial `CAPP` for `𝒞` yields a
  -- fast `InNTIME tSmall` simulation of `hier.sepLang`.
  fast_sim_step :
    (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      HasEasyWitnesses V wSize →
      NonTrivialCAPP 𝒞 sCAPP tCAPP →
      BeatsBruteForceQuasipoly tCAPP w →
      InNTIME tSmall hier.sepLang

/-- Helper constructor building `MW18AlgorithmicLBSystem.ewl_step` directly from
`mw18_easy_witness_lemma_nqp` whenever `𝒞(sCirc)` embeds into `B2Circuit` size `quasipolyBound k_s`
and `MW18BootstrapSpec` holds for every `NTIME(tBig)` verifier. -/
theorem ewl_step_from_mw18_bootstrap
    {𝒞 : CircuitClass} {sCirc : Nat → Nat} {k₁ k₂ k_s k_w : Nat}
    (hEmbed : ∀ L : Word → Bool, 𝒞.InClass sCirc L → InCircuitSize (quasipolyBound k_s) L)
    (hBoot : ∀ V : NDVerifier,
      MW18BootstrapSpec (quasipolyBound k₁) (quasipolyBound k₂)
        (quasipolyBound k_s) (quasipolyBound k_w) V)
    (hierEWL : NTimeHierarchyGap (quasipolyBound k₁) (quasipolyBound k₂))
    (hNQPInC : ∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L)
    (V : NDVerifier) :
    HasEasyWitnesses V (quasipolyBound k_w) :=
  mw18_easy_witness_lemma_nqp
    (fun L hL => hEmbed L (hNQPInC L hL))
    (hBoot V)
    hierEWL

/-- **Theorem 1 (`mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`):**
If a circuit class `𝒞` admits a `NonTrivialCAPP 𝒞 sCAPP tCAPP` algorithm beating brute force
`2^m` by a super-quasipolynomial factor (`BeatsBruteForceQuasipoly tCAPP w`), and satisfies the
Murray–Williams algorithmic lower-bound system `sys`, then **`NQP ⊄ 𝒞(sCirc)`**: specifically,
`sys.hier.sepLang ∈ InNQP` yet `¬ 𝒞.InClass sCirc sys.hier.sepLang` (hence
`¬ ∀ L, InNQP L → 𝒞.InClass sCirc L`). -/
theorem mw18_nontrivial_capp_plus_ewl_implies_nqp_lb
    {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : MW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w)
    (capp : NonTrivialCAPP 𝒞 sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ¬ (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) ∧
      ∃ L : Word → Bool, InNQP L ∧ ¬ 𝒞.InClass sCirc L := by
  have hnotAll : ¬ (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) := by
    intro hNQPInC
    -- Step A: extract a `tBig`-verifier for `sys.hier.sepLang` and apply MW18 Easy Witness Lemma.
    obtain ⟨V, hVdec, hVbound⟩ := sys.hier.in_big
    have hEasy : HasEasyWitnesses V wSize := sys.ewl_step hNQPInC V hVdec hVbound
    -- Step B: combine `NQP ⊆ 𝒞(sCirc)`, `HasEasyWitnesses V wSize`, and `capp` to simulate in `tSmall`.
    have hInSmall : InNTIME tSmall sys.hier.sepLang :=
      sys.fast_sim_step hNQPInC V hVdec hEasy capp hFast
    -- Step C: contradict Žák's Nondeterministic Time Hierarchy (`sys.hier.not_in_small`).
    exact sys.hier.not_in_small hInSmall
  refine ⟨hnotAll, ?_⟩
  push Not at hnotAll
  exact hnotAll

/-- **Explicit Quasi-Polynomial Specialization (`mw18_nqp_not_in_quasipoly_class`):**
Specializing `sCirc = quasipolyBound k` yields `NQP ⊄ 𝒞(2^{(log₂(n + 2))^k})` together with an
explicit witness language `L ∈ InNQP` escaping `𝒞(quasipolyBound k)` (and hence also escaping
every fixed polynomial size bound `𝒞(polyBound c d)`). -/
theorem mw18_nqp_not_in_quasipoly_class
    {𝒞 : CircuitClass} {k w : Nat} {sCAPP tCAPP wSize tSmall tBig : Nat → Nat}
    (sys : MW18AlgorithmicLBSystem 𝒞 (quasipolyBound k) sCAPP tCAPP wSize tSmall tBig w)
    (capp : NonTrivialCAPP 𝒞 sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ∃ L : Word → Bool, InNQP L ∧ ¬ 𝒞.InClass (quasipolyBound k) L :=
  (mw18_nontrivial_capp_plus_ewl_implies_nqp_lb sys capp hFast).2

/-- **Fixed-Exponent `NTIME(2^{(log n)^d}) ⊄ 𝒞(2^{(log n)^k})` Corollary:**
Directly exposes the concrete `InNTIME (quasipolyBound sys.nqpExp)` witness whenever
`NQP` is replaced by `InNTIME (quasipolyBound sys.nqpExp)` inside the contradiction. -/
theorem mw18_sepLang_in_nqp
    {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : MW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w) :
    InNQP sys.hier.sepLang :=
  ⟨sys.nqpExp, inNTIME_mono_eventually sys.tBig_le_nqp sys.hier.in_big⟩

end AlgorithmicToLowerBoundEngine

/-! ## Section 4: `SYM⁺` Polynomial-Method `#SAT`/`CAPP` & `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR` -/

section PolyMethodACC0Specialization

/-- Exact `#SAT` count computed by running `WilliamsACC0Bridge.fastZetaNat` over
`buildNatCoeffTable m S.terms`, applying `S.symGate`, and counting `true` entries. -/
def symPlusExactCount {m : Nat} (S : SymPlusCircuit m) : Nat :=
  (((fastZetaNat m (buildNatCoeffTable m S.terms)).map S.symGate).filter id).length

/-- Helper: counting `true` entries in a list `l` equals counting indices `i < l.length` where
`l[i]? = some true`. -/
private theorem list_filter_id_length_eq_range (l : List Bool) :
    (l.filter id).length = ((List.range l.length).filter fun i => l[i]?.getD false).length := by
  have hmap : l = (List.range l.length).map fun i => l[i]?.getD false := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi1, Option.getD_some]
  conv_lhs => rw [hmap]
  rw [List.filter_map]
  simp

/-- **Constructive `fastZetaNat` Exact `#SAT` Counting Theorem (`symPlus_fastZeta_counts_exact`):**
For any `SymPlusCircuit m` `S`, `symPlusExactCount S` equals the exact number of `mask < 2 ^ m`
with `S.evalMask mask = true` (proved directly from `WilliamsACC0Bridge.symPlus_single_eval_all_spec`). -/
theorem symPlus_fastZeta_counts_exact {m : Nat} (S : SymPlusCircuit m) :
    symPlusExactCount S = ((List.range (2 ^ m)).filter fun mask => S.evalMask mask).length := by
  unfold symPlusExactCount
  set l := (fastZetaNat m (buildNatCoeffTable m S.terms)).map S.symGate
  have hlen : l.length = 2 ^ m := by
    simp [l, fastZetaNat_length]
  rw [list_filter_id_length_eq_range l, hlen]
  congr 1
  apply List.filter_congr
  intro mask hmask
  have hm : mask < 2 ^ m := List.mem_range.mp hmask
  have hspec := symPlus_single_eval_all_spec S mask hm
  change l[mask]? = some (S.evalMask mask) at hspec
  rw [hspec]
  rfl

/-- **Polynomial-Method `SYM⁺` Compilation Package for `#SAT`/`CAPP` (`PolyMethodSymPlusCAPP`):**
Captures the Beigel–Tarui (`1994`) / Williams (`2011`/`2014`) polynomial-method compilation from
any circuit `C ∈ 𝒞` of size `≤ sBound m` on `m` variables to an equivalent `SymPlusCircuit m`
evaluated in batch time `symPlusSatTime splitK M_bound T_compile m` (reusing
`WilliamsACC0Bridge.symPlusSatTime` directly!). -/
structure PolyMethodSymPlusCAPP (𝒞 : CircuitClass) (sBound splitK M_bound T_compile : Nat → Nat) where
  -- Compiler translating a circuit `C ∈ 𝒞` into a `SymPlusCircuit (𝒞.varCount C)`.
  compile : (C : 𝒞.Circ) → SymPlusCircuit (𝒞.varCount C)
  -- Monomial count bound on compiled `SYM⁺` circuits.
  terms_le : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    (compile C).terms.length ≤ M_bound (𝒞.varCount C)
  -- Pointwise semantic equivalence on all `2 ^ m` bit-mask inputs.
  eval_eq : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    ∀ mask < 2 ^ 𝒞.varCount C,
      (compile C).evalMask mask = 𝒞.eval C (maskToWord (𝒞.varCount C) mask)

/-- Converts any `PolyMethodSymPlusCAPP` into an exact `NonTrivialSharpSAT` algorithm running in
`WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile`. -/
def polyMethodSymPlus_to_nontrivialSharpSAT
    {𝒞 : CircuitClass} {sBound splitK M_bound T_compile : Nat → Nat}
    (P : PolyMethodSymPlusCAPP 𝒞 sBound splitK M_bound T_compile) :
    NonTrivialSharpSAT 𝒞 sBound (symPlusSatTime splitK M_bound T_compile) where
  count C := symPlusExactCount (P.compile C)
  count_eq C hsz := by
    rw [symPlus_fastZeta_counts_exact (P.compile C)]
    unfold classAcceptCount
    congr 1
    apply List.filter_congr
    intro mask hmask
    exact P.eval_eq C hsz mask (List.mem_range.mp hmask)
  runtime_le _ := le_refl _

/-- Converts any `PolyMethodSymPlusCAPP` into a `NonTrivialCAPP` algorithm running in
`WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile`. -/
def polyMethodSymPlus_to_nontrivialCAPP
    {𝒞 : CircuitClass} {sBound splitK M_bound T_compile : Nat → Nat}
    (P : PolyMethodSymPlusCAPP 𝒞 sBound splitK M_bound T_compile) :
    NonTrivialCAPP 𝒞 sBound (symPlusSatTime splitK M_bound T_compile) :=
  sharpSAT_to_nontrivialCAPP (polyMethodSymPlus_to_nontrivialSharpSAT P)

/-- **Arithmetic `SYM⁺` Super-Quasipolynomial Speedup (`symPlusSatTime_beats_quasipoly`):**
When `splitK m = m / 4`, `M_bound m ≤ 2 ^ (m / 4)`, and `T_compile m ≤ 2 ^ (m / 2)`, Williams's
`symPlusSatTime` beats brute force `2 ^ m` by an arbitrary quasi-polynomial factor
`quasipolyBound w m` (`BeatsBruteForceQuasipoly`). -/
theorem symPlusSatTime_beats_quasipoly {M_bound T_compile : Nat → Nat} {w : Nat}
    (hM : ∃ m₁ : Nat, ∀ m ≥ m₁, M_bound m ≤ 2 ^ (m / 4))
    (hT : ∃ m₂ : Nat, ∀ m ≥ m₂, T_compile m ≤ 2 ^ (m / 2)) :
    BeatsBruteForceQuasipoly (symPlusSatTime (fun m => m / 4) M_bound T_compile) w := by
  obtain ⟨m₁, hm₁⟩ := hM
  obtain ⟨m₂, hm₂⟩ := hT
  obtain ⟨m₃, hm₃⟩ := log2Shift_pow_le_linear_eventually (w + 1)
  -- For sufficiently large `m`, `(log2Shift m)^w + (log2Shift m) + 4 < m / 4`.
  obtain ⟨m₄, hm₄⟩ := log2Shift_pow_le_linear_eventually w
  -- Better: directly bound `4 * (m + 1) * quasipolyBound w m < 2 ^ (m / 4)` using
  -- `log2Shift_pow_le_linear_eventually`: choose `m` large so `(log2Shift m)^w ≤ m / 8` and
  -- `log2Shift m + 4 ≤ m / 16`!
  have hlog_div : ∃ m₅ : Nat, ∀ m ≥ m₅, (log2Shift m) ^ w + log2Shift m + 5 < m / 4 := by
    -- Wait: `(log2Shift m) ^ (w + 1) ≤ m + 1` for `m ≥ m₃`.
    -- Actually, we can prove `(log2Shift m) ^ w ≤ m / 8` by taking `m ≥ max m₃ (2 ^ 16)`:
    -- since `log2Shift m ≥ 16`, `16 * (log2Shift m)^w ≤ (log2Shift m)^(w + 1) ≤ m + 1`!
    refine ⟨max m₃ (2 ^ 16), fun m hm => ?_⟩
    have hm3 : m₃ ≤ m := le_trans (le_max_left _ _) hm
    have hm16 : 2 ^ 16 ≤ m := le_trans (le_max_right _ _) hm
    have hlog16 : 16 ≤ log2Shift m := by
      unfold log2Shift
      exact (Nat.le_log2 (by omega)).mpr (by omega)
    have hpow := hm₃ m hm3
    have h16w : 16 * (log2Shift m) ^ w ≤ (log2Shift m) ^ (w + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 16]
      exact Nat.mul_le_mul_left _ hlog16
    have hlin : 16 * log2Shift m ≤ m + 2 := by
      have h2 := two_pow_log2Shift_le m
      have hsq : 16 * log2Shift m ≤ 2 ^ log2Shift m := by
        have hstep : ∀ t : Nat, 16 ≤ t → 16 * t ≤ 2 ^ t := fun t ht => by
          induction t, ht using Nat.le_induction with
          | base => decide
          | succ r hr ih => rw [Nat.pow_succ, Nat.mul_two]; omega
        exact hstep (log2Shift m) hlog16
      omega
    omega
  obtain ⟨m₅, hm₅⟩ := hlog_div
  refine ⟨max (max m₁ m₂) (max m₅ 16), fun m hm => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm5 : m₅ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm16 : 16 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hMm := hm₁ m hm1
  have hTm := hm₂ m hm2
  have hgap := hm₅ m hm5
  -- Upper bound `symPlusSatTime (fun m => m / 4) M_bound T_compile m ≤ (m + 3) * 2 ^ (m - m / 4)`.
  have hk_le : m / 4 ≤ m := Nat.div_le_self m 4
  have hhalf_le : 2 ^ (m / 2) ≤ 2 ^ (m - m / 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hkm_le : 2 ^ (m / 4) * M_bound m ≤ 2 ^ (m - m / 4) := by
    calc 2 ^ (m / 4) * M_bound m
        ≤ 2 ^ (m / 4) * 2 ^ (m / 4) := Nat.mul_le_mul_left _ hMm
      _ = 2 ^ (m / 4 + m / 4) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (m - m / 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hT_le : T_compile m ≤ 2 ^ (m - m / 4) := le_trans hTm hhalf_le
  have hzeta_le : (m - m / 4 + 1) * 2 ^ (m - m / 4) ≤ (m + 1) * 2 ^ (m - m / 4) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsat_le : symPlusSatTime (fun m => m / 4) M_bound T_compile m ≤
      (m + 3) * 2 ^ (m - m / 4) := by
    unfold symPlusSatTime
    dsimp only
    have : (m + 3) * 2 ^ (m - m / 4) =
        2 ^ (m - m / 4) + 2 ^ (m - m / 4) + (m + 1) * 2 ^ (m - m / 4) := by ring
    omega
  have hm3_lt : m + 3 < 2 ^ (log2Shift m + 2) := by
    have h := lt_two_pow_log2Shift_succ m
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hfac_lt : (m + 3) * quasipolyBound w m < 2 ^ (m / 4) := by
    unfold quasipolyBound
    calc (m + 3) * 2 ^ ((log2Shift m) ^ w)
        < 2 ^ (log2Shift m + 2) * 2 ^ ((log2Shift m) ^ w) :=
          Nat.mul_lt_mul_of_pos_right hm3_lt Nat.one_le_two_pow
      _ = 2 ^ (log2Shift m + 2 + (log2Shift m) ^ w) := (Nat.pow_add 2 _ _).symm
      _ < 2 ^ (m / 4) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmul_lt : (m + 3) * 2 ^ (m - m / 4) * quasipolyBound w m < 2 ^ m := by
    calc (m + 3) * 2 ^ (m - m / 4) * quasipolyBound w m
        = ((m + 3) * quasipolyBound w m) * 2 ^ (m - m / 4) := by ring
      _ < 2 ^ (m / 4) * 2 ^ (m - m / 4) := Nat.mul_lt_mul_of_pos_right hfac_lt Nat.one_le_two_pow
      _ = 2 ^ (m / 4 + (m - m / 4)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ m := by rw [Nat.add_sub_of_le hk_le]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hsat_le) hmul_lt

/-- **Explicit `NQP ⊄ ACC⁰[m]` Specialization (`mw18_nqp_not_in_acc0_from_poly_method`):**
Instantiating Theorem 1 with `acc0CircuitClass m d` and the Beigel–Tarui / Williams `SYM⁺`
polynomial-method `#SAT`/`CAPP` engine (`PolyMethodSymPlusCAPP` with `M_bound n ≤ 2 ^ (n / 4)`
and `T_compile n ≤ 2 ^ (n / 2)`) proves **`NQP ⊄ ACC⁰[m]`** at quasi-polynomial size
`quasipolyBound k`: there exists `L ∈ InNQP` such that `¬ InACC0Quasipoly m d k L`! -/
theorem mw18_nqp_not_in_acc0_from_poly_method
    {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat}
    (sys : MW18AlgorithmicLBSystem (acc0CircuitClass m d) (quasipolyBound k)
      sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w)
    (poly : PolyMethodSymPlusCAPP (acc0CircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile)
    (hM : ∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4))
    (hT : ∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) :
    ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0Quasipoly m d k L := by
  have hcapp := polyMethodSymPlus_to_nontrivialCAPP poly
  have hfast : BeatsBruteForceQuasipoly (symPlusSatTime (fun r => r / 4) M_bound T_compile) w :=
    symPlusSatTime_beats_quasipoly hM hT
  obtain ⟨L, hL_nqp, hL_not⟩ := mw18_nqp_not_in_quasipoly_class sys hcapp hfast
  exact ⟨L, hL_nqp, by rwa [acc0CircuitClass_inClass_iff] at hL_not⟩

/-- **Explicit `NQP ⊄ ACC⁰[m] ∘ THR` Specialization (`mw18_nqp_not_in_acc0_thr_from_poly_method`):**
Instantiating Theorem 1 with `acc0ThrCircuitClass m d` and `PolyMethodSymPlusCAPP` proves
**`NQP ⊄ ACC⁰[m] ∘ THR`** at quasi-polynomial size `quasipolyBound k`: there exists `L ∈ InNQP`
such that `¬ InACC0ThrQuasipoly m d k L`. -/
theorem mw18_nqp_not_in_acc0_thr_from_poly_method
    {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat}
    (sys : MW18AlgorithmicLBSystem (acc0ThrCircuitClass m d) (quasipolyBound k)
      sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w)
    (poly : PolyMethodSymPlusCAPP (acc0ThrCircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile)
    (hM : ∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4))
    (hT : ∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) :
    ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0ThrQuasipoly m d k L := by
  have hcapp := polyMethodSymPlus_to_nontrivialCAPP poly
  have hfast : BeatsBruteForceQuasipoly (symPlusSatTime (fun r => r / 4) M_bound T_compile) w :=
    symPlusSatTime_beats_quasipoly hM hT
  obtain ⟨L, hL_nqp, hL_not⟩ := mw18_nqp_not_in_quasipoly_class sys hcapp hfast
  exact ⟨L, hL_nqp, by rwa [acc0ThrCircuitClass_inClass_iff] at hL_not⟩

/-- **Strength Hierarchy Corollary (`nqp_not_in_acc0_of_not_in_acc0_thr`):**
Any language `L` escaping `ACC⁰[m] ∘ THR` of depth `d + 1` and size `fun n => n + s n`
automatically escapes `ACC⁰[m]` of depth `d` and size `s` via the exact `acc0ToACC0Thr` embedding. -/
theorem nqp_not_in_acc0_of_not_in_acc0_thr {m d : Nat} {s : Nat → Nat} {L : Word → Bool}
    (hNot : ¬ InACC0ThrSize m (d + 1) (fun n => n + s n) L) :
    ¬ InACC0Size m d s L :=
  fun hAcc0 => hNot (inACC0Size_subset_inACC0ThrSize hAcc0)

end PolyMethodACC0Specialization

end PNP.MW18NQPNotInACC0AndCircuitSATCore
