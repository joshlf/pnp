/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.NOFThresholdSimulationCore

/-!
# Håstad–Goldmann Small-Depth Threshold Circuit Core

This module builds the circuit models, multiparty communication simulations, arbitrary-real-weight
obstructions, and monotone discriminator lemmas underlying Håstad and Goldmann's study of
small-depth threshold circuits (*Comput. Complexity* 1(2):113–129, 1991, `doi:10.1007/bf01272517`;
preliminary *FOCS 1990*, pp. 610–618).

Building on `PNP.Depth3ThresholdCircuitCore` and `PNP.NOFThresholdSimulationCore` without
duplicating their Babai–Nisan–Szegedy discrepancy bounds or basic `AND`-gate counting protocol,
this module extends the framework in four directions:

1. **Arbitrary small-fan-in bottom gates (`Section 1`):**
   - `SmallGate V`: an arbitrary Boolean gate depending on a finite list `inputs : List V` of
     variables (`ARB_d` when `inputs.length ≤ d`), strictly generalizing `AndGate V`
     (`andGateToSmallGate`).
   - **HG91 Lemma 2 (General Cylinder Elimination & NOF Simulation):** every `SmallGate` of
     fan-in at most `k - 1` over `k` parties misses some party (`smallGate_exists_missed_party`),
     is blind to that party and defines a `j`-cylinder (`smallGate_blindTo_and_cylinder`), so a
     middle symmetric gate over `t < 2^b` arbitrary `ARB_{k-1}` gates has a deterministic
     `k`-party NOF protocol of cost at most `k * b` (`hg91_midGate_nof_protocol`).
   - `HG91Depth3Circuit V` (`THR ∘ SYM ∘ ARB_d`, with `MAJ ∘ SYM ∘ ARB_d` and `MAJ ∘ MAJ ∘ ARB_d`
     specializations) and the resulting `GIP_{n, k}` lower bounds (`hg91_thr_sym_arb_gip_lb`,
     `hg91_maj_sym_arb_gip_lb`).

2. **Unbounded-fan-in `AND` gates as `k`-party cylinder intersections (`Section 2`):**
   - Every `AndGate` of **unbounded** fan-in over `k ≥ 2` parties splits by party into `k`
     univariate factors, each blind to a shifted party `(j + 1) mod k`, and hence is a single
     `k`-party cylinder intersection (`andGate_is_nof_cylinder_intersection`).
   - Direct cylinder-intersection discriminator lemma (`cylInter_threshold_discriminator`) yielding
     unbounded-fan-in `THR_W ∘ AND` lower bounds for `GIP_{n, k}` (`thr_and_unbounded_gip_lb`) and
     the sharp `k = 2` bound `2 ^ n ≤ C.topWeight ^ 2` / `2 ^ (n / 2) ≤ C.topWeight` for `IP_2`
     (`thr_and_unbounded_ip2_lb`, `maj_and_unbounded_ip2_lb`).

3. **Arbitrary-real-weight `THR ∘ ARB_{k-1}` impossibility (`Section 3`):**
   - `RealThrCircuit V`: a single threshold gate `θ ≤ ∑_j w_j · [g_j]` with **arbitrary real
     weights** `w_j : ℝ` and threshold `θ : ℝ` (no weight bound and no integrality assumption).
   - **Alternating `k`-cube vanishing (`blind_cube_alt_sum_zero`):** the alternating sum over any
     `k`-dimensional combinatorial cube vanishes for every real-valued function blind to at least
     one party.
   - **Cube-parity obstruction (`real_thr_blind_not_cube_parity`):** no arbitrary-real-weight
     threshold combination of blind gates — of any size — computes a function that equals parity
     on a `k`-cube. Instantiating an explicit `k`-cube inside `GIP_{n, k}` (`gipParityCube`) proves
     that no arbitrary-real-weight `THR ∘ ARB_{k-1}` circuit computes `GIP_{n, k}` whenever
     `1 ≤ k ≤ n` (`real_thr_arb_small_cannot_compute_gip`), and no arbitrary-real-weight
     `THR ∘ ARB_d` circuit computes `PARITY_n` whenever `d < n` (`real_thr_arb_cannot_compute_parity`).

4. **Monotone threshold circuits and monotone discriminator lemmas (`Section 4`):**
   - Negation-free monotone `AND` gates (`MonoAndGate V`), monotone integer-weighted threshold
     gates (`MonoThrGate`), monotone depth-3 circuits (`MonoDepth3Circuit V`, encompassing
     `MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND`), and arbitrary-real-weight monotone depth-2
     `THR^+ ∘ AND` circuits (`RealMonoThrAndCircuit V`).
   - Both the arbitrary-real-weight monotone discriminator lemma (`real_mono_discriminator_exists`,
     where the weights cancel completely!) and the quantitative integer-weight monotone
     discriminator lemma (`nat_mono_discriminator_advantage`).

## References

- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991, `doi:10.1007/bf01272517` (prelim. *FOCS 1990*).
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán, *Threshold
  circuits of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993.
- Marvin Minsky and Seymour Papert, *Perceptrons*, MIT Press, 1969.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.HG91SmallDepthThresholdCore

open scoped BigOperators
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore

/-! ## Section 1: Arbitrary Small-Fan-In Bottom Gates and `HG91` Depth-3 Circuits -/

/-- An arbitrary Boolean bottom gate over variables `V` reading only the variables listed in
`inputs`. Its fan-in is `inputs.length`. -/
structure SmallGate (V : Type) where
  -- The list of input variables read by this gate.
  inputs : List V
  -- The Boolean function computed by this gate.
  eval : (V → Bool) → Bool
  -- Extensionality: `eval` depends only on the variables in `inputs`.
  dependsOnly : ∀ a b : V → Bool, (∀ v ∈ inputs, a v = b v) → eval a = eval b

/-- Fan-in of an arbitrary bottom gate `SmallGate`. -/
def SmallGate.fanin {V : Type} (g : SmallGate V) : Nat :=
  g.inputs.length

/-- Embed an `AndGate V` of `Depth3ThresholdCircuitCore` as a `SmallGate V` of the same fan-in. -/
def andGateToSmallGate {V : Type} (A : AndGate V) : SmallGate V where
  inputs := A.map Lit.var
  eval := A.eval
  dependsOnly := fun a b h =>
    AndGate.eval_congr A a b fun l hl => h l.var (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Embedding an `AndGate` as a `SmallGate` preserves fan-in. -/
@[simp] theorem andGateToSmallGate_fanin {V : Type} (A : AndGate V) :
    (andGateToSmallGate A).fanin = A.length := by
  simp [andGateToSmallGate, SmallGate.fanin]

/-- A `SmallGate` over `k`-party variables `Fin k × Fin n` misses party `j` if none of its input
variables belongs to party `j`. -/
def SmallGate.MissesParty {k n : Nat} (g : SmallGate (Fin k × Fin n)) (j : Fin k) : Prop :=
  ∀ v ∈ g.inputs, v.1 ≠ j

/-- A `SmallGate` missing party `j` is blind to party `j` on `k`-party NOF inputs. -/
theorem smallGate_blindTo_of_misses {k n : Nat} {g : SmallGate (Fin k × Fin n)} {j : Fin k}
    (hmiss : g.MissesParty j) :
    BlindTo (X := fun _ => Fin n → Bool) j (fun y => g.eval (nofAssign y)) := by
  intro y y' hyy
  apply g.dependsOnly
  intro v hv
  simp [nofAssign, hyy v.1 (hmiss v hv)]

/-- Pigeonhole: every `SmallGate` of fan-in at most `m` over `m + 1` parties misses some party. -/
theorem smallGate_exists_missed_party {m n : Nat} (g : SmallGate (Fin (m + 1) × Fin n))
    (hfan : g.fanin ≤ m) :
    ∃ j : Fin (m + 1), g.MissesParty j := by
  classical
  by_contra hcon
  have hall : ∀ j : Fin (m + 1), j ∈ (g.inputs.map Prod.fst).toFinset := by
    intro j
    by_contra hj
    apply hcon
    refine ⟨j, fun v hv hvj => hj ?_⟩
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨v, hv, hvj⟩
  have huniv : (g.inputs.map Prod.fst).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall hall
  have hcard := List.toFinset_card_le (g.inputs.map Prod.fst)
  rw [huniv, Finset.card_univ, Fintype.card_fin, List.length_map] at hcard
  unfold SmallGate.fanin at hfan
  omega

/-- **HG91 Lemma 2 (Sub-Fan-In Cylinder Elimination):** every arbitrary Boolean gate of fan-in at
most `k - 1` over `k = m + 1` parties is blind to some party `j` and its support is a `j`-cylinder. -/
theorem smallGate_blindTo_and_cylinder {m n : Nat} (g : SmallGate (Fin (m + 1) × Fin n))
    (hfan : g.fanin ≤ m) :
    ∃ j : Fin (m + 1),
      BlindTo (X := fun _ => Fin n → Bool) j (fun y => g.eval (nofAssign y)) ∧
      IsCylinder (m + 1) (fun _ => Fin n → Bool) j (fun y => g.eval (nofAssign y) = true) := by
  obtain ⟨j, hj⟩ := smallGate_exists_missed_party g hfan
  have hb := smallGate_blindTo_of_misses hj
  exact ⟨j, hb, blindTo_isCylinder hb⟩

/-- A middle symmetric gate over arbitrary bottom `SmallGate`s (`SYM ∘ ARB`). -/
structure HG91MidGate (V : Type) where
  -- Number of bottom gates feeding this symmetric gate.
  fanin : Nat
  -- The bottom gates feeding this symmetric gate.
  bottoms : Fin fanin → SmallGate V
  -- Symmetric output rule applied to the number of true bottom gates.
  φ : Nat → Bool

/-- Number of true bottom gates feeding an `HG91MidGate`. -/
def HG91MidGate.count {V : Type} (g : HG91MidGate V) (a : V → Bool) : Nat :=
  (Finset.univ.filter fun i => (g.bottoms i).eval a = true).card

/-- Evaluate an `HG91MidGate`. -/
def HG91MidGate.eval {V : Type} (g : HG91MidGate V) (a : V → Bool) : Bool :=
  g.φ (g.count a)

/-- An `HG91MidGate` is an unweighted majority-type gate if `φ c = decide (t ≤ c)`. -/
def HG91MidGate.IsMaj {V : Type} (g : HG91MidGate V) : Prop :=
  ∃ t : Nat, g.φ = fun c => decide (t ≤ c)

/-- Every bottom gate of `g` has fan-in at most `d`. -/
def HG91MidGate.BottomFaninLe {V : Type} (g : HG91MidGate V) (d : Nat) : Prop :=
  ∀ i : Fin g.fanin, (g.bottoms i).fanin ≤ d

/-- **HG91 Lemma 2 (NOF Simulation of `SYM ∘ ARB_{k-1}`):** a middle symmetric gate over `t < 2^b`
arbitrary bottom gates of fan-in at most `k - 1` has a deterministic `k`-party NOF protocol of
cost at most `k * b`. -/
theorem hg91_midGate_nof_protocol {m n b : Nat} (g : HG91MidGate (Fin (m + 1) × Fin n))
    (hfan : g.BottomFaninLe m) (hb : g.fanin < 2 ^ b) :
    ∃ π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool,
      π.cost ≤ (m + 1) * b ∧ ∀ y, π.eval y = g.eval (nofAssign y) := by
  have hblind : ∀ i : Fin g.fanin,
      ∃ j : Fin (m + 1), BlindTo (X := fun _ => Fin n → Bool) j
        (fun y => (g.bottoms i).eval (nofAssign y)) := fun i =>
    (smallGate_blindTo_and_cylinder (g.bottoms i) (hfan i)).imp fun _ h => h.1
  exact sym_blind_nof_protocol hb (fun i y => (g.bottoms i).eval (nofAssign y)) hblind g.φ

/-- A Håstad–Goldmann depth-3 threshold circuit `THR ∘ SYM ∘ ARB`: `s` middle symmetric gates over
arbitrary bottom `SmallGate`s, combined by an integer-weighted linear threshold gate at the top. -/
structure HG91Depth3Circuit (V : Type) where
  -- Number of middle symmetric gates.
  s : Nat
  -- The middle symmetric gates.
  mid : Fin s → HG91MidGate V
  -- Integer weights of the top linear threshold gate.
  wt : Fin s → Int
  -- Integer threshold of the top gate.
  θ : Int

/-- Integer linear form computed below the top threshold gate of an `HG91Depth3Circuit`. -/
def HG91Depth3Circuit.linForm {V : Type} (C : HG91Depth3Circuit V) (a : V → Bool) : Int :=
  ∑ j, C.wt j * boolInt ((C.mid j).eval a)

/-- Evaluate an `HG91Depth3Circuit`. -/
def HG91Depth3Circuit.eval {V : Type} (C : HG91Depth3Circuit V) (a : V → Bool) : Bool :=
  decide (C.θ ≤ C.linForm a)

/-- Circuit computes Boolean function `f`. -/
def HG91Depth3Circuit.Computes {V : Type} (C : HG91Depth3Circuit V) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, C.eval a = f a

/-- Total size of an `HG91Depth3Circuit`: number of middle gates plus total bottom gates. -/
def HG91Depth3Circuit.size {V : Type} (C : HG91Depth3Circuit V) : Nat :=
  C.s + ∑ j, (C.mid j).fanin

/-- Total top weight `2 ∑ |wt_j| + |1 - 2 θ|` controlling the discriminator lemma. -/
def HG91Depth3Circuit.topWeight {V : Type} (C : HG91Depth3Circuit V) : Nat :=
  2 * ∑ j, (C.wt j).natAbs + (1 - 2 * C.θ).natAbs

/-- Every bottom gate in `C` has fan-in at most `d`. -/
def HG91Depth3Circuit.BottomFaninLe {V : Type} (C : HG91Depth3Circuit V) (d : Nat) : Prop :=
  ∀ j : Fin C.s, (C.mid j).BottomFaninLe d

/-- Unweighted majority-type top gate: every weight equals `1`. -/
def HG91Depth3Circuit.IsMajTop {V : Type} (C : HG91Depth3Circuit V) : Prop :=
  ∀ j : Fin C.s, C.wt j = 1

/-- Standard normalized top-majority condition: `IsMajTop` and nontrivial threshold `0 ≤ θ ≤ s + 1`. -/
def HG91Depth3Circuit.IsNormalizedMajTop {V : Type} (C : HG91Depth3Circuit V) : Prop :=
  C.IsMajTop ∧ 0 ≤ C.θ ∧ C.θ ≤ C.s + 1

/-- `MAJ ∘ MAJ ∘ ARB`: unweighted majority-type gates at the top and in the middle. -/
def HG91Depth3Circuit.IsMajMajArb {V : Type} (C : HG91Depth3Circuit V) : Prop :=
  C.IsMajTop ∧ ∀ j : Fin C.s, (C.mid j).IsMaj

/-- Every middle fan-in is at most `C.size`. -/
theorem HG91Depth3Circuit.fanin_le_size {V : Type} (C : HG91Depth3Circuit V) (j : Fin C.s) :
    (C.mid j).fanin ≤ C.size := by
  unfold HG91Depth3Circuit.size
  have : (C.mid j).fanin ≤ ∑ i, (C.mid i).fanin :=
    Finset.single_le_sum (f := fun i => (C.mid i).fanin) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

/-- The number of middle gates is at most `C.size`. -/
theorem HG91Depth3Circuit.s_le_size {V : Type} (C : HG91Depth3Circuit V) : C.s ≤ C.size := by
  unfold HG91Depth3Circuit.size
  omega

/-- With normalized unweighted majority at the top, `C.topWeight ≤ 4 * C.s + 1`. -/
theorem HG91Depth3Circuit.topWeight_le_of_majTop {V : Type} (C : HG91Depth3Circuit V)
    (hmaj : C.IsNormalizedMajTop) :
    C.topWeight ≤ 4 * C.s + 1 := by
  rcases hmaj with ⟨hw1, hθ0, hθ1⟩
  unfold HG91Depth3Circuit.topWeight
  have h1 : ∀ j, (C.wt j).natAbs = 1 := fun j => by rw [hw1 j]; rfl
  have hw : ∑ j, (C.wt j).natAbs = C.s := by simp [h1]
  rw [hw]
  have : (1 - 2 * C.θ).natAbs ≤ 2 * C.s + 1 := by omega
  omega

/-- Embed a `Depth3Circuit V` (`THR ∘ SYM ∘ AND`) into `HG91Depth3Circuit V` (`THR ∘ SYM ∘ ARB`). -/
def depth3ToHG91 {V : Type} (C : Depth3Circuit V) : HG91Depth3Circuit V where
  s := C.s
  mid := fun j =>
    { fanin := (C.mid j).fanin
      bottoms := fun i => andGateToSmallGate ((C.mid j).ands i)
      φ := (C.mid j).φ }
  wt := C.wt
  θ := C.θ

/-- Embedding `depth3ToHG91` preserves evaluation, size, top weight, and bottom fan-in. -/
theorem depth3ToHG91_spec {V : Type} (C : Depth3Circuit V) :
    (∀ a, (depth3ToHG91 C).eval a = C.eval a) ∧
    (depth3ToHG91 C).size = C.size ∧
    (depth3ToHG91 C).topWeight = C.topWeight ∧
    (∀ d, C.BottomFaninLe d → (depth3ToHG91 C).BottomFaninLe d) ∧
    (C.IsMajTop → (depth3ToHG91 C).IsMajTop) := by
  refine ⟨fun _ => rfl, rfl, rfl, fun d h j i => ?_, fun h => h⟩
  simpa [depth3ToHG91, andGateToSmallGate_fanin] using h j i

/-- **General `THR_W ∘ SYM ∘ ARB_{k-1}` lower bound for `GIP_{n, k}` (`hg91_thr_sym_arb_gip_lb`):**
extends `thr_sym_and_small_gip_lb` from bottom `AND_{k-1}` gates to arbitrary Boolean bottom gates
of fan-in at most `k - 1 = m`. -/
theorem hg91_thr_sym_arb_gip_lb {m n b : Nat} (hm : 1 ≤ m)
    (C : HG91Depth3Circuit (Fin (m + 1) × Fin n))
    (hfan : C.BottomFaninLe m) (hb : ∀ j, (C.mid j).fanin < 2 ^ b)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / 2 ^ m) ≤ (C.topWeight * 2 ^ ((m + 1) * b)) ^ (2 ^ m) := by
  refine thr_sym_blind_gip_lb hm (fun j => (C.mid j).fanin)
    (fun j i y => ((C.mid j).bottoms i).eval (nofAssign y)) ?_ (fun j => (C.mid j).φ)
    C.wt C.θ hb ?_
  · intro j i
    exact (smallGate_blindTo_and_cylinder ((C.mid j).bottoms i) (hfan j i)).imp fun _ h => h.1
  · intro y
    rw [← hC y]
    rfl

/-- **`MAJ ∘ SYM ∘ ARB_{k-1}` log-size lower bound for `GIP_{n, k}` (`hg91_maj_sym_arb_gip_lb`):**
every depth-3 circuit with normalized unweighted majority top, arbitrary symmetric middle gates,
and arbitrary bottom gates of fan-in at most `k - 1 = m` computing `GIP_{n, m+1}` satisfies
`n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2)`. -/
theorem hg91_maj_sym_arb_gip_lb {m n : Nat} (hm : 1 ≤ m)
    (C : HG91Depth3Circuit (Fin (m + 1) × Fin n))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2) := by
  set b := Nat.log 2 C.size + 1
  have hS : C.size < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
  have hb : ∀ j, (C.mid j).fanin < 2 ^ b := fun j => lt_of_le_of_lt (C.fanin_le_size j) hS
  have h := hg91_thr_sym_arb_gip_lb hm C hfan hb hC
  have hW : C.topWeight ≤ 2 ^ (b + 2) := by
    have h1 := C.topWeight_le_of_majTop hmaj
    have h2 := C.s_le_size
    rw [Nat.pow_add]
    omega
  have h3 := exponent_le_of_two_pow_le hW h
  have h4 : b + 2 + (m + 1) * b = (m + 2) * b + 2 := by ring
  rw [h4] at h3
  exact h3

/-! ## Section 2: Unbounded-Fan-In `AND` Gates as Cylinder Intersections and `THR_W ∘ AND` Bounds -/

/-- A depth-2 integer-weighted threshold circuit `THR ∘ AND` with **unbounded** bottom `AND`
fan-in. -/
structure Depth2ThrAndCircuit (V : Type) where
  -- Number of bottom `AND` gates.
  s : Nat
  -- Bottom `AND` gates of arbitrary fan-in.
  ands : Fin s → AndGate V
  -- Integer weights of the top threshold gate.
  wt : Fin s → Int
  -- Integer threshold of the top gate.
  θ : Int

/-- Evaluate a `Depth2ThrAndCircuit`. -/
def Depth2ThrAndCircuit.eval {V : Type} (C : Depth2ThrAndCircuit V) (a : V → Bool) : Bool :=
  decide (C.θ ≤ ∑ j, C.wt j * boolInt ((C.ands j).eval a))

/-- Total top weight `2 ∑ |wt_j| + |1 - 2 θ|` of a `Depth2ThrAndCircuit`. -/
def Depth2ThrAndCircuit.topWeight {V : Type} (C : Depth2ThrAndCircuit V) : Nat :=
  2 * ∑ j, (C.wt j).natAbs + (1 - 2 * C.θ).natAbs

/-- Unweighted normalized majority top gate (`wt = 1`, `0 ≤ θ ≤ s + 1`). -/
def Depth2ThrAndCircuit.IsNormalizedMajTop {V : Type} (C : Depth2ThrAndCircuit V) : Prop :=
  (∀ j, C.wt j = 1) ∧ 0 ≤ C.θ ∧ C.θ ≤ C.s + 1

/-- Normalized `MAJ ∘ AND` has `topWeight ≤ 4 * s + 1`. -/
theorem Depth2ThrAndCircuit.topWeight_le_of_majTop {V : Type} (C : Depth2ThrAndCircuit V)
    (hmaj : C.IsNormalizedMajTop) :
    C.topWeight ≤ 4 * C.s + 1 := by
  rcases hmaj with ⟨hw1, hθ0, hθ1⟩
  unfold Depth2ThrAndCircuit.topWeight
  have h1 : ∀ j, (C.wt j).natAbs = 1 := fun j => by rw [hw1 j]; rfl
  have hw : ∑ j, (C.wt j).natAbs = C.s := by simp [h1]
  rw [hw]
  have : (1 - 2 * C.θ).natAbs ≤ 2 * C.s + 1 := by omega
  omega

/-- Cyclic predecessor party index in `Fin (m + 1)`: distinct from `p` whenever `1 ≤ m`. -/
def prevParty {m : Nat} (p : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(p.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- For `1 ≤ m`, `prevParty p ≠ p`. -/
theorem prevParty_ne {m : Nat} (hm : 1 ≤ m) (p : Fin (m + 1)) : prevParty p ≠ p := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [prevParty] at hval
  by_cases h0 : p.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hlt : p.val + m < 2 * (m + 1) := by omega
    have hge : m + 1 ≤ p.val + m := by omega
    have hmod : (p.val + m) % (m + 1) = p.val + m - (m + 1) := by
      have h1 : p.val + m = (p.val + m - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hval
    omega

/-- `prevParty` is surjective onto `Fin (m + 1)` (the cyclic successor `(q + 1) % (m + 1)` maps
back to `q`). -/
theorem prevParty_surjective {m : Nat} (q : Fin (m + 1)) :
    ∃ p : Fin (m + 1), prevParty p = q := by
  refine ⟨⟨(q.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
  apply Fin.ext
  dsimp only [prevParty]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : q.val + 1 + m = q.val + (m + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]

/-- **Unbounded-fan-in `AND` gates are `k`-party cylinder intersections
(`andGate_is_nof_cylinder_intersection`):** for every `k = m + 1 ≥ 2` and any `AndGate` of
arbitrary fan-in over `Fin (m + 1) × Fin n`, there exists a `k`-party `CylPred` evaluating
identically to `A`. Party `p` evaluates all literals of `A` belonging to party `prevParty p ≠ p`. -/
theorem andGate_is_nof_cylinder_intersection {m n : Nat} (hm : 1 ≤ m)
    (A : AndGate (Fin (m + 1) × Fin n)) :
    ∃ C : CylPred (m + 1) (fun _ => Fin n → Bool),
      ∀ y : NOFDomain (m + 1) (fun _ => Fin n → Bool),
        cylInterEval C y = A.eval (nofAssign y) := by
  let C : CylPred (m + 1) (fun _ => Fin n → Bool) := fun p v =>
    (A.filter fun l => decide (l.var.1 = prevParty p)).all fun l =>
      v (prevParty p) (prevParty_ne hm p) l.var.2 == l.pol
  refine ⟨C, fun y => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [cylInterEval_eq_true_iff, AndGate.eval_eq_true_iff]
  constructor
  · intro h l hl
    obtain ⟨p, hp⟩ := prevParty_surjective l.var.1
    have hp' := h p
    simp only [C, List.all_eq_true, List.mem_filter, decide_eq_true_eq, beq_iff_eq, nofViewOf] at hp'
    have hres := hp' l ⟨hl, hp.symm⟩
    simp only [nofAssign]
    rw [hp] at hres
    exact hres
  · intro h p
    simp only [C, List.all_eq_true, List.mem_filter, decide_eq_true_eq, beq_iff_eq, nofViewOf]
    intro l ⟨hl, hlv⟩
    have := h l hl
    simp only [nofAssign] at this
    rw [← hlv]
    exact this

/-- **Direct cylinder-intersection discriminator lemma (`cylInter_threshold_discriminator`):**
if `f = [θ ≤ ∑_j wt_j · [C_j]]` where each `C_j` is a `k`-party cylinder intersection and
`HasCylDiscBound f D`, then `|Ω| ≤ (2 ∑_j |wt_j| + |1 - 2 θ|) · D` (zero communication overhead). -/
theorem cylInter_threshold_discriminator {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} {D : Nat} (hdisc : HasCylDiscBound f D) {s : Nat}
    (C : Fin s → CylPred k X) (wt : Fin s → Int) (θ : Int)
    (hf : ∀ x, f x = decide (θ ≤ ∑ j, wt j * boolInt (cylInterEval (C j) x))) :
    Fintype.card (NOFDomain k X) ≤ (2 * ∑ j, (wt j).natAbs + (1 - 2 * θ).natAbs) * D := by
  have hid : ∀ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (cylInterEval (C j) x) - θ) + 1) =
      (-2) * ∑ j, wt j * (sgn (f x) * boolInt (cylInterEval (C j) x)) -
        (1 - 2 * θ) * sgn (f x) := by
    intro x
    set S : Int := ∑ j, wt j * boolInt (cylInterEval (C j) x)
    have hS : (-2) * ∑ j, wt j * (sgn (f x) * boolInt (cylInterEval (C j) x)) =
        (-2) * sgn (f x) * S := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hS]
    ring
  have hsum : ∑ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (cylInterEval (C j) x) - θ) + 1) =
      (-2) * ∑ j, wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x)) -
        (1 - 2 * θ) * ∑ x, sgn (f x) := by
    rw [Finset.sum_congr rfl fun x _ => hid x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_comm, ← Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  have hlow : (Fintype.card (NOFDomain k X) : Int) ≤
      ∑ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (cylInterEval (C j) x) - θ) + 1) := by
    have : (Fintype.card (NOFDomain k X) : Int) = ∑ _x : NOFDomain k X, (1 : Int) := by simp
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := one_le_neg_sgn_mul θ (∑ j, wt j * boolInt (cylInterEval (C j) x))
    rw [← hf x] at h1
    exact h1
  rw [hsum] at hlow
  have hTle : |∑ x, sgn (f x)| ≤ (D : Int) := by
    have h := sum_sgn_natAbs_le hdisc
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hCj : ∀ j, |∑ x, sgn (f x) * boolInt (cylInterEval (C j) x)| ≤ (D : Int) := by
    intro j
    have heq : (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x)) = cylCorr f (C j) := by
      unfold cylCorr
      refine Finset.sum_congr rfl fun x _ => ?_
      cases cylInterEval (C j) x <;> simp [boolInt]
    rw [heq]
    have h := hdisc (C j)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hterm1 : |(-2) * ∑ j, wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x))| ≤
      2 * (∑ j, |wt j|) * (D : Int) := by
    rw [abs_mul]
    have h2 : |(-2 : Int)| = 2 := by decide
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by decide)
    calc |∑ j, wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x))|
        ≤ ∑ j, |wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |wt j| * (D : Int) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hCj j) (abs_nonneg _)
      _ = (∑ j, |wt j|) * (D : Int) := (Finset.sum_mul _ _ _).symm
  have hterm2 : |(1 - 2 * θ) * ∑ x, sgn (f x)| ≤ |1 - 2 * θ| * (D : Int) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTle (abs_nonneg _)
  have hcomb : (Fintype.card (NOFDomain k X) : Int) ≤
      (2 * ∑ j, |wt j| + |1 - 2 * θ|) * (D : Int) := by
    have hsub := abs_sub_le_abs_add_abs
      ((-2) * ∑ j, wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x)))
      ((1 - 2 * θ) * ∑ x, sgn (f x))
    have hle := le_abs_self
      ((-2) * ∑ j, wt j * (∑ x, sgn (f x) * boolInt (cylInterEval (C j) x)) -
        (1 - 2 * θ) * ∑ x, sgn (f x))
    linarith
  have hcast : (((2 * ∑ j, (wt j).natAbs + (1 - 2 * θ).natAbs) * D : Nat) : Int) =
      (2 * ∑ j, |wt j| + |1 - 2 * θ|) * (D : Int) := by
    push_cast [Int.natCast_natAbs]
    ring
  rw [← hcast] at hcomb
  exact_mod_cast hcomb

/-- **Unbounded-fan-in `THR_W ∘ AND` lower bound for `GIP_{n, k}` (`thr_and_unbounded_gip_lb`):**
every depth-2 `THR_W ∘ AND` circuit of arbitrary bottom `AND` fan-in computing `GIP_{n, m+1}`
(`m ≥ 1`) satisfies `2 ^ (n / 2 ^ m) ≤ C.topWeight ^ (2 ^ m)`. -/
theorem thr_and_unbounded_gip_lb {m n : Nat} (hm : 1 ≤ m)
    (C : Depth2ThrAndCircuit (Fin (m + 1) × Fin n))
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / 2 ^ m) ≤ C.topWeight ^ (2 ^ m) := by
  classical
  choose cyl hcyl using fun j => andGate_is_nof_cylinder_intersection hm (C.ands j)
  have hdisc := cylInter_threshold_discriminator
    (hasCylDiscBound_discOf (gip (m + 1) n)) cyl C.wt C.θ (fun y => by
      rw [← hC y]
      unfold Depth2ThrAndCircuit.eval
      apply congrArg (fun z : Int => decide (C.θ ≤ z))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcyl j])
  have hcard : Fintype.card (NOFDomain (m + 1) (fun _ => Fin n → Bool)) =
      2 ^ ((m + 1) * n) := by
    simp [NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
  rw [hcard] at hdisc
  exact two_pow_div_le_of_pow_ineq hm (pow_ineq_of_corr hdisc (discOf_gip_bound m n))

/-- **Sharp `k = 2` (`IP_2`) unbounded-fan-in `THR_W ∘ AND` bound (`thr_and_unbounded_ip2_lb`):**
every depth-2 `THR_W ∘ AND` circuit of unbounded bottom `AND` fan-in computing `IP_2 = GIP_{n, 2}`
satisfies `2 ^ n ≤ C.topWeight ^ 2` and `2 ^ (n / 2) ≤ C.topWeight`. -/
theorem thr_and_unbounded_ip2_lb {n : Nat}
    (C : Depth2ThrAndCircuit (Fin 2 × Fin n))
    (hC : ∀ y, C.eval (nofAssign y) = gip 2 n y) :
    2 ^ n ≤ C.topWeight ^ 2 ∧ 2 ^ (n / 2) ≤ C.topWeight := by
  classical
  choose cyl hcyl using fun j => andGate_is_nof_cylinder_intersection (m := 1) (le_refl 1) (C.ands j)
  have hdisc := cylInter_threshold_discriminator
    (hasCylDiscBound_discOf (gip 2 n)) cyl C.wt C.θ (fun y => by
      rw [← hC y]
      unfold Depth2ThrAndCircuit.eval
      apply congrArg (fun z : Int => decide (C.θ ≤ z))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcyl j])
  have hcard : Fintype.card (NOFDomain 2 (fun _ => Fin n → Bool)) = 2 ^ (2 * n) := by
    simp [NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
  rw [hcard] at hdisc
  have hpow := pow_ineq_of_corr hdisc (discOf_gip_bound 1 n)
  have hsq : 2 ^ n ≤ C.topWeight ^ 2 := by
    unfold Depth2ThrAndCircuit.topWeight
    simpa using hpow
  refine ⟨hsq, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (C.topWeight + 1) ^ 2 ≤ (2 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left hlt 2
  have h2 : (2 ^ (n / 2)) ^ 2 ≤ 2 ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n 2)
  have h3 : C.topWeight ^ 2 < (C.topWeight + 1) ^ 2 := by nlinarith
  omega

/-- **Unbounded-fan-in `MAJ ∘ AND` exponential lower bound for `IP_2` (`maj_and_unbounded_ip2_lb`):**
every normalized `MAJ ∘ AND` circuit computing `GIP_{n, 2}` has `2 ^ (n / 2) ≤ 4 * C.s + 1`. -/
theorem maj_and_unbounded_ip2_lb {n : Nat}
    (C : Depth2ThrAndCircuit (Fin 2 × Fin n))
    (hmaj : C.IsNormalizedMajTop)
    (hC : ∀ y, C.eval (nofAssign y) = gip 2 n y) :
    2 ^ (n / 2) ≤ 4 * C.s + 1 :=
  (thr_and_unbounded_ip2_lb C hC).2.trans (C.topWeight_le_of_majTop hmaj)

/-! ## Section 3: Arbitrary-Real-Weight `THR ∘ ARB_{k-1}` and Cube-Parity Impossibility -/

/-- `0/1` real encoding of a Boolean. -/
def boolReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- An arbitrary-real-weight linear threshold circuit `THR` over `s` Boolean subgates (no weight
bound and no integrality restriction). -/
structure RealThrCircuit (V : Type) where
  -- Number of bottom gates.
  s : Nat
  -- Bottom gates.
  gates : Fin s → (V → Bool) → Bool
  -- Arbitrary real weights.
  wt : Fin s → ℝ
  -- Arbitrary real threshold.
  θ : ℝ

/-- The real-valued linear form `∑_j w_j · [g_j(a)] - θ`. -/
def RealThrCircuit.margin {V : Type} (C : RealThrCircuit V) (a : V → Bool) : ℝ :=
  (∑ j, C.wt j * boolReal (C.gates j a)) - C.θ

/-- Semantic predicate: `C` computes `f` if `f a = true ↔ 0 ≤ C.margin a`. -/
def RealThrCircuit.Computes {V : Type} (C : RealThrCircuit V) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, f a = true ↔ 0 ≤ C.margin a

/-- An arbitrary-real-weight `THR ∘ ARB_d` circuit: every bottom gate is a `SmallGate` of fan-in
at most `d`. -/
structure RealThrSmallCircuit (V : Type) (d : Nat) where
  -- Number of bottom gates.
  s : Nat
  -- Bottom `SmallGate`s.
  gates : Fin s → SmallGate V
  -- Fan-in bound `≤ d` on every bottom gate.
  faninLe : ∀ j, (gates j).fanin ≤ d
  -- Arbitrary real weights.
  wt : Fin s → ℝ
  -- Arbitrary real threshold.
  θ : ℝ

/-- Forget the fan-in structure of a `RealThrSmallCircuit` to obtain a `RealThrCircuit`. -/
def RealThrSmallCircuit.toRealThr {V : Type} {d : Nat} (C : RealThrSmallCircuit V d) :
    RealThrCircuit V where
  s := C.s
  gates := fun j => (C.gates j).eval
  wt := C.wt
  θ := C.θ

/-- Alternating sign `(-1)^{|ε|}` on the `k`-dimensional Boolean cube `Fin k → Bool`. -/
def cubeSign {k : Nat} (ε : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, if ε j then (-1 : ℝ) else 1

/-- Boolean parity on the `k`-dimensional cube `Fin k → Bool`. -/
def cubeParity {k : Nat} (ε : Fin k → Bool) : Bool :=
  xorFinset Finset.univ ε

/-- `cubeSign` matches the integer sign of `cubeParity`: `+1` for even weight, `-1` for odd. -/
theorem cubeSign_eq_ite_cubeParity {k : Nat} (ε : Fin k → Bool) :
    cubeSign ε = if cubeParity ε then (-1 : ℝ) else 1 := by
  unfold cubeSign cubeParity
  have hsgn : (sgn (xorFinset Finset.univ ε) : ℝ) =
      ∏ j : Fin k, if ε j then (-1 : ℝ) else 1 := by
    rw [sgn_xorFinset]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    cases ε j <;> simp [sgn]
  rw [← hsgn]
  cases xorFinset Finset.univ ε <;> simp [sgn]

/-- Flipping coordinate `p` negates `cubeSign`. -/
theorem cubeSign_update_not {k : Nat} (ε : Fin k → Bool) (p : Fin k) :
    cubeSign (Function.update ε p (!ε p)) = -cubeSign ε := by
  unfold cubeSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hrest :
      ∏ j ∈ Finset.univ.erase p, (if Function.update ε p (!ε p) j then (-1 : ℝ) else 1) =
        ∏ j ∈ Finset.univ.erase p, (if ε j then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  cases ε p <;> simp

/-- The alternating sum over a `k`-dimensional cube vanishes for any real function invariant under
flipping coordinate `p`. -/
theorem cube_alt_sum_zero_of_indep {k : Nat} (p : Fin k) (h : (Fin k → Bool) → ℝ)
    (hind : ∀ ε, h (Function.update ε p (!ε p)) = h ε) :
    ∑ ε : Fin k → Bool, cubeSign ε * h ε = 0 := by
  let flip : (Fin k → Bool) → (Fin k → Bool) := fun ε => Function.update ε p (!ε p)
  have hinv : Function.Involutive flip := by
    intro ε
    funext j
    by_cases hj : j = p
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hsum : ∑ ε : Fin k → Bool, cubeSign (flip ε) * h (flip ε) =
      ∑ ε : Fin k → Bool, cubeSign ε * h ε :=
    Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl
  have hneg : ∑ ε : Fin k → Bool, cubeSign (flip ε) * h (flip ε) =
      -(∑ ε : Fin k → Bool, cubeSign ε * h ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [cubeSign_update_not, hind ε]
    ring
  linarith

/-- Embed a `k`-cube into `NOFDomain k X` from two endpoint tuples `u, v`. -/
def nofCube {k : Nat} {X : Fin k → Type} (u v : NOFDomain k X) (ε : Fin k → Bool) :
    NOFDomain k X :=
  fun j => if ε j then v j else u j

/-- **Alternating cube sum vanishes for every blind function (`blind_cube_alt_sum_zero`):**
if `h : NOFDomain k X → ℝ` is blind to party `p`, its alternating sum over any `k`-cube is `0`. -/
theorem blind_cube_alt_sum_zero {k : Nat} {X : Fin k → Type} (p : Fin k) (u v : NOFDomain k X)
    (h : NOFDomain k X → ℝ)
    (hblind : ∀ x x' : NOFDomain k X, (∀ i, i ≠ p → x i = x' i) → h x = h x') :
    ∑ ε : Fin k → Bool, cubeSign ε * h (nofCube u v ε) = 0 := by
  apply cube_alt_sum_zero_of_indep p
  intro ε
  apply hblind
  intro i hi
  simp [nofCube, hi]

/-- **Cube-parity impossibility for arbitrary-real-weight `THR ∘ (blind gates)`
(`real_thr_blind_not_cube_parity`):** for `k ≥ 1`, if a function `f` agrees with `cubeParity` on a
`k`-cube `nofCube u v`, then no arbitrary-real-weight `RealThrCircuit` whose gates are each blind
to some party computes `f` — regardless of circuit size or weight magnitude. -/
theorem real_thr_blind_not_cube_parity {k : Nat} {X : Fin k → Type} (hk : 1 ≤ k)
    (u v : NOFDomain k X) (f : NOFDomain k X → Bool)
    (hpar : ∀ ε : Fin k → Bool, f (nofCube u v ε) = cubeParity ε)
    (evalC : NOFDomain k X → ℝ)
    (hsum0 : ∑ ε : Fin k → Bool, cubeSign ε * evalC (nofCube u v ε) = 0)
    (hsign : ∀ x, f x = true ↔ 0 ≤ evalC x) : False := by
  have hle : ∀ ε : Fin k → Bool, cubeSign ε * evalC (nofCube u v ε) ≤ 0 := by
    intro ε
    rw [cubeSign_eq_ite_cubeParity]
    cases hp : cubeParity ε with
    | true =>
        simp only [ite_true]
        have hf : f (nofCube u v ε) = true := by rw [hpar ε, hp]
        have hpos : 0 ≤ evalC (nofCube u v ε) := (hsign _).mp hf
        linarith
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hf : f (nofCube u v ε) ≠ true := by rw [hpar ε, hp]; decide
        have hneg : evalC (nofCube u v ε) < 0 := lt_of_not_ge (fun h => hf ((hsign _).mpr h))
        linarith
  have h0_par : cubeParity (fun _ : Fin k => false) = false := by
    unfold cubeParity xorFinset
    simp [sgn]
  have h0_lt : cubeSign (fun _ : Fin k => false) * evalC (nofCube u v (fun _ => false)) < 0 := by
    rw [cubeSign_eq_ite_cubeParity, h0_par]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    have hf : f (nofCube u v (fun _ => false)) ≠ true := by
      rw [hpar, h0_par]; decide
    exact lt_of_not_ge fun h => hf ((hsign _).mpr h)
  have hstrict : ∑ ε : Fin k → Bool, cubeSign ε * evalC (nofCube u v ε) < 0 := by
    have hlt := Finset.sum_lt_sum (fun ε _ => hle ε)
      ⟨fun _ => false, Finset.mem_univ _, h0_lt⟩
    simpa using hlt
  have _ := hk
  linarith

/-- Endpoints `(u, v)` of the `k`-cube inside `Fin k → Fin n → Bool` (`k ≤ n`) on which `GIP_{n, k}`
evaluates to `cubeParity`: coordinate `r < k` is `0` for party `r` in `u`, `1` for party `r` in
`v`, and `1` for all other parties; coordinates `r ≥ k` are `0`. -/
def gipCubeU (k n : Nat) : NOFDomain k (fun _ => Fin n → Bool) :=
  fun j r => decide (r.val < k ∧ r.val ≠ j.val)

/-- Upper endpoint tuple `v` of the `GIP_{n, k}` parity cube. -/
def gipCubeV (k n : Nat) : NOFDomain k (fun _ => Fin n → Bool) :=
  fun _ r => decide (r.val < k)

/-- On `nofCube (gipCubeU k n) (gipCubeV k n)`, `GIP_{n, k}` equals `cubeParity` whenever
`1 ≤ k ≤ n`. -/
theorem gip_on_parityCube {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) (ε : Fin k → Bool) :
    gip k n (nofCube (gipCubeU k n) (gipCubeV k n) ε) = cubeParity ε := by
  have hcoord : ∀ r : Fin n,
      ((List.finRange k).all fun j => nofCube (gipCubeU k n) (gipCubeV k n) ε j r) =
        if hr : r.val < k then ε ⟨r.val, hr⟩ else false := by
    intro r
    by_cases hr : r.val < k
    · simp only [hr, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, forall_const, nofCube]
      constructor
      · intro h
        have h1 := h ⟨r.val, hr⟩
        cases hε : ε ⟨r.val, hr⟩
        · rw [hε] at h1
          simp [gipCubeU] at h1
        · rfl
      · intro h j
        by_cases hj : r.val = j.val
        · have hj' : j = ⟨r.val, hr⟩ := Fin.ext hj.symm
          rw [hj', h]
          simp [gipCubeV, hr]
        · cases ε j <;> simp [gipCubeU, gipCubeV, hr, hj]
    · simp only [hr, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, forall_const, nofCube, Bool.false_eq_true,
        iff_false]
      push Not
      refine ⟨⟨0, hk⟩, ?_⟩
      cases ε ⟨0, hk⟩ <;> simp [gipCubeU, gipCubeV, hr]
  unfold gip cubeParity xorFinset
  apply congrArg (fun z : Int => decide (z = -1))
  rw [Finset.prod_congr rfl fun r _ => congrArg sgn (hcoord r)]
  let e : Fin k ↪ Fin n := Fin.castLEEmb hkn
  have hsplit : ∏ r : Fin n, sgn (if hr : r.val < k then ε ⟨r.val, hr⟩ else false) =
      ∏ r ∈ Finset.univ.map e, sgn (if hr : r.val < k then ε ⟨r.val, hr⟩ else false) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro r _ hrnot
    have hge : ¬ r.val < k := by
      intro hlt
      apply hrnot
      exact Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hge, sgn]
  rw [hsplit, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  change sgn (if hr : j.val < k then ε ⟨j.val, hr⟩ else false) = sgn (ε j)
  simp [j.isLt]

/-- **Unconditional impossibility of arbitrary-real-weight `THR ∘ ARB_{k-1}` for `GIP_{n, k}`
(`real_thr_arb_small_cannot_compute_gip`):** for every `k = m + 1 ≥ 1` and `k ≤ n`, **no**
arbitrary-real-weight threshold gate over bottom gates of fan-in at most `k - 1` (of any size and
arbitrary real weights) computes `GIP_{n, k}`. -/
theorem real_thr_arb_small_cannot_compute_gip {m n : Nat} (hkn : m + 1 ≤ n)
    (C : RealThrSmallCircuit (Fin (m + 1) × Fin n) m)
    (hC : C.toRealThr.Computes (fun a => gip (m + 1) n (fun j r => a (j, r)))) : False := by
  have hsum0 : ∑ ε : Fin (m + 1) → Bool,
      cubeSign ε * C.toRealThr.margin (nofAssign (nofCube (gipCubeU (m + 1) n)
        (gipCubeV (m + 1) n) ε)) = 0 := by
    unfold RealThrCircuit.margin RealThrSmallCircuit.toRealThr
    dsimp only
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterms : ∀ j : Fin C.s,
        ∑ ε : Fin (m + 1) → Bool, cubeSign ε *
          (C.wt j * boolReal ((C.gates j).eval (nofAssign (nofCube (gipCubeU (m + 1) n)
            (gipCubeV (m + 1) n) ε)))) = 0 := by
      intro j
      obtain ⟨p, hp, _⟩ := smallGate_blindTo_and_cylinder (C.gates j) (C.faninLe j)
      have hpull : ∑ ε : Fin (m + 1) → Bool, cubeSign ε *
            (C.wt j * boolReal ((C.gates j).eval (nofAssign (nofCube (gipCubeU (m + 1) n)
              (gipCubeV (m + 1) n) ε)))) =
          C.wt j * ∑ ε : Fin (m + 1) → Bool, cubeSign ε *
            boolReal ((C.gates j).eval (nofAssign (nofCube (gipCubeU (m + 1) n)
              (gipCubeV (m + 1) n) ε))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
      rw [hpull]
      have hz := blind_cube_alt_sum_zero p (gipCubeU (m + 1) n) (gipCubeV (m + 1) n)
        (fun y => boolReal ((C.gates j).eval (nofAssign y)))
        (fun x x' hxx => congrArg boolReal (hp x x' hxx))
      rw [hz, mul_zero]
    have hconst : ∑ ε : Fin (m + 1) → Bool, cubeSign ε * C.θ = 0 :=
      cube_alt_sum_zero_of_indep ⟨0, Nat.succ_pos m⟩ (fun _ => C.θ) (fun _ => rfl)
    simp only [hterms, hconst, Finset.sum_const_zero, sub_self]
  exact real_thr_blind_not_cube_parity (Nat.succ_pos m) (gipCubeU (m + 1) n) (gipCubeV (m + 1) n)
    (gip (m + 1) n) (gip_on_parityCube (Nat.succ_pos m) hkn)
    (fun y => C.toRealThr.margin (nofAssign y))
    hsum0
    (fun y => hC (nofAssign y))

/-- **Minsky–Papert / HG91 degree obstruction (`real_thr_arb_cannot_compute_parity`):** for every
`d < n`, no arbitrary-real-weight `THR ∘ ARB_d` circuit of any size computes `PARITY_n`. -/
theorem real_thr_arb_cannot_compute_parity {d n : Nat} (hdn : d < n)
    (C : RealThrSmallCircuit (Fin n) d)
    (hC : C.toRealThr.Computes (fun a => xorFinset Finset.univ a)) : False := by
  let embed : (Fin (d + 1) → Bool) → (Fin n → Bool) := fun ε i =>
    if hi : i.val < d + 1 then ε ⟨i.val, hi⟩ else false
  have hpar : ∀ ε : Fin (d + 1) → Bool, xorFinset Finset.univ (embed ε) = cubeParity ε := by
    intro ε
    unfold cubeParity xorFinset
    apply congrArg (fun z : Int => decide (z = -1))
    let e : Fin (d + 1) ↪ Fin n := Fin.castLEEmb hdn
    have hsplit : ∏ i : Fin n, sgn (embed ε i) = ∏ i ∈ Finset.univ.map e, sgn (embed ε i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hinot
      have hge : ¬ i.val < d + 1 := by
        intro hlt
        exact hinot (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [embed]
      simp only [hge, ↓reduceDIte]
      rfl
    rw [hsplit, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    change sgn (if hi : j.val < d + 1 then ε ⟨j.val, hi⟩ else false) = sgn (ε j)
    simp [j.isLt]
  have hsum0 : ∑ ε : Fin (d + 1) → Bool, cubeSign ε * C.toRealThr.margin (embed ε) = 0 := by
    unfold RealThrCircuit.margin RealThrSmallCircuit.toRealThr
    dsimp only
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterms : ∀ j : Fin C.s,
        ∑ ε : Fin (d + 1) → Bool, cubeSign ε * (C.wt j * boolReal ((C.gates j).eval (embed ε))) =
          0 := by
      intro j
      have hex : ∃ p : Fin (d + 1), ∀ v ∈ (C.gates j).inputs, v.val ≠ p.val := by
        classical
        by_contra hcon
        have hall : ∀ p : Fin (d + 1), p.val ∈ ((C.gates j).inputs.map Fin.val).toFinset := by
          intro p
          by_contra hp
          apply hcon
          refine ⟨p, fun v hv hvp => hp ?_⟩
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨v, hv, hvp⟩
        have hsub : (Finset.univ.image (Fin.val : Fin (d + 1) → Nat)) ⊆
            ((C.gates j).inputs.map Fin.val).toFinset := by
          intro x hx
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
          exact hall p
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ,
          Fintype.card_fin] at hcard
        have hle := List.toFinset_card_le ((C.gates j).inputs.map Fin.val)
        rw [List.length_map] at hle
        have hfan := C.faninLe j
        unfold SmallGate.fanin at hfan
        omega
      obtain ⟨p, hp⟩ := hex
      have hpull : ∑ ε : Fin (d + 1) → Bool,
            cubeSign ε * (C.wt j * boolReal ((C.gates j).eval (embed ε))) =
          C.wt j * ∑ ε : Fin (d + 1) → Bool,
            cubeSign ε * boolReal ((C.gates j).eval (embed ε)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
      rw [hpull]
      have hz : ∑ ε : Fin (d + 1) → Bool,
          cubeSign ε * boolReal ((C.gates j).eval (embed ε)) = 0 := by
        apply cube_alt_sum_zero_of_indep p
        intro ε
        congr 1
        apply (C.gates j).dependsOnly
        intro v hv
        dsimp only [embed]
        by_cases hvlt : v.val < d + 1
        · simp only [hvlt, ↓reduceDIte]
          have hne : (⟨v.val, hvlt⟩ : Fin (d + 1)) ≠ p := fun h => hp v hv (congrArg Fin.val h)
          exact Function.update_of_ne hne _ _
        · simp only [hvlt, ↓reduceDIte]
      rw [hz, mul_zero]
    have hconst : ∑ ε : Fin (d + 1) → Bool, cubeSign ε * C.θ = 0 :=
      cube_alt_sum_zero_of_indep ⟨0, Nat.succ_pos d⟩ (fun _ => C.θ) (fun _ => rfl)
    simp only [hterms, hconst, Finset.sum_const_zero, sub_self]
  exact real_thr_blind_not_cube_parity (Nat.succ_pos d)
    (fun _ => false) (fun _ => true)
    (fun ε => xorFinset Finset.univ (embed ε))
    (fun ε => by
      have : nofCube (fun _ : Fin (d + 1) => false) (fun _ => true) ε = ε := by
        funext j; simp [nofCube]
      rw [this, hpar])
    (fun ε => C.toRealThr.margin (embed ε))
    (by
      have hcube : ∀ ε : Fin (d + 1) → Bool,
          nofCube (fun _ : Fin (d + 1) => false) (fun _ => true) ε = ε := fun ε => by
        funext j; simp [nofCube]
      simpa [hcube] using hsum0)
    (fun ε => hC (embed ε))

/-! ## Section 4: Monotone Small-Depth Threshold Circuits and Monotone Discriminator Lemmas -/

/-- A negation-free monotone `AND` gate over variables `V`: conjunction of positive variables. -/
abbrev MonoAndGate (V : Type) := List V

/-- Evaluate a monotone `AND` gate: true iff every listed variable is true. -/
def MonoAndGate.eval {V : Type} (A : MonoAndGate V) (a : V → Bool) : Bool :=
  A.all a

/-- Monotone `AND` evaluation characterization. -/
theorem MonoAndGate.eval_eq_true_iff {V : Type} (A : MonoAndGate V) (a : V → Bool) :
    A.eval a = true ↔ ∀ v ∈ A, a v = true := by
  simp [MonoAndGate.eval, List.all_eq_true]

/-- A negation-free monotone integer-weighted middle threshold gate (`MAJ^+` / `THR^+` over
monotone `AND` gates). Setting all weights to `1` and `θ = 1` recovers a monotone `OR` gate. -/
structure MonoMidGate (V : Type) where
  -- Number of bottom monotone `AND` gates.
  fanin : Nat
  -- Bottom monotone `AND` gates.
  ands : Fin fanin → MonoAndGate V
  -- Non-negative integer weights.
  wt : Fin fanin → Nat
  -- Non-negative integer threshold.
  θ : Nat

/-- Total weight sum of a monotone middle gate. -/
def MonoMidGate.weightSum {V : Type} (g : MonoMidGate V) : Nat :=
  ∑ i, g.wt i

/-- Evaluate a monotone middle threshold gate. -/
def MonoMidGate.eval {V : Type} (g : MonoMidGate V) (a : V → Bool) : Bool :=
  decide (g.θ ≤ ∑ i, if (g.ands i).eval a then g.wt i else 0)

/-- A middle gate is a monotone `OR` gate (`wt = 1`, `θ = 1`). -/
def MonoMidGate.IsOr {V : Type} (g : MonoMidGate V) : Prop :=
  (∀ i, g.wt i = 1) ∧ g.θ = 1

/-- A middle gate is an unweighted monotone majority-type gate (`wt = 1`). -/
def MonoMidGate.IsMaj {V : Type} (g : MonoMidGate V) : Prop :=
  ∀ i, g.wt i = 1

/-- A monotone depth-3 threshold circuit `THR^+ ∘ THR^+ ∘ AND` (specializing to `MAJ^+ ∘ MAJ^+ ∘ AND`
and `MAJ^+ ∘ OR ∘ AND`). All weights are non-negative integers and no negations appear anywhere. -/
structure MonoDepth3Circuit (V : Type) where
  -- Number of middle monotone threshold gates.
  s : Nat
  -- Middle monotone threshold gates.
  mid : Fin s → MonoMidGate V
  -- Non-negative integer weights of the top threshold gate.
  wt : Fin s → Nat
  -- Non-negative integer threshold of the top gate.
  θ : Nat

/-- Total weight sum of the top gate of a `MonoDepth3Circuit`. -/
def MonoDepth3Circuit.topWeight {V : Type} (C : MonoDepth3Circuit V) : Nat :=
  ∑ j, C.wt j

/-- Total bottom wires across all `MonoAndGate`s of `C`. -/
def MonoDepth3Circuit.bottomWires {V : Type} (C : MonoDepth3Circuit V) : Nat :=
  ∑ j, ∑ i, ((C.mid j).ands i).length

/-- Evaluate a `MonoDepth3Circuit`. -/
def MonoDepth3Circuit.eval {V : Type} (C : MonoDepth3Circuit V) (a : V → Bool) : Bool :=
  decide (C.θ ≤ ∑ j, if (C.mid j).eval a then C.wt j else 0)

/-- `MAJ^+ ∘ MAJ^+ ∘ AND`: unweighted monotone majority-type gates at both threshold layers. -/
def MonoDepth3Circuit.IsMajMajAnd {V : Type} (C : MonoDepth3Circuit V) : Prop :=
  (∀ j, C.wt j = 1) ∧ ∀ j, (C.mid j).IsMaj

/-- `MAJ^+ ∘ OR ∘ AND`: unweighted monotone majority over monotone DNF middle gates. -/
def MonoDepth3Circuit.IsMajOrAnd {V : Type} (C : MonoDepth3Circuit V) : Prop :=
  (∀ j, C.wt j = 1) ∧ ∀ j, (C.mid j).IsOr

/-- Monotonicity of `MonoAndGate.eval`. -/
theorem MonoAndGate.eval_mono {V : Type} (A : MonoAndGate V) {a b : V → Bool}
    (hle : ∀ v, a v = true → b v = true) (ha : A.eval a = true) : A.eval b = true := by
  rw [MonoAndGate.eval_eq_true_iff] at ha ⊢
  exact fun v hv => hle v (ha v hv)

/-- Monotonicity of `MonoMidGate.eval`. -/
theorem MonoMidGate.eval_mono {V : Type} (g : MonoMidGate V) {a b : V → Bool}
    (hle : ∀ v, a v = true → b v = true) (ha : g.eval a = true) : g.eval b = true := by
  unfold MonoMidGate.eval at ha ⊢
  rw [decide_eq_true_eq] at ha ⊢
  refine ha.trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : (g.ands i).eval a = true
  · rw [hi, MonoAndGate.eval_mono _ hle hi]
  · simp [hi]

/-- Monotonicity of `MonoDepth3Circuit.eval`: every `MonoDepth3Circuit` computes a monotone
Boolean function. -/
theorem MonoDepth3Circuit.eval_mono {V : Type} (C : MonoDepth3Circuit V) {a b : V → Bool}
    (hle : ∀ v, a v = true → b v = true) (ha : C.eval a = true) : C.eval b = true := by
  unfold MonoDepth3Circuit.eval at ha ⊢
  rw [decide_eq_true_eq] at ha ⊢
  refine ha.trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : (C.mid j).eval a = true
  · rw [hj, MonoMidGate.eval_mono _ hle hj]
  · simp [hj]

/-- An arbitrary-real-weight monotone depth-2 circuit `THR^+ ∘ AND`: non-negative real weights
`0 ≤ wt j` with no upper bound on weight magnitude and unbounded bottom `AND` fan-in. -/
structure RealMonoThrAndCircuit (V : Type) where
  -- Number of bottom monotone `AND` gates.
  s : Nat
  -- Bottom monotone `AND` gates of arbitrary fan-in.
  ands : Fin s → MonoAndGate V
  -- Non-negative real weights.
  wt : Fin s → ℝ
  -- Non-negativity witness for every weight.
  wtNonneg : ∀ j, 0 ≤ wt j
  -- Real firing threshold.
  θ : ℝ

/-- Evaluate the real linear form of a `RealMonoThrAndCircuit`. -/
def RealMonoThrAndCircuit.linForm {V : Type} (C : RealMonoThrAndCircuit V) (a : V → Bool) : ℝ :=
  ∑ j, C.wt j * boolReal ((C.ands j).eval a)

/-- `C` separates positive set `P` from negative set `N` if `linForm ≥ θ` on `P` and `< θ` on `N`. -/
def RealMonoThrAndCircuit.Separates {V : Type} (C : RealMonoThrAndCircuit V)
    (P N : (V → Bool) → Prop) : Prop :=
  (∀ a, P a → C.θ ≤ C.linForm a) ∧ (∀ a, N a → C.linForm a < C.θ)

/-- **Arbitrary-real-weight monotone discriminator lemma (`real_mono_discriminator_exists`):**
if `∑_j w_j · [g_j(x)] ≥ θ` on every element of a nonempty finite positive sample `P` and `< θ`
on every element of a nonempty finite negative sample `N`, with `0 ≤ w_j : ℝ`, then some gate `j`
with `w_j > 0` has strictly larger acceptance rate on `P` than on `N` (weights cancel completely). -/
theorem real_mono_discriminator_exists {α β : Type} {s : Nat}
    (P : Finset α) (N : Finset β) (hP : P.Nonempty) (hN : N.Nonempty)
    (gP : Fin s → α → Bool) (gN : Fin s → β → Bool)
    (wt : Fin s → ℝ) (hwt : ∀ j, 0 ≤ wt j) (θ : ℝ)
    (hpos : ∀ x ∈ P, θ ≤ ∑ j, wt j * boolReal (gP j x))
    (hneg : ∀ y ∈ N, ∑ j, wt j * boolReal (gN j y) < θ) :
    ∃ j : Fin s, 0 < wt j ∧
      (P.card : ℝ) * (N.filter fun y => gN j y = true).card <
        (N.card : ℝ) * (P.filter fun x => gP j x = true).card := by
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hNpos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN.card_pos
  have hsumP : (P.card : ℝ) * θ ≤ ∑ x ∈ P, ∑ j, wt j * boolReal (gP j x) := by
    calc (P.card : ℝ) * θ = ∑ _x ∈ P, θ := by simp
      _ ≤ ∑ x ∈ P, ∑ j, wt j * boolReal (gP j x) := Finset.sum_le_sum hpos
  have hsumN : ∑ y ∈ N, ∑ j, wt j * boolReal (gN j y) < (N.card : ℝ) * θ := by
    calc ∑ y ∈ N, ∑ j, wt j * boolReal (gN j y) < ∑ _y ∈ N, θ := Finset.sum_lt_sum_of_nonempty hN hneg
      _ = (N.card : ℝ) * θ := by simp
  have hcountP : ∀ j, ∑ x ∈ P, boolReal (gP j x) = ((P.filter fun x => gP j x = true).card : ℝ) := by
    intro j
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    cases gP j x <;> simp [boolReal]
  have hcountN : ∀ j, ∑ y ∈ N, boolReal (gN j y) = ((N.filter fun y => gN j y = true).card : ℝ) := by
    intro j
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    cases gN j y <;> simp [boolReal]
  have hswapP : ∑ x ∈ P, ∑ j, wt j * boolReal (gP j x) =
      ∑ j, wt j * ((P.filter fun x => gP j x = true).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hcountP j]
  have hswapN : ∑ y ∈ N, ∑ j, wt j * boolReal (gN j y) =
      ∑ j, wt j * ((N.filter fun y => gN j y = true).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hcountN j]
  rw [hswapP] at hsumP
  rw [hswapN] at hsumN
  have hlt : (P.card : ℝ) * ∑ j, wt j * ((N.filter fun y => gN j y = true).card : ℝ) <
      (N.card : ℝ) * ∑ j, wt j * ((P.filter fun x => gP j x = true).card : ℝ) := by
    have h1 : (P.card : ℝ) * ∑ j, wt j * ((N.filter fun y => gN j y = true).card : ℝ) <
        (P.card : ℝ) * ((N.card : ℝ) * θ) := mul_lt_mul_of_pos_left hsumN hPpos
    have h2 : (N.card : ℝ) * ((P.card : ℝ) * θ) ≤
        (N.card : ℝ) * ∑ j, wt j * ((P.filter fun x => gP j x = true).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsumP (le_of_lt hNpos)
    linarith
  by_contra hcon
  push Not at hcon
  have hge : (N.card : ℝ) * ∑ j, wt j * ((P.filter fun x => gP j x = true).card : ℝ) ≤
      (P.card : ℝ) * ∑ j, wt j * ((N.filter fun y => gN j y = true).card : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_eq_of_le (hwt j) with hposj | hzeroj
    · have hle := hcon j hposj
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hposj)
      linarith
    · rw [← hzeroj]
      simp
  linarith

/-- **Quantitative integer-weight monotone discriminator lemma (`nat_mono_discriminator_advantage`):**
if non-negative integer weights `wt : Fin s → Nat` satisfy `∑_j wt_j · [g_j] ≥ θ` on nonempty `P`
and `< θ` on nonempty `N`, then some gate `j` achieves acceptance-rate gap at least `1 / (∑ wt_j)`:
`|P| * |N| + (∑ wt_j) * |P| * #{y ∈ N | g_j y} ≤ (∑ wt_j) * |N| * #{x ∈ P | g_j x}`. -/
theorem nat_mono_discriminator_advantage {α β : Type} {s : Nat}
    (P : Finset α) (N : Finset β) (hP : P.Nonempty) (hN : N.Nonempty)
    (gP : Fin s → α → Bool) (gN : Fin s → β → Bool)
    (wt : Fin s → Nat) (θ : Nat)
    (hpos : ∀ x ∈ P, θ ≤ ∑ j, if gP j x then wt j else 0)
    (hneg : ∀ y ∈ N, (∑ j, if gN j y then wt j else 0) < θ) :
    ∃ j : Fin s,
      P.card * N.card + (∑ i, wt i) * (P.card * (N.filter fun y => gN j y = true).card) ≤
        (∑ i, wt i) * (N.card * (P.filter fun x => gP j x = true).card) := by
  have hneg' : ∀ y ∈ N, (∑ j, if gN j y then wt j else 0) + 1 ≤ θ := fun y hy => hneg y hy
  have hsumP : P.card * θ ≤ ∑ j, wt j * (P.filter fun x => gP j x = true).card := by
    calc P.card * θ = ∑ _x ∈ P, θ := by simp
      _ ≤ ∑ x ∈ P, ∑ j, if gP j x then wt j else 0 := Finset.sum_le_sum hpos
      _ = ∑ j, ∑ x ∈ P, if gP j x then wt j else 0 := Finset.sum_comm
      _ = ∑ j, wt j * (P.filter fun x => gP j x = true).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            Nat.mul_comm]
  have hsumN : (∑ j, wt j * (N.filter fun y => gN j y = true).card) + N.card ≤ N.card * θ := by
    have h1 : (∑ y ∈ N, ((∑ j, if gN j y then wt j else 0) + 1)) ≤ ∑ _y ∈ N, θ :=
      Finset.sum_le_sum hneg'
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h1
    have h2 : ∑ j, ∑ y ∈ N, (if gN j y then wt j else 0) =
        ∑ j, wt j * (N.filter fun y => gN j y = true).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Nat.mul_comm]
    rw [h2] at h1
    simpa using h1
  have hcomb : P.card * N.card +
      ∑ j, wt j * (P.card * (N.filter fun y => gN j y = true).card) ≤
      ∑ j, wt j * (N.card * (P.filter fun x => gP j x = true).card) := by
    have hA : P.card * ((∑ j, wt j * (N.filter fun y => gN j y = true).card) + N.card) ≤
        P.card * (N.card * θ) := Nat.mul_le_mul_left _ hsumN
    have hB : N.card * (P.card * θ) ≤
        N.card * ∑ j, wt j * (P.filter fun x => gP j x = true).card := Nat.mul_le_mul_left _ hsumP
    have hL : P.card * ((∑ j, wt j * (N.filter fun y => gN j y = true).card) + N.card) =
        P.card * N.card + ∑ j, wt j * (P.card * (N.filter fun y => gN j y = true).card) := by
      rw [Nat.mul_add, Finset.mul_sum, Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hR : N.card * ∑ j, wt j * (P.filter fun x => gP j x = true).card =
        ∑ j, wt j * (N.card * (P.filter fun x => gP j x = true).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL] at hA
    rw [hR] at hB
    have hcomm : P.card * (N.card * θ) = N.card * (P.card * θ) := by ring
    exact hA.trans (hcomm ▸ hB)
  set W := ∑ i, wt i with hWdef
  have hWpos : 0 < W := by
    by_contra h0
    have hW0 : W = 0 := by omega
    have hzero : ∀ j, wt j = 0 := fun j =>
      Nat.eq_zero_of_le_zero (hW0 ▸ Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    simp [hzero] at hcomb
    rcases hcomb with h1 | h2
    · exact hP.ne_empty h1
    · exact hN.ne_empty h2
  by_contra hcon
  push Not at hcon
  have hlt_sum : ∑ j, wt j * (W * (N.card * (P.filter fun x => gP j x = true).card)) <
      ∑ j, wt j * (P.card * N.card + W * (P.card * (N.filter fun y => gN j y = true).card)) := by
    have hex : ∃ j0 : Fin s, 0 < wt j0 := by
      by_contra hno
      push Not at hno
      have h0 : W = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hno j)
      omega
    obtain ⟨j0, hj0⟩ := hex
    exact Finset.sum_lt_sum
      (fun j _ => Nat.mul_le_mul_left _ (Nat.le_of_lt (hcon j)))
      ⟨j0, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left (hcon j0) hj0⟩
  have hLHS : ∑ j, wt j * (W * (N.card * (P.filter fun x => gP j x = true).card)) =
      W * ∑ j, wt j * (N.card * (P.filter fun x => gP j x = true).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hRHS : ∑ j, wt j * (P.card * N.card +
        W * (P.card * (N.filter fun y => gN j y = true).card)) =
      W * (P.card * N.card +
        ∑ j, wt j * (P.card * (N.filter fun y => gN j y = true).card)) := by
    simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hWdef]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS, hRHS] at hlt_sum
  have hge := Nat.mul_le_mul_left W hcomb
  omega

end PNP.HG91SmallDepthThresholdCore
