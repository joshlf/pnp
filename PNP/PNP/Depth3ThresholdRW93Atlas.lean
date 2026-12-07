/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovWigdersonDepth3ThresholdLB
import PNP.LovaszSchrijverNOFLowerBoundsAtlas
import PNP.Depth3TC0AndPRFFrontier

/-!
# Atlas: Depth-3 Threshold Circuits with `AND` Gates at the Bottom

This module packages the depth-3 threshold-circuit development into one statement,
`depth3_threshold_rw93_grand_atlas`, and records where the method stops.

**What is proved (all without hypotheses beyond the stated circuit shape):**

1. *Upper bounds* (`Depth3ThresholdCircuitCore`): `GIP_{n,k}` has a `MAJ ∘ SYM ∘ AND_k` circuit of
   size `n + 1` and a `THR ∘ MAJ ∘ AND_k` circuit with top weights `±1` and size `n + n²`; the
   block-composed function `rwFn` is an `XOR ∘ AND ∘ XOR` formula with `1 + M (k w + k + 1)` gates
   and input wires.
2. *Small bottom fan-in* (`NOFThresholdSimulationCore`, Håstad–Goldmann): every
   `MAJ ∘ SYM ∘ AND_{k-1}` circuit of size `S` for `GIP_{n,k}`, `k = m + 1`, satisfies
   `⌊n / 2^m⌋ ≤ 2^m ((m + 2)(log₂ S + 1) + 2)`. For general integer top weights the bound is
   `2^{⌊n / 2^m⌋} ≤ (W · 2^{(m+1)(log₂ S + 1)})^{2^m}` in terms of the top weight `W`.
3. *Unbounded bottom fan-in* (`RazborovWigdersonDepth3ThresholdLB`, Razborov–Wigderson): for
   `m ≥ 5` every `MAJ ∘ SYM ∘ AND` circuit (in particular every `MAJ ∘ MAJ ∘ AND` circuit) for
   `rwFn (m+1) (2^{4m}) (2^{8m})` has size at least `2^{4m(m+1)} ≥ 2^{(log₂ N)² / 43}`, where `N`
   is the number of input variables.

**Where the method stops.** The discriminator lemma loses a factor equal to the top weight `W`
(`rw_depth3_lb_log_weight` makes the `log₂ W` term explicit). With polynomially bounded top
weights (unweighted `MAJ`, or `THR` of polynomial weight) the bounds above are superpolynomial;
for a top threshold gate with exponentially large weights (`THR ∘ SYM ∘ AND`, and a fortiori
`THR ∘ THR ∘ AND`) the method gives nothing, and no superpolynomial lower bound is known for
such depth-3 circuits. The bridges recorded here place this frontier next to the depth-2
results: depth-3 unit-weight `TC⁰` is not contained in depth-2 polynomial-weight `TC⁰`
(`Depth3TC0AndPRFFrontier`), and the multiparty NOF framework used throughout is the one of
`LovaszSchrijverNOFLowerBoundsAtlas`.

## References

- Alexander A. Razborov and Avi Wigderson, *`n^{Ω(log n)}` lower bounds on the size of depth-3
  threshold circuits with AND gates at the bottom*, Inform. Process. Lett. 45(6):303–307, 1993.
- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991.
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán, *Threshold circuits
  of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

namespace PNP.Depth3ThresholdRW93Atlas

open scoped BigOperators
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore
open PNP.RazborovWigdersonDepth3ThresholdLB

/-- **Explicit weight dependence (`rw_depth3_lb_log_weight`):** in the setting of `rw_depth3_lb`,
either `w^{m+1} ≤ S · M^{m+1}` or `⌊M / 2^m⌋ ≤ 2^m (log₂ W + 1 + (m + 1)(log₂ S + 1))`. The
`log₂ W` term shows that the method needs top weight `W = 2^{o(M / 4^m)}`. -/
theorem rw_depth3_lb_log_weight {m M w : Nat} (hm : 1 ≤ m) (hM : 1 ≤ M) (hw : 1 ≤ w)
    (C : Depth3Circuit (Fin (m + 1) × Fin M × Fin w)) (hC : C.Computes (rwFn (m + 1) M w)) :
    w ^ (m + 1) ≤ C.size * M ^ (m + 1) ∨
      M / 2 ^ m ≤ 2 ^ m * (Nat.log 2 C.topWeight + 1 + (m + 1) * (Nat.log 2 C.size + 1)) := by
  rcases rw_depth3_lb hm hM hw C hC with h | h
  · exact Or.inl h
  · right
    have hW : C.topWeight ≤ 2 ^ (Nat.log 2 C.topWeight + 1) :=
      (Nat.lt_pow_succ_log_self (by decide) _).le
    exact exponent_le_of_two_pow_le hW h

/-- **Explicit weight dependence for `GIP` (`gip_small_fanin_lb_log_weight`):** every depth-3
circuit of size `S` and top weight `W` with bottom fan-in at most `k - 1 = m` that computes
`GIP_{n, m+1}` satisfies `⌊n / 2^m⌋ ≤ 2^m (log₂ W + 1 + (m + 1)(log₂ S + 1))`. -/
theorem gip_small_fanin_lb_log_weight {m n : Nat} (hm : 1 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin n)) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    n / 2 ^ m ≤ 2 ^ m * (Nat.log 2 C.topWeight + 1 + (m + 1) * (Nat.log 2 C.size + 1)) := by
  have hS : C.size < 2 ^ (Nat.log 2 C.size + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h := thr_sym_and_small_gip_lb hm C hfan
    (fun j => lt_of_le_of_lt (C.fanin_le_size j) hS) hC
  have hW : C.topWeight ≤ 2 ^ (Nat.log 2 C.topWeight + 1) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  exact exponent_le_of_two_pow_le hW h

/-- The packaged statements of the depth-3 threshold-circuit development together with the
published bridges it builds on. Every field is a closed theorem. -/
structure Depth3ThresholdRW93AtlasPackage : Prop where
  -- `GIP_{n,k}` has a `MAJ ∘ SYM ∘ AND_k` circuit of size `n + 1`.
  gipSymUpper : ∀ k n : Nat, (gipSymCircuit k n).BottomFaninLe k ∧
    (gipSymCircuit k n).size = n + 1 ∧ ∀ y, (gipSymCircuit k n).eval (nofAssign y) = gip k n y
  -- `GIP_{n,k}` has a `THR ∘ MAJ ∘ AND_k` circuit with top weights `±1` and size `n + n²`.
  gipMajUpper : ∀ k n : Nat, (gipMajCircuit k n).BottomFaninLe k ∧
    (∀ t, ((gipMajCircuit k n).mid t).IsMaj) ∧ (gipMajCircuit k n).size = n + n * n ∧
    (gipMajCircuit k n).topWeight = 2 * n + 1 ∧
    ∀ y, (gipMajCircuit k n).eval (nofAssign y) = gip k n y
  -- `rwFn` is a polynomial-size `XOR ∘ AND ∘ XOR` formula.
  rwFormulaUpper : ∀ k M w : Nat, 1 ≤ k → 1 ≤ w → rwFormulaSize k M w ≤ 1 + 3 * (k * M * w)
  -- Small `AND` gates are NOF cylinders.
  andSmallCylinder : ∀ (m n : Nat) (A : AndGate (Fin (m + 1) × Fin n)), A.length ≤ m →
    ∃ j : Fin (m + 1), BlindTo (X := fun _ => Fin n → Bool) j (fun y => A.eval (nofAssign y)) ∧
      IsCylinder (m + 1) (fun _ => Fin n → Bool) j (fun y => A.eval (nofAssign y) = true)
  -- The Håstad–Goldmann bound for `MAJ ∘ SYM ∘ AND_{k-1}` circuits computing `GIP`.
  majSymAndSmallLB : ∀ (m n : Nat), 1 ≤ m → ∀ C : Depth3Circuit (Fin (m + 1) × Fin n),
    C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 → C.BottomFaninLe m →
    (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
      n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2)
  -- The same bound with arbitrary integer top weights, in terms of the top weight.
  thrSymAndSmallLB : ∀ (m n : Nat), 1 ≤ m → ∀ C : Depth3Circuit (Fin (m + 1) × Fin n),
    C.BottomFaninLe m → (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
      n / 2 ^ m ≤ 2 ^ m * (Nat.log 2 C.topWeight + 1 + (m + 1) * (Nat.log 2 C.size + 1))
  -- The Razborov–Wigderson restriction theorem for unbounded bottom fan-in.
  rwRestrictionLB : ∀ (m M w : Nat), 1 ≤ m → 1 ≤ M → 1 ≤ w →
    ∀ C : Depth3Circuit (Fin (m + 1) × Fin M × Fin w), C.Computes (rwFn (m + 1) M w) →
      w ^ (m + 1) ≤ C.size * M ^ (m + 1) ∨
        2 ^ (M / 2 ^ m) ≤ (C.topWeight * 2 ^ ((m + 1) * (Nat.log 2 C.size + 1))) ^ (2 ^ m)
  -- The `n^{Ω(log n)}` lower bound for `MAJ ∘ SYM ∘ AND` (hence `MAJ ∘ MAJ ∘ AND`).
  rwQuasipolyLB : ∀ m : Nat, 5 ≤ m →
    ∀ C : Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m))),
      C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 →
      C.Computes (rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m))) →
        2 ^ (4 * m * (m + 1)) ≤ C.size ∧ 2 ^ (Nat.log 2 (rwInputLen m) ^ 2 / 43) ≤ C.size
  -- Bridge: the multiparty NOF and Lovász–Schrijver atlas.
  nofAtlas : PNP.LovaszSchrijverNOFLowerBoundsAtlas.LovaszSchrijverNOFLowerBoundsAtlasPackage
  -- Bridge: depth-3 unit-weight `TC⁰` is not contained in depth-2 polynomial-weight `TC⁰`.
  depth3VsDepth2 :
    PNP.Depth3TC0AndPRFFrontier.InDepth3TC0 (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family []) ∧
    ¬ PNP.Depth3TC0AndPRFFrontier.InDepth2PolyWeightTC0
      (PNP.Depth3TC0AndPRFFrontier.keyedDepth3TC0Family [])

/-- **Grand atlas (`depth3_threshold_rw93_grand_atlas`):** all fields of
`Depth3ThresholdRW93AtlasPackage` hold. -/
theorem depth3_threshold_rw93_grand_atlas : Depth3ThresholdRW93AtlasPackage where
  gipSymUpper k n :=
    ⟨(gipSymCircuit_shape k n).1, (gipSymCircuit_shape k n).2.2.1, gipSymCircuit_computes k n⟩
  gipMajUpper k n :=
    ⟨(gipMajCircuit_shape k n).1, (gipMajCircuit_shape k n).2.1, (gipMajCircuit_shape k n).2.2.1,
      (gipMajCircuit_shape k n).2.2.2, gipMajCircuit_computes k n⟩
  rwFormulaUpper k M w hk hw := rwFormulaSize_le k M w hk hw
  andSmallCylinder m n A hA := and_small_is_nof_cylinder A hA
  majSymAndSmallLB _ _ hm C hmaj hθ0 hθ1 hfan hC := maj_sym_and_gip_lb hm C hmaj hθ0 hθ1 hfan hC
  thrSymAndSmallLB _ _ hm C hfan hC := gip_small_fanin_lb_log_weight hm C hfan hC
  rwRestrictionLB _ _ _ hm hM hw C hC := rw_depth3_lb hm hM hw C hC
  rwQuasipolyLB m hm C hmaj hθ0 hθ1 hC := by
    have hW : C.topWeight ≤ 4 * C.size + 1 := by
      have h1 := C.topWeight_le_of_majTop hmaj hθ0 hθ1
      have h2 := C.s_le_size
      omega
    exact ⟨rw_quasipoly_lb_majTop hm C hmaj hθ0 hθ1 hC, rw_quasipoly_lb_log hm C hW hC⟩
  nofAtlas := PNP.LovaszSchrijverNOFLowerBoundsAtlas.lovasz_schrijver_nof_lower_bounds_atlas
  depth3VsDepth2 :=
    ⟨PNP.Depth3TC0AndPRFFrontier.depth3_tc0_separates_from_depth2_polyweight_tc0.1,
      PNP.Depth3TC0AndPRFFrontier.depth3_tc0_separates_from_depth2_polyweight_tc0.2.2.1⟩

end PNP.Depth3ThresholdRW93Atlas
