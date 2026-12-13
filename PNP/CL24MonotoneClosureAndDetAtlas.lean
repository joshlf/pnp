/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CL24MonotoneBorderValuationCore
import PNP.CL24MonotoneClosureHierarchyTheorem
import PNP.CL24CycleAvoidDetCompleteTheorem
import PNP.MonotoneAlgebraicCore
import PNP.MonotoneHomomorphismHierarchyCore
import PNP.IdealProofSystemAndValiant
import PNP.WeaklySkewAndABPEquivCore
import PNP.MultDisjointCircuitEquivCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Monotone Closure Hierarchy and Cycle-Avoiding Determinant Completeness (`CL24`)

This synthesis atlas unifies the complete zero-black-box Lean 4 formalization of Prasad Chaugule
and Nutan Limaye, *"On the Closures of Monotone Algebraic Classes and Variants of the
Determinant"*, *Algorithmica* 86:2024 (`doi:10.1007/s00453-024-01221-8`), *COCOON 2022*
LNCS 13595:442–453 (`doi:10.1007/978-3-031-20624-5_37`), and *ECCC* TR24-021
(`https://eccc.weizmann.ac.il/report/2024/021/`). It imports **zero** `Mathlib` modules directly
(`PNP.*` only), completes the characteristic-free `Det^{≠ k}_n ∈ VNP` membership proof and full
`VNP`-completeness theorem over every commutative ring (including `ZMod 2`), keeps every monotone
closure, determinant completeness, cross-module synthesis, `Type 0` clocked `BinaryMachine`
decider, and four-barrier bridge strictly Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the single final
capstone theorem.

## Five-Section Architecture

1. **Section 1 — Characteristic-Free `Det^{≠ k}_n ∈ VNP` (`k ≥ 1`) and `VNP`-Completeness (`k ≥ 2`):**
   - Constructs the polynomial-size, polynomial-degree `AlgBuilder` verifier circuit
     (`detAvoidVerifierCircuit`) proving `detAvoidFamily_inVNP` for every `k ≥ 1` and every
     commutative ring `[CommRing R]`.
   - Pairs `detAvoidFamily_inVNP` with `cl24_detAvoid_vnp_hard` to establish unconditional
     `IsVNPComplete R (detAvoidFamily R k)` (`cl24_detAvoid_vnp_complete`) and its characteristic-`2`
     specialization `cl24_detAvoid_vnp_complete_zmod2`.
2. **Section 2 — Computable `decide` Witnesses, Refutation & Sharpness Atlas, and Cross-Module
   Synthesis:**
   - Kernel-checked `decide` computations (`cl24_computable_decide_witnesses`) verifying tropical
     valuation rescaling, rosette length separation (`occ + k + 1 > k` vs `occ + 2 = k`), partial-iff
     gadget weight pairing over `Int` and `ZMod 2`, rosette sign parity, and concrete `2 × 2`
     `detAvoidEval` evaluations over `Int` and `ZMod 2`.
   - Bundles formal sharpness and counterexample witnesses (`cl24_refutation_and_sharpness_atlas`)
     and cross-module algebraic complexity links (`cl24_monotone_and_det_cross_module_synthesis`).
3. **Section 3 — Peano-Free Master Package (`CL24MonotoneClosureAndDetPackage` &
   `cl24_monotone_closure_and_det_grand_atlas`):**
   - Consolidates every headline theorem across all four `CL24` modules into a single Peano-free
     `Prop` structure.
4. **Section 4 — Constructive `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Four-Barrier
   Bridge:**
   - Constructs explicit `Type 0` clocked `BinaryMachine` deciders
     (`cl24RosetteLengthGuardBitWord`, `cl24DetAvoidCompletenessGuardBitWord`) proved in
     `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`, and bridges to all four classical barriers.
5. **Section 5 — Isolated Peano-Consistent Capstone (`cl24_monotone_closure_and_det_grand_capstone`):**
   - Sole theorem in the four-module suite assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.CL24MonotoneClosureAndDetAtlas

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore
open PNP.CL24MonotoneBorderValuationCore
open PNP.CL24MonotoneClosureHierarchyTheorem
open PNP.CL24CycleAvoidDetCompleteTheorem

/-! ## Section 1: Characteristic-Free `Det^{≠ k}_n ∈ VNP` (`k ≥ 1`) & `VNP`-Completeness (`k ≥ 2`) -/

private def emitListWires {R : Type} {n : Nat} {α : Type}
    (step : AlgBuilder R n → α → AlgBuilder R n × Nat) :
    List α → AlgBuilder R n → AlgBuilder R n × List Nat
  | [], b => (b, [])
  | a :: as, b =>
      let s1 := step b a
      let s2 := emitListWires step as s1.1
      (s2.1, s1.2 :: s2.2)

private theorem emitListWires_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat} {α : Type}
    (b₀ : AlgBuilder R n) (step : AlgBuilder R n → α → AlgBuilder R n × Nat)
    (G D : Nat) (val : α → S) (ι : R →+* S) (x : Fin n → S)
    (hstep : ∀ (b' : AlgBuilder R n) (a : α), b₀.IsPrefix b' → b'.Seeded →
      b'.IsPrefix (step b' a).1 ∧
      (step b' a).1.gates.length ≤ b'.gates.length + G ∧
      (step b' a).2 < (step b' a).1.gates.length ∧
      (step b' a).1.evalWire ι x (step b' a).2 = val a ∧
      (step b' a).1.wireDeg (step b' a).2 ≤ D) :
    ∀ (xs : List α) (b : AlgBuilder R n), b₀.IsPrefix b → b.Seeded →
      let res := emitListWires step xs b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + xs.length * G ∧
      res.2.length = xs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) = xs.map val ∧
      ∀ w ∈ res.2, res.1.wireDeg w ≤ D
  | [], b, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitListWires], rfl,
        (fun _ h => by cases h), rfl, (fun _ h => by cases h)⟩
  | a :: as, b, hp0, hs => by
      dsimp only [emitListWires]
      have h1 := hstep b a hp0 hs
      have h2 := emitListWires_spec b₀ step G D val ι x hstep as (step b a).1
        (hp0.trans h1.1) (hs.mono h1.1)
      refine ⟨h1.1.trans h2.1, ?_, by simp [h2.2.2.1], ?_, ?_, ?_⟩
      · have hmul : (a :: as).length * G = G + as.length * G := by
          rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hmul]; omega
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h1.2.2.1 h2.1.length_le
        · exact h2.2.2.2.1 w hw'
      · simp only [List.map_cons, h2.1.evalWire_eq h1.2.2.1, h1.2.2.2.1, h2.2.2.2.2.1]
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · rw [h2.1.wireDeg_eq h1.2.2.1]; exact h1.2.2.2.2
        · exact h2.2.2.2.2.2 w hw'

private def emitFinWires {R : Type} {N : Nat} (m : Nat)
    (step : AlgBuilder R N → Fin m → AlgBuilder R N × Nat)
    (b : AlgBuilder R N) : AlgBuilder R N × (Fin m → Nat) :=
  let res := emitListWires step (List.finRange m) b
  (res.1, fun i => res.2.getD i.val 0)

private theorem emitFinWires_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (m : Nat)
    (b₀ : AlgBuilder R N) (step : AlgBuilder R N → Fin m → AlgBuilder R N × Nat)
    (G D : Nat) (val : Fin m → S) (ι : R →+* S) (x : Fin N → S)
    (hstep : ∀ (b' : AlgBuilder R N) (i : Fin m), b₀.IsPrefix b' → b'.Seeded →
      b'.IsPrefix (step b' i).1 ∧
      (step b' i).1.gates.length ≤ b'.gates.length + G ∧
      (step b' i).2 < (step b' i).1.gates.length ∧
      (step b' i).1.evalWire ι x (step b' i).2 = val i ∧
      (step b' i).1.wireDeg (step b' i).2 ≤ D)
    (b : AlgBuilder R N) (hp0 : b₀.IsPrefix b) (hs : b.Seeded) :
    let res := emitFinWires m step b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + m * G ∧
    (∀ i : Fin m, res.2 i < res.1.gates.length) ∧
    (∀ i : Fin m, res.1.evalWire ι x (res.2 i) = val i) ∧
    ∀ i : Fin m, res.1.wireDeg (res.2 i) ≤ D := by
  dsimp only [emitFinWires]
  have h := emitListWires_spec b₀ step G D val ι x hstep (List.finRange m) b hp0 hs
  obtain ⟨hpre, hlen, h2len, hlt, hmap, hdeg⟩ := h
  rw [List.length_finRange] at hlen h2len
  have hmem : ∀ i : Fin m,
      (emitListWires step (List.finRange m) b).2.getD i.val 0 =
        (emitListWires step (List.finRange m) b).2[i.val]'(by omega) := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨hpre, hlen, fun i => by rw [hmem i]; exact hlt _ (List.getElem_mem _), fun i => ?_,
    fun i => by rw [hmem i]; exact hdeg _ (List.getElem_mem _)⟩
  rw [hmem i]
  have hget := congrArg (fun l => l[i.val]?) hmap
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by simp), List.getElem_finRange] at hget
  simpa using hget

private theorem list_finRange_prod_eq {M : Type*} [CommMonoid M] (n : Nat) (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hts : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hts, List.prod_toFinset f hnd]

private theorem list_finRange_sum_eq {M : Type*} [AddCommMonoid M] (n : Nat) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hts : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hts, List.sum_toFinset f hnd]

private def strictPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun j₁ =>
    ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ => (j₁, j₂)

private theorem strictPairs_length_le (n : Nat) : (strictPairs n).length ≤ n * n := by
  dsimp only [strictPairs]
  have h1 : ∀ j₁ : Fin n, (((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map
      fun j₂ => (j₁, j₂)).length ≤ n := fun j₁ => by
    rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have hsum : ∀ (ls : List (Fin n)) (f : Fin n → List (Fin n × Fin n)),
      (∀ x ∈ ls, (f x).length ≤ n) → (ls.flatMap f).length ≤ ls.length * n := by
    intro ls f hf; induction ls with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have ha := hf a List.mem_cons_self
        have has := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
        omega
  simpa using hsum (List.finRange n) _ (fun j₁ _ => h1 j₁)

private theorem mem_strictPairs {n : Nat} {j₁ j₂ : Fin n} :
    (j₁, j₂) ∈ strictPairs n ↔ j₁.val < j₂.val := by
  simp [strictPairs]

private def emitRowOne {R : Type} {N : Nat} (n : Nat) (mWire : Fin n → Fin n → Nat)
    (b : AlgBuilder R N) (i : Fin n) : AlgBuilder R N × Nat :=
  let s1 := emitListWires (fun b' j => b'.emitOneSub (mWire i j)) (List.finRange n) b
  let s2 := s1.1.emitProd s1.2
  let s3 := s2.1.emitOneSub s2.2
  let s4 := emitListWires (fun b' (p : Fin n × Fin n) =>
    let pm := b'.emitMul (mWire i p.1) (mWire i p.2)
    pm.1.emitOneSub pm.2) (strictPairs n) s3.1
  let s5 := s4.1.emitProd s4.2
  s5.1.emitMul s3.2 s5.2

private theorem emitRowOne_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (n : Nat)
    (mWire : Fin n → Fin n → Nat) (b₀ b : AlgBuilder R N) (hp0 : b₀.IsPrefix b) (hs : b.Seeded)
    (hm_lt : ∀ r c : Fin n, mWire r c < b₀.gates.length)
    (hm_deg : ∀ r c : Fin n, b₀.wireDeg (mWire r c) ≤ 1)
    (ι : R →+* S) (x : Fin N → S) (i : Fin n) :
    let res := emitRowOne n mWire b i
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + (4 * n * n + 3 * n + 3) ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 =
      (1 - ∏ j : Fin n, (1 - b₀.evalWire ι x (mWire i j))) *
        ((strictPairs n).map fun p =>
          1 - b₀.evalWire ι x (mWire i p.1) * b₀.evalWire ι x (mWire i p.2)).prod ∧
    res.1.wireDeg res.2 ≤ 2 * n * n + n := by
  dsimp only [emitRowOne]
  have h1 := emitListWires_spec b₀ (fun b' j => b'.emitOneSub (mWire i j)) 2 1
    (fun j => 1 - b₀.evalWire ι x (mWire i j)) ι x
    (fun b' j hp' hs' => by
      have hsub := AlgBuilder.emitOneSub_spec hs' (mWire i j) ι x
      refine ⟨hsub.1, by omega, hsub.2.2.1, ?_, ?_⟩
      · rw [hsub.2.2.2.1, hp'.evalWire_eq (hm_lt i j)]
      · rw [hsub.2.2.2.2, hp'.wireDeg_eq (hm_lt i j)]; exact hm_deg i j)
    (List.finRange n) b hp0 hs
  obtain ⟨hp1, hl1, h2l1, hlt1, hmap1, hd1⟩ := h1
  rw [List.length_finRange] at hl1 h2l1
  set s1 := emitListWires (fun b' j => b'.emitOneSub (mWire i j)) (List.finRange n) b
  have hs1 : s1.1.Seeded := hs.mono hp1
  have h2 := AlgBuilder.emitProd_spec s1.2 hs1 hlt1 ι x
  obtain ⟨hp2, hl2, hlt2, hev2, hd2⟩ := h2
  set s2 := s1.1.emitProd s1.2
  have h3 := AlgBuilder.emitOneSub_spec (hs1.mono hp2) s2.2 ι x
  obtain ⟨hp3, hl3, hlt3, hev3, hd3⟩ := h3
  set s3 := s2.1.emitOneSub s2.2
  have hp03 : b₀.IsPrefix s3.1 := hp0.trans (hp1.trans (hp2.trans hp3))
  have hs3 : s3.1.Seeded := (hs1.mono hp2).mono hp3
  have h4 := emitListWires_spec b₀ (fun b' (p : Fin n × Fin n) =>
      let pm := b'.emitMul (mWire i p.1) (mWire i p.2); pm.1.emitOneSub pm.2) 3 2
    (fun p => 1 - b₀.evalWire ι x (mWire i p.1) * b₀.evalWire ι x (mWire i p.2)) ι x
    (fun b' p hp' hs' => by
      have hm := b'.emitMul_spec (mWire i p.1) (mWire i p.2) ι x
      have hsub := AlgBuilder.emitOneSub_spec (hs'.mono hm.1)
        (b'.emitMul (mWire i p.1) (mWire i p.2)).2 ι x
      dsimp only
      refine ⟨hm.1.trans hsub.1, by omega, hsub.2.2.1, ?_, ?_⟩
      · rw [hsub.2.2.2.1, hm.2.2.2.1, hp'.evalWire_eq (hm_lt i p.1), hp'.evalWire_eq (hm_lt i p.2)]
      · rw [hsub.2.2.2.2, hm.2.2.2.2, hp'.wireDeg_eq (hm_lt i p.1), hp'.wireDeg_eq (hm_lt i p.2)]
        have := hm_deg i p.1; have := hm_deg i p.2; omega)
    (strictPairs n) s3.1 hp03 hs3
  obtain ⟨hp4, hl4, h2l4, hlt4, hmap4, hd4⟩ := h4
  set s4 := emitListWires (fun b' (p : Fin n × Fin n) =>
      let pm := b'.emitMul (mWire i p.1) (mWire i p.2); pm.1.emitOneSub pm.2) (strictPairs n) s3.1
  have hs4 : s4.1.Seeded := hs3.mono hp4
  have h5 := AlgBuilder.emitProd_spec s4.2 hs4 hlt4 ι x
  obtain ⟨hp5, hl5, hlt5, hev5, hd5⟩ := h5
  set s5 := s4.1.emitProd s4.2
  have h6 := s5.1.emitMul_spec s3.2 s5.2 ι x
  obtain ⟨hp6, hl6, hlt6, hev6, hd6⟩ := h6
  have hsp_le := strictPairs_length_le n
  refine ⟨hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))), ?_, hlt6, ?_, ?_⟩
  · have hmul : (strictPairs n).length * 3 + (strictPairs n).length ≤ 4 * n * n := by nlinarith
    omega
  · rw [hev6, (hp4.trans hp5).evalWire_eq hlt3, hev3, hev2, hmap1, list_finRange_prod_eq,
      hev5, hmap4]
  · rw [hd6, (hp4.trans hp5).wireDeg_eq hlt3, hd3]
    have hda : s2.1.wireDeg s2.2 ≤ n * 1 := by rw [← h2l1]; exact hd2 1 hd1
    have hdb : s5.1.wireDeg s5.2 ≤ (strictPairs n).length * 2 := by rw [← h2l4]; exact hd5 2 hd4
    nlinarith

private def emitColHit {R : Type} {N : Nat} (n : Nat) (mWire : Fin n → Fin n → Nat)
    (b : AlgBuilder R N) (j : Fin n) : AlgBuilder R N × Nat :=
  let s1 := emitListWires (fun b' i => b'.emitOneSub (mWire i j)) (List.finRange n) b
  let s2 := s1.1.emitProd s1.2
  s2.1.emitOneSub s2.2

private def emitPermCheck {R : Type} {N : Nat} (n : Nat) (mWire : Fin n → Fin n → Nat)
    (b : AlgBuilder R N) : AlgBuilder R N × Nat :=
  let s1 := emitListWires (emitRowOne n mWire) (List.finRange n) b
  let s2 := s1.1.emitProd s1.2
  let s3 := emitListWires (emitColHit n mWire) (List.finRange n) s2.1
  let s4 := s3.1.emitProd s3.2
  s4.1.emitMul s2.2 s4.2

private theorem emitPermCheck_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (n : Nat)
    (mWire : Fin n → Fin n → Nat) (b : AlgBuilder R N) (hs : b.Seeded)
    (hm_lt : ∀ r c : Fin n, mWire r c < b.gates.length)
    (hm_deg : ∀ r c : Fin n, b.wireDeg (mWire r c) ≤ 1)
    (ι : R →+* S) (x : Fin N → S) :
    let res := emitPermCheck n mWire b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 4 * n ^ 3 + 6 * n ^ 2 + 7 * n + 1 ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 =
      (∏ i : Fin n, (1 - ∏ j : Fin n, (1 - b.evalWire ι x (mWire i j))) *
          ((strictPairs n).map fun p =>
            1 - b.evalWire ι x (mWire i p.1) * b.evalWire ι x (mWire i p.2)).prod) *
        (∏ j : Fin n, (1 - ∏ i : Fin n, (1 - b.evalWire ι x (mWire i j)))) ∧
    res.1.wireDeg res.2 ≤ 2 * n ^ 3 + 2 * n ^ 2 := by
  dsimp only [emitPermCheck]
  have h1 := emitListWires_spec b (emitRowOne n mWire) (4 * n * n + 3 * n + 3) (2 * n * n + n)
    (fun i => (1 - ∏ j : Fin n, (1 - b.evalWire ι x (mWire i j))) *
      ((strictPairs n).map fun p =>
        1 - b.evalWire ι x (mWire i p.1) * b.evalWire ι x (mWire i p.2)).prod)
    ι x
    (fun b' i hp' hs' => emitRowOne_spec n mWire b b' hp' hs' hm_lt hm_deg ι x i)
    (List.finRange n) b (AlgBuilder.IsPrefix.refl b) hs
  obtain ⟨hp1, hl1, h2l1, hlt1, hmap1, hd1⟩ := h1
  rw [List.length_finRange] at hl1 h2l1
  have h2 := AlgBuilder.emitProd_spec _ (hs.mono hp1) hlt1 ι x
  obtain ⟨hp2, hl2, hlt2, hev2, hd2⟩ := h2
  have hp12 := hp1.trans hp2
  have hs12 := hs.mono hp12
  have hcolStep : ∀ (b' : AlgBuilder R N) (j : Fin n), b.IsPrefix b' → b'.Seeded →
      b'.IsPrefix (emitColHit n mWire b' j).1 ∧
      (emitColHit n mWire b' j).1.gates.length ≤ b'.gates.length + (3 * n + 2) ∧
      (emitColHit n mWire b' j).2 < (emitColHit n mWire b' j).1.gates.length ∧
      (emitColHit n mWire b' j).1.evalWire ι x (emitColHit n mWire b' j).2 =
        1 - ∏ i : Fin n, (1 - b.evalWire ι x (mWire i j)) ∧
      (emitColHit n mWire b' j).1.wireDeg (emitColHit n mWire b' j).2 ≤ n := by
    intro b' j hp' hs'
    dsimp only [emitColHit]
    have hc1 := emitListWires_spec b (fun b'' i => b''.emitOneSub (mWire i j)) 2 1
      (fun i => 1 - b.evalWire ι x (mWire i j)) ι x
      (fun b'' i hp'' hs'' => by
        have hsub := AlgBuilder.emitOneSub_spec hs'' (mWire i j) ι x
        refine ⟨hsub.1, by omega, hsub.2.2.1, ?_, ?_⟩
        · rw [hsub.2.2.2.1, hp''.evalWire_eq (hm_lt i j)]
        · rw [hsub.2.2.2.2, hp''.wireDeg_eq (hm_lt i j)]; exact hm_deg i j)
      (List.finRange n) b' hp' hs'
    obtain ⟨hpc1, hlc1, h2lc1, hltc1, hmapc1, hdc1⟩ := hc1
    rw [List.length_finRange] at hlc1 h2lc1
    set sc1 := emitListWires (fun b'' i => b''.emitOneSub (mWire i j)) (List.finRange n) b'
    have hc2 := AlgBuilder.emitProd_spec sc1.2 (hs'.mono hpc1) hltc1 ι x
    obtain ⟨hpc2, hlc2, hltc2, hevc2, hdc2⟩ := hc2
    set sc2 := sc1.1.emitProd sc1.2
    have hc3 := AlgBuilder.emitOneSub_spec ((hs'.mono hpc1).mono hpc2) sc2.2 ι x
    obtain ⟨hpc3, hlc3, hltc3, hevc3, hdc3⟩ := hc3
    refine ⟨hpc1.trans (hpc2.trans hpc3), by rw [hlc3, hlc2, h2lc1]; omega, hltc3, ?_, ?_⟩
    · rw [hevc3, hevc2, hmapc1, list_finRange_prod_eq]
    · rw [hdc3]; have := hdc2 1 hdc1; rw [h2lc1, Nat.mul_one] at this; exact this
  set s1 := emitListWires (emitRowOne n mWire) (List.finRange n) b
  set s2 := s1.1.emitProd s1.2
  have h3 := emitListWires_spec b (emitColHit n mWire) (3 * n + 2) n
    (fun j => 1 - ∏ i : Fin n, (1 - b.evalWire ι x (mWire i j))) ι x hcolStep
    (List.finRange n) s2.1 hp12 hs12
  obtain ⟨hp3, hl3, h2l3, hlt3, hmap3, hd3⟩ := h3
  rw [List.length_finRange] at hl3 h2l3
  set s3 := emitListWires (emitColHit n mWire) (List.finRange n) s2.1
  have h4 := AlgBuilder.emitProd_spec s3.2 (hs12.mono hp3) hlt3 ι x
  obtain ⟨hp4, hl4, hlt4, hev4, hd4⟩ := h4
  set s4 := s3.1.emitProd s3.2
  have h5 := s4.1.emitMul_spec s2.2 s4.2 ι x
  obtain ⟨hp5, hl5, hlt5, hev5, hd5⟩ := h5
  refine ⟨hp12.trans (hp3.trans (hp4.trans hp5)), ?_, hlt5, ?_, ?_⟩
  · have hring : n * (4 * n * n + 3 * n + 3) + n + n * (3 * n + 2) + n + 1 =
        4 * n ^ 3 + 6 * n ^ 2 + 7 * n + 1 := by ring
    rw [hl5, hl4, h2l3]; omega
  · rw [hev5, (hp3.trans hp4).evalWire_eq hlt2, hev2, hmap1, list_finRange_prod_eq,
      hev4, hmap3, list_finRange_prod_eq]
  · rw [hd5, (hp3.trans hp4).wireDeg_eq hlt2]
    have hda := hd2 (2 * n * n + n) hd1
    have hdb := hd4 n hd3
    rw [h2l1] at hda; rw [h2l3] at hdb
    have hring : n * (2 * n * n + n) + n * n = 2 * n ^ 3 + 2 * n ^ 2 := by ring
    omega

private def boolMatOfAssign {n : Nat} (e : Fin (n * n) → Bool) (i j : Fin n) : Bool :=
  e (flatMatIdx i j)

private def isPermBoolMat {n : Nat} (e : Fin (n * n) → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, boolMatOfAssign e i j = decide (j = σ i)

private instance instDecidableIsPermBoolMat {n : Nat} (e : Fin (n * n) → Bool) :
    Decidable (isPermBoolMat e) := by
  unfold isPermBoolMat; infer_instance

private theorem emitPermCheck_eval_bool {S : Type} [CommRing S] {n : Nat}
    (e : Fin (n * n) → Bool) :
    let m (i j : Fin n) : S := if boolMatOfAssign e i j then 1 else 0
    (∏ i : Fin n, (1 - ∏ j : Fin n, (1 - m i j)) *
        ((strictPairs n).map fun p => 1 - m i p.1 * m i p.2).prod) *
      (∏ j : Fin n, (1 - ∏ i : Fin n, (1 - m i j))) =
      if isPermBoolMat e then 1 else 0 := by
  intro m
  by_cases hp : isPermBoolMat e
  · rw [ite_eq_left hp]; obtain ⟨σ, hσ⟩ := hp
    have hm : ∀ i j : Fin n, m i j = if j = σ i then 1 else 0 := fun i j => by
      dsimp only [m]; rw [hσ i j]; by_cases h : j = σ i <;> simp [h]
    have hrow : ∀ i : Fin n, (1 - ∏ j : Fin n, (1 - m i j)) *
        ((strictPairs n).map fun p => 1 - m i p.1 * m i p.2).prod = 1 := fun i => by
      have hz : (∏ j : Fin n, (1 - m i j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (σ i)) (by rw [hm, ite_eq_left rfl, sub_self])
      have hp1 : ((strictPairs n).map fun p => 1 - m i p.1 * m i p.2).prod = 1 := by
        apply List.prod_eq_one; intro z hz'
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hz'
        have hlt : p.1.val < p.2.val := mem_strictPairs.mp hp'
        have hne : p.1 ≠ p.2 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        rw [hm, hm]; split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hne
        · simp
        · simp
        · simp
      rw [hz, sub_zero, hp1, mul_one]
    have hcol : ∀ j : Fin n, (1 - ∏ i : Fin n, (1 - m i j)) = 1 := fun j => by
      have hz : (∏ i : Fin n, (1 - m i j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (σ.symm j))
          (by rw [hm, Equiv.apply_symm_apply, ite_eq_left rfl, sub_self])
      rw [hz, sub_zero]
    rw [Finset.prod_eq_one fun i _ => hrow i, Finset.prod_eq_one fun j _ => hcol j, mul_one]
  · rw [ite_eq_right hp]
    by_cases hall1 : ∀ i : Fin n, ∃! j : Fin n, boolMatOfAssign e i j = true
    · choose f hf using hall1
      have hnsurj : ¬ Function.Surjective f := by
        intro hsurj
        have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj, hsurj⟩
        apply hp; refine ⟨σ, fun i j => ?_⟩
        by_cases hj : j = σ i
        · subst hj; change boolMatOfAssign e i (f i) = decide (f i = f i); rw [(hf i).1]; simp
        · simp only [hj, decide_false]
          cases hb : boolMatOfAssign e i j with
          | false => rfl
          | true => exact absurd ((hf i).2 j hb) hj
      unfold Function.Surjective at hnsurj; push Not at hnsurj
      obtain ⟨j₀, hj₀⟩ := hnsurj
      have hc0 : (1 - ∏ i : Fin n, (1 - m i j₀)) = 0 := by
        have hprod1 : (∏ i : Fin n, (1 - m i j₀)) = 1 := Finset.prod_eq_one fun i _ => by
          have hfalse : boolMatOfAssign e i j₀ = false := by
            cases hb : boolMatOfAssign e i j₀ with
            | false => rfl
            | true => exact absurd ((hf i).2 j₀ hb).symm (hj₀ i)
          simp [m, hfalse]
        rw [hprod1, sub_self]
      have hcol0 : (∏ j : Fin n, (1 - ∏ i : Fin n, (1 - m i j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hc0
      rw [hcol0, mul_zero]
    · push Not at hall1; obtain ⟨i₀, hi₀⟩ := hall1
      have hr0 : (1 - ∏ j : Fin n, (1 - m i₀ j)) *
          ((strictPairs n).map fun p => 1 - m i₀ p.1 * m i₀ p.2).prod = 0 := by
        by_cases hex : ∃ j : Fin n, boolMatOfAssign e i₀ j = true
        · obtain ⟨j₁, hj₁⟩ := hex
          have hex2 : ∃ j₂ : Fin n, boolMatOfAssign e i₀ j₂ = true ∧ j₂ ≠ j₁ := by
            by_contra hnone; push Not at hnone
            exact hi₀ ⟨j₁, hj₁, hnone⟩
          obtain ⟨j₂, hj₂, hne⟩ := hex2
          have hp0 : ((strictPairs n).map fun p => 1 - m i₀ p.1 * m i₀ p.2).prod = 0 := by
            by_cases hlt : j₁.val < j₂.val
            · exact List.prod_eq_zero (List.mem_map.mpr ⟨(j₁, j₂), mem_strictPairs.mpr hlt, by
                simp [m, hj₁, hj₂]⟩)
            · have hlt2 : j₂.val < j₁.val := by
                have hne' : j₂.val ≠ j₁.val := fun h => hne (Fin.ext h)
                omega
              exact List.prod_eq_zero (List.mem_map.mpr ⟨(j₂, j₁), mem_strictPairs.mpr hlt2, by
                simp [m, hj₁, hj₂]⟩)
          rw [hp0, mul_zero]
        · push Not at hex
          have hprod1 : (∏ j : Fin n, (1 - m i₀ j)) = 1 := Finset.prod_eq_one fun j _ => by
            have hf : boolMatOfAssign e i₀ j = false := Bool.eq_false_iff.mpr (hex j)
            simp [m, hf]
          rw [hprod1, sub_self, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hr0, zero_mul]

private def finModOfMul {n : Nat} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.isLt)⟩

private def emitMatMul {R : Type} {N : Nat} (n : Nat)
    (aW bW : Fin n → Fin n → Nat) (b : AlgBuilder R N) :
    AlgBuilder R N × (Fin n → Fin n → Nat) :=
  let res := emitFinWires (n * n) (fun b' idx =>
    let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
    let j : Fin n := finModOfMul idx
    let s1 := emitListWires (fun b'' t => b''.emitMul (aW i t) (bW t j)) (List.finRange n) b'
    s1.1.emitSum s1.2) b
  (res.1, fun i j => res.2 (flatMatIdx i j))

private theorem emitMatMul_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (n : Nat)
    (aW bW : Fin n → Fin n → Nat) (Da Db : Nat) (b : AlgBuilder R N) (hs : b.Seeded)
    (ha_lt : ∀ i j : Fin n, aW i j < b.gates.length)
    (hb_lt : ∀ i j : Fin n, bW i j < b.gates.length)
    (ha_deg : ∀ i j : Fin n, b.wireDeg (aW i j) ≤ Da)
    (hb_deg : ∀ i j : Fin n, b.wireDeg (bW i j) ≤ Db)
    (ι : R →+* S) (x : Fin N → S) :
    let res := emitMatMul n aW bW b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * n * n * n ∧
    (∀ i j : Fin n, res.2 i j < res.1.gates.length) ∧
    (∀ i j : Fin n, res.1.evalWire ι x (res.2 i j) =
      ∑ t : Fin n, b.evalWire ι x (aW i t) * b.evalWire ι x (bW t j)) ∧
    ∀ i j : Fin n, res.1.wireDeg (res.2 i j) ≤ Da + Db := by
  dsimp only [emitMatMul]
  have h := emitFinWires_spec (n * n) b (fun b' idx =>
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      let s1 := emitListWires (fun b'' t => b''.emitMul (aW i t) (bW t j)) (List.finRange n) b'
      s1.1.emitSum s1.2) (2 * n) (Da + Db)
    (fun idx =>
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      ∑ t : Fin n, b.evalWire ι x (aW i t) * b.evalWire ι x (bW t j))
    ι x
    (fun b' idx hp' hs' => by
      dsimp only
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      have h1 := emitListWires_spec b (fun b'' t => b''.emitMul (aW i t) (bW t j)) 1 (Da + Db)
        (fun t => b.evalWire ι x (aW i t) * b.evalWire ι x (bW t j)) ι x
        (fun b'' t hp'' _ => by
          have hm := b''.emitMul_spec (aW i t) (bW t j) ι x
          refine ⟨hm.1, by omega, hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, hp''.evalWire_eq (ha_lt i t), hp''.evalWire_eq (hb_lt t j)]
          · rw [hm.2.2.2.2, hp''.wireDeg_eq (ha_lt i t), hp''.wireDeg_eq (hb_lt t j)]
            have := ha_deg i t; have := hb_deg t j; omega)
        (List.finRange n) b' hp' hs'
      obtain ⟨hp1, hl1, h2l1, hlt1, hmap1, hd1⟩ := h1
      rw [List.length_finRange] at hl1 h2l1
      have h2 := AlgBuilder.emitSum_spec _ (hs'.mono hp1) hlt1 ι x
      obtain ⟨hp2, hl2, hlt2, hev2, hd2⟩ := h2
      refine ⟨hp1.trans hp2, by rw [hl2, h2l1]; omega, hlt2, ?_, hd2 (Da + Db) hd1⟩
      rw [hev2, hmap1, list_finRange_sum_eq])
    b (AlgBuilder.IsPrefix.refl b) hs
  obtain ⟨hp, hl, hlt, hev, hdeg⟩ := h
  refine ⟨hp, by nlinarith, fun i j => hlt (flatMatIdx i j), fun i j => ?_, fun i j => hdeg (flatMatIdx i j)⟩
  rw [hev (flatMatIdx i j)]
  have hn : 0 < n := by have := i.isLt; omega
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hi : (⟨(flatMatIdx i j).val / n, Nat.div_lt_of_lt_mul (flatMatIdx i j).isLt⟩ : Fin n) = i :=
    Fin.ext hdiv
  have hj : finModOfMul (flatMatIdx i j) = j := Fin.ext hmod
  simp only [hi, hj]

private def emitMatPowTower {R : Type} {N : Nat} (n : Nat) (mWire : Fin n → Fin n → Nat) :
    Nat → AlgBuilder R N → AlgBuilder R N × List (Fin n → Fin n → Nat)
  | 0, b => (b, [])
  | 1, b => (b, [mWire])
  | r + 2, b =>
      let prev := emitMatPowTower n mWire (r + 1) b
      let lastM := prev.2.getLastD mWire
      let next := emitMatMul n lastM mWire prev.1
      (next.1, prev.2 ++ [next.2])

private theorem list_getLastD_eq_getD {α : Type} (xs : List α) (d : α) (k : Nat)
    (hlen : xs.length = k + 1) : xs.getLastD d = xs.getD k d := by
  induction xs generalizing k d with
  | nil => simp at hlen
  | cons a tl ih =>
      cases tl with
      | nil =>
          simp at hlen; subst hlen; rfl
      | cons b tl' =>
          have hk : 1 ≤ k := by simp at hlen; omega
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          change (b :: tl').getLastD a = (b :: tl').getD k' d
          rw [ih a k' (by simp at hlen ⊢; omega)]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp at hlen ⊢; omega), Option.getD_some, Option.getD_some]

private theorem emitMatPowTower_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (n : Nat)
    (mWire : Fin n → Fin n → Nat) (b₀ : AlgBuilder R N) (hs₀ : b₀.Seeded)
    (hm_lt : ∀ i j : Fin n, mWire i j < b₀.gates.length)
    (hm_deg : ∀ i j : Fin n, b₀.wireDeg (mWire i j) ≤ 1)
    (ι : R →+* S) (x : Fin N → S) :
    ∀ (k : Nat),
      let res := emitMatPowTower n mWire k b₀
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + 2 * k * n * n * n ∧
      res.2.length = k ∧
      (∀ (r : Nat), r < k → ∀ (i j : Fin n),
        (res.2.getD r (fun _ _ => 0)) i j < res.1.gates.length ∧
        res.1.wireDeg ((res.2.getD r (fun _ _ => 0)) i j) ≤ r + 1 ∧
        ∀ (σ : Equiv.Perm (Fin n)),
          (∀ a c : Fin n, b₀.evalWire ι x (mWire a c) = if c = σ a then 1 else 0) →
          res.1.evalWire ι x ((res.2.getD r (fun _ _ => 0)) i j) =
            if j = (σ ^ (r + 1)) i then 1 else 0) := by
  intro k; induction k with
  | zero =>
      exact ⟨AlgBuilder.IsPrefix.refl b₀, by simp [emitMatPowTower], rfl,
        fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ k ih =>
      cases k with
      | zero =>
          refine ⟨AlgBuilder.IsPrefix.refl b₀, by simp [emitMatPowTower], rfl, fun r hr i j => ?_⟩
          have hr0 : r = 0 := by omega
          subst hr0; dsimp only [emitMatPowTower, List.getD_cons_zero]
          refine ⟨hm_lt i j, hm_deg i j, fun σ hperm => ?_⟩
          rw [pow_one]; exact hperm i j
      | succ r0 =>
          dsimp only [emitMatPowTower]
          obtain ⟨hp, hl, hlen, hspec⟩ := ih
          set prev := emitMatPowTower n mWire (r0 + 1) b₀
          set lastM := prev.2.getLastD mWire
          have hlast_eq : lastM = prev.2.getD r0 (fun _ _ => 0) := by
            have h1 := list_getLastD_eq_getD prev.2 mWire r0 hlen
            have h2 : prev.2.getD r0 mWire = prev.2.getD r0 (fun _ _ => 0) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
            exact h1.trans h2
          have hlast_sp := fun i j => hspec r0 (Nat.lt_succ_self r0) i j
          have hmul := emitMatMul_spec n lastM mWire (r0 + 1) 1 prev.1 (hs₀.mono hp)
            (fun i j => by rw [hlast_eq]; exact (hlast_sp i j).1)
            (fun i j => Nat.lt_of_lt_of_le (hm_lt i j) hp.length_le)
            (fun i j => by rw [hlast_eq]; exact (hlast_sp i j).2.1)
            (fun i j => by rw [hp.wireDeg_eq (hm_lt i j)]; exact hm_deg i j)
            ι x
          obtain ⟨hpm, hlm, hltm, hevm, hdm⟩ := hmul
          refine ⟨hp.trans hpm, ?_, by simp [hlen], fun r hr i j => ?_⟩
          · have hl' : prev.1.gates.length ≤ b₀.gates.length + 2 * (r0 + 1) * n * n * n := hl
            have hring : 2 * (r0 + 1 + 1) * n * n * n = 2 * (r0 + 1) * n * n * n + 2 * n * n * n := by ring
            omega
          · by_cases hlt : r < r0 + 1
            · have hget : (prev.2 ++ [(emitMatMul n lastM mWire prev.1).2]).getD r (fun _ _ => 0) =
                  prev.2.getD r (fun _ _ => 0) := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega)]
              rw [hget]
              have hsp := hspec r hlt i j
              exact ⟨Nat.lt_of_lt_of_le hsp.1 hpm.length_le,
                by rw [hpm.wireDeg_eq hsp.1]; exact hsp.2.1,
                fun σ hperm => by rw [hpm.evalWire_eq hsp.1]; exact hsp.2.2 σ hperm⟩
            · have hreq : r = r0 + 1 := by omega
              subst hreq
              have hget : (prev.2 ++ [(emitMatMul n lastM mWire prev.1).2]).getD (r0 + 1)
                  (fun _ _ => 0) = (emitMatMul n lastM mWire prev.1).2 := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by omega : prev.2.length ≤ r0 + 1), hlen, Nat.sub_self]
                rfl
              rw [hget]
              refine ⟨hltm i j, hdm i j, fun σ hperm => ?_⟩
              rw [hevm i j]
              have hterm : ∀ t : Fin n, prev.1.evalWire ι x (lastM i t) * prev.1.evalWire ι x (mWire t j) =
                  if t = (σ ^ (r0 + 1)) i ∧ j = σ t then 1 else 0 := fun t => by
                rw [hlast_eq, (hlast_sp i t).2.2 σ hperm, hp.evalWire_eq (hm_lt t j), hperm t j]
                by_cases ht : t = (σ ^ (r0 + 1)) i <;> by_cases hj : j = σ t <;> simp [ht, hj]
              simp_rw [hterm]
              rw [Finset.sum_eq_single ((σ ^ (r0 + 1)) i)]
              · rw [show (σ ^ (r0 + 1 + 1)) i = σ ((σ ^ (r0 + 1)) i) by rw [pow_succ', Equiv.Perm.mul_apply]]
                simp
              · intro t _ hne; rw [ite_eq_right (fun h => hne h.1)]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot

private def emitAvoidK {R : Type} {N : Nat} (k n : Nat)
    (pows : List (Fin n → Fin n → Nat)) (b : AlgBuilder R N) : AlgBuilder R N × Nat :=
  let s1 := emitListWires (fun b' (i : Fin n) =>
    let sPre := emitListWires (fun b'' (r : Fin (k - 1)) =>
      b''.emitOneSub ((pows.getD r.val (fun _ _ => 0)) i i)) (List.finRange (k - 1)) b'
    let sP := sPre.1.emitProd sPre.2
    let sM := sP.1.emitMul ((pows.getD (k - 1) (fun _ _ => 0)) i i) sP.2
    sM.1.emitOneSub sM.2) (List.finRange n) b
  s1.1.emitProd s1.2

private theorem emitAvoidK_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} (k n : Nat)
    (hk : 1 ≤ k) (pows : List (Fin n → Fin n → Nat)) (b : AlgBuilder R N) (hs : b.Seeded)
    (hlt : ∀ (r : Nat), r < k → ∀ (i : Fin n), (pows.getD r (fun _ _ => 0)) i i < b.gates.length)
    (hdeg : ∀ (r : Nat), r < k → ∀ (i : Fin n), b.wireDeg ((pows.getD r (fun _ _ => 0)) i i) ≤ r + 1)
    (ι : R →+* S) (x : Fin N → S) :
    let res := emitAvoidK k n pows b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + n * (3 * k + 4) ∧
    res.2 < res.1.gates.length ∧
    res.1.wireDeg res.2 ≤ n * (k * k + k) ∧
    ∀ (σ : Equiv.Perm (Fin n)),
      (∀ (r : Nat), r < k → ∀ (i : Fin n),
        b.evalWire ι x ((pows.getD r (fun _ _ => 0)) i i) = if i = (σ ^ (r + 1)) i then 1 else 0) →
      res.1.evalWire ι x res.2 = if hasCycleOfLen k σ then 0 else 1 := by
  dsimp only [emitAvoidK]
  have hstep : ∀ (b' : AlgBuilder R N) (i : Fin n), b.IsPrefix b' → b'.Seeded →
      let sPre := emitListWires (fun b'' (r : Fin (k - 1)) =>
        b''.emitOneSub ((pows.getD r.val (fun _ _ => 0)) i i)) (List.finRange (k - 1)) b'
      let sP := sPre.1.emitProd sPre.2
      let sM := sP.1.emitMul ((pows.getD (k - 1) (fun _ _ => 0)) i i) sP.2
      let sO := sM.1.emitOneSub sM.2
      b'.IsPrefix sO.1 ∧ sO.1.gates.length ≤ b'.gates.length + (3 * k + 3) ∧
      sO.2 < sO.1.gates.length ∧
      sO.1.evalWire ι x sO.2 =
        1 - b.evalWire ι x ((pows.getD (k - 1) (fun _ _ => 0)) i i) *
          ∏ r : Fin (k - 1), (1 - b.evalWire ι x ((pows.getD r.val (fun _ _ => 0)) i i)) ∧
      sO.1.wireDeg sO.2 ≤ k * k + k := by
    intro b' i hp' hs'
    have hpre := emitListWires_spec b (fun b'' (r : Fin (k - 1)) =>
        b''.emitOneSub ((pows.getD r.val (fun _ _ => 0)) i i)) 2 k
      (fun r => 1 - b.evalWire ι x ((pows.getD r.val (fun _ _ => 0)) i i)) ι x
      (fun b'' r hp'' hs'' => by
        have hrk : r.val < k := by omega
        have hsub := AlgBuilder.emitOneSub_spec hs'' ((pows.getD r.val (fun _ _ => 0)) i i) ι x
        refine ⟨hsub.1, by omega, hsub.2.2.1, ?_, ?_⟩
        · rw [hsub.2.2.2.1, hp''.evalWire_eq (hlt r.val hrk i)]
        · rw [hsub.2.2.2.2, hp''.wireDeg_eq (hlt r.val hrk i)]
          have := hdeg r.val hrk i; omega)
      (List.finRange (k - 1)) b' hp' hs'
    obtain ⟨hpp, hlp, h2lp, hltp, hmapp, hdp⟩ := hpre
    rw [List.length_finRange] at hlp h2lp
    set sPre := emitListWires (fun b'' (r : Fin (k - 1)) =>
      b''.emitOneSub ((pows.getD r.val (fun _ _ => 0)) i i)) (List.finRange (k - 1)) b'
    have hP := AlgBuilder.emitProd_spec sPre.2 (hs'.mono hpp) hltp ι x
    obtain ⟨hpP, hlP, hltP, hevP, hdP⟩ := hP
    set sP := sPre.1.emitProd sPre.2
    have hM := sP.1.emitMul_spec ((pows.getD (k - 1) (fun _ _ => 0)) i i) sP.2 ι x
    obtain ⟨hpM, hlM, hltM, hevM, hdM⟩ := hM
    set sM := sP.1.emitMul ((pows.getD (k - 1) (fun _ _ => 0)) i i) sP.2
    have hO := AlgBuilder.emitOneSub_spec (((hs'.mono hpp).mono hpP).mono hpM) sM.2 ι x
    obtain ⟨hpO, hlO, hltO, hevO, hdO⟩ := hO
    have hk1 : k - 1 < k := by omega
    refine ⟨hpp.trans (hpP.trans (hpM.trans hpO)), by rw [hlO, hlM, hlP, h2lp]; omega, hltO, ?_, ?_⟩
    · rw [hevO, hevM, (hp'.trans (hpp.trans hpP)).evalWire_eq (hlt (k - 1) hk1 i),
        hevP, hmapp, list_finRange_prod_eq]
    · rw [hdO, hdM, (hp'.trans (hpp.trans hpP)).wireDeg_eq (hlt (k - 1) hk1 i)]
      have hd1 := hdeg (k - 1) hk1 i
      have hd2 := hdP k hdp; rw [h2lp] at hd2
      have hsq : (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
  have h1 := emitListWires_spec b (fun b' (i : Fin n) =>
      let sPre := emitListWires (fun b'' (r : Fin (k - 1)) =>
        b''.emitOneSub ((pows.getD r.val (fun _ _ => 0)) i i)) (List.finRange (k - 1)) b'
      let sP := sPre.1.emitProd sPre.2
      let sM := sP.1.emitMul ((pows.getD (k - 1) (fun _ _ => 0)) i i) sP.2
      sM.1.emitOneSub sM.2) (3 * k + 3) (k * k + k)
    (fun i => 1 - b.evalWire ι x ((pows.getD (k - 1) (fun _ _ => 0)) i i) *
      ∏ r : Fin (k - 1), (1 - b.evalWire ι x ((pows.getD r.val (fun _ _ => 0)) i i)))
    ι x hstep (List.finRange n) b (AlgBuilder.IsPrefix.refl b) hs
  obtain ⟨hp1, hl1, h2l1, hlt1, hmap1, hd1⟩ := h1
  rw [List.length_finRange] at hl1 h2l1
  have h2 := AlgBuilder.emitProd_spec _ (hs.mono hp1) hlt1 ι x
  obtain ⟨hp2, hl2, hlt2, hev2, hd2⟩ := h2
  refine ⟨hp1.trans hp2, ?_, hlt2, ?_, fun σ hpow => ?_⟩
  · have hring : n * (3 * k + 3) + n = n * (3 * k + 4) := by ring
    rw [hl2, h2l1]; omega
  · have := hd2 (k * k + k) hd1; rw [h2l1] at this; exact this
  · rw [hev2, hmap1, list_finRange_prod_eq]
    have hfac : ∀ i : Fin n, 1 - b.evalWire ι x ((pows.getD (k - 1) (fun _ _ => 0)) i i) *
        ∏ r : Fin (k - 1), (1 - b.evalWire ι x ((pows.getD r.val (fun _ _ => 0)) i i)) =
        if (σ ^ k) i = i ∧ ∀ r : Nat, 1 ≤ r → r < k → (σ ^ r) i ≠ i then 0 else 1 := fun i => by
      rw [hpow (k - 1) (by omega) i, show k - 1 + 1 = k by omega]
      by_cases hki : (σ ^ k) i = i
      · rw [ite_eq_left hki.symm, one_mul]
        by_cases hall : ∀ r : Nat, 1 ≤ r → r < k → (σ ^ r) i ≠ i
        · rw [ite_eq_left ⟨hki, hall⟩]
          have hp1' : (∏ r : Fin (k - 1), (1 - b.evalWire ι x ((pows.getD r.val (fun _ _ => 0)) i i))) = 1 :=
            Finset.prod_eq_one fun r _ => by
              rw [hpow r.val (by omega) i, ite_eq_right (fun h => hall (r.val + 1) (by omega) (by omega) h.symm),
                sub_zero]
          rw [hp1', sub_self]
        · rw [ite_eq_right (fun h => hall h.2)]
          push Not at hall; obtain ⟨r, hr1, hrk, hreq⟩ := hall
          have hp0' : (∏ r' : Fin (k - 1), (1 - b.evalWire ι x ((pows.getD r'.val (fun _ _ => 0)) i i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin (k - 1))) (by
              rw [hpow (r - 1) (by omega) i, show r - 1 + 1 = r by omega, ite_eq_left hreq.symm, sub_self])
          rw [hp0', sub_zero]
      · rw [ite_eq_right (fun h => hki h.symm), zero_mul, sub_zero, ite_eq_right (fun h => hki h.1)]
    simp_rw [hfac]
    by_cases hc : hasCycleOfLen k σ = true
    · rw [ite_eq_left hc]
      obtain ⟨_, i₀, hi₀, hmin⟩ := (hasCycleOfLen_eq_true_iff k σ).mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_left ⟨hi₀, hmin⟩)
    · rw [ite_eq_right hc]
      refine Finset.prod_eq_one fun i _ => ite_eq_right fun h =>
        hc ((hasCycleOfLen_eq_true_iff k σ).mpr ⟨by omega, i, h.1, h.2⟩)

/-- Verifier `AlgCircuit R (n * n + n * n)` for `Det^{≠ k}_n ∈ InVNP R` (`k ≥ 1`), combining
characteristic-free permutation check, matrix power tower `M^1..M^k`, `k`-cycle exclusion, and
embedded Bird determinant on `M ⊙ X`. -/
def detAvoidVerifierCircuit (R : Type) [CommRing R] (k n : Nat) : AlgCircuit R (n * n + n * n) :=
  let b0 := AlgBuilder.init R (n * n + n * n)
  let sX := emitFinWires (n * n) (fun b idx => b.emitVar ⟨idx.val, by omega⟩) b0
  let sM := emitFinWires (n * n) (fun b idx => b.emitVar ⟨n * n + idx.val, by omega⟩) sX.1
  let xW : Fin n → Fin n → Nat := fun i j => sX.2 (flatMatIdx i j)
  let mW : Fin n → Fin n → Nat := fun i j => sM.2 (flatMatIdx i j)
  let sPerm := emitPermCheck n mW sM.1
  let sPow := emitMatPowTower n mW k sPerm.1
  let sAv := emitAvoidK k n sPow.2 sPow.1
  let sH := emitFinWires (n * n) (fun b idx =>
    let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
    let j : Fin n := finModOfMul idx
    b.emitMul (mW i j) (xW i j)) sAv.1
  let sDet := sH.1.embedCircuit (arithDAGToAlgCircuit (birdDetDAG R n)) sH.2
  let sP1 := sDet.1.emitMul sPerm.2 sAv.2
  let sP2 := sP1.1.emitMul sP1.2 sDet.2
  sP2.1.toCircuit sP2.2

private theorem detAvoidVerifierCircuit_spec (R : Type) [CommRing R] (k n : Nat) (hk : 1 ≤ k)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (n * n) → S) (e : Fin (n * n) → Bool) :
    (detAvoidVerifierCircuit R k n).size ≤ (2 * k + 18) * (n + 2) ^ 4 ∧
    (detAvoidVerifierCircuit R k n).formalDegree ≤ (k * k + k + 8) * (n + 2) ^ 3 ∧
    (detAvoidVerifierCircuit R k n).evalHom ι (concatBoolWitness x e) =
      if hp : isPermBoolMat e then
        let σ := hp.choose
        if hasCycleOfLen k σ then 0 else
          ((σ.sign : Int) : S) * ∏ i : Fin n, x (flatMatIdx i (σ i))
      else 0 := by
  dsimp only [detAvoidVerifierCircuit]
  let y := concatBoolWitness x e
  have h0 := AlgBuilder.init_seeded R (n * n + n * n)
  set b0 := AlgBuilder.init R (n * n + n * n)
  have hX := emitFinWires_spec (n * n) b0
    (fun b idx => b.emitVar ⟨idx.val, by omega⟩) 1 1 (fun idx => x idx) ι y
    (fun b' idx _ _ => by
      have hv := b'.emitVar_spec ⟨idx.val, by omega⟩ ι y
      refine ⟨hv.1, by omega, hv.2.2.1, ?_, by omega⟩
      rw [hv.2.2.2.1]; dsimp [y, concatBoolWitness]; simp [idx.isLt])
    b0 (AlgBuilder.IsPrefix.refl _) h0.1
  set sX := emitFinWires (n * n) (fun b idx => b.emitVar ⟨idx.val, by omega⟩) b0
  have hM := emitFinWires_spec (n * n) sX.1
    (fun b idx => b.emitVar ⟨n * n + idx.val, by omega⟩) 1 1
    (fun idx => if e idx then (1 : S) else 0) ι y
    (fun b' idx _ _ => by
      have hv := b'.emitVar_spec ⟨n * n + idx.val, by omega⟩ ι y
      refine ⟨hv.1, by omega, hv.2.2.1, ?_, by omega⟩
      rw [hv.2.2.2.1]; dsimp [y, concatBoolWitness]
      have hge : ¬ n * n + idx.val < n * n := by omega
      simp [hge])
    sX.1 (AlgBuilder.IsPrefix.refl _) (h0.1.mono hX.1)
  set sM := emitFinWires (n * n) (fun b idx => b.emitVar ⟨n * n + idx.val, by omega⟩) sX.1
  set xW : Fin n → Fin n → Nat := fun i j => sX.2 (flatMatIdx i j)
  set mW : Fin n → Fin n → Nat := fun i j => sM.2 (flatMatIdx i j)
  have hsM : sM.1.Seeded := (h0.1.mono hX.1).mono hM.1
  have hPerm := emitPermCheck_spec n mW sM.1 hsM
    (fun i j => hM.2.2.1 (flatMatIdx i j)) (fun i j => hM.2.2.2.2 (flatMatIdx i j)) ι y
  set sPerm := emitPermCheck n mW sM.1
  have hsPerm : sPerm.1.Seeded := hsM.mono hPerm.1
  have hPow := emitMatPowTower_spec n mW sPerm.1 hsPerm
    (fun i j => Nat.lt_of_lt_of_le (hM.2.2.1 (flatMatIdx i j)) hPerm.1.length_le)
    (fun i j => by rw [hPerm.1.wireDeg_eq (hM.2.2.1 (flatMatIdx i j))]; exact hM.2.2.2.2 _)
    ι y k
  set sPow := emitMatPowTower n mW k sPerm.1
  have hsPow : sPow.1.Seeded := hsPerm.mono hPow.1
  have hAv := emitAvoidK_spec k n hk sPow.2 sPow.1 hsPow
    (fun r hr i => (hPow.2.2.2 r hr i i).1) (fun r hr i => (hPow.2.2.2 r hr i i).2.1) ι y
  set sAv := emitAvoidK k n sPow.2 sPow.1
  have hpX_Av : sX.1.IsPrefix sAv.1 := hM.1.trans (hPerm.1.trans (hPow.1.trans hAv.1))
  have hpM_Av : sM.1.IsPrefix sAv.1 := hPerm.1.trans (hPow.1.trans hAv.1)
  have hH := emitFinWires_spec (n * n) sAv.1 (fun b idx =>
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      b.emitMul (mW i j) (xW i j)) 1 2
    (fun idx => (if e idx then (1 : S) else 0) * x idx) ι y
    (fun b' idx hp' _ => by
      dsimp only
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      have hflat : flatMatIdx i j = idx := by
        apply Fin.ext; dsimp [flatMatIdx, i, j, finModOfMul]
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ idx.isLt)
        have hdm := Nat.div_add_mod idx.val n; rw [Nat.mul_comm] at hdm; exact hdm
      have hm := b'.emitMul_spec (mW i j) (xW i j) ι y
      refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, (hpM_Av.trans hp').evalWire_eq (hM.2.2.1 _),
          (hpX_Av.trans hp').evalWire_eq (hX.2.2.1 _), hM.2.2.2.1, hX.2.2.2.1, hflat]
      · rw [hm.2.2.2.2, (hpM_Av.trans hp').wireDeg_eq (hM.2.2.1 _),
          (hpX_Av.trans hp').wireDeg_eq (hX.2.2.1 _)]
        have := hM.2.2.2.2 (flatMatIdx i j); have := hX.2.2.2.2 (flatMatIdx i j); omega)
    sAv.1 (AlgBuilder.IsPrefix.refl _) (hsPow.mono hAv.1)
  set sH := emitFinWires (n * n) (fun b idx =>
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin n := finModOfMul idx
      b.emitMul (mW i j) (xW i j)) sAv.1
  have hDet := AlgBuilder.embedCircuit_spec ((hsPow.mono hAv.1).mono hH.1)
    (arithDAGToAlgCircuit (birdDetDAG R n)) sH.2 hH.2.2.1 ι y
  set sDet := sH.1.embedCircuit (arithDAGToAlgCircuit (birdDetDAG R n)) sH.2
  have hP1 := sDet.1.emitMul_spec sPerm.2 sAv.2 ι y
  set sP1 := sDet.1.emitMul sPerm.2 sAv.2
  have hP2 := sP1.1.emitMul_spec sP1.2 sDet.2 ι y
  set sP2 := sP1.1.emitMul sP1.2 sDet.2
  have hlenX : sX.1.gates.length ≤ 3 + n * n := by have h0l := h0.2; have := hX.2.1; omega
  have hlenM : sM.1.gates.length ≤ sX.1.gates.length + n * n := by have := hM.2.1; omega
  have hlenPerm : sPerm.1.gates.length ≤ sM.1.gates.length + 4 * n ^ 3 + 6 * n ^ 2 + 7 * n + 1 :=
    hPerm.2.1
  have hlenPow : sPow.1.gates.length ≤ sPerm.1.gates.length + 2 * k * n * n * n := hPow.2.1
  have hlenAv : sAv.1.gates.length ≤ sPow.1.gates.length + n * (3 * k + 4) := hAv.2.1
  have hlenH : sH.1.gates.length ≤ sAv.1.gates.length + n * n := by have := hH.2.1; omega
  refine ⟨?_, ?_, ?_⟩
  · have hBird := birdDetDAG_spec R n
    have hA2C := arithDAGToAlgCircuit_spec (birdDetDAG R n)
    have hng : (arithDAGToAlgCircuit (birdDetDAG R n)).numGates ≤ 4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2 := by
      have h1 := hA2C.2.1; unfold AlgCircuit.size at h1; unfold AlgCircuit.numGates
      have h2 := hBird.2.1; unfold ArithDAG.size at h2; omega
    unfold AlgCircuit.size AlgBuilder.toCircuit; dsimp only
    rw [hP2.2.1, hP1.2.1, hDet.2.1]
    have hsum_le : sH.1.gates.length + (arithDAGToAlgCircuit (birdDetDAG R n)).numGates + 1 + 1 + 1 ≤
        3 + n * n + n * n + (4 * n ^ 3 + 6 * n ^ 2 + 7 * n + 1) + 2 * k * n * n * n +
        n * (3 * k + 4) + n * n + (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) + 3 := by omega
    have hpoly : 3 + n * n + n * n + (4 * n ^ 3 + 6 * n ^ 2 + 7 * n + 1) + 2 * k * n * n * n +
        n * (3 * k + 4) + n * n + (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) + 3 ≤
        (2 * k + 18) * (n + 2) ^ 4 := by
      clear * - k n
      have h1 : n * n ≤ (n + 2) ^ 4 := by nlinarith
      have h2 : n ^ 3 ≤ (n + 2) ^ 4 := by nlinarith
      have h3 : n ^ 4 ≤ (n + 2) ^ 4 := by nlinarith
      have hk1 : 2 * k * n * n * n + 3 * k * n ≤ 2 * k * (n + 2) ^ 4 := by
        have : 2 * n * n * n + 3 * n ≤ 2 * (n + 2) ^ 4 := by nlinarith
        nlinarith
      have hrest : 4 * n ^ 4 + 9 * n ^ 3 + 10 * n ^ 2 + 11 * n + 9 ≤ 18 * (n + 2) ^ 4 := by nlinarith
      have hsplit : (2 * k + 18) * (n + 2) ^ 4 = 2 * k * (n + 2) ^ 4 + 18 * (n + 2) ^ 4 := by ring
      nlinarith
    exact hsum_le.trans hpoly
  · rw [AlgBuilder.formalDegree_toCircuit, hP2.2.2.2.2, hP1.1.wireDeg_eq hDet.2.2.1, hP1.2.2.2.2,
      (hPow.1.trans (hAv.1.trans (hH.1.trans hDet.1))).wireDeg_eq hPerm.2.2.1,
      (hH.1.trans hDet.1).wireDeg_eq hAv.2.2.1]
    have hdDet : sDet.1.wireDeg sDet.2 ≤ 2 * n := by
      have h1 := hDet.2.2.2.2 2 hH.2.2.2.2
      rw [(arithDAGToAlgCircuit_spec (birdDetDAG R n)).2.2.1] at h1
      have h2 := (birdDetDAG_spec R n).2.2.1
      clear * - h1 h2; nlinarith
    have hdPerm := hPerm.2.2.2.2
    have hdAv := hAv.2.2.2.1
    have htot : (2 * n ^ 3 + 2 * n ^ 2) + n * (k * k + k) + 2 * n ≤ (k * k + k + 8) * (n + 2) ^ 3 := by
      clear * - k n
      have h1 : n ≤ (n + 2) ^ 3 := by rw [pow_succ, pow_succ, pow_one]; nlinarith
      have h2 : n * (k * k + k) ≤ (k * k + k) * (n + 2) ^ 3 := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
      have h3 : 2 * n ^ 3 + 2 * n ^ 2 + 2 * n ≤ 8 * (n + 2) ^ 3 := by nlinarith
      have h4 : (k * k + k + 8) * (n + 2) ^ 3 = (k * k + k) * (n + 2) ^ 3 + 8 * (n + 2) ^ 3 := by ring
      omega
    omega
  · rw [AlgBuilder.evalHom_toCircuit, hP2.2.2.2.1, hP1.1.evalWire_eq hDet.2.2.1, hP1.2.2.2.1,
      (hPow.1.trans (hAv.1.trans (hH.1.trans hDet.1))).evalWire_eq hPerm.2.2.1,
      (hH.1.trans hDet.1).evalWire_eq hAv.2.2.1]
    have hPermVal : sPerm.1.evalWire ι y sPerm.2 = if isPermBoolMat e then 1 else 0 := by
      rw [hPerm.2.2.2.1]
      have hm_eq : ∀ i j : Fin n, sM.1.evalWire ι y (mW i j) =
          if boolMatOfAssign e i j then 1 else 0 := fun i j => hM.2.2.2.1 (flatMatIdx i j)
      simp_rw [hm_eq]; exact emitPermCheck_eval_bool e
    rw [hPermVal]
    by_cases hp : isPermBoolMat e
    · rw [dite_eq_left hp, ite_eq_left hp, one_mul]
      set σ := hp.choose
      have hσ : ∀ i j : Fin n, boolMatOfAssign e i j = decide (j = σ i) := hp.choose_spec
      have hpermM : ∀ i j : Fin n, sPerm.1.evalWire ι y (mW i j) = if j = σ i then 1 else 0 := fun i j => by
        rw [hPerm.1.evalWire_eq (hM.2.2.1 (flatMatIdx i j)), hM.2.2.2.1 (flatMatIdx i j)]
        change (if boolMatOfAssign e i j then (1 : S) else 0) = _
        rw [hσ i j]; by_cases h : j = σ i <;> simp [h]
      have hAvVal : sAv.1.evalWire ι y sAv.2 = if hasCycleOfLen k σ then 0 else 1 :=
        hAv.2.2.2.2 σ fun r hr i => (hPow.2.2.2 r hr i i).2.2 σ hpermM
      rw [hAvVal]
      by_cases hc : hasCycleOfLen k σ = true
      · rw [ite_eq_left hc, ite_eq_left hc, zero_mul]
      · rw [ite_eq_right hc, ite_eq_right hc, one_mul, hDet.2.2.2.1,
          (arithDAGToAlgCircuit_spec (birdDetDAG R n)).2.2.2.1]
        let H : Matrix (Fin n) (Fin n) S :=
          Matrix.of fun i j => (if j = σ i then (1 : S) else 0) * x (flatMatIdx i j)
        have hflatH : (fun v => sH.1.evalWire ι y (sH.2 v)) = flatMat H := by
          cases n with
          | zero => funext v; exact v.elim0
          | succ n' =>
              funext v; rw [hH.2.2.2.1 v]
              dsimp only [flatMat, H, Matrix.of_apply]
              let i : Fin (n' + 1) := ⟨v.val / (n' + 1), Nat.div_lt_of_lt_mul v.isLt⟩
              let j : Fin (n' + 1) := ⟨v.val % (n' + 1), Nat.mod_lt _ (Nat.succ_pos n')⟩
              have hv_eq : flatMatIdx i j = v := by
                apply Fin.ext; dsimp [flatMatIdx, i, j]
                have hdm := Nat.div_add_mod v.val (n' + 1); rw [Nat.mul_comm] at hdm; exact hdm
              have hev := hσ i j
              dsimp only [boolMatOfAssign] at hev; rw [hv_eq] at hev
              change (if e v then (1 : S) else 0) * x v =
                (if j = σ i then (1 : S) else 0) * x (flatMatIdx i j)
              rw [hev, hv_eq]; by_cases h : j = σ i <;> simp [h]
        rw [hflatH, (birdDetDAG_spec R n).2.2.2 ι H, ← Matrix.det_transpose H, Matrix.det_apply]
        rw [Finset.sum_eq_single σ]
        · rw [Units.smul_def, zsmul_eq_mul]; congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          change H i (σ i) = x (flatMatIdx i (σ i))
          simp [H]
        · intro τ _ hne
          have hex : ∃ i : Fin n, τ i ≠ σ i := by
            by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          rw [Units.smul_def, zsmul_eq_mul]
          have hp0 : (∏ i : Fin n, H.transpose (τ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              change H i₀ (τ i₀) = 0; simp [H, hi₀])
          rw [hp0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ σ) hnot
    · rw [dite_eq_right hp, ite_eq_right hp, zero_mul, zero_mul]

/-- **Membership `Det^{≠ k}_n ∈ VNP` (`detAvoidFamily_inVNP`):**
For every commutative ring `[CommRing R]` (including characteristic `2`) and every `k ≥ 1`,
the `k`-cycle-avoiding determinant family belongs to Valiant's class `InVNP R`. -/
theorem detAvoidFamily_inVNP (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) :
    InVNP R (detAvoidFamily R k) := by
  refine ⟨⟨1, 2, fun n => by dsimp [detAvoidFamily]; nlinarith⟩,
    fun n => n * n, fun n => detAvoidVerifierCircuit R k n,
    2 * k + 18, 4, k * k + k + 8, 3,
    ⟨1, 2, fun n => by nlinarith⟩,
    fun n => (detAvoidVerifierCircuit_spec R k n hk (RingHom.id R) (fun _ => 0) (fun _ => false)).1,
    fun n => (detAvoidVerifierCircuit_spec R k n hk (RingHom.id R) (fun _ => 0) (fun _ => false)).2.1,
    fun {S} _ ι n x => ?_⟩
  dsimp only [detAvoidFamily, detAvoidEval]
  rw [allAssignments_sum_eq_finset_sum]
  have heval := fun e => (detAvoidVerifierCircuit_spec R k n hk ι x e).2.2
  simp_rw [heval]
  let permAssign (σ : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
    fun idx =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ idx.isLt)
      decide ((⟨idx.val % n, Nat.mod_lt _ hn⟩ : Fin n) = σ ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩)
  have hpa_spec : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      boolMatOfAssign (permAssign σ) i j = decide (j = σ i) := fun σ i j => by
    dsimp only [boolMatOfAssign, permAssign, flatMatIdx]
    have hn : 0 < n := by have := i.isLt; omega
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hi : (⟨(i.val * n + j.val) / n, Nat.div_lt_of_lt_mul (flatMatIdx i j).isLt⟩ : Fin n) = i :=
      Fin.ext hdiv
    have hj : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    simp only [hi, hj]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun e : Fin (n * n) → Bool => isPermBoolMat e))]
  · refine Finset.sum_bij (fun σ _ => permAssign σ)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, hpa_spec σ⟩⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun i => by
        have h1 := congrFun h (flatMatIdx i (σ₁ i))
        change boolMatOfAssign (permAssign σ₁) i (σ₁ i) = boolMatOfAssign (permAssign σ₂) i (σ₁ i) at h1
        rw [hpa_spec σ₁, hpa_spec σ₂] at h1
        simpa using h1.symm)
      (fun e he => by
        obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp he).2
        refine ⟨σ, Finset.mem_univ _, funext fun idx => ?_⟩
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Nat.not_lt_zero _ idx.isLt)
        let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
        let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
        have hidx : flatMatIdx i j = idx := by
          apply Fin.ext; dsimp [flatMatIdx, i, j]
          have hdm := Nat.div_add_mod idx.val n; rw [Nat.mul_comm] at hdm; exact hdm
        rw [← hidx]; exact (hpa_spec σ i j).trans (hσ i j).symm)
      (fun σ _ => by
        have hp : isPermBoolMat (permAssign σ) := ⟨σ, hpa_spec σ⟩
        rw [dite_eq_left hp]
        have hσ_eq : hp.choose = σ := Equiv.ext fun i => by
          have h1 := hp.choose_spec i (σ i)
          rw [hpa_spec σ i (σ i)] at h1
          have h2 : σ i = hp.choose i := by simpa using h1
          exact h2.symm
        rw [hσ_eq]; rfl)
  · intro e _ hnot
    have hnp : ¬ isPermBoolMat e := fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    rw [dite_eq_right hnp]


/-- **Unconditional `VNP`-Completeness of `Det^{≠ k}_n` (`k ≥ 2`) Over Every Commutative Ring
(`cl24_detAvoid_vnp_complete`, Chaugule–Limaye Theorem 2):**
For every `k ≥ 2` and every commutative ring `[CommRing R]`, the `k`-cycle-avoiding determinant
family `Det^{≠ k}_n` is `VNP`-complete under Valiant `p`-projections. -/
theorem cl24_detAvoid_vnp_complete (R : Type) [CommRing R] (k : Nat) (hk : 2 ≤ k) :
    IsVNPComplete R (detAvoidFamily R k) :=
  ⟨detAvoidFamily_inVNP R k (by omega), cl24_detAvoid_vnp_hard R k hk⟩

/-- **Characteristic-`2` `VNP`-Completeness Corollary (`cl24_detAvoid_vnp_complete_zmod2`):**
Specializes `cl24_detAvoid_vnp_complete` to `ZMod 2`, establishing that `Det^{≠ k}_n` (`k ≥ 2`)
remains unconditionally `VNP`-complete even in characteristic `2` (in sharp contrast to
`Perm_n = Det_n` over `ZMod 2`). -/
theorem cl24_detAvoid_vnp_complete_zmod2 (k : Nat) (hk : 2 ≤ k) :
    IsVNPComplete (ZMod 2) (detAvoidFamily (ZMod 2) k) :=
  cl24_detAvoid_vnp_complete (ZMod 2) k hk

/-! ## Section 2: Computable `decide` Witnesses, Refutations, & Cross-Module Synthesis -/

/-- **Computable `decide` Arithmetic, Sign, Rosette, & Characteristic-`2` Witnesses
(`cl24_computable_decide_witnesses`):**
Kernel-checked finite computations exercising the core algebraic mechanisms across `Int`, `Nat`,
and `ZMod 2`:
1. Tropical `ε`-valuation minimum and shift witness (`min (-2) (-1) = -2`, shift `+2`, separating
   leading `-2` terms from higher `-1` terms);
2. Repaired rosette length `occ + k + 1 > k` across `(occ, k) ∈ {(0, 2), (1, 2), (0, 3), (2, 3)}`
   contrasted against the insufficient `occ + 2 = k` collision at `(occ = 0, k = 2)`;
3. Partial-iff gadget `H_k` vertex counts `2k - 1 > k` (`k = 2, 3`) and Mode 5a/5b weight-product
   matching `(-1) * (-1) = 1 * 1` over both `Int` and `ZMod 2`;
4. Exact rosette sign-parity identity `(-1)^(m - c) = (-1)^(m + c)` for `c ≤ m = 2` and odd-`m`
   parity contrast `(-1 : Int)^1 ≠ 1`;
5. Concrete `2 × 2` cycle-avoiding determinant evaluations over `Int` and `ZMod 2` demonstrating
   `Det^{≠ 1}(I₂) = 0 ≠ 1 = Det^{≠ 0}(I₂)` and `Det^{≠ 2}(J₂) = 1 ≠ 0 = Det^{≠ 0}(J₂)` over
   `ZMod 2`. -/
theorem cl24_computable_decide_witnesses :
    ((min (-2 : Int) (-1) = -2 ∧ (-2 : Int) + 2 = 0 ∧ (-1 : Int) + 2 = 1) ∧
      (0 + 2 + 1 > 2 ∧ 1 + 2 + 1 > 2 ∧ 0 + 3 + 1 > 3 ∧ 2 + 3 + 1 > 3 ∧ 0 + 2 = 2)) ∧
    ((2 * 2 - 1 > 2 ∧ 2 * 3 - 1 > 3) ∧
      ((-1 : Int) * (-1) = (1 : Int) * 1 ∧ (-1 : ZMod 2) * (-1) = (1 : ZMod 2) * 1)) ∧
    (((-1 : Int) ^ (2 - 0) = (-1 : Int) ^ (2 + 0) ∧
      (-1 : Int) ^ (2 - 1) = (-1 : Int) ^ (2 + 1) ∧
      (-1 : Int) ^ (2 - 2) = (-1 : Int) ^ (2 + 2) ∧
      (-1 : Int) ^ (1 : Nat) ≠ 1) ∧
      (detAvoidEval 0 2 (Matrix.of ![![(1 : Int), 0], ![0, 1]]) = 1 ∧
       detAvoidEval 1 2 (Matrix.of ![![(1 : Int), 0], ![0, 1]]) = 0 ∧
       detAvoidEval 0 2 (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]]) = 0 ∧
       detAvoidEval 2 2 (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]]) = 1)) := by
  decide

/-- **Bundled Proof-Level Refutations & Sharpness Witnesses (`cl24_refutation_and_sharpness_atlas`):**
Collects every formal counterexample, guard theorem, and strict separation across the monotone
border-valuation and hierarchy modules:
1. `cl24_e1_alg12_refutation_and_repair`: explicit `KMonoCirc (PosLaurent ℤ) 2` witness refuting
   unshifted constant rescaling and proving tropical `ε`-valuation rescaling repair;
2. `cl24_e7_packWitness_dead_literal_counterexample`: dead-literal `y_0 (1 - y_0)` witness showing
   arbitrary poles on unsatisfied literal products escape unguarded literal border closure;
3. `cl24_e7_packWitness_realizable_guard`: exact realizability guard restoring equivalence;
4. `cl24_e8_zero_target_witness`: zero-target `f_0 = 0` border-closure safeguard;
5. `cl24_strict_monotone_border_hierarchy`: strict separations `mVF ⊊ mVBP ⊊ mVP ⊊ mVNP` together
   with closure collapse `\overline{C} = C` across all four monotone classes. -/
theorem cl24_refutation_and_sharpness_atlas :
    type_of% @cl24_e1_alg12_refutation_and_repair ∧
    type_of% @cl24_e7_packWitness_dead_literal_counterexample ∧
    type_of% @cl24_e7_packWitness_realizable_guard.{0} ∧
    type_of% @cl24_e8_zero_target_witness ∧
    type_of% @cl24_strict_monotone_border_hierarchy :=
  ⟨cl24_e1_alg12_refutation_and_repair,
   cl24_e7_packWitness_dead_literal_counterexample,
   @cl24_e7_packWitness_realizable_guard.{0},
   @cl24_e8_zero_target_witness,
   cl24_strict_monotone_border_hierarchy⟩

/-- **Cross-Module Algebraic Complexity Synthesis (`cl24_monotone_and_det_cross_module_synthesis`):**
Unites the four algebraic complexity pillars across `PNP`:
1. **Monotone Border Closures & Inclusion Chain (`CL24` Core 1 & Core 2):** unconditional
   `\overline{mVF} = mVF`, `\overline{mVBP} = mVBP`, `\overline{mVP} = mVP`,
   `\overline{mVNP} = mVNP`, guarded literal closure, inclusion chain, and strict integer hierarchy;
2. **Existing Monotone & Valiant Bridges (`MonotoneAlgebraicCore`,
   `MonotoneHomomorphismHierarchyCore`, `WeaklySkewAndABPEquivCore`,
   `MultDisjointCircuitEquivCore`):** `imvf_subset_imvbp`, `imvbp_subset_imvp`, `mvp_subset_vp`,
   `mvp_subset_mvnp`, `inVPws_iff_inVBP`, `inVP_subset_inVPmd`, `inVPmd_iff_inVP`, and
   `cl24_valiant_and_malod_portier_hierarchy`;
3. **Cycle-Avoiding Determinant Regime Transition (`k = 0`, `k = 1`, `k ≥ 2`):**
   `Det^{≠ 0} = Det` (`detAvoidFamily_zero_eq_det`), `Det^{≠ 1}` `VBP`-completeness
   (`cl24_lem7_detAvoid_one_vbp_complete`), and `Det^{≠ k}` (`k ≥ 2`) `VNP`-completeness over every
   commutative ring (`cl24_detAvoid_vnp_complete`) and over `ZMod 2`
   (`cl24_detAvoid_vnp_complete_zmod2`). -/
theorem cl24_monotone_and_det_cross_module_synthesis :
    (type_of% @cl24_mVF_eq_mVFBar.{0} ∧
      type_of% @cl24_mVBP_eq_mVBPBar.{0} ∧
      type_of% @cl24_mVP_eq_mVPBar.{0} ∧
      type_of% @cl24_mVNP_eq_mVNPBar.{0} ∧
      type_of% @cl24_mVNPLit_eq_mVNPLitBar_guarded.{0} ∧
      type_of% @cl24_monotone_closure_inclusion_chain.{0} ∧
      type_of% @cl24_strict_monotone_border_hierarchy) ∧
    (type_of% @PNP.MonotoneHomomorphismHierarchyCore.imvf_subset_imvbp ∧
      type_of% @PNP.MonotoneHomomorphismHierarchyCore.imvbp_subset_imvp ∧
      type_of% @PNP.MonotoneAlgebraicCore.mvp_subset_vp ∧
      type_of% @PNP.MonotoneAlgebraicCore.mvp_subset_mvnp ∧
      type_of% @inVPws_iff_inVBP ∧
      type_of% @inVP_subset_inVPmd ∧
      type_of% @inVPmd_iff_inVP ∧
      type_of% @cl24_valiant_and_malod_portier_hierarchy) ∧
    (type_of% @detAvoidFamily_zero_eq_det ∧
      type_of% @detAvoidFamily_one_inVBP ∧
      type_of% @cl24_lem7_detAvoid_one_vbp_complete ∧
      type_of% @detAvoidFamily_inVNP ∧
      type_of% @cl24_detAvoid_vnp_hard ∧
      type_of% @cl24_detAvoid_vnp_complete ∧
      type_of% @cl24_detAvoid_vnp_complete_zmod2) :=
  ⟨⟨@cl24_mVF_eq_mVFBar.{0},
    @cl24_mVBP_eq_mVBPBar.{0},
    @cl24_mVP_eq_mVPBar.{0},
    @cl24_mVNP_eq_mVNPBar.{0},
    @cl24_mVNPLit_eq_mVNPLitBar_guarded.{0},
    @cl24_monotone_closure_inclusion_chain.{0},
    cl24_strict_monotone_border_hierarchy⟩,
   ⟨@PNP.MonotoneHomomorphismHierarchyCore.imvf_subset_imvbp,
    @PNP.MonotoneHomomorphismHierarchyCore.imvbp_subset_imvp,
    @PNP.MonotoneAlgebraicCore.mvp_subset_vp,
    @PNP.MonotoneAlgebraicCore.mvp_subset_mvnp,
    @inVPws_iff_inVBP,
    @inVP_subset_inVPmd,
    @inVPmd_iff_inVP,
    @cl24_valiant_and_malod_portier_hierarchy⟩,
   ⟨@detAvoidFamily_zero_eq_det,
    @detAvoidFamily_one_inVBP,
    @cl24_lem7_detAvoid_one_vbp_complete,
    @detAvoidFamily_inVNP,
    @cl24_detAvoid_vnp_hard,
    @cl24_detAvoid_vnp_complete,
    @cl24_detAvoid_vnp_complete_zmod2⟩⟩

/-! ## Section 3: Unconditional Peano-Free Master Package (`CL24MonotoneClosureAndDetPackage`) -/

/-- **Unconditional Peano-Free Master Package (`CL24MonotoneClosureAndDetPackage`):**
Bundles every core theorem across all four `CL24` modules: tropical `ε`-valuation rescaling and
positive Laurent border characterization, all four monotone closure collapses and parse-tree `ABP`
reduction (`Core 1`), the strict monotone border hierarchy, uniform simple `ABP` compilation, and
`Det^{≠ 1}` `VBP`-completeness (`Core 2`), `Det^{≠ k}` (`k ≥ 2`) `VNP`-hardness over every
commutative ring (`Core 3`), and `Det^{≠ k} ∈ VNP`, full `VNP`-completeness (including `ZMod 2`),
`decide` witnesses, formal refutations, and cross-module synthesis (`Atlas`). -/
structure CL24MonotoneClosureAndDetPackage : Prop where
  -- Core 1: Positive Laurent cone & tropical valuation algebra.
  tropical_valuation_core :
    type_of% @isPosLaurent_iff_eventually_nonneg.{0} ∧
    type_of% @val_add.{0} ∧
    type_of% @val_mul.{0} ∧
    type_of% @polyVal_add.{0} ∧
    type_of% @polyVal_mul.{0} ∧
    type_of% @borderApprox_dichotomy.{0}
  -- Core 1: Unconditional monotone border closure collapses (`mVF`, `mVBP`, `mVP`, `mVNP`).
  monotone_border_closures :
    type_of% @cl24_mVF_eq_mVFBar.{0} ∧
    type_of% @cl24_mVBP_eq_mVBPBar.{0} ∧
    type_of% @cl24_mVP_eq_mVPBar.{0} ∧
    type_of% @cl24_mVNP_eq_mVNPBar.{0}
  -- Core 1 & Core 3: Parse-tree `ABP` reduction & uniform-simple `VNP` compilation.
  parse_tree_and_uniform_abp :
    type_of% @mdDAG_evalWires_eq_sum_parseTrees ∧
    type_of% @parseTreeABP_spec ∧
    type_of% @abpToUniformSimple_spec ∧
    type_of% @inVNP_exists_uniformSimpleABP
  -- Core 2: Inclusion chain, guarded literal closure, integer transfers, & strict hierarchy.
  monotone_hierarchy_and_transfers :
    type_of% @cl24_monotone_closure_inclusion_chain.{0} ∧
    type_of% @cl24_mVNPLit_eq_mVNPLitBar_guarded.{0} ∧
    type_of% @inMVF_iff_inKMVF_int ∧
    type_of% @inMVBP_iff_inKMVBP_int ∧
    type_of% @inMVP_iff_inKMVP_int ∧
    type_of% @inMVNP_iff_inKMVNPLit_int ∧
    type_of% @cl24_strict_monotone_border_hierarchy
  -- Core 2: `Det^{≠ 0} = Det` and `Det^{≠ 1}` `VBP`-completeness (`Lemma 7`).
  detAvoid_zero_and_one :
    type_of% @detAvoidFamily_zero_eq_det ∧
    type_of% @detAvoidFamily_one_inVBP ∧
    type_of% @lem7_detAvoid_one_eq_evalRing ∧
    type_of% @cl24_lem7_detAvoid_one_vbp_complete
  -- Core 3 & Atlas Section 1: Characteristic-free `Det^{≠ k}` (`k ≥ 2`) `VNP`-completeness.
  detAvoid_vnp_completeness :
    type_of% @detAvoidFamily_inVNP ∧
    type_of% @cl24_detAvoid_vnp_hard ∧
    type_of% @cl24_detAvoid_vnp_complete ∧
    type_of% @cl24_detAvoid_vnp_complete_zmod2
  -- Atlas Section 2: `decide` witnesses, refutations, & cross-module synthesis.
  witnesses_refutations_and_synthesis :
    type_of% @cl24_computable_decide_witnesses ∧
    type_of% @cl24_refutation_and_sharpness_atlas ∧
    type_of% @cl24_monotone_and_det_cross_module_synthesis

/-- **Unconditional Peano-Free Grand Atlas (`cl24_monotone_closure_and_det_grand_atlas`):**
Witnesses `CL24MonotoneClosureAndDetPackage` unconditionally with zero black boxes and zero Peano
consistency assumptions. -/
theorem cl24_monotone_closure_and_det_grand_atlas : CL24MonotoneClosureAndDetPackage where
  tropical_valuation_core :=
    ⟨@isPosLaurent_iff_eventually_nonneg.{0}, @val_add.{0}, @val_mul.{0},
     @polyVal_add.{0}, @polyVal_mul.{0}, @borderApprox_dichotomy.{0}⟩
  monotone_border_closures :=
    ⟨@cl24_mVF_eq_mVFBar.{0}, @cl24_mVBP_eq_mVBPBar.{0}, @cl24_mVP_eq_mVPBar.{0}, @cl24_mVNP_eq_mVNPBar.{0}⟩
  parse_tree_and_uniform_abp :=
    ⟨@mdDAG_evalWires_eq_sum_parseTrees, @parseTreeABP_spec,
     @abpToUniformSimple_spec, @inVNP_exists_uniformSimpleABP⟩
  monotone_hierarchy_and_transfers :=
    ⟨@cl24_monotone_closure_inclusion_chain.{0}, @cl24_mVNPLit_eq_mVNPLitBar_guarded.{0},
     @inMVF_iff_inKMVF_int, @inMVBP_iff_inKMVBP_int, @inMVP_iff_inKMVP_int,
     @inMVNP_iff_inKMVNPLit_int, cl24_strict_monotone_border_hierarchy⟩
  detAvoid_zero_and_one :=
    ⟨@detAvoidFamily_zero_eq_det, @detAvoidFamily_one_inVBP,
     @lem7_detAvoid_one_eq_evalRing, @cl24_lem7_detAvoid_one_vbp_complete⟩
  detAvoid_vnp_completeness :=
    ⟨@detAvoidFamily_inVNP, @cl24_detAvoid_vnp_hard,
     @cl24_detAvoid_vnp_complete, @cl24_detAvoid_vnp_complete_zmod2⟩
  witnesses_refutations_and_synthesis :=
    ⟨cl24_computable_decide_witnesses,
     cl24_refutation_and_sharpness_atlas,
     cl24_monotone_and_det_cross_module_synthesis⟩

/-! ## Section 4: `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Four-Barrier Synthesis -/

section Type0AndBarriers

private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]; cases wordBitBool idx w <;> rfl

-- Decides whether a 2-bit cycle length `k` and 2-bit rosette length `ℓ` avoid a `k`-cycle (`2 ≤ k ∧ k < ℓ`).
private def rosetteLengthGuardLeaf (acc : Nat) : Bool :=
  let k : Nat := (acc / 4) % 4
  let ell : Nat := acc % 4
  decide (2 ≤ k ∧ k < ell)

-- Decides whether a 2-bit forbidden cycle length `k` and 2-bit occurrence bound `m` satisfy the
-- `VNP`-completeness regime (`2 ≤ k ∧ k < m + k + 1`).
private def detAvoidCompletenessGuardLeaf (acc : Nat) : Bool :=
  let k : Nat := (acc / 4) % 4
  let m : Nat := acc % 4
  decide (2 ≤ k ∧ k < m + k + 1)

/-- Constructive `Type 0` Boolean decider on `Word` checking the rosette cycle-avoidance guard
`2 ≤ k ∧ k < ℓ` on two 2-bit fields `[k_hi, k_lo, ℓ_hi, ℓ_lo]`, accepting the repaired rosette
length `ℓ = occ + k + 1` (`ℓ = 3` at `k = 2, occ = 0`) and rejecting the colliding length `ℓ = 2`
at `k = 2`. -/
def cl24RosetteLengthGuardBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree rosetteLengthGuardLeaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` checking the `Det^{≠ k}_n` `VNP`-completeness
threshold (`2 ≤ k` with repaired rosette length `occ + k + 1 > k`) on `[k_hi, k_lo, m_hi, m_lo]`,
separating `k = 0, 1` (`VBP`) from `k ≥ 2` (`VNP`-complete). -/
def cl24DetAvoidCompletenessGuardBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree detAvoidCompletenessGuardLeaf 0 4 0 w

/-- Kernel-checked exact agreement of `cl24RosetteLengthGuardBitWord` and
`cl24DetAvoidCompletenessGuardBitWord` across all `16` four-bit inputs, with explicit witnesses for
repaired `(k = 2, ℓ = 3)`, colliding `(k = 2, ℓ = 2)`, `VNP`-complete `(k = 2, m = 0)`, and
`VBP`-complete `(k = 1, m = 2)`. -/
theorem cl24_type0_words_exact (b₀ b₁ b₂ b₃ : Bool) :
    let u0 : Nat := (if b₀ then 2 else 0) + (if b₁ then 1 else 0)
    let u1 : Nat := (if b₂ then 2 else 0) + (if b₃ then 1 else 0)
    cl24RosetteLengthGuardBitWord [b₀, b₁, b₂, b₃] = decide (2 ≤ u0 ∧ u0 < u1) ∧
    cl24DetAvoidCompletenessGuardBitWord [b₀, b₁, b₂, b₃] = decide (2 ≤ u0) ∧
    cl24RosetteLengthGuardBitWord [true, false, true, true] = true ∧
    cl24RosetteLengthGuardBitWord [true, false, true, false] = false ∧
    cl24DetAvoidCompletenessGuardBitWord [true, false, false, false] = true ∧
    cl24DetAvoidCompletenessGuardBitWord [false, true, true, false] = false := by
  revert b₀ b₁ b₂ b₃
  decide

/-- Both `cl24RosetteLengthGuardBitWord` and `cl24DetAvoidCompletenessGuardBitWord` belong
constructively to `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem cl24_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cl24RosetteLengthGuardBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [cl24RosetteLengthGuardBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [cl24RosetteLengthGuardBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cl24DetAvoidCompletenessGuardBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [cl24DetAvoidCompletenessGuardBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [cl24DetAvoidCompletenessGuardBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cl24RosetteLengthGuardBitWord w]) :=
    core_fourBitTree rosetteLengthGuardLeaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [cl24DetAvoidCompletenessGuardBitWord w]) :=
    core_fourBitTree detAvoidCompletenessGuardLeaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `CL24` + Algebraic Complexity + Peano-Free Four-Barrier Synthesis
(`cl24_and_peano_free_barriers_bridge`):**
Unites `CL24MonotoneClosureAndDetPackage`, computable `decide` witnesses, the cross-module monotone
and determinant synthesis, constructive `Type 0` clocked `BinaryMachine` deciders,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cl24_and_peano_free_barriers_bridge :
    CL24MonotoneClosureAndDetPackage ∧
    type_of% @cl24_computable_decide_witnesses ∧
    type_of% @cl24_monotone_and_det_cross_module_synthesis ∧
    type_of% @cl24_type0_words_exact ∧
    type_of% @cl24_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨cl24_monotone_closure_and_det_grand_atlas,
   cl24_computable_decide_witnesses,
   cl24_monotone_and_det_cross_module_synthesis,
   @cl24_type0_words_exact,
   cl24_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 5: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`cl24_monotone_closure_and_det_grand_capstone`):**
The sole theorem in the four-module `CL24` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional monotone
border-closure hierarchy and cycle-avoiding determinant completeness atlas with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cl24_monotone_closure_and_det_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CL24MonotoneClosureAndDetPackage ∧
    type_of% @cl24_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cl24_monotone_closure_and_det_grand_atlas,
   cl24_and_peano_free_barriers_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CL24MonotoneClosureAndDetAtlas
