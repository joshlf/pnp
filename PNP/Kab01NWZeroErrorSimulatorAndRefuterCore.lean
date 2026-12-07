/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kab01SmallCircuitEnumAndHardnessTestCore
import PNP.Nisan91AC0DesignCore
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kabanets (2001) Nisan–Wigderson Zero-Error `RP` Simulator & Refuter Core

Formalizes the Nisan–Wigderson combinatorial design generator `nwGen`, circuit-size hybrid
reconstruction (`kab01_nw_distinguisher_gives_approximator`), the hardness-test-guarded zero-error
`RP` simulator (`zeroErrSim`), unconditional zero-error soundness, and refuter-impossibility
theorems from Valentine Kabanets, *Easiness Assumptions and Hardness Tests: Trading Time for Zero
Error*, *Journal of Computer and System Sciences* 63(2):236–252 (2001,
`doi:10.1006/jcss.2001.1763`).

## Structure of this Module

1. **Nisan–Wigderson Design Generator & Explicit Polynomial Designs (`Section 1`):**
   Wraps `PNP.Nisan91AC0DesignCore.NisanDesign` as `NWDesign`, defines `nwGen D h z`, establishes
   block-restriction self-recovery (`nwGen_mergeSeed_self`), and proves existence of prime
   Reed–Solomon polynomial-graph designs `kab01_exists_poly_design` for all `(m, ℓ, a)`.

2. **Overlap Junta Lemma & NW Hybrid Circuit Reconstruction (`Section 2`):**
   Proves that after fixing seed bits outside `D.sets i`, every other output bit `j ≠ i` of
   `nwGen D h` depends on at most `a` coordinates of `x : Fin ℓ → Bool`, hence compiles to a
   `SmallCircuit ℓ (5 * 2 ^ a)` via `junta_circuit`. Combining with Yao's next-bit predictor
   (`yao_hybrid_next_bit_predictor`) and outside-bit averaging (`exists_fixed_outside_ge_prob`)
   yields `kab01_nw_distinguisher_gives_approximator` with exact reconstructed circuit size
   `nwReconSize m a s_M = (5 * 2 ^ a) * m + s_M + 1`, together with the fooling theorem
   `kab01_hard_truth_table_fools_circuits` and hitting-set theorem
   `kab01_hard_truth_table_hits_dense_circuits`.

3. **Zero-Error `RP` Simulator (`zeroErrSim`) & Unconditional Soundness (`Section 3`):**
   Defines `RPVerifier` and the computable simulator `zeroErrSim` (which runs `isHardTruthTable`
   first, aborts with `none` on non-hard seeds, and otherwise searches `nwGen D h z`). Proves
   unconditional zero false positives (`kab01_zeroErrSim_never_false_positive`), exact zero-error
   correctness on every non-aborting run (`kab01_zeroErrSim_zero_error_all_seeds`), explicit
   exponential abort-probability bounds (`kab01_zeroErrSim_abort_prob_bound`), and the complete
   non-vacuous `ZPP`-style existence guarantee (`kab01_zeroErrSim_zpp_guarantee`).

4. **Mistake-Finder / Refuter Impossibility & Hardness Extraction (`Section 4`):**
   Formalizes the refuter mistake event (`refuterFindsMistake`) and proves both unconditional
   refuter impossibility (`kab01_refuter_fails_unconditionally`) and contrapositive approximator
   extraction (`kab01_mistake_witnesses_approximator`).

5. **Zero-Error `BPP` Simulation, Simultaneous Fooling, & `k`-Trial Amplification (`Section 5`):**
   Defines `BPPVerifier` (two-sided error `≤ 1 / 3`) and `zeroErrBPPSim`, proves zero-error
   correctness on all non-aborting seeds when `6 * m * T ≤ 2 ^ ℓ`
   (`kab01_zeroErrBPPSim_zero_error_all_seeds`, `kab01_zeroErrBPPSim_zpp_guarantee`), simultaneous
   derandomization of all bounded-size verifiers by a single hard seed, and `k`-trial independent
   abort-probability amplification.
-/

namespace PNP.Kab01NWZeroErrorSimulatorAndRefuterCore

open scoped BigOperators
open PNP.Kab01SmallCircuitEnumAndHardnessTestCore
open PNP.Nisan91AC0DesignCore

/-! ## Section 1: Nisan–Wigderson Design Generator & Explicit Polynomial Designs -/

section NWGenerator

/-- Combinatorial `(ℓ, a)`-design of `m` subsets of `Fin t`, reused directly from
`PNP.Nisan91AC0DesignCore.NisanDesign`. -/
abbrev NWDesign (m t ℓ a : Nat) : Type := NisanDesign m t ℓ a

/-- Nisan–Wigderson pseudorandom generator `nwGen D h : {0, 1}^t → {0, 1}^m`: evaluates truth
table `h : TruthTable ℓ` on the `ℓ`-bit restriction of seed `z` to each design set `D.sets i`. -/
def nwGen {m t ℓ a : Nat} (D : NWDesign m t ℓ a) (h : TruthTable ℓ) (z : Fin t → Bool) :
    Fin m → Bool :=
  fun i => evalTT h (restrictBit (D.sets i) z)

/-- On seed `mergeSeed (D.sets i) z_out x`, output coordinate `i` of `nwGen D h` recovers
`evalTT h x` identically. -/
@[simp]
theorem nwGen_mergeSeed_self {m t ℓ a : Nat} (D : NWDesign m t ℓ a) (h : TruthTable ℓ)
    (i : Fin m) (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    nwGen D h (mergeSeed (D.sets i) z_out x) i = evalTT h x := by
  simp only [nwGen, restrictBit_mergeSeed (D.card_eq i)]

/-- `genProb G P` equals the uniform probability over seeds `z` of `P (G z)`. -/
theorem genProb_eq_unifProb_comp {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (P : (Fin m → Bool) → Bool) :
    genProb G P = unifProb (fun z : Fin t → Bool => P (G z)) :=
  rfl

/-- Agreement probability between `C.eval` and `evalTT h` equals `agreeCountTT C.truthTable h / 2^ℓ`. -/
theorem unifProb_agree_eq_agreeCountTT {ℓ s : Nat} (C : SmallCircuit ℓ s) (h : TruthTable ℓ) :
    unifProb (fun x : Fin ℓ → Bool => C.eval x == evalTT h x) =
      (agreeCountTT C.truthTable h : ℚ) / (2 ^ ℓ : ℚ) := by
  unfold unifProb
  congr 1
  have h1 : agreeCountTT C.truthTable h = agreeCountFn (evalTT C.truthTable) (evalTT h) :=
    agreeCountTT_eq_agreeCountFn C.truthTable h
  rw [h1]
  unfold agreeCountFn
  have hcard :
      ((Finset.univ : Finset (Fin ℓ → Bool)).filter
        (fun x => (C.eval x == evalTT h x) = true)).card =
      ((Finset.univ : Finset (Fin ℓ → Bool)).filter
        (fun x => (evalTT C.truthTable x == evalTT h x) = true)).card := by
    congr 1
    ext x
    simp
  exact_mod_cast hcard

/-- Explicit existence of an algebraic polynomial-graph `(ℓ, a)`-design over a prime field `ZMod q`
supporting any requested output length `m`, block size `ℓ`, and overlap `a`. -/
theorem kab01_exists_poly_design (m ℓ a : Nat) :
    ∃ (q : Nat) (_D : NWDesign m (q * q) ℓ a),
      Nat.Prime q ∧ ℓ ≤ q ∧ m ≤ q ^ (a + 1) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max ℓ m)
  have hℓ : ℓ ≤ q := le_trans (le_max_left ℓ m) hq_ge
  have hm_le_q : m ≤ q := le_trans (le_max_right ℓ m) hq_ge
  have hm_pow : m ≤ q ^ (a + 1) := by
    calc m ≤ q := hm_le_q
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (a + 1) := Nat.pow_le_pow_right hq_prime.pos (by omega)
  exact ⟨q, (polyDesign q ℓ a hq_prime hℓ).take hm_pow, hq_prime, hℓ, hm_pow⟩

end NWGenerator

/-! ## Section 2: Overlap Junta Lemma & NW Hybrid Circuit Reconstruction -/

section NWReconstruction

/-- Exact reconstructed circuit size in the Nisan–Wigderson hybrid reduction:
`m` lookup-table subcircuits of size `5 * 2^a` each, composed with the distinguisher of size
`s_M`, plus `1` gate for conditional output negation. -/
def nwReconSize (m a s_M : Nat) : Nat :=
  (5 * 2 ^ a) * m + s_M + 1

/-- The set of `x`-coordinate indices `k : Fin ℓ` whose mapped seed position in `D.sets i`
belongs to the overlapping block `D.sets j`. -/
def overlapCoords {m t ℓ a : Nat} (D : NWDesign m t ℓ a) (i j : Fin m) : Finset (Fin ℓ) :=
  (Finset.univ : Finset (Fin ℓ)).filter fun k =>
    (finsetElems (D.sets i))[k.val]'(by rw [finsetElems_length, D.card_eq i]; exact k.isLt) ∈
      D.sets j

/-- For distinct blocks `j ≠ i`, the number of `x`-coordinates affecting block `j` is at most
the design overlap parameter `a`. -/
theorem card_overlapCoords_le {m t ℓ a : Nat} (D : NWDesign m t ℓ a) {i j : Fin m} (hji : j ≠ i) :
    (overlapCoords D i j).card ≤ a := by
  have hlen : (finsetElems (D.sets i)).length = ℓ := by
    rw [finsetElems_length, D.card_eq i]
  have hnd : (finsetElems (D.sets i)).Nodup := finsetElems_nodup (D.sets i)
  have hcard_le_inter : (overlapCoords D i j).card ≤ (D.sets i ∩ D.sets j).card := by
    refine Finset.card_le_card_of_injOn
      (fun k : Fin ℓ => (finsetElems (D.sets i))[k.val]'(by omega)) ?_ ?_
    · intro k hk
      have hmem_j : (finsetElems (D.sets i))[k.val]'(by omega) ∈ D.sets j :=
        (Finset.mem_filter.mp hk).2
      have hmem_i : (finsetElems (D.sets i))[k.val]'(by omega) ∈ D.sets i := by
        have hmem_list : (finsetElems (D.sets i))[k.val]'(by omega) ∈ finsetElems (D.sets i) :=
          List.getElem_mem _
        simp only [finsetElems, List.mem_filter, decide_eq_true_eq] at hmem_list
        exact hmem_list.2
      exact Finset.mem_inter.mpr ⟨hmem_i, hmem_j⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  exact le_trans hcard_le_inter (D.inter_le i j hji.symm)

/-- If two `ℓ`-bit vectors `x, y` agree on `overlapCoords D i j`, then the seed restriction to
`D.sets j` of `mergeSeed (D.sets i) z_out x` equals that of `mergeSeed (D.sets i) z_out y`. -/
theorem restrictBit_mergeSeed_eq_of_eq_on_overlap {m t ℓ a : Nat} (D : NWDesign m t ℓ a)
    (i j : Fin m) (z_out : Fin t → Bool) {x y : Fin ℓ → Bool}
    (heq : ∀ k ∈ overlapCoords D i j, x k = y k) :
    restrictBit (ℓ := ℓ) (D.sets j) (mergeSeed (D.sets i) z_out x) =
      restrictBit (ℓ := ℓ) (D.sets j) (mergeSeed (D.sets i) z_out y) := by
  funext u
  unfold restrictBit
  cases hget : (finsetElems (D.sets j))[u.val]? with
  | none => rfl
  | some p =>
    dsimp only
    have hp_list : p ∈ finsetElems (D.sets j) := List.mem_of_getElem? hget
    have hp_j : p ∈ D.sets j := by
      simp only [finsetElems, List.mem_filter, decide_eq_true_eq] at hp_list
      exact hp_list.2
    unfold mergeSeed
    cases hidx : listIndexOf (finsetElems (D.sets i)) p with
    | none => rfl
    | some k =>
      dsimp only
      split_ifs with hk
      · have hget? : (finsetElems (D.sets i))[k]? = some p :=
          getElem?_of_listIndexOf (finsetElems (D.sets i)) p k hidx
        have hlen_i : (finsetElems (D.sets i)).length = ℓ := by
          rw [finsetElems_length, D.card_eq i]
        have hk_len : k < (finsetElems (D.sets i)).length := by omega
        rw [List.getElem?_eq_getElem hk_len] at hget?
        have hp_eq : (finsetElems (D.sets i))[k]'hk_len = p := Option.some.inj hget?
        have hk_mem : (⟨k, hk⟩ : Fin ℓ) ∈ overlapCoords D i j := by
          simp only [overlapCoords, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hp_eq] using hp_j
        exact heq ⟨k, hk⟩ hk_mem
      · rfl

/-- Every cross-block evaluation `x ↦ nwGen D h (mergeSeed (D.sets i) z_out x) j` (`j ≠ i`) is
computed by a concrete `SmallCircuit ℓ (5 * 2 ^ a)`. -/
theorem nw_cross_block_has_small_circuit {m t ℓ a : Nat} (D : NWDesign m t ℓ a) (h : TruthTable ℓ)
    {i j : Fin m} (hji : j ≠ i) (z_out : Fin t → Bool) :
    ∃ C : SmallCircuit ℓ (5 * 2 ^ a),
      ∀ x : Fin ℓ → Bool, C.eval x = nwGen D h (mergeSeed (D.sets i) z_out x) j := by
  refine junta_circuit (overlapCoords D i j) (card_overlapCoords_le D hji)
    (fun x => nwGen D h (mergeSeed (D.sets i) z_out x) j) ?_
  intro x y hxy
  simp only [nwGen]
  rw [restrictBit_mergeSeed_eq_of_eq_on_overlap D i j z_out hxy]

/-- **Circuit Realizability of Yao's Next-Bit Predictor (`nw_nextBitPred_has_small_circuit`):**
Given a distinguishing circuit `E : SmallCircuit m s_M`, hybrid index `i : Fin m`, polarity
`flip`, fixed suffix `r₀`, and fixed outside seed `z_out`, the induced next-bit predictor on
`x : Fin ℓ → Bool` is computed by a concrete `SmallCircuit ℓ (nwReconSize m a s_M)`. -/
theorem nw_nextBitPred_has_small_circuit {m t ℓ a s_M : Nat} (D : NWDesign m t ℓ a)
    (h : TruthTable ℓ) (E : SmallCircuit m s_M) (i : Fin m) (flip : Bool)
    (r₀ : Fin m → Bool) (z_out : Fin t → Bool) :
    ∃ C : SmallCircuit ℓ (nwReconSize m a s_M),
      ∀ x : Fin ℓ → Bool,
        C.eval x = nextBitPred E.eval flip i r₀ (nwGen D h (mergeSeed (D.sets i) z_out x)) := by
  have hcoord : ∀ j : Fin m, ∃ Cj : SmallCircuit ℓ (5 * 2 ^ a),
      ∀ x : Fin ℓ → Bool,
        Cj.eval x =
          if j.val < i.val then nwGen D h (mergeSeed (D.sets i) z_out x) j else r₀ j := by
    intro j
    by_cases hlt : j.val < i.val
    · have hji : j ≠ i := fun hEq => by subst hEq; omega
      obtain ⟨Cj, hCj⟩ := nw_cross_block_has_small_circuit D h hji z_out
      exact ⟨Cj, fun x => by simp only [hlt, ↓reduceIte, hCj x]⟩
    · have h1le : 1 ≤ 5 * 2 ^ a := by
        have := Nat.one_le_two_pow (n := a)
        omega
      refine ⟨(SmallCircuit.constCircuit ℓ (r₀ j)).pad h1le, fun x => ?_⟩
      simp only [SmallCircuit.eval_pad, SmallCircuit.eval_constCircuit, hlt, ↓reduceIte]
  choose fs hfs using hcoord
  let seqPair := GateList.appendSeq m fs
  let composed : SmallCircuit ℓ ((5 * 2 ^ a) * m + s_M) :=
    SmallCircuit.compose seqPair.1 seqPair.2 E
  let finalC : SmallCircuit ℓ (nwReconSize m a s_M) :=
    composed.condNotOut (flip == r₀ i)
  refine ⟨finalC, fun x => ?_⟩
  dsimp only [finalC, composed, nwReconSize]
  rw [SmallCircuit.eval_condNotOut, SmallCircuit.eval_compose]
  have hin : (fun j : Fin m => evalWires seqPair.1 x (seqPair.2 j)) =
      (fun j : Fin m =>
        if j.val < i.val then nwGen D h (mergeSeed (D.sets i) z_out x) j else r₀ j) := by
    funext j
    rw [evalWires_appendSeq m fs x j, hfs j x]
  rw [hin]
  unfold nextBitPred
  dsimp only
  cases E.eval (fun j : Fin m =>
      if j.val < i.val then nwGen D h (mergeSeed (D.sets i) z_out x) j else r₀ j) <;>
    cases flip <;> cases r₀ i <;> rfl

/-- **Nisan–Wigderson Hybrid Circuit Reconstruction (`kab01_nw_distinguisher_gives_approximator`):**
For any `m ≥ 1`, any `(ℓ, a)`-design `D`, any truth table `h : TruthTable ℓ`, and any circuit
`E : SmallCircuit m s_M`, there exists a circuit `C : SmallCircuit ℓ (nwReconSize m a s_M)`
approximating `h` with agreement probability at least `1/2 + distAdv (nwGen D h) E.eval / m`. -/
theorem kab01_nw_distinguisher_gives_approximator {m t ℓ a s_M : Nat} (hm : 1 ≤ m)
    (D : NWDesign m t ℓ a) (h : TruthTable ℓ) (E : SmallCircuit m s_M) :
    ∃ C : SmallCircuit ℓ (nwReconSize m a s_M),
      distAdv (nwGen D h) E.eval / (m : ℚ) ≤
        (agreeCountTT C.truthTable h : ℚ) / (2 ^ ℓ : ℚ) - (1 : ℚ) / 2 := by
  obtain ⟨i, flip, r₀, hyao⟩ := yao_hybrid_next_bit_predictor hm (nwGen D h) E.eval
  let Q : (Fin t → Bool) → Bool :=
    fun z => nextBitPred E.eval flip i r₀ (nwGen D h z) == nwGen D h z i
  obtain ⟨z_out, hz_out⟩ := exists_fixed_outside_ge_prob (D.card_eq i) Q
  obtain ⟨C, hC⟩ := nw_nextBitPred_has_small_circuit D h E i flip r₀ z_out
  refine ⟨C, ?_⟩
  have hprob_eq : unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed (D.sets i) z_out x)) =
      (agreeCountTT C.truthTable h : ℚ) / (2 ^ ℓ : ℚ) := by
    have hfun : (fun x : Fin ℓ → Bool => Q (mergeSeed (D.sets i) z_out x)) =
        (fun x : Fin ℓ → Bool => C.eval x == evalTT h x) := by
      funext x
      simp only [Q, hC x, nwGen_mergeSeed_self]
    rw [hfun, unifProb_agree_eq_agreeCountTT]
  rw [genProb_eq_unifProb_comp] at hyao
  change distAdv (nwGen D h) E.eval / (m : ℚ) ≤ unifProb Q - (1 : ℚ) / 2 at hyao
  rw [hprob_eq] at hz_out
  linarith

/-- **Certified Hard Truth Table Fools Small Circuits (`kab01_hard_truth_table_fools_circuits`):**
Whenever `h` passes `isHardTruthTable ℓ s_test T` with `nwReconSize m a s_M ≤ s_test`, every
circuit `E : SmallCircuit m s_M` has distinguishing advantage strictly below `(m * T) / 2 ^ ℓ`. -/
theorem kab01_hard_truth_table_fools_circuits {m t ℓ a s_M s_test T : Nat} (hm : 1 ≤ m)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) (E : SmallCircuit m s_M) :
    distAdv (nwGen D h) E.eval < ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) := by
  have hhard' : isHardTruthTable ℓ (nwReconSize m a s_M) T h = true :=
    isHardTruthTable_anti_size hs hhard
  rw [isHardTruthTable_eq_true_iff_rat] at hhard'
  obtain ⟨C, hC⟩ := kab01_nw_distinguisher_gives_approximator hm D h E
  have hC_lt := (abs_lt.mp (hhard' C)).2
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hdiv_lt : distAdv (nwGen D h) E.eval / (m : ℚ) < (T : ℚ) / (2 ^ ℓ : ℚ) :=
    lt_of_le_of_lt hC hC_lt
  have hmul := (div_lt_iff₀ hm_pos).mp hdiv_lt
  calc distAdv (nwGen D h) E.eval < (T : ℚ) / (2 ^ ℓ : ℚ) * (m : ℚ) := hmul
    _ = ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) := by push_cast; ring

/-- **Certified Hard Truth Table Approximates Acceptance Probability:**
Under the hardness test, `|genProb (nwGen D h) E.eval - unifProb E.eval| < (m * T) / 2 ^ ℓ`. -/
theorem kab01_hard_truth_table_approximates_prob {m t ℓ a s_M s_test T : Nat} (hm : 1 ≤ m)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) (E : SmallCircuit m s_M) :
    |genProb (nwGen D h) E.eval - unifProb E.eval| < ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) :=
  kab01_hard_truth_table_fools_circuits hm hs D hhard E

/-- **Generalized Hitting-Set Property (`kab01_hard_truth_table_hits_eps_dense_circuits`):**
If `h` passes `isHardTruthTable ℓ s_test T` (`nwReconSize m a s_M ≤ s_test`) and `E` has uniform
acceptance probability at least `(m * T) / 2 ^ ℓ`, then `nwGen D h` hits `E` on some seed `z`. -/
theorem kab01_hard_truth_table_hits_eps_dense_circuits {m t ℓ a s_M s_test T : Nat} (hm : 1 ≤ m)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) (E : SmallCircuit m s_M)
    (hdense : ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) ≤ unifProb E.eval) :
    ∃ z : Fin t → Bool, E.eval (nwGen D h z) = true := by
  by_contra hno
  push Not at hno
  have hfalse : ∀ z : Fin t → Bool, E.eval (nwGen D h z) = false := by
    intro z
    cases hz : E.eval (nwGen D h z)
    · rfl
    · exact absurd hz (hno z)
  have hgen0 : genProb (nwGen D h) E.eval = 0 := by
    unfold genProb
    have hfilt : (Finset.univ : Finset (Fin t → Bool)).filter
        (fun z => E.eval (nwGen D h z) = true) = ∅ := by
      ext z
      simp [hfalse z]
    rw [hfilt]
    simp
  have hfools := kab01_hard_truth_table_fools_circuits hm hs D hhard E
  unfold distAdv at hfools
  rw [hgen0, zero_sub, abs_neg, abs_of_nonneg (unifProb_nonneg E.eval)] at hfools
  linarith

/-- **`RP` Hitting-Set Corollary (`kab01_hard_truth_table_hits_dense_circuits`):**
Whenever `2 * m * T ≤ 2 ^ ℓ` and `h` passes `isHardTruthTable ℓ s_test T`
(`nwReconSize m a s_M ≤ s_test`), every `RP`-dense circuit `E : SmallCircuit m s_M`
(`unifProb E.eval ≥ 1 / 2`) is hit by `nwGen D h z` for at least one seed `z : Fin t → Bool`. -/
theorem kab01_hard_truth_table_hits_dense_circuits {m t ℓ a s_M s_test T : Nat} (hm : 1 ≤ m)
    (hthresh : 2 * m * T ≤ 2 ^ ℓ) (hs : nwReconSize m a s_M ≤ s_test)
    (D : NWDesign m t ℓ a) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) (E : SmallCircuit m s_M)
    (hdense : (1 : ℚ) / 2 ≤ unifProb E.eval) :
    ∃ z : Fin t → Bool, E.eval (nwGen D h z) = true := by
  have hle_half : ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) ≤ (1 : ℚ) / 2 := by
    have h2l_pos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
    rw [div_le_div_iff₀ h2l_pos (by norm_num : (0 : ℚ) < 2)]
    have hQ : ((2 * m * T : Nat) : ℚ) ≤ (2 ^ ℓ : ℚ) := by exact_mod_cast hthresh
    push_cast at hQ ⊢
    linarith
  exact kab01_hard_truth_table_hits_eps_dense_circuits hm hs D hhard E (le_trans hle_half hdense)

end NWReconstruction

/-! ## Section 3: Zero-Error `RP` Simulator (`zeroErrSim`) & Unconditional Soundness -/

section ZeroErrorSimulator

/-- A concrete `1`-sided error (`RP`) verifier family on `n`-bit inputs using `m` random bits and
residual circuit complexity at most `s_M`. -/
structure RPVerifier (n m s_M : Nat) : Type where
  -- Target Boolean language on `{0, 1}^n`.
  lang : (Fin n → Bool) → Bool
  -- Residual verifier circuit `M_x : SmallCircuit m s_M` on the `m` random bits for input `x`.
  circuit : (Fin n → Bool) → SmallCircuit m s_M
  -- One-sided soundness: on `x ∉ L`, no random string `r` is accepted.
  one_sided_sound : ∀ x : Fin n → Bool, lang x = false → ∀ r : Fin m → Bool, (circuit x).eval r = false
  -- Completeness density: on `x ∈ L`, at least half of all random strings `r` are accepted.
  dense_accept : ∀ x : Fin n → Bool, lang x = true → (1 : ℚ) / 2 ≤ unifProb (circuit x).eval

/-- **Kabanets (2001) Hardness-Test Zero-Error `RP` Simulator (`zeroErrSim`):**
Given a candidate truth table `h : TruthTable ℓ`:
1. Deterministically run `isHardTruthTable ℓ s_test T h`; if `false`, abort with `none` (`"?"`).
2. Otherwise evaluate `M (nwGen D h z)` over all seeds `z : Fin t → Bool`, returning `some true`
   iff an explicit accepting witness `r = nwGen D h z` is found, and `some false` otherwise. -/
def zeroErrSim {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) : Option Bool :=
  if isHardTruthTable ℓ s_test T h then
    some (decide (∃ z : Fin t → Bool, M (nwGen D h z) = true))
  else
    none

/-- `zeroErrSim` returns `none` iff the candidate seed `h` fails the hardness test. -/
theorem kab01_zeroErrSim_none_iff {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) :
    zeroErrSim s_test T D M h = none ↔ isHardTruthTable ℓ s_test T h = false := by
  unfold zeroErrSim
  cases isHardTruthTable ℓ s_test T h <;> simp

/-- `zeroErrSim` returns `some true` iff `h` passes the hardness test and some NW seed produces
an explicit accepting witness for `M`. -/
theorem kab01_zeroErrSim_some_true_iff {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) :
    zeroErrSim s_test T D M h = some true ↔
      isHardTruthTable ℓ s_test T h = true ∧ ∃ z : Fin t → Bool, M (nwGen D h z) = true := by
  unfold zeroErrSim
  cases hh : isHardTruthTable ℓ s_test T h <;> simp

/-- **Unconditional Zero False Positives (`kab01_zeroErrSim_never_false_positive`):**
On any rejecting instance `x` (`V.lang x = false`), `zeroErrSim` NEVER outputs `some true` for ANY
truth table `h` (hard or non-hard), and outputs `some false` whenever `h` passes the hardness test. -/
theorem kab01_zeroErrSim_never_false_positive {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    {x : Fin n → Bool} (hx : V.lang x = false) (h : TruthTable ℓ) :
    zeroErrSim s_test T D (V.circuit x).eval h ≠ some true ∧
      (isHardTruthTable ℓ s_test T h = true →
        zeroErrSim s_test T D (V.circuit x).eval h = some false) := by
  constructor
  · intro htrue
    rw [kab01_zeroErrSim_some_true_iff] at htrue
    obtain ⟨_, z, hz⟩ := htrue
    have hfalse := V.one_sided_sound x hx (nwGen D h z)
    rw [hfalse] at hz
    exact Bool.false_ne_true hz
  · intro hhard
    unfold zeroErrSim
    simp only [hhard, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_exists]
    intro z
    rw [V.one_sided_sound x hx (nwGen D h z)]
    exact Bool.false_ne_true

/-- **Certified Acceptance on Hard Seeds (`kab01_zeroErrSim_certified_accept_on_hard_seed`):**
Whenever `1 ≤ m`, `2 * m * T ≤ 2 ^ ℓ`, `nwReconSize m a s_M ≤ s_test`, and `h` passes
`isHardTruthTable ℓ s_test T`, every accepting instance `x ∈ L` receives `some true`. -/
theorem kab01_zeroErrSim_certified_accept_on_hard_seed {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    {x : Fin n → Bool} (hx : V.lang x = true) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) :
    zeroErrSim s_test T D (V.circuit x).eval h = some true := by
  rw [kab01_zeroErrSim_some_true_iff]
  exact ⟨hhard, kab01_hard_truth_table_hits_dense_circuits hm hthresh hs D hhard
    (V.circuit x) (V.dense_accept x hx)⟩

/-- **Exact Correctness on Every Hard Seed (`kab01_zeroErrSim_exact_on_hard_seed`):**
A single truth table `h` passing `isHardTruthTable ℓ s_test T` causes `zeroErrSim` to decide
`V.lang x` with zero error simultaneously on ALL inputs `x : Fin n → Bool`. -/
theorem kab01_zeroErrSim_exact_on_hard_seed {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    {h : TruthTable ℓ} (hhard : isHardTruthTable ℓ s_test T h = true) (x : Fin n → Bool) :
    zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x) := by
  cases hx : V.lang x
  · exact (kab01_zeroErrSim_never_false_positive s_test T D V hx h).2 hhard
  · exact kab01_zeroErrSim_certified_accept_on_hard_seed s_test T hm hthresh hs D V hx hhard

/-- **Unconditional Zero-Error Guarantee Across ALL Seeds (`kab01_zeroErrSim_zero_error_all_seeds`):**
For EVERY input `x` and EVERY seed `h` (whether hard or non-hard), whenever `zeroErrSim` outputs
a Boolean answer `some b`, that answer is guaranteed to equal `V.lang x`. -/
theorem kab01_zeroErrSim_zero_error_all_seeds {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    (x : Fin n → Bool) (h : TruthTable ℓ) {b : Bool}
    (hout : zeroErrSim s_test T D (V.circuit x).eval h = some b) :
    b = V.lang x := by
  have hhard : isHardTruthTable ℓ s_test T h = true := by
    cases hh : isHardTruthTable ℓ s_test T h
    · have hnone := (kab01_zeroErrSim_none_iff s_test T D (V.circuit x).eval h).mpr hh
      rw [hnone] at hout
      cases hout
    · rfl
  have hexact := kab01_zeroErrSim_exact_on_hard_seed s_test T hm hthresh hs D V hhard x
  rw [hexact] at hout
  exact (Option.some.inj hout).symm

/-- Exact abort probability of `zeroErrSim` over a uniformly random truth table `h : TruthTable ℓ`. -/
def zeroErrAbortProb {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) : ℚ :=
  (((Finset.univ : Finset (TruthTable ℓ)).filter
      (fun h => zeroErrSim s_test T D M h = none)).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ)

/-- The abort probability of `zeroErrSim` equals `nonHardTableProb ℓ s_test T` (independent of `M`),
and is exponentially small in `T ^ 2 / (4 * 2 ^ ℓ)`. -/
theorem kab01_zeroErrSim_abort_prob_bound {m t ℓ a : Nat} (s_test T : Nat)
    (hℓ : 1 ≤ ℓ) (hT1 : 1 ≤ T) (hTM : T ≤ 2 ^ (ℓ - 1))
    (D : NWDesign m t ℓ a) (M : (Fin m → Bool) → Bool) :
    zeroErrAbortProb s_test T D M = nonHardTableProb ℓ s_test T ∧
      zeroErrAbortProb s_test T D M ≤
        (2 * ((enumCircuits ℓ s_test).length : ℚ)) / (2 ^ (T ^ 2 / (4 * 2 ^ ℓ)) : ℚ) := by
  have heq : zeroErrAbortProb s_test T D M = nonHardTableProb ℓ s_test T := by
    unfold zeroErrAbortProb nonHardTableProb nonHardTableCount
    congr 1
    have hcard :
        ((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => zeroErrSim s_test T D M h = none)).card =
        ((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => isHardTruthTable ℓ s_test T h = false)).card := by
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact kab01_zeroErrSim_none_iff s_test T D M h
    exact_mod_cast hcard
  have hab := (kab01_hard_truth_tables_abundant (n := ℓ) (s := s_test) (T := T) hℓ hT1 hTM).1
  have hsum := hardTableProb_add_nonHardTableProb ℓ s_test T
  exact ⟨heq, by linarith⟩

/-- **Complete Non-Vacuous Zero-Error `RP` Simulation Theorem (`kab01_zeroErrSim_zpp_guarantee`):**
For EVERY `RPVerifier n m s_M` (`1 ≤ m`), overlap parameter `a`, and inverse abort rate
`invDelta ≥ 1`, there exist explicit concrete parameters `(ℓ, T, q, D)` such that:
1. On every `x ∉ L` and every `h`, `zeroErrSim` NEVER outputs `some true`;
2. On every `x` and every `h`, every non-aborting output `some b` satisfies `b = V.lang x`
   (strict zero error without any unproven circuit lower bound!); and
3. At least a `1 - 1 / invDelta` fraction of all truth tables `h : TruthTable ℓ` make
   `zeroErrSim` simultaneously exact on ALL inputs `x : Fin n → Bool`. -/
theorem kab01_zeroErrSim_zpp_guarantee {n m s_M : Nat} (hm : 1 ≤ m) (a invDelta : Nat)
    (hDelta : 1 ≤ invDelta) (V : RPVerifier n m s_M) :
    ∃ (ℓ T q : Nat) (D : NWDesign m (q * q) ℓ a),
      1 ≤ ℓ ∧ 1 ≤ T ∧ 2 * m * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
      (∀ x h, V.lang x = false →
        zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h ≠ some true) ∧
      (∀ x h b,
        zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h = some b →
          b = V.lang x) ∧
      (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤
        (((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrSim (nwReconSize m a s_M) T D (V.circuit x).eval h =
              some (V.lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ) := by
  let s_test := nwReconSize m a s_M
  obtain ⟨ℓ, T, hℓ, hT, h2mT, hprob⟩ :=
    kab01_exists_abundant_hardness_params s_test invDelta m hDelta hm
  obtain ⟨q, D, hq_prime, _, _⟩ := kab01_exists_poly_design m ℓ a
  refine ⟨ℓ, T, q, D, hℓ, hT, h2mT, hq_prime, ?_, ?_, ?_⟩
  · intro x h hx
    exact (kab01_zeroErrSim_never_false_positive s_test T D V hx h).1
  · intro x h b hout
    exact kab01_zeroErrSim_zero_error_all_seeds s_test T hm h2mT (le_refl s_test) D V x h hout
  · have hsub : (Finset.univ : Finset (TruthTable ℓ)).filter
        (fun h => isHardTruthTable ℓ s_test T h = true) ⊆
        (Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x)) := by
      intro h hh
      have hhard : isHardTruthTable ℓ s_test T h = true := (Finset.mem_filter.mp hh).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      exact kab01_zeroErrSim_exact_on_hard_seed s_test T hm h2mT (le_refl s_test) D V hhard x
    have hcard : hardTableCount ℓ s_test T ≤
        ((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x))).card :=
      Finset.card_le_card hsub
    have hcardQ : (hardTableCount ℓ s_test T : ℚ) ≤
        (((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x))).card : ℚ) := by
      exact_mod_cast hcard
    have h2l_pos : (0 : ℚ) < (2 ^ (2 ^ ℓ) : ℚ) := by positivity
    have hdiv : hardTableProb ℓ s_test T ≤
        (((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x))).card : ℚ) /
          (2 ^ (2 ^ ℓ) : ℚ) :=
      div_le_div_of_nonneg_right hcardQ (le_of_lt h2l_pos)
    exact le_trans hprob hdiv

end ZeroErrorSimulator

/-! ## Section 4: Mistake-Finder / Refuter Impossibility & Hardness Extraction -/

section RefuterCore

/-- A mistake-finding refuter targeting an `n`-bit `RP` verifier: outputs a challenge input
`target : Fin n → Bool` attempting to trigger an erroneous Boolean decision from `zeroErrSim`. -/
structure MistakeRefuter (n : Nat) : Type where
  -- The challenge input produced by the refuter.
  target : Fin n → Bool

/-- Predicate asserting that `zeroErrSim` commits an actual Boolean mistake (`some (!V.lang x)`)
on input `x` under seed `h` (as distinct from safely aborting with `none`). -/
def refuterFindsMistake {n m t ℓ a s_M : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (V : RPVerifier n m s_M) (x : Fin n → Bool) (h : TruthTable ℓ) : Prop :=
  zeroErrSim s_test T D (V.circuit x).eval h = some (!(V.lang x))

/-- **Unconditional Refuter Impossibility (`kab01_refuter_fails_unconditionally`):**
No refuter `R` can EVER force `zeroErrSim` to commit a Boolean mistake on ANY seed `h`
(hard or non-hard) once `nwReconSize m a s_M ≤ s_test` and `2 * m * T ≤ 2 ^ ℓ`. -/
theorem kab01_refuter_fails_unconditionally {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    (R : MistakeRefuter n) (h : TruthTable ℓ) :
    ¬ refuterFindsMistake s_test T D V R.target h := by
  intro hmis
  have heq := kab01_zeroErrSim_zero_error_all_seeds s_test T hm hthresh hs D V R.target h hmis
  cases hval : V.lang R.target <;> simp [hval] at heq

/-- **Contrapositive Hardness-Test Failure & Approximator Extraction
(`kab01_mistake_witnesses_approximator`):**
If a seed `h` fails to hit an `RP`-dense circuit `E : SmallCircuit m s_M` under `nwGen D h`
(`1/2 ≤ unifProb E.eval` yet `∀ z, E.eval (nwGen D h z) = false`), then:
1. There exists an explicit small-circuit approximator `C : SmallCircuit ℓ (nwReconSize m a s_M)`
   achieving agreement `≥ 1/2 + 1 / (2 * m)` with `h`; and
2. Whenever `2 * m * T ≤ 2 ^ ℓ` and `nwReconSize m a s_M ≤ s_test`, the deterministic hardness
   test `isHardTruthTable ℓ s_test T h` MUST reject `h` (returning `false`). -/
theorem kab01_mistake_witnesses_approximator {m t ℓ a s_M s_test T : Nat} (hm : 1 ≤ m)
    (D : NWDesign m t ℓ a) (h : TruthTable ℓ) (E : SmallCircuit m s_M)
    (hdense : (1 : ℚ) / 2 ≤ unifProb E.eval)
    (hmiss : ∀ z : Fin t → Bool, E.eval (nwGen D h z) = false) :
    (∃ C : SmallCircuit ℓ (nwReconSize m a s_M),
      (1 : ℚ) / 2 + (1 : ℚ) / (2 * (m : ℚ)) ≤
        (agreeCountTT C.truthTable h : ℚ) / (2 ^ ℓ : ℚ)) ∧
    (2 * m * T ≤ 2 ^ ℓ → nwReconSize m a s_M ≤ s_test →
      isHardTruthTable ℓ s_test T h = false) := by
  have hgen0 : genProb (nwGen D h) E.eval = 0 := by
    unfold genProb
    have hfilt : (Finset.univ : Finset (Fin t → Bool)).filter
        (fun z => E.eval (nwGen D h z) = true) = ∅ := by
      ext z
      simp [hmiss z]
    rw [hfilt]
    simp
  have hdist : (1 : ℚ) / 2 ≤ distAdv (nwGen D h) E.eval := by
    unfold distAdv
    rw [hgen0, zero_sub, abs_neg, abs_of_nonneg (unifProb_nonneg E.eval)]
    exact hdense
  constructor
  · obtain ⟨C, hC⟩ := kab01_nw_distinguisher_gives_approximator hm D h E
    refine ⟨C, ?_⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hdiv : (1 : ℚ) / (2 * (m : ℚ)) ≤ distAdv (nwGen D h) E.eval / (m : ℚ) := by
      have h1 : (1 : ℚ) / (2 * (m : ℚ)) = ((1 : ℚ) / 2) / (m : ℚ) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hdist (le_of_lt hm_pos)
    linarith
  · intro hthresh hs
    by_contra hne
    have htrue : isHardTruthTable ℓ s_test T h = true := by
      cases hh : isHardTruthTable ℓ s_test T h
      · exact absurd hh hne
      · rfl
    obtain ⟨z, hz⟩ := kab01_hard_truth_table_hits_dense_circuits hm hthresh hs D htrue E hdense
    rw [hmiss z] at hz
    exact Bool.false_ne_true hz

end RefuterCore

/-! ## Section 5: Zero-Error `BPP` Simulation, Simultaneous Fooling, & `k`-Trial Amplification -/

section ZeroErrorBPPSimulator

/-- A concrete two-sided bounded-error (`BPP`) verifier family on `n`-bit inputs using `m` random
bits and residual circuit size at most `s_M` (completeness `≥ 2 / 3`, soundness `≤ 1 / 3`). -/
structure BPPVerifier (n m s_M : Nat) : Type where
  -- Target Boolean language on `{0, 1}^n`.
  lang : (Fin n → Bool) → Bool
  -- Residual verifier circuit `M_x : SmallCircuit m s_M` on the `m` random bits for input `x`.
  circuit : (Fin n → Bool) → SmallCircuit m s_M
  -- Soundness bound: on `x ∉ L`, acceptance probability is at most `1 / 3`.
  sound_le : ∀ x : Fin n → Bool, lang x = false → unifProb (circuit x).eval ≤ (1 : ℚ) / 3
  -- Completeness bound: on `x ∈ L`, acceptance probability is at least `2 / 3`.
  complete_ge : ∀ x : Fin n → Bool, lang x = true → (2 : ℚ) / 3 ≤ unifProb (circuit x).eval

/-- Unprotected majority-vote derandomizer over `nwGen D h` (without the hardness test): accepts
iff at least half of all `2 ^ t` NW seeds `z` satisfy `M (nwGen D h z) = true`. -/
def rawBPPMajSim {m t ℓ a : Nat} (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) : Bool :=
  decide ((1 : ℚ) / 2 ≤ genProb (nwGen D h) M)

/-- **Kabanets (2001) Hardness-Test Zero-Error `BPP` Simulator (`zeroErrBPPSim`):**
First verifies `isHardTruthTable ℓ s_test T h`; if `false`, aborts with `none`; otherwise
returns `some (rawBPPMajSim D M h)`. -/
def zeroErrBPPSim {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) : Option Bool :=
  if isHardTruthTable ℓ s_test T h then
    some (rawBPPMajSim D M h)
  else
    none

/-- `zeroErrBPPSim` returns `none` iff the candidate truth table fails `isHardTruthTable`. -/
theorem kab01_zeroErrBPPSim_none_iff {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) (h : TruthTable ℓ) :
    zeroErrBPPSim s_test T D M h = none ↔ isHardTruthTable ℓ s_test T h = false := by
  unfold zeroErrBPPSim
  cases isHardTruthTable ℓ s_test T h <;> simp

/-- **Exact `BPP` Derandomization on Hard Seeds (`kab01_zeroErrBPPSim_exact_on_hard_seed`):**
Whenever `1 ≤ m`, `6 * m * T ≤ 2 ^ ℓ`, `nwReconSize m a s_M ≤ s_test`, and `h` passes
`isHardTruthTable ℓ s_test T`, `zeroErrBPPSim` decides `V.lang x` exactly for every `x`. -/
theorem kab01_zeroErrBPPSim_exact_on_hard_seed {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 6 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : BPPVerifier n m s_M)
    {h : TruthTable ℓ} (hhard : isHardTruthTable ℓ s_test T h = true) (x : Fin n → Bool) :
    zeroErrBPPSim s_test T D (V.circuit x).eval h = some (V.lang x) := by
  have hle_sixth : ((m * T : Nat) : ℚ) / (2 ^ ℓ : ℚ) ≤ (1 : ℚ) / 6 := by
    have h2l_pos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
    rw [div_le_div_iff₀ h2l_pos (by norm_num : (0 : ℚ) < 6)]
    have hQ : ((6 * m * T : Nat) : ℚ) ≤ (2 ^ ℓ : ℚ) := by exact_mod_cast hthresh
    push_cast at hQ ⊢
    linarith
  have happrox := kab01_hard_truth_table_approximates_prob hm hs D hhard (V.circuit x)
  have habs := abs_lt.mp (lt_of_lt_of_le happrox hle_sixth)
  unfold zeroErrBPPSim rawBPPMajSim
  simp only [hhard, ↓reduceIte, Option.some.injEq]
  cases hx : V.lang x
  · have hsound := V.sound_le x hx
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  · have hcomp := V.complete_ge x hx
    simp only [decide_eq_true_eq]
    linarith

/-- **Unconditional Zero-Error `BPP` Correctness Across All Seeds
(`kab01_zeroErrBPPSim_zero_error_all_seeds`):**
For EVERY input `x` and EVERY seed `h`, whenever `zeroErrBPPSim` returns `some b` (under
`6 * m * T ≤ 2 ^ ℓ` and `nwReconSize m a s_M ≤ s_test`), we have `b = V.lang x`. -/
theorem kab01_zeroErrBPPSim_zero_error_all_seeds {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 6 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : BPPVerifier n m s_M)
    (x : Fin n → Bool) (h : TruthTable ℓ) {b : Bool}
    (hout : zeroErrBPPSim s_test T D (V.circuit x).eval h = some b) :
    b = V.lang x := by
  have hhard : isHardTruthTable ℓ s_test T h = true := by
    cases hh : isHardTruthTable ℓ s_test T h
    · have hnone := (kab01_zeroErrBPPSim_none_iff s_test T D (V.circuit x).eval h).mpr hh
      rw [hnone] at hout
      cases hout
    · rfl
  have hexact := kab01_zeroErrBPPSim_exact_on_hard_seed s_test T hm hthresh hs D V hhard x
  rw [hexact] at hout
  exact (Option.some.inj hout).symm

/-- **Non-Vacuous Zero-Error `BPP` Simulation Theorem (`kab01_zeroErrBPPSim_zpp_guarantee`):**
For EVERY `BPPVerifier n m s_M` (`1 ≤ m`), overlap parameter `a`, and inverse abort bound
`invDelta ≥ 1`, there exist explicit parameters `(ℓ, T, q, D)` such that `zeroErrBPPSim` has
strict zero error on every non-aborting run and succeeds simultaneously on ALL inputs `x` for at
least a `1 - 1 / invDelta` fraction of all truth tables `h`. -/
theorem kab01_zeroErrBPPSim_zpp_guarantee {n m s_M : Nat} (hm : 1 ≤ m) (a invDelta : Nat)
    (hDelta : 1 ≤ invDelta) (V : BPPVerifier n m s_M) :
    ∃ (ℓ T q : Nat) (D : NWDesign m (q * q) ℓ a),
      1 ≤ ℓ ∧ 1 ≤ T ∧ 6 * m * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
      (∀ x h b,
        zeroErrBPPSim (nwReconSize m a s_M) T D (V.circuit x).eval h = some b →
          b = V.lang x) ∧
      (1 : ℚ) - (1 : ℚ) / (invDelta : ℚ) ≤
        (((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrBPPSim (nwReconSize m a s_M) T D (V.circuit x).eval h =
              some (V.lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ) := by
  let s_test := nwReconSize m a s_M
  obtain ⟨ℓ, T, hℓ, hT, h6mT, hprob⟩ :=
    kab01_exists_abundant_hardness_params s_test invDelta (3 * m) hDelta (by omega)
  have h6mT' : 6 * m * T ≤ 2 ^ ℓ := by
    have : 2 * (3 * m) * T = 6 * m * T := by ring
    omega
  obtain ⟨q, D, hq_prime, _, _⟩ := kab01_exists_poly_design m ℓ a
  refine ⟨ℓ, T, q, D, hℓ, hT, h6mT', hq_prime, ?_, ?_⟩
  · intro x h b hout
    exact kab01_zeroErrBPPSim_zero_error_all_seeds s_test T hm h6mT' (le_refl s_test) D V x h hout
  · have hsub : (Finset.univ : Finset (TruthTable ℓ)).filter
        (fun h => isHardTruthTable ℓ s_test T h = true) ⊆
        (Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrBPPSim s_test T D (V.circuit x).eval h = some (V.lang x)) := by
      intro h hh
      have hhard : isHardTruthTable ℓ s_test T h = true := (Finset.mem_filter.mp hh).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      exact kab01_zeroErrBPPSim_exact_on_hard_seed s_test T hm h6mT' (le_refl s_test) D V hhard x
    have hcard : hardTableCount ℓ s_test T ≤
        ((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrBPPSim s_test T D (V.circuit x).eval h = some (V.lang x))).card :=
      Finset.card_le_card hsub
    have hcardQ : (hardTableCount ℓ s_test T : ℚ) ≤
        (((Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => ∀ x : Fin n → Bool,
            zeroErrBPPSim s_test T D (V.circuit x).eval h = some (V.lang x))).card : ℚ) := by
      exact_mod_cast hcard
    have h2l_pos : (0 : ℚ) < (2 ^ (2 ^ ℓ) : ℚ) := by positivity
    exact le_trans hprob (div_le_div_of_nonneg_right hcardQ (le_of_lt h2l_pos))

/-- **Simultaneous Universal Fooling (`kab01_single_hard_seed_universal_sim`):**
A SINGLE truth table `h` passing `isHardTruthTable ℓ s_test T` (with `6 * m * T ≤ 2 ^ ℓ` and
`nwReconSize m a s_M ≤ s_test`) simultaneously decides EVERY `RPVerifier n m s_M` via `zeroErrSim`
AND EVERY `BPPVerifier n m s_M` via `zeroErrBPPSim` across all `n` and all inputs `x`. -/
theorem kab01_single_hard_seed_universal_sim {m t ℓ a s_M s_test T : Nat}
    (hm : 1 ≤ m) (hthresh : 6 * m * T ≤ 2 ^ ℓ) (hs : nwReconSize m a s_M ≤ s_test)
    (D : NWDesign m t ℓ a) {h : TruthTable ℓ}
    (hhard : isHardTruthTable ℓ s_test T h = true) :
    (∀ (n : Nat) (V : RPVerifier n m s_M) (x : Fin n → Bool),
      zeroErrSim s_test T D (V.circuit x).eval h = some (V.lang x)) ∧
    (∀ (n : Nat) (V : BPPVerifier n m s_M) (x : Fin n → Bool),
      zeroErrBPPSim s_test T D (V.circuit x).eval h = some (V.lang x)) := by
  have h2mT : 2 * m * T ≤ 2 ^ ℓ := by nlinarith
  refine ⟨fun _ V x => kab01_zeroErrSim_exact_on_hard_seed s_test T hm h2mT hs D V hhard x,
    fun _ V x => kab01_zeroErrBPPSim_exact_on_hard_seed s_test T hm hthresh hs D V hhard x⟩

/-- `k`-trial zero-error `RP` simulator: tries `k` independent candidate truth tables
`hs : Fin k → TruthTable ℓ` in order and returns the first non-`none` result (or `none` if all
`k` truth tables fail `isHardTruthTable`). -/
def zeroErrSimMulti {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) : {k : Nat} → (Fin k → TruthTable ℓ) → Option Bool
  | 0, _ => none
  | _ + 1, hs =>
    match zeroErrSim s_test T D M (hs 0) with
    | some b => some b
    | none => zeroErrSimMulti s_test T D M (fun i => hs i.succ)

/-- `zeroErrSimMulti` aborts (`none`) iff ALL `k` truth tables fail `isHardTruthTable`. -/
theorem zeroErrSimMulti_none_iff {m t ℓ a : Nat} (s_test T : Nat) (D : NWDesign m t ℓ a)
    (M : (Fin m → Bool) → Bool) :
    ∀ {k : Nat} (hs : Fin k → TruthTable ℓ),
      zeroErrSimMulti s_test T D M hs = none ↔
        ∀ i : Fin k, isHardTruthTable ℓ s_test T (hs i) = false
  | 0, _ => by simp [zeroErrSimMulti]
  | k + 1, hs => by
    simp only [zeroErrSimMulti]
    cases h0 : zeroErrSim s_test T D M (hs 0) with
    | some b =>
      simp only [reduceCtorEq, false_iff, not_forall]
      refine ⟨0, ?_⟩
      intro hf
      have hnone := (kab01_zeroErrSim_none_iff s_test T D M (hs 0)).mpr hf
      rw [hnone] at h0
      cases h0
    | none =>
      have hf0 : isHardTruthTable ℓ s_test T (hs 0) = false :=
        (kab01_zeroErrSim_none_iff s_test T D M (hs 0)).mp h0
      rw [zeroErrSimMulti_none_iff s_test T D M (fun i : Fin k => hs i.succ)]
      constructor
      · intro hall i
        exact Fin.cases hf0 hall i
      · intro hall j
        exact hall j.succ

/-- `zeroErrSimMulti` preserves strict zero error across all `k`-tuples of seeds. -/
theorem kab01_zeroErrSimMulti_zero_error {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs_le : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a) (V : RPVerifier n m s_M)
    (x : Fin n → Bool) :
    ∀ {k : Nat} (hs : Fin k → TruthTable ℓ) {b : Bool},
      zeroErrSimMulti s_test T D (V.circuit x).eval hs = some b → b = V.lang x
  | 0, _, _, hout => by simp [zeroErrSimMulti] at hout
  | _ + 1, hs, b, hout => by
    simp only [zeroErrSimMulti] at hout
    cases h0 : zeroErrSim s_test T D (V.circuit x).eval (hs 0) with
    | some b₀ =>
      rw [h0] at hout
      have hb : b₀ = b := Option.some.inj hout
      subst hb
      exact kab01_zeroErrSim_zero_error_all_seeds s_test T hm hthresh hs_le D V x (hs 0) h0
    | none =>
      rw [h0] at hout
      exact kab01_zeroErrSimMulti_zero_error s_test T hm hthresh hs_le D V x
        (fun i => hs i.succ) hout

/-- Exact `k`-trial abort cardinality: `|{hs : all k fail}| = (nonHardTableCount ℓ s_test T) ^ k`. -/
theorem kab01_zeroErrSimMulti_abort_card {m t ℓ a : Nat} (s_test T : Nat)
    (D : NWDesign m t ℓ a) (M : (Fin m → Bool) → Bool) (k : Nat) :
    ((Finset.univ : Finset (Fin k → TruthTable ℓ)).filter
        (fun hs => zeroErrSimMulti s_test T D M hs = none)).card =
      (nonHardTableCount ℓ s_test T) ^ k := by
  have heq : (Finset.univ : Finset (Fin k → TruthTable ℓ)).filter
      (fun hs => zeroErrSimMulti s_test T D M hs = none) =
      Fintype.piFinset (fun _ : Fin k =>
        (Finset.univ : Finset (TruthTable ℓ)).filter
          (fun h => isHardTruthTable ℓ s_test T h = false)) := by
    ext hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact zeroErrSimMulti_none_iff s_test T D M hs
  rw [heq, Fintype.card_piFinset]
  simp [nonHardTableCount]

end ZeroErrorBPPSimulator

end PNP.Kab01NWZeroErrorSimulatorAndRefuterCore
