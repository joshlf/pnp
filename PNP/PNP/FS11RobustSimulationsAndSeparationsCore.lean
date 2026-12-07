/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS11RobustAndAlmostEverywhereModelCore

/-!
# Fortnow–Santhanam (2011 / 2017) Flagship Theorems: Robust Time Hierarchies, Window Collapse, and `P ⊊ ro-P ⊊ i.o.-P`

This module proves the three flagship theorem suites of Lance Fortnow and Rahul Santhanam,
*"Robust simulations and significant separations"*, *Information and Computation* **256**:149–159,
2017 (`doi:10.1016/j.ic.2017.07.002`; preliminary version in *38th ICALP '11*, LNCS 6755,
pp. 569–580, 2011, `doi:10.1007/978-3-642-22006-7_48`):

1. **Flagship Theorem 1 — Unconditional Robust Time Hierarchies (`Section 1`):**
   - **Deterministic `a.e.` & Robust Separation (`fs11_dtime_ae_and_robust_separation`):**
     For every `k ≥ 2`, `dtimeDiagLang k ∈ DTIME((n + 2)^k)` satisfies `SignificantSep
     (InDTIMEPoly (k - 1))` (`a.e.`-hardness) and `RobustNonSim (InDTIMEPoly (k - 1))`, proving
     `DTIME((n + 2)^2) ⊄ i.o.-DTIME(O(n))` and `DTIME((n + 2)^2) ⊄ ro-DTIME(O(n))` unconditionally.
   - **Nondeterministic Binary-Tree Witness-Chaining Separation (`fs11_ntime_robust_separation`,
     `fs11_robust_time_hierarchy_separation`):**
     For every `k ≥ 2`, `ntimeTreeLang k ∈ NTIME((n + 2)^k)` defeats every `NTIME(O(n^{k-1}))`
     machine on every sufficiently large polynomial window `[m₀, m₀^{k + 2}]` via polynomial-depth
     witness-prefix tree chaining with zero exponential gaps, proving
     `NTIME((n + 2)^k) ⊄ ro-NTIME(O(n^{k-1}))` and `NTIME((n + 2)^2) ⊄ ro-NTIME(O(n))`.
2. **Flagship Theorem 2 — Robust Collapse Transfers for `PH` and Karp–Lipton (`Section 2`):**
   - Constructs the `PolyWordFn` tautology-padding SAT normalizer `padSatWord` preserving
     `SATCertificate.satWord` while guaranteeing `|anchor| ≤ |padSatWord anchor phi| ≤
     |phi| + 4 * |anchor| + 6` and keeping every downward self-reduction query length at or above
     `4 * |anchor| + 6 ≥ |anchor|`.
   - **`SAT ∈ ro-P ⇒ PH ⊆ ro-P` (`fs11_sat_in_ro_p_implies_ph_in_ro_p`,
     `fs11_np_in_ro_p_implies_io_collapse`):** Uniform window-pullback induction over the entire
     Polynomial Hierarchy using a single fixed `M_SAT` window family.
   - **Robust Karp–Lipton Collapse (`fs11_robust_karp_lipton_transfer`,
     `fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2`):** Grounded directly on the verified clocked
     `BinaryMachine` self-reducer `UniformOMCollapse.satSelfReduceProg`, proving that
     `SAT ∈ ro-P/poly` collapses every level of the Polynomial Hierarchy into `ro-Σ_2^P`.
3. **Flagship Theorem 3 — Strict `P ⊊ ro-P ⊊ i.o.-P` Inside `E` (`Section 3`):**
   - Constructs explicit languages `roNotPLang`, `lacunaryIONotRoLang`, and
     `linearStretchNotQuadLang` in `InE = DTIME(2^{O(n)})`, proving the unconditional strict chain
     `P ⊊ ro-P ⊊ i.o.-P` inside `E` (`fs11_io_vs_robust_separation`) and separating linear-stretch
     windows `[m, 2m]` from quadratic windows `[m, m^2]`.
-/

set_option autoImplicit false

namespace PNP.FS11RobustSimulationsAndSeparationsCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord unpairWord_pairWord fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_consBit_of core_tailW_of core_isNil_of core_append
    core_loopBits_bounded core_unaryLenMul core_evalBMCodeBounded evalBMCodeBounded_eq encBMProg
    evalTransducer)
open PNP.PolyTimeTransducerBridge
  (inBM_NP_cookLevin_reduction pairWord_eq_pairProof)
open PNP.SecondOrderPHHierarchy
  (InBM_Alt InBM_SigmaP InBM_PiP InBM_PH altQuantSat altQuantSatBool altQuantSatBool_iff
    inBM_P_iff_corePolyTimeFn inBM_P_not core_headBool core_andBool core_orBool core_notBool
    core_toUnary core_polyPlusTwoUnary inBM_SigmaP_mono inBM_Alt_precomp_core
    inBM_SigmaP_bEx inBM_SigmaP_exStr inBM_SigmaP_prepend_guarded)
open PNP.ConstructiveKarpLipton
  (HasCircuitOfBitSize ComputesSlice evalPure circuitSelfReduce queryCircuitTable
    finite_choice_list wordsUpTo mem_wordsUpTo_iff)
open PNP.UniformOMCollapse
  (satSelfReduceProg satSelfReduceSpecFn satSelfReduceProg_spec
    satSelfReduceProg_sound_and_complete selfReduceLoopFn selfReduceLoopFn_encodeFormula
    encodePureCircuitList purifyCircuit purifyCircuit_isPure evalPure_purifyCircuit
    encode_purifyCircuit_length_le pairPacket bmClock)
open PNP.FS11RobustAndAlmostEverywhereModelCore

/-! ## Section 1: Flagship Theorem 1 — Unconditional `DTIME` & `NTIME` Robust Time Hierarchies -/

/-- Explicit deterministic diagonal language `dtimeDiagLang k` separating `DTIME((n + 2)^k)` from
`i.o.-DTIME(O(n^{k - 1}))` and `ro-DTIME(O(n^{k - 1}))`. -/
def dtimeDiagLang (k : Nat) (x : Word) : Bool :=
  match decodeNode x with
  | none => false
  | some (i, n, _) =>
      if i.unpair.2 ≤ n then
        !(evalCProg (decodeCProg i.unpair.1) x [] (i.unpair.2 * (x.length + 1) ^ (k - 1)) ==
          some true)
      else false

private theorem decodeNode_length_eq {x : Word} {i n : Nat} {u : Word}
    (hdn : decodeNode x = some (i, n, u)) : i + n + 2 + u.length = x.length := by
  unfold decodeNode at hdn
  cases hp1 : SATCertificate.parseUnary x with
  | none => simp [hp1] at hdn
  | some p1 =>
      rcases p1 with ⟨i', r1⟩
      simp only [hp1] at hdn
      cases hp2 : SATCertificate.parseUnary r1 with
      | none => simp [hp2] at hdn
      | some p2 =>
          rcases p2 with ⟨n', u'⟩
          simp only [hp2, Option.some.injEq, Prod.mk.injEq] at hdn
          rcases hdn with ⟨rfl, rfl, rfl⟩
          have h1 := SATCertificate.parseUnary_sound hp1
          have h2 := SATCertificate.parseUnary_sound hp2
          rw [h2] at h1
          have hlen := congrArg List.length h1
          simp only [List.length_append, SATCertificate.unary_length] at hlen
          omega

private theorem det_node_budget_le {k c m : Nat} (hk : 2 ≤ k) (hcn : c ≤ m) (hm2 : 2 ≤ m) :
    c * (m + 1) ^ (k - 1) + 2 * m + 4 ≤ (m + 2) ^ k := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hm_pow : m + 2 ≤ (m + 2) ^ (k - 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < m + 2) hk1
  have hp1 : (m + 1) ^ (k - 1) ≤ (m + 2) ^ (k - 1) := Nat.pow_le_pow_left (by omega) _
  have h1 : c * (m + 1) ^ (k - 1) ≤ c * (m + 2) ^ (k - 1) := Nat.mul_le_mul_left c hp1
  have h2 : 2 * m + 4 ≤ 2 * (m + 2) ^ (k - 1) := by omega
  have hsum : c * (m + 1) ^ (k - 1) + 2 * m + 4 ≤ (c + 2) * (m + 2) ^ (k - 1) := by
    rw [Nat.add_mul]; omega
  have hcm : (c + 2) * (m + 2) ^ (k - 1) ≤ (m + 2) * (m + 2) ^ (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpowk : (m + 2) * (m + 2) ^ (k - 1) = (m + 2) ^ k := by
    conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- For every `k ≥ 2`, `dtimeDiagLang k` belongs to `InDTIME (fun n => (n + 2) ^ k)`. -/
theorem dtimeDiagLang_in_dtime {k : Nat} (hk : 2 ≤ k) :
    InDTIME (fun n => (n + 2) ^ k) (dtimeDiagLang k) := by
  refine ⟨.univNodeDet k, fun x w => ?_⟩
  have hne : (x.length + 2) ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  unfold evalCProg dtimeDiagLang
  simp only [hne, ↓reduceIte]
  cases hdn : decodeNode x with
  | none => rfl
  | some t =>
      rcases t with ⟨i, n, u⟩
      dsimp only
      by_cases hcn : i.unpair.2 ≤ n
      · simp only [hcn, ↓reduceIte]
        have hxlen := decodeNode_length_eq hdn
        have hbud : i.unpair.2 * (x.length + 1) ^ (k - 1) + 2 * x.length + 4 ≤ (x.length + 2) ^ k :=
          det_node_budget_le hk (by omega) (by omega)
        simp only [hbud, ↓reduceIte]
      · simp only [hcn, ↓reduceIte]

/-- For every `k ≥ 2`, `dtimeDiagLang k` belongs to `InDTIMEPoly k`. -/
theorem dtimeDiagLang_in_dtimePoly {k : Nat} (hk : 2 ≤ k) :
    InDTIMEPoly k (dtimeDiagLang k) := by
  refine ⟨2 ^ k, inDTIME_mono (fun n => ?_) (dtimeDiagLang_in_dtime hk)⟩
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

/-- For every `k ≥ 2`, `dtimeDiagLang k` is almost-everywhere hard (`SignificantSep`) against
`InDTIMEPoly (k - 1)`: every `DTIME(O(n^{k - 1}))` machine errs at EVERY length `n ≥ N`. -/
theorem dtimeDiagLang_ae_hard {k : Nat} :
    SignificantSep (InDTIMEPoly (k - 1)) (dtimeDiagLang k) := by
  rintro M ⟨c, p, hp⟩
  let i := Nat.pair (encodeCProg p) c
  refine ⟨i + c + 2, fun m hm => ?_⟩
  let n := m - (i + 2)
  let x := encNode i n []
  have hxlen : x.length = m := by simp [x, n]; omega
  have hcn : c ≤ n := by dsimp only [n, i]; omega
  refine ⟨x, hxlen, fun hEq => ?_⟩
  have hdiag : dtimeDiagLang k x =
      !(evalCProg p x [] (c * (x.length + 1) ^ (k - 1)) == some true) := by
    simp only [dtimeDiagLang, x, decodeNode_encNode, i, Nat.unpair_pair, hcn, ↓reduceIte,
      decodeCProg_encodeCProg]
  have hM := hp x []
  rw [hM, hEq] at hdiag
  cases dtimeDiagLang k x <;> simp at hdiag

/-- **Deterministic Robust & `a.e.` Time Hierarchy Separation:**
For every `k ≥ 2`, `dtimeDiagLang k ∈ DTIME((n + 2)^k) ⊆ DTIME(O(n^k))` is both `a.e.`-hard
(`∉ i.o.-DTIME(O(n^{k - 1}))`) and robustly separated (`∉ ro-DTIME(O(n^{k - 1}))`). -/
theorem fs11_dtime_ae_and_robust_separation {k : Nat} (hk : 2 ≤ k) :
    InDTIME (fun n => (n + 2) ^ k) (dtimeDiagLang k) ∧
    InDTIMEPoly k (dtimeDiagLang k) ∧
    SignificantSep (InDTIMEPoly (k - 1)) (dtimeDiagLang k) ∧
    RobustNonSim (InDTIMEPoly (k - 1)) (dtimeDiagLang k) :=
  ⟨dtimeDiagLang_in_dtime hk, dtimeDiagLang_in_dtimePoly hk, dtimeDiagLang_ae_hard,
   significantSep_implies_robustNonSim dtimeDiagLang_ae_hard⟩

/-- Computable nondeterministic binary-tree witness-chaining diagonal language `ntimeTreeLang k`
(Fortnow–Santhanam 2011): chains nondeterministic guesses over witness prefixes `u` of depth
`T = c * (i + n + 3)^{k - 1}` inside polynomial length windows `[m₀, m₀^{k + 2}]`. -/
def ntimeTreeLang (k : Nat) (x : Word) : Bool :=
  match decodeNode x with
  | none => false
  | some (i, n, u) =>
      let e := i.unpair.1
      let c := i.unpair.2
      let T := c * (i + n + 3) ^ (k - 1)
      if 3 * c + 6 ≤ n ∧ u.length ≤ T then
        let root := encNode i n []
        if evalCProg (decodeCProg e) root u T == some true then false
        else if u.length = T then true
        else
          let T' := c * (x.length + 2) ^ (k - 1)
          ((wordsUpTo T').any fun w₀ =>
              evalCProg (decodeCProg e) (encNode i n (u ++ [false])) w₀ T' == some true) &&
          ((wordsUpTo T').any fun w₁ =>
              evalCProg (decodeCProg e) (encNode i n (u ++ [true])) w₁ T' == some true)
      else false

private theorem nondet_tree_budget_le {k c i n m : Nat} (hk : 2 ≤ k)
    (h3c : 3 * c + 6 ≤ n) (hinm : i + n + 2 ≤ m) :
    c * (i + n + 3) ^ (k - 1) + 2 * (c * (m + 2) ^ (k - 1)) + 2 * m + 16 ≤ (m + 2) ^ k := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hm_pow : m + 2 ≤ (m + 2) ^ (k - 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < m + 2) hk1
  have hT_le : c * (i + n + 3) ^ (k - 1) ≤ c * (m + 2) ^ (k - 1) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
  have hlin : 2 * m + 16 ≤ 4 * (m + 2) ^ (k - 1) := by omega
  have hsum : c * (i + n + 3) ^ (k - 1) + 2 * (c * (m + 2) ^ (k - 1)) + 2 * m + 16 ≤
      (3 * c + 4) * (m + 2) ^ (k - 1) := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hcm : (3 * c + 4) * (m + 2) ^ (k - 1) ≤ (m + 2) * (m + 2) ^ (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpowk : (m + 2) * (m + 2) ^ (k - 1) = (m + 2) ^ k := by
    conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- For every `k ≥ 2` and every time bound `t` dominating `(n + 2) ^ k`, `ntimeTreeLang k` belongs
to `InNTIME t`. -/
theorem ntimeTreeLang_in_ntime_of_ge {k : Nat} (hk : 2 ≤ k) {t : Nat → Nat}
    (ht : ∀ n, (n + 2) ^ k ≤ t n) :
    InNTIME t (ntimeTreeLang k) := by
  refine ⟨.univNodeNondetTree k, fun x => ?_⟩
  have hpos : 0 < (x.length + 2) ^ k := Nat.pow_pos (by omega)
  have htx : (x.length + 2) ^ k ≤ t x.length := ht x.length
  have hne : t x.length ≠ 0 := by omega
  unfold ntimeTreeLang
  cases hdn : decodeNode x with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨w, _, hacc⟩
      unfold evalCProg at hacc
      simp [hne, hdn] at hacc
  | some p =>
      rcases p with ⟨i, n, u⟩
      dsimp only
      have hxlen := decodeNode_length_eq hdn
      by_cases hcond : 3 * i.unpair.2 + 6 ≤ n ∧ u.length ≤ i.unpair.2 * (i + n + 3) ^ (k - 1)
      · simp only [hcond, and_self, ↓reduceIte]
        have hbud0 : i.unpair.2 * (i + n + 3) ^ (k - 1) +
            2 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) + 2 * x.length + 16 ≤
            (x.length + 2) ^ k :=
          nondet_tree_budget_le hk hcond.1 (by omega)
        have hbud : i.unpair.2 * (i + n + 3) ^ (k - 1) +
            2 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) + 2 * x.length + 16 ≤ t x.length :=
          le_trans hbud0 htx
        by_cases hroot : evalCProg (decodeCProg i.unpair.1) (encNode i n []) u
            (i.unpair.2 * (i + n + 3) ^ (k - 1)) == some true
        · simp only [hroot, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨w, _, hacc⟩
          unfold evalCProg at hacc
          simp only [hne, ↓reduceIte, hdn, hcond, and_self, hbud, hroot] at hacc
          cases hacc
        · simp only [hroot, Bool.false_eq_true, ↓reduceIte]
          by_cases hleaf : u.length = i.unpair.2 * (i + n + 3) ^ (k - 1)
          · simp only [hleaf, ↓reduceIte, true_iff]
            refine ⟨[], Nat.zero_le _, ?_⟩
            unfold evalCProg
            simp only [hne, ↓reduceIte, hdn, hcond, and_self, hbud, hroot, Bool.false_eq_true,
              hleaf, le_rfl]
          · simp only [hleaf, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, mem_wordsUpTo_iff,
              beq_iff_eq]
            constructor
            · rintro ⟨⟨w₀, hw₀, hr₀⟩, ⟨w₁, hw₁, hr₁⟩⟩
              refine ⟨pairWord w₀ w₁, ?_, ?_⟩
              · rw [pairWord_length]
                have h3 : 2 * w₀.length + 1 + w₁.length ≤
                    3 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) + 1 := by omega
                have hsum : 3 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) + 1 ≤
                    (3 * i.unpair.2 + 4) * (x.length + 2) ^ (k - 1) := by
                  have hp1 : 1 ≤ (x.length + 2) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
                  rw [Nat.add_mul, Nat.mul_assoc]; omega
                have hcm : (3 * i.unpair.2 + 4) * (x.length + 2) ^ (k - 1) ≤
                    (x.length + 2) * (x.length + 2) ^ (k - 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                have hpowk : (x.length + 2) * (x.length + 2) ^ (k - 1) = (x.length + 2) ^ k := by
                  conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                omega
              · unfold evalCProg
                simp only [hne, ↓reduceIte, hdn, hcond, and_self, hbud, hroot, Bool.false_eq_true,
                  hleaf, unpairWord_pairWord, hw₀, hw₁, hr₀, hr₁, beq_self_eq_true, Bool.and_self]
            · rintro ⟨w, _, hacc⟩
              unfold evalCProg at hacc
              simp only [hne, ↓reduceIte, hdn, hcond, and_self, hbud, hroot, Bool.false_eq_true,
                hleaf] at hacc
              cases hup : unpairWord w with
              | none => rw [hup] at hacc; cases hacc
              | some ww =>
                  rcases ww with ⟨w₀, w₁⟩
                  rw [hup] at hacc
                  dsimp only at hacc
                  split at hacc
                  · rename_i hw01
                    simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hacc
                    exact ⟨⟨w₀, hw01.1, hacc.1⟩, ⟨w₁, hw01.2, hacc.2⟩⟩
                  · cases hacc
      · simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨w, _, hacc⟩
        unfold evalCProg at hacc
        simp only [hne, ↓reduceIte, hdn, hcond] at hacc
        cases hacc

/-- For every `k ≥ 2`, `ntimeTreeLang k` belongs to `InNTIME (fun n => (n + 2) ^ k)`. -/
theorem ntimeTreeLang_in_ntime {k : Nat} (hk : 2 ≤ k) :
    InNTIME (fun n => (n + 2) ^ k) (ntimeTreeLang k) :=
  ntimeTreeLang_in_ntime_of_ge hk fun _ => le_rfl

/-- For every `k ≥ 2`, `ntimeTreeLang k` belongs to `InNTIMEPoly k`. -/
theorem ntimeTreeLang_in_ntimePoly {k : Nat} (hk : 2 ≤ k) :
    InNTIMEPoly k (ntimeTreeLang k) := by
  refine ⟨2 ^ k, ntimeTreeLang_in_ntime_of_ge hk fun n => ?_⟩
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

/-- **Fortnow–Santhanam (2011) Witness-Tree Robust `NTIME` Separation:**
For every `k ≥ 2`, `ntimeTreeLang k ∉ ro-NTIME(O(n^{k - 1}))`. Every candidate machine in
`NTIME(O(n^{k - 1}))` fails inside every sufficiently large polynomial window `[m₀, m₀^{k + 2}]`. -/
theorem ntimeTreeLang_not_ro_ntimePoly {k : Nat} (hk : 2 ≤ k) :
    RobustNonSim (InNTIMEPoly (k - 1)) (ntimeTreeLang k) := by
  rintro ⟨M, ⟨c, p, hp⟩, hwin⟩
  let i := Nat.pair (encodeCProg p) c
  let N₀ := max (i + (3 * c + 6) + 2) (max 2 (c * 2 ^ (k - 1) + 2))
  obtain ⟨m₀, hm₀, hagree⟩ := hwin (k + 2) N₀
  have hm₀_i : i + (3 * c + 6) + 2 ≤ m₀ := le_trans (le_max_left _ _) hm₀
  have hm₀_2 : 2 ≤ m₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hm₀_c : c * 2 ^ (k - 1) + 2 ≤ m₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
  let n := m₀ - (i + 2)
  have h3c : 3 * c + 6 ≤ n := by omega
  have hmn : i + n + 2 = m₀ := by omega
  let T := c * (i + n + 3) ^ (k - 1)
  have hT_eq : T = c * (m₀ + 1) ^ (k - 1) := by dsimp only [T]; rw [show i + n + 3 = m₀ + 1 by omega]
  have hwin_node : ∀ u : Word, u.length ≤ T → M (encNode i n u) = ntimeTreeLang k (encNode i n u) := by
    intro u hu
    have hlen : (encNode i n u).length = m₀ + u.length := by simp [hmn]
    have hhi : m₀ + u.length ≤ m₀ ^ (k + 2) := by
      have hpoly : c * (m₀ + 1) ^ (k - 1) ≤ m₀ ^ (k + 1) := by
        have h1 := poly_le_pow_window c (k - 1) m₀ hm₀_2 (by omega)
        have heq : (k - 1) + 2 = k + 1 := by omega
        rw [heq] at h1; exact h1
      have h1 : m₀ ≤ m₀ ^ (k + 1) := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < m₀) (by omega : 1 ≤ k + 1)
      have h2 : 2 * m₀ ^ (k + 1) ≤ m₀ * m₀ ^ (k + 1) := Nat.mul_le_mul_right _ hm₀_2
      have h3 : m₀ * m₀ ^ (k + 1) = m₀ ^ (k + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      omega
    exact hagree (m₀ + u.length) (by omega) hhi (encNode i n u) hlen
  let root := encNode i n []
  have hroot_len : root.length = m₀ := by simp [root, hmn]
  have hnode_spec : ∀ u : Word, u.length ≤ T →
      ntimeTreeLang k (encNode i n u) =
        if evalCProg p root u T == some true then false
        else if u.length = T then true
        else M (encNode i n (u ++ [false])) && M (encNode i n (u ++ [true])) := by
    intro u hu
    have hunp1 : decodeCProg i.unpair.1 = p := by simp [i]
    have hunp2 : i.unpair.2 = c := by simp [i]
    unfold ntimeTreeLang
    rw [decodeNode_encNode]
    dsimp only
    rw [hunp1, hunp2]
    have hcond_u : 3 * c + 6 ≤ n ∧ u.length ≤ c * (i + n + 3) ^ (k - 1) := ⟨h3c, hu⟩
    simp only [hcond_u, and_self, ↓reduceIte]
    change (if evalCProg p root u T == some true then false
      else if u.length = T then true
      else ((wordsUpTo (c * ((encNode i n u).length + 2) ^ (k - 1))).any fun w₀ =>
          evalCProg p (encNode i n (u ++ [false])) w₀ (c * ((encNode i n u).length + 2) ^ (k - 1)) ==
            some true) &&
        ((wordsUpTo (c * ((encNode i n u).length + 2) ^ (k - 1))).any fun w₁ =>
          evalCProg p (encNode i n (u ++ [true])) w₁ (c * ((encNode i n u).length + 2) ^ (k - 1)) ==
            some true)) = _
    split_ifs with h1 h2
    · rfl
    · rfl
    · have hchild : ∀ b : Bool,
          ((wordsUpTo (c * ((encNode i n u).length + 2) ^ (k - 1))).any fun w =>
            evalCProg p (encNode i n (u ++ [b])) w (c * ((encNode i n u).length + 2) ^ (k - 1)) ==
              some true) = M (encNode i n (u ++ [b])) := by
        intro b
        have hclen : (encNode i n (u ++ [b])).length + 1 = (encNode i n u).length + 2 := by
          simp; omega
        apply Bool.eq_iff_iff.mpr
        rw [hp (encNode i n (u ++ [b]))]
        dsimp only
        rw [hclen]
        simp only [List.any_eq_true, mem_wordsUpTo_iff, beq_iff_eq]
      rw [hchild false, hchild true]
  cases hMroot : M root with
  | true =>
      have hacc_root := (hp root).mp hMroot
      dsimp only at hacc_root
      rw [hroot_len, ← hT_eq] at hacc_root
      rcases hacc_root with ⟨wStar, hwStar_len, hwStar_acc⟩
      have hfalse_up : ∀ u : Word, u.length ≤ T → M (encNode i n u) = false → M root = false := by
        intro u
        induction u using List.reverseRecOn with
        | nil => intro _ h0; exact h0
        | append_singleton pref b ih =>
            intro hlen hMf
            have hplen : pref.length ≤ T := by simp at hlen; omega
            have hplt : pref.length ≠ T := by simp at hlen; omega
            have hMpref : M (encNode i n pref) = false := by
              rw [hwin_node pref hplen, hnode_spec pref hplen]
              by_cases h1 : (evalCProg p root pref T == some true) = true
              · simp [h1]
              · simp only [h1, Bool.false_eq_true, ↓reduceIte, hplt]
                cases b <;> simp [hMf]
            exact ih hplen hMpref
      have hMwStar : M (encNode i n wStar) = false := by
        rw [hwin_node wStar hwStar_len, hnode_spec wStar hwStar_len]
        simp [hwStar_acc]
      have hcontra := hfalse_up wStar hwStar_len hMwStar
      rw [hMroot] at hcontra
      cases hcontra
  | false =>
      have hno_acc : ∀ u : Word, u.length ≤ T → evalCProg p root u T ≠ some true := by
        intro u hu hacc
        have htrue : M root = true := (hp root).mpr ⟨u, by
          dsimp only; rw [hroot_len, ← hT_eq]; exact hu,
          by dsimp only; rw [hroot_len, ← hT_eq]; exact hacc⟩
        rw [hMroot] at htrue; cases htrue
      have htrue_down : ∀ (d : Nat) (u : Word), u.length ≤ T → T - u.length = d →
          M (encNode i n u) = true := by
        intro d
        induction d with
        | zero =>
            intro u hu hd
            have heq : u.length = T := by omega
            have hne : (evalCProg p root u T == some true) = false :=
              beq_false_of_ne (hno_acc u hu)
            rw [hwin_node u hu, hnode_spec u hu]
            simp [hne, heq]
        | succ d ih =>
            intro u hu hd
            have hlt : u.length < T := by omega
            have hne : (evalCProg p root u T == some true) = false :=
              beq_false_of_ne (hno_acc u hu)
            have h0 : M (encNode i n (u ++ [false])) = true :=
              ih (u ++ [false]) (by simp; omega) (by simp; omega)
            have h1 : M (encNode i n (u ++ [true])) = true :=
              ih (u ++ [true]) (by simp; omega) (by simp; omega)
            rw [hwin_node u hu, hnode_spec u hu]
            simp [hne, show u.length ≠ T by omega, h0, h1]
      have hcontra := htrue_down T [] (Nat.zero_le T) (by simp)
      change M root = true at hcontra
      rw [hMroot] at hcontra
      cases hcontra

/-- **Flagship Theorem 1 (`fs11_robust_time_hierarchy_separation`):**
Unconditional deterministic and nondeterministic robust time hierarchy separations for every
`k ≥ 2`, plus the concrete quadratic-vs-linear headline `DTIME((n+2)^2) ⊄ ro-DTIME(O(n))` and
`NTIME((n+2)^2) ⊄ ro-NTIME(O(n))`. -/
theorem fs11_robust_time_hierarchy_separation :
    (∀ k : Nat, 2 ≤ k →
      InDTIME (fun n => (n + 2) ^ k) (dtimeDiagLang k) ∧
      SignificantSep (InDTIMEPoly (k - 1)) (dtimeDiagLang k) ∧
      RobustNonSim (InDTIMEPoly (k - 1)) (dtimeDiagLang k)) ∧
    (∀ k : Nat, 2 ≤ k →
      InNTIME (fun n => (n + 2) ^ k) (ntimeTreeLang k) ∧
      InNTIMEPoly k (ntimeTreeLang k) ∧
      RobustNonSim (InNTIMEPoly (k - 1)) (ntimeTreeLang k)) ∧
    (InDTIME (fun n => (n + 2) ^ 2) (dtimeDiagLang 2) ∧
      RobustNonSim (InDTIMEPoly 1) (dtimeDiagLang 2)) ∧
    (InNTIME (fun n => (n + 2) ^ 2) (ntimeTreeLang 2) ∧
      RobustNonSim (InNTIMEPoly 1) (ntimeTreeLang 2)) :=
  ⟨fun _ hk => ⟨dtimeDiagLang_in_dtime hk, dtimeDiagLang_ae_hard,
      significantSep_implies_robustNonSim dtimeDiagLang_ae_hard⟩,
   fun _ hk => ⟨ntimeTreeLang_in_ntime hk, ntimeTreeLang_in_ntimePoly hk,
      ntimeTreeLang_not_ro_ntimePoly hk⟩,
   ⟨dtimeDiagLang_in_dtime (k := 2) (by decide),
    significantSep_implies_robustNonSim (dtimeDiagLang_ae_hard (k := 2))⟩,
   ⟨ntimeTreeLang_in_ntime (k := 2) (by decide),
    ntimeTreeLang_not_ro_ntimePoly (k := 2) (by decide)⟩⟩

/-! ## Section 2: Flagship Theorem 2 — `SAT ∈ ro-P ⇒ PH ⊆ ro-P` & `SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P` -/

/-- Variable-free iterated negation `¬^r ⊥` over any arity `n`. -/
def iterNegFormula : Nat → {n : Nat} → Formula n → Formula n
  | 0, _, f => f
  | r + 1, _, f => .neg (iterNegFormula r f)

/-- Variable-free tautology `¬^{2N + 1} ⊥` in `Formula n` (satisfiable under every assignment,
invariant under variable restriction, and having encoded body length `4 * N + 4`). -/
def tautFormulaAt (n N : Nat) : Formula n :=
  iterNegFormula (2 * N + 1) .falsum

private theorem eval_iterNegFormula : ∀ (r n : Nat) (ρ : Fin n → Bool),
    (iterNegFormula r (.falsum : Formula n)).eval ρ = decide (r % 2 = 1)
  | 0, _, _ => rfl
  | r + 1, n, ρ => by
      simp only [iterNegFormula, Formula.eval, eval_iterNegFormula r n ρ]
      cases h : r % 2 with
      | zero =>
          have h1 : (r + 1) % 2 = 1 := by omega
          simp [h1]
      | succ m =>
          have hm : m = 0 := by omega
          subst hm
          have h1 : (r + 1) % 2 = 0 := by omega
          simp [h1]

/-- `tautFormulaAt n N` evaluates to `true` under every variable assignment `ρ`. -/
theorem eval_tautFormulaAt (n N : Nat) (ρ : Fin n → Bool) :
    (tautFormulaAt n N).eval ρ = true := by
  rw [tautFormulaAt, eval_iterNegFormula]
  have hodd : (2 * N + 1) % 2 = 1 := by omega
  simp [hodd]

private theorem restrict_iterNegFormula : ∀ (r n : Nat) (b : Bool),
    (iterNegFormula r (.falsum : Formula (n + 1))).restrict b =
      iterNegFormula r (.falsum : Formula n)
  | 0, _, _ => rfl
  | r + 1, n, b => by
      simp only [iterNegFormula, Formula.restrict, restrict_iterNegFormula r n b]

/-- Single-variable restriction preserves `tautFormulaAt` identically across arities. -/
theorem restrict_tautFormulaAt (n N : Nat) (b : Bool) :
    (tautFormulaAt (n + 1) N).restrict b = tautFormulaAt n N :=
  restrict_iterNegFormula (2 * N + 1) n b

/-- Raw binary prefix `[true, false] ++ encodeBody (tautFormulaAt 0 N)` spliced ahead of any
formula body to pad every downward self-reduction query length above `4 * N + 4`. -/
def tautPadBits (N : Nat) : Word :=
  [true, false] ++ SATCertificate.encodeBody (tautFormulaAt 0 N)

private theorem encodeBody_iterNegFormula : ∀ (r n m : Nat),
    SATCertificate.encodeBody (iterNegFormula r (.falsum : Formula n)) =
      SATCertificate.encodeBody (iterNegFormula r (.falsum : Formula m))
  | 0, _, _ => rfl
  | r + 1, n, m => by
      simp only [iterNegFormula, SATCertificate.encodeBody, encodeBody_iterNegFormula r n m]

/-- `encodeBody (tautFormulaAt n N)` is independent of the variable arity `n`. -/
theorem encodeBody_tautFormulaAt (n N : Nat) :
    SATCertificate.encodeBody (tautFormulaAt n N) =
      SATCertificate.encodeBody (tautFormulaAt 0 N) :=
  encodeBody_iterNegFormula (2 * N + 1) n 0

/-- Exact bit-length of `tautPadBits N` is `4 * N + 6`. -/
theorem tautPadBits_length (N : Nat) : (tautPadBits N).length = 4 * N + 6 := by
  have hlen : ∀ (r : Nat),
      (SATCertificate.encodeBody (iterNegFormula r (.falsum : Formula 0))).length = 2 * r + 2 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        simp only [iterNegFormula, SATCertificate.encodeBody, List.length_append,
          List.length_cons, List.length_nil] at ih ⊢
        omega
  simp only [tautPadBits, tautFormulaAt, List.length_append, List.length_cons, List.length_nil,
    hlen]
  omega

/-- Padded formula `tautFormulaAt n N ∧ f`, preserving satisfiability and keeping every downward
self-reduction subformula length at least `4 * N + 6`. -/
def padFormula {n : Nat} (N : Nat) (f : Formula n) : Formula n :=
  .conj (tautFormulaAt n N) f

/-- `padFormula N f` preserves `sat` identically. -/
@[simp] theorem sat_padFormula {n : Nat} (N : Nat) (f : Formula n) :
    PNP.FiniteSearch.sat (padFormula N f) = PNP.FiniteSearch.sat f := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteSearch.sat_iff_satisfiable, PNP.FiniteSearch.sat_iff_satisfiable]
  constructor
  · rintro ⟨ρ, hρ⟩
    simp only [padFormula, Formula.eval, eval_tautFormulaAt, Bool.true_and] at hρ
    exact ⟨ρ, hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, by simp [padFormula, eval_tautFormulaAt, hρ]⟩

/-- Restricting `padFormula N f` yields `padFormula N (f.restrict b)`. -/
@[simp] theorem restrict_padFormula {n : Nat} (N : Nat) (f : Formula (n + 1)) (b : Bool) :
    (padFormula N f).restrict b = padFormula N (f.restrict b) := by
  simp [padFormula, Formula.restrict, restrict_tautFormulaAt]

/-- Every encoded padded formula has bit-length at least `4 * N + 6`. -/
theorem encodeFormula_padFormula_ge {n : Nat} (N : Nat) (f : Formula n) :
    4 * N + 6 ≤ (SATCertificate.encodeFormula (padFormula N f)).length := by
  have hlen := tautPadBits_length N
  simp only [SATCertificate.encodeFormula, padFormula, SATCertificate.encodeBody,
    encodeBody_tautFormulaAt]
  simp only [tautPadBits, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
  omega

/-- Polynomial-time tautology-padding SAT normalizer `padSatWord anchor phi`: splices
`tautPadBits anchor.length` immediately after the unary arity prefix of `phi` (or maps malformed
`parseUnary`-none words to `List.replicate (anchor.length + 1) true`). -/
def padSatWord (anchor phi : Word) : Word :=
  match SATCertificate.parseUnary phi with
  | none => List.replicate (anchor.length + 1) true
  | some (m, body) => SATCertificate.unary m ++ tautPadBits anchor.length ++ body

/-- On any encoded formula `encodeFormula f`, `padSatWord anchor (encodeFormula f)` equals
`encodeFormula (padFormula anchor.length f)`. -/
theorem padSatWord_encodeFormula {n : Nat} (anchor : Word) (f : Formula n) :
    padSatWord anchor (SATCertificate.encodeFormula f) =
      SATCertificate.encodeFormula (padFormula anchor.length f) := by
  simp only [padSatWord, SATCertificate.encodeFormula, SATCertificate.parseUnary_append,
    padFormula, SATCertificate.encodeBody, encodeBody_tautFormulaAt, tautPadBits,
    List.append_assoc]

/-- `padSatWord anchor phi` preserves `SATCertificate.satWord` verbatim on EVERY word `phi`
(well-formed or malformed). -/
theorem satWord_padSatWord (anchor phi : Word) :
    SATCertificate.satWord (padSatWord anchor phi) = SATCertificate.satWord phi := by
  cases hdec : SATCertificate.decodeFormula phi with
  | some nf =>
      rcases nf with ⟨n, f⟩
      have hphi := SATCertificate.decodeFormula_sound hdec
      rw [hphi, padSatWord_encodeFormula]
      simp [SATCertificate.satWord, sat_padFormula]
  | none =>
      have hright : SATCertificate.satWord phi = false := by
        simp [SATCertificate.satWord, hdec]
      rw [hright]
      unfold padSatWord
      cases hp : SATCertificate.parseUnary phi with
      | none =>
          have hpu : SATCertificate.parseUnary (List.replicate (anchor.length + 1) true) = none := by
            have hgen : ∀ r, SATCertificate.parseUnary (List.replicate r true) = none := by
              intro r; induction r with
              | zero => rfl
              | succ r ih => simp [List.replicate_succ, SATCertificate.parseUnary, ih]
            exact hgen _
          simp [SATCertificate.satWord, SATCertificate.decodeFormula, hpu]
      | some mb =>
          rcases mb with ⟨m, body⟩
          have hdec_none : SATCertificate.decodeFormula
              (SATCertificate.unary m ++ tautPadBits anchor.length ++ body) = none := by
            by_contra hne
            cases h2 : SATCertificate.decodeFormula
                (SATCertificate.unary m ++ tautPadBits anchor.length ++ body) with
            | none => exact hne h2
            | some ng =>
                rcases ng with ⟨n', g⟩
                have hs := SATCertificate.decodeFormula_sound h2
                have hpu1 : SATCertificate.parseUnary
                    (SATCertificate.unary m ++ (tautPadBits anchor.length ++ body)) =
                    some (m, tautPadBits anchor.length ++ body) :=
                  SATCertificate.parseUnary_append m _
                rw [← List.append_assoc, hs, SATCertificate.encodeFormula,
                  SATCertificate.parseUnary_append] at hpu1
                have hm_eq : n' = m := (Prod.mk.inj (Option.some.inj hpu1)).1
                have hbody_eq : SATCertificate.encodeBody g =
                    tautPadBits anchor.length ++ body :=
                  (Prod.mk.inj (Option.some.inj hpu1)).2
                subst hm_eq
                cases g with
                | falsum => simp [SATCertificate.encodeBody, tautPadBits] at hbody_eq
                | neg _ => simp [SATCertificate.encodeBody, tautPadBits] at hbody_eq
                | var _ => simp [SATCertificate.encodeBody, tautPadBits] at hbody_eq
                | conj g₁ g₂ =>
                    simp only [SATCertificate.encodeBody, tautPadBits, List.cons_append,
                      List.nil_append, List.cons.injEq, true_and] at hbody_eq
                    have htb := encodeBody_tautFormulaAt n' anchor.length
                    rw [← htb] at hbody_eq
                    have hdb1 := SATCertificate.decodeBody_encodeBody g₁
                      (SATCertificate.encodeBody g₂) (Nat.le_max_left _
                        (SATCertificate.encodeBody (tautFormulaAt n' anchor.length)).length)
                    have hdb2 := SATCertificate.decodeBody_encodeBody (tautFormulaAt n' anchor.length)
                      body (Nat.le_max_right (SATCertificate.encodeBody g₁).length _)
                    rw [hbody_eq] at hdb1
                    have hpair := Option.some.inj (hdb1.symm.trans hdb2)
                    have hbody_g2 : body = SATCertificate.encodeBody g₂ := (Prod.mk.inj hpair).2.symm
                    have hphi_eq : phi = SATCertificate.encodeFormula g₂ := by
                      rw [SATCertificate.parseUnary_sound hp, hbody_g2]; rfl
                    rw [hphi_eq, SATCertificate.decodeFormula_encodeFormula] at hdec
                    cases hdec
          unfold SATCertificate.satWord
          rw [hdec_none]

/-- Exact length sandwich for `padSatWord anchor phi`:
`anchor.length ≤ (padSatWord anchor phi).length ≤ phi.length + 4 * anchor.length + 6`. -/
theorem padSatWord_length_bounds (anchor phi : Word) :
    anchor.length ≤ (padSatWord anchor phi).length ∧
    (padSatWord anchor phi).length ≤ phi.length + 4 * anchor.length + 6 := by
  unfold padSatWord
  cases hp : SATCertificate.parseUnary phi with
  | none =>
      simp only [List.length_replicate]; omega
  | some mb =>
      rcases mb with ⟨m, body⟩
      have hphi := SATCertificate.parseUnary_sound hp
      have hlen := congrArg List.length hphi
      have htp := tautPadBits_length anchor.length
      simp only [List.length_append, SATCertificate.unary_length] at hlen ⊢
      omega

private theorem core_tautPadBits : CorePolyTimeFn (fun u => tautPadBits u.length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let body := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (false :: true :: false :: true :: body)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hbody := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of hbody true) false) true)
          false))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const [false, true, false, false])) hstep
    (fun u acc => ∃ rem k, acc = pairWord rem
        (SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0))) ∧
      rem.length + k = u.length)
    8 1
    (fun u => ⟨u, 0, rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, k, heq, hsum⟩ => by
      subst heq
      have hlen : (SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0))).length =
          4 * k + 4 := by
        have h0 : ∀ r, (SATCertificate.encodeBody (iterNegFormula r (.falsum : Formula 0))).length =
            2 * r + 2 := by
          intro r; induction r with
          | zero => rfl
          | succ r ih => simp [iterNegFormula, SATCertificate.encodeBody] at ih ⊢; omega
        rw [h0]; omega
      refine ⟨by rw [pairWord_length, hlen, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, by simp [step], hsum⟩
      | cons _ r' =>
          have hiter : false :: true :: false :: true ::
              SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0)) =
              SATCertificate.encodeBody (iterNegFormula (2 * (k + 1) + 1) (.falsum : Formula 0)) := by
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
            rfl
          exact ⟨r', k + 1, by simp [step, hiter], by simp at hsum; omega⟩)
  have hfold : ∀ (ks rem : Word) (k : Nat) (u : Word), rem.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u)
        (pairWord rem (SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0))))) =
      SATCertificate.encodeBody (iterNegFormula (2 * (k + ks.length) + 1) (.falsum : Formula 0)) := by
    intro ks
    induction ks with
    | nil => intros; simp
    | cons b0 ks ih =>
        intro rem k u hlen
        cases rem with
        | nil => simp at hlen
        | cons r0 r' =>
            rw [List.foldl_cons]
            have hiter : false :: true :: false :: true ::
                SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0)) =
                SATCertificate.encodeBody (iterNegFormula (2 * (k + 1) + 1) (.falsum : Formula 0)) := by
              rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]; rfl
            have hst : step b0 (pairWord (r0 :: r')
                (SATCertificate.encodeBody (iterNegFormula (2 * k + 1) (.falsum : Formula 0)))) u =
                pairWord r' (SATCertificate.encodeBody (iterNegFormula (2 * (k + 1) + 1)
                  (.falsum : Formula 0))) := by
              simp [step, hiter]
            rw [hst, ih r' (k + 1) u (Nat.succ.inj hlen), List.length_cons]
            congr 3; omega
  exact (core_consBit_of (core_consBit_of (core_snd_of hloop) false) true).of_eq fun u => by
    have hf := hfold u u 0 u rfl
    simp only [Nat.zero_add] at hf
    change true :: false :: sndWord (u.foldl (fun a b => step b a u)
      (pairWord u (SATCertificate.encodeBody (iterNegFormula (2 * 0 + 1) (.falsum : Formula 0))))) =
      tautPadBits u.length
    rw [hf]; rfl

/-- `padSatWord` is polynomial-time computable in `pairWord anchor phi`. -/
theorem core_padSatWord : CorePolyTimeFn (fun p => padSatWord (fstWord p) (sndWord p)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let seen := fstWord (fstWord acc)
    let pref := sndWord (fstWord acc)
    let rem := sndWord acc
    if !seen.isEmpty then acc
    else if rem.isEmpty then acc
    else if rem.headD false then pairWord (pairWord [] (true :: pref)) rem.tail
    else pairWord (pairWord [true] pref) rem.tail
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hseen := core_fst_of (core_fst_of hacc)
  have hpref := core_snd_of (core_fst_of hacc)
  have hrem := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool (core_isNil_of hseen)) hacc
      (core_ite (core_isNil_of hrem) hacc
        (core_iteBool (core_headBool hrem)
          (core_pair (core_pair (core_const []) (core_consBit_of hpref true)) (core_tailW_of hrem))
          (core_pair (core_pair (core_const [true]) hpref) (core_tailW_of hrem))))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | cons _ _ => rfl
      | nil =>
          cases sndWord (fstWord (sndWord p)) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_snd
    (core_pair (core_pair (core_const []) (core_const [])) core_snd) hstep
    (fun u acc => ∃ s pref rem, acc = pairWord (pairWord s pref) rem ∧
      s.length ≤ 1 ∧ pref.length + rem.length ≤ (sndWord u).length)
    8 1
    (fun u => ⟨[], [], sndWord u, rfl, Nat.zero_le _, by simp⟩)
    (fun u _ acc ⟨s, pref, rem, heq, hs, hsum⟩ => by
      subst heq
      have hsu : (sndWord u).length ≤ u.length := sndWord_length_le u
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases s with
      | cons s0 ss =>
          exact ⟨s0 :: ss, pref, rem, by simp [step], hs, hsum⟩
      | nil =>
          cases rem with
          | nil => exact ⟨[], pref, [], by simp [step], Nat.zero_le _, hsum⟩
          | cons b r' =>
              cases b with
              | true =>
                  exact ⟨[], true :: pref, r', by simp [step], Nat.zero_le _,
                    by simp at hsum ⊢; omega⟩
              | false =>
                  exact ⟨[true], pref, r', by simp [step], le_rfl,
                    by simp at hsum ⊢; omega⟩)
  have hfold : ∀ (ks pref rem : Word) (u : Word), rem.length = ks.length →
      let out := ks.foldl (fun a b => step b a u) (pairWord (pairWord [] pref) rem)
      match SATCertificate.parseUnary rem with
      | none => fstWord (fstWord out) = []
      | some (m, body) =>
          fstWord (fstWord out) = [true] ∧
          sndWord (fstWord out) = List.replicate m true ++ pref ∧
          sndWord out = body := by
    intro ks
    induction ks with
    | nil =>
        intro pref rem u hlen
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hnil; simp [SATCertificate.parseUnary]
    | cons b0 ks ih =>
        intro pref rem u hlen
        cases rem with
        | nil => simp at hlen
        | cons b r' =>
            rw [List.foldl_cons]
            cases b with
            | false =>
                have hst : step b0 (pairWord (pairWord [] pref) (false :: r')) u =
                    pairWord (pairWord [true] pref) r' := by simp [step]
                rw [hst]
                have hconst : ∀ (ls : Word),
                    ls.foldl (fun a c => step c a u) (pairWord (pairWord [true] pref) r') =
                      pairWord (pairWord [true] pref) r' := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons b' ls ihs =>
                      rw [List.foldl_cons]
                      have hst' : step b' (pairWord (pairWord [true] pref) r') u =
                          pairWord (pairWord [true] pref) r' := by simp [step]
                      rw [hst']; exact ihs
                rw [hconst ks]
                simp [SATCertificate.parseUnary]
            | true =>
                have hst : step b0 (pairWord (pairWord [] pref) (true :: r')) u =
                    pairWord (pairWord [] (true :: pref)) r' := by simp [step]
                rw [hst]
                have hih := ih (true :: pref) r' u (Nat.succ.inj hlen)
                dsimp only [SATCertificate.parseUnary]
                cases hp : SATCertificate.parseUnary r' with
                | none => rw [hp] at hih; exact hih
                | some mb =>
                    rcases mb with ⟨m, body⟩
                    rw [hp] at hih
                    rcases hih with ⟨h1, h2, h3⟩
                    refine ⟨h1, ?_, h3⟩
                    rw [h2, List.replicate_succ']
                    simp [List.append_assoc]
  have hseenOut := core_fst_of (core_fst_of hloop)
  have hprefOut := core_snd_of (core_fst_of hloop)
  have hbodyOut := core_snd_of hloop
  have htaut := core_comp core_tautPadBits core_fst
  have hbad := core_consBit_of (core_toUnary core_fst) true
  have hgood := core_append
    (core_append (core_append hprefOut (core_const [false])) htaut) hbodyOut
  exact (core_ite hseenOut hgood hbad).of_eq fun p => by
    have hf := hfold (sndWord p) [] (sndWord p) p rfl
    dsimp only at hf ⊢
    unfold padSatWord
    cases hp : SATCertificate.parseUnary (sndWord p) with
    | none =>
        rw [hp] at hf
        simp [hf, List.replicate_succ]
    | some mb =>
        rcases mb with ⟨m, body⟩
        rw [hp] at hf
        rcases hf with ⟨h1, h2, h3⟩
        rw [h1, h2, h3, List.append_nil]
        simp [SATCertificate.unary, List.append_assoc]

/-- Polynomial-time version of `padSatWord` in `PolyWordFn`. -/
theorem polyWordFn_padSatWord : PolyWordFn (fun p => padSatWord (fstWord p) (sndWord p)) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr core_padSatWord

/-- Every `InNP` language has a length-nondecreasing padding reduction `PolyPadRed` to
`SATCertificate.satWord`. -/
theorem inNP_polyPadRed_satWord {L : Lang} (hL : InNP L) :
    PolyPadRed L SATCertificate.satWord := by
  obtain ⟨f, hf_core, hred⟩ := inBM_NP_cookLevin_reduction ((inNP_iff_inBM_NP L).mp hL)
  let g : Word → Word := fun x => padSatWord x (f x)
  have hg_poly : PolyWordFn g :=
    (polyWordFn_iff_corePolyTimeFn g).mpr
      ((core_comp core_padSatWord (core_pair core_id hf_core)).of_eq fun x => by simp [g])
  obtain ⟨cg, kg, hglen⟩ := polyWordFn_length_bound hg_poly
  exact ⟨g, cg, kg, hg_poly, fun x => by rw [satWord_padSatWord, ← hred x],
    fun x => (padSatWord_length_bounds x (f x)).1, hglen⟩

/-- Window-uniform simulation from a single fixed `M_sat` agreeing with `SATCertificate.satWord`
on `[lo, hi]`: `M ∈ 𝒞` agrees with `L` on every length `m` with `lo ≤ m` and `A * (m + 1)^B ≤ hi`. -/
def WindowSimFromSAT (M_sat : Lang) (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ∃ (M : Lang) (A B : Nat), 𝒞 M ∧
    ∀ lo hi : Nat,
      SimulatesOnWindow M_sat SATCertificate.satWord lo hi →
      ∀ m : Nat, lo ≤ m → A * (m + 1) ^ B ≤ hi → SimulatesOnLen M L m

/-- Any language satisfying `WindowSimFromSAT M_sat 𝒞 L` lies in `ro-𝒞` whenever `M_sat` robustly
simulates `SATCertificate.satWord`. -/
theorem windowSimFromSAT_implies_ro {M_sat : Lang} {𝒞 : Lang → Prop} {L : Lang}
    (hwin : IsLogDenseLenSet (SimulatesOnLen M_sat SATCertificate.satWord))
    (hsim : WindowSimFromSAT M_sat 𝒞 L) :
    InRobustClass 𝒞 L := by
  rcases hsim with ⟨M, A, B, hM, hstep⟩
  refine ⟨M, hM, fun k N => ?_⟩
  let D := k * B + 2
  let N' := max N (max 2 (A * 2 ^ B))
  obtain ⟨n, hn, hagree⟩ := hwin D N'
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnc : A * 2 ^ B ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨n, hnN, fun m hm1 hm2 => ?_⟩
  have hhi : A * (m + 1) ^ B ≤ n ^ D := by
    have h1 : A * (m + 1) ^ B ≤ A * (n ^ k + 1) ^ B :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) B)
    have hnk1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    have h2 : (n ^ k + 1) ^ B ≤ (2 * n ^ k) ^ B := Nat.pow_le_pow_left (by omega) B
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : A * (n ^ k + 1) ^ B ≤ (A * 2 ^ B) * n ^ (k * B) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A h2
    have h4 : (A * 2 ^ B) * n ^ (k * B) ≤ n * n ^ (k * B) := Nat.mul_le_mul_right _ hnc
    have h5 : n * n ^ (k * B) = n ^ (k * B + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : n ^ (k * B + 1) ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hstep n (n ^ D) hagree m hm1 hhi

/-- Every `InNP` language satisfies `WindowSimFromSAT M_sat InP L` for any `M_sat ∈ InP`. -/
theorem np_windowSimFromSAT {M_sat : Lang} (hMsat : InP M_sat) {L : Lang} (hL : InNP L) :
    WindowSimFromSAT M_sat InP L := by
  obtain ⟨g, cg, kg, hg_poly, hred, hlo, hhi⟩ := inNP_polyPadRed_satWord hL
  refine ⟨fun x => M_sat (g x), cg, kg, inP_comp_polyWordFn hMsat hg_poly,
    fun lo hi hwin m hlo' hhi' x hx => ?_⟩
  have hglo : lo ≤ (g x).length := le_trans hlo' (hx ▸ hlo x)
  have hghi : (g x).length ≤ hi := by
    have h1 := hhi x; rw [hx] at h1; exact le_trans h1 hhi'
  dsimp only
  rw [hwin (g x).length hglo hghi (g x) rfl, ← hred x]

private theorem pairWord_bound_poly (d₀ : Nat) :
    ∀ x w : Word, w.length ≤ (x.length + 2) ^ d₀ →
      (pairWord x w).length + 1 ≤ (2 ^ d₀ + 4) * (x.length + 1) ^ max d₀ 1 := by
  intro x w hw
  rw [pairWord_length]
  have h1 : (x.length + 2) ^ d₀ ≤ 2 ^ d₀ * (x.length + 1) ^ d₀ := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d₀
  have h2 : (x.length + 1) ^ d₀ ≤ (x.length + 1) ^ max d₀ 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have h3 : x.length + 1 ≤ (x.length + 1) ^ max d₀ 1 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₀ 1)
  have h4 : 2 ^ d₀ * (x.length + 1) ^ d₀ ≤ 2 ^ d₀ * (x.length + 1) ^ max d₀ 1 :=
    Nat.mul_le_mul_left _ h2
  set M := (x.length + 1) ^ max d₀ 1
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc 2 * x.length + w.length + 1 + 1
      ≤ 2 * (x.length + 1) + 2 ^ d₀ * M := by omega
    _ ≤ 2 * M + 2 ^ d₀ * M := by omega
    _ ≤ (2 ^ d₀ + 4) * M := by rw [Nat.add_mul]; omega

/-- Inductive PH window-collapse engine: for every level `i`, every `L ∈ InSigmaP i` satisfies
`WindowSimFromSAT M_sat InP L` for any `M_sat ∈ InP`. -/
theorem ph_level_windowSimFromSAT {M_sat : Lang} (hMsat : InP M_sat) :
    ∀ (i : Nat) (L : Lang), InSigmaP i L → WindowSimFromSAT M_sat InP L := by
  intro i
  induction i with
  | zero =>
      intro L hL
      exact ⟨L, 1, 0, (inSigmaP_zero_iff_inP L).mp hL, fun _ _ _ _ _ _ _ _ => rfl⟩
  | succ i ih =>
      intro L hL
      rcases hL with ⟨degs, R, hR, hspec⟩
      set d₀ := degs 0
      let L' : Lang := fun p => altQuantSatBool true i (fun j => degs j.succ) (fun z => !R z) p
      have hL'_sig : InSigmaP i L' :=
        ⟨fun j => degs j.succ, fun z => !R z, inBM_P_not hR,
          fun p => altQuantSatBool_iff true i _ _ p⟩
      obtain ⟨M', A', B', hM'_P, hM'_win⟩ := ih L' hL'_sig
      let H : Lang := fun x =>
        (List.range ((x.length + 2) ^ d₀ + 1)).any fun len =>
          (PNP.SecondOrderPHHierarchy.allWordsOfLen len).any fun w => !M' (pairWord x w)
      have hH_NP : InNP H := by
        refine (inNP_iff_inSigmaP_one H).mpr ⟨fun _ => d₀, fun p => !M' p,
          inBM_P_not ((inP_iff_inBM_P M').mp hM'_P), fun x => ?_⟩
        simp only [H, altQuantSat, List.any_eq_true, List.mem_range,
          PNP.SecondOrderPHHierarchy.mem_allWordsOfLen_iff]
        constructor
        · rintro ⟨len, hlen, w, hw, hMw⟩
          exact ⟨w, by omega, hMw⟩
        · rintro ⟨w, hw, hMw⟩
          exact ⟨w.length, by omega, w, rfl, hMw⟩
      obtain ⟨M'', A'', B'', hM''_P, hM''_win⟩ := np_windowSimFromSAT hMsat hH_NP
      let K := max B'' (B' * max d₀ 1)
      let C := max A'' (A' * (2 ^ d₀ + 4) ^ B') + 1
      refine ⟨M'', C, K, hM''_P, fun lo hi hwin m hlo hhi x hx => ?_⟩
      have hhi'' : A'' * (m + 1) ^ B'' ≤ hi := by
        have h1 : A'' ≤ C := le_trans (le_max_left _ _) (Nat.le_succ _)
        have h2 : (m + 1) ^ B'' ≤ (m + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        exact le_trans (Nat.mul_le_mul h1 h2) hhi
      have hM''_eq : M'' x = H x := hM''_win lo hi hwin m hlo hhi'' x hx
      rw [hM''_eq]
      apply Bool.eq_iff_iff.mpr
      rw [hspec x]
      simp only [H, altQuantSat, List.any_eq_true, List.mem_range,
        PNP.SecondOrderPHHierarchy.mem_allWordsOfLen_iff]
      have hagree_w : ∀ w : Word, w.length ≤ (x.length + 2) ^ d₀ →
          ((!M' (pairWord x w)) = true ↔
            altQuantSat false i (fun j => degs j.succ) R (pairWord x w)) := by
        intro w hw
        have hplo : lo ≤ (pairWord x w).length := by
          rw [pairWord_length]; omega
        have hphi : A' * ((pairWord x w).length + 1) ^ B' ≤ hi := by
          have hp := pairWord_bound_poly d₀ x w hw
          have hpow := Nat.pow_le_pow_left hp B'
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max d₀ 1) B'] at hpow
          have h1 : A' * ((pairWord x w).length + 1) ^ B' ≤
              (A' * (2 ^ d₀ + 4) ^ B') * (x.length + 1) ^ (B' * max d₀ 1) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A' hpow
          have h2 : A' * (2 ^ d₀ + 4) ^ B' ≤ C := le_trans (le_max_right _ _) (Nat.le_succ _)
          have h3 : (x.length + 1) ^ (B' * max d₀ 1) ≤ (m + 1) ^ K := by
            rw [hx]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
          exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) hhi)
        have hM'eq := hM'_win lo hi hwin (pairWord x w).length hplo hphi (pairWord x w) rfl
        rw [hM'eq]
        dsimp only [L']
        rw [PNP.SecondOrderPHHierarchy.altQuantSatBool_neg]
        simp only [Bool.not_true, Bool.not_not]
        exact altQuantSatBool_iff false i _ R (pairWord x w)
      constructor
      · rintro ⟨len, hlen, w, hw, hMw⟩
        have hw_le : w.length ≤ (x.length + 2) ^ d₀ := by omega
        exact ⟨w, hw_le, (hagree_w w hw_le).mp hMw⟩
      · rintro ⟨w, hw, hsat⟩
        have hw_le : w.length ≤ (x.length + 2) ^ d₀ := hw
        exact ⟨w.length, by omega, w, rfl, (hagree_w w hw_le).mpr hsat⟩

/-- **Flagship Theorem 2A (`fs11_sat_in_ro_p_implies_ph_in_ro_p`):**
If `SATCertificate.satWord ∈ ro-P`, then `NP ⊆ ro-P`, `PH ⊆ ro-P`, and `PH ⊆ i.o.-P`. -/
theorem fs11_sat_in_ro_p_implies_ph_in_ro_p
    (hSat : InRobustClass InP SATCertificate.satWord) :
    (∀ L : Lang, InNP L → InRobustClass InP L) ∧
    (∀ L : Lang, InPH L → InRobustClass InP L) ∧
    (∀ L : Lang, InPH L → InIOClass InP L) := by
  rcases hSat with ⟨M_sat, hMsat, hwin⟩
  have hPH : ∀ L : Lang, InPH L → InRobustClass InP L := by
    rintro L ⟨i, hi⟩
    exact windowSimFromSAT_implies_ro hwin (ph_level_windowSimFromSAT hMsat i L hi)
  exact ⟨fun L hNP => hPH L (inNP_subset_inPH hNP), hPH,
    fun L hL => ro_subset_io (hPH L hL)⟩

/-- Corollary (`fs11_np_in_ro_p_implies_io_collapse`): `NP ⊆ ro-P` implies `PH ⊆ ro-P` and
`PH ⊆ i.o.-P`. -/
theorem fs11_np_in_ro_p_implies_io_collapse
    (hNP : ∀ L : Lang, InNP L → InRobustClass InP L) :
    (∀ L : Lang, InPH L → InRobustClass InP L) ∧
    (∀ L : Lang, InPH L → InIOClass InP L) :=
  let h := fs11_sat_in_ro_p_implies_ph_in_ro_p (hNP SATCertificate.satWord inNP_satWord)
  ⟨h.2.1, h.2.2⟩

/-! ### Robust Karp–Lipton Collapse (`SAT ∈ ro-P/poly ⇒ PH ⊆ ro-Σ_2^P`) -/

/-- Window-bounded completeness of `circuitSelfReduce` on padded formulas `padFormula N f`:
only circuit lengths `l` satisfying `4 * N + 6 ≤ l < |encodeFormula (padFormula N f)|` are ever
queried during downward self-reduction! -/
theorem circuitSelfReduce_complete_window (Cs : List PNP.OracleCircuit.Circuit) (N : Nat) :
    ∀ {m : Nat} (f : Formula m),
      (∀ l : Nat, 4 * N + 6 ≤ l → l < (SATCertificate.encodeFormula (padFormula N f)).length →
        ∃ C, Cs[l]? = some C ∧ ComputesSlice C SATCertificate.satWord l) →
      PNP.FiniteSearch.sat f = true →
      (padFormula N f).eval
        (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs (padFormula N f)) i) = true
  | 0, f, _, hf => by
      have h0 : (fun i : Fin 0 =>
          PNP.OracleCircuit.lookup (circuitSelfReduce Cs (padFormula N f)) i) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [h0]
      simp only [padFormula, Formula.eval, eval_tautFormulaAt, Bool.true_and]
      exact hf
  | m + 1, f, hCs, hf => by
      let g := padFormula N f
      have hlt0 : (SATCertificate.encodeFormula (g.restrict false)).length <
          (SATCertificate.encodeFormula g).length :=
        SATCertificate.encodeFormula_restrict_length_lt g false
      have hlt1 : (SATCertificate.encodeFormula (g.restrict true)).length <
          (SATCertificate.encodeFormula g).length :=
        SATCertificate.encodeFormula_restrict_length_lt g true
      have hge0 : 4 * N + 6 ≤ (SATCertificate.encodeFormula (g.restrict false)).length := by
        rw [show g.restrict false = padFormula N (f.restrict false) from restrict_padFormula N f false]
        exact encodeFormula_padFormula_ge N (f.restrict false)
      set w₀ := SATCertificate.encodeFormula (g.restrict false)
      obtain ⟨C₀, hC₀_get, _, _, hC₀_eval⟩ := hCs w₀.length hge0 hlt0
      have hq : queryCircuitTable Cs w₀ = PNP.FiniteSearch.sat (f.restrict false) := by
        simp only [queryCircuitTable, hC₀_get, hC₀_eval w₀ rfl]
        have hr0 : g.restrict false = padFormula N (f.restrict false) := restrict_padFormula N f false
        simp only [w₀, hr0, SATCertificate.satWord, SATCertificate.decodeFormula_encodeFormula,
          sat_padFormula]
      cases hsat0 : PNP.FiniteSearch.sat (f.restrict false) with
      | true =>
          change g.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs g) i) = true
          simp only [circuitSelfReduce]
          rw [show queryCircuitTable Cs (SATCertificate.encodeFormula (g.restrict false)) = true
            from hq.trans hsat0]
          simp only [↓reduceIte]
          have hassign : (fun i : Fin (m + 1) =>
              PNP.OracleCircuit.lookup (false :: circuitSelfReduce Cs (g.restrict false)) i.val) =
              PNP.FiniteSearch.extend false (fun i : Fin m =>
                PNP.OracleCircuit.lookup (circuitSelfReduce Cs (g.restrict false)) i.val) := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hassign, ← Formula.eval_restrict]
          rw [show g.restrict false = padFormula N (f.restrict false) from restrict_padFormula N f false]
          exact circuitSelfReduce_complete_window Cs N (f.restrict false)
            (fun l hl1 hl2 => hCs l hl1 (Nat.lt_trans (by
              have hrw : g.restrict false = padFormula N (f.restrict false) :=
                restrict_padFormula N f false
              simpa only [w₀, hrw] using hl2) hlt0)) hsat0
      | false =>
          have hsat1 : PNP.FiniteSearch.sat (f.restrict true) = true := by
            simpa only [PNP.FiniteSearch.sat, hsat0, Bool.false_or] using hf
          change g.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs g) i) = true
          simp only [circuitSelfReduce]
          rw [show queryCircuitTable Cs (SATCertificate.encodeFormula (g.restrict false)) = false
            from hq.trans hsat0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hassign : (fun i : Fin (m + 1) =>
              PNP.OracleCircuit.lookup (true :: circuitSelfReduce Cs (g.restrict true)) i.val) =
              PNP.FiniteSearch.extend true (fun i : Fin m =>
                PNP.OracleCircuit.lookup (circuitSelfReduce Cs (g.restrict true)) i.val) := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hassign, ← Formula.eval_restrict]
          rw [show g.restrict true = padFormula N (f.restrict true) from restrict_padFormula N f true]
          exact circuitSelfReduce_complete_window Cs N (f.restrict true)
            (fun l hl1 hl2 => hCs l hl1 (Nat.lt_trans (by
              simpa [g, restrict_padFormula] using hl2) hlt1)) hsat1

/-- Soundness and window-bounded completeness of `satSelfReduceSpecFn` on `padSatWord anchor phi`:
1. Unconditional soundness for ANY adversarial circuit list `clist'`.
2. Completeness requiring valid circuits ONLY on lengths `l` with
   `4 * anchor.length + 6 ≤ l < (padSatWord anchor phi).length`. -/
theorem satSelfReduceSpecFn_padSatWord_sound_complete (anchor phi : Word) :
    (∀ clist' : Word,
      satSelfReduceSpecFn (pairWord (padSatWord anchor phi) clist') = true →
        SATCertificate.satWord phi = true) ∧
    (∀ Cs : List PNP.OracleCircuit.Circuit,
      (∀ l : Nat, 4 * anchor.length + 6 ≤ l → l < (padSatWord anchor phi).length →
        ∃ C, Cs[l]? = some C ∧ ComputesSlice C SATCertificate.satWord l) →
      SATCertificate.satWord phi = true →
      satSelfReduceSpecFn (pairWord (padSatWord anchor phi) (encodePureCircuitList Cs)) = true) := by
  refine ⟨fun clist' htrue => ?_, fun Cs hCs hsat => ?_⟩
  · have hspec := satSelfReduceProg_spec (padSatWord anchor phi) clist'
    have hsound := (satSelfReduceProg_sound_and_complete (padSatWord anchor phi)).1 clist'
    have hsat_pad : SATCertificate.satWord (padSatWord anchor phi) = true :=
      hsound (by rw [hspec, show pairPacket (padSatWord anchor phi) clist' =
        pairWord (padSatWord anchor phi) clist' from rfl, htrue])
    rwa [satWord_padSatWord] at hsat_pad
  · cases hdec : SATCertificate.decodeFormula phi with
    | none => simp [SATCertificate.satWord, hdec] at hsat
    | some nf =>
        rcases nf with ⟨m, f⟩
        have hphi := SATCertificate.decodeFormula_sound hdec
        have hsat_f : PNP.FiniteSearch.sat f = true := by
          simpa [SATCertificate.satWord, hdec] using hsat
        have hpad_eq : padSatWord anchor phi =
            SATCertificate.encodeFormula (padFormula anchor.length f) := by
          rw [hphi, padSatWord_encodeFormula]
        simp only [satSelfReduceSpecFn, pairWord_eq_pairProof,
          PNP.OptimalProofSystems.unpackPairProof_pairProof,
          hpad_eq, SATCertificate.decodeFormula_encodeFormula]
        have hacc : (selfReduceLoopFn (encodePureCircuitList Cs) m
            (SATCertificate.encodeFormula (padFormula anchor.length f))).1 =
            circuitSelfReduce Cs (padFormula anchor.length f) := by
          simpa [selfReduceLoopFn] using
            selfReduceLoopFn_encodeFormula Cs (padFormula anchor.length f) []
        rw [hacc]
        exact circuitSelfReduce_complete_window Cs anchor.length f
          (fun l hl1 hl2 => hCs l hl1 (by rwa [hpad_eq])) hsat_f

private theorem headD_evalTransducer_of_evaluate {p : PNP.BinaryMachine.Program} {arg : Word}
    {t : Nat} {b : Bool} (h : PNP.BinaryMachine.evaluate p arg t = some b) :
    ((evalTransducer p arg t).getD []).headD false = b := by
  unfold evalTransducer
  unfold PNP.BinaryMachine.evaluate PNP.BinaryMachine.haltOutput at h
  unfold PNP.HeytingFPBinaryBridge.haltWordOutput PNP.HeytingFPBinaryBridge.isHaltConfig
  cases hl : PNP.BinaryMachine.lookup p
      (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial arg)).1.1
      (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial arg)).1.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl, Option.bind_some] at h ⊢
      by_cases h0 : ins.2 = 0
      · simp only [h0, ↓reduceIte, beq_self_eq_true, Option.getD_some] at h ⊢
        rcases hcfg : (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial arg)).1 with
          ⟨q, l, head, r⟩
        rw [hcfg] at h
        dsimp only at h
        cases head with
        | none => cases h
        | some b' =>
            cases Option.some.inj h
            rfl
      · simp only [h0, ↓reduceIte] at h; cases h

private theorem bm_eval_mono {p : PNP.BinaryMachine.Program} {x : Word} {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (h : PNP.BinaryMachine.evaluate p x f₁ = some b) :
    PNP.BinaryMachine.evaluate p x f₂ = some b := by
  rw [PNP.BinaryMachine.evaluate_spec] at h ⊢
  rcases h with ⟨t, ht, final, hex, hout⟩
  exact ⟨t, le_trans ht hle, final, hex, hout⟩

private theorem core_const_unary_pow10 :
    ∃ fcw : Word → Word, CorePolyTimeFn fcw ∧
      ∀ x : Word, 32 * (60000000000000 * 5 ^ 5 + 3) ≤ (fcw x).length + 1 := by
  have h10 : CorePolyTimeFn (fun _ : Word => List.replicate 10 true) := core_const _
  have h2 := core_unaryLenMul h10 h10
  have h4 := core_unaryLenMul h2 h2
  have h8 := core_unaryLenMul h4 h4
  have h16 := core_unaryLenMul h8 h8
  have h18 := core_unaryLenMul h16 h2
  have h20 := core_unaryLenMul h18 h2
  refine ⟨_, h20, fun _ => ?_⟩
  simp only [List.length_replicate]
  decide

/-- For any two polynomial-time functions `f₁, f₂`, evaluating `satSelfReduceSpecFn` on
`pairWord (f₁ u) (f₂ u)` is in `CorePolyTimeFn` (hence `InP`). -/
theorem core_satSelfReduceSpecFn_pair {f₁ f₂ : Word → Word}
    (h₁ : CorePolyTimeFn f₁) (h₂ : CorePolyTimeFn f₂) :
    CorePolyTimeFn (fun u => [satSelfReduceSpecFn (pairWord (f₁ u) (f₂ u))]) := by
  obtain ⟨fcw, hfcw, hge⟩ := core_const_unary_pow10
  have hbm := core_evalBMCodeBounded (core_const (encBMProg satSelfReduceProg))
    (core_pair h₁ h₂) hfcw 5
  refine (core_headBool hbm).of_eq fun u => ?_
  rw [evalBMCodeBounded_eq]
  congr 1
  have hspec := satSelfReduceProg_spec (f₁ u) (f₂ u)
  have hpow : ((pairWord (f₁ u) (f₂ u)).length + 2) ^ 5 ≤
      32 * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5 := by
    calc ((pairWord (f₁ u) (f₂ u)).length + 2) ^ 5
        ≤ (2 * ((pairWord (f₁ u) (f₂ u)).length + 1)) ^ 5 :=
          Nat.pow_le_pow_left (by omega) 5
      _ = 32 * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5 := by rw [Nat.mul_pow]
  have hmono : bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket (f₁ u) (f₂ u)) ≤
      ((fcw u).length + 1) * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5 := by
    calc bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket (f₁ u) (f₂ u))
        = (60000000000000 * 5 ^ 5 + 3) * ((pairWord (f₁ u) (f₂ u)).length + 2) ^ 5 := rfl
      _ ≤ (60000000000000 * 5 ^ 5 + 3) * (32 * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5) :=
          Nat.mul_le_mul_left _ hpow
      _ = (32 * (60000000000000 * 5 ^ 5 + 3)) * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5 := by
          ring
      _ ≤ ((fcw u).length + 1) * ((pairWord (f₁ u) (f₂ u)).length + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (hge u)
  exact headD_evalTransducer_of_evaluate (bm_eval_mono hmono hspec)

/-- Window-uniform simulation from a fixed circuit-size parameter `(c_s, k_s)` for
`SATCertificate.satWord` on `[lo, hi]`: `M ∈ 𝒞` agrees with `L` on every length `m` with `lo ≤ m`
and `A * (m + 1)^B ≤ hi`. -/
def WindowSimFromSATCircuits (c_s k_s : Nat) (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ∃ (M : Lang) (A B : Nat), 𝒞 M ∧
    ∀ lo hi : Nat,
      (∀ l : Nat, lo ≤ l → l ≤ hi → HasCircuitOfBitSize SATCertificate.satWord l (c_s * (l + 1) ^ k_s)) →
      ∀ m : Nat, lo ≤ m → A * (m + 1) ^ B ≤ hi → SimulatesOnLen M L m

/-- Any language satisfying `WindowSimFromSATCircuits c_s k_s 𝒞 L` lies in `ro-𝒞` whenever
`SATCertificate.satWord` has `c_s * (l + 1) ^ k_s` circuits on a log-dense set of lengths. -/
theorem windowSimFromSATCircuits_implies_ro {c_s k_s : Nat} {𝒞 : Lang → Prop} {L : Lang}
    (hwin : IsLogDenseLenSet (fun l => HasCircuitOfBitSize SATCertificate.satWord l (c_s * (l + 1) ^ k_s)))
    (hsim : WindowSimFromSATCircuits c_s k_s 𝒞 L) :
    InRobustClass 𝒞 L := by
  rcases hsim with ⟨M, A, B, hM, hstep⟩
  refine ⟨M, hM, fun k N => ?_⟩
  let D := k * B + 2
  let N' := max N (max 2 (A * 2 ^ B))
  obtain ⟨n, hn, hcirc⟩ := hwin D N'
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnc : A * 2 ^ B ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨n, hnN, fun m hm1 hm2 => ?_⟩
  have hhi : A * (m + 1) ^ B ≤ n ^ D := by
    have h1 : A * (m + 1) ^ B ≤ A * (n ^ k + 1) ^ B :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) B)
    have hnk1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    have h2 : (n ^ k + 1) ^ B ≤ (2 * n ^ k) ^ B := Nat.pow_le_pow_left (by omega) B
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : A * (n ^ k + 1) ^ B ≤ (A * 2 ^ B) * n ^ (k * B) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A h2
    have h4 : (A * 2 ^ B) * n ^ (k * B) ≤ n * n ^ (k * B) := Nat.mul_le_mul_right _ hnc
    have h5 : n * n ^ (k * B) = n ^ (k * B + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : n ^ (k * B + 1) ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hstep n (n ^ D) hcirc m hm1 hhi

/-- **Core Robust Karp–Lipton Step (`pi2_windowSimFromSATCircuits`):**
Given fixed circuit size parameters `(c_s, k_s)`, every `L ∈ InPiP 2` has ONE fixed
`M ∈ InSigmaP 2` that agrees with `L` on every length `m` inside any SAT circuit window `[lo, hi]`
with `lo ≤ m` and `A * (m + 1)^B ≤ hi`. -/
theorem pi2_windowSimFromSATCircuits (c_s k_s : Nat) {L : Lang} (hL : InPiP 2 L) :
    WindowSimFromSATCircuits c_s k_s (InSigmaP 2) L := by
  rcases hL with ⟨degs, R, hR, hspec⟩
  set d₀ := degs 0
  set d₁ := degs 1
  let L₁ : Lang := fun z => altQuantSatBool true 1 (fun _ => d₁) R z
  have hL₁_NP : InNP L₁ :=
    (inNP_iff_inSigmaP_one L₁).mpr ⟨fun _ => d₁, R, hR, fun z => altQuantSatBool_iff true 1 _ R z⟩
  obtain ⟨f, hf_core, hred_f⟩ := inBM_NP_cookLevin_reduction ((inNP_iff_inBM_NP L₁).mp hL₁_NP)
  obtain ⟨cf, kf, hflen⟩ := polyWordFn_length_bound ((polyWordFn_iff_corePolyTimeFn f).mpr hf_core)
  -- Bound on `|padSatWord x (f (pairWord x u))|` for `|u| ≤ (|x| + 2)^d₀`:
  let dPair := max d₀ 1
  let cPair := 2 ^ d₀ + 4
  let Bmax : Nat := max (kf * dPair) 1
  let Amax : Nat := cf * cPair ^ kf + 12
  have hpad_le : ∀ (x u : Word), u.length ≤ (x.length + 2) ^ d₀ →
      (padSatWord x (f (pairWord x u))).length ≤ Amax * (x.length + 1) ^ Bmax := by
    intro x u hu
    have hp := pairWord_bound_poly d₀ x u hu
    have hpow := Nat.pow_le_pow_left hp kf
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dPair kf] at hpow
    have hfx : (f (pairWord x u)).length ≤
        (cf * cPair ^ kf) * (x.length + 1) ^ (kf * dPair) := by
      have h1 := hflen (pairWord x u)
      have h2 := Nat.mul_le_mul_left cf hpow
      rw [← Nat.mul_assoc] at h2
      exact le_trans h1 h2
    have hpad := (padSatWord_length_bounds x (f (pairWord x u))).2
    have h1 : (x.length + 1) ^ (kf * dPair) ≤ (x.length + 1) ^ Bmax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h2 : x.length + 1 ≤ (x.length + 1) ^ Bmax := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ 1)
    have h3 : 1 ≤ (x.length + 1) ^ Bmax := Nat.one_le_pow _ _ (Nat.succ_pos _)
    set P := (x.length + 1) ^ Bmax
    have hfx2 : (f (pairWord x u)).length ≤ (cf * cPair ^ kf) * P :=
      le_trans hfx (Nat.mul_le_mul_left _ h1)
    dsimp only [Amax]
    rw [Nat.add_mul]
    omega
  -- Polynomial degree `D_pkt` dominating the circuit-list witness length `(encodePureCircuitList Cs).length`:
  let Ccirc := c_s + 20
  let Kcirc := max k_s 1
  let Cpkt := (Amax + 1) * (2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2) + 2
  let Dpkt := Cpkt + Bmax * (Kcirc + 1) + 4
  -- Base `InP` predicate `PverB (pairWord (pairWord x clist) u)` checking `satSelfReduceSpecFn`:
  let PverB : Lang := fun z =>
    let x := fstWord (fstWord z)
    let clist := sndWord (fstWord z)
    let u := sndWord z
    !decide (u.length ≤ (x.length + 2) ^ d₀) ||
      satSelfReduceSpecFn (pairWord (padSatWord x (f (pairWord x u))) clist)
  have hPverB_P : PNP.SecondOrderBoundedArith.InBM_P PverB := by
    refine (inBM_P_iff_corePolyTimeFn PverB).mpr ?_
    have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
    have hcl : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
    have hu : CorePolyTimeFn (fun z => sndWord z) := core_snd
    have hcond : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ ((fstWord (fstWord z)).length + 2) ^ d₀)]) :=
      (PNP.SecondOrderPHHierarchy.core_lenLe hu (core_polyPlusTwoUnary hx d₀)).of_eq fun z => by
        simp only [List.length_replicate]
    have hphi : CorePolyTimeFn (fun z =>
        padSatWord (fstWord (fstWord z)) (f (pairWord (fstWord (fstWord z)) (sndWord z)))) :=
      (core_comp core_padSatWord (core_pair hx (core_comp hf_core (core_pair hx hu)))).of_eq
        fun z => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hsr := core_satSelfReduceSpecFn_pair hphi hcl
    exact core_orBool (core_notBool hcond) hsr
  let degsM : Fin 2 → Nat := fun j => if j.val = 0 then Dpkt else d₀
  let M : Lang := fun x => altQuantSatBool true 2 degsM PverB x
  have hM_sig2 : InSigmaP 2 M :=
    ⟨degsM, PverB, hPverB_P, fun x => altQuantSatBool_iff true 2 degsM PverB x⟩
  refine ⟨M, Amax + 1, Bmax, hM_sig2, fun lo hi hcirc m hlo hhi x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [altQuantSatBool_iff, hspec x]
  dsimp only [altQuantSat, degsM]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    fstWord_pairWord, sndWord_pairWord, PverB, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · -- Unconditional soundness:
    rintro ⟨clist, _, hall⟩ u hu
    have hu' : u.length ≤ ((pairWord x clist).length + 2) ^ d₀ :=
      Nat.le_trans hu (Nat.pow_le_pow_left (by rw [pairWord_length]; omega) d₀)
    have h1 := hall u hu'
    rcases h1 with hnot | hsr
    · exact absurd hu hnot
    · have hsat := (satSelfReduceSpecFn_padSatWord_sound_complete x (f (pairWord x u))).1 clist hsr
      rw [← hred_f (pairWord x u)] at hsat
      have hL1 := (altQuantSatBool_iff true 1 (fun _ => d₁) R (pairWord x u)).mp hsat
      exact hL1
  · -- Window completeness:
    intro hLx
    set Mtop := Amax * (m + 1) ^ Bmax
    have hMtop_le_hi : Mtop ≤ hi := by
      have h1 : Amax * (m + 1) ^ Bmax ≤ (Amax + 1) * (m + 1) ^ Bmax :=
        Nat.mul_le_mul_right _ (Nat.le_succ Amax)
      exact le_trans h1 hhi
    -- Construct circuit list `Cs` of length `Mtop + 1` using real circuits for `l ∈ [lo, Mtop]`
    -- and `constFalseCircuit l` for `l < lo` (never queried by padded formulas!).
    have hbuild : ∀ l < Mtop + 1, ∃ C : PNP.OracleCircuit.Circuit,
        (PNP.OracleCircuit.encode C).length ≤ Ccirc * (Mtop + 1) ^ Kcirc ∧
        (lo ≤ l → ComputesSlice C SATCertificate.satWord l) := by
      intro l hl
      by_cases hlo_l : lo ≤ l
      · obtain ⟨C, hCsize, hCcomp⟩ := hcirc l hlo_l (by omega)
        refine ⟨C, ?_, fun _ => hCcomp⟩
        have h1 : (l + 1) ^ k_s ≤ (Mtop + 1) ^ Kcirc :=
          le_trans (Nat.pow_le_pow_left (by omega) k_s)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
        calc (PNP.OracleCircuit.encode C).length
            ≤ c_s * (l + 1) ^ k_s := hCsize
          _ ≤ c_s * (Mtop + 1) ^ Kcirc := Nat.mul_le_mul_left c_s h1
          _ ≤ Ccirc * (Mtop + 1) ^ Kcirc := Nat.mul_le_mul_right _ (by omega)
      · refine ⟨constFalseCircuit l, ?_, fun h => absurd h hlo_l⟩
        have h1 : (PNP.OracleCircuit.encode (constFalseCircuit l)).length = l + 7 := by
          simp [constFalseCircuit, PNP.OracleCircuit.encode, PNP.OracleCircuit.encodeGates,
            PNP.OracleCircuit.encodeGate, PNP.OracleCircuit.unary_length]
        have h2 : Mtop + 1 ≤ (Mtop + 1) ^ Kcirc := by
          simpa only [Nat.pow_one] using
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k_s 1)
        have h3 : 1 ≤ (Mtop + 1) ^ Kcirc := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp only [Ccirc]
        rw [Nat.add_mul]; omega
    obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (Mtop + 1) hbuild
    let clist := encodePureCircuitList Cs
    have hclist_len : clist.length ≤ (x.length + 2) ^ Dpkt := by
      have hB_item : ∀ w ∈ Cs.map (fun C => PNP.OracleCircuit.encode (purifyCircuit C)),
          w.length ≤ Ccirc * (Mtop + 1) ^ Kcirc := by
        intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨C, hC, rfl⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hC
        exact le_trans (encode_purifyCircuit_length_le _) (hCs l hl).1
      have hewl := PNP.UniformOMCollapse.encodeWordList_length_le
        (Ccirc * (Mtop + 1) ^ Kcirc) _ hB_item
      simp only [List.length_map, hCs_len] at hewl
      have hMtop1 : Mtop + 1 ≤ (Amax + 1) * (m + 1) ^ Bmax := by
        have h1 : 1 ≤ (m + 1) ^ Bmax := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc Mtop + 1 = Amax * (m + 1) ^ Bmax + 1 := rfl
          _ ≤ Amax * (m + 1) ^ Bmax + (m + 1) ^ Bmax := Nat.add_le_add_left h1 _
          _ = (Amax + 1) * (m + 1) ^ Bmax := by ring
      have hMtop_pow : (Mtop + 1) ^ Kcirc ≤ (Amax + 2) ^ Kcirc * (m + 1) ^ (Bmax * Kcirc) := by
        have h1 : Mtop + 1 ≤ (Amax + 2) * (m + 1) ^ Bmax :=
          le_trans hMtop1 (Nat.mul_le_mul_right _ (by omega))
        have h2 := Nat.pow_le_pow_left h1 Kcirc
        rw [Nat.mul_pow, ← Nat.pow_mul] at h2
        exact h2
      have hterm : 2 * (Ccirc * (Mtop + 1) ^ Kcirc) + 2 ≤
          (2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2) * (m + 1) ^ (Bmax * Kcirc) := by
        have h1 : 2 ≤ 2 * (m + 1) ^ (Bmax * Kcirc) := by
          have := Nat.one_le_pow (Bmax * Kcirc) (m + 1) (Nat.succ_pos m); omega
        have h2 : 2 * (Ccirc * (Mtop + 1) ^ Kcirc) ≤
            2 * (Ccirc * (Amax + 2) ^ Kcirc) * (m + 1) ^ (Bmax * Kcirc) := by
          calc 2 * (Ccirc * (Mtop + 1) ^ Kcirc)
              = (2 * Ccirc) * (Mtop + 1) ^ Kcirc := by ring
            _ ≤ (2 * Ccirc) * ((Amax + 2) ^ Kcirc * (m + 1) ^ (Bmax * Kcirc)) :=
                Nat.mul_le_mul_left _ hMtop_pow
            _ = 2 * (Ccirc * (Amax + 2) ^ Kcirc) * (m + 1) ^ (Bmax * Kcirc) := by ring
        calc 2 * (Ccirc * (Mtop + 1) ^ Kcirc) + 2
            ≤ 2 * (Ccirc * (Amax + 2) ^ Kcirc) * (m + 1) ^ (Bmax * Kcirc) +
                2 * (m + 1) ^ (Bmax * Kcirc) := Nat.add_le_add h2 h1
          _ = (2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2) * (m + 1) ^ (Bmax * Kcirc) := by ring
      have hprod : (Mtop + 1) * (2 * (Ccirc * (Mtop + 1) ^ Kcirc) + 2) + 1 ≤
          Cpkt * (m + 1) ^ (Bmax * (Kcirc + 1)) := by
        have h1 := Nat.mul_le_mul hMtop1 hterm
        have hpow_add : (m + 1) ^ Bmax * (m + 1) ^ (Bmax * Kcirc) =
            (m + 1) ^ (Bmax * (Kcirc + 1)) := by
          rw [← Nat.pow_add]; congr 1; ring
        have hre : (Amax + 1) * (m + 1) ^ Bmax *
            ((2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2) * (m + 1) ^ (Bmax * Kcirc)) =
            ((Amax + 1) * (2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2)) *
              (m + 1) ^ (Bmax * (Kcirc + 1)) := by
          rw [← hpow_add]; ring
        rw [hre] at h1
        set R1 := (Amax + 1) * (2 * (Ccirc * (Amax + 2) ^ Kcirc) + 2)
        set P := (m + 1) ^ (Bmax * (Kcirc + 1))
        have hp1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h2 : R1 * P + 1 ≤ (R1 + 2) * P := by rw [Nat.add_mul]; omega
        exact le_trans (Nat.add_le_add_right h1 1) h2
      have hCpkt_pow : Cpkt ≤ (x.length + 2) ^ Cpkt :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) Cpkt)
      have hmpow : (m + 1) ^ (Bmax * (Kcirc + 1)) ≤ (x.length + 2) ^ (Bmax * (Kcirc + 1)) := by
        rw [hx]; exact Nat.pow_le_pow_left (by omega) _
      have hewl' : clist.length ≤ (Mtop + 1) * (2 * (Ccirc * (Mtop + 1) ^ Kcirc) + 2) + 1 := hewl
      calc clist.length
          ≤ Cpkt * (m + 1) ^ (Bmax * (Kcirc + 1)) := le_trans hewl' hprod
        _ ≤ (x.length + 2) ^ Cpkt * (x.length + 2) ^ (Bmax * (Kcirc + 1)) :=
            Nat.mul_le_mul hCpkt_pow hmpow
        _ = (x.length + 2) ^ (Cpkt + Bmax * (Kcirc + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ (x.length + 2) ^ Dpkt := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨clist, hclist_len, fun u _ => ?_⟩
    by_cases hu : u.length ≤ (x.length + 2) ^ d₀
    · right
      have hsat_f : SATCertificate.satWord (f (pairWord x u)) = true := by
        rw [← hred_f (pairWord x u)]
        exact (altQuantSatBool_iff true 1 (fun _ => d₁) R (pairWord x u)).mpr (hLx u hu)
      refine (satSelfReduceSpecFn_padSatWord_sound_complete x (f (pairWord x u))).2 Cs
        (fun l hl1 hl2 => ?_) hsat_f
      have hplen := hpad_le x u hu
      rw [hx] at hplen
      have hl_lt : l < Cs.length := by rw [hCs_len]; omega
      have hlo_l : lo ≤ l := by omega
      exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2 hlo_l⟩
    · left; exact hu

private theorem inSigmaP_two_merge_ex {d₀ : Nat} {L' : Lang} (hL' : InSigmaP 2 L') :
    InSigmaP 2 (fun x =>
      (List.range ((x.length + 2) ^ d₀ + 1)).any fun len =>
        (PNP.SecondOrderPHHierarchy.allWordsOfLen len).any fun w => L' (pairWord x w)) := by
  let Q : Lang := fun z =>
    (PNP.SecondOrderPHHierarchy.allWordsOfLen (sndWord z).length).any fun w =>
      L' (pairWord (fstWord z) w)
  have hQ : InBM_SigmaP 2 Q := by
    have hpre : InBM_SigmaP 2 (fun p => L' (pairWord (fstWord (fstWord p)) (sndWord p))) :=
      inBM_Alt_precomp_core hL' (core_pair (core_fst_of core_fst) core_snd)
    rcases inBM_SigmaP_exStr (k := 1) core_snd hpre with ⟨degs, R, hR, hspec⟩
    refine ⟨degs, R, hR, fun z => ?_⟩
    rw [← hspec z]
    simp only [Q, fstWord_pairWord, sndWord_pairWord]
  have hb : CorePolyTimeFn (fun x => List.replicate ((x.length + 2) ^ d₀ + 1) true) :=
    core_consBit_of (core_polyPlusTwoUnary core_id d₀) true
  have hres := inBM_SigmaP_bEx (k := 1) hb hQ
  rcases hres with ⟨degs, R, hR, hspec⟩
  refine ⟨degs, R, hR, fun x => ?_⟩
  rw [← hspec x]
  simp only [Q, List.length_replicate, fstWord_pairWord, sndWord_pairWord]

/-- Inductive full-PH Robust Karp–Lipton engine: for every level `i` and every `L ∈ InSigmaP i`,
`L` satisfies `WindowSimFromSATCircuits c_s k_s (InSigmaP 2) L`. -/
theorem ph_level_windowSimFromSATCircuits (c_s k_s : Nat) :
    ∀ (i : Nat) (L : Lang), InSigmaP i L → WindowSimFromSATCircuits c_s k_s (InSigmaP 2) L := by
  intro i
  induction i with
  | zero =>
      intro L hL
      exact ⟨L, 1, 0, inBM_SigmaP_mono (by omega) hL, fun _ _ _ _ _ _ _ _ => rfl⟩
  | succ i ih =>
      by_cases hi : i + 1 ≤ 2
      · intro L hL
        exact ⟨L, 1, 0, inBM_SigmaP_mono hi hL, fun _ _ _ _ _ _ _ _ => rfl⟩
      · intro L hL
        rcases hL with ⟨degs, R, hR, hspec⟩
        set d₀ := degs 0
        let L' : Lang := fun p => altQuantSatBool true i (fun j => degs j.succ) (fun z => !R z) p
        have hL'_sig : InSigmaP i L' :=
          ⟨fun j => degs j.succ, fun z => !R z, inBM_P_not hR,
            fun p => altQuantSatBool_iff true i _ _ p⟩
        obtain ⟨M', A', B', hM'_sig2, hM'_win⟩ := ih L' hL'_sig
        have hM'c_pi2 : InPiP 2 (complLang M') := (inPiP_compl_iff_inSigmaP 2 M').mpr hM'_sig2
        obtain ⟨M'', A'', B'', hM''_sig2, hM''_win⟩ :=
          pi2_windowSimFromSATCircuits c_s k_s hM'c_pi2
        let M : Lang := fun x =>
          (List.range ((x.length + 2) ^ d₀ + 1)).any fun len =>
            (PNP.SecondOrderPHHierarchy.allWordsOfLen len).any fun w => M'' (pairWord x w)
        have hM_sig2 : InSigmaP 2 M := inSigmaP_two_merge_ex hM''_sig2
        let K := max B' B'' * max d₀ 1
        let C := max A' A'' * (2 ^ d₀ + 4) ^ max B' B'' + 1
        refine ⟨M, C, K, hM_sig2, fun lo hi hcirc m hlo hhi x hx => ?_⟩
        apply Bool.eq_iff_iff.mpr
        rw [hspec x]
        simp only [M, altQuantSat, List.any_eq_true, List.mem_range,
          PNP.SecondOrderPHHierarchy.mem_allWordsOfLen_iff]
        have hagree_w : ∀ w : Word, w.length ≤ (x.length + 2) ^ d₀ →
            (M'' (pairWord x w) = true ↔
              altQuantSat false i (fun j => degs j.succ) R (pairWord x w)) := by
          intro w hw
          have hplo : lo ≤ (pairWord x w).length := by rw [pairWord_length]; omega
          have hp := pairWord_bound_poly d₀ x w hw
          have hphi_gen : ∀ A B : Nat, A ≤ max A' A'' → B ≤ max B' B'' →
              A * ((pairWord x w).length + 1) ^ B ≤ hi := by
            intro A B hA hB
            have hp1 : ((pairWord x w).length + 1) ^ B ≤ ((pairWord x w).length + 1) ^ max B' B'' :=
              Nat.pow_le_pow_right (Nat.succ_pos _) hB
            have hpow := Nat.pow_le_pow_left hp (max B' B'')
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max d₀ 1) (max B' B'')] at hpow
            have h1 : A * ((pairWord x w).length + 1) ^ B ≤
                (max A' A'' * (2 ^ d₀ + 4) ^ max B' B'') * (x.length + 1) ^ K := by
              calc A * ((pairWord x w).length + 1) ^ B
                  ≤ max A' A'' * ((pairWord x w).length + 1) ^ max B' B'' :=
                    Nat.mul_le_mul hA hp1
                _ ≤ max A' A'' * ((2 ^ d₀ + 4) ^ max B' B'' * (x.length + 1) ^ K) :=
                    Nat.mul_le_mul_left _ hpow
                _ = (max A' A'' * (2 ^ d₀ + 4) ^ max B' B'') * (x.length + 1) ^ K := by ring
            have h2 : max A' A'' * (2 ^ d₀ + 4) ^ max B' B'' ≤ C := Nat.le_succ _
            rw [hx] at h1
            exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ h2) hhi)
          have h1 := hM''_win lo hi hcirc (pairWord x w).length hplo
            (hphi_gen A'' B'' (le_max_right _ _) (le_max_right _ _)) (pairWord x w) rfl
          have h2 := hM'_win lo hi hcirc (pairWord x w).length hplo
            (hphi_gen A' B' (le_max_left _ _) (le_max_left _ _)) (pairWord x w) rfl
          rw [h1, complLang, h2]
          dsimp only [L']
          rw [PNP.SecondOrderPHHierarchy.altQuantSatBool_neg]
          simp only [Bool.not_true, Bool.not_not]
          exact altQuantSatBool_iff false i _ R (pairWord x w)
        constructor
        · rintro ⟨len, hlen, w, hw, hMw⟩
          have hw_le : w.length ≤ (x.length + 2) ^ d₀ := by omega
          exact ⟨w, hw_le, (hagree_w w hw_le).mp hMw⟩
        · rintro ⟨w, hw, hsat⟩
          have hw_le : w.length ≤ (x.length + 2) ^ d₀ := hw
          exact ⟨w.length, by omega, w, rfl, (hagree_w w hw_le).mpr hsat⟩

/-- **Flagship Theorem 2B (`fs11_robust_karp_lipton_transfer`):**
If `SATCertificate.satWord ∈ InRobustPPoly`, then every `Π_2^P` language lies in `ro-Σ_2^P`. -/
theorem fs11_robust_karp_lipton_transfer
    (hSat : InRobustPPoly SATCertificate.satWord) :
    ∀ L : Lang, InPiP 2 L → InRobustClass (InSigmaP 2) L := by
  rcases hSat with ⟨c_s, k_s, hwin⟩
  intro L hL
  exact windowSimFromSATCircuits_implies_ro hwin (pi2_windowSimFromSATCircuits c_s k_s hL)

/-- **Flagship Theorem 2C (`fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2`):**
Full Robust Karp–Lipton Collapse: `SAT ∈ ro-P/poly` collapses the entire Polynomial Hierarchy
robustly into `ro-Σ_2^P` (and `i.o.-Σ_2^P`). -/
theorem fs11_sat_in_ro_ppoly_implies_ph_in_ro_sigma2
    (hSat : InRobustClass InPPoly SATCertificate.satWord) :
    (∀ L : Lang, InPH L → InRobustClass (InSigmaP 2) L) ∧
    (∀ L : Lang, InPH L → InIOClass (InSigmaP 2) L) := by
  obtain ⟨c_s, k_s, hwin⟩ := (inRobustClass_inPPoly_iff_inRobustPPoly _).mp hSat
  have hPH : ∀ L : Lang, InPH L → InRobustClass (InSigmaP 2) L := by
    rintro L ⟨i, hi⟩
    exact windowSimFromSATCircuits_implies_ro hwin (ph_level_windowSimFromSATCircuits c_s k_s i L hi)
  exact ⟨hPH, fun L hL => ro_subset_io (hPH L hL)⟩

/-! ## Section 3: Flagship Theorem 3 — Strict `P ⊊ ro-P ⊊ i.o.-P` Inside `E` -/

private theorem log2_mono_le {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b :=
  PNP.UniversalMachineNKt.log2_le_of_lt_two_pow a (Nat.log2 b)
    (Nat.lt_of_le_of_lt h (PNP.UniversalMachineNKt.lt_two_pow_log2_succ b))

private theorem two_pow_log2_le : ∀ n : Nat, 1 ≤ n → 2 ^ Nat.log2 n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      match n with
      | 0 => omega
      | 1 => decide
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega) (by omega)
          omega

private theorem log2_two_pow_eq (k : Nat) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ, Nat.log2_def]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hge : 2 ≤ 2 ^ k * 2 := by omega
      have hdiv : 2 ^ k * 2 / 2 = 2 ^ k := by omega
      simp only [hge, ↓reduceIte, hdiv, ih]

private theorem log2_add_three_sq_le_two_pow : ∀ b : Nat, 8 ≤ b → (b + 3) ^ 2 ≤ 2 ^ b := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases h8 : b = 7
      · subst h8; decide
      · have ih' := ih (by omega)
        have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
        nlinarith

private theorem coded_budget_le_exp {j n : Nat} (hn : 256 ≤ n) (hj : j + 8 ≤ Nat.log2 n) :
    let cand := PNP.CodedClockedFamily.enumerate j
    cand.2.1 * (n + 1) ^ cand.2.2 + n + 2 ≤ 2 ^ (2 * (n + 2)) := by
  dsimp only
  set cand := PNP.CodedClockedFamily.enumerate j
  have hc_le : cand.2.1 ≤ j := by
    dsimp only [cand, PNP.CodedClockedFamily.enumerate]
    exact le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)
  have hk_le : cand.2.2 ≤ j := by
    dsimp only [cand, PNP.CodedClockedFamily.enumerate]
    exact le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)
  have hlog_ge : 8 ≤ Nat.log2 n := by omega
  have hpow_le : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le n (by omega)
  have hlt_pow : n < 2 ^ (Nat.log2 n + 1) := PNP.UniversalMachineNKt.lt_two_pow_log2_succ n
  have hn1_le : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by omega
  have hsq : (Nat.log2 n + 3) ^ 2 ≤ n :=
    le_trans (log2_add_three_sq_le_two_pow (Nat.log2 n) hlog_ge) hpow_le
  have hc_pow : cand.2.1 ≤ 2 ^ j := le_trans hc_le (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpk : (n + 1) ^ cand.2.2 ≤ 2 ^ ((Nat.log2 n + 1) * j) := by
    calc (n + 1) ^ cand.2.2
        ≤ (n + 1) ^ j := Nat.pow_le_pow_right (Nat.succ_pos _) hk_le
      _ ≤ (2 ^ (Nat.log2 n + 1)) ^ j := Nat.pow_le_pow_left hn1_le j
      _ = 2 ^ ((Nat.log2 n + 1) * j) := (Nat.pow_mul 2 _ j).symm
  have hmul : cand.2.1 * (n + 1) ^ cand.2.2 ≤ 2 ^ (j + (Nat.log2 n + 1) * j) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul hc_pow hpk
  have hexp_le : j + (Nat.log2 n + 1) * j ≤ n := by
    have h1 : j + (Nat.log2 n + 1) * j ≤ (Nat.log2 n + 3) ^ 2 := by nlinarith
    exact le_trans h1 hsq
  have hterm1 : cand.2.1 * (n + 1) ^ cand.2.2 ≤ 2 ^ n :=
    le_trans hmul (Nat.pow_le_pow_right (by omega) hexp_le)
  have hterm2 : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt Nat.lt_two_pow_self
  have h2n : 2 ^ (n + 2) + 2 ^ (n + 2) ≤ 2 ^ (2 * (n + 2)) := by
    have h1 : 2 ^ (n + 2) + 2 ^ (n + 2) = 2 ^ (n + 3) := by
      rw [show n + 3 = (n + 2) + 1 by omega, Nat.pow_succ]; ring
    rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1' : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Explicit language `roNotPLang ∈ InE` witnessing `P ⊊ ro-P`: identically `false` off the
super-polynomially spaced sequence `roDiagLen j`, and diagonalizing against the `j`-th `InP`
machine on `1^{roDiagLen j}`. -/
def roNotPLang (x : Word) : Bool :=
  if x.all id then
    match findRoDiagIdx x.length with
    | none => false
    | some j => !(PNP.CodedClockedFamily.run j x == some true)
  else false

/-- `roNotPLang` belongs to `InE = DTIME(2^{O(n)})`. -/
theorem roNotPLang_in_E : InE roNotPLang := by
  refine ⟨2, .univBMDiag 0, fun x w => ?_⟩
  have hne : 2 ^ (2 * (x.length + 2)) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  unfold evalCProg roNotPLang
  simp only [hne, ↓reduceIte]
  by_cases hall : x.all id = true
  · simp only [hall, ↓reduceIte]
    cases hf : findRoDiagIdx x.length with
    | none => rfl
    | some j =>
        have hlen := roDiagLen_of_findRoDiagIdx hf
        have hge := roDiagLen_ge_two_pow j
        have hn256 : 256 ≤ x.length := by
          have : 2 ^ 8 ≤ 2 ^ (j + 8) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hlog : j + 8 ≤ Nat.log2 x.length := by
          have := log2_mono_le (show 2 ^ (j + 8) ≤ x.length by omega)
          rwa [log2_two_pow_eq] at this
        have hbud := coded_budget_le_exp hn256 hlog
        dsimp only at hbud ⊢
        simp only [hbud, ↓reduceIte]
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]

/-- `roNotPLang` lies in `ro-InP` (agreed with by `alwaysFalseLang` on every window
`[roDiagLen j + 1, (roDiagLen j + 1)^k]`). -/
theorem roNotPLang_in_roP : InRobustClass InP roNotPLang := by
  refine ⟨alwaysFalseLang, inP_alwaysFalse, fun k N => ?_⟩
  let j := max k N
  let n := roDiagLen j + 1
  have hnN : N ≤ n := by have := roDiagLen_ge_add j; omega
  refine ⟨n, hnN, fun m hm1 hm2 x hx => ?_⟩
  have hlt_next : m < roDiagLen (j + 1) := by
    have hpow : n ^ k ≤ (roDiagLen j + 1) ^ (j + 2) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hmax : (roDiagLen j + 1) ^ (j + 2) + 2 ≤ roDiagLen (j + 1) := le_max_left _ _
    omega
  have hfind : findRoDiagIdx m = none := by
    cases hf : findRoDiagIdx m with
    | none => rfl
    | some j' =>
        have heq := roDiagLen_of_findRoDiagIdx hf
        have hlt1 : roDiagLen j < roDiagLen j' := by omega
        have hjlt : j < j' := roDiagLen_strictMono.lt_iff_lt.mp hlt1
        have hge1 : roDiagLen (j + 1) ≤ roDiagLen j' :=
          roDiagLen_strictMono.monotone (by omega)
        omega
  simp [alwaysFalseLang, roNotPLang, hx, hfind]

/-- `roNotPLang` does NOT lie in `InP`. -/
theorem roNotPLang_not_in_P : ¬ InP roNotPLang := by
  intro hP
  obtain ⟨j, hj⟩ := (inP_iff_codedClockedFamily roNotPLang).mp hP
  let x := List.replicate (roDiagLen j) true
  have hxlen : x.length = roDiagLen j := List.length_replicate
  have hall : x.all id = true := by simp [x]
  have hdiag : roNotPLang x = !(PNP.CodedClockedFamily.run j x == some true) := by
    simp [roNotPLang, hall, hxlen]
  rw [hj x] at hdiag
  cases roNotPLang x <;> simp at hdiag

/-- Explicit language `lacunaryIONotRoLang ∈ InE` witnessing `ro-P ⊊ i.o.-P`: identically `false`
on all odd lengths (`i.o.-P`), while diagonalizing against every `InP` machine on every large even
length (`∉ ro-P`). -/
def lacunaryIONotRoLang (x : Word) : Bool :=
  if x.length % 2 = 0 ∧ 256 ≤ x.length then
    match SATCertificate.parseUnary x with
    | none => false
    | some (j, _) =>
        if j + 8 ≤ Nat.log2 x.length then
          !(PNP.CodedClockedFamily.run j x == some true)
        else false
  else false

/-- `lacunaryIONotRoLang` belongs to `InE = DTIME(2^{O(n)})`. -/
theorem lacunaryIONotRoLang_in_E : InE lacunaryIONotRoLang := by
  refine ⟨2, .univBMDiag 1, fun x w => ?_⟩
  have hne : 2 ^ (2 * (x.length + 2)) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  unfold evalCProg lacunaryIONotRoLang
  simp only [hne, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  by_cases hcond : x.length % 2 = 0 ∧ 256 ≤ x.length
  · simp only [hcond, and_self, ↓reduceIte]
    cases hp : SATCertificate.parseUnary x with
    | none => rfl
    | some p =>
        rcases p with ⟨j, rest⟩
        dsimp only
        by_cases hj : j + 8 ≤ Nat.log2 x.length
        · have hbud := coded_budget_le_exp hcond.2 hj
          simp only [hj, ↓reduceIte, hbud]
        · simp only [hj, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]

/-- `lacunaryIONotRoLang` belongs to `i.o.-InP` (agreed with by `alwaysFalseLang` on every odd
input length). -/
theorem lacunaryIONotRoLang_in_ioP : InIOClass InP lacunaryIONotRoLang := by
  refine ⟨alwaysFalseLang, inP_alwaysFalse, fun N => ⟨2 * N + 1, by omega, fun x hx => ?_⟩⟩
  simp [alwaysFalseLang, lacunaryIONotRoLang, hx]

/-- `lacunaryIONotRoLang` does NOT belong to `ro-InP` (every `InP` machine fails inside every
sufficiently large quadratic window `[n, n^2]`). -/
theorem lacunaryIONotRoLang_not_in_roP : ¬ InRobustClass InP lacunaryIONotRoLang := by
  rintro ⟨M, hM, hwin⟩
  obtain ⟨j, hj⟩ := (inP_iff_codedClockedFamily M).mp hM
  obtain ⟨n, hn, hagree⟩ := hwin 2 (max 256 (2 ^ (j + 8)))
  have hn256 : 256 ≤ n := le_trans (le_max_left _ _) hn
  have hnpow : 2 ^ (j + 8) ≤ n := le_trans (le_max_right _ _) hn
  let m := if n % 2 = 0 then n else n + 1
  have hm_lo : n ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hm_hi : m ≤ n ^ 2 := by
    have hsq : n + 1 ≤ n ^ 2 := by rw [Nat.pow_two]; nlinarith
    dsimp only [m]; split_ifs <;> omega
  have hm_even : m % 2 = 0 := by dsimp only [m]; split_ifs <;> omega
  have hm256 : 256 ≤ m := by omega
  have hlog : j + 8 ≤ Nat.log2 m := by
    have := log2_mono_le (show 2 ^ (j + 8) ≤ m by omega)
    rwa [log2_two_pow_eq] at this
  have hj_lt : j + 1 ≤ m := by
    have hlt : j + 8 < 2 ^ (j + 8) := Nat.lt_two_pow_self
    omega
  let x := SATCertificate.unary j ++ List.replicate (m - (j + 1)) false
  have hxlen : x.length = m := by simp [x, SATCertificate.unary_length]; omega
  have hEq := hagree m hm_lo hm_hi x hxlen
  have hdiag : lacunaryIONotRoLang x = !(PNP.CodedClockedFamily.run j x == some true) := by
    unfold lacunaryIONotRoLang
    simp only [hxlen, hm_even, hm256, and_self, ↓reduceIte, x, SATCertificate.parseUnary_append,
      hlog]
  rw [hj x, hEq] at hdiag
  cases lacunaryIONotRoLang x <;> simp at hdiag

/-- Explicit language `linearStretchNotQuadLang ∈ InE` separating linear stretch `[m, 2 * m]`
from quadratic stretch `[m, m ^ 2]`: identically `false` when `(Nat.log2 n) % 3 ≠ 2` (so easy on
`[2^{3r}, 2 * 2^{3r}]`), yet diagonalizing against all `InP` machines when `(Nat.log2 n) % 3 = 2`. -/
def linearStretchNotQuadLang (x : Word) : Bool :=
  if 256 ≤ x.length ∧ (Nat.log2 x.length) % 3 = 2 then
    match SATCertificate.parseUnary x with
    | none => false
    | some (j, _) =>
        if j + 8 ≤ Nat.log2 x.length then
          !(PNP.CodedClockedFamily.run j x == some true)
        else false
  else false

/-- `linearStretchNotQuadLang` belongs to `InE = DTIME(2^{O(n)})`. -/
theorem linearStretchNotQuadLang_in_E : InE linearStretchNotQuadLang := by
  refine ⟨2, .univBMDiag 2, fun x w => ?_⟩
  have hne : 2 ^ (2 * (x.length + 2)) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  unfold evalCProg linearStretchNotQuadLang
  simp only [hne, ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
  by_cases hcond : 256 ≤ x.length ∧ (Nat.log2 x.length) % 3 = 2
  · simp only [hcond, and_self, ↓reduceIte]
    cases hp : SATCertificate.parseUnary x with
    | none => rfl
    | some p =>
        rcases p with ⟨j, rest⟩
        dsimp only
        by_cases hj : j + 8 ≤ Nat.log2 x.length
        · have hbud := coded_budget_le_exp hcond.1 hj
          simp only [hj, ↓reduceIte, hbud]
        · simp only [hj, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]

/-- `alwaysFalseLang ∈ InP` agrees with `linearStretchNotQuadLang` on arbitrarily large linear
windows `[m, 2 * m]`. -/
theorem linearStretchNotQuadLang_linear_easy :
    ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow alwaysFalseLang linearStretchNotQuadLang m (2 * m) := by
  intro N
  let r := N + 3
  let m := 2 ^ (3 * r)
  have hmN : N ≤ m := by
    have h1 : 3 * r < 2 ^ (3 * r) := Nat.lt_two_pow_self
    omega
  refine ⟨m, hmN, fun l hl1 hl2 x hx => ?_⟩
  have hlog_ge : 3 * r ≤ Nat.log2 l := by
    have := log2_mono_le hl1
    rwa [show m = 2 ^ (3 * r) from rfl, log2_two_pow_eq] at this
  have hlt : l < 2 ^ (3 * r + 2) := by
    have h2 : 2 * 2 ^ (3 * r) = 2 ^ (3 * r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 2 ^ (3 * r + 1) < 2 ^ (3 * r + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hlog_le : Nat.log2 l ≤ 3 * r + 1 :=
    PNP.UniversalMachineNKt.log2_le_of_lt_two_pow l (3 * r + 1) hlt
  have hmod_ne : (Nat.log2 l) % 3 ≠ 2 := by omega
  simp [alwaysFalseLang, linearStretchNotQuadLang, hx, hmod_ne]

/-- No `InP` machine simulates `linearStretchNotQuadLang` on infinitely many quadratic windows
`[m, m^2]`, so in particular `linearStretchNotQuadLang ∉ ro-InP`. -/
theorem linearStretchNotQuadLang_not_quad :
    ¬ ∃ M : Lang, InP M ∧
      ∀ N : Nat, ∃ m ≥ N, SimulatesOnWindow M linearStretchNotQuadLang m (m ^ 2) := by
  rintro ⟨M, hM, hquad⟩
  obtain ⟨j, hj⟩ := (inP_iff_codedClockedFamily M).mp hM
  obtain ⟨n, hn, hagree⟩ := hquad (max 256 (2 ^ (j + 8)))
  have hn256 : 256 ≤ n := le_trans (le_max_left _ _) hn
  have hnpow : 2 ^ (j + 8) ≤ n := le_trans (le_max_right _ _) hn
  set b := Nat.log2 n
  have hb_ge : 8 ≤ b := by
    have := log2_mono_le (show 2 ^ 8 ≤ n by omega)
    rwa [log2_two_pow_eq] at this
  have hnb_lt : n < 2 ^ (b + 1) := PNP.UniversalMachineNKt.lt_two_pow_log2_succ n
  -- Pick `b' ∈ {b + 1, b + 2, b + 3}` with `b' % 3 = 2`, then `l := 2 ^ b'` lies in `[n, n^2]`!
  let b' := if (b + 1) % 3 = 2 then b + 1 else if (b + 2) % 3 = 2 then b + 2 else b + 3
  have hb'_mod : b' % 3 = 2 := by dsimp only [b']; split_ifs <;> omega
  have hb'_lo : b + 1 ≤ b' := by dsimp only [b']; split_ifs <;> omega
  have hb'_hi : b' ≤ b + 3 := by dsimp only [b']; split_ifs <;> omega
  let l := 2 ^ b'
  have hl_lo : n ≤ l := le_trans (Nat.le_of_lt hnb_lt) (Nat.pow_le_pow_right (by omega) hb'_lo)
  have hl_hi : l ≤ n ^ 2 := by
    have hpow_n : 2 ^ b ≤ n := two_pow_log2_le n (by omega)
    have h2b : 2 ^ (2 * b) ≤ n ^ 2 := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hpow_n 2
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : b' ≤ 2 * b)) h2b
  have hlog_l : Nat.log2 l = b' := log2_two_pow_eq b'
  have hj_log : j + 8 ≤ Nat.log2 l := by
    have := log2_mono_le (show 2 ^ (j + 8) ≤ l by omega)
    rwa [log2_two_pow_eq] at this
  have hj_lt : j + 1 ≤ l := by
    have hlt : j + 8 < 2 ^ (j + 8) := Nat.lt_two_pow_self
    omega
  let x := SATCertificate.unary j ++ List.replicate (l - (j + 1)) false
  have hxlen : x.length = l := by simp [x, SATCertificate.unary_length]; omega
  have hEq := hagree l hl_lo hl_hi x hxlen
  have hdiag : linearStretchNotQuadLang x = !(PNP.CodedClockedFamily.run j x == some true) := by
    unfold linearStretchNotQuadLang
    simp only [hxlen, show 256 ≤ l by omega, hlog_l, hb'_mod, and_self, ↓reduceIte, x,
      SATCertificate.parseUnary_append, show j + 8 ≤ b' by rwa [hlog_l] at hj_log]
  rw [hj x, hEq] at hdiag
  cases linearStretchNotQuadLang x <;> simp at hdiag

/-- `linearStretchNotQuadLang` does NOT lie in `ro-InP`. -/
theorem linearStretchNotQuadLang_not_in_roP : ¬ InRobustClass InP linearStretchNotQuadLang := by
  rintro ⟨M, hM, hwin⟩
  exact linearStretchNotQuadLang_not_quad ⟨M, hM, fun N => hwin 2 N⟩

/-- **Flagship Theorem 3 (`fs11_io_vs_robust_separation`):**
Unconditional strict hierarchy `P ⊊ ro-P ⊊ i.o.-P` witnessed concretely inside `E = DTIME(2^{O(n)})`. -/
theorem fs11_io_vs_robust_separation :
    (∀ L : Lang, InP L → InRobustClass InP L) ∧
    (∀ L : Lang, InRobustClass InP L → InIOClass InP L) ∧
    (∃ L₁ : Lang, InE L₁ ∧ InRobustClass InP L₁ ∧ ¬ InP L₁) ∧
    (∃ L₂ : Lang, InE L₂ ∧ InIOClass InP L₂ ∧ ¬ InRobustClass InP L₂) :=
  ⟨fun _ h => class_subset_ro h,
   fun _ h => ro_subset_io h,
   ⟨roNotPLang, roNotPLang_in_E, roNotPLang_in_roP, roNotPLang_not_in_P⟩,
   ⟨lacunaryIONotRoLang, lacunaryIONotRoLang_in_E, lacunaryIONotRoLang_in_ioP,
     lacunaryIONotRoLang_not_in_roP⟩⟩

end PNP.FS11RobustSimulationsAndSeparationsCore
