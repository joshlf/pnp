/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Long82ExpSeparationCore
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Long (1982) Strong Nondeterministic Polynomial-Time Reducibilities — `k`-tt Separation & Atlas

This module completes the mechanization of Timothy J. Long,
*"Strong nondeterministic polynomial-time reducibilities"*,
*Theoretical Computer Science* **21**(1):1–25 (October 1982),
`doi:10.1016/0304-3975(82)90085-8`, proving Flagship Theorem 3B (the strict bounded truth-table
hierarchy `≤_{k-tt}^{SN} ⊊ ≤_{(k+1)-tt}^p ⊆ ≤_{tt}^{SN}` for every `k ≥ 1` inside `InEEXP`) and
integrating all four flagship results into the public `PNP` complexity-theory atlas:

1. **Section 1 — Flagship Theorem 3B (Strict `≤_{k-tt}^{SN} ⊊ ≤_{(k+1)-tt}^p ⊆ ≤_{tt}^{SN}`):**
   For every `k ≥ 1`, constructs nontrivial infinite/co-infinite languages
   `langA_k k, langB_k k ∈ InEEXP` satisfying `PolyBttRed (k + 1) (langA_k k) (langB_k k)`
   (hence `SNBttRed (k + 1)`, `SNTruthTableRed`, and `SNTuringRed`) while
   `¬ SNBttRed k (langA_k k) (langB_k k)` (`long82_EEXP_sn_const_tt_strict_lt_sn_turing`).
2. **Section 2 — Five Live Public `PNP` Bridges & Grand Atlas Synthesis:**
   Connects the complete Long (1982) suite to `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.

## Scope Note

All reducibilities, complexity classes (`P`, `NP`, `co-NP`, `Σ_2^P`, `E`, `EEXP`), and oracle
classes (`P^B`, `NP^B`, `co-NP^B`) are formalized over the concrete clocked `OracleProg` model of
`PNP.Long82SNReducibilityCore` (matching Long 1982's `γ`-reducibility of Adleman–Manders 1977,
Selman 1978's `≤_T^{SN}`/`≤_m^{SN}`, and Schöning 1983's `L_1`/`H_1` hierarchy). As proved in
`e_nontrivial_sn_sep_iff_e_not_subset_np_inter_conp`, any unconditional nontrivial `≤_m^{SN}`
separation inside `E = DTIME(2^{O(n)})` is provably equivalent to `E ⊄ NP ∩ co-NP`, so the
unconditional nontrivial `SN` separations live in `EEXP = DTIME(2^{2^{O(n)}})` (strictly sharper
than Long 1982's recursive sets), complemented by the unconditional `E` deterministic separation,
the unconditional `E` `emptyOracle` separation, and the exact `E` barrier. Unrelativized
`P =? NP`, `NP =? co-NP`, and `E ⊆? NP ∩ co-NP` remain open.
-/

set_option autoImplicit false

namespace PNP.SNReducibilitiesLong82Atlas

open PNP.Long82SNReducibilityCore
open PNP.Long82CollapseAndCompletenessCore
open PNP.Long82ExpSeparationsAndSharpnessTheorem
open PNP.Long82ExpSeparationCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Flagship Theorem 3B — Strict `≤_{k-tt}^{SN} ⊊ ≤_{(k+1)-tt}^p ⊆ ≤_{tt}^{SN}` (`EEXP`) -/

/-- Slice query word `pairWord x (1 ^ j)` for slice index `j`. -/
def sliceQuery (x : Word) (j : Nat) : Word :=
  pairWord x (List.replicate j true)

/-- Parity (XOR) of a list of Booleans. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

private theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = xor (xorList l₁) (xorList l₂) := by
  induction l₁ with
  | nil => simp [xorList]
  | cons b bs ih => simp only [List.cons_append, xorList, ih]; cases b <;> cases xorList bs <;> cases xorList l₂ <;> rfl

private theorem xorList_single_at (n j : Nat) (hj : j < n) (b : Bool) (f : Nat → Bool)
    (hfj : f j = b) (hother : ∀ i < n, i ≠ j → f i = false) :
    xorList ((List.range n).map f) = b := by
  induction n with
  | zero => omega
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, xorList_append]
      by_cases hjm : j = m
      · subst hjm
        have hzero : ∀ t, (∀ i < t, f i = false) → xorList ((List.range t).map f) = false := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ u ihu =>
              intro hu
              rw [List.range_succ, List.map_append, List.map_singleton, xorList_append]
              rw [ihu (fun i hi => hu i (by omega)), hu u (by omega)]; rfl
        rw [hzero j (fun i hi => hother i (by omega) (by omega)), hfj]
        cases b <;> rfl
      · rw [ih (by omega) (fun i hi hne => hother i (by omega) hne),
            hother m (by omega) (Ne.symm hjm)]
        cases b <;> rfl

/-- Bounded search for the smallest slice index `j < k + 1` with `sliceQuery s j ∉ qs`. -/
def firstFreeSliceAux (s : Word) (qs : List Word) : Nat → Nat → Nat
  | 0, j => j
  | rem + 1, j =>
      if qs.contains (sliceQuery s j) then firstFreeSliceAux s qs rem (j + 1) else j

/-- Safe slice index `< k + 1`: returns the first unqueried slice `j < k + 1` if one exists,
otherwise `0`. -/
def safeFreeSlice (k : Nat) (s : Word) (qs : List Word) : Nat :=
  let j := firstFreeSliceAux s qs (k + 1) 0
  if j < k + 1 then j else 0

private theorem safeFreeSlice_lt (k : Nat) (s : Word) (qs : List Word) :
    safeFreeSlice k s qs < k + 1 := by
  simp only [safeFreeSlice]; split <;> omega

private theorem firstFreeSliceAux_spec (s : Word) (qs : List Word) :
    ∀ rem j,
      (firstFreeSliceAux s qs rem j < j + rem →
        sliceQuery s (firstFreeSliceAux s qs rem j) ∉ qs) ∧
      (firstFreeSliceAux s qs rem j = j + rem →
        ∀ i, j ≤ i → i < j + rem → sliceQuery s i ∈ qs) ∧
      firstFreeSliceAux s qs rem j ≤ j + rem := by
  intro rem; induction rem with
  | zero => intro j; simp only [firstFreeSliceAux]; exact ⟨fun h => by omega, fun _ i hi1 hi2 => by omega, by omega⟩
  | succ r ih =>
      intro j
      simp only [firstFreeSliceAux]
      cases hc : qs.contains (sliceQuery s j) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h => by omega, by omega⟩
          intro hm; have := List.contains_iff_mem.mpr hm; rw [this] at hc; cases hc
      | true =>
          simp only [↓reduceIte]
          have hmem : sliceQuery s j ∈ qs := List.contains_iff_mem.mp hc
          rcases ih (j + 1) with ⟨h1, h2, h3⟩
          refine ⟨fun hlt => h1 (by omega), fun heq i hi1 hi2 => ?_, by omega⟩
          by_cases hij : i = j
          · subst hij; exact hmem
          · exact h2 (by omega) i (by omega) (by omega)

private theorem safeFreeSlice_unqueried (k : Nat) (s : Word) (qs : List Word)
    (hqs : qs.length ≤ k) : sliceQuery s (safeFreeSlice k s qs) ∉ qs := by
  have hsp := firstFreeSliceAux_spec s qs (k + 1) 0
  have hlt : firstFreeSliceAux s qs (k + 1) 0 < k + 1 := by
    by_contra hge
    have heq : firstFreeSliceAux s qs (k + 1) 0 = 0 + (k + 1) := by omega
    have hall : ∀ i < k + 1, sliceQuery s i ∈ qs := fun i hi => hsp.2.1 heq i (by omega) (by omega)
    let slices := (List.range (k + 1)).map (sliceQuery s)
    have hnd : slices.Nodup := by
      refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
      have h2 : List.replicate a true = List.replicate b true := by
        have := congrArg sndWord hab
        simpa [sliceQuery] using this
      have := congrArg List.length h2; simpa using this
    have hsub : slices.toFinset ⊆ qs.toFinset := by
      intro w hw
      rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨i, hi, rfl⟩
      exact List.mem_toFinset.mpr (hall i (List.mem_range.mp hi))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hcard
    have hlen : slices.length = k + 1 := by simp [slices]
    have hle := List.toFinset_card_le qs
    omega
  have hlt0 : firstFreeSliceAux s qs (k + 1) 0 < 0 + (k + 1) := by omega
  simpa [safeFreeSlice, hlt] using hsp.1 hlt0

/-- Oracle-free program checking whether `fst (var 0)` appears in `decodeWordList (snd (var 0))`. -/
def listContainsProg : OracleProg :=
  .sndE (.loopBits (.sndE (.var 0)) (.pairE (.sndE (.var 0)) (.const []))
    (.ite (.sndE (.var 1)) (.var 1)
      (.letE (.fstE (.var 1))
        (.ite (isPairProg (.var 0))
          (.ite (.eqWord (.fstE (.var 0)) (.fstE (.var 3)))
            (.pairE (.sndE (.var 0)) (.const [true]))
            (.pairE (.sndE (.var 0)) (.const [])))
          (.var 2)))))

/-- `listContainsProg` is oracle-free. -/
theorem listContainsProg_oracleFree : OracleFree listContainsProg := by
  simp [listContainsProg, isPairProg, OracleFree]

private theorem evalProg_listContains (target qsEnc : Word) (env : List Word) :
    let L := qsEnc.length
    let F := (L + 1) * (12 * (L + target.length) + 74)
    ∃ s, s ≤ F ∧
      evalProg F listContainsProg emptyOracle (pairWord target qsEnc :: env) =
        some (if (decodeWordList qsEnc).contains target then [true] else [], s) := by
  intro L F
  have hdone : ∀ (xs rem : Word),
      ∃ s, s ≤ xs.length * 8 ∧
        evalLoop (xs.length * 8) xs (pairWord rem [true])
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.fstE (.var 1))
              (.ite (isPairProg (.var 0))
                (.ite (.eqWord (.fstE (.var 0)) (.fstE (.var 3)))
                  (.pairE (.sndE (.var 0)) (.const [true]))
                  (.pairE (.sndE (.var 0)) (.const [])))
                (.var 2))))
          emptyOracle (pairWord target qsEnc :: env) = some (pairWord rem [true], s) := by
    intro xs rem; induction xs with
    | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons c cs ih =>
        let e1 := [c] :: pairWord rem [true] :: pairWord target qsEnc :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([true], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hst := evalProg_ite_of (f := 6)
          (f' := .letE (.fstE (.var 1))
            (.ite (isPairProg (.var 0))
              (.ite (.eqWord (.fstE (.var 0)) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0)) (.const [true]))
                (.pairE (.sndE (.var 0)) (.const [])))
              (.var 2)))
          hsnd
          (by simpa [wordToBool, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1)
          (by omega)
        rcases ih with ⟨s2, _, he2⟩
        have hres := evalLoop_cons_of (f := (cs.length + 1) * 8) hst he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hloop : ∀ (xs rem : Word), rem.length ≤ L →
      ∃ rem' s, s ≤ xs.length * (12 * (L + target.length) + 64) ∧
        evalLoop (xs.length * (12 * (L + target.length) + 64)) xs (pairWord rem [])
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.fstE (.var 1))
              (.ite (isPairProg (.var 0))
                (.ite (.eqWord (.fstE (.var 0)) (.fstE (.var 3)))
                  (.pairE (.sndE (.var 0)) (.const [true]))
                  (.pairE (.sndE (.var 0)) (.const [])))
                (.var 2))))
          emptyOracle (pairWord target qsEnc :: env) =
          some (pairWord rem'
            (if (decodeWordListAux xs.length rem).contains target then [true] else []), s) := by
    intro xs; induction xs with
    | nil => intro rem _; exact ⟨rem, 0, by simp, by simp [evalLoop, decodeWordListAux]⟩
    | cons c cs ih =>
        intro rem hrem
        let e1 := [c] :: pairWord rem [] :: pairWord target qsEnc :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (rem, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        let e2 := rem :: e1
        have hv0 : evalProg 1 (.var 0) emptyOracle e2 = some (rem, 1) := by
          simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
        rcases evalProg_isPair_of hv0 with ⟨_, _, hisp⟩
        cases hu : unpairWord rem with
        | none =>
            have hbf : (pairWord (fstWord rem) (sndWord rem) == rem) = false :=
              Bool.eq_false_iff.mpr fun ht => by
                rcases (isPair_iff rem).mp ht with ⟨_, _, hu'⟩; rw [hu] at hu'; cases hu'
            have hite := evalProg_ite_of (f := 7 * L + 26)
              (t := .ite (.eqWord (.fstE (.var 0)) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0)) (.const [true]))
                (.pairE (.sndE (.var 0)) (.const [])))
              hisp
              (by simpa [wordToBool, hbf, e2, e1] using
                evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2)
              (by omega)
            have hlet := evalProg_letE_of (f := 7 * L + 32) hfst hite (by omega)
            have hst := evalProg_ite_of (f := 7 * L + 38) (t := .var 1) hsnd
              (by simpa [wordToBool] using hlet) (by omega)
            rcases ih rem hrem with ⟨rem', s2, _, he2⟩
            have hres := evalLoop_cons_of (f := (cs.length + 1) * (12 * (L + target.length) + 64))
              hst he2 (add_step_le (by omega))
            have hnil : decodeWordListAux cs.length rem = [] := by
              cases cs with | nil => rfl | cons _ _ => simp [decodeWordListAux, hu]
            exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, decodeWordListAux, hu, hnil] using hres⟩
        | some p =>
            rcases p with ⟨hd, tl⟩
            have hrem_eq : rem = pairWord hd tl := unpairWord_sound hu
            have hhd_le : hd.length ≤ L := by rw [hrem_eq, pairWord_length] at hrem; omega
            have htl_le : tl.length ≤ L := by rw [hrem_eq, pairWord_length] at hrem; omega
            have hbt : (pairWord (fstWord rem) (sndWord rem) == rem) = true :=
              (isPair_iff rem).mpr ⟨hd, tl, hu⟩
            have hhdE : evalProg 2 (.fstE (.var 0)) emptyOracle e2 = some (hd, 2) := by
              simpa [hrem_eq, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2) hv0 (by omega)
            have htlE : evalProg 2 (.sndE (.var 0)) emptyOracle e2 = some (tl, 2) := by
              simpa [hrem_eq, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2) hv0 (by omega)
            have htE : evalProg 2 (.fstE (.var 3)) emptyOracle e2 = some (target, 2) := by
              simpa [e2, e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
            have heqT := evalProg_binary_of (op := .eqWord) (f := L + target.length + 10) hhdE htE
              (by simp [binOpCost])
            cases hcmp : (hd == target) with
            | true =>
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * L + 12) htlE
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
                  (by simp [binOpCost]; omega)
                have hi2 := evalProg_ite_of (f := 3 * L + target.length + 26)
                  (f' := .pairE (.sndE (.var 0)) (.const []))
                  heqT (by simpa [evalBinOp, wordToBool, hcmp] using hpr) (by omega)
                have hi1 := evalProg_ite_of (f := 11 * L + target.length + 52) (f' := .var 2)
                  hisp (by simpa [wordToBool, hbt] using hi2) (by omega)
                have hlet := evalProg_letE_of (f := 11 * L + target.length + 56) hfst hi1 (by omega)
                have hst := evalProg_ite_of (f := 11 * L + target.length + 60) (t := .var 1)
                  hsnd (by simpa [wordToBool] using hlet) (by omega)
                rcases hdone cs tl with ⟨s2, _, he2⟩
                have he2' := evalLoop_mono (f₂ := cs.length * (12 * (L + target.length) + 64))
                  (Nat.mul_le_mul_left _ (by omega)) he2
                have hres := evalLoop_cons_of
                  (f := (cs.length + 1) * (12 * (L + target.length) + 64))
                  hst he2' (add_step_le (by omega))
                have heq_ht : hd = target := beq_iff_eq.mp hcmp
                have hcont : (decodeWordListAux (cs.length + 1) rem).contains target = true := by
                  simp [decodeWordListAux, hu, heq_ht]
                exact ⟨tl, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa only [List.length_cons, hcont, ↓reduceIte] using hres⟩
            | false =>
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * L + 10) htlE
                  (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
                  (by simp [binOpCost]; omega)
                have hi2 := evalProg_ite_of (f := 3 * L + target.length + 24)
                  (t := .pairE (.sndE (.var 0)) (.const [true]))
                  heqT (by simpa [evalBinOp, wordToBool, hcmp] using hpr) (by omega)
                have hi1 := evalProg_ite_of (f := 11 * L + target.length + 50) (f' := .var 2)
                  hisp (by simpa [wordToBool, hbt] using hi2) (by omega)
                have hlet := evalProg_letE_of (f := 11 * L + target.length + 54) hfst hi1 (by omega)
                have hst := evalProg_ite_of (f := 11 * L + target.length + 58) (t := .var 1)
                  hsnd (by simpa [wordToBool] using hlet) (by omega)
                rcases ih tl htl_le with ⟨rem', s2, _, he2⟩
                have hres := evalLoop_cons_of
                  (f := (cs.length + 1) * (12 * (L + target.length) + 64))
                  hst he2 (add_step_le (by omega))
                have hne_ht : target ≠ hd := fun h => by
                  rw [h, beq_self_eq_true] at hcmp; cases hcmp
                have hcont : (decodeWordListAux (cs.length + 1) rem).contains target =
                    (decodeWordListAux cs.length tl).contains target := by
                  simp only [decodeWordListAux, hu, List.contains_cons, Bool.or_eq_right_iff_imp]
                  intro h; exact absurd (beq_iff_eq.mp h) hne_ht
                exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa only [List.length_cons, hcont] using hres⟩
  have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle (pairWord target qsEnc :: env) =
      some (qsEnc, 2) := by
    simpa [evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle (pairWord target qsEnc :: env)) (by omega)
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * L + 10) hsnd0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (pairWord target qsEnc :: env))
    (by simp [binOpCost]; dsimp only [L]; omega)
  rcases hloop qsEnc qsEnc (le_refl _) with ⟨rem', sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := L * (12 * (L + target.length) + 64) + 2 * L + 16)
    hsnd0 (by simpa [evalBinOp] using hinit) hL (by dsimp only [L]; omega)
  have hres := evalProg_unary_of (op := .sndW) (f := F) hlb (by dsimp only [F, L]; nlinarith)
  exact ⟨_, (evalProg_steps_le_fuel hres).2,
    by simpa [listContainsProg, decodeWordList, evalUnaryOp] using hres⟩

/-- Oracle-free program mapping `evalHist` over `decodeWordList (fst (var 0))` against
`snd (var 0)`. -/
def mapEvalHistProg : OracleProg :=
  .sndE (.loopBits (.fstE (.var 0)) (.pairE (.fstE (.var 0)) (.const []))
    (.letE (.fstE (.var 1))
      (.ite (isPairProg (.var 0))
        (.pairE (.sndE (.var 0))
          (.appendE (.sndE (.var 2))
            (.letE (.pairE (.fstE (.var 0)) (.sndE (.var 3))) (clampVars 1 evalHistProg))))
        (.var 2))))

/-- `mapEvalHistProg` is oracle-free. -/
theorem mapEvalHistProg_oracleFree : OracleFree mapEvalHistProg := by
  simp only [mapEvalHistProg, isPairProg, OracleFree,
    clampVars_oracleFree _ _ evalHistProg_oracleFree, and_self]

private theorem evalProg_mapEvalHist (h : List (Word × Bool)) (qsEnc : Word) (env : List Word) :
    let L := (encStageHist h).length
    let M := qsEnc.length
    let S := (L + 1) * (12 * (L + M) + 70) + 18 * M + L + 128
    let F := (M + 1) * S + 4 * M + 40
    ∃ s, s ≤ F ∧
      evalProg F mapEvalHistProg emptyOracle (pairWord qsEnc (encStageHist h) :: env) =
        some ((decodeWordList qsEnc).map (evalHist h), s) := by
  intro L M S F
  have hloop : ∀ (xs rem acc : Word), rem.length ≤ M → acc.length + xs.length ≤ M →
      ∃ rem' s, s ≤ xs.length * S ∧
        evalLoop (xs.length * S) xs (pairWord rem acc)
          (.letE (.fstE (.var 1))
            (.ite (isPairProg (.var 0))
              (.pairE (.sndE (.var 0))
                (.appendE (.sndE (.var 2))
                  (.letE (.pairE (.fstE (.var 0)) (.sndE (.var 3))) (clampVars 1 evalHistProg))))
              (.var 2)))
          emptyOracle (pairWord qsEnc (encStageHist h) :: env) =
          some (pairWord rem' (acc ++ (decodeWordListAux xs.length rem).map (evalHist h)), s) := by
    intro xs; induction xs with
    | nil => intro rem acc _ _; exact ⟨rem, 0, by simp, by simp [evalLoop, decodeWordListAux]⟩
    | cons c cs ih =>
        intro rem acc hrem hacc
        let e1 := [c] :: pairWord rem acc :: pairWord qsEnc (encStageHist h) :: env
        have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (rem, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        let e2 := rem :: e1
        have hv0 : evalProg 1 (.var 0) emptyOracle e2 = some (rem, 1) := by
          simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
        rcases evalProg_isPair_of hv0 with ⟨_, _, hisp⟩
        cases hu : unpairWord rem with
        | none =>
            have hbf : (pairWord (fstWord rem) (sndWord rem) == rem) = false :=
              Bool.eq_false_iff.mpr fun ht => by
                rcases (isPair_iff rem).mp ht with ⟨_, _, hu'⟩; rw [hu] at hu'; cases hu'
            have hite := evalProg_ite_of (f := 7 * M + 26)
              (t := .pairE (.sndE (.var 0))
                (.appendE (.sndE (.var 2))
                  (.letE (.pairE (.fstE (.var 0)) (.sndE (.var 3))) (clampVars 1 evalHistProg))))
              hisp
              (by simpa [wordToBool, hbf, e2, e1] using
                evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2)
              (by omega)
            have hst := evalProg_letE_of (f := 7 * M + 32) hfst hite (by omega)
            rcases ih rem acc hrem (by simp at hacc; omega) with ⟨rem', s2, _, he2⟩
            have hS_ok : (7 * M + 32) + 1 ≤ S := by dsimp only [S]; omega
            have hres := evalLoop_cons_of (f := (cs.length + 1) * S) hst he2 (add_step_le hS_ok)
            have hnil : decodeWordListAux cs.length rem = [] := by
              cases cs with | nil => rfl | cons _ _ => simp [decodeWordListAux, hu]
            exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, decodeWordListAux, hu, hnil] using hres⟩
        | some p =>
            rcases p with ⟨hd, tl⟩
            have hrem_eq : rem = pairWord hd tl := unpairWord_sound hu
            have hhd_le : hd.length ≤ M := by rw [hrem_eq, pairWord_length] at hrem; omega
            have htl_le : tl.length ≤ M := by rw [hrem_eq, pairWord_length] at hrem; omega
            have hbt : (pairWord (fstWord rem) (sndWord rem) == rem) = true :=
              (isPair_iff rem).mpr ⟨hd, tl, hu⟩
            have hhdE : evalProg 2 (.fstE (.var 0)) emptyOracle e2 = some (hd, 2) := by
              simpa [hrem_eq, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2) hv0 (by omega)
            have htlE : evalProg 2 (.sndE (.var 0)) emptyOracle e2 = some (tl, 2) := by
              simpa [hrem_eq, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2) hv0 (by omega)
            have haccE : evalProg 2 (.sndE (.var 2)) emptyOracle e2 = some (acc, 2) := by
              simpa [e2, e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
            have hhE : evalProg 2 (.sndE (.var 3)) emptyOracle e2 = some (encStageHist h, 2) := by
              simpa [e2, e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
            have hprHH := evalProg_binary_of (op := .pairW) (f := 2 * M + L + 12) hhdE hhE
              (by simp [binOpCost]; dsimp only [L]; omega)
            rcases evalProg_evalHist h hd [] with ⟨sEH, _, hEH⟩
            have hEH' : evalProg ((L + 1) * (12 * (L + M) + 70) + 4 * M + 60)
                (clampVars 1 evalHistProg) emptyOracle (pairWord hd (encStageHist h) :: e2) =
                some ([evalHist h hd], sEH) := by
              rw [evalProg_clamp1_cons]
              exact evalProg_mono (f₁ := (L + 1) * (12 * (L + hd.length) + 70) + 4 * hd.length + 60)
                (by have hm := Nat.mul_le_mul_left (L + 1)
                      (show 12 * (L + hd.length) + 70 ≤ 12 * (L + M) + 70 by omega)
                    omega)
                hEH
            have hletEH := evalProg_letE_of
              (f := (L + 1) * (12 * (L + M) + 70) + 6 * M + L + 76)
              (by simpa [evalBinOp] using hprHH) hEH' (by omega)
            have happ := evalProg_binary_of (op := .appendW)
              (f := (L + 1) * (12 * (L + M) + 70) + 7 * M + L + 84)
              haccE hletEH (by simp [binOpCost]; simp at hacc; omega)
            have hpr := evalProg_binary_of (op := .pairW)
              (f := (L + 1) * (12 * (L + M) + 70) + 10 * M + L + 96)
              htlE happ (by simp [binOpCost, evalBinOp]; simp at hacc; omega)
            have hite := evalProg_ite_of
              (f := (L + 1) * (12 * (L + M) + 70) + 17 * M + L + 116) (f' := .var 2)
              hisp (by simpa [wordToBool, hbt, evalBinOp] using hpr) (by omega)
            have hst := evalProg_letE_of
              (f := (L + 1) * (12 * (L + M) + 70) + 17 * M + L + 120) hfst hite (by omega)
            rcases ih tl (acc ++ [evalHist h hd]) htl_le (by simp at hacc ⊢; omega)
              with ⟨rem', s2, _, he2⟩
            have hS_ok : ((L + 1) * (12 * (L + M) + 70) + 17 * M + L + 120) + 1 ≤ S := by
              dsimp only [S]; omega
            have hres := evalLoop_cons_of (f := (cs.length + 1) * S) hst he2 (add_step_le hS_ok)
            exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, decodeWordListAux, hu, List.append_assoc] using hres⟩
  have hfst0 : evalProg 2 (.fstE (.var 0)) emptyOracle (pairWord qsEnc (encStageHist h) :: env) =
      some (qsEnc, 2) := by
    simpa [evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle (pairWord qsEnc (encStageHist h) :: env))
      (by omega)
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * M + 10) hfst0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle
      (pairWord qsEnc (encStageHist h) :: env))
    (by simp [binOpCost]; dsimp only [M]; omega)
  rcases hloop qsEnc qsEnc [] (le_refl _) (by simp [M]) with ⟨rem', sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := M * S + 2 * M + 16) hfst0
    (by simpa [evalBinOp] using hinit) hL (by dsimp only [M]; omega)
  have hres := evalProg_unary_of (op := .sndW) (f := F) hlb (by
    have hmul : (M + 1) * S = M * S + S := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only [F]; rw [hmul]; omega)
  exact ⟨_, (evalProg_steps_le_fuel hres).2,
    by simpa [mapEvalHistProg, decodeWordList, evalUnaryOp] using hres⟩

/-- Oracle-free program computing `List.replicate (safeFreeSlice k s (decodeWordList qsEnc)) true`
on `pairWord s qsEnc` at `var 0`. -/
def safeFreeSliceProg (k : Nat) : OracleProg :=
  .letE
    (.loopBits (.const (List.replicate (k + 1) true)) (.pairE (.const []) (.const []))
      (.ite (.sndE (.var 1)) (.var 1)
        (.ite (.letE (.pairE (.pairE (.fstE (.var 2)) (.fstE (.var 1))) (.sndE (.var 2)))
            (clampVars 1 listContainsProg))
          (.pairE (.unary (.consBit true) (.fstE (.var 1))) (.const []))
          (.pairE (.fstE (.var 1)) (.const [true])))))
    (.ite (.sndE (.var 0)) (.fstE (.var 0)) (.const []))

/-- `safeFreeSliceProg k` is oracle-free. -/
theorem safeFreeSliceProg_oracleFree (k : Nat) : OracleFree (safeFreeSliceProg k) := by
  simp only [safeFreeSliceProg, OracleFree,
    clampVars_oracleFree _ _ listContainsProg_oracleFree, and_self]

private theorem evalProg_safeFreeSlice (k : Nat) (s qsEnc : Word) (env : List Word) :
    let M := qsEnc.length
    let T := 2 * s.length + k + 4
    let S := (M + 1) * (12 * (M + T) + 74) + 6 * T + M + 60
    let F := (k + 1) * S + k + 40
    ∃ st, st ≤ F ∧
      evalProg F (safeFreeSliceProg k) emptyOracle (pairWord s qsEnc :: env) =
        some (List.replicate (safeFreeSlice k s (decodeWordList qsEnc)) true, st) := by
  intro M T S F
  have hdone : ∀ (xs jw : Word),
      ∃ st, st ≤ xs.length * 8 ∧
        evalLoop (xs.length * 8) xs (pairWord jw [true])
          (.ite (.sndE (.var 1)) (.var 1)
            (.ite (.letE (.pairE (.pairE (.fstE (.var 2)) (.fstE (.var 1))) (.sndE (.var 2)))
                (clampVars 1 listContainsProg))
              (.pairE (.unary (.consBit true) (.fstE (.var 1))) (.const []))
              (.pairE (.fstE (.var 1)) (.const [true]))))
          emptyOracle (pairWord s qsEnc :: env) = some (pairWord jw [true], st) := by
    intro xs jw; induction xs with
    | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons c cs ih =>
        let e1 := [c] :: pairWord jw [true] :: pairWord s qsEnc :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([true], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hst := evalProg_ite_of (f := 6)
          (f' := .ite (.letE (.pairE (.pairE (.fstE (.var 2)) (.fstE (.var 1))) (.sndE (.var 2)))
              (clampVars 1 listContainsProg))
            (.pairE (.unary (.consBit true) (.fstE (.var 1))) (.const []))
            (.pairE (.fstE (.var 1)) (.const [true])))
          hsnd
          (by simpa [wordToBool, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1)
          (by omega)
        rcases ih with ⟨s2, _, he2⟩
        have hres := evalLoop_cons_of (f := (cs.length + 1) * 8) hst he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hloop : ∀ (rem j : Nat), j + rem ≤ k + 1 →
      ∃ st, st ≤ rem * S ∧
        evalLoop (rem * S) (List.replicate rem true) (pairWord (List.replicate j true) [])
          (.ite (.sndE (.var 1)) (.var 1)
            (.ite (.letE (.pairE (.pairE (.fstE (.var 2)) (.fstE (.var 1))) (.sndE (.var 2)))
                (clampVars 1 listContainsProg))
              (.pairE (.unary (.consBit true) (.fstE (.var 1))) (.const []))
              (.pairE (.fstE (.var 1)) (.const [true]))))
          emptyOracle (pairWord s qsEnc :: env) =
          some (pairWord
            (List.replicate (firstFreeSliceAux s (decodeWordList qsEnc) rem j) true)
            (if firstFreeSliceAux s (decodeWordList qsEnc) rem j < j + rem then [true] else []),
            st) := by
    intro rem; induction rem with
    | zero => intro j _; exact ⟨0, by simp, by simp [evalLoop, firstFreeSliceAux]⟩
    | succ r ih =>
        intro j hjr
        let jw := List.replicate j true
        let e1 := [true] :: pairWord jw [] :: pairWord s qsEnc :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hsE : evalProg 2 (.fstE (.var 2)) emptyOracle e1 = some (s, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e1) (by omega)
        have hqE : evalProg 2 (.sndE (.var 2)) emptyOracle e1 = some (qsEnc, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e1) (by omega)
        have hjE : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (jw, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hsq := evalProg_binary_of (op := .pairW) (f := T + 10) hsE hjE
          (by simp [binOpCost, jw]; dsimp only [T]; omega)
        have hsq_len : (sliceQuery s j).length ≤ T := by
          simp only [sliceQuery, pairWord_length, List.length_replicate]; dsimp only [T]; omega
        have hpr := evalProg_binary_of (op := .pairW) (f := 3 * T + M + 20) hsq hqE
          (by simp [binOpCost, evalBinOp, pairWord_length, jw]; dsimp only [T, M]; omega)
        rcases evalProg_listContains (sliceQuery s j) qsEnc [] with ⟨sLC, _, hLC⟩
        have hLC' : evalProg ((M + 1) * (12 * (M + T) + 74)) (clampVars 1 listContainsProg)
            emptyOracle (pairWord (sliceQuery s j) qsEnc :: e1) =
            some (if (decodeWordList qsEnc).contains (sliceQuery s j) then [true] else [], sLC) := by
          rw [evalProg_clamp1_cons]
          exact evalProg_mono (f₁ := (M + 1) * (12 * (M + (sliceQuery s j).length) + 74))
            (Nat.mul_le_mul_left (M + 1) (by omega)) hLC
        have hletLC := evalProg_letE_of (f := (M + 1) * (12 * (M + T) + 74) + 3 * T + M + 26)
          (by simpa [evalBinOp, sliceQuery, jw] using hpr) hLC' (by omega)
        cases hc : (decodeWordList qsEnc).contains (sliceQuery s j) with
        | true =>
            have hcons := evalProg_unary_of (op := .consBit true) (f := 3) hjE (by omega)
            have hprT := evalProg_binary_of (op := .pairW) (f := 2 * T + 12) hcons
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1)
              (by simp [binOpCost, evalUnaryOp, jw]; dsimp only [T]; omega)
            have hletLC_t := hletLC; rw [hc] at hletLC_t; simp only [↓reduceIte] at hletLC_t
            have hi2 := evalProg_ite_of (f := (M + 1) * (12 * (M + T) + 74) + 5 * T + M + 44)
              (f' := .pairE (.fstE (.var 1)) (.const [true]))
              hletLC_t
              (by simpa [wordToBool, evalUnaryOp, evalBinOp] using hprT) (by omega)
            have hst := evalProg_ite_of (f := (M + 1) * (12 * (M + T) + 74) + 5 * T + M + 50)
              (t := .var 1) hsnd (by simpa [wordToBool] using hi2) (by omega)
            rcases ih (j + 1) (by omega) with ⟨s2, _, he2⟩
            have hS_ok : ((M + 1) * (12 * (M + T) + 74) + 5 * T + M + 50) + 1 ≤ S := by
              dsimp only [S]; omega
            have hres := evalLoop_cons_of (f := (r + 1) * S)
              (by simpa [jw, List.replicate_succ] using hst) he2 (add_step_le hS_ok)
            have harith : j + (r + 1) = j + 1 + r := by omega
            refine ⟨_, evalLoop_steps_le_fuel hres, ?_⟩
            simpa only [List.replicate_succ, firstFreeSliceAux, hc, ↓reduceIte, harith, jw] using hres
        | false =>
            have hprF := evalProg_binary_of (op := .pairW) (f := 2 * T + 12) hjE
              (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1)
              (by simp [binOpCost, jw]; dsimp only [T]; omega)
            have hletLC_f := hletLC; rw [hc] at hletLC_f
            simp only [Bool.false_eq_true, ↓reduceIte] at hletLC_f
            have hi2 := evalProg_ite_of (f := (M + 1) * (12 * (M + T) + 74) + 5 * T + M + 44)
              (t := .pairE (.unary (.consBit true) (.fstE (.var 1))) (.const []))
              hletLC_f
              (by simpa [wordToBool, evalBinOp] using hprF) (by omega)
            have hst := evalProg_ite_of (f := (M + 1) * (12 * (M + T) + 74) + 5 * T + M + 50)
              (t := .var 1) hsnd (by simpa [wordToBool] using hi2) (by omega)
            rcases hdone (List.replicate r true) jw with ⟨s2, _, he2⟩
            have he2' := evalLoop_mono (f₂ := r * S)
              (by simpa using Nat.mul_le_mul_left r (show 8 ≤ S by dsimp only [S]; omega)) he2
            have hS_ok : ((M + 1) * (12 * (M + T) + 74) + 5 * T + M + 50) + 1 ≤ S := by
              dsimp only [S]; omega
            have hres := evalLoop_cons_of (f := (r + 1) * S) hst he2' (add_step_le hS_ok)
            have hlt : j < j + (r + 1) := by omega
            refine ⟨_, evalLoop_steps_le_fuel hres, ?_⟩
            simpa only [List.replicate_succ, firstFreeSliceAux, hc, Bool.false_eq_true,
              ↓reduceIte, hlt, jw] using hres
  have hrep := evalProg_const_of (w := List.replicate (k + 1) true) (f := k + 2) (by simp)
    emptyOracle (pairWord s qsEnc :: env)
  have hinit := evalProg_binary_of (op := .pairW) (f := 8)
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (pairWord s qsEnc :: env))
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (pairWord s qsEnc :: env))
    (by simp [binOpCost])
  rcases hloop (k + 1) 0 (by omega) with ⟨sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := (k + 1) * S + k + 20) hrep
    (by simpa [evalBinOp] using hinit) hL (by omega)
  let j0 := firstFreeSliceAux s (decodeWordList qsEnc) (k + 1) 0
  let flag : Word := if j0 < k + 1 then [true] else []
  let eOut := pairWord (List.replicate j0 true) flag :: pairWord s qsEnc :: env
  have hsndO : evalProg 2 (.sndE (.var 0)) emptyOracle eOut = some (flag, 2) := by
    simpa [eOut, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle eOut) (by omega)
  have hfstO : evalProg 2 (.fstE (.var 0)) emptyOracle eOut =
      some (List.replicate j0 true, 2) := by
    simpa [eOut, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle eOut) (by omega)
  have hiteO : ∃ sO, evalProg 8 (.ite (.sndE (.var 0)) (.fstE (.var 0)) (.const []))
      emptyOracle eOut = some (List.replicate (safeFreeSlice k s (decodeWordList qsEnc)) true, sO) := by
    by_cases hlt : j0 < k + 1
    · have hfl : flag = [true] := by simp [flag, hlt]
      have hi := evalProg_ite_of (f := 8) (f' := .const []) (by simpa [hfl] using hsndO)
        (by simpa [wordToBool] using hfstO) (by omega)
      exact ⟨_, by simpa [safeFreeSlice, j0, hlt] using hi⟩
    · have hfl : flag = [] := by simp [flag, hlt]
      have hi := evalProg_ite_of (f := 8) (t := .fstE (.var 0)) (by simpa [hfl] using hsndO)
        (by simpa [wordToBool] using
          evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle eOut) (by omega)
      exact ⟨_, by simpa [safeFreeSlice, j0, hlt] using hi⟩
  rcases hiteO with ⟨_, hO⟩
  have hres := evalProg_letE_of (f := F) (by simpa [j0, flag] using hlb) hO
    (by dsimp only [F]; omega)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [safeFreeSliceProg] using hres⟩

/-- Pure stage-step function for Separation 2 (`≤_{k-tt}^{SN} ⊊ ≤_{(k+1)-tt}^p`): unzips `eBits`
into `(cV, cQ, cE)`, searches for a witness `w*` via `firstValidWit`, simulates `cQ` to obtain
query list `qs`, selects unqueried slice `j* = safeFreeSlice k s qs < k + 1`, evaluates `qs`
against `h`, simulates `cE` to obtain `bPred`, and records `(sliceQuery s j*, !bPred)`. -/
def snBttKStepFn (k : Nat) (eBits s : Word) (B : Nat) (h : List (Word × Bool)) : Word × Bool :=
  let u1 := unzipBits eBits
  let u2 := unzipBits u1.2
  let u3 := unzipBits u2.2
  match firstValidWit u1.1 s B with
  | none => (sliceQuery s 0, false)
  | some w =>
      let qsEnc :=
        match evalProg B (decodeProg (bitsToNat u2.1)) emptyOracle [pairWord s w] with
        | some (v, _) => v
        | none => []
      let jStar := safeFreeSlice k s (decodeWordList qsEnc)
      let ans := (decodeWordList qsEnc).map (evalHist h)
      let bPred :=
        match evalProg B (decodeProg (bitsToNat u3.1)) emptyOracle
            [pairWord (pairWord s w) ans] with
        | some (v, _) => wordToBool v
        | none => false
      (sliceQuery s jStar, !bPred)

/-- Oracle-free program implementing `snBttKStepFn k`. -/
def snBttKStepProg (k : Nat) : OracleProg :=
  .letE (.letE (.fstE (.fstE (.var 0))) (clampVars 1 unzipBitsProg))
    (.letE (.letE (.sndE (.var 0)) (clampVars 1 unzipBitsProg))
      (.letE (.fstE (.letE (.sndE (.var 0)) (clampVars 1 unzipBitsProg)))
        (.letE (.letE (.pairE (.pairE (.fstE (.var 2)) (.fstE (.sndE (.var 3))))
              (.sndE (.fstE (.var 3)))) (clampVars 1 firstWitProg))
          (.ite (.var 0)
            (.letE
              (.letE (.simProg (.fstE (.var 2))
                  (.pairE (.sndE (.fstE (.var 4))) (.unary .tailW (.var 0)))
                  (.fstE (.sndE (.var 4))))
                (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
              (.letE
                (.letE (.pairE (.sndE (.fstE (.var 5))) (.var 0))
                  (clampVars 1 (safeFreeSliceProg k)))
                (.letE
                  (.letE (.pairE (.var 1) (.sndE (.sndE (.var 6))))
                    (clampVars 1 mapEvalHistProg))
                  (.pairE (.pairE (.sndE (.fstE (.var 7))) (.var 1))
                    (.ite
                      (.letE
                        (.simProg (.var 4)
                          (.pairE (.pairE (.sndE (.fstE (.var 7))) (.unary .tailW (.var 3)))
                            (.var 0))
                          (.fstE (.sndE (.var 7))))
                        (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
                      (.const [false]) (.const [true]))))))
            (.pairE (.pairE (.sndE (.fstE (.var 4))) (.const [])) (.const [false]))))))

/-- `snBttKStepProg k` is oracle-free. -/
theorem snBttKStepProg_oracleFree (k : Nat) : OracleFree (snBttKStepProg k) := by
  simp only [snBttKStepProg, OracleFree,
    clampVars_oracleFree _ _ unzipBitsProg_oracleFree,
    clampVars_oracleFree _ _ firstWitProg_oracleFree,
    clampVars_oracleFree _ _ (safeFreeSliceProg_oracleFree k),
    clampVars_oracleFree _ _ mapEvalHistProg_oracleFree, and_self]

/-- Target oracle language `langB_k k ∈ InEEXP` for Separation 2. -/
def langB_k (k : Nat) : Lang := genLang (snBttKStepFn k)

/-- Source language `langA_k k ∈ InEEXP` reducing to `langB_k k` via `(k + 1)`-truth-table parity. -/
def langA_k (k : Nat) (x : Word) : Bool :=
  xor (baseDiagVal x) (xorList ((List.range (k + 1)).map (fun j => langB_k k (sliceQuery x j))))

private theorem snBttKStepFn_key_props (k : Nat) :
    (∀ e, stageLen e ≤
      (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)).1.length) ∧
    (∀ e, (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)).1.length ≤ 2 * stageLen e + k + 2) ∧
    (∀ e₁ e₂, e₁ ≠ e₂ →
      (snBttKStepFn k (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁)
        (genHist (snBttKStepFn k) e₁)).1 ≠
      (snBttKStepFn k (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂)
        (genHist (snBttKStepFn k) e₂)).1) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e₁ e₂ hne heq => ?_⟩
  · simp only [snBttKStepFn]; split <;> simp [sliceQuery, stageWord]; omega; omega
  · simp only [snBttKStepFn]
    split
    · simp [sliceQuery, stageWord]; omega
    · rename_i w _
      dsimp only
      simp only [sliceQuery, pairWord_length, stageWord, List.length_replicate]
      have hlt := safeFreeSlice_lt k (List.replicate (stageLen e) true)
        (decodeWordList (match evalProg (2 ^ stageLen e)
          (decodeProg (bitsToNat (unzipBits (unzipBits (natToBits e)).2).1)) emptyOracle
          [pairWord (List.replicate (stageLen e) true) w] with | some (v, _) => v | none => []))
      omega
  · have hfst : ∀ e, fstWord (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)).1 = stageWord e := by
      intro e; simp only [snBttKStepFn]; split <;> simp [sliceQuery]
    have h1 := congrArg fstWord heq
    rw [hfst e₁, hfst e₂] at h1
    exact hne (stageWord_inj h1)

private theorem snBttKStep_eval_aux (k n B P H : Nat)
    (hB : B = 2 ^ n) (hP : P = 2 ^ (B + 1)) (hH : H = (n + 1) * (4 * (2 * n + k + 2) + 8)) :
    let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
    let M := 2 * B + 2 * n + 4
    let T := 2 * n + k + 4
    let Sfs := (M + 1) * (12 * (M + T) + 74) + 6 * T + M + 60
    let Sme := (H + 1) * (12 * (H + M) + 70) + 18 * M + H + 128
    let Fst := P * Q + (k + 1) * Sfs + (M + 1) * Sme + 20 * M + 70 * B + H +
      80 * (n + 2) ^ 2 + 12 * k + 1500
    ∀ e, stageLen e ≤ n →
      let entry := snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)
      ∃ s, s ≤ Fst ∧
        evalProg Fst (snBttKStepProg k) emptyOracle
          [pairWord (pairWord (natToBits e) (stageWord e))
            (pairWord (List.replicate (2 ^ stageLen e) true)
              (encStageHist (genHist (snBttKStepFn k) e)))] =
          some (pairWord entry.1 [entry.2], s) := by
  intro Q M T Sfs Sme Fst e hle
  let eb := natToBits e
  let sw := stageWord e
  let B' := 2 ^ stageLen e
  let bud := List.replicate B' true
  let h := genHist (snBttKStepFn k) e
  let hE := encStageHist h
  let z0 := pairWord (pairWord eb sw) (pairWord bud hE)
  have hB'_le : B' ≤ B := by rw [hB]; exact Nat.pow_le_pow_right (by decide) hle
  have hB'_pos : 1 ≤ B' := Nat.one_le_pow _ _ (by decide)
  have hsw_len : sw.length = stageLen e := by simp [sw, stageWord]
  have hsw_le_B' : sw.length ≤ B' := by rw [hsw_len]; exact le_of_lt (Nat.lt_two_pow_self)
  have heb_le_n : eb.length ≤ n + 1 := by
    have h1 := natToBits_length_le e; have h2 := add_le_stageLen e; dsimp only [eb]; omega
  have heb_le_B' : eb.length ≤ B' := by
    have h1 := natToBits_length_le e; have h2 := add_le_stageLen e
    have h3 : stageLen e < 2 ^ stageLen e := Nat.lt_two_pow_self
    dsimp only [eb, B']; omega
  have hhE_le : hE.length ≤ H := by
    have h1 := encStageHist_genHist_length_le (snBttKStepFn k) e (2 * n + k + 2) (fun e' he' => by
      have hk := (snBttKStepFn_key_props k).2.1 e'
      have hlt := stageLen_strictMono he'
      omega)
    have h2 : e ≤ n := by have := add_le_stageLen e; omega
    rw [hH]; exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  -- 1. Three unzips
  have heb0 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [z0] = some (eb, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z0]) (by omega)
    simpa [z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
  rcases evalProg_unzipBits eb [] with ⟨sU1, _, hU1⟩
  have hU1' : evalProg ((eb.length + 1) * (8 * eb.length + 48)) (clampVars 1 unzipBitsProg)
      emptyOracle (eb :: [z0]) = some (pairWord (unzipBits eb).1 (unzipBits eb).2, sU1) := by
    rw [evalProg_clamp1_cons]; exact hU1
  have hletU1 := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) heb0 hU1'
    (by have := Nat.mul_le_mul (show eb.length + 1 ≤ n + 2 by omega)
          (show 8 * eb.length + 48 ≤ 8 * n + 60 by omega); omega)
  let cV := (unzipBits eb).1
  let r1 := (unzipBits eb).2
  have hcV_le : cV.length ≤ B' := le_trans (unzipBits_length_le eb).1 heb_le_B'
  have hr1_le : r1.length ≤ n + 1 := le_trans (unzipBits_length_le eb).2 heb_le_n
  let e1 := pairWord cV r1 :: [z0]
  have hr1E : evalProg 2 (.sndE (.var 0)) emptyOracle e1 = some (r1, 2) := by
    simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1) (by omega)
  rcases evalProg_unzipBits r1 [] with ⟨sU2, _, hU2⟩
  have hU2' : evalProg ((r1.length + 1) * (8 * r1.length + 48)) (clampVars 1 unzipBitsProg)
      emptyOracle (r1 :: e1) = some (pairWord (unzipBits r1).1 (unzipBits r1).2, sU2) := by
    rw [evalProg_clamp1_cons]; exact hU2
  have hletU2 := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) hr1E hU2'
    (by have := Nat.mul_le_mul (show r1.length + 1 ≤ n + 2 by omega)
          (show 8 * r1.length + 48 ≤ 8 * n + 60 by omega); omega)
  let cQ := (unzipBits r1).1
  let r2 := (unzipBits r1).2
  have hr2_le : r2.length ≤ n + 1 := le_trans (unzipBits_length_le r1).2 hr1_le
  let e2 := pairWord cQ r2 :: e1
  have hr2E : evalProg 2 (.sndE (.var 0)) emptyOracle e2 = some (r2, 2) := by
    simpa [e2, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2) (by omega)
  rcases evalProg_unzipBits r2 [] with ⟨sU3, _, hU3⟩
  have hU3' : evalProg ((r2.length + 1) * (8 * r2.length + 48)) (clampVars 1 unzipBitsProg)
      emptyOracle (r2 :: e2) = some (pairWord (unzipBits r2).1 (unzipBits r2).2, sU3) := by
    rw [evalProg_clamp1_cons]; exact hU3
  have hletU3 := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) hr2E hU3'
    (by have := Nat.mul_le_mul (show r2.length + 1 ≤ n + 2 by omega)
          (show 8 * r2.length + 48 ≤ 8 * n + 60 by omega); omega)
  have hcE2 := evalProg_unary_of (op := .fstW) (f := (n + 2) * (8 * n + 60) + 12) hletU3 (by omega)
  simp only [evalUnaryOp, fstWord_pairWord] at hcE2
  let cE := (unzipBits r2).1
  let e3 := cE :: e2
  -- 2. Call `firstWitProg`
  have hcV3 : evalProg 2 (.fstE (.var 2)) emptyOracle e3 = some (cV, 2) := by
    simpa [e3, e2, e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e3) (by omega)
  have hbud3 : evalProg 3 (.fstE (.sndE (.var 3))) emptyOracle e3 = some (bud, 3) := by
    have u := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
    simpa [e3, e2, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
  have hsw3 : evalProg 3 (.sndE (.fstE (.var 3))) emptyOracle e3 = some (sw, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
    simpa [e3, e2, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
  have hprCB := evalProg_binary_of (op := .pairW) (f := 3 * B + 12) hcV3 hbud3
    (by simp [binOpCost, bud]; omega)
  have hprFW := evalProg_binary_of (op := .pairW) (f := 9 * B + n + 30) hprCB hsw3
    (by simp [binOpCost, evalBinOp, pairWord_length, bud]; omega)
  rcases evalProg_firstWit cV sw B' [] hcV_le hsw_le_B' hB'_pos with ⟨sFW, _, hFW⟩
  have hFW_mono : 2 ^ (B' + 1) * (16 * (B' + 2) * (B' + 2) + 80 * (B' + 2) + 220) +
      40 * (B' + 2) + 20 ≤ P * Q + 40 * (B + 2) + 20 := by
    have hp : 2 ^ (B' + 1) ≤ P := by rw [hP]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hq : 16 * (B' + 2) * (B' + 2) + 80 * (B' + 2) + 220 ≤ Q := by dsimp only [Q]; nlinarith
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hp hq) (by omega)) 20
  have hFW' : evalProg (P * Q + 40 * (B + 2) + 20) (clampVars 1 firstWitProg) emptyOracle
      (pairWord (pairWord cV bud) sw :: e3) =
      some (match firstValidWit cV sw B' with | none => [] | some w => true :: w, sFW) := by
    rw [evalProg_clamp1_cons]
    exact evalProg_mono hFW_mono hFW
  have hletFW := evalProg_letE_of (f := P * Q + 50 * B + n + 140)
    (by simpa [evalBinOp] using hprFW) hFW' (by omega)
  let fwOut := match firstValidWit cV sw B' with | none => [] | some w => true :: w
  let e4 := fwOut :: e3
  let entry := snBttKStepFn k eb sw B' h
  -- 3. Branch on `fwOut`
  have hbody : ∃ sB, evalProg ((k + 1) * Sfs + (M + 1) * Sme + 18 * M + 10 * B + H + 12 * k + 400)
      (.ite (.var 0)
        (.letE
          (.letE (.simProg (.fstE (.var 2))
              (.pairE (.sndE (.fstE (.var 4))) (.unary .tailW (.var 0)))
              (.fstE (.sndE (.var 4))))
            (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
          (.letE
            (.letE (.pairE (.sndE (.fstE (.var 5))) (.var 0))
              (clampVars 1 (safeFreeSliceProg k)))
            (.letE
              (.letE (.pairE (.var 1) (.sndE (.sndE (.var 6))))
                (clampVars 1 mapEvalHistProg))
              (.pairE (.pairE (.sndE (.fstE (.var 7))) (.var 1))
                (.ite
                  (.letE
                    (.simProg (.var 4)
                      (.pairE (.pairE (.sndE (.fstE (.var 7))) (.unary .tailW (.var 3)))
                        (.var 0))
                      (.fstE (.sndE (.var 7))))
                    (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
                  (.const [false]) (.const [true]))))))
        (.pairE (.pairE (.sndE (.fstE (.var 4))) (.const [])) (.const [false])))
      emptyOracle e4 = some (pairWord entry.1 [entry.2], sB) := by
    have hfw4 : evalProg 1 (.var 0) emptyOracle e4 = some (fwOut, 1) := by
      simpa [e4] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e4
    cases hfw : firstValidWit cV sw B' with
    | none =>
        have hsw4 : evalProg 3 (.sndE (.fstE (.var 4))) emptyOracle e4 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 4 emptyOracle e4) (by omega)
          simpa [e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hsq0 := evalProg_binary_of (op := .pairW) (f := 2 * n + 10) hsw4
          (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e4)
          (by simp [binOpCost]; omega)
        have hpr0 := evalProg_binary_of (op := .pairW) (f := 6 * n + 26) hsq0
          (evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle e4)
          (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
        have hi := evalProg_ite_of
          (f := (k + 1) * Sfs + (M + 1) * Sme + 18 * M + 10 * B + H + 12 * k + 400)
          (t := .letE
            (.letE (.simProg (.fstE (.var 2))
                (.pairE (.sndE (.fstE (.var 4))) (.unary .tailW (.var 0)))
                (.fstE (.sndE (.var 4))))
              (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
            (.letE
              (.letE (.pairE (.sndE (.fstE (.var 5))) (.var 0))
                (clampVars 1 (safeFreeSliceProg k)))
              (.letE
                (.letE (.pairE (.var 1) (.sndE (.sndE (.var 6))))
                  (clampVars 1 mapEvalHistProg))
                (.pairE (.pairE (.sndE (.fstE (.var 7))) (.var 1))
                  (.ite
                    (.letE
                      (.simProg (.var 4)
                        (.pairE (.pairE (.sndE (.fstE (.var 7))) (.unary .tailW (.var 3)))
                          (.var 0))
                        (.fstE (.sndE (.var 7))))
                      (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
                    (.const [false]) (.const [true]))))))
          (by simpa [fwOut, hfw] using hfw4)
          (by simpa [wordToBool, evalBinOp] using hpr0)
          (by dsimp only [M]; omega)
        exact ⟨_, by simpa [entry, snBttKStepFn, hfw, sliceQuery, cV, r1, cQ, r2, cE] using hi⟩
    | some w =>
        have hw_le : w.length ≤ B' + 1 := firstValidWit_length_le cV sw B' hfw
        -- 3a. Simulate `cQ` on `pairWord sw w`
        have hcQ4 : evalProg 2 (.fstE (.var 2)) emptyOracle e4 = some (cQ, 2) := by
          simpa [e4, e3, e2, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e4) (by omega)
        have hsw4 : evalProg 3 (.sndE (.fstE (.var 4))) emptyOracle e4 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 4 emptyOracle e4) (by omega)
          simpa [e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hbud4 : evalProg 3 (.fstE (.sndE (.var 4))) emptyOracle e4 = some (bud, 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 4 emptyOracle e4) (by omega)
          simpa [e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
        have htl4 : evalProg 2 (.unary .tailW (.var 0)) emptyOracle e4 = some (w, 2) := by
          simpa [fwOut, hfw, evalUnaryOp] using
            evalProg_unary_of (op := .tailW) (f := 2) hfw4 (by omega)
        have hprSW := evalProg_binary_of (op := .pairW) (f := 2 * n + B + 14) hsw4 htl4
          (by simp [binOpCost]; omega)
        have hsimQ := evalProg_simProg_of (f := 3 * B + 2 * n + 26) hcQ4
          (by simpa [evalBinOp] using hprSW) hbud4 (by simp [bud]; omega)
        have hbl : bud.length = B' := by simp [bud]
        rw [hbl] at hsimQ
        let qsEnc : Word :=
          match evalProg B' (decodeProg (bitsToNat cQ)) emptyOracle [pairWord sw w] with
          | some (v, _) => v
          | none => []
        have hqs_eval : ∃ sQ, qsEnc.length ≤ M ∧
            evalProg (3 * B + 2 * n + 36)
              (.letE (.simProg (.fstE (.var 2))
                  (.pairE (.sndE (.fstE (.var 4))) (.unary .tailW (.var 0)))
                  (.fstE (.sndE (.var 4))))
                (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
              emptyOracle e4 = some (qsEnc, sQ) := by
          cases heQ : evalProg B' (decodeProg (bitsToNat cQ)) emptyOracle [pairWord sw w] with
          | none =>
              rw [heQ] at hsimQ; dsimp only at hsimQ
              let eQ := [] :: e4
              have hv := evalProg_var_of (f := 1) (by omega) 0 emptyOracle eQ
              have hi := evalProg_ite_of (f := 6) (t := .unary .tailW (.var 0)) (by simpa [eQ] using hv)
                (by simpa [wordToBool] using
                  evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle eQ) (by omega)
              have hl := evalProg_letE_of (f := 3 * B + 2 * n + 36) hsimQ hi (by omega)
              exact ⟨_, by simp [qsEnc, heQ], by simpa [qsEnc, heQ] using hl⟩
          | some pr =>
              rcases pr with ⟨v, _⟩; rw [heQ] at hsimQ; dsimp only at hsimQ
              have hv_len : v.length ≤ M := by
                have h1 := evalProg_length_le heQ; have h2 := (evalProg_steps_le_fuel heQ).2
                simp only [maxEnv, Nat.max_zero, pairWord_length] at h1
                dsimp only [M]; omega
              let eQ := (true :: v) :: e4
              have hv : evalProg 1 (.var 0) emptyOracle eQ = some (true :: v, 1) := by
                simpa [eQ] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle eQ
              have htl := evalProg_unary_of (op := .tailW) (f := 2) hv (by omega)
              have hi := evalProg_ite_of (f := 6) (f' := .const []) hv
                (by simpa [wordToBool, evalUnaryOp] using htl) (by omega)
              have hl := evalProg_letE_of (f := 3 * B + 2 * n + 36) hsimQ hi (by omega)
              exact ⟨_, by simpa [qsEnc, heQ] using hv_len, by simpa [qsEnc, heQ] using hl⟩
        rcases hqs_eval with ⟨_, hqs_le, hQ⟩
        let e5 := qsEnc :: e4
        -- 3b. Call `safeFreeSliceProg k`
        have hsw5 : evalProg 3 (.sndE (.fstE (.var 5))) emptyOracle e5 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 5 emptyOracle e5) (by omega)
          simpa [e5, e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hqs5 : evalProg 1 (.var 0) emptyOracle e5 = some (qsEnc, 1) := by
          simpa [e5] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e5
        have hprSQ := evalProg_binary_of (op := .pairW) (f := 2 * n + M + 12) hsw5 hqs5
          (by simp [binOpCost]; omega)
        rcases evalProg_safeFreeSlice k sw qsEnc [] with ⟨sFS, _, hFS⟩
        have hFS_mono : (k + 1) * ((qsEnc.length + 1) *
              (12 * (qsEnc.length + (2 * sw.length + k + 4)) + 74) +
              6 * (2 * sw.length + k + 4) + qsEnc.length + 60) + k + 40 ≤
            (k + 1) * Sfs + k + 40 := by
          have hT : 2 * sw.length + k + 4 ≤ T := by dsimp only [T]; omega
          have hm1 : (qsEnc.length + 1) * (12 * (qsEnc.length + (2 * sw.length + k + 4)) + 74) ≤
              (M + 1) * (12 * (M + T) + 74) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hS : (qsEnc.length + 1) * (12 * (qsEnc.length + (2 * sw.length + k + 4)) + 74) +
              6 * (2 * sw.length + k + 4) + qsEnc.length + 60 ≤ Sfs := by
            dsimp only [Sfs]; omega
          have hm2 := Nat.mul_le_mul_left (k + 1) hS
          omega
        let jStar := safeFreeSlice k sw (decodeWordList qsEnc)
        let jWord := List.replicate jStar true
        have hj_lt : jStar < k + 1 := safeFreeSlice_lt k sw (decodeWordList qsEnc)
        have hFS' : evalProg ((k + 1) * Sfs + k + 40) (clampVars 1 (safeFreeSliceProg k))
            emptyOracle (pairWord sw qsEnc :: e5) = some (jWord, sFS) := by
          rw [evalProg_clamp1_cons]
          exact evalProg_mono hFS_mono hFS
        have hletFS := evalProg_letE_of (f := (k + 1) * Sfs + 2 * n + M + k + 56)
          (by simpa [evalBinOp] using hprSQ) hFS' (by omega)
        let e6 := jWord :: e5
        -- 3c. Call `mapEvalHistProg`
        have hqs6 : evalProg 1 (.var 1) emptyOracle e6 = some (qsEnc, 1) := by
          simpa [e6, e5] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e6
        have hh6 : evalProg 3 (.sndE (.sndE (.var 6))) emptyOracle e6 = some (hE, 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 6 emptyOracle e6) (by omega)
          simpa [e6, e5, e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hprQH := evalProg_binary_of (op := .pairW) (f := 2 * M + H + 12) hqs6 hh6
          (by simp [binOpCost]; omega)
        rcases evalProg_mapEvalHist h qsEnc [] with ⟨sME, _, hME⟩
        have hME_mono : (qsEnc.length + 1) * ((hE.length + 1) * (12 * (hE.length + qsEnc.length) + 70) +
              18 * qsEnc.length + hE.length + 128) + 4 * qsEnc.length + 40 ≤
            (M + 1) * Sme + 4 * M + 40 := by
          have hm1 : (hE.length + 1) * (12 * (hE.length + qsEnc.length) + 70) ≤
              (H + 1) * (12 * (H + M) + 70) := Nat.mul_le_mul (by omega) (by omega)
          have hS : (hE.length + 1) * (12 * (hE.length + qsEnc.length) + 70) +
              18 * qsEnc.length + hE.length + 128 ≤ Sme := by dsimp only [Sme]; omega
          have hm2 := Nat.mul_le_mul (show qsEnc.length + 1 ≤ M + 1 by omega) hS
          omega
        let ans := (decodeWordList qsEnc).map (evalHist h)
        have hans_le : ans.length ≤ M := by
          simp only [ans, List.length_map]
          exact le_trans (decodeWordList_length_le qsEnc) hqs_le
        have hME' : evalProg ((M + 1) * Sme + 4 * M + 40) (clampVars 1 mapEvalHistProg)
            emptyOracle (pairWord qsEnc hE :: e6) = some (ans, sME) := by
          rw [evalProg_clamp1_cons]
          exact evalProg_mono hME_mono hME
        have hletME := evalProg_letE_of (f := (M + 1) * Sme + 6 * M + H + 56)
          (by simpa [evalBinOp] using hprQH) hME' (by omega)
        let e7 := ans :: e6
        -- 3d. Simulate `cE` on `pairWord (pairWord sw w) ans` and negate
        have hsw7 : evalProg 3 (.sndE (.fstE (.var 7))) emptyOracle e7 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 7 emptyOracle e7) (by omega)
          simpa [e7, e6, e5, e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hj7 : evalProg 1 (.var 1) emptyOracle e7 = some (jWord, 1) := by
          simpa [e7, e6] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e7
        have hkey7 := evalProg_binary_of (op := .pairW) (f := 2 * n + k + 12) hsw7 hj7
          (by simp [binOpCost, jWord]; omega)
        have hcE7 : evalProg 1 (.var 4) emptyOracle e7 = some (cE, 1) := by
          simpa [e7, e6, e5, e4, e3] using evalProg_var_of (f := 1) (by omega) 4 emptyOracle e7
        have hfw7 : evalProg 1 (.var 3) emptyOracle e7 = some (true :: w, 1) := by
          simpa [e7, e6, e5, e4, fwOut, hfw] using evalProg_var_of (f := 1) (by omega) 3 emptyOracle e7
        have hw7 : evalProg 2 (.unary .tailW (.var 3)) emptyOracle e7 = some (w, 2) := by
          simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2) hfw7 (by omega)
        have hprSW7 := evalProg_binary_of (op := .pairW) (f := 2 * n + B + 14) hsw7 hw7
          (by simp [binOpCost]; omega)
        have hans7 : evalProg 1 (.var 0) emptyOracle e7 = some (ans, 1) := by
          simpa [e7] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e7
        have hprSWA7 := evalProg_binary_of (op := .pairW) (f := 6 * n + 3 * B + M + 28) hprSW7 hans7
          (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
        have hbud7 : evalProg 3 (.fstE (.sndE (.var 7))) emptyOracle e7 = some (bud, 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 7 emptyOracle e7) (by omega)
          simpa [e7, e6, e5, e4, e3, e2, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
        have hsimE := evalProg_simProg_of (f := 6 * n + 4 * B + M + 40) hcE7
          (by simpa [evalBinOp] using hprSWA7) hbud7 (by simp [bud]; omega)
        rw [hbl] at hsimE
        let bPred : Bool :=
          match evalProg B' (decodeProg (bitsToNat cE)) emptyOracle
              [pairWord (pairWord sw w) ans] with
          | some (v, _) => wordToBool v
          | none => false
        have hpred : ∃ sP, evalProg (6 * n + 4 * B + M + 56)
            (.ite
              (.letE
                (.simProg (.var 4)
                  (.pairE (.pairE (.sndE (.fstE (.var 7))) (.unary .tailW (.var 3))) (.var 0))
                  (.fstE (.sndE (.var 7))))
                (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
              (.const [false]) (.const [true]))
            emptyOracle e7 = some ([!bPred], sP) := by
          cases heE : evalProg B' (decodeProg (bitsToNat cE)) emptyOracle
              [pairWord (pairWord sw w) ans] with
          | none =>
              rw [heE] at hsimE; dsimp only at hsimE
              let eE := [] :: e7
              have hv : evalProg 1 (.var 0) emptyOracle eE = some ([], 1) := by
                simpa [eE] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle eE
              have hiE := evalProg_ite_of (f := 6) (t := .unary .tailW (.var 0)) hv
                (by simpa [wordToBool] using
                  evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle eE) (by omega)
              have hlE := evalProg_letE_of (f := 6 * n + 4 * B + M + 48) hsimE hiE (by omega)
              have hneg := evalProg_ite_of (f := 6 * n + 4 * B + M + 56) (t := .const [false]) hlE
                (by simpa [wordToBool] using
                  evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e7) (by omega)
              exact ⟨_, by simpa [bPred, heE] using hneg⟩
          | some pr =>
              rcases pr with ⟨v, _⟩; rw [heE] at hsimE; dsimp only at hsimE
              let eE := (true :: v) :: e7
              have hv : evalProg 1 (.var 0) emptyOracle eE = some (true :: v, 1) := by
                simpa [eE] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle eE
              have htl := evalProg_unary_of (op := .tailW) (f := 2) hv (by omega)
              have hiE := evalProg_ite_of (f := 6) (f' := .const []) hv
                (by simpa [wordToBool, evalUnaryOp] using htl) (by omega)
              have hlE := evalProg_letE_of (f := 6 * n + 4 * B + M + 48) hsimE hiE (by omega)
              cases hvb : wordToBool v
              · have hneg := evalProg_ite_of (f := 6 * n + 4 * B + M + 56) (t := .const [false])
                  hlE (by simpa [hvb] using
                    evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e7) (by omega)
                exact ⟨_, by simpa [bPred, heE, hvb] using hneg⟩
              · have hneg := evalProg_ite_of (f := 6 * n + 4 * B + M + 56) (f' := .const [true])
                  hlE (by simpa [hvb] using
                    evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle e7) (by omega)
                exact ⟨_, by simpa [bPred, heE, hvb] using hneg⟩
        rcases hpred with ⟨_, hP7⟩
        have hprOut := evalProg_binary_of (op := .pairW) (f := 12 * n + 4 * B + M + 3 * k + 80)
          hkey7 hP7 (by simp [binOpCost, evalBinOp, pairWord_length, jWord]; omega)
        have hlet7 := evalProg_letE_of
          (f := (M + 1) * Sme + 12 * n + 4 * B + 7 * M + H + 3 * k + 144) hletME hprOut
          (by have h1 : ((M + 1) * Sme + 6 * M + H + 56) +
                (12 * n + 4 * B + M + 3 * k + 80) + 1 =
                (M + 1) * Sme + (12 * n + 4 * B + 7 * M + H + 3 * k + 137) := by ring
              have h2 : (M + 1) * Sme + 12 * n + 4 * B + 7 * M + H + 3 * k + 144 =
                (M + 1) * Sme + (12 * n + 4 * B + 7 * M + H + 3 * k + 144) := by ring
              rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
        have hlet6 := evalProg_letE_of
          (f := (k + 1) * Sfs + (M + 1) * Sme + 14 * n + 4 * B + 8 * M + H + 4 * k + 210)
          hletFS hlet7
          (by have h1 : ((k + 1) * Sfs + 2 * n + M + k + 56) +
                ((M + 1) * Sme + 12 * n + 4 * B + 7 * M + H + 3 * k + 144) + 1 =
                ((k + 1) * Sfs + (M + 1) * Sme) + (14 * n + 4 * B + 8 * M + H + 4 * k + 201) := by ring
              have h2 : (k + 1) * Sfs + (M + 1) * Sme + 14 * n + 4 * B + 8 * M + H + 4 * k + 210 =
                ((k + 1) * Sfs + (M + 1) * Sme) + (14 * n + 4 * B + 8 * M + H + 4 * k + 210) := by ring
              rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
        have hlet5 := evalProg_letE_of
          (f := (k + 1) * Sfs + (M + 1) * Sme + 16 * n + 7 * B + 8 * M + H + 4 * k + 260)
          hQ hlet6
          (by have h1 : (3 * B + 2 * n + 36) +
                ((k + 1) * Sfs + (M + 1) * Sme + 14 * n + 4 * B + 8 * M + H + 4 * k + 210) + 1 =
                ((k + 1) * Sfs + (M + 1) * Sme) + (16 * n + 7 * B + 8 * M + H + 4 * k + 247) := by ring
              have h2 : (k + 1) * Sfs + (M + 1) * Sme + 16 * n + 7 * B + 8 * M + H + 4 * k + 260 =
                ((k + 1) * Sfs + (M + 1) * Sme) + (16 * n + 7 * B + 8 * M + H + 4 * k + 260) := by ring
              rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
        have hi4 := evalProg_ite_of
          (f := (k + 1) * Sfs + (M + 1) * Sme + 18 * M + 10 * B + H + 12 * k + 400)
          (f' := .pairE (.pairE (.sndE (.fstE (.var 4))) (.const [])) (.const [false]))
          (by simpa [fwOut, hfw] using hfw4)
          (by simpa [wordToBool] using hlet5)
          (by have h1 : 1 + ((k + 1) * Sfs + (M + 1) * Sme + 16 * n + 7 * B + 8 * M + H + 4 * k + 260) + 1 =
                ((k + 1) * Sfs + (M + 1) * Sme + H) + (16 * n + 7 * B + 8 * M + 4 * k + 262) := by ring
              have h2 : (k + 1) * Sfs + (M + 1) * Sme + 18 * M + 10 * B + H + 12 * k + 400 =
                ((k + 1) * Sfs + (M + 1) * Sme + H) + (18 * M + 10 * B + 12 * k + 400) := by ring
              rw [h1, h2]; apply Nat.add_le_add_left; dsimp only [M]; omega)
        exact ⟨_, by simpa [entry, snBttKStepFn, hfw, evalBinOp, sliceQuery, jWord, jStar,
            qsEnc, ans, bPred, cV, r1, cQ, r2, cE] using hi4⟩
  rcases hbody with ⟨_, hB4⟩
  let R := (k + 1) * Sfs + (M + 1) * Sme
  have hlet4 := evalProg_letE_of (f := P * Q + R + 18 * M + 60 * B + H + n + 12 * k + 560) hletFW hB4
    (by have h1 : (P * Q + 50 * B + n + 140) + (R + 18 * M + 10 * B + H + 12 * k + 400) + 1 =
          (P * Q + R + H) + (18 * M + 60 * B + n + 12 * k + 541) := by ring
        have h2 : P * Q + R + 18 * M + 60 * B + H + n + 12 * k + 560 =
          (P * Q + R + H) + (18 * M + 60 * B + n + 12 * k + 560) := by ring
        rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  have hlet3 := evalProg_letE_of
    (f := P * Q + R + 18 * M + 60 * B + H + n + (n + 2) * (8 * n + 60) + 12 * k + 580) hcE2 hlet4
    (by have h1 : ((n + 2) * (8 * n + 60) + 12) +
          (P * Q + R + 18 * M + 60 * B + H + n + 12 * k + 560) + 1 =
          (P * Q + R + H) + (18 * M + 60 * B + n + (n + 2) * (8 * n + 60) + 12 * k + 573) := by ring
        have h2 : P * Q + R + 18 * M + 60 * B + H + n + (n + 2) * (8 * n + 60) + 12 * k + 580 =
          (P * Q + R + H) + (18 * M + 60 * B + n + (n + 2) * (8 * n + 60) + 12 * k + 580) := by ring
        rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  have hlet2 := evalProg_letE_of
    (f := P * Q + R + 18 * M + 60 * B + H + n + 2 * ((n + 2) * (8 * n + 60)) + 12 * k + 600)
    hletU2 hlet3
    (by have h1 : ((n + 2) * (8 * n + 60) + 10) +
          (P * Q + R + 18 * M + 60 * B + H + n + (n + 2) * (8 * n + 60) + 12 * k + 580) + 1 =
          (P * Q + R + H) + (18 * M + 60 * B + n + 2 * ((n + 2) * (8 * n + 60)) + 12 * k + 591) := by ring
        have h2 : P * Q + R + 18 * M + 60 * B + H + n + 2 * ((n + 2) * (8 * n + 60)) + 12 * k + 600 =
          (P * Q + R + H) + (18 * M + 60 * B + n + 2 * ((n + 2) * (8 * n + 60)) + 12 * k + 600) := by ring
        rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  have hres := evalProg_letE_of (f := Fst) hletU1 hlet2 (by
    have hU3_le : 3 * ((n + 2) * (8 * n + 60)) + n ≤ 72 * (n + 2) ^ 2 + 180 := by nlinarith
    have h1 : ((n + 2) * (8 * n + 60) + 10) +
        (P * Q + R + 18 * M + 60 * B + H + n + 2 * ((n + 2) * (8 * n + 60)) + 12 * k + 600) + 1 =
        (P * Q + R + H) + (18 * M + 60 * B + (3 * ((n + 2) * (8 * n + 60)) + n) + 12 * k + 611) := by ring
    have h2 : Fst = (P * Q + R + H) + (20 * M + 70 * B + 80 * (n + 2) ^ 2 + 12 * k + 1500) := by
      dsimp only [Fst, R]; ring
    rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [snBttKStepProg, entry] using hres⟩

private theorem langB_k_dom_aux (k n B P H : Nat)
    (hB : B = 2 ^ n) (hP : P = 2 ^ (B + 1)) (hH : H = (n + 1) * (4 * (2 * n + k + 2) + 8)) :
    let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
    let M := 2 * B + 2 * n + 4
    let T := 2 * n + k + 4
    let Sfs := (M + 1) * (12 * (M + T) + 74) + 6 * T + M + 60
    let Sme := (H + 1) * (12 * (H + M) + 70) + 18 * M + H + 128
    let Fst := P * Q + (k + 1) * Sfs + (M + 1) * Sme + 20 * M + 70 * B + H +
      80 * (n + 2) ^ 2 + 12 * k + 1500
    (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H + 30 * (2 * n + k + 2) + 800) +
      (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤
      (600000 * (k + 2) ^ 3) * P * (B + 4) ^ 4 + (600000 * (k + 2) ^ 3) * (n + 2) ^ 5 := by
  intro Q M T Sfs Sme Fst
  have hnb : n + 2 ≤ B + 4 := by have := Nat.lt_two_pow_self (n := n); rw [hB]; omega
  have hM : M ≤ 4 * (B + 4) := by dsimp only [M]; omega
  have hT : T ≤ 2 * (k + 2) * (B + 4) := by
    have : T = 2 * n + k + 4 := rfl
    have h1 : 2 * n + k + 4 ≤ 2 * (k + 2) * (n + 2) := by nlinarith
    exact le_trans (by omega) (le_trans h1 (Nat.mul_le_mul_left _ hnb))
  have hH_n : H ≤ 16 * (k + 2) * (n + 2) ^ 2 := by
    rw [hH]
    have h1 : 4 * (2 * n + k + 2) + 8 ≤ 16 * (k + 2) * (n + 2) := by nlinarith
    have hm := Nat.mul_le_mul (show n + 1 ≤ n + 2 by omega) h1
    have heq : (n + 2) * (16 * (k + 2) * (n + 2)) = 16 * (k + 2) * (n + 2) ^ 2 := by ring
    omega
  have hH_B : H + 1 ≤ 17 * (k + 2) * (B + 4) ^ 2 := by
    have hsq : (n + 2) ^ 2 ≤ (B + 4) ^ 2 := Nat.pow_le_pow_left hnb 2
    have h1 : H ≤ 16 * (k + 2) * (B + 4) ^ 2 := le_trans hH_n (Nat.mul_le_mul_left _ hsq)
    have h2 : 1 ≤ (k + 2) * (B + 4) ^ 2 := Nat.succ_le_of_lt (by positivity)
    have h3 : 16 * (k + 2) * (B + 4) ^ 2 + (k + 2) * (B + 4) ^ 2 = 17 * (k + 2) * (B + 4) ^ 2 := by ring
    omega
  have h16 : Q ≤ 320 * (B + 4) ^ 2 := by dsimp only [Q]; nlinarith
  have hnbP : n + 1 ≤ P := by
    have hlt1 : n < 2 ^ n := Nat.lt_two_pow_self
    have hlt2 : B < 2 ^ B := Nat.lt_two_pow_self
    have hsucc : P = 2 * 2 ^ B := by rw [hP, Nat.pow_succ]; ring
    rw [hB] at hlt2 hsucc; omega
  have hk1 : 1 ≤ k + 2 := by omega
  have hk2 : k + 2 ≤ (k + 2) ^ 2 := Nat.le_self_pow (by decide) _
  have hk3 : (k + 2) ^ 2 ≤ (k + 2) ^ 3 := Nat.pow_le_pow_right hk1 (by decide)
  have hk13 : k + 2 ≤ (k + 2) ^ 3 := le_trans hk2 hk3
  have hb1 : B + 4 ≤ (B + 4) ^ 4 := Nat.le_self_pow (by decide) _
  have hb2 : (B + 4) ^ 2 ≤ (B + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb3 : (B + 4) ^ 3 ≤ (B + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hterm1 : (n + 1) * (P * Q) ≤ 320 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by
    have h1a : P * Q ≤ P * (320 * (B + 4) ^ 2) := Nat.mul_le_mul_left P h16
    have h1b := Nat.mul_le_mul (show n + 1 ≤ B + 4 by omega) h1a
    have h1c : (B + 4) * (P * (320 * (B + 4) ^ 2)) = 320 * P * (B + 4) ^ 3 := by ring
    have h1d : 320 * P * (B + 4) ^ 3 ≤ 320 * P * (B + 4) ^ 4 := Nat.mul_le_mul_left _ hb3
    have h1e : 320 * P * (B + 4) ^ 4 ≤ (k + 2) ^ 3 * (320 * P * (B + 4) ^ 4) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h1f : (k + 2) ^ 3 * (320 * P * (B + 4) ^ 4) = 320 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by ring
    calc (n + 1) * (P * Q) ≤ 320 * P * (B + 4) ^ 3 := by rw [← h1c]; exact h1b
      _ ≤ 320 * P * (B + 4) ^ 4 := h1d
      _ ≤ 320 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by rw [← h1f]; exact h1e
  have hSfs_le : (k + 1) * Sfs ≤ 1000 * (k + 2) ^ 2 * (B + 4) ^ 2 := by
    let X := (k + 2) * (B + 4)
    let Y := (k + 2) * (B + 4) ^ 2
    have h1 : M + 1 ≤ 5 * (B + 4) := by omega
    have h2 : 12 * (M + T) + 74 ≤ 120 * X := by
      have ha : 12 * M + 74 ≤ 90 * (B + 4) := by omega
      have hb : 90 * (B + 4) ≤ 90 * X := by
        have := Nat.mul_le_mul_right (B + 4) (show 90 ≤ 90 * (k + 2) by omega)
        simpa only [X, Nat.mul_assoc] using this
      have hc : 12 * T ≤ 24 * X := by
        have h12 := Nat.mul_le_mul_left 12 hT
        have heq : 12 * (2 * (k + 2) * (B + 4)) = 24 * X := by dsimp only [X]; ring
        omega
      omega
    have hm := Nat.mul_le_mul h1 h2
    have heq : 5 * (B + 4) * (120 * X) = 600 * Y := by dsimp only [X, Y]; ring
    have h600 : (M + 1) * (12 * (M + T) + 74) ≤ 600 * Y := by rw [← heq]; exact hm
    have hlin : 6 * T + M + 60 ≤ 200 * Y := by
      have ha : X ≤ Y := Nat.mul_le_mul_left (k + 2) (Nat.le_self_pow (by decide) _)
      have hb : 6 * T + M + 60 ≤ 30 * X := by
        have hc : M + 60 ≤ 18 * (B + 4) := by omega
        have hd : 18 * (B + 4) ≤ 18 * X := by
          have := Nat.mul_le_mul_right (B + 4) (show 18 ≤ 18 * (k + 2) by omega)
          simpa only [X, Nat.mul_assoc] using this
        have he : 6 * T ≤ 12 * X := by
          have h6 := Nat.mul_le_mul_left 6 hT
          have heq6 : 6 * (2 * (k + 2) * (B + 4)) = 12 * X := by dsimp only [X]; ring
          omega
        omega
      exact le_trans hb (le_trans (Nat.mul_le_mul_left 30 ha) (Nat.mul_le_mul_right Y (by decide)))
    have hS : Sfs ≤ 800 * Y := by
      rw [show Sfs = (M + 1) * (12 * (M + T) + 74) + (6 * T + M + 60) by dsimp only [Sfs]; ring]
      have hsum : 600 * Y + 200 * Y = 800 * Y := by ring
      exact hsum ▸ Nat.add_le_add h600 hlin
    have hm2 := Nat.mul_le_mul (show k + 1 ≤ k + 2 by omega) hS
    have heq2 : (k + 2) * (800 * Y) = 800 * (k + 2) ^ 2 * (B + 4) ^ 2 := by dsimp only [Y]; ring
    calc (k + 1) * Sfs ≤ 800 * (k + 2) ^ 2 * (B + 4) ^ 2 := by rw [← heq2]; exact hm2
      _ ≤ 1000 * (k + 2) ^ 2 * (B + 4) ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hP_sq : (B + 4) ^ 2 ≤ 16 * P := by
    have hB1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow n 2 (by decide)
    have haux : ∀ m, 1 ≤ m → (m + 4) ^ 2 ≤ 16 * 2 ^ (m + 1) := by
      intro m; induction m with
      | zero => intro h; omega
      | succ r ihr =>
          intro _
          cases r with
          | zero => decide
          | succ r' =>
              cases r' with
              | zero => decide
              | succ r'' =>
                  have hprev := ihr (by omega)
                  have hpow : 16 * 2 ^ (r'' + 2 + 1 + 1) = 2 * (16 * 2 ^ (r'' + 2 + 1)) := by
                    rw [Nat.pow_succ]; ring
                  nlinarith
    rw [hP]; exact haux B hB1
  have hSme_4 : Sme ≤ 6000 * (k + 2) ^ 2 * (B + 4) ^ 4 := by
    let Y := (k + 2) * (B + 4) ^ 2
    have h1 : 12 * (H + M) + 70 ≤ 300 * (k + 2) * (B + 4) ^ 2 := by
      have ha : 12 * M + 70 ≤ 66 * (B + 4) := by omega
      have hb : 66 * (B + 4) ≤ 66 * Y := by
        have h1a : B + 4 ≤ (B + 4) ^ 2 := Nat.le_self_pow (by decide) _
        have h1b : 66 ≤ 66 * (k + 2) := by omega
        simpa only [Y, Nat.mul_assoc] using Nat.mul_le_mul h1b h1a
      have hc : H ≤ 17 * Y := by
        have hEq : 17 * (k + 2) * (B + 4) ^ 2 = 17 * Y := by dsimp only [Y]; ring
        omega
      have hd : 300 * (k + 2) * (B + 4) ^ 2 = 300 * Y := by dsimp only [Y]; ring
      omega
    have hm := Nat.mul_le_mul hH_B h1
    have heq : 17 * (k + 2) * (B + 4) ^ 2 * (300 * (k + 2) * (B + 4) ^ 2) =
        5100 * (k + 2) ^ 2 * (B + 4) ^ 4 := by ring
    let Z := (k + 2) ^ 2 * (B + 4) ^ 4
    have h5100 : (H + 1) * (12 * (H + M) + 70) ≤ 5100 * Z := by
      have heqZ : 5100 * (k + 2) ^ 2 * (B + 4) ^ 4 = 5100 * Z := by dsimp only [Z]; ring
      rw [← heqZ, ← heq]; exact hm
    have hM4 : 18 * M + H + 128 ≤ 900 * Z := by
      have ha : 18 * M + 128 ≤ 104 * (B + 4) := by omega
      have hb : 104 * (B + 4) ≤ 104 * Z := by
        have h1a : 104 ≤ 104 * (k + 2) ^ 2 := Nat.le_mul_of_pos_right 104 (by positivity)
        simpa only [Z, Nat.mul_assoc] using Nat.mul_le_mul h1a hb1
      have hc : H ≤ 17 * Z := by
        have h1c := le_trans (Nat.le_succ H) (le_trans hH_B
          (Nat.mul_le_mul (Nat.mul_le_mul_left 17 hk2) hb2))
        simpa only [Z, Nat.mul_assoc] using h1c
      omega
    have hZeq : 6000 * (k + 2) ^ 2 * (B + 4) ^ 4 = 6000 * Z := by dsimp only [Z]; ring
    rw [hZeq, show Sme = (H + 1) * (12 * (H + M) + 70) + (18 * M + H + 128) by dsimp only [Sme]; ring]
    omega
  have hM_term : (n + 1) * ((M + 1) * Sme) ≤ 480000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by
    have h1 : (n + 1) * (M + 1) ≤ (B + 4) * (5 * (B + 4)) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B + 4) * (5 * (B + 4)) = 5 * (B + 4) ^ 2 := by ring
    have h3 : (n + 1) * (M + 1) ≤ 80 * P := by omega
    have h4 : (n + 1) * ((M + 1) * Sme) = ((n + 1) * (M + 1)) * Sme := by ring
    have hm := Nat.mul_le_mul h3 hSme_4
    have heq : 80 * P * (6000 * (k + 2) ^ 2 * (B + 4) ^ 4) =
        (k + 2) ^ 2 * (480000 * P * (B + 4) ^ 4) := by ring
    have heq2 : 480000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 =
        (k + 2) ^ 3 * (480000 * P * (B + 4) ^ 4) := by ring
    rw [h4, heq2]
    exact le_trans hm (by rw [heq]; exact Nat.mul_le_mul_right _ hk3)
  have hOther : (n + 1) * ((k + 1) * Sfs + 20 * M + 130 * B + 21 * H +
      110 * (n + 2) ^ 2 + 60 * n + 42 * k + 2360) ≤ 20000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by
    have hIn : (k + 1) * Sfs + 20 * M + 130 * B + 21 * H + 110 * (n + 2) ^ 2 +
        60 * n + 42 * k + 2360 ≤ 20000 * (k + 2) ^ 3 * (B + 4) ^ 4 := by
      let W := (k + 2) ^ 3 * (B + 4) ^ 4
      let Y := (k + 2) * (B + 4) ^ 2
      have h1 : (k + 1) * Sfs ≤ 1000 * W := by
        simpa only [W, Nat.mul_assoc] using
          le_trans hSfs_le (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hk3) hb2)
      have h2 : 21 * H ≤ 357 * W := by
        have ha : 21 * H ≤ 21 * (17 * (k + 2) * (B + 4) ^ 2) :=
          Nat.mul_le_mul_left 21 (le_trans (Nat.le_succ H) hH_B)
        have hb : 21 * (17 * (k + 2) * (B + 4) ^ 2) = 357 * (k + 2) * (B + 4) ^ 2 := by ring
        rw [hb] at ha
        simpa only [W, Nat.mul_assoc] using
          le_trans ha (Nat.mul_le_mul (Nat.mul_le_mul_left 357 hk13) hb2)
      have hsq : (n + 2) ^ 2 ≤ (B + 4) ^ 2 := Nat.pow_le_pow_left hnb 2
      have h3 : 20 * M + 130 * B + 110 * (n + 2) ^ 2 + 60 * n + 42 * k + 2360 ≤ 5000 * Y := by
        have ha : 20 * M + 130 * B + 60 * n + 2360 ≤ 900 * (B + 4) := by omega
        have hb : 900 * (B + 4) ≤ 900 * (B + 4) ^ 2 :=
          Nat.mul_le_mul_left 900 (Nat.le_self_pow (by decide) _)
        have hc : 110 * (n + 2) ^ 2 ≤ 110 * (B + 4) ^ 2 := Nat.mul_le_mul_left 110 hsq
        have hd : 42 * k ≤ 42 * Y := by
          have h1d := le_trans (by omega : 42 * k ≤ 42 * (k + 2))
            (Nat.le_mul_of_pos_right _ (by positivity : 0 < (B + 4) ^ 2))
          simpa only [Y, Nat.mul_assoc] using h1d
        have he : 1010 * (B + 4) ^ 2 ≤ 1010 * Y := by
          simpa only [Y, Nat.mul_assoc] using
            Nat.mul_le_mul_right ((B + 4) ^ 2) (show 1010 ≤ 1010 * (k + 2) by omega)
        omega
      have h4 : 5000 * Y ≤ 5000 * W := by
        simpa only [Y, W, Nat.mul_assoc] using
          Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hk13) hb2
      have hWeq : 20000 * (k + 2) ^ 3 * (B + 4) ^ 4 = 20000 * W := by dsimp only [W]; ring
      rw [hWeq]; omega
    have hm := Nat.mul_le_mul hnbP hIn
    have heq : P * (20000 * (k + 2) ^ 3 * (B + 4) ^ 4) =
        20000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by ring
    rw [← heq]; exact hm
  have htail : (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤
      600000 * (k + 2) ^ 3 * (n + 2) ^ 5 := by
    let Yn := (k + 2) * (n + 2) ^ 2
    have hH_Yn : H ≤ 16 * Yn := by simpa only [Yn, Nat.mul_assoc] using hH_n
    have hH1n : H + 1 ≤ 17 * (k + 2) * (n + 2) ^ 2 := by
      have h1 : 1 ≤ Yn := Nat.succ_le_of_lt (by positivity)
      have h2 : 17 * (k + 2) * (n + 2) ^ 2 = 17 * Yn := by dsimp only [Yn]; ring
      omega
    have hnsq_ge : 4 * n + 4 ≤ (n + 2) ^ 2 := by
      have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega
    have hsecn : 12 * (H + n) + 70 ≤ 300 * (k + 2) * (n + 2) ^ 2 := by
      have ha : 12 * n + 70 ≤ 50 * (n + 2) ^ 2 := by omega
      have hb : 50 * (n + 2) ^ 2 ≤ 50 * Yn := by
        have := Nat.mul_le_mul_right ((n + 2) ^ 2) (show 50 ≤ 50 * (k + 2) by omega)
        simpa only [Yn, Nat.mul_assoc] using this
      have hc : 300 * (k + 2) * (n + 2) ^ 2 = 300 * Yn := by dsimp only [Yn]; ring
      omega
    have hm := Nat.mul_le_mul hH1n hsecn
    have heq : 17 * (k + 2) * (n + 2) ^ 2 * (300 * (k + 2) * (n + 2) ^ 2) =
        5100 * (k + 2) ^ 2 * (n + 2) ^ 4 := by ring
    have h5100 : (H + 1) * (12 * (H + n) + 70) ≤ 5100 * (k + 2) ^ 2 * (n + 2) ^ 4 := by
      rw [← heq]; exact hm
    have hp4 : (n + 2) ^ 4 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp2 : (n + 2) ^ 2 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : (H + 1) * (12 * (H + n) + 70) ≤ 5100 * (k + 2) ^ 3 * (n + 2) ^ 5 :=
      le_trans h5100 (Nat.mul_le_mul (Nat.mul_le_mul_left 5100 hk3) hp4)
    have h2 : 12 * H + 12 * n + 300 ≤ 1000 * (k + 2) ^ 2 * (n + 2) ^ 2 := by
      let Zn := (k + 2) ^ 2 * (n + 2) ^ 2
      have ha : 12 * n + 300 ≤ 200 * (n + 2) ^ 2 := by omega
      have hb : 200 * (n + 2) ^ 2 ≤ 200 * Zn := by
        simpa only [Zn, Nat.mul_assoc] using
          Nat.mul_le_mul_right ((n + 2) ^ 2) (Nat.le_mul_of_pos_right 200 (by positivity : 0 < (k + 2) ^ 2))
      have hc : 12 * H ≤ 192 * Zn := by
        have hd : 12 * H ≤ 192 * (k + 2) * (n + 2) ^ 2 := by
          have := Nat.mul_le_mul_left 12 hH_n
          have heq12 : 12 * (16 * (k + 2) * (n + 2) ^ 2) = 192 * (k + 2) * (n + 2) ^ 2 := by ring
          omega
        simpa only [Zn, Nat.mul_assoc] using
          le_trans hd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 192 hk2))
      have hZneq : 1000 * (k + 2) ^ 2 * (n + 2) ^ 2 = 1000 * Zn := by dsimp only [Zn]; ring
      rw [hZneq]; omega
    have h3 : 12 * H + 12 * n + 300 ≤ 1000 * (k + 2) ^ 3 * (n + 2) ^ 5 :=
      le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hk3) hp2)
    have hsum : 5100 * (k + 2) ^ 3 * (n + 2) ^ 5 + 1000 * (k + 2) ^ 3 * (n + 2) ^ 5 ≤
        600000 * (k + 2) ^ 3 * (n + 2) ^ 5 := by
      have : 5100 * (k + 2) ^ 3 * (n + 2) ^ 5 + 1000 * (k + 2) ^ 3 * (n + 2) ^ 5 =
          6100 * ((k + 2) ^ 3 * (n + 2) ^ 5) := by ring
      have : 600000 * (k + 2) ^ 3 * (n + 2) ^ 5 = 600000 * ((k + 2) ^ 3 * (n + 2) ^ 5) := by ring
      omega
    omega
  have hsplit : (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H +
      30 * (2 * n + k + 2) + 800) + (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 =
      ((n + 1) * (P * Q) + (n + 1) * ((M + 1) * Sme) +
       (n + 1) * ((k + 1) * Sfs + 20 * M + 130 * B + 21 * H +
         110 * (n + 2) ^ 2 + 60 * n + 42 * k + 2360)) +
      ((H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300) := by
    dsimp only [Fst]; ring
  rw [hsplit]
  have hPsum : 320 * (k + 2) ^ 3 * P * (B + 4) ^ 4 + 480000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 +
      20000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 ≤ 600000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 := by
    have : 320 * (k + 2) ^ 3 * P * (B + 4) ^ 4 + 480000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 +
        20000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 =
        500320 * ((k + 2) ^ 3 * P * (B + 4) ^ 4) := by ring
    have : 600000 * (k + 2) ^ 3 * P * (B + 4) ^ 4 =
        600000 * ((k + 2) ^ 3 * P * (B + 4) ^ 4) := by ring
    omega
  exact Nat.add_le_add (le_trans (Nat.add_le_add (Nat.add_le_add hterm1 hM_term) hOther) hPsum)
    htail

/-- Target oracle language `langB_k k` belongs to `InEEXP = DTIME(2^{2^{O(n)}})`. -/
theorem langB_k_inEEXP (k : Nat) : InEEXP (langB_k k) := by
  rcases eexp_dom_of_pow2_pow2 (600000 * (k + 2) ^ 3) (600000 * (k + 2) ^ 3) with ⟨eb, heb⟩
  refine ⟨runHistProg (snBttKStepProg k), eb,
    runHistProg_oracleFree (snBttKStepProg_oracleFree k), fun x => ?_⟩
  let n := x.length
  let B := 2 ^ n
  let P := 2 ^ (B + 1)
  let H := (n + 1) * (4 * (2 * n + k + 2) + 8)
  let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
  let M := 2 * B + 2 * n + 4
  let T := 2 * n + k + 4
  let Sfs := (M + 1) * (12 * (M + T) + 74) + 6 * T + M + 60
  let Sme := (H + 1) * (12 * (H + M) + 70) + 18 * M + H + 128
  let Fst := P * Q + (k + 1) * Sfs + (M + 1) * Sme + 20 * M + 70 * B + H +
    80 * (n + 2) ^ 2 + 12 * k + 1500
  rcases evalProg_runHist (snBttKStepProg k) (snBttKStepFn k) x (2 * n + k + 2) Fst
    (fun e hle => by have := (snBttKStepFn_key_props k).2.1 e; omega)
    (snBttKStep_eval_aux k n B P H rfl rfl rfl) with ⟨s, _, hrun⟩
  have hdom := le_trans (langB_k_dom_aux k n B P H rfl rfl rfl) (heb n)
  exact ⟨[langB_k k x], s, evalProg_mono hdom hrun, by cases langB_k k x <;> rfl⟩

private def xorSlicesProg (pB : OracleProg) : Nat → OracleProg
  | 0 => .const []
  | m + 1 =>
      .letE (xorSlicesProg pB m)
        (.letE (.letE (.pairE (.var 1) (.const (List.replicate m true))) (clampVars 1 pB))
          (.ite (.var 1) (.ite (.var 0) (.const []) (.const [true]))
            (.ite (.var 0) (.const [true]) (.const []))))

private theorem xorSlicesProg_oracleFree {pB : OracleProg} (hof : OracleFree pB) :
    ∀ m, OracleFree (xorSlicesProg pB m)
  | 0 => trivial
  | m + 1 => by
      simp only [xorSlicesProg, OracleFree, xorSlicesProg_oracleFree hof m,
        clampVars_oracleFree _ _ hof, and_self]

/-- Source language `langA_k k` belongs to `InEEXP = DTIME(2^{2^{O(n)}})`. -/
theorem langA_k_inEEXP (k : Nat) : InEEXP (langA_k k) := by
  rcases langB_k_inEEXP k with ⟨pB, ebB, hofB, hdecB⟩
  let pA : OracleProg :=
    .letE (clampVars 1 baseDiagProg)
      (.letE (.letE (.var 1) (clampVars 1 (xorSlicesProg pB (k + 1))))
        (.ite (.var 1) (.ite (.var 0) (.const []) (.const [true]))
          (.ite (.var 0) (.const [true]) (.const []))))
  have hofA : OracleFree pA := by
    simp only [pA, OracleFree, clampVars_oracleFree _ _ baseDiagProg_oracleFree,
      clampVars_oracleFree _ _ (xorSlicesProg_oracleFree hofB (k + 1)), and_self]
  have hxs : ∀ (x : Word) (m : Nat), m ≤ k + 1 →
      let F1 := ebB.eval (2 * x.length + k + 4) + 2 * x.length + 2 * k + 24
      ∃ v s, evalProg (m * F1 + 2) (xorSlicesProg pB m) emptyOracle [x] = some (v, s) ∧
        wordToBool v = xorList ((List.range m).map (fun j => langB_k k (sliceQuery x j))) := by
    intro x m
    let F1 := ebB.eval (2 * x.length + k + 4) + 2 * x.length + 2 * k + 24
    change m ≤ k + 1 → ∃ v s, evalProg (m * F1 + 2) (xorSlicesProg pB m) emptyOracle [x] =
      some (v, s) ∧
      wordToBool v = xorList ((List.range m).map (fun j => langB_k k (sliceQuery x j)))
    induction m with
    | zero =>
        intro _
        simp only [Nat.zero_mul, Nat.zero_add]
        exact ⟨[], 1, evalProg_const_of (w := []) (f := 2) (by simp) emptyOracle [x], rfl⟩
    | succ r ih =>
        intro hr
        rcases ih (by omega) with ⟨v1, s1, he1, hv1⟩
        let e1 := v1 :: [x]
        have hx1 : evalProg 1 (.var 1) emptyOracle e1 = some (x, 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
        have hrep : evalProg (r + 2) (.const (List.replicate r true)) emptyOracle e1 =
            some (List.replicate r true, r + 1) := by
          simpa using evalProg_const_of (w := List.replicate r true) (f := r + 2) (by simp)
            emptyOracle e1
        have hsq := evalProg_binary_of (op := .pairW) (f := 2 * x.length + 2 * r + 10) hx1 hrep
          (by simp [binOpCost]; omega)
        rcases hdecB (sliceQuery x r) with ⟨v2, s2, he2, hv2⟩
        have hlen_sq : (sliceQuery x r).length ≤ 2 * x.length + k + 4 := by
          simp [sliceQuery, pairWord_length]; omega
        have he2' : evalProg (ebB.eval (2 * x.length + k + 4)) (clampVars 1 pB) emptyOracle
            (sliceQuery x r :: e1) = some (v2, s2) := by
          rw [evalProg_clamp1_cons]
          exact evalProg_mono (ebB.eval_mono hlen_sq) he2
        have hlet2 := evalProg_letE_of
          (f := ebB.eval (2 * x.length + k + 4) + 2 * x.length + 2 * k + 14)
          (by simpa [evalBinOp, sliceQuery] using hsq) he2' (by omega)
        let e2 := v2 :: e1
        have hv1_2 : evalProg 1 (.var 1) emptyOracle e2 = some (v1, 1) := by
          simpa [e2, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e2
        have hv2_2 : evalProg 1 (.var 0) emptyOracle e2 = some (v2, 1) := by
          simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
        have hxor : ∃ v3 s3, evalProg 6
            (.ite (.var 1) (.ite (.var 0) (.const []) (.const [true]))
              (.ite (.var 0) (.const [true]) (.const []))) emptyOracle e2 = some (v3, s3) ∧
            wordToBool v3 = xor (wordToBool v1) (wordToBool v2) := by
          cases hb1 : wordToBool v1 <;> cases hb2 : wordToBool v2
          · have hi2 := evalProg_ite_of (f := 4) (t := .const [true]) hv2_2
              (by simpa [hb2] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
              (by omega)
            have hi1 := evalProg_ite_of (f := 6) (t := .ite (.var 0) (.const []) (.const [true]))
              hv1_2 (by simpa [hb1] using hi2) (by omega)
            exact ⟨[], _, hi1, rfl⟩
          · have hi2 := evalProg_ite_of (f := 4) (f' := .const []) hv2_2
              (by simpa [hb2] using evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
              (by omega)
            have hi1 := evalProg_ite_of (f := 6) (t := .ite (.var 0) (.const []) (.const [true]))
              hv1_2 (by simpa [hb1] using hi2) (by omega)
            exact ⟨[true], _, hi1, rfl⟩
          · have hi2 := evalProg_ite_of (f := 4) (t := .const []) hv2_2
              (by simpa [hb2] using evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
              (by omega)
            have hi1 := evalProg_ite_of (f := 6) (f' := .ite (.var 0) (.const [true]) (.const []))
              hv1_2 (by simpa [hb1] using hi2) (by omega)
            exact ⟨[true], _, hi1, rfl⟩
          · have hi2 := evalProg_ite_of (f := 4) (f' := .const [true]) hv2_2
              (by simpa [hb2] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
              (by omega)
            have hi1 := evalProg_ite_of (f := 6) (f' := .ite (.var 0) (.const [true]) (.const []))
              hv1_2 (by simpa [hb1] using hi2) (by omega)
            exact ⟨[], _, hi1, rfl⟩
        rcases hxor with ⟨v3, _, hx3, hv3⟩
        have hlet_in := evalProg_letE_of (f := F1 - 1) hlet2 hx3 (by dsimp only [F1]; omega)
        have hres := evalProg_letE_of (f := (r + 1) * F1 + 2) he1 hlet_in (by
          have : (r + 1) * F1 = r * F1 + F1 := by rw [Nat.add_mul, Nat.one_mul]
          have : 2 ≤ F1 := by dsimp only [F1]; omega
          omega)
        refine ⟨v3, _, by simpa [xorSlicesProg] using hres, ?_⟩
        rw [hv3, hv1, hv2, List.range_succ, List.map_append, List.map_singleton, xorList_append]
        simp [xorList]
  let cA := 2 * ebB.c + ebB.c * (k + 4) + 4 * k + 12
  refine ⟨pA, ⟨cA⟩, hofA, fun x => ?_⟩
  let n := x.length
  let F1 := ebB.eval (2 * n + k + 4) + 2 * n + 2 * k + 24
  rcases evalProg_baseDiag x [] with ⟨sB, _, hBD⟩
  have hBD' : evalProg (4 * n + 30) (clampVars 1 baseDiagProg) emptyOracle [x] =
      some (if baseDiagVal x then [true] else [], sB) := by
    rw [evalProg_clamp1_cons]; exact hBD
  let vB : Word := if baseDiagVal x then [true] else []
  let e1 := vB :: [x]
  have hx1 : evalProg 1 (.var 1) emptyOracle e1 = some (x, 1) := by
    simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
  rcases hxs x (k + 1) (le_refl _) with ⟨vX, sX, hX, hvX⟩
  have hX' : evalProg ((k + 1) * F1 + 2) (clampVars 1 (xorSlicesProg pB (k + 1))) emptyOracle
      (x :: e1) = some (vX, sX) := by rw [evalProg_clamp1_cons]; exact hX
  have hletX := evalProg_letE_of (f := (k + 1) * F1 + 6) hx1 hX' (by omega)
  let e2 := vX :: e1
  have hv1_2 : evalProg 1 (.var 1) emptyOracle e2 = some (vB, 1) := by
    simpa [e2, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e2
  have hv2_2 : evalProg 1 (.var 0) emptyOracle e2 = some (vX, 1) := by
    simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
  have hvB_bool : wordToBool vB = baseDiagVal x := by
    dsimp only [vB]; cases baseDiagVal x <;> rfl
  have hxor : ∃ v3 s3, evalProg 6
      (.ite (.var 1) (.ite (.var 0) (.const []) (.const [true]))
        (.ite (.var 0) (.const [true]) (.const []))) emptyOracle e2 = some (v3, s3) ∧
      wordToBool v3 = xor (wordToBool vB) (wordToBool vX) := by
    cases hb1 : wordToBool vB <;> cases hb2 : wordToBool vX
    · have hi2 := evalProg_ite_of (f := 4) (t := .const [true]) hv2_2
        (by simpa [hb2] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
        (by omega)
      have hi1 := evalProg_ite_of (f := 6) (t := .ite (.var 0) (.const []) (.const [true]))
        hv1_2 (by simpa [hb1] using hi2) (by omega)
      exact ⟨[], _, hi1, rfl⟩
    · have hi2 := evalProg_ite_of (f := 4) (f' := .const []) hv2_2
        (by simpa [hb2] using evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
        (by omega)
      have hi1 := evalProg_ite_of (f := 6) (t := .ite (.var 0) (.const []) (.const [true]))
        hv1_2 (by simpa [hb1] using hi2) (by omega)
      exact ⟨[true], _, hi1, rfl⟩
    · have hi2 := evalProg_ite_of (f := 4) (t := .const []) hv2_2
        (by simpa [hb2] using evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
        (by omega)
      have hi1 := evalProg_ite_of (f := 6) (f' := .ite (.var 0) (.const [true]) (.const []))
        hv1_2 (by simpa [hb1] using hi2) (by omega)
      exact ⟨[true], _, hi1, rfl⟩
    · have hi2 := evalProg_ite_of (f := 4) (f' := .const [true]) hv2_2
        (by simpa [hb2] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
        (by omega)
      have hi1 := evalProg_ite_of (f := 6) (f' := .ite (.var 0) (.const [true]) (.const []))
        hv1_2 (by simpa [hb1] using hi2) (by omega)
      exact ⟨[], _, hi1, rfl⟩
  rcases hxor with ⟨v3, _, hx3, hv3⟩
  have hlet2 := evalProg_letE_of (f := (k + 1) * F1 + 16) hletX hx3 (by omega)
  have hres := evalProg_letE_of (f := (k + 1) * F1 + 4 * n + 50) hBD' hlet2 (by omega)
  have hdom : (k + 1) * F1 + 4 * n + 50 ≤ (⟨cA⟩ : EExpBound).eval n := by
    simp only [EExpBound.eval]
    have hpow_eb : 1 ≤ ebB.eval (2 * n + k + 4) := by
      simp only [EExpBound.eval]; exact Nat.one_le_pow _ _ (by decide)
    have hlin : ∀ t, t ≤ 2 ^ t := by
      intro t; induction t with
      | zero => simp
      | succ m ihm => rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by decide); omega
    have h1 : (k + 1) * F1 + 4 * n + 50 ≤
        (k + 3) * (2 * n + 2 * k + 80) * ebB.eval (2 * n + k + 4) := by
      have ha : F1 ≤ (2 * n + 2 * k + 25) * ebB.eval (2 * n + k + 4) := by
        have hb : 2 * n + 2 * k + 24 ≤ (2 * n + 2 * k + 24) * ebB.eval (2 * n + k + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hc : (2 * n + 2 * k + 25) * ebB.eval (2 * n + k + 4) =
            ebB.eval (2 * n + k + 4) + (2 * n + 2 * k + 24) * ebB.eval (2 * n + k + 4) := by ring
        dsimp only [F1]; omega
      have hd : (k + 1) * F1 ≤ (k + 1) * ((2 * n + 2 * k + 25) * ebB.eval (2 * n + k + 4)) :=
        Nat.mul_le_mul_left _ ha
      have he : 4 * n + 50 ≤ (4 * n + 50) * ebB.eval (2 * n + k + 4) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hf : (k + 1) * (2 * n + 2 * k + 25) + (4 * n + 50) ≤ (k + 3) * (2 * n + 2 * k + 80) := by
        nlinarith
      have hg := Nat.mul_le_mul_right (ebB.eval (2 * n + k + 4)) hf
      have hh : ((k + 1) * (2 * n + 2 * k + 25) + (4 * n + 50)) * ebB.eval (2 * n + k + 4) =
          (k + 1) * ((2 * n + 2 * k + 25) * ebB.eval (2 * n + k + 4)) +
          (4 * n + 50) * ebB.eval (2 * n + k + 4) := by ring
      omega
    have h2 : (k + 3) * (2 * n + 2 * k + 80) ≤ 2 ^ (k + 3 + (2 * n + 2 * k + 80)) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul (hlin _) (hlin _)
    have h3 : (k + 3) * (2 * n + 2 * k + 80) * ebB.eval (2 * n + k + 4) ≤
        2 ^ (k + 3 + (2 * n + 2 * k + 80) + 2 ^ (ebB.c * (2 * n + k + 4 + 1))) := by
      simp only [EExpBound.eval]; rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2
    refine le_trans (le_trans h1 h3) (Nat.pow_le_pow_right (by decide) ?_)
    have hcA_eq : cA * (n + 1) =
        2 * ebB.c * n + ebB.c * (k + 4) * n + 4 * k * n + 12 * n +
        2 * ebB.c + ebB.c * (k + 4) + 4 * k + 12 := by dsimp only [cA]; ring
    have hexp1 : ebB.c * (2 * n + k + 4 + 1) ≤ cA * (n + 1) - 1 := by
      have : ebB.c * (2 * n + k + 4 + 1) = 2 * ebB.c * n + ebB.c * (k + 4) + ebB.c := by ring
      rw [hcA_eq]; omega
    have h2e : 2 ^ (ebB.c * (2 * n + k + 4 + 1)) ≤ 2 ^ (cA * (n + 1) - 1) :=
      Nat.pow_le_pow_right (by decide) hexp1
    have hshift : ∀ t, t + 83 ≤ 2 ^ (t + 7) := by
      intro t; induction t with
      | zero => decide
      | succ m ihm =>
          have : m + 1 + 7 = (m + 7) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
    have hrest : k + 3 + (2 * n + 2 * k + 80) ≤ 2 ^ (cA * (n + 1) - 1) := by
      have ha := hshift (3 * k + 2 * n)
      have hb : 3 * k + 2 * n + 7 ≤ cA * (n + 1) - 1 := by
        rw [hcA_eq]; omega
      exact le_trans (by omega) (le_trans ha (Nat.pow_le_pow_right (by decide) hb))
    have hdbl : 2 ^ (cA * (n + 1) - 1) + 2 ^ (cA * (n + 1) - 1) = 2 ^ (cA * (n + 1)) := by
      have hpos : 1 ≤ cA * (n + 1) := by rw [hcA_eq]; omega
      conv_rhs => rw [show cA * (n + 1) = (cA * (n + 1) - 1) + 1 by omega, Nat.pow_succ]
      ring
    omega
  exact ⟨v3, _, evalProg_mono hdom hres, by rw [hv3, hvB_bool, hvX]; rfl⟩

private theorem pairWord_head_true {x y : Word} (hx : x ≠ []) :
    ∃ r, pairWord x y = true :: r := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs => exact ⟨List.replicate bs.length true ++ [false] ++ (b :: bs) ++ y, by
      simp [pairWord, unary, List.replicate_succ]⟩

/-- Both `langA_k k` and `langB_k k` are infinite and co-infinite. -/
theorem langAB_k_nontrivial (k : Nat) :
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langA_k k w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langA_k k w = false) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langB_k k w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langB_k k w = false) := by
  have hinj := (snBttKStepFn_key_props k).2.2
  have hsw_ne : ∀ e, stageWord e ≠ [] := by
    intro e h; have := congrArg List.length h; simp [stageWord] at this
    have := add_le_stageLen e; omega
  have hkey_head : ∀ e, ∃ r, (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
      (genHist (snBttKStepFn k) e)).1 = true :: r := by
    intro e
    simp only [snBttKStepFn]; split
    · exact pairWord_head_true (hsw_ne e)
    · exact pairWord_head_true (hsw_ne e)
  have hnonB : ∀ (b : Bool) (r : Word), langB_k k (false :: b :: r) = baseDiagVal (false :: b :: r) := by
    intro b r
    apply genLang_nonKey (snBttKStepFn k) hinj
    intro e heq; rcases hkey_head e with ⟨t, ht⟩; rw [ht] at heq; cases heq
  have hsq_false : ∀ (b : Bool) (r : Word) (j : Nat),
      langB_k k (sliceQuery (false :: b :: r) j) = false := by
    intro b r j
    have hno : ∀ e, sliceQuery (false :: b :: r) j ≠
        (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
          (genHist (snBttKStepFn k) e)).1 := by
      intro e heq
      have hfst : fstWord (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
          (genHist (snBttKStepFn k) e)).1 = stageWord e := by
        simp only [snBttKStepFn]; split <;> simp [sliceQuery]
      have h1 := congrArg fstWord heq; rw [hfst] at h1; simp only [sliceQuery, fstWord_pairWord] at h1
      have hpos : 0 < stageLen e := by have := add_le_stageLen e; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stageLen e ≠ 0)
      rw [stageWord, hm, List.replicate_succ] at h1; cases h1
    rw [langB_k, genLang_nonKey (snBttKStepFn k) hinj hno]
    rcases pairWord_head_true (x := false :: b :: r) (y := List.replicate j true) (by simp)
      with ⟨t, ht⟩
    simp [sliceQuery, ht, baseDiagVal]
  have hxor0 : ∀ (b : Bool) (r : Word) (m : Nat),
      xorList ((List.range m).map (fun j => langB_k k (sliceQuery (false :: b :: r) j))) = false := by
    intro b r m; induction m with
    | zero => rfl
    | succ t iht =>
        rw [List.range_succ, List.map_append, List.map_singleton, xorList_append, iht,
          hsq_false b r t]; rfl
  refine ⟨fun n => ⟨false :: false :: List.replicate n false, by simp; omega, ?_⟩,
    fun n => ⟨false :: true :: List.replicate n false, by simp; omega, ?_⟩,
    fun n => ⟨false :: false :: List.replicate n false, by simp; omega, ?_⟩,
    fun n => ⟨false :: true :: List.replicate n false, by simp; omega, ?_⟩⟩
  · simp [langA_k, hxor0, baseDiagVal]
  · simp [langA_k, hxor0, baseDiagVal]
  · rw [hnonB]; rfl
  · rw [hnonB]; rfl

private def sliceQueriesProgAux : Nat → Nat → OracleProg
  | _, 0 => .const []
  | j, r + 1 => .pairE (.pairE (.var 0) (.const (List.replicate j true)))
      (sliceQueriesProgAux (j + 1) r)

private theorem sliceQueriesProgAux_oracleFree : ∀ j r, OracleFree (sliceQueriesProgAux j r)
  | _, 0 => trivial
  | j, r + 1 => ⟨⟨trivial, trivial⟩, sliceQueriesProgAux_oracleFree (j + 1) r⟩

/-- Deterministic `(k + 1)`-truth-table reduction `langA_k k ≤_{(k+1)-tt}^p langB_k k`. -/
theorem langA_k_polyBtt_langB_k (k : Nat) : PolyBttRed (k + 1) (langA_k k) (langB_k k) := by
  let qFn : Word → Word := fun x => encodeWordList ((List.range (k + 1)).map (sliceQuery x))
  let ePred : Lang := fun z => xor (baseDiagVal (fstWord z)) (xorList (sndWord z))
  have hqFn : PolyFn qFn := by
    have haux : ∀ (j r : Nat) (x : Word),
        let F := (r + 1) * (r + 1) * (4 * x.length + 4 * (j + r) + 28)
        ∃ s, evalProg F (sliceQueriesProgAux j r) emptyOracle [x] =
          some (encodeWordList ((List.range r).map (fun i => sliceQuery x (j + i))), s) := by
      intro j r; induction r generalizing j with
      | zero =>
          intro x
          exact ⟨1, by
            simpa [sliceQueriesProgAux, encodeWordList] using
              evalProg_const_of (w := []) (f := 4 * x.length + 4 * j + 28) (by simp) emptyOracle [x]⟩
      | succ t ih =>
          intro x F
          have hx0 : evalProg 1 (.var 0) emptyOracle [x] = some (x, 1) := by
            simpa using evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x]
          have hrep := evalProg_const_of (w := List.replicate j true) (f := j + 2) (by simp)
            emptyOracle [x]
          have hsq := evalProg_binary_of (op := .pairW) (f := 2 * x.length + 2 * j + 10) hx0 hrep
            (by simp [binOpCost]; omega)
          rcases ih (j + 1) x with ⟨s2, he2⟩
          have htail_len : (encodeWordList ((List.range t).map
              (fun i => sliceQuery x (j + 1 + i)))).length ≤
              t * (2 * (2 * x.length + j + t + 2) + 1) := by
            have h1 := encodeWordList_length_le ((List.range t).map
              (fun i => sliceQuery x (j + 1 + i))) (2 * x.length + j + t + 2) (fun w hw => by
                rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
                have hi' := List.mem_range.mp hi
                simp [sliceQuery, pairWord_length]; omega)
            simpa only [List.length_map, List.length_range] using h1
          have heq_j : j + 1 + t = j + (t + 1) := by omega
          rw [heq_j] at he2
          have hpr := evalProg_binary_of (op := .pairW) (f := F) hsq he2 (by
            simp only [binOpCost, evalBinOp, pairWord_length, List.length_replicate]
            have h1 : (t + 1 + 1) * (t + 1 + 1) = (t + 1) * (t + 1) + (2 * t + 3) := by ring
            have h2 : (2 * t + 3) * (4 * x.length + 4 * (j + (t + 1)) + 28) ≥
                (2 * x.length + 2 * j + 10) + 2 * (2 * x.length + j + 2) +
                t * (2 * (2 * x.length + j + t + 2) + 1) + 4 := by nlinarith
            have h3 : (t + 1 + 1) * (t + 1 + 1) * (4 * x.length + 4 * (j + (t + 1)) + 28) =
                (t + 1) * (t + 1) * (4 * x.length + 4 * (j + (t + 1)) + 28) +
                (2 * t + 3) * (4 * x.length + 4 * (j + (t + 1)) + 28) := by rw [h1, Nat.add_mul]
            dsimp only [F]; rw [h3]; omega)
          have hlist : (List.range (t + 1)).map (fun i => sliceQuery x (j + i)) =
              sliceQuery x j :: (List.range t).map (fun i => sliceQuery x (j + 1 + i)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            apply List.map_congr_left; intro i _
            simp only [Function.comp_apply, sliceQuery]; congr 2; omega
          exact ⟨_, by
            rw [hlist, encodeWordList]
            simpa [sliceQueriesProgAux, OracleProg.pairE, evalBinOp, sliceQuery] using hpr⟩
    refine ⟨sliceQueriesProgAux 0 (k + 1),
      PolyBound.linear ((k + 2) * (k + 2) * (4 * (k + 1) + 28)),
      sliceQueriesProgAux_oracleFree 0 (k + 1), fun x => ?_⟩
    rcases haux 0 (k + 1) x with ⟨s, he⟩
    have hmono : (k + 1 + 1) * (k + 1 + 1) * (4 * x.length + 4 * (0 + (k + 1)) + 28) ≤
        (PolyBound.linear ((k + 2) * (k + 2) * (4 * (k + 1) + 28))).eval x.length := by
      simp only [PolyBound.eval_linear]
      have h12 : k + 1 + 1 = k + 2 := rfl
      rw [h12]
      have ha : 4 * x.length + 4 * (0 + (k + 1)) + 28 ≤ (4 * (k + 1) + 28) * (x.length + 1) := by
        nlinarith
      have hb := Nat.mul_le_mul_left ((k + 2) * (k + 2)) ha
      have hc : (k + 2) * (k + 2) * ((4 * (k + 1) + 28) * (x.length + 1)) =
          (k + 2) * (k + 2) * (4 * (k + 1) + 28) * (x.length + 1) := by ring
      omega
    exact ⟨s, by simpa [qFn] using evalProg_mono hmono he⟩
  have hePred : InP ePred := by
    let xorLoopStep : OracleProg :=
      .ite (.var 0) (.ite (.var 1) (.const []) (.const [true])) (.var 1)
    let pE : OracleProg :=
      .loopBits (.sndE (.var 0)) (.letE (.fstE (.var 0)) (clampVars 1 baseDiagProg)) xorLoopStep
    refine ⟨pE, PolyBound.linear 32,
      ⟨trivial, ⟨trivial, clampVars_oracleFree _ _ baseDiagProg_oracleFree⟩,
        ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩⟩,
      fun z => ?_⟩
    have hloop : ∀ (xs : Word) (acc : Bool),
        ∃ v s, evalLoop (xs.length * 10) xs (if acc then [true] else []) xorLoopStep
          emptyOracle [z] = some (v, s) ∧ wordToBool v = xor acc (xorList xs) := by
      intro xs; induction xs with
      | nil =>
          intro acc; exact ⟨if acc then [true] else [], 0, by simp [evalLoop],
            by cases acc <;> rfl⟩
      | cons b bs ih =>
          intro acc
          let e1 := [b] :: (if acc then [true] else []) :: [z]
          have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([b], 1) := by
            simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
          have hv1 : evalProg 1 (.var 1) emptyOracle e1 = some (if acc then [true] else [], 1) := by
            simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
          have hst : ∃ s1, evalProg 8 xorLoopStep emptyOracle e1 =
              some (if xor acc b then [true] else [], s1) := by
            cases b <;> cases acc
            · exact ⟨_, evalProg_ite_of (f := 8) (t := .ite (.var 1) (.const []) (.const [true]))
                hv0 (by simpa [wordToBool] using hv1) (by omega)⟩
            · exact ⟨_, evalProg_ite_of (f := 8) (t := .ite (.var 1) (.const []) (.const [true]))
                hv0 (by simpa [wordToBool] using hv1) (by omega)⟩
            · have hi2 := evalProg_ite_of (f := 5) (t := .const []) hv1
                (by simpa [wordToBool] using
                  evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1) (by omega)
              exact ⟨_, evalProg_ite_of (f := 8) (f' := .var 1) hv0
                (by simpa [wordToBool] using hi2) (by omega)⟩
            · have hi2 := evalProg_ite_of (f := 5) (f' := .const [true]) hv1
                (by simpa [wordToBool] using
                  evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1) (by omega)
              exact ⟨_, evalProg_ite_of (f := 8) (f' := .var 1) hv0
                (by simpa [wordToBool] using hi2) (by omega)⟩
          rcases hst with ⟨_, h1⟩
          rcases ih (xor acc b) with ⟨v2, _, h2, hv2⟩
          have hres := evalLoop_cons_of (f := (bs.length + 1) * 10) h1 h2 (add_step_le (by omega))
          refine ⟨v2, _, by simpa only [List.length_cons] using hres, ?_⟩
          rw [hv2]; simp only [xorList]; cases acc <;> cases b <;> cases xorList bs <;> rfl
    have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle [z] = some (sndWord z, 2) := by
      simpa [evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
    have hfst0 : evalProg 2 (.fstE (.var 0)) emptyOracle [z] = some (fstWord z, 2) := by
      simpa [evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
    rcases evalProg_baseDiag (fstWord z) [] with ⟨sB, _, hBD⟩
    have hBD' : evalProg (4 * (fstWord z).length + 30) (clampVars 1 baseDiagProg) emptyOracle
        (fstWord z :: [z]) = some (if baseDiagVal (fstWord z) then [true] else [], sB) := by
      rw [evalProg_clamp1_cons]; exact hBD
    have hinit := evalProg_letE_of (f := 4 * z.length + 36) hfst0 hBD'
      (by have := fstWord_length_le z; omega)
    rcases hloop (sndWord z) (baseDiagVal (fstWord z)) with ⟨v, s, hL, hv⟩
    have hres := evalProg_loopBits_of (f := (PolyBound.linear 32).eval z.length) hsnd0 hinit hL
      (by simp only [PolyBound.eval_linear]; have := sndWord_length_le z; omega)
    exact ⟨v, _, by simpa [pE] using hres, hv⟩
  refine ⟨qFn, ePred, hqFn, hePred, fun x => by simp [qFn], fun x => ?_⟩
  simp [qFn, ePred, langA_k]; rfl

/-- **Flagship Theorem 3B (Long 1982, Theorem 3.3 — sharpened to `EEXP`):**
For every `k ≥ 1`, there exist nontrivial infinite and co-infinite languages
`langA_k k, langB_k k ∈ InEEXP = DTIME(2^{2^{O(n)}})` such that
`langA_k k ≤_{(k+1)-tt}^p langB_k k` (hence `≤_{(k+1)-tt}^{SN}`, `≤_{tt}^{SN}`, and `≤_T^{SN}`),
while `¬ (langA_k k ≤_{k-tt}^{SN} langB_k k)`. -/
theorem long82_EEXP_sn_const_tt_strict_lt_sn_turing (k : Nat) (hk : 1 ≤ k) :
    InEEXP (langA_k k) ∧ InEEXP (langB_k k) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langA_k k w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langA_k k w = false) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langB_k k w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ langB_k k w = false) ∧
    PolyBttRed (k + 1) (langA_k k) (langB_k k) ∧
    SNBttRed (k + 1) (langA_k k) (langB_k k) ∧
    SNTruthTableRed (langA_k k) (langB_k k) ∧
    SNTuringRed (langA_k k) (langB_k k) ∧
    ¬ SNBttRed k (langA_k k) (langB_k k) := by
  have _ := hk
  have hpoly := langA_k_polyBtt_langB_k k
  have hsnb := polyBtt_imp_snBtt hpoly
  have hsntt := snBtt_imp_snTruthTable hsnb
  have hsnt := snTruthTable_imp_snTuring hsntt
  have hnt := langAB_k_nontrivial k
  refine ⟨langA_k_inEEXP k, langB_k_inEEXP k, hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2,
    hpoly, hsnb, hsntt, hsnt, ?_⟩
  rintro ⟨vp, qf, ep, pbW, hvp, hqf, hep, hqlen, htot, hcon⟩
  have hvp' : InP (fun z => vp z && decide ((sndWord z).length ≤ pbW.eval (fstWord z).length)) :=
    inP_and hvp (inP_snd_length_le_polyBound pbW)
  rcases hvp' with ⟨pV, pbV, hofV, hdecV⟩
  rcases hqf with ⟨pQ, pbQ, hofQ, hcompQ⟩
  rcases hep with ⟨pE, pbE, hofE, hdecE⟩
  let pbIn : PolyBound := (PolyBound.linear 2).add pbW
  let pbQout : PolyBound := pbIn.add (pbQ.comp pbIn)
  let pbEIn : PolyBound := ((PolyBound.linear 2).comp pbIn).add pbQout
  let pbAll : PolyBound :=
    ((pbW.add (pbV.comp pbIn)).add ((pbQ.comp pbIn).add (pbE.comp pbEIn))).add
      (PolyBound.linear (k + 4))
  rcases polyBound_eventually_le_pow2 pbAll with ⟨n0, hn0⟩
  rcases exists_index_triple (encodeProg pV) (encodeProg pQ) (encodeProg pE) (n0 + k) with
    ⟨e, he_ge, he1, he2, he3⟩
  let N := stageLen e
  let s := stageWord e
  have hN_ge : n0 ≤ N := le_trans (by omega : n0 ≤ n0 + k)
    (le_trans he_ge (by have := add_le_stageLen e; omega))
  have hN_pow : pbAll.eval N ≤ 2 ^ N := hn0 N hN_ge
  have hs_len : s.length = N := by simp [s, N, stageWord]
  have hpbW_le : pbW.eval N ≤ 2 ^ N := by
    have h1 := pbW.le_add (pbV.comp pbIn) N
    have h2 := (pbW.add (pbV.comp pbIn)).le_add ((pbQ.comp pbIn).add (pbE.comp pbEIn)) N
    have h3 := ((pbW.add (pbV.comp pbIn)).add ((pbQ.comp pbIn).add (pbE.comp pbEIn))).le_add
      (PolyBound.linear (k + 4)) N
    dsimp only [pbAll] at hN_pow; omega
  have hpbV_bound : (pbV.comp pbIn).eval N ≤ 2 ^ N := by
    have h1 := pbW.le_add (pbV.comp pbIn) N
    have h2 := (pbW.add (pbV.comp pbIn)).le_add ((pbQ.comp pbIn).add (pbE.comp pbEIn)) N
    have h3 := ((pbW.add (pbV.comp pbIn)).add ((pbQ.comp pbIn).add (pbE.comp pbEIn))).le_add
      (PolyBound.linear (k + 4)) N
    dsimp only [pbAll] at hN_pow; omega
  have hpbQ_bound : (pbQ.comp pbIn).eval N ≤ 2 ^ N := by
    have h1 := (pbQ.comp pbIn).le_add (pbE.comp pbEIn) N
    have h2 := (pbW.add (pbV.comp pbIn)).le_add ((pbQ.comp pbIn).add (pbE.comp pbEIn)) N
    have h3 := ((pbW.add (pbV.comp pbIn)).add ((pbQ.comp pbIn).add (pbE.comp pbEIn))).le_add
      (PolyBound.linear (k + 4)) N
    dsimp only [pbAll] at hN_pow; omega
  have hpbE_bound : (pbE.comp pbEIn).eval N ≤ 2 ^ N := by
    have h1 := (pbQ.comp pbIn).le_add (pbE.comp pbEIn) N
    have h2 := (pbW.add (pbV.comp pbIn)).le_add ((pbQ.comp pbIn).add (pbE.comp pbEIn)) N
    have h3 := ((pbW.add (pbV.comp pbIn)).add ((pbQ.comp pbIn).add (pbE.comp pbEIn))).le_add
      (PolyBound.linear (k + 4)) N
    dsimp only [pbAll] at hN_pow; omega
  have hdec_pV : decodeProg (bitsToNat (unzipBits (natToBits e)).1) = pV := by
    rw [he1, decodeProg_encodeProg]
  have hdec_pQ : decodeProg (bitsToNat (unzipBits (unzipBits (natToBits e)).2).1) = pQ := by
    rw [he2, decodeProg_encodeProg]
  have hdec_pE :
      decodeProg (bitsToNat (unzipBits (unzipBits (unzipBits (natToBits e)).2).2).1) = pE := by
    rw [he3, decodeProg_encodeProg]
  -- Totality yields `w0`, so `firstValidWit` returns `some wStar`
  rcases htot s with ⟨w0, hw0, hvp0⟩
  have hpw0_le : (pairWord s w0).length ≤ pbIn.eval N := by
    rw [pairWord_length, hs_len]
    have h1 := (PolyBound.linear 2).le_add pbW N
    simp only [PolyBound.eval_linear] at h1
    rw [hs_len] at hw0; dsimp only [pbIn]; omega
  rcases hdecV (pairWord s w0) with ⟨v0, s0, he0, hv0⟩
  have hv0_t : wordToBool v0 = true := by
    rw [hv0]; simp only [hvp0, Bool.true_and, fstWord_pairWord, sndWord_pairWord,
      decide_eq_true_eq]; exact hw0
  have hex_w : ∃ wStar, firstValidWit (unzipBits (natToBits e)).1 s (2 ^ N) = some wStar := by
    apply firstValidWit_complete _ _ _ (le_trans (by simpa [hs_len] using hw0) hpbW_le)
    refine ⟨v0, s0, ?_, hv0_t⟩
    rw [hdec_pV]
    exact evalProg_mono (le_trans (pbV.eval_mono hpw0_le)
      (le_trans (PolyBound.le_comp pbV pbIn N) hpbV_bound)) he0
  rcases hex_w with ⟨wStar, hfwStar⟩
  rcases firstValidWitAux_sound _ _ _ _ _ _ hfwStar with ⟨vS, sS, heS, hvS⟩
  rw [hdec_pV] at heS
  rcases hdecV (pairWord s wStar) with ⟨vS', sS', heS', hvS'⟩
  have hveq : vS = vS' := (evalProg_det heS heS').1
  subst hveq
  have hboth : vp (pairWord s wStar) = true ∧ wStar.length ≤ pbW.eval N := by
    simpa only [hvS', fstWord_pairWord, sndWord_pairWord, hs_len, Bool.and_eq_true,
      decide_eq_true_eq] using hvS
  have hpwS_le : (pairWord s wStar).length ≤ pbIn.eval N := by
    rw [pairWord_length, hs_len]
    have h1 := (PolyBound.linear 2).le_add pbW N
    simp only [PolyBound.eval_linear] at h1
    dsimp only [pbIn]; omega
  -- Query generation `pQ` on `pairWord s wStar`
  rcases hcompQ (pairWord s wStar) with ⟨sQ, heQ⟩
  have heQ' : evalProg (2 ^ N) (decodeProg (bitsToNat (unzipBits (unzipBits (natToBits e)).2).1))
      emptyOracle [pairWord s wStar] = some (qf (pairWord s wStar), sQ) := by
    rw [hdec_pQ]
    exact evalProg_mono (le_trans (pbQ.eval_mono hpwS_le)
      (le_trans (PolyBound.le_comp pbQ pbIn N) hpbQ_bound)) heQ
  let qsEnc := qf (pairWord s wStar)
  let qs := decodeWordList qsEnc
  have hqs_le_k : qs.length ≤ k := hqlen s wStar (by simpa [hs_len] using hboth.2) hboth.1
  let jStar := safeFreeSlice k s qs
  have hj_lt : jStar < k + 1 := safeFreeSlice_lt k s qs
  have hj_unq : sliceQuery s jStar ∉ qs := safeFreeSlice_unqueried k s qs hqs_le_k
  -- Every query `q ∈ qs` has length `< stageLen (e + 1)` and differs from `sliceQuery s jStar`
  have hq_len_lt : ∀ q ∈ qs, q.length < stageLen (e + 1) := by
    intro q hq
    have hlt1 : q.length < qsEnc.length := decodeWordList_mem_length_lt hq
    have h1 := evalProg_length_le heQ'
    have h2 := (evalProg_steps_le_fuel heQ').2
    simp only [maxEnv, Nat.max_zero, pairWord_length, hs_len] at h1
    have hst : stageLen (e + 1) = 4 * 2 ^ N := by simp only [stageLen, N]; rw [Nat.pow_add]; ring
    have hN2 : 2 ≤ N := by have := add_le_stageLen e; omega
    have h2N_ge : ∀ m, 2 ≤ m → 2 * m + 3 ≤ 2 * 2 ^ m := by
      intro m; induction m with
      | zero => intro h; omega
      | succ r ihr =>
          intro _; cases r with | zero => omega | succ r' =>
          cases r' with | zero => decide | succ r'' =>
          have hprev := ihr (by omega)
          have hpow : 2 * 2 ^ (r'' + 2 + 1) = 4 * 2 ^ (r'' + 2) := by rw [Nat.pow_succ]; ring
          omega
    have := h2N_ge N hN2
    dsimp only [qsEnc] at hlt1; omega
  -- History agreement on every `q ∈ qs`
  have hkp := snBttKStepFn_key_props k
  have hqs_agree : qs.map (evalHist (genHist (snBttKStepFn k) e)) = qs.map (langB_k k) := by
    apply List.map_congr_left
    intro q hq
    have hlt := hq_len_lt q hq
    have hagree := evalHist_genHist_eq_genLang (snBttKStepFn k) hkp.1 hkp.2.2 (m := e + 1) hlt
    have hkey_e : (snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)).1 = sliceQuery s jStar := by
      simp [snBttKStepFn, hfwStar, heQ', s, N, qsEnc, qs, jStar]
    have hne_q : sliceQuery s jStar ≠ q := fun heq => hj_unq (heq ▸ hq)
    have hbf : ((snBttKStepFn k (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist (snBttKStepFn k) e)).1 == q) = false := by
      rw [hkey_e]; exact Bool.eq_false_iff.mpr fun h => hne_q (beq_iff_eq.mp h)
    simp only [genHist, evalHist, lookupStageHist, hbf, Bool.false_eq_true, ↓reduceIte] at hagree
    simpa [langB_k, evalHist] using hagree
  -- Evaluator `pE` on `pairWord (pairWord s wStar) (qs.map evalHist)`
  let ans := qs.map (evalHist (genHist (snBttKStepFn k) e))
  have hans_le : ans.length ≤ pbQout.eval N := by
    have h1 := evalProg_length_le heQ
    have h2 := (evalProg_steps_le_fuel heQ).2
    have h3 : qsEnc.length ≤ pbIn.eval N + pbQ.eval (pairWord s wStar).length := by
      simp only [maxEnv, Nat.max_zero] at h1; dsimp only [qsEnc]; omega
    have h4 : pbQ.eval (pairWord s wStar).length ≤ (pbQ.comp pbIn).eval N :=
      le_trans (pbQ.eval_mono hpwS_le) (PolyBound.le_comp pbQ pbIn N)
    have h5 := pbIn.le_add (pbQ.comp pbIn) N
    have h6 : ans.length ≤ qsEnc.length := by
      simp only [ans, List.length_map]; exact decodeWordList_length_le qsEnc
    dsimp only [pbQout]; omega
  have hEIn_le : (pairWord (pairWord s wStar) ans).length ≤ pbEIn.eval N := by
    rw [pairWord_length]
    have h1 : 2 * (pairWord s wStar).length + 2 ≤ ((PolyBound.linear 2).comp pbIn).eval N := by
      have ha : 2 * (pairWord s wStar).length + 2 ≤ (PolyBound.linear 2).eval (pbIn.eval N) := by
        simp only [PolyBound.eval_linear]; omega
      exact le_trans ha (PolyBound.le_comp (PolyBound.linear 2) pbIn N)
    have h2 := ((PolyBound.linear 2).comp pbIn).le_add pbQout N
    dsimp only [pbEIn]; omega
  rcases hdecE (pairWord (pairWord s wStar) ans) with ⟨vE, sE, heE, hvE⟩
  have heE' : evalProg (2 ^ N)
      (decodeProg (bitsToNat (unzipBits (unzipBits (unzipBits (natToBits e)).2).2).1))
      emptyOracle [pairWord (pairWord s wStar) ans] = some (vE, sE) := by
    rw [hdec_pE]
    exact evalProg_mono (le_trans (pbE.eval_mono hEIn_le)
      (le_trans (PolyBound.le_comp pbE pbEIn N) hpbE_bound)) heE
  -- Stage `e` key value of `langB_k k` and `langA_k k`
  have hb_jstar : langB_k k (sliceQuery s jStar) = !ep (pairWord (pairWord s wStar) ans) := by
    have hk_eq := genLang_key_eq (snBttKStepFn k) hkp.1 hkp.2.2 e
    simpa [langB_k, snBttKStepFn, hfwStar, heQ', heE', hvE, s, N, qsEnc, qs, jStar, ans] using hk_eq
  have hb_other : ∀ j < k + 1, j ≠ jStar → langB_k k (sliceQuery s j) = false := by
    intro j hj hne
    have hno : ∀ e', sliceQuery s j ≠
        (snBttKStepFn k (natToBits e') (stageWord e') (2 ^ stageLen e')
          (genHist (snBttKStepFn k) e')).1 := by
      intro e' heq
      by_cases hee : e' = e
      · rcases hee with rfl
        have hke : (snBttKStepFn k (natToBits e') (stageWord e') (2 ^ stageLen e')
            (genHist (snBttKStepFn k) e')).1 = sliceQuery s jStar := by
          simp [snBttKStepFn, hfwStar, heQ', s, N, qsEnc, qs, jStar]
        rw [hke] at heq
        have h2 := congrArg (fun w => (sndWord w).length) heq
        simp [sliceQuery] at h2; exact hne h2
      · have hfst : fstWord (snBttKStepFn k (natToBits e') (stageWord e') (2 ^ stageLen e')
            (genHist (snBttKStepFn k) e')).1 = stageWord e' := by
          simp only [snBttKStepFn]; split <;> simp [sliceQuery]
        have h1 := congrArg fstWord heq
        rw [hfst] at h1; simp only [sliceQuery, fstWord_pairWord] at h1
        exact hee (stageWord_inj h1).symm
    rw [langB_k, genLang_nonKey (snBttKStepFn k) hkp.2.2 hno]
    have hs_ne : s ≠ [] := by
      intro h; have := congrArg List.length h; simp [s, stageWord] at this
      have := add_le_stageLen e; omega
    rcases pairWord_head_true (x := s) (y := List.replicate j true) hs_ne with ⟨t, ht⟩
    simp [sliceQuery, ht, baseDiagVal]
  have hbase_s : baseDiagVal s = false := by
    have hpos : 0 < stageLen e := by have := add_le_stageLen e; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stageLen e ≠ 0)
    simp only [s, stageWord, hm, List.replicate_succ, baseDiagVal]
  have ha_s : langA_k k s = !ep (pairWord (pairWord s wStar) ans) := by
    simp only [langA_k, hbase_s, Bool.false_xor]
    exact xorList_single_at (k + 1) jStar hj_lt _ _ hb_jstar hb_other
  have hcon_e := hcon s wStar (by simpa [hs_len] using hboth.2) hboth.1
  rw [← hqs_agree] at hcon_e
  rw [ha_s] at hcon_e
  change (!ep (pairWord (pairWord s wStar) ans)) = ep (pairWord (pairWord s wStar) ans) at hcon_e
  cases ep (pairWord (pairWord s wStar) ans) <;> simp at hcon_e

/-! ## Section 2: Five Live Public `PNP` Atlas Bridges & Grand Synthesis -/

/-- Every finite word-list DFA language `PNP.FiniteAutomata.decideWord ws` lies in `InP`. -/
theorem finite_list_decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  induction ws with
  | nil =>
      have h : PNP.FiniteAutomata.decideWord ([] : List Word) = fun _ => false := by
        funext w; exact Bool.eq_false_iff.mpr fun ht => by
          have := (PNP.FiniteAutomata.decideWord_iff ([] : List Word) w).mp ht; cases this
      rw [h]; exact inP_const false
  | cons w rest ih =>
      have heq_w : InP (fun x : Word => x == w) :=
        ⟨.eqWord (.var 0) (.const w), PolyBound.linear (w.length + 4), ⟨trivial, trivial⟩,
          fun x => ⟨[x == w], _, evalProg_binary_of (op := .eqWord)
            (f := (PolyBound.linear (w.length + 4)).eval x.length)
            (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x])
            (evalProg_const_of (w := w) (f := w.length + 2) (by omega) emptyOracle [x])
            (by simp [binOpCost, PolyBound.eval_linear]; omega),
            by cases h : (x == w) <;> simp [wordToBool, h]⟩⟩
      have hfun : PNP.FiniteAutomata.decideWord (w :: rest) =
          fun x => (x == w) || PNP.FiniteAutomata.decideWord rest x := by
        funext x; apply Bool.eq_iff_iff.mpr
        simp only [PNP.FiniteAutomata.decideWord_iff, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
      rw [hfun]; exact inP_or heq_w ih

/-- **Bridge 1 — Finite Automata & Strong Nondeterministic Ground Languages
(`PNP.FiniteAutomata`):** Every finite word-list language `decideWord ws` is regular, lies in
`InP ⊆ InNP ∩ InCoNP`, reduces to `emptyOracle` via `≤_T^{SN}`, and reduces via `≤_m^{SN}` to
every nontrivial language `B`; its compiled DFA accepts exactly `{w | w ∈ ws}`. -/
theorem long82_finite_automata_bridge :
    (∀ ws : List Word,
      Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord ws) ∧
      InNP (PNP.FiniteAutomata.decideWord ws) ∧
      InCoNP (PNP.FiniteAutomata.decideWord ws) ∧
      SNTuringRed (PNP.FiniteAutomata.decideWord ws) emptyOracle) ∧
    (∀ (ws : List Word) (B : Lang) (y1 y0 : Word),
      B y1 = true → B y0 = false →
      SNManyOneRed (PNP.FiniteAutomata.decideWord ws) B) ∧
    (∀ (ws : List Word) (w : Word),
      w ∈ (PNP.FiniteAutomata.compile ws).accepts ↔ w ∈ ws) := by
  refine ⟨fun ws => ?_, fun ws B y1 y0 hy1 hy0 => ?_, PNP.FiniteAutomata.compile_accepts⟩
  · have hP := finite_list_decideWord_inP ws
    have hNC := inP_subset_inNP_and_inCoNP hP
    exact ⟨PNP.FiniteAutomata.list_language_regular ws, hP, hNC.1, hNC.2,
      (snTuring_empty_iff_np_inter_conp _).mpr hNC⟩
  · have hNC := inP_subset_inNP_and_inCoNP (finite_list_decideWord_inP ws)
    exact snManyOneRed_of_np_inter_conp hNC.1 hNC.2 hy1 hy0

/-- **Bridge 2 — Concrete Gödel-Coded Universal `NP` Completeness & Computable Peano Proof
Checking (`PNP.ComputablePeanoProof`):** Pairs Long (1982)'s `≤_T^{SN} ↔ NP^B ∩ co-NP^B`
characterization and universal `NP`-complete language `univNP` over `OracleProg` with
primitive-recursive Peano proof verification (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`,
`checkProofBlueprint_eval_nat`). -/
theorem long82_peano_proof_bridge :
    (∀ A B, SNTuringRed A B ↔ InNPOracle B A ∧ InCoNPOracle B A) ∧
    InNP univNP ∧
    (∀ L, InNP L → PolyManyOneRed L univNP) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨long82_sn_turing_iff_np_inter_conp_oracle,
   univNP_inNP,
   fun _ hL => univNP_np_complete hL,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-- **Bridge 3 — Long (1982) High-1 Collapse Criteria & CKS Alternating Time/Space Hierarchy
(`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Schöning `H_1` / Long `≤_T^{SN}`-hardness collapse
(`long82_sn_complete_iff_high1`, `long82_collapse_equivalences`) with Chandra–Kozen–Stockmeyer
alternating time/space simulations (`aptime_pspace_simulations`, `sigma_in_dspace`,
`apspace_exptime_simulations`, and `alogspace_p_simulations`). -/
theorem long82_cks_alternation_bridge :
    (∀ A, ((∀ L, InNP L → SNTuringRed L A) ↔ SNTuringRed univNP A) ∧
      (SNTuringRed univNP A ↔ (∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L)) ∧
      ((∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L) ↔
        (∀ L, InSigma2 L → InNPOracle A L))) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
          true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q,
        Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨long82_sn_complete_iff_high1, hcks.2.1, hcks.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-- **Bridge 4 — Prefix-Search `≤_m^{SN}` Collapse vs. `TQBF` Local Downward Self-Reducibility
(`PNP.SelfReduciblePSPACE`):** Contrasts Long's deterministic prefix-search witness selector under
`P = NP` (`long82_p_eq_np_collapses_sn_manyOne`) and `SN` downward closures
(`long82_downward_closures`) with `TQBF` local downward self-reducibility
(`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`). -/
theorem long82_self_reducible_pspace_bridge :
    ((∀ L, InNP L → InP L) → ∀ A B, SNManyOneRed A B ↔ PolyManyOneRed A B) ∧
    ((∀ A B, SNTuringRed A B → InNP B → InCoNP B → InNP A ∧ InCoNP A) ∧
      (∀ A B, SNManyOneRed A B → InNP B → InNP A) ∧
      (∀ A B, SNManyOneRed A B → InCoNP B → InCoNP A)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨long82_p_eq_np_collapses_sn_manyOne,
   ⟨long82_downward_closures.1, long82_downward_closures.2.1, long82_downward_closures.2.2.1⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩

/-- **Bridge 5 — Long (1982) Grand Barrier & Constructive Separation Atlas Synthesis
(`PNP.GrandBarrierSynthesis`):** Unites all four flagship theorems of Long (1982)
(characterization + transitivity/lattice, collapse equivalences + `H_1`, unconditional `EEXP`
strict separations + deterministic `E` separation + exact `E` barrier, and sharpness + `decide`
witnesses) with choice-free active-variable SAT equivalence, Shannon's non-uniform circuit lower
bound, and the four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem long82_sn_reducibilities_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Flagship Theorem 1A + 1B (characterization, transitivity, inclusion lattice):
    ((∀ A B, SNTuringRed A B ↔ InNPOracle B A ∧ InCoNPOracle B A) ∧
      ((∀ A, SNManyOneRed A A) ∧
        (∀ A B C, SNManyOneRed A B → SNManyOneRed B C → SNManyOneRed A C)) ∧
      ((∀ A, SNTruthTableRed A A) ∧
        (∀ A B C, SNTruthTableRed A B → SNTruthTableRed B C → SNTruthTableRed A C)) ∧
      ((∀ A, SNTuringRed A A) ∧
        (∀ A B C, SNTuringRed A B → SNTuringRed B C → SNTuringRed A C))) ∧
    -- (2) Flagship Theorem 2 (collapse equivalences & `H_1` completeness):
    ((((∀ A B, SNTuringRed A B → InNP B → InNP A) ↔
        (∀ A B, PolyBttRed 1 A B → InNP B → InNP A)) ∧
      ((∀ A B, PolyBttRed 1 A B → InNP B → InNP A) ↔ (∀ L, InNP L ↔ InCoNP L))) ∧
      (((∀ A, SNTuringRed A emptyOracle ↔ InNP A) ↔ (∀ L, InNP L ↔ InCoNP L)) ∧
        ((∀ A B, SNTuringRed A B ↔ InNPOracle B A) ↔
          (∀ B L, InNPOracle B L ↔ InCoNPOracle B L))) ∧
      ((∀ L, InNP L → InP L) → (∀ A B, SNManyOneRed A B ↔ PolyManyOneRed A B)) ∧
      (∀ A, InNP A → InCoNP A → (∀ L, InNP L → SNTuringRed L A) →
        (∀ L, InNP L ↔ InCoNP L) ∧ (∀ L, InSigma2 L → InNP L))) ∧
    -- (3) Flagship Theorem 3A + 3B + `E` barrier & deterministic `E` separation:
    ((InEEXP bDiag ∧ PolyBttRed 1 (compLang bDiag) bDiag ∧
        ¬ SNManyOneRed (compLang bDiag) bDiag) ∧
      (∀ k, 1 ≤ k → InEEXP (langA_k k) ∧ InEEXP (langB_k k) ∧
        PolyBttRed (k + 1) (langA_k k) (langB_k k) ∧ ¬ SNBttRed k (langA_k k) (langB_k k)) ∧
      (InE bDetDiag ∧ PolyBttRed 1 (compLang bDetDiag) bDetDiag ∧
        ¬ PolyManyOneRed (compLang bDetDiag) bDetDiag) ∧
      ((∃ A B : Lang, InE A ∧ InE B ∧ (∃ y1, B y1 = true) ∧ (∃ y0, B y0 = false) ∧
        ¬ SNManyOneRed A B) ↔ ¬ (∀ L, InE L → InNP L ∧ InCoNP L))) ∧
    -- (4) Flagship Theorem 4 (sharpness theorems):
    (((∀ A B, InNPOracle B A → InNP B → InNP A) ↔ (∀ L, InNP L ↔ InCoNP L)) ∧
      (∀ A, WeakMVManyOneRed A (fun w => w == [true]))) ∧
    -- (5) Choice-free active-variable SAT equivalence, Shannon lower bound & four-barrier synthesis:
    (((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
            (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
          ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
          ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
          (∀ q : Word,
            PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
          (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
          (∃ p₁ p₂ : PNP.BinaryMachine.Program,
            (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
              PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
                PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
            (∀ (x : Word) (m T : Nat),
              PNP.SATCertificate.compileTableauWord p₁ x m T ≠
                PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
        ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
            PNP.NaturalProofsBarrier.PRFSecure F invDenom →
            ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
              ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
                PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
                PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
          (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize
              (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
            (∀ n : Nat, S n + 1 ≤ 2 ^ n →
              PNP.NaturalProofsBarrier.uniformHits
                (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
        ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
            20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
              (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
            200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
          (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
            ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
          PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
        ((∀ {B S D_bound T_fast : Nat → Nat},
            PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
              False) ∧
          (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
            PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
              (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
              (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
          (∀ n S : Nat, S + 1 ≤ 2 ^ n →
            PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
              (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
          (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
            PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])))) := by
  have h1 := long82_sn_transitivity_and_lattice
  have h3a := long82_EEXP_sn_manyOne_strict_lt_1tt
  have h3d := long82_E_det_manyOne_strict_lt_1tt
  refine ⟨⟨long82_sn_turing_iff_np_inter_conp_oracle, h1.1, h1.2.1, h1.2.2.1⟩,
    long82_collapse_equivalences,
    ⟨⟨h3a.1, h3a.2.2.2.1, h3a.2.2.2.2.2.2⟩,
      fun k hk =>
        let h3b := long82_EEXP_sn_const_tt_strict_lt_sn_turing k hk
        ⟨h3b.1, h3b.2.1, h3b.2.2.2.2.2.2.1, h3b.2.2.2.2.2.2.2.2.2.2⟩,
      ⟨h3d.1, h3d.2.2.2.1, h3d.2.2.2.2⟩,
      e_nontrivial_sn_sep_iff_e_not_subset_np_inter_conp⟩,
    ⟨np_oracle_transitivity_iff_np_eq_conp, inconsistent_mv_reducer_trivializes⟩,
    ⟨⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩⟩

end PNP.SNReducibilitiesLong82Atlas
