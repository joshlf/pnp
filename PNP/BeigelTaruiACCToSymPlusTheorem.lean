/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BeigelTaruiTodaModElimCore
import PNP.WilliamsACC0Bridge

/-!
# Beigel–Tarui (`1994`) `ACC⁰ ⊆ SYM⁺` and `SYM ∘ ACC⁰ ⊆ SYM⁺` Simulation Theorems

This module completes the formalization of Richard Beigel and Jun Tarui, *"On `ACC`"*,
*Computational Complexity* 4(4):350–366 (1994) (`doi:10.1007/bf01263423`; FOCS 1991, pp. 783–792),
by translating the derandomized `SymOverPoly` simulations of `PNP.BeigelTaruiTodaModElimCore`
into concrete `PNP.WilliamsACC0Bridge.SymPlusCircuit` circuits and bridging directly into
Williams's `SYM⁺` fast-zeta `SAT` / `NEXP` lower-bound framework:

1. **Exact `SymOverPoly n → SymPlusCircuit n` Translation (Section 1):**
   Constructs the exact MSB-first bijection `finsetToMask` / `maskToFinset` matching
   `WilliamsACC0Bridge.maskToWord`, `wordToMask`, `monomialMask`, and `popcount`, and compiles any
   `SymOverPoly n` with per-monomial bound `W_term` into a deterministic `SymPlusCircuit n`
   (`symOverPolyToSymPlus`) with exact evaluation agreement on all `n`-bit words and monomial count
   bounded by both `sumChoose n deg` and `(n + 1) ^ deg`.

2. **Main Theorem 1 (`ACC⁰[m] ⊆ SYM⁺`, Section 2):**
   - **General composite modulus (`beigelTarui_acc0_subset_symPlus`):** Every well-formed
     `ACC0Circuit m` (`m ≥ 2`, `n` inputs, `S` gates, depth `d`) compiles to a single
     `SymPlusCircuit n` with polylogarithmic bottom `AND` fan-in `≤ U ^ (2 ^ (L + 1) - 1)`
     (`L = 1 + (r + 1) * d`) and quasipolynomial monomial count and top fan-in.
   - **Sharp prime-power modulus (`beigelTarui_acc0_primePow_subset_symPlus`):** For `m = p ^ e`
     (`p` prime, `1 ≤ e`), every `ACC0Circuit (p ^ e)` compiles to a `SymPlusCircuit n` with
     **strictly linear-in-`d` degree exponent** `(2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d`
     and **linear-in-`n` per-monomial weight bound** `p ^ k ≤ p * max (6 * (n + 1)) 1`.

3. **Main Theorem 2 (`SYM ∘ ACC⁰[m] ⊆ SYM⁺` and `MAJ ∘ ACC⁰[m] ⊆ SYM⁺`, Section 3):**
   Concatenates `S₀` well-formed `ACC0Circuit m` subcircuits into one `MultiACC0Circuit m`
   (`concatACC0Circuits`) and proves `beigelTarui_sym_acc0_subset_symPlus` (with immediate
   majority corollary `beigelTarui_maj_acc0_subset_symPlus` and sharp prime-power variant
   `beigelTarui_sym_acc0_primePow_subset_symPlus`).

4. **Main Theorem 3 — Williams `fastZetaNat` Batch-`SAT` & `NEXP` Bridges (Section 4):**
   - Constructs `acc0PrefixOr` (`OR_{2^k}` of `2^k` prefix-fixed copies of `C : ACC0Circuit m`),
     compiles it via Beigel–Tarui Theorem 1 into a single `SymPlusCircuit (n - k)`, proves exact
     batch `SAT` evaluation via `WilliamsACC0Bridge.symPlus_single_eval_all_spec` + `fastZetaNat`
     (`acc0_fastZeta_sat_decider`), and invokes
     `EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`
     (`beigelTarui_acc0_williams_nexp_bridge`).
   - Directly instantiates `WilliamsACC0Bridge.AdmitsSymPlusBatchSAT` using the degree-`(2k - 1)`
     Beigel–Tarui polynomial (`beigelTarui_modPoly_to_admitsSymPlusBatchSAT`) and invokes
     `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`
     (`beigelTarui_modPoly_williams_nexp_lower_bound`).
-/

namespace PNP.BeigelTarui

open Finset
open PNP.ConstructiveKarpLipton (evalPure)
open PNP.AC0ParityLowerBound (sumChoose)
open PNP.WilliamsPolynomialMethod (monomialMask popcount maskToWord wordToMask maskToWord_length
  wordToMask_cons wordToMask_lt wordToMask_maskToWord maskToWord_wordToMask)
open PNP.WilliamsACC0Bridge
open PNP.EasyWitnessWilliamsBridge (WilliamsComplexitySystem SuccinctTableVerifier HasEasyWitnesses
  DefectCircuitSpec FasterThanBruteForceSAT IsCircuitSatisfiable isCircuitSatisfiable_iff_exists
  williams_nexp_ntime_hierarchy_bridge)

/-! ## Section 1: Exact MSB-First Bitmask Bijection & `SymOverPoly → SymPlusCircuit` -/

/-- Views a `Word` (`List Bool`) as a Boolean vector `Fin n → Bool` via `OracleCircuit.lookup`. -/
def wordToFinVec {n : ℕ} (w : Word) : Fin n → Bool :=
  fun i => OracleCircuit.lookup w i.val

/-- Round-trip identity: `List.ofFn (wordToFinVec w) = w` whenever `w.length = n`. -/
theorem listOfFn_wordToFinVec {n : ℕ} (w : Word) (hw : w.length = n) :
    List.ofFn (wordToFinVec (n := n) w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [List.getElem_ofFn, wordToFinVec, OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem h2, Option.getD_some]

/-- Encoding a subset `S : Finset (Fin n)` as its MSB-first `n`-bit integer mask matching
`WilliamsACC0Bridge.wordToMask` and `monomialMask`. -/
def finsetToMask (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  wordToMask (List.ofFn (fun i : Fin n => decide (i ∈ S)))

/-- Decoding an `n`-bit integer mask `s` back to its subset `Finset (Fin n)`. -/
def maskToFinset (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => OracleCircuit.lookup (maskToWord n s) i.val = true)

/-- Helper: `popcount w.length (wordToMask w) = w.count true` for every `Word` `w`. -/
theorem popcount_wordToMask : ∀ w : Word, popcount w.length (wordToMask w) = w.count true
  | [] => rfl
  | b :: ws => by
      have hlt : wordToMask ws < 2 ^ ws.length := wordToMask_lt ws
      simp only [List.length_cons, wordToMask_cons, popcount, List.count_cons]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            Nat.not_le.mpr hlt, Nat.mod_eq_of_lt hlt,
            show (false == true) = false from rfl]
          exact popcount_wordToMask ws
      | true =>
          have hge : 2 ^ ws.length ≤ 2 ^ ws.length + wordToMask ws := Nat.le_add_right _ _
          simp only [↓reduceIte, hge, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, beq_self_eq_true]
          rw [popcount_wordToMask ws, Nat.add_comm]

/-- Helper: counting `true` entries in `List.ofFn f` equals the cardinality of `{i | f i = true}`. -/
private theorem list_count_true_ofFn :
    ∀ {n : ℕ} (f : Fin n → Bool),
      (List.ofFn f).count true = (Finset.univ.filter (fun i : Fin n => f i = true)).card
  | 0, _ => rfl
  | n + 1, f => by
      rw [List.ofFn_succ, List.count_cons, list_count_true_ofFn (fun i : Fin n => f i.succ)]
      conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ]
      rw [Finset.card_filter]
      cases h0 : f 0 <;> simp [Nat.add_comm]

/-- Range bound: `finsetToMask n S < 2 ^ n`. -/
theorem finsetToMask_lt (n : ℕ) (S : Finset (Fin n)) : finsetToMask n S < 2 ^ n := by
  unfold finsetToMask
  have hlt := wordToMask_lt (List.ofFn (fun i : Fin n => decide (i ∈ S)))
  rwa [List.length_ofFn] at hlt

/-- Exact bit-count preservation: `popcount n (finsetToMask n S) = S.card`. -/
theorem popcount_finsetToMask (n : ℕ) (S : Finset (Fin n)) :
    popcount n (finsetToMask n S) = S.card := by
  unfold finsetToMask
  have h := popcount_wordToMask (List.ofFn (fun i : Fin n => decide (i ∈ S)))
  rw [List.length_ofFn, list_count_true_ofFn] at h
  rw [h]
  congr 1
  ext i
  simp

/-- Helper: `monomialMask` on `wordToMask u` and `wordToMask w` characterizes bit-implication. -/
theorem monomialMask_wordToMask :
    ∀ (u w : Word), u.length = w.length →
      (monomialMask u.length (wordToMask u) (wordToMask w) = true ↔
        ∀ i : Fin u.length, u[i.val] = true → OracleCircuit.lookup w i.val = true)
  | [], [], _ => by
      simp [monomialMask]
  | a :: us, b :: ws, hlen => by
      have hlen' : us.length = ws.length := Nat.succ.inj hlen
      have hu_lt : wordToMask us < 2 ^ us.length := wordToMask_lt us
      have hw_lt : wordToMask ws < 2 ^ us.length := hlen' ▸ wordToMask_lt ws
      have ih := monomialMask_wordToMask us ws hlen'
      simp only [List.length_cons, wordToMask_cons, monomialMask]
      have ha_cmp : decide (2 ^ us.length ≤ (if a = true then 2 ^ us.length else 0) + wordToMask us) = a := by
        cases a
        · simp [Nat.not_le.mpr hu_lt]
        · simp
      have ha_mod : ((if a = true then 2 ^ us.length else 0) + wordToMask us) % 2 ^ us.length = wordToMask us := by
        cases a
        · simp [Nat.mod_eq_of_lt hu_lt]
        · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
      have hb_cmp : decide (2 ^ us.length ≤ (if b = true then 2 ^ ws.length else 0) + wordToMask ws) = b := by
        rw [← hlen']
        cases b
        · simp [Nat.not_le.mpr hw_lt]
        · simp
      have hb_mod : ((if b = true then 2 ^ ws.length else 0) + wordToMask ws) % 2 ^ us.length = wordToMask ws := by
        rw [← hlen']
        cases b
        · simp [Nat.mod_eq_of_lt hw_lt]
        · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hw_lt]
      rw [ha_cmp, ha_mod, hb_cmp, hb_mod, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        cases i using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, List.getElem_cons_zero] at hi
            simp only [hi, Bool.not_true, Bool.false_or] at hhead
            simp [OracleCircuit.lookup, hhead]
        | succ j =>
            simp only [Fin.val_succ, List.getElem_cons_succ] at hi
            simpa [OracleCircuit.lookup] using htail j hi
      · intro hall
        refine ⟨?_, fun j hj => ?_⟩
        · cases ha : a
          · simp
          · have h0 := hall ⟨0, Nat.succ_pos _⟩ (by simp [ha])
            simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some] at h0
            simp [h0]
        · simpa [OracleCircuit.lookup] using hall j.succ (by simpa using hj)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Monomial-mask agreement: for `w.length = n`, `monomialMask n (finsetToMask n S) (wordToMask w)`
holds iff every coordinate `i ∈ S` is `true` in `wordToFinVec w`. -/
theorem monomialMask_finsetToMask {n : ℕ} (S : Finset (Fin n)) (w : Word) (hw : w.length = n) :
    monomialMask n (finsetToMask n S) (wordToMask w) = true ↔
      ∀ i ∈ S, wordToFinVec (n := n) w i = true := by
  let u : Word := List.ofFn (fun i : Fin n => decide (i ∈ S))
  have hu_len : u.length = n := List.length_ofFn
  have h := monomialMask_wordToMask u w (hu_len.trans hw.symm)
  have heq : monomialMask n (finsetToMask n S) (wordToMask w) =
      monomialMask u.length (wordToMask u) (wordToMask w) := by
    rw [hu_len]; rfl
  rw [heq, h]
  constructor
  · intro hall i hi
    have hgi : u[i.val]'(hu_len.symm ▸ i.isLt) = true := by
      simp [u, hi]
    exact hall ⟨i.val, hu_len.symm ▸ i.isLt⟩ hgi
  · intro hall i hi
    have hi' : i.val < n := hu_len ▸ i.isLt
    simp only [u, List.getElem_ofFn, decide_eq_true_eq] at hi
    exact hall ⟨i.val, hi'⟩ hi

/-- Left inverse: `maskToFinset n (finsetToMask n S) = S`. -/
theorem maskToFinset_finsetToMask (n : ℕ) (S : Finset (Fin n)) :
    maskToFinset n (finsetToMask n S) = S := by
  ext i
  unfold maskToFinset finsetToMask
  have hlen : (List.ofFn (fun j : Fin n => decide (j ∈ S))).length = n := List.length_ofFn
  have hmw : maskToWord n (wordToMask (List.ofFn (fun j : Fin n => decide (j ∈ S)))) =
      List.ofFn (fun j : Fin n => decide (j ∈ S)) := by
    have h := maskToWord_wordToMask (List.ofFn (fun j : Fin n => decide (j ∈ S)))
    rwa [List.length_ofFn] at h
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hmw, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt), Option.getD_some]
  simp

/-- Right inverse: `finsetToMask n (maskToFinset n s) = s` for every `s < 2 ^ n`. -/
theorem finsetToMask_maskToFinset {n s : ℕ} (hs : s < 2 ^ n) :
    finsetToMask n (maskToFinset n s) = s := by
  unfold finsetToMask maskToFinset
  let mw := maskToWord n s
  have hword : List.ofFn (fun i : Fin n => decide (i ∈ Finset.univ.filter
      (fun j : Fin n => OracleCircuit.lookup mw j.val = true))) = mw := by
    apply List.ext_getElem
    · simp [mw, maskToWord_length]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [OracleCircuit.lookup, List.getElem?_eq_getElem h2, Option.getD_some]
      cases mw[i] <;> simp
  rw [hword, wordToMask_maskToWord n s hs]

/-- Exact popcount characterization for `maskToFinset`: `popcount n s = (maskToFinset n s).card`
whenever `s < 2 ^ n`. -/
theorem popcount_eq_card_maskToFinset {n s : ℕ} (hs : s < 2 ^ n) :
    popcount n s = (maskToFinset n s).card := by
  rw [← popcount_finsetToMask n (maskToFinset n s), finsetToMask_maskToFinset hs]

/-- Helper: `evalTermSumMask` over a mapped list equals `natSumList`. -/
private theorem evalTermSumMask_map (n : ℕ) (masks : List ℕ) (w : ℕ → ℕ) (x : ℕ) :
    evalTermSumMask n (masks.map (fun s => ⟨w s, s⟩)) x =
      natSumList masks (fun s => if monomialMask n s x then w s else 0) := by
  induction masks with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, evalTermSumMask_cons, natSumList_cons, ih]

/-- Helper: `natSumList (List.range N) f = ∑ i : Fin N, f i.val`. -/
private theorem natSumList_range_eq_fin_sum :
    ∀ (N : ℕ) (f : ℕ → ℕ), natSumList (List.range N) f = ∑ i : Fin N, f i.val
  | 0, _ => by simp [natSumList]
  | N + 1, f => by
      rw [List.range_succ, natSumList_append, natSumList_range_eq_fin_sum N f,
        Fin.sum_univ_castSucc]
      simp [natSumList]

/-- Helper: `natSumList (l.filter p) f = natSumList l (fun s => if p s then f s else 0)`. -/
private theorem natSumList_filter (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    natSumList (l.filter p) f = natSumList l (fun s => if p s then f s else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, natSumList_cons]
      cases hp : p a
      · simp [ih]
      · simp [natSumList_cons, ih]

/-- Deterministic conversion of a `SymOverPoly n` (with per-monomial bound `W_term`) into a
`WilliamsACC0Bridge.SymPlusCircuit n`, listing every degree-`≤ P.deg` monomial mask in order. -/
def symOverPolyToSymPlus {n : ℕ} (P : SymOverPoly n) (W_term : ℕ)
    (hW : ∀ S : Finset (Fin n), (P.poly S).toNat ≤ W_term) : SymPlusCircuit n where
  symGate := P.symGate
  terms :=
    ((List.range (2 ^ n)).filter (fun s => decide (popcount n s ≤ P.deg))).map
      (fun s => ⟨(P.poly (maskToFinset n s)).toNat, s⟩)
  deg := P.deg
  weightBound := W_term
  terms_wf := by
    intro t ht
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
    obtain ⟨s, ⟨hs_lt, hs_deg⟩, rfl⟩ := ht
    exact ⟨hs_lt, hs_deg, hW (maskToFinset n s)⟩

/-- Exact polynomial-evaluation agreement between `symOverPolyToSymPlus` and `P.poly.eval`. -/
theorem symOverPolyToSymPlus_evalPolyMask {n : ℕ} (P : SymOverPoly n) (W_term : ℕ)
    (hW : ∀ S : Finset (Fin n), (P.poly S).toNat ≤ W_term) (w : Word) (hw : w.length = n) :
    (symOverPolyToSymPlus P W_term hW).evalPolyMask (wordToMask w) =
      (P.poly.eval (wordToFinVec (n := n) w)).toNat := by
  unfold SymPlusCircuit.evalPolyMask symOverPolyToSymPlus
  dsimp only
  rw [evalTermSumMask_map, natSumList_filter, natSumList_range_eq_fin_sum]
  let e : Finset (Fin n) ≃ Fin (2 ^ n) :=
    { toFun := fun S => ⟨finsetToMask n S, finsetToMask_lt n S⟩
      invFun := fun s => maskToFinset n s.val
      left_inv := fun S => maskToFinset_finsetToMask n S
      right_inv := fun s => Fin.ext (finsetToMask_maskToFinset s.isLt) }
  have hsum_eq :
      (∑ s : Fin (2 ^ n),
        if decide (popcount n s.val ≤ P.deg) = true then
          if monomialMask n s.val (wordToMask w) = true then
            (P.poly (maskToFinset n s.val)).toNat
          else 0
        else 0) =
      ∑ S : Finset (Fin n),
        if ∀ i ∈ S, wordToFinVec (n := n) w i = true then (P.poly S).toNat else 0 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (if decide (popcount n (finsetToMask n S) ≤ P.deg) = true then
      if monomialMask n (finsetToMask n S) (wordToMask w) = true then
        (P.poly (maskToFinset n (finsetToMask n S))).toNat
      else 0 else 0) = _
    rw [maskToFinset_finsetToMask n S, popcount_finsetToMask n S]
    by_cases hdeg : S.card ≤ P.deg
    · simp only [hdeg, decide_true, ↓reduceIte]
      have hiff := monomialMask_finsetToMask S w hw
      by_cases hall : ∀ i ∈ S, wordToFinVec (n := n) w i = true
      · simp only [hiff.mpr hall, eq_true hall, ↓reduceIte]
      · have hmf : monomialMask n (finsetToMask n S) (wordToMask w) = false := by
          cases hm : monomialMask n (finsetToMask n S) (wordToMask w)
          · rfl
          · exact absurd (hiff.mp hm) hall
        simp only [hmf, eq_false hall, Bool.false_eq_true, ↓reduceIte]
    · have hzero : P.poly S = 0 := by
        by_contra hne
        exact hdeg (P.poly_deg S hne)
      simp [hdeg, hzero]
  rw [hsum_eq]
  -- Compare with `P.poly.eval (wordToFinVec w)` cast to `ℤ`.
  have hint :
      P.poly.eval (wordToFinVec (n := n) w) =
      ((∑ S : Finset (Fin n),
        if ∀ i ∈ S, wordToFinVec (n := n) w i = true then (P.poly S).toNat else 0 : ℕ) : ℤ) := by
    unfold MLPoly.eval MLPoly.evalInt
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prod_boolVecToInt]
    have hnn := P.poly_nonneg S
    by_cases hall : ∀ i ∈ S, wordToFinVec (n := n) w i = true
    · simp only [eq_true hall, ↓reduceIte, mul_one]
      exact (Int.toNat_of_nonneg hnn).symm
    · simp only [eq_false hall, ↓reduceIte, mul_zero]
  rw [hint, Int.toNat_natCast]

/-- Exact Boolean word-evaluation agreement: `(symOverPolyToSymPlus P W_term hW).evalWord w =
P.eval (wordToFinVec w)` on every `n`-bit word `w`. -/
theorem symOverPolyToSymPlus_evalWord {n : ℕ} (P : SymOverPoly n) (W_term : ℕ)
    (hW : ∀ S : Finset (Fin n), (P.poly S).toNat ≤ W_term) (w : Word) (hw : w.length = n) :
    (symOverPolyToSymPlus P W_term hW).evalWord w = P.eval (wordToFinVec (n := n) w) := by
  unfold SymPlusCircuit.evalWord SymPlusCircuit.evalMask SymOverPoly.eval
  rw [symOverPolyToSymPlus_evalPolyMask P W_term hW w hw]
  rfl

/-- Exact Boolean mask-evaluation agreement for all `mask < 2 ^ n`. -/
theorem symOverPolyToSymPlus_evalMask {n : ℕ} (P : SymOverPoly n) (W_term : ℕ)
    (hW : ∀ S : Finset (Fin n), (P.poly S).toNat ≤ W_term) {mask : ℕ} (hm : mask < 2 ^ n) :
    (symOverPolyToSymPlus P W_term hW).evalMask mask =
      P.eval (wordToFinVec (n := n) (maskToWord n mask)) := by
  have heq := symOverPolyToSymPlus_evalWord P W_term hW (maskToWord n mask) (maskToWord_length n mask)
  unfold SymPlusCircuit.evalWord at heq
  rwa [wordToMask_maskToWord n mask hm] at heq

/-- Monomial-count and total unweighted top fan-in bounds for `symOverPolyToSymPlus`:
`terms.length ≤ sumChoose n P.deg`, `terms.length ≤ (n + 1) ^ P.deg`, `terms.length ≤ 2 ^ n`, and
`natSumList terms (fun t => t.weight) ≤ P.weightBound`. -/
theorem symOverPolyToSymPlus_size_bounds {n : ℕ} (P : SymOverPoly n) (W_term : ℕ)
    (hW : ∀ S : Finset (Fin n), (P.poly S).toNat ≤ W_term) :
    let SP := symOverPolyToSymPlus P W_term hW
    SP.terms.length ≤ sumChoose n P.deg ∧
    SP.terms.length ≤ (n + 1) ^ P.deg ∧
    SP.terms.length ≤ 2 ^ n ∧
    natSumList SP.terms (fun t => t.weight) ≤ P.weightBound := by
  dsimp only
  let masks := (List.range (2 ^ n)).filter (fun s => decide (popcount n s ≤ P.deg))
  have hlen_eq : (symOverPolyToSymPlus P W_term hW).terms.length = masks.length := by
    simp [symOverPolyToSymPlus, masks]
  have hnodup : masks.Nodup := List.nodup_range.filter _
  have hwf_masks : ∀ s ∈ masks, s < 2 ^ n ∧ popcount n s ≤ P.deg := by
    intro s hs
    simp only [masks, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
    exact hs
  have hbar := (symPlus_degree_monomial_barrier n).1 P.deg masks hnodup hwf_masks
  have hpow_bound : masks.length ≤ (n + 1) ^ P.deg := by
    have hcard_list : masks.length = masks.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    have hcard_le : masks.toFinset.card ≤
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ P.deg)).card := by
      refine Finset.card_le_card_of_injOn (maskToFinset n) ?_ ?_
      · intro s hs
        have hsm := hwf_masks s (List.mem_toFinset.mp (Finset.mem_coe.mp hs))
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, popcount_eq_card_maskToFinset hsm.1 ▸ hsm.2⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := (hwf_masks s₁ (List.mem_toFinset.mp (Finset.mem_coe.mp hs₁))).1
        have h2 := (hwf_masks s₂ (List.mem_toFinset.mp (Finset.mem_coe.mp hs₂))).1
        have := congrArg (finsetToMask n) heq
        rwa [finsetToMask_maskToFinset h1, finsetToMask_maskToFinset h2] at this
    rw [hcard_list]
    exact hcard_le.trans (card_subsets_le_deg n P.deg).1
  have hsum_le : natSumList (symOverPolyToSymPlus P W_term hW).terms (fun t => t.weight) ≤
      P.weightBound := by
    dsimp only [symOverPolyToSymPlus]
    rw [natSumList_map, natSumList_filter, natSumList_range_eq_fin_sum]
    let e : Finset (Fin n) ≃ Fin (2 ^ n) :=
      { toFun := fun S => ⟨finsetToMask n S, finsetToMask_lt n S⟩
        invFun := fun s => maskToFinset n s.val
        left_inv := fun S => maskToFinset_finsetToMask n S
        right_inv := fun s => Fin.ext (finsetToMask_maskToFinset s.isLt) }
    have hle_coeff :
        (∑ s : Fin (2 ^ n),
          if decide (popcount n s.val ≤ P.deg) = true then
            (P.poly (maskToFinset n s.val)).toNat
          else 0) ≤ P.poly.coeffSumNat := by
      rw [← Equiv.sum_comp e]
      unfold MLPoly.coeffSumNat
      refine Finset.sum_le_sum fun S _ => ?_
      change (if decide (popcount n (finsetToMask n S) ≤ P.deg) = true then
        (P.poly (maskToFinset n (finsetToMask n S))).toNat else 0) ≤ (P.poly S).toNat
      rw [maskToFinset_finsetToMask n S]
      split_ifs <;> omega
    exact hle_coeff.trans P.coeff_sum_le
  exact ⟨hlen_eq ▸ hbar.1, hlen_eq ▸ hpow_bound, hlen_eq ▸ hbar.2, hsum_le⟩

/-- Helper: every individual coefficient `(P.poly S).toNat` of `P : SymOverPoly n` is at most
`P.weightBound`. -/
theorem symOverPoly_coeff_le_weightBound {n : ℕ} (P : SymOverPoly n) (S : Finset (Fin n)) :
    (P.poly S).toNat ≤ P.weightBound := by
  have hsingle : (P.poly S).toNat ≤ P.poly.coeffSumNat :=
    Finset.single_le_sum (f := fun U : Finset (Fin n) => (P.poly U).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
  exact hsingle.trans P.coeff_sum_le

/-! ## Section 2: Main Theorem 1 — `ACC⁰[m] ⊆ SYM⁺` (General Composite & Sharp Prime-Power) -/

/-- Views a single-output `ACC0Circuit m` as a `1`-output `MultiACC0Circuit m`. -/
def acc0ToMulti {m : ℕ} (C : ACC0Circuit m) : MultiACC0Circuit m where
  varCount := C.varCount
  gates := C.gates
  outCount := 1
  outputs := fun _ => C.output

/-- Well-formedness preservation for `acc0ToMulti`. -/
theorem acc0ToMulti_wf {m : ℕ} {C : ACC0Circuit m} (hwf : C.WellFormed) :
    (acc0ToMulti C).WellFormed :=
  ⟨fun _ => hwf.1, hwf.2⟩

/-- Depth preservation for `acc0ToMulti`. -/
theorem acc0ToMulti_depth {m : ℕ} (C : ACC0Circuit m) :
    (acc0ToMulti C).depth = C.depth := rfl

/-- Exact evaluation agreement for `acc0ToMulti` on every `n`-bit word. -/
theorem acc0ToMulti_eval {m : ℕ} (C : ACC0Circuit m) (w : Word) (hw : w.length = C.varCount) :
    (acc0ToMulti C).evalOut (wordToFinVec (n := C.varCount) w) ⟨0, Nat.zero_lt_one⟩ = C.eval w := by
  unfold MultiACC0Circuit.evalOut MultiACC0Circuit.evalWire ACC0Circuit.eval acc0ToMulti
  dsimp only
  rw [listOfFn_wordToFinVec w hw]

/-- **Beigel–Tarui (`1994`) Main Theorem 1A (`ACC⁰[m] ⊆ SYM⁺` for Arbitrary Composite `m ≥ 2`):**
Every well-formed `ACC0Circuit m` (`m ≥ 2`, `n = C.varCount` inputs, `S = C.gates.length` gates,
depth `d = C.depth`) compiles to a deterministic `SymPlusCircuit n` `SP` computing `C.eval w`
identically on all `n`-bit words `w` (and `C.eval (maskToWord n mask)` on all `mask < 2 ^ n`),
with:
- polylogarithmic bottom `AND` fan-in `SP.deg ≤ U ^ (2 ^ (L + 1) - 1)` where
  `L = 1 + ((primePowerFactors m).length + 1) * d` and
  `U = max (max 1 (Nat.log 2 (max T 1) + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))`
  is `O_m(log(S + n))`;
- quasipolynomial monomial count `SP.terms.length ≤ (n + 1) ^ SP.deg` and `≤ sumChoose n SP.deg`;
- quasipolynomial per-monomial and total unweighted fan-in bound
  `natSumList SP.terms (fun t => t.weight) ≤ SP.weightBound` with
  `Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1)`. -/
theorem beigelTarui_acc0_subset_symPlus {m : ℕ} (hm : 2 ≤ m) (C : ACC0Circuit m)
    (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let M₀ := 2 * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
    let r := (primePowerFactors m).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S))
    let δ_max := max (max ℓ m) 1
    let B₀ := max T 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n + 1) ^ SP.deg ∧
      SP.terms.length ≤ sumChoose n SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      natSumList SP.terms (fun t => t.weight) ≤ SP.weightBound ∧
      (∀ w : Word, w.length = n → SP.evalWord w = C.eval w) ∧
      (∀ mask < 2 ^ n, SP.evalMask mask = C.eval (maskToWord n mask)) := by
  dsimp only
  let MC := acc0ToMulti C
  have hmc_wf : MC.WellFormed := acc0ToMulti_wf hwf
  obtain ⟨P, hdeg, hwb, heval⟩ :=
    multiACC0_to_symOverPoly hm MC hmc_wf (fun c => decide (c ≠ 0))
  let SP := symOverPolyToSymPlus P P.weightBound (symOverPoly_coeff_le_weightBound P)
  have hsize := symOverPolyToSymPlus_size_bounds P P.weightBound (symOverPoly_coeff_le_weightBound P)
  have hword : ∀ w : Word, w.length = C.varCount → SP.evalWord w = C.eval w := by
    intro w hw
    rw [symOverPolyToSymPlus_evalWord P P.weightBound _ w hw, heval]
    have hcard :
        (Finset.univ.filter (fun j : Fin MC.outCount =>
          MC.evalOut (wordToFinVec (n := MC.varCount) w) j = true)).card =
        if C.eval w = true then 1 else 0 := by
      rw [Finset.card_filter]
      change ∑ j : Fin 1,
        (if MC.evalOut (wordToFinVec (n := C.varCount) w) j = true then 1 else 0) = _
      rw [Fin.sum_univ_one]
      have hout := acc0ToMulti_eval C w hw
      exact congrArg (fun b => if b = true then 1 else 0) hout
    rw [hcard]
    cases C.eval w <;> decide
  have hmask : ∀ mask < 2 ^ C.varCount, SP.evalMask mask = C.eval (maskToWord C.varCount mask) := by
    intro mask hlt
    have hw := hword (maskToWord C.varCount mask) (maskToWord_length C.varCount mask)
    unfold SymPlusCircuit.evalWord at hw
    rwa [wordToMask_maskToWord C.varCount mask hlt] at hw
  refine ⟨SP, ?_, hsize.2.1, hsize.1, ?_, hsize.2.2.2, hword, hmask⟩
  · have h1 : MC.outCount = 1 := rfl
    have h2 : MC.depth = C.depth := rfl
    have h3 : MC.gates.length = C.gates.length := rfl
    have h4 : MC.varCount = C.varCount := rfl
    dsimp only [SP, symOverPolyToSymPlus]
    simpa only [h1, h2, h3, h4, mul_one] using hdeg
  · have h1 : MC.outCount = 1 := rfl
    have h2 : MC.depth = C.depth := rfl
    have h3 : MC.gates.length = C.gates.length := rfl
    have h4 : MC.varCount = C.varCount := rfl
    dsimp only [SP, symOverPolyToSymPlus]
    simpa only [h1, h2, h3, h4, mul_one] using hwb

/-- **Sharp Prime-Power Beigel–Tarui Theorem 1B (`ACC⁰[p^e] ⊆ SYM⁺`, Strictly Linear Depth
Exponent `d + 1` and Linear Per-Monomial Weight Bound):**
For a prime-power modulus `m = p ^ e` (`p` prime, `1 ≤ e`), every well-formed `ACC0Circuit (p ^ e)`
of depth `d`, `S` gates, and `n` inputs compiles to a `SymPlusCircuit n` computing `C.eval`
identically on all `n`-bit inputs, with:
- degree `SP.deg = (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d` (exponent strictly `d + 1`
  in `O_{p,e}(log(S + n))`!);
- polynomial (in fact linear-in-`n`) per-monomial weight bound
  `SP.weightBound = p ^ k ≤ p * max (6 * (n + 1)) 1`;
- monomial count `SP.terms.length ≤ (n + 1) ^ SP.deg` and `≤ sumChoose n SP.deg`. -/
theorem beigelTarui_acc0_primePow_subset_symPlus {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (C : ACC0Circuit (p ^ e)) (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let T := 6 * (n + 1)
    let ℓ := Nat.log p (4 * T * (S + 1)) + 1
    let k := ampExp p T
    let D_deg := (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d
    ∃ SP : SymPlusCircuit n,
      SP.deg = D_deg ∧
      SP.weightBound = p ^ k ∧
      p ^ k ≤ p * max T 1 ∧
      SP.terms.length ≤ (n + 1) ^ D_deg ∧
      SP.terms.length ≤ sumChoose n D_deg ∧
      (∀ w : Word, w.length = n → SP.evalWord w = C.eval w) ∧
      (∀ mask < 2 ^ n, SP.evalMask mask = C.eval (maskToWord n mask)) := by
  dsimp only
  let MC := acc0ToMulti C
  have hmc_wf : MC.WellFormed := acc0ToMulti_wf hwf
  obtain ⟨P, hdeg, _hwb, hcoeff_lt, hpk_le, heval⟩ :=
    multiACC0_primePow_to_symOverPoly hp he MC hmc_wf (fun c => decide (c ≠ 0))
  have hT_eq : 3 * ((MC.outCount + 1) * (MC.varCount + 1)) * MC.outCount = 6 * (C.varCount + 1) := by
    dsimp only [MC, acc0ToMulti]; ring
  have hT_eq2 : 3 * ((MC.outCount + 1) * (MC.varCount + 1)) = 6 * (C.varCount + 1) := by
    dsimp only [MC, acc0ToMulti]; ring
  let T := 6 * (C.varCount + 1)
  let k := ampExp p T
  have hcoeff_le : ∀ A : Finset (Fin C.varCount), (P.poly A).toNat ≤ p ^ k := fun A => by
    have hlt := hcoeff_lt A
    rw [hT_eq] at hlt
    exact Nat.le_of_lt hlt
  let SP := symOverPolyToSymPlus P (p ^ k) hcoeff_le
  have hsize := symOverPolyToSymPlus_size_bounds P (p ^ k) hcoeff_le
  have hdeg_eq : P.deg = (2 * k - 1) *
      (max (p ^ e - 1) ((Nat.log p (4 * T * (C.gates.length + 1)) + 1) * (p - 1))) ^ C.depth := by
    have hdep : MC.depth = C.depth := rfl
    have hgl : MC.gates.length = C.gates.length := rfl
    rw [hT_eq, hT_eq2, hdep, hgl] at hdeg
    exact hdeg
  have hpk_le' : p ^ k ≤ p * max T 1 := by
    simpa only [hT_eq, T, k] using hpk_le
  have hword : ∀ w : Word, w.length = C.varCount → SP.evalWord w = C.eval w := by
    intro w hw
    rw [symOverPolyToSymPlus_evalWord P (p ^ k) hcoeff_le w hw, heval]
    have hcard :
        (Finset.univ.filter (fun j : Fin MC.outCount =>
          MC.evalOut (wordToFinVec (n := MC.varCount) w) j = true)).card =
        if C.eval w = true then 1 else 0 := by
      rw [Finset.card_filter]
      change ∑ j : Fin 1,
        (if MC.evalOut (wordToFinVec (n := C.varCount) w) j = true then 1 else 0) = _
      rw [Fin.sum_univ_one]
      have hout := acc0ToMulti_eval C w hw
      exact congrArg (fun b => if b = true then 1 else 0) hout
    rw [hcard]
    cases C.eval w <;> decide
  have hmask : ∀ mask < 2 ^ C.varCount, SP.evalMask mask = C.eval (maskToWord C.varCount mask) := by
    intro mask hlt
    have hw := hword (maskToWord C.varCount mask) (maskToWord_length C.varCount mask)
    unfold SymPlusCircuit.evalWord at hw
    rwa [wordToMask_maskToWord C.varCount mask hlt] at hw
  refine ⟨SP, hdeg_eq, rfl, hpk_le', hdeg_eq ▸ hsize.2.1, hdeg_eq ▸ hsize.1, hword, hmask⟩

/-! ## Section 3: Main Theorem 2 — `SYM ∘ ACC⁰[m] ⊆ SYM⁺` and `MAJ ∘ ACC⁰[m] ⊆ SYM⁺` -/

/-- Shifts all predecessor gate wire references in an `ACC0GateOp` by `offset`, preserving input
variable indices and constants. -/
def shiftGateOp (offset : ℕ) : ACC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg (offset + s)
  | .andGate srcs => .andGate (srcs.map (offset + ·))
  | .orGate srcs => .orGate (srcs.map (offset + ·))
  | .modGate srcs => .modGate (srcs.map (offset + ·))

/-- Helper: validity of a shifted gate at position `offset + pos`. -/
private theorem shiftGateOp_valid (offset vc pos : ℕ) (g : ACC0GateOp)
    (hv : g.valid vc pos = true) :
    (shiftGateOp offset g).valid vc (offset + pos) = true := by
  cases g with
  | const _ => rfl
  | input _ => exact hv
  | neg s =>
      simp only [shiftGateOp, ACC0GateOp.valid, decide_eq_true_eq] at hv ⊢
      omega
  | andGate srcs | orGate srcs | modGate srcs =>
      simp only [shiftGateOp, ACC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq] at hv ⊢
      rintro _ ⟨s, hs, rfl⟩
      have := hv s hs
      omega

/-- Helper: looking up `pref.length + s` in `pref ++ acc` equals looking up `s` in `acc`. -/
private theorem lookup_append_add (pref acc : List Bool) (s : ℕ) :
    OracleCircuit.lookup (pref ++ acc) (pref.length + s) = OracleCircuit.lookup acc s := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right pref.length s),
    Nat.add_sub_cancel_left]

/-- Helper: `getD` at `pref.length + s` in `pref ++ ds` equals `ds.getD s 0`. -/
private theorem getD_append_add (pref ds : List ℕ) (s : ℕ) :
    (pref ++ ds).getD (pref.length + s) 0 = ds.getD s 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right pref.length s),
    Nat.add_sub_cancel_left]

/-- Helper: single-gate evaluation invariance under `shiftGateOp pref.length`. -/
private theorem shiftGateOp_eval (m : ℕ) (x : Word) (pref acc : List Bool) (g : ACC0GateOp) :
    (shiftGateOp pref.length g).eval m x (pref ++ acc) = g.eval m x acc := by
  cases g with
  | const _ | input _ => rfl
  | neg s => simp only [shiftGateOp, ACC0GateOp.eval, lookup_append_add]
  | andGate srcs =>
      simp only [shiftGateOp, ACC0GateOp.eval, List.all_map]
      congr 1
      funext s
      exact lookup_append_add pref acc s
  | orGate srcs =>
      simp only [shiftGateOp, ACC0GateOp.eval, List.any_map]
      congr 1
      funext s
      exact lookup_append_add pref acc s
  | modGate srcs =>
      simp only [shiftGateOp, ACC0GateOp.eval, List.filter_map, List.length_map]
      have hfn : (OracleCircuit.lookup (pref ++ acc) ∘ (pref.length + ·)) =
          OracleCircuit.lookup acc := funext (lookup_append_add pref acc)
      rw [hfn]

/-- Helper: evaluating shifted gates appended to a prefix `pref` produces
`pref ++ acc0EvalGates m x gs acc` identically. -/
private theorem acc0EvalGates_shift (m : ℕ) (x : Word) (pref : List Bool) :
    ∀ (gs : List ACC0GateOp) (acc : List Bool),
      acc0EvalGates m x (gs.map (shiftGateOp pref.length)) (pref ++ acc) =
        pref ++ acc0EvalGates m x gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      simp only [acc0EvalGates, List.map_cons, List.foldl_cons,
        shiftGateOp_eval m x pref acc g, List.append_assoc]
      exact acc0EvalGates_shift m x pref gs (acc ++ [g.eval m x acc])

/-- Helper: single-gate depth invariance under `shiftGateOp ds_pref.length`. -/
private theorem shiftGateOp_depth (ds_pref ds : List ℕ) (g : ACC0GateOp) :
    acc0GateDepth (ds_pref ++ ds) (shiftGateOp ds_pref.length g) = acc0GateDepth ds g := by
  cases g with
  | const _ | input _ => rfl
  | neg s => simp only [shiftGateOp, acc0GateDepth, getD_append_add]
  | andGate srcs | orGate srcs | modGate srcs =>
      simp only [shiftGateOp, acc0GateDepth, List.foldl_map, getD_append_add]

/-- Helper: depth-list computation under `shiftGateOp ds_pref.length`. -/
private theorem acc0Depths_shift (ds_pref : List ℕ) :
    ∀ (gs : List ACC0GateOp) (ds : List ℕ),
      (gs.map (shiftGateOp ds_pref.length)).foldl (fun d g => d ++ [acc0GateDepth d g])
          (ds_pref ++ ds) =
        ds_pref ++ gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds
  | [], _ => rfl
  | g :: gs, ds => by
      simp only [List.map_cons, List.foldl_cons, shiftGateOp_depth ds_pref ds g, List.append_assoc]
      exact acc0Depths_shift ds_pref gs (ds ++ [acc0GateDepth ds g])

/-- Cumulative gate-count offset of subcircuit `j` inside a list `Cs` of `ACC0Circuit m`s. -/
def concatOffset {m : ℕ} (Cs : List (ACC0Circuit m)) (j : ℕ) : ℕ :=
  natSumList (Cs.take j) (fun C => C.gates.length)

/-- Flattened gate list concatenating all shifted subcircuits in `Cs`. -/
def concatGates {m : ℕ} : List (ACC0Circuit m) → ℕ → List ACC0GateOp
  | [], _ => []
  | C :: Cs, off => C.gates.map (shiftGateOp off) ++ concatGates Cs (off + C.gates.length)

/-- Combines a list `Cs` of `n`-input `ACC0Circuit m` subcircuits into one `Cs.length`-output
`MultiACC0Circuit m` whose `j`-th output evaluates `Cs[j]` identically. -/
def concatACC0Circuits {m : ℕ} (n : ℕ) (Cs : List (ACC0Circuit m)) : MultiACC0Circuit m where
  varCount := n
  gates := concatGates Cs 0
  outCount := Cs.length
  outputs := fun j => concatOffset Cs j.val + (Cs[j.val]).output

/-- Exact gate-count formula for `concatGates`. -/
theorem concatGates_length {m : ℕ} :
    ∀ (Cs : List (ACC0Circuit m)) (off : ℕ),
      (concatGates Cs off).length = natSumList Cs (fun C => C.gates.length)
  | [], _ => rfl
  | C :: Cs, off => by
      simp only [concatGates, List.length_append, List.length_map, natSumList_cons,
        concatGates_length Cs]

/-- Helper: validity of all gates in `concatGates Cs off`. -/
private theorem concatGates_valid {m : ℕ} (n : ℕ) :
    ∀ (Cs : List (ACC0Circuit m)) (off : ℕ),
      (∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n) →
      ∀ (i : ℕ) (hi : i < (concatGates Cs off).length),
        ((concatGates Cs off).get ⟨i, hi⟩).valid n (off + i) = true
  | [], _, _, _, hi => by simp [concatGates] at hi
  | C :: Cs, off, hCs, i, hi => by
      have hC := hCs C List.mem_cons_self
      have hrest : ∀ D ∈ Cs, D.WellFormed ∧ D.varCount = n :=
        fun D hD => hCs D (List.mem_cons_of_mem C hD)
      have hmap_len : (C.gates.map (shiftGateOp off)).length = C.gates.length := by simp
      by_cases hlt : i < C.gates.length
      · have hget : (concatGates (C :: Cs) off).get ⟨i, hi⟩ = shiftGateOp off (C.gates[i]'hlt) := by
          simp only [concatGates, List.get_eq_getElem]
          rw [List.getElem_append_left (by omega), List.getElem_map]
        rw [hget]
        have hv := hC.1.2 ⟨i, hlt⟩
        rw [hC.2] at hv
        exact shiftGateOp_valid off n i _ hv
      · have hi2 : i - C.gates.length < (concatGates Cs (off + C.gates.length)).length := by
          simp only [concatGates, List.length_append, hmap_len] at hi
          omega
        have hget : (concatGates (C :: Cs) off).get ⟨i, hi⟩ =
            (concatGates Cs (off + C.gates.length)).get ⟨i - C.gates.length, hi2⟩ := by
          simp only [concatGates, List.get_eq_getElem]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget]
        have ih := concatGates_valid n Cs (off + C.gates.length) hrest (i - C.gates.length) hi2
        have hidx : off + C.gates.length + (i - C.gates.length) = off + i := by omega
        rwa [hidx] at ih

/-- Helper: `concatOffset Cs j + Cs[j].gates.length ≤ natSumList Cs (fun C => C.gates.length)`. -/
private theorem concatOffset_add_le {m : ℕ} :
    ∀ (Cs : List (ACC0Circuit m)) (j : ℕ) (hj : j < Cs.length),
      concatOffset Cs j + (Cs[j]'hj).gates.length ≤ natSumList Cs (fun C => C.gates.length)
  | [], _, hj => by simp at hj
  | C :: Cs, 0, _ => by
      simp only [concatOffset, List.take_zero, natSumList_nil, Nat.zero_add,
        List.getElem_cons_zero, natSumList_cons]
      omega
  | C :: Cs, j + 1, hj => by
      have hj' : j < Cs.length := Nat.lt_of_succ_lt_succ hj
      have ih := concatOffset_add_le Cs j hj'
      simp only [concatOffset, List.take_succ_cons, natSumList_cons, List.getElem_cons_succ] at ih ⊢
      omega

/-- Well-formedness of `concatACC0Circuits n Cs`. -/
theorem concatACC0Circuits_wf {m : ℕ} (n : ℕ) (Cs : List (ACC0Circuit m))
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n) :
    (concatACC0Circuits n Cs).WellFormed := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp only [concatACC0Circuits, concatGates_length]
    have hCj := (hCs (Cs[j.val]) (List.getElem_mem j.isLt)).1.1
    have hle := concatOffset_add_le Cs j.val j.isLt
    omega
  · simpa [concatACC0Circuits] using concatGates_valid n Cs 0 hCs i.val i.isLt

/-- Helper: evaluating `concatGates Cs prev.length` from prefix `prev` appends each subcircuit's
gate-evaluation trace in order. -/
private theorem acc0EvalGates_concatGates {m : ℕ} (x : Word) :
    ∀ (Cs : List (ACC0Circuit m)) (prev : List Bool),
      acc0EvalGates m x (concatGates Cs prev.length) prev =
        prev ++ (Cs.map (fun C => acc0EvalGates m x C.gates [])).flatten
  | [], prev => by simp [concatGates, acc0EvalGates]
  | C :: Cs, prev => by
      have hstep : acc0EvalGates m x (C.gates.map (shiftGateOp prev.length)) (prev ++ []) =
          prev ++ acc0EvalGates m x C.gates [] :=
        acc0EvalGates_shift m x prev C.gates []
      simp only [List.append_nil] at hstep
      have hlen : (prev ++ acc0EvalGates m x C.gates []).length = prev.length + C.gates.length := by
        simp only [List.length_append]
        have hlenC : (acc0EvalGates m x C.gates []).length = C.gates.length := by
          unfold acc0EvalGates
          have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
              (gs.foldl (fun a g => a ++ [g.eval m x a]) acc).length = acc.length + gs.length := by
            intro gs
            induction gs with
            | nil => intro acc; simp
            | cons g gs ih =>
                intro acc
                simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
                  List.length_nil]
                omega
          simpa using hgen C.gates []
        omega
      simp only [concatGates, List.map_cons, List.flatten_cons]
      have happ : acc0EvalGates m x (C.gates.map (shiftGateOp prev.length) ++
          concatGates Cs (prev.length + C.gates.length)) prev =
          acc0EvalGates m x (concatGates Cs (prev.length + C.gates.length))
            (acc0EvalGates m x (C.gates.map (shiftGateOp prev.length)) prev) := by
        unfold acc0EvalGates
        rw [List.foldl_append]
      rw [happ, hstep, ← hlen, acc0EvalGates_concatGates x Cs (prev ++ acc0EvalGates m x C.gates []),
        List.append_assoc]

/-- Helper: looking up `concatOffset Cs j + k` inside `(Cs.map (fun C => acc0EvalGates m x C.gates [])).flatten`
when `k < Cs[j].gates.length` returns `OracleCircuit.lookup (acc0EvalGates m x Cs[j].gates []) k`. -/
private theorem lookup_flatten_concat {m : ℕ} (x : Word) :
    ∀ (Cs : List (ACC0Circuit m)) (j : ℕ) (hj : j < Cs.length) (k : ℕ),
      k < (Cs[j]'hj).gates.length →
      OracleCircuit.lookup ((Cs.map (fun C => acc0EvalGates m x C.gates [])).flatten)
        (concatOffset Cs j + k) =
      OracleCircuit.lookup (acc0EvalGates m x (Cs[j]'hj).gates []) k
  | [], _, hj, _, _ => by simp at hj
  | C :: Cs, 0, _, k, hk => by
      have hlenC : (acc0EvalGates m x C.gates []).length = C.gates.length := by
        unfold acc0EvalGates
        have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
            (gs.foldl (fun a g => a ++ [g.eval m x a]) acc).length = acc.length + gs.length := by
          intro gs
          induction gs with
          | nil => intro acc; simp
          | cons g gs ih =>
              intro acc
              simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
                List.length_nil]
              omega
        simpa using hgen C.gates []
      simp only [List.getElem_cons_zero] at hk
      simp only [concatOffset, List.take_zero, natSumList_nil, Nat.zero_add,
        List.getElem_cons_zero, List.map_cons, List.flatten_cons, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by omega)]
  | C :: Cs, j + 1, hj, k, hk => by
      have hj' : j < Cs.length := Nat.lt_of_succ_lt_succ hj
      have hlenC : (acc0EvalGates m x C.gates []).length = C.gates.length := by
        unfold acc0EvalGates
        have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
            (gs.foldl (fun a g => a ++ [g.eval m x a]) acc).length = acc.length + gs.length := by
          intro gs
          induction gs with
          | nil => intro acc; simp
          | cons g gs ih =>
              intro acc
              simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
                List.length_nil]
              omega
        simpa using hgen C.gates []
      simp only [concatOffset, List.take_succ_cons, natSumList_cons, List.getElem_cons_succ,
        List.map_cons, List.flatten_cons, OracleCircuit.lookup]
      have hge : (acc0EvalGates m x C.gates []).length ≤
          C.gates.length + natSumList (Cs.take j) (fun C => C.gates.length) + k := by omega
      rw [List.getElem?_append_right hge]
      have hsub : C.gates.length + natSumList (Cs.take j) (fun C => C.gates.length) + k -
          (acc0EvalGates m x C.gates []).length = concatOffset Cs j + k := by
        dsimp only [concatOffset]; omega
      rw [hsub]
      exact lookup_flatten_concat x Cs j hj' k hk

/-- Exact output evaluation of `concatACC0Circuits n Cs`: wire `j` computes `Cs[j].eval w`. -/
theorem concatACC0Circuits_evalOut {m : ℕ} (n : ℕ) (Cs : List (ACC0Circuit m))
    (hCs : ∀ C ∈ Cs, C.WellFormed) (w : Word) (hw : w.length = n) (j : Fin Cs.length) :
    (concatACC0Circuits n Cs).evalOut (wordToFinVec (n := n) w) j = (Cs[j.val]).eval w := by
  unfold MultiACC0Circuit.evalOut MultiACC0Circuit.evalWire ACC0Circuit.eval concatACC0Circuits
  dsimp only
  rw [listOfFn_wordToFinVec w hw]
  have hev := acc0EvalGates_concatGates w Cs []
  simp only [List.length_nil, List.nil_append] at hev
  rw [hev]
  exact lookup_flatten_concat w Cs j.val j.isLt (Cs[j.val]).output
    (hCs (Cs[j.val]) (List.getElem_mem j.isLt)).1

/-- Helper: depth list of `concatGates Cs ds_pref.length` equals `ds_pref` followed by each
subcircuit's depth list. -/
private theorem acc0Depths_concatGates {m : ℕ} :
    ∀ (Cs : List (ACC0Circuit m)) (ds_pref : List ℕ),
      (concatGates Cs ds_pref.length).foldl (fun d g => d ++ [acc0GateDepth d g]) ds_pref =
        ds_pref ++ (Cs.map (fun C => acc0Depths C.gates)).flatten
  | [], ds_pref => by simp [concatGates]
  | C :: Cs, ds_pref => by
      have hstep := acc0Depths_shift ds_pref C.gates []
      simp only [List.append_nil] at hstep
      have hlen : (ds_pref ++ acc0Depths C.gates).length = ds_pref.length + C.gates.length := by
        simp only [List.length_append]
        have hlenC : (acc0Depths C.gates).length = C.gates.length := by
          unfold acc0Depths
          have hgen : ∀ (gs : List ACC0GateOp) (ds : List ℕ),
              (gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds).length = ds.length + gs.length := by
            intro gs
            induction gs with
            | nil => intro ds; simp
            | cons g gs ih =>
                intro ds
                simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
                  List.length_nil]
                omega
          simpa using hgen C.gates []
        omega
      simp only [concatGates, List.foldl_append, List.map_cons, List.flatten_cons]
      change (concatGates Cs (ds_pref.length + C.gates.length)).foldl _
        ((C.gates.map (shiftGateOp ds_pref.length)).foldl _ ds_pref) = _
      rw [hstep]
      change (concatGates Cs (ds_pref.length + C.gates.length)).foldl _
        (ds_pref ++ acc0Depths C.gates) = _
      rw [← hlen, acc0Depths_concatGates Cs (ds_pref ++ acc0Depths C.gates), List.append_assoc]

/-- Helper: `foldl max init l ≤ d` iff `init ≤ d` and every `a ∈ l` satisfies `a ≤ d`. -/
private theorem acc0_foldl_max_le_iff (l : List ℕ) (init d : ℕ) :
    l.foldl max init ≤ d ↔ init ≤ d ∧ ∀ a ∈ l, a ≤ d := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        exact ⟨hi, fun a ha => ha.elim (fun h => h ▸ hx) (hxs a)⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun a ha => hall a (Or.inr ha)⟩

/-- Depth bound for `concatACC0Circuits`: if every `C ∈ Cs` has `C.depth ≤ d`, then
`(concatACC0Circuits n Cs).depth ≤ d`. -/
theorem concatACC0Circuits_depth_le {m : ℕ} (n : ℕ) (Cs : List (ACC0Circuit m)) (d : ℕ)
    (hdepth : ∀ C ∈ Cs, C.depth ≤ d) :
    (concatACC0Circuits n Cs).depth ≤ d := by
  unfold MultiACC0Circuit.depth acc0Depths concatACC0Circuits
  dsimp only
  have heq := acc0Depths_concatGates Cs []
  simp only [List.length_nil, List.nil_append] at heq
  rw [heq, acc0_foldl_max_le_iff]
  refine ⟨Nat.zero_le d, fun a ha => ?_⟩
  simp only [List.mem_flatten, List.mem_map] at ha
  obtain ⟨ds, ⟨C, hC_mem, rfl⟩, ha_mem⟩ := ha
  have hCd := hdepth C hC_mem
  unfold ACC0Circuit.depth at hCd
  exact ((acc0_foldl_max_le_iff (acc0Depths C.gates) 0 d).mp hCd).2 a ha_mem

/-- Helper: counting `true` outputs via `List.countP` matches `Finset.card` over `Fin Cs.length`. -/
private theorem list_countP_eq_finset_card {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter (fun j : Fin l.length => p l[j.val] = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      let at_list : List α := a :: t
      have hcard :
          (Finset.univ.filter (fun j : Fin (t.length + 1) => p at_list[j.val] = true)).card =
          (if p a = true then 1 else 0) +
          (Finset.univ.filter (fun j : Fin t.length => p t[j.val] = true)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ]
        simp only [at_list, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.card_filter]
        rfl
      change t.countP p + (if p a = true then 1 else 0) =
        (Finset.univ.filter (fun j : Fin (t.length + 1) => p at_list[j.val] = true)).card
      rw [hcard, ih, Nat.add_comm]

/-- **Beigel–Tarui (`1994`) Main Theorem 2A (`SYM ∘ ACC⁰[m] ⊆ SYM⁺`):**
For every modulus `m ≥ 2`, symmetric top gate `G : ℕ → Bool`, and list `Cs : List (ACC0Circuit m)`
of `S₀ = Cs.length` well-formed `ACC0Circuit m` subcircuits on `n` inputs with depth `≤ d` and
total gate count `S_tot = natSumList Cs (fun C => C.gates.length)`, there exists ONE deterministic
`SymPlusCircuit n` `SP` such that:
1. For every `n`-bit word `w`, `SP.evalWord w = G (Cs.countP (fun C => C.eval w))` (and likewise
   on every `mask < 2 ^ n`);
2. `SP.deg ≤ U ^ (2 ^ (L + 1) - 1)`, `SP.terms.length ≤ (n + 1) ^ SP.deg`,
   `SP.terms.length ≤ sumChoose n SP.deg`, `Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1)`,
   and `natSumList SP.terms (fun t => t.weight) ≤ SP.weightBound`,
where `L = 1 + ((primePowerFactors m).length + 1) * d` and `U` is polylogarithmic in `S_tot + S₀ + n`. -/
theorem beigelTarui_sym_acc0_subset_symPlus {m : ℕ} (hm : 2 ≤ m) (n d : ℕ)
    (G : ℕ → Bool) (Cs : List (ACC0Circuit m))
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) :
    let S₀ := Cs.length
    let S_tot := natSumList Cs (fun C => C.gates.length)
    let M₀ := (S₀ + 1) * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S_tot + 1)) + 1
    let r := (primePowerFactors m).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S_tot))
    let δ_max := max (max ℓ m) 1
    let B₀ := max (T * S₀) 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n + 1) ^ SP.deg ∧
      SP.terms.length ≤ sumChoose n SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      natSumList SP.terms (fun t => t.weight) ≤ SP.weightBound ∧
      (∀ w : Word, w.length = n → SP.evalWord w = G (Cs.countP (fun C => C.eval w))) ∧
      (∀ mask < 2 ^ n, SP.evalMask mask = G (Cs.countP (fun C => C.eval (maskToWord n mask)))) := by
  dsimp only
  let MC := concatACC0Circuits n Cs
  have hmc_wf : MC.WellFormed :=
    concatACC0Circuits_wf n Cs fun C hC => ⟨(hCs C hC).1, (hCs C hC).2.1⟩
  have hmc_dep : MC.depth ≤ d :=
    concatACC0Circuits_depth_le n Cs d fun C hC => (hCs C hC).2.2
  have hmc_len : MC.gates.length = natSumList Cs (fun C => C.gates.length) :=
    concatGates_length Cs 0
  obtain ⟨P, hdeg, hwb, heval⟩ := multiACC0_to_symOverPoly hm MC hmc_wf G
  let SP := symOverPolyToSymPlus P P.weightBound (symOverPoly_coeff_le_weightBound P)
  have hsize := symOverPolyToSymPlus_size_bounds P P.weightBound (symOverPoly_coeff_le_weightBound P)
  let S₀ := Cs.length
  let S_tot := natSumList Cs (fun C => C.gates.length)
  let M₀ := (S₀ + 1) * (n + 1)
  let T := 3 * M₀
  let ℓ := Nat.log 2 (4 * T * (S_tot + 1)) + 1
  let r := (primePowerFactors m).length
  let W_max := max n (T * ((r + 1) * S_tot))
  let δ_max := max (max ℓ m) 1
  let B₀ := max (T * S₀) 1
  let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
  have hU_pos : 1 ≤ U := (le_max_left 1 _).trans (le_max_left _ _)
  have hL_le : 1 + (r + 1) * MC.depth ≤ 1 + (r + 1) * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_left (r + 1) hmc_dep) 1
  have hexp_le : 2 ^ (1 + (r + 1) * MC.depth + 1) - 1 ≤ 2 ^ (1 + (r + 1) * d + 1) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hL_le 1)) 1
  have hpow_mono : U ^ (2 ^ (1 + (r + 1) * MC.depth + 1) - 1) ≤
      U ^ (2 ^ (1 + (r + 1) * d + 1) - 1) :=
    Nat.pow_le_pow_right hU_pos hexp_le
  have hdeg' : SP.deg ≤ U ^ (2 ^ (1 + (r + 1) * d + 1) - 1) := by
    have hd : SP.deg ≤ U ^ (2 ^ (1 + (r + 1) * MC.depth + 1) - 1) := by
      dsimp only [SP, symOverPolyToSymPlus]
      rw [hmc_len] at hdeg
      exact hdeg
    exact hd.trans hpow_mono
  have hwb' : Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (1 + (r + 1) * d + 1) - 1) := by
    have hw : Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (1 + (r + 1) * MC.depth + 1) - 1) := by
      dsimp only [SP, symOverPolyToSymPlus]
      rw [hmc_len] at hwb
      exact hwb
    exact hw.trans hpow_mono
  have hword : ∀ w : Word, w.length = n → SP.evalWord w = G (Cs.countP (fun C => C.eval w)) := by
    intro w hw
    rw [symOverPolyToSymPlus_evalWord P P.weightBound _ w hw, heval]
    congr 1
    rw [list_countP_eq_finset_card Cs (fun C => C.eval w), Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hout := concatACC0Circuits_evalOut n Cs (fun C hC => (hCs C hC).1) w hw j
    exact congrArg (fun b => if b = true then 1 else 0) hout
  have hmask : ∀ mask < 2 ^ n, SP.evalMask mask =
      G (Cs.countP (fun C => C.eval (maskToWord n mask))) := by
    intro mask hlt
    have hw := hword (maskToWord n mask) (maskToWord_length n mask)
    unfold SymPlusCircuit.evalWord at hw
    rwa [wordToMask_maskToWord n mask hlt] at hw
  exact ⟨SP, hdeg', hsize.2.1, hsize.1, hwb', hsize.2.2.2, hword, hmask⟩

/-- **Beigel–Tarui (`1994`) Majority Corollary (`MAJ ∘ ACC⁰[m] ⊆ SYM⁺`):**
Specializes `beigelTarui_sym_acc0_subset_symPlus` to the strict majority gate
`fun c => decide (Cs.length < 2 * c)`. -/
theorem beigelTarui_maj_acc0_subset_symPlus {m : ℕ} (hm : 2 ≤ m) (n d : ℕ)
    (Cs : List (ACC0Circuit m))
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) :
    let S₀ := Cs.length
    let S_tot := natSumList Cs (fun C => C.gates.length)
    let M₀ := (S₀ + 1) * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S_tot + 1)) + 1
    let r := (primePowerFactors m).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S_tot))
    let δ_max := max (max ℓ m) 1
    let B₀ := max (T * S₀) 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n + 1) ^ SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      ∀ w : Word, w.length = n →
        SP.evalWord w = decide (Cs.length < 2 * Cs.countP (fun C => C.eval w)) := by
  dsimp only
  obtain ⟨SP, hdeg, hlen, _, hwb, _, hword, _⟩ :=
    beigelTarui_sym_acc0_subset_symPlus hm n d (fun c => decide (Cs.length < 2 * c)) Cs hCs
  exact ⟨SP, hdeg, hlen, hwb, hword⟩

/-- **Sharp Prime-Power `SYM ∘ ACC⁰[p^e] ⊆ SYM⁺` (`beigelTarui_sym_acc0_primePow_subset_symPlus`):**
Compiles `SYM ∘ ACC⁰[p^e]` into a single `SymPlusCircuit n` with strictly linear-in-`d` degree
exponent `(2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d` and polynomial per-monomial weight
bound `p ^ k ≤ p * max (T * S₀) 1`. -/
theorem beigelTarui_sym_acc0_primePow_subset_symPlus {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (n d : ℕ) (G : ℕ → Bool) (Cs : List (ACC0Circuit (p ^ e)))
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) :
    let S₀ := Cs.length
    let S_tot := natSumList Cs (fun C => C.gates.length)
    let T := 3 * ((S₀ + 1) * (n + 1))
    let ℓ := Nat.log p (4 * T * (S_tot + 1)) + 1
    let k := ampExp p (T * S₀)
    let D_deg := (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ D_deg ∧
      SP.weightBound = p ^ k ∧
      p ^ k ≤ p * max (T * S₀) 1 ∧
      SP.terms.length ≤ (n + 1) ^ D_deg ∧
      ∀ w : Word, w.length = n → SP.evalWord w = G (Cs.countP (fun C => C.eval w)) := by
  dsimp only
  let MC := concatACC0Circuits n Cs
  have hmc_wf : MC.WellFormed :=
    concatACC0Circuits_wf n Cs fun C hC => ⟨(hCs C hC).1, (hCs C hC).2.1⟩
  have hmc_dep : MC.depth ≤ d :=
    concatACC0Circuits_depth_le n Cs d fun C hC => (hCs C hC).2.2
  have hmc_len : MC.gates.length = natSumList Cs (fun C => C.gates.length) :=
    concatGates_length Cs 0
  obtain ⟨P, hdeg, _hwb, hcoeff_lt, hpk_le, heval⟩ :=
    multiACC0_primePow_to_symOverPoly hp he MC hmc_wf G
  let S₀ := Cs.length
  let S_tot := natSumList Cs (fun C => C.gates.length)
  let T := 3 * ((S₀ + 1) * (n + 1))
  let ℓ := Nat.log p (4 * T * (S_tot + 1)) + 1
  let k := ampExp p (T * S₀)
  let D_base := max (p ^ e - 1) (ℓ * (p - 1))
  have hD_base_pos : 1 ≤ D_base := by
    have h2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    exact (show 1 ≤ p ^ e - 1 by omega).trans (le_max_left _ _)
  have hcoeff_le : ∀ A : Finset (Fin n), (P.poly A).toNat ≤ p ^ k :=
    fun A => Nat.le_of_lt (hcoeff_lt A)
  let SP := symOverPolyToSymPlus P (p ^ k) hcoeff_le
  have hsize := symOverPolyToSymPlus_size_bounds P (p ^ k) hcoeff_le
  have hdeg_le : SP.deg ≤ (2 * k - 1) * D_base ^ d := by
    have hdeg_eq : SP.deg = (2 * k - 1) * D_base ^ MC.depth := by
      dsimp only [SP, symOverPolyToSymPlus]
      rw [hmc_len] at hdeg
      exact hdeg
    rw [hdeg_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD_base_pos hmc_dep)
  have hlen_le : SP.terms.length ≤ (n + 1) ^ ((2 * k - 1) * D_base ^ d) :=
    hsize.2.1.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hdeg_le)
  have hword : ∀ w : Word, w.length = n → SP.evalWord w = G (Cs.countP (fun C => C.eval w)) := by
    intro w hw
    rw [symOverPolyToSymPlus_evalWord P (p ^ k) hcoeff_le w hw, heval]
    congr 1
    rw [list_countP_eq_finset_card Cs (fun C => C.eval w), Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hout := concatACC0Circuits_evalOut n Cs (fun C hC => (hCs C hC).1) w hw j
    exact congrArg (fun b => if b = true then 1 else 0) hout
  exact ⟨SP, hdeg_le, rfl, hpk_le, hlen_le, hword⟩

/-! ## Section 4: Williams `fastZetaNat` Batch-`SAT` & `NEXP` Lower-Bound Bridges -/

/-- Substitutes a fixed `k`-bit prefix mask `mα` into an `ACC0GateOp`, replacing inputs `idx < k`
by constants and shifting remaining inputs `idx ≥ k` down by `k`. -/
def substPrefixGate (k mα : ℕ) : ACC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < k then .const (OracleCircuit.lookup (maskToWord k mα) idx)
      else .input (idx - k)
  | .neg s => .neg s
  | .andGate srcs => .andGate srcs
  | .orGate srcs => .orGate srcs
  | .modGate srcs => .modGate srcs

/-- Substitutes a `k`-bit prefix mask `mα` into an `ACC0Circuit m`, yielding a `(C.varCount - k)`-input
`ACC0Circuit m` of identical gate count and depth. -/
def substPrefixCircuit {m : ℕ} (C : ACC0Circuit m) (k mα : ℕ) : ACC0Circuit m where
  varCount := C.varCount - k
  gates := C.gates.map (substPrefixGate k mα)
  output := C.output

/-- Well-formedness preservation for `substPrefixCircuit`. -/
theorem substPrefixCircuit_wf {m : ℕ} (C : ACC0Circuit m) (k mα : ℕ) (hwf : C.WellFormed) :
    (substPrefixCircuit C k mα).WellFormed := by
  refine ⟨by simp [substPrefixCircuit, hwf.1], fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [substPrefixCircuit] using i.isLt
  have hv := hwf.2 ⟨i.val, hi⟩
  simp only [substPrefixCircuit, List.getElem_map]
  cases hg : C.gates[i.val] with
  | const _ => rfl
  | input idx =>
      simp only [hg, ACC0GateOp.valid, decide_eq_true_eq] at hv
      simp only [substPrefixGate]
      by_cases hlt : idx < k
      · simp [hlt, ACC0GateOp.valid]
      · simp only [hlt, ↓reduceIte, ACC0GateOp.valid, decide_eq_true_eq]
        omega
  | neg _ | andGate _ | orGate _ | modGate _ =>
      simpa [hg, substPrefixGate, ACC0GateOp.valid] using hv

/-- Exact depth preservation for `substPrefixCircuit`. -/
theorem substPrefixCircuit_depth {m : ℕ} (C : ACC0Circuit m) (k mα : ℕ) :
    (substPrefixCircuit C k mα).depth = C.depth := by
  have hgen : ∀ (gs : List ACC0GateOp) (ds : List ℕ),
      (gs.map (substPrefixGate k mα)).foldl (fun d g => d ++ [acc0GateDepth d g]) ds =
        gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro ds
        have hg : acc0GateDepth ds (substPrefixGate k mα g) = acc0GateDepth ds g := by
          cases g with
          | input idx => by_cases h : idx < k <;> simp [substPrefixGate, h, acc0GateDepth]
          | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
        simp only [List.map_cons, List.foldl_cons, hg]
        exact ih _
  unfold ACC0Circuit.depth acc0Depths substPrefixCircuit
  dsimp only
  rw [hgen]

/-- Exact prefix-suffix evaluation identity for `substPrefixCircuit`. -/
theorem substPrefixCircuit_eval {m : ℕ} (C : ACC0Circuit m) {k mα mβ : ℕ}
    (hk : k ≤ C.varCount) (hmα : mα < 2 ^ k) (hmβ : mβ < 2 ^ (C.varCount - k)) :
    (substPrefixCircuit C k mα).eval (maskToWord (C.varCount - k) mβ) =
      C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) := by
  have hsplit : maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ) =
      maskToWord k mα ++ maskToWord (C.varCount - k) mβ := by
    have hs := maskToWord_split k (C.varCount - k) mα mβ hmα hmβ
    rwa [show k + (C.varCount - k) = C.varCount from by omega] at hs
  have hgen : ∀ (gs : List ACC0GateOp) (prev : List Bool),
      acc0EvalGates m (maskToWord (C.varCount - k) mβ) (gs.map (substPrefixGate k mα)) prev =
        acc0EvalGates m (maskToWord k mα ++ maskToWord (C.varCount - k) mβ) gs prev := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro prev
        have hg : (substPrefixGate k mα g).eval m (maskToWord (C.varCount - k) mβ) prev =
            g.eval m (maskToWord k mα ++ maskToWord (C.varCount - k) mβ) prev := by
          cases g with
          | input idx =>
              simp only [substPrefixGate, ACC0GateOp.eval, OracleCircuit.lookup]
              by_cases hlt : idx < k
              · simp only [hlt, ↓reduceIte]
                rw [List.getElem?_append_left (by rw [maskToWord_length]; exact hlt)]
              · simp only [hlt, ↓reduceIte]
                rw [List.getElem?_append_right (by rw [maskToWord_length]; omega),
                  maskToWord_length]
          | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
        simp only [acc0EvalGates, List.map_cons, List.foldl_cons, hg]
        exact ih _
  unfold ACC0Circuit.eval substPrefixCircuit
  dsimp only
  rw [hsplit, hgen]

/-- Williams's `OR_{2^k} ∘ ACC⁰[m]` prefix-elimination circuit: computes the disjunction of `C`
over all `2 ^ k` `k`-bit prefixes as a single `(C.varCount - k)`-input `ACC0Circuit m` of depth
`≤ C.depth + 1` and gate count `2 ^ k * C.gates.length + 1`. -/
def acc0PrefixOr {m : ℕ} (C : ACC0Circuit m) (k : ℕ) : ACC0Circuit m :=
  let copies := (List.range (2 ^ k)).map (fun mα => substPrefixCircuit C k mα)
  let MC := concatACC0Circuits (C.varCount - k) copies
  let outWires := (List.range (2 ^ k)).map (fun mα => concatOffset copies mα + C.output)
  { varCount := C.varCount - k
    gates := MC.gates ++ [.orGate outWires]
    output := MC.gates.length }

/-- Exact gate count, well-formedness, depth bound `≤ C.depth + 1`, and semantics of
`acc0PrefixOr C k`. -/
theorem acc0PrefixOr_spec {m : ℕ} (C : ACC0Circuit m) (hwf : C.WellFormed)
    (k : ℕ) (hk : k ≤ C.varCount) :
    (acc0PrefixOr C k).varCount = C.varCount - k ∧
    (acc0PrefixOr C k).gates.length = 2 ^ k * C.gates.length + 1 ∧
    (acc0PrefixOr C k).WellFormed ∧
    (acc0PrefixOr C k).depth ≤ C.depth + 1 ∧
    ∀ mβ < 2 ^ (C.varCount - k),
      (acc0PrefixOr C k).eval (maskToWord (C.varCount - k) mβ) = true ↔
        ∃ mα < 2 ^ k, C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) = true := by
  let copies := (List.range (2 ^ k)).map (fun mα => substPrefixCircuit C k mα)
  let MC := concatACC0Circuits (C.varCount - k) copies
  let outWires := (List.range (2 ^ k)).map (fun mα => concatOffset copies mα + C.output)
  have hcopies_len : copies.length = 2 ^ k := by simp [copies]
  have hcopies_wf : ∀ D ∈ copies, D.WellFormed ∧ D.varCount = C.varCount - k ∧ D.depth ≤ C.depth := by
    intro D hD
    simp only [copies, List.mem_map, List.mem_range] at hD
    obtain ⟨mα, _, rfl⟩ := hD
    exact ⟨substPrefixCircuit_wf C k mα hwf, rfl, by rw [substPrefixCircuit_depth]⟩
  have hmc_wf : MC.WellFormed :=
    concatACC0Circuits_wf (C.varCount - k) copies fun D hD => ⟨(hcopies_wf D hD).1, (hcopies_wf D hD).2.1⟩
  have hmc_len : MC.gates.length = 2 ^ k * C.gates.length := by
    change (concatGates copies 0).length = _
    rw [concatGates_length]
    dsimp only [copies]
    rw [natSumList_map]
    have hconst : natSumList (List.range (2 ^ k)) (fun mα => (substPrefixCircuit C k mα).gates.length) =
        natSumList (List.range (2 ^ k)) (fun _ => C.gates.length) := by
      have hcongr : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ a ∈ l, f a = g a) →
          natSumList l f = natSumList l g := by
        intro l f g h
        induction l with
        | nil => rfl
        | cons a l ih =>
            simp only [natSumList_cons, h a List.mem_cons_self,
              ih fun b hb => h b (List.mem_cons_of_mem a hb)]
      exact hcongr _ _ _ fun _ _ => by simp [substPrefixCircuit]
    rw [hconst, natSumList_const, List.length_range]
  have hwf_or : (acc0PrefixOr C k).WellFormed := by
    refine ⟨by simp [acc0PrefixOr], fun i => ?_⟩
    let gsOr : List ACC0GateOp := MC.gates ++ [.orGate outWires]
    by_cases hlt : i.val < MC.gates.length
    · have hget : (acc0PrefixOr C k).gates[i.val] = MC.gates[i.val] := by
        change gsOr[i.val] = _
        dsimp only [gsOr]
        rw [List.getElem_append_left hlt]
      rw [hget]
      exact hmc_wf.2 ⟨i.val, hlt⟩
    · have heq : i.val = MC.gates.length := by
        have hi := i.isLt
        simp only [acc0PrefixOr, List.length_append, List.length_singleton] at hi
        change i.val < MC.gates.length + 1 at hi
        omega
      have hget : (acc0PrefixOr C k).gates[i.val] = .orGate outWires := by
        change gsOr[i.val] = _
        dsimp only [gsOr]
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      rw [hget]
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq, heq]
      intro s hs
      simp only [outWires, List.mem_map, List.mem_range] at hs
      obtain ⟨mα, hmα, rfl⟩ := hs
      have hout := hmc_wf.1 ⟨mα, by show mα < copies.length; rw [hcopies_len]; exact hmα⟩
      simpa only [MC, concatACC0Circuits, copies, List.getElem_map, List.getElem_range,
        substPrefixCircuit] using hout
  have hdep_or : (acc0PrefixOr C k).depth ≤ C.depth + 1 := by
    have hmc_dep : MC.depth ≤ C.depth :=
      concatACC0Circuits_depth_le (C.varCount - k) copies C.depth fun D hD => (hcopies_wf D hD).2.2
    unfold ACC0Circuit.depth acc0Depths acc0PrefixOr
    dsimp only
    change ((MC.gates ++ [ACC0GateOp.orGate outWires]).foldl
      (fun d g => d ++ [acc0GateDepth d g]) []).foldl max 0 ≤ _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, acc0_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    rw [List.mem_append, List.mem_singleton] at ha
    have hmc_all : ∀ b ∈ acc0Depths MC.gates, b ≤ C.depth :=
      ((acc0_foldl_max_le_iff (acc0Depths MC.gates) 0 C.depth).mp hmc_dep).2
    rcases ha with ha_mc | rfl
    · exact (hmc_all a ha_mc).trans (Nat.le_succ C.depth)
    · simp only [acc0GateDepth]
      have hfold_le : ∀ (l : List ℕ) (init : ℕ), init ≤ C.depth →
          l.foldl (fun acc s => max acc ((acc0Depths MC.gates).getD s 0)) init ≤ C.depth := by
        intro l
        induction l with
        | nil => intro init hi; exact hi
        | cons s ss ih =>
            intro init hi
            simp only [List.foldl_cons]
            apply ih
            refine max_le hi ?_
            rw [List.getD_eq_getElem?_getD]
            let dsMC := acc0Depths MC.gates
            change dsMC[s]?.getD 0 ≤ C.depth
            cases hget : dsMC[s]? with
            | none => exact Nat.zero_le _
            | some v => exact hmc_all v (List.mem_of_getElem? hget)
      have hle := hfold_le outWires 0 (Nat.zero_le C.depth)
      rw [Nat.add_comm 1]
      exact Nat.add_le_add_right hle 1
  have heval_or : ∀ mβ < 2 ^ (C.varCount - k),
      (acc0PrefixOr C k).eval (maskToWord (C.varCount - k) mβ) = true ↔
        ∃ mα < 2 ^ k, C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) = true := by
    intro mβ hmβ
    let wβ := maskToWord (C.varCount - k) mβ
    have hwβ : wβ.length = C.varCount - k := maskToWord_length _ _
    unfold ACC0Circuit.eval acc0PrefixOr
    dsimp only
    change OracleCircuit.lookup (acc0EvalGates m wβ (MC.gates ++ [ACC0GateOp.orGate outWires]) [])
      MC.gates.length = true ↔ _
    have happ : acc0EvalGates m wβ (MC.gates ++ [ACC0GateOp.orGate outWires]) [] =
        acc0EvalGates m wβ MC.gates [] ++
          [(ACC0GateOp.orGate outWires).eval m wβ (acc0EvalGates m wβ MC.gates [])] := by
      unfold acc0EvalGates; rw [List.foldl_append]; rfl
    have hlen_eval : (acc0EvalGates m wβ MC.gates []).length = MC.gates.length := by
      unfold acc0EvalGates
      have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
          (gs.foldl (fun a g => a ++ [g.eval m wβ a]) acc).length = acc.length + gs.length := by
        intro gs
        induction gs with
        | nil => intro acc; simp
        | cons g gs ih =>
            intro acc
            simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
              List.length_nil]
            omega
      simpa using hgen MC.gates []
    rw [happ]
    simp only [OracleCircuit.lookup, List.getElem?_append_right (le_of_eq hlen_eval), hlen_eval,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ACC0GateOp.eval, List.any_eq_true]
    constructor
    · rintro ⟨s, hs, hval⟩
      simp only [outWires, List.mem_map, List.mem_range] at hs
      obtain ⟨mα, hmα, rfl⟩ := hs
      refine ⟨mα, hmα, ?_⟩
      have hmα_c : mα < copies.length := by rw [hcopies_len]; exact hmα
      have hout := concatACC0Circuits_evalOut (C.varCount - k) copies
        (fun D hD => (hcopies_wf D hD).1) wβ hwβ ⟨mα, hmα_c⟩
      have hcopy : (copies[mα]'hmα_c).eval wβ =
          C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) := by
        simp only [copies, List.getElem_map, List.getElem_range]
        exact substPrefixCircuit_eval C hk hmα hmβ
      change C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) = true
      rw [← hcopy, ← hout]
      unfold MultiACC0Circuit.evalOut MultiACC0Circuit.evalWire concatACC0Circuits
      dsimp only
      rw [listOfFn_wordToFinVec wβ hwβ]
      simpa only [OracleCircuit.lookup, MC, concatACC0Circuits, copies, List.getElem_map,
        List.getElem_range, substPrefixCircuit] using hval
    · rintro ⟨mα, hmα, hval⟩
      refine ⟨concatOffset copies mα + C.output,
        List.mem_map.mpr ⟨mα, List.mem_range.mpr hmα, rfl⟩, ?_⟩
      have hmα_c : mα < copies.length := by rw [hcopies_len]; exact hmα
      have hout := concatACC0Circuits_evalOut (C.varCount - k) copies
        (fun D hD => (hcopies_wf D hD).1) wβ hwβ ⟨mα, hmα_c⟩
      have hcopy : (copies[mα]'hmα_c).eval wβ =
          C.eval (maskToWord C.varCount (mα * 2 ^ (C.varCount - k) + mβ)) := by
        simp only [copies, List.getElem_map, List.getElem_range]
        exact substPrefixCircuit_eval C hk hmα hmβ
      have hval' := hout.trans (hcopy.trans hval)
      unfold MultiACC0Circuit.evalOut MultiACC0Circuit.evalWire concatACC0Circuits at hval'
      dsimp only at hval'
      rw [listOfFn_wordToFinVec wβ hwβ] at hval'
      simpa only [OracleCircuit.lookup, MC, concatACC0Circuits, copies, List.getElem_map,
        List.getElem_range, substPrefixCircuit] using hval'
  refine ⟨rfl, ?_, hwf_or, hdep_or, heval_or⟩
  simp only [acc0PrefixOr, List.length_append, List.length_singleton]
  change MC.gates.length + 1 = _
  rw [hmc_len]

/-- **Beigel–Tarui + Williams `fastZetaNat` Batch-`SAT` Decider (`acc0_fastZeta_sat_decider`):**
For every well-formed `C : ACC0Circuit m` (`m ≥ 2`) and split `k ≤ C.varCount`, compiling
`acc0PrefixOr C k` via Beigel–Tarui Theorem 1 yields ONE `SymPlusCircuit (C.varCount - k)` `SP`
whose single `fastZetaNat (C.varCount - k)` pass decides satisfiability of `C` over all
`2 ^ C.varCount` inputs simultaneously! -/
theorem acc0_fastZeta_sat_decider {m : ℕ} (hm : 2 ≤ m) (C : ACC0Circuit m) (hwf : C.WellFormed)
    (k : ℕ) (hk : k ≤ C.varCount) :
    let n := C.varCount
    let S' := 2 ^ k * C.gates.length + 1
    let d' := C.depth + 1
    let M₀ := 2 * (n - k + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S' + 1)) + 1
    let r := (primePowerFactors m).length
    let L := 1 + (r + 1) * d'
    let W_max := max (n - k) (T * ((r + 1) * S'))
    let δ_max := max (max ℓ m) 1
    let B₀ := max T 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit (n - k),
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n - k + 1) ^ SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      (((fastZetaNat (n - k) (buildNatCoeffTable (n - k) SP.terms)).map SP.symGate).any id = true ↔
        ∃ x < 2 ^ n, C.eval (maskToWord n x) = true) := by
  dsimp only
  obtain ⟨_hvc, hlen, hwf_or, hdep_or, heval_or⟩ := acc0PrefixOr_spec C hwf k hk
  obtain ⟨SP, hdeg, hterms, _, hwb, _, _, hmask⟩ :=
    beigelTarui_acc0_subset_symPlus hm (acc0PrefixOr C k) hwf_or
  let n := C.varCount
  let S' := 2 ^ k * C.gates.length + 1
  let d' := C.depth + 1
  let M₀ := 2 * (n - k + 1)
  let T := 3 * M₀
  let ℓ := Nat.log 2 (4 * T * (S' + 1)) + 1
  let r := (primePowerFactors m).length
  let W_max := max (n - k) (T * ((r + 1) * S'))
  let δ_max := max (max ℓ m) 1
  let B₀ := max T 1
  let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
  have hU_pos : 1 ≤ U := (le_max_left 1 _).trans (le_max_left _ _)
  have hL_le : 1 + (r + 1) * (acc0PrefixOr C k).depth ≤ 1 + (r + 1) * d' :=
    Nat.add_le_add_left (Nat.mul_le_mul_left (r + 1) hdep_or) 1
  have hexp_le : 2 ^ (1 + (r + 1) * (acc0PrefixOr C k).depth + 1) - 1 ≤
      2 ^ (1 + (r + 1) * d' + 1) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hL_le 1)) 1
  have hpow_mono := Nat.pow_le_pow_right hU_pos hexp_le
  have hdeg' : SP.deg ≤ U ^ (2 ^ (1 + (r + 1) * d' + 1) - 1) := by
    have hd : SP.deg ≤ U ^ (2 ^ (1 + (r + 1) * (acc0PrefixOr C k).depth + 1) - 1) := by
      rw [hlen] at hdeg
      exact hdeg
    exact hd.trans hpow_mono
  have hwb' : Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (1 + (r + 1) * d' + 1) - 1) := by
    have hw : Nat.log 2 SP.weightBound + 1 ≤
        U ^ (2 ^ (1 + (r + 1) * (acc0PrefixOr C k).depth + 1) - 1) := by
      rw [hlen] at hwb
      exact hwb
    exact hw.trans hpow_mono
  refine ⟨SP, hdeg', hterms, hwb', ?_⟩
  let tbl := (fastZetaNat (n - k) (buildNatCoeffTable (n - k) SP.terms)).map SP.symGate
  have htbl_len : tbl.length = 2 ^ (n - k) := by
    simp only [tbl, List.length_map, fastZetaNat_length]
  constructor
  · intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨b, hb_mem, hb_true⟩ := hany
    obtain ⟨mβ, hmβ_lt, hmβ_eq⟩ := List.getElem_of_mem hb_mem
    have hmβ : mβ < 2 ^ (n - k) := htbl_len ▸ hmβ_lt
    have hspec := symPlus_single_eval_all_spec SP mβ hmβ
    have hget : tbl[mβ]? = some true := by
      rw [List.getElem?_eq_getElem hmβ_lt, hmβ_eq]
      exact congrArg some hb_true
    have hsp_true : SP.evalMask mβ = true := Option.some.inj (hspec.symm.trans hget)
    rw [hmask mβ hmβ] at hsp_true
    obtain ⟨mα, hmα, hC_true⟩ := (heval_or mβ hmβ).mp hsp_true
    have hx_lt : mα * 2 ^ (n - k) + mβ < 2 ^ n := by
      have h1 : (mα + 1) * 2 ^ (n - k) ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ hmα
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le hk] at h1
      dsimp only [n] at h1 hmβ ⊢
      omega
    exact ⟨mα * 2 ^ (n - k) + mβ, hx_lt, hC_true⟩
  · rintro ⟨x, hx_lt, hC_true⟩
    let mα := x / 2 ^ (n - k)
    let mβ := x % 2 ^ (n - k)
    have hpos : 0 < 2 ^ (n - k) := Nat.one_le_two_pow
    have hmβ : mβ < 2 ^ (n - k) := Nat.mod_lt x hpos
    have hmα : mα < 2 ^ k := by
      have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, show (n - k) + k = n from by omega]
      rw [hpow] at hx_lt
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hx_lt)
    have hcomb : mα * 2 ^ (n - k) + mβ = x := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod x (2 ^ (n - k))
    have hor_true : (acc0PrefixOr C k).eval (maskToWord (n - k) mβ) = true :=
      (heval_or mβ hmβ).mpr ⟨mα, hmα, hcomb ▸ hC_true⟩
    have hsp_true : SP.evalMask mβ = true := (hmask mβ hmβ).trans hor_true
    have hspec := symPlus_single_eval_all_spec SP mβ hmβ
    rw [hsp_true] at hspec
    have hmβ_lt : mβ < tbl.length := htbl_len.symm ▸ hmβ
    have hmem : true ∈ tbl := by
      have hget : tbl[mβ] = true := by
        have := (List.getElem?_eq_getElem hmβ_lt).symm.trans hspec
        exact Option.some.inj this
      exact hget ▸ List.getElem_mem hmβ_lt
    exact List.any_eq_true.mpr ⟨true, hmem, rfl⟩

/-- Defect-circuit compilation into `ACC⁰[m]`: every defect `OracleCircuit.Circuit` `D` of size
`≤ D_bound n` is extensionally equivalent to a well-formed `ACC0Circuit m` of depth `≤ depthBound`
and gate count `≤ sizeBound n`. -/
structure HasACC0DefectCompilation (m : ℕ) (D_bound : ℕ → ℕ) (depthBound : ℕ)
    (sizeBound splitK T_fast : ℕ → ℕ) where
  -- Prefix split size `splitK n ≤ n`.
  splitK_le : ∀ n, splitK n ≤ n
  -- Compiler mapping each defect circuit `D` to an equivalent `ACC0Circuit m`.
  compileACC0 : ℕ → OracleCircuit.Circuit → ACC0Circuit m
  -- Structural guarantees on the compiled `ACC0Circuit m`.
  compile_wf : ∀ (n : ℕ) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (compileACC0 n D).WellFormed ∧ (compileACC0 n D).varCount = n ∧
    (compileACC0 n D).depth ≤ depthBound ∧ (compileACC0 n D).gates.length ≤ sizeBound n
  -- Extensional equivalence on all `n`-bit input words.
  compile_equiv : ∀ (n : ℕ) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    ∀ w : Word, w.length = n → (compileACC0 n D).eval w = evalPure D w

/-- Translates `HasACC0DefectCompilation` into `EasyWitnessWilliamsBridge.FasterThanBruteForceSAT`
by compiling `acc0PrefixOr (compileACC0 n D) (splitK n)` via Beigel–Tarui Theorem 1 and running
one `fastZetaNat (n - splitK n)` pass. -/
noncomputable def acc0Defect_to_fasterThanBruteForceSAT {m depthBound : ℕ} (hm : 2 ≤ m)
    {D_bound sizeBound splitK T_fast : ℕ → ℕ}
    (hComp : HasACC0DefectCompilation m D_bound depthBound sizeBound splitK T_fast) :
    FasterThanBruteForceSAT D_bound T_fast where
  certLen _ := 0
  certLen_le _ := Nat.zero_le _
  verifyUNSAT n _ D := by
    classical
    let C := hComp.compileACC0 n D
    exact if h : C.WellFormed ∧ C.varCount = n then
      let k := splitK n
      let hk : k ≤ C.varCount := h.2.symm ▸ hComp.splitK_le n
      let SP := Classical.choose (acc0_fastZeta_sat_decider hm C h.1 k hk)
      !(((fastZetaNat (C.varCount - k) (buildNatCoeffTable (C.varCount - k) SP.terms)).map
        SP.symGate).any id)
    else false
  unsat_iff n D hWf hVar hLen := by
    classical
    let C := hComp.compileACC0 n D
    have hC := hComp.compile_wf n D hWf hVar hLen
    have hcond : C.WellFormed ∧ C.varCount = n := ⟨hC.1, hC.2.1⟩
    let k := splitK n
    have hk : k ≤ C.varCount := hC.2.1.symm ▸ hComp.splitK_le n
    let SP := Classical.choose (acc0_fastZeta_sat_decider hm C hC.1 k hk)
    have hSP_iff := (Classical.choose_spec (acc0_fastZeta_sat_decider hm C hC.1 k hk)).2.2.2
    have hsat_iff : IsCircuitSatisfiable n D ↔
        (((fastZetaNat (C.varCount - k) (buildNatCoeffTable (C.varCount - k) SP.terms)).map
          SP.symGate).any id) = true := by
      rw [isCircuitSatisfiable_iff_exists, hSP_iff]
      constructor
      · rintro ⟨w, hw_len, hw_eval⟩
        refine ⟨wordToMask w, by rw [hC.2.1, ← hw_len]; exact wordToMask_lt w, ?_⟩
        have hmw : maskToWord C.varCount (wordToMask w) = w := by
          rw [hC.2.1, ← hw_len]; exact maskToWord_wordToMask w
        rw [hmw, hComp.compile_equiv n D hWf hVar hLen w hw_len]
        exact hw_eval
      · rintro ⟨x, hx_lt, hC_eval⟩
        have hlen_w : (maskToWord C.varCount x).length = n := by
          rw [maskToWord_length, hC.2.1]
        refine ⟨maskToWord C.varCount x, hlen_w, ?_⟩
        rw [← hComp.compile_equiv n D hWf hVar hLen _ hlen_w]
        exact hC_eval
    constructor
    · intro hunsat
      refine ⟨[], Nat.le_refl 0, ?_⟩
      change (if h : C.WellFormed ∧ C.varCount = n then _ else false) = true
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      dsimp only
      cases hany : (((fastZetaNat (C.varCount - k)
          (buildNatCoeffTable (C.varCount - k) SP.terms)).map SP.symGate).any id) with
      | false => rfl
      | true => exact absurd (hsat_iff.mpr hany) hunsat
    · rintro ⟨_, _, hver⟩ hsat
      change (if h : C.WellFormed ∧ C.varCount = n then _ else false) = true at hver
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hver
      dsimp only at hver
      have hany := hsat_iff.mp hsat
      rw [hany] at hver
      cases hver

/-- **Beigel–Tarui (`1994`) → Williams (`2011`/`2014`) `NEXP` Lower-Bound Bridge
(`beigelTarui_acc0_williams_nexp_bridge`):**
Combines `acc0Defect_to_fasterThanBruteForceSAT` with
`EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`: any `WilliamsComplexitySystem`
with easy witnesses (`S`), succinct defect circuits (`D_bound`) compiling to `ACC⁰[m]`, and
superpolynomial `fastZetaNat` speedup `T_fast` over brute force derives `False`. -/
theorem beigelTarui_acc0_williams_nexp_bridge (sys : WilliamsComplexitySystem)
    {m depthBound : ℕ} (hm : 2 ≤ m) {S D_bound sizeBound splitK T_fast : ℕ → ℕ}
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hComp : HasACC0DefectCompilation m D_bound depthBound sizeBound splitK T_fast)
    (hFaster : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) : False :=
  williams_nexp_ntime_hierarchy_bridge sys hEasyAll hDefectAll
    (acc0Defect_to_fasterThanBruteForceSAT hm hComp) hFaster

-- Helper `SymOverPoly n` backing `beigelTaruiAmplifyModPoly`.
private noncomputable def beigelTaruiAmplifyOverPoly {n p : ℕ} (hp : p.Prime) (k : ℕ)
    (hk : 1 ≤ k) (P : MLPoly n) (d : ℕ) (hdeg : P.HasDegAtMost d) : SymOverPoly n :=
  let M := p ^ k
  have hM_pos : 1 ≤ M := Nat.one_le_pow k p hp.pos
  let F := MLPoly.modReduce M (MLPoly.compUnivar (beigelTaruiPoly k) P)
  have hF_deg : F.HasDegAtMost ((2 * k - 1) * d) := by
    apply MLPoly.hasDegAtMost_modReduce
    exact (MLPoly.hasDegAtMost_compUnivar (beigelTaruiPoly k) hdeg).mono
      (Nat.mul_le_mul_right d (beigelTaruiPoly_natDegree_le hk))
  have hF_bounds := MLPoly.modReduce_bounds hM_pos (MLPoly.compUnivar (beigelTaruiPoly k) P)
  have hF_toNat := MLPoly.modReduce_toNat_lt hM_pos (MLPoly.compUnivar (beigelTaruiPoly k) P)
  have hF_sum : F.coeffSumNat ≤ (n + 1) ^ ((2 * k - 1) * d) * M :=
    (MLPoly.coeffSumNat_le_of_deg_bound hF_deg (M := M) fun U => Nat.le_of_lt (hF_toNat U)).1
  { symGate := fun Y => decide (Y % M ≠ 0)
    poly := F
    deg := (2 * k - 1) * d
    weightBound := (n + 1) ^ ((2 * k - 1) * d) * M
    poly_deg := hF_deg
    poly_nonneg := fun U => (hF_bounds U).1
    coeff_sum_le := hF_sum }

/-- Explicit Beigel–Tarui degree-`(2k - 1)` amplification of a mod-`p` multilinear polynomial `P`
into a `WilliamsACC0Bridge.SymPlusCircuit n` with weight bound `p ^ k` and degree `(2 * k - 1) * d`
(strictly improving Toda's `3 ^ k` degree factor). -/
noncomputable def beigelTaruiAmplifyModPoly {n p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (P : MLPoly n) (d : ℕ) (hdeg : P.HasDegAtMost d) : SymPlusCircuit n :=
  symOverPolyToSymPlus (beigelTaruiAmplifyOverPoly hp k hk P d hdeg) (p ^ k) fun U =>
    Nat.le_of_lt (MLPoly.modReduce_toNat_lt (Nat.one_le_pow k p hp.pos) _ U)

/-- Exact specification of `beigelTaruiAmplifyModPoly`: preserves `deg = (2 * k - 1) * d`,
`weightBound = p ^ k`, `terms.length ≤ (n + 1) ^ ((2 * k - 1) * d)`, and represents `f` modulo
`p ^ k` whenever `P` represents `f` modulo `p`. -/
theorem beigelTaruiAmplifyModPoly_spec {n p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (P : MLPoly n) (d : ℕ) (hdeg : P.HasDegAtMost d) (f : ℕ → Bool)
    (hrep : ∀ x < 2 ^ n, P.eval (wordToFinVec (n := n) (maskToWord n x)) ≡
      (if f x then 1 else 0) [ZMOD (p : ℤ)]) :
    let SP := beigelTaruiAmplifyModPoly hp k hk P d hdeg
    SP.deg = (2 * k - 1) * d ∧
    SP.weightBound = p ^ k ∧
    SP.terms.length ≤ (n + 1) ^ ((2 * k - 1) * d) ∧
    ∀ x < 2 ^ n, SP.evalPolyMask x % (p ^ k) = if f x then 1 else 0 := by
  dsimp only
  let M := p ^ k
  have hM_pos : 1 ≤ M := Nat.one_le_pow k p hp.pos
  have hM_gt1 : 1 < M := Nat.one_lt_pow (by omega) hp.one_lt
  let F := MLPoly.modReduce M (MLPoly.compUnivar (beigelTaruiPoly k) P)
  have hF_bounds := MLPoly.modReduce_bounds hM_pos (MLPoly.compUnivar (beigelTaruiPoly k) P)
  refine ⟨rfl, rfl, ?_, fun x hx => ?_⟩
  · exact (symOverPolyToSymPlus_size_bounds _ _ _).2.1
  · have hwm := symOverPolyToSymPlus_evalPolyMask
      (beigelTaruiAmplifyOverPoly hp k hk P d hdeg) M
      (fun U => Nat.le_of_lt (MLPoly.modReduce_toNat_lt hM_pos _ U))
      (maskToWord n x) (maskToWord_length n x)
    rw [wordToMask_maskToWord n x hx] at hwm
    change (beigelTaruiAmplifyModPoly hp k hk P d hdeg).evalPolyMask x % M = _
    unfold beigelTaruiAmplifyModPoly
    rw [hwm]
    have hnn : 0 ≤ F.eval (wordToFinVec (n := n) (maskToWord n x)) :=
      (MLPoly.eval_nonneg_and_le_coeffSumNat (fun U => (hF_bounds U).1) _).1
    have hmod1 := MLPoly.eval_modReduce_modEq M (MLPoly.compUnivar (beigelTaruiPoly k) P)
      (wordToFinVec (n := n) (maskToWord n x))
    have hmod2 :
        (MLPoly.compUnivar (beigelTaruiPoly k) P).eval (wordToFinVec (n := n) (maskToWord n x)) ≡
          (if f x then 1 else 0) [ZMOD (M : ℤ)] := by
      rw [MLPoly.eval_compUnivar]
      have hrx := hrep x hx
      cases hfx : f x
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hrx ⊢
        exact beigelTaruiPoly_modEq_zero k p _ hrx
      · simp only [hfx, ↓reduceIte] at hrx ⊢
        exact beigelTaruiPoly_modEq_one hk p _ hrx
    have hmod := hmod1.trans hmod2
    have hcast :
        (((F.eval (wordToFinVec (n := n) (maskToWord n x))).toNat : ℤ) % (M : ℤ)) =
        ((if f x then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      rw [Int.ModEq] at hmod
      rw [hmod]
      cases f x
      · simp
      · exact Int.emod_eq_of_lt (by norm_num) (Nat.cast_lt.mpr hM_gt1)
    exact_mod_cast hcast

/-- Mod-`p` polynomial representation hypothesis for defect circuits of size `≤ D_bound n`. -/
structure HasModPDefectPoly (p : ℕ) (D_bound degBound : ℕ → ℕ) where
  -- Prime witness for `p`.
  p_prime : p.Prime
  -- Mod-`p` multilinear polynomial representing defect circuit `D`.
  polyOf : (n : ℕ) → OracleCircuit.Circuit → MLPoly n
  -- Degree certificate `≤ degBound n`.
  poly_deg : ∀ (n : ℕ) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (polyOf n D).HasDegAtMost (degBound n)
  -- Mod-`p` semantic agreement with `evalPure D`.
  poly_rep : ∀ (n : ℕ) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    ∀ x < 2 ^ n, (polyOf n D).eval (wordToFinVec (n := n) (maskToWord n x)) ≡
      (if evalPure D (maskToWord n x) then 1 else 0) [ZMOD (p : ℤ)]

/-- Direct instantiation of `WilliamsACC0Bridge.AdmitsSymPlusBatchSAT` via Beigel–Tarui's
degree-`(2k - 1)` modulus-amplifying polynomial `beigelTaruiPoly` (with `k = splitK n + 1`,
so `2 ^ splitK n < p ^ (splitK n + 1)` and monomial count `≤ (n + 1) ^ ((2 * splitK n + 1) * degBound n)`). -/
noncomputable def beigelTarui_modPoly_to_admitsSymPlusBatchSAT {p : ℕ}
    {D_bound degBound splitK T_compile : ℕ → ℕ}
    (hPoly : HasModPDefectPoly p D_bound degBound)
    (hSplit : ∀ n, splitK n ≤ n) :
    AdmitsSymPlusBatchSAT D_bound splitK
      (fun n => (n + 1) ^ ((2 * (splitK n + 1) - 1) * degBound n)) T_compile where
  splitK_le := hSplit
  modBase n _ := p ^ (splitK n + 1)
  compileSymPlus n D := by
    classical
    exact if h : D.WellFormed ∧ D.varCount = n ∧ (OracleCircuit.encode D).length ≤ D_bound n then
      beigelTaruiAmplifyModPoly hPoly.p_prime (splitK n + 1) (Nat.succ_pos _)
        (hPoly.polyOf n D) (degBound n) (hPoly.poly_deg n D h.1 h.2.1 h.2.2)
    else
      { symGate := fun _ => false, terms := [], deg := 0, weightBound := 0,
        terms_wf := fun _ ht => nomatch ht }
  modBase_gt n _ _ _ _ := by
    calc
      2 ^ splitK n < 2 ^ (splitK n + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      _ ≤ p ^ (splitK n + 1) := Nat.pow_le_pow_left hPoly.p_prime.two_le _
  terms_length_le n D hWf hVar hLen := by
    classical
    have hcond : D.WellFormed ∧ D.varCount = n ∧ (OracleCircuit.encode D).length ≤ D_bound n :=
      ⟨hWf, hVar, hLen⟩
    change (if h : D.WellFormed ∧ D.varCount = n ∧ (OracleCircuit.encode D).length ≤ D_bound n then
      beigelTaruiAmplifyModPoly hPoly.p_prime (splitK n + 1) (Nat.succ_pos _)
        (hPoly.polyOf n D) (degBound n) (hPoly.poly_deg n D h.1 h.2.1 h.2.2)
      else _).terms.length ≤ _
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact (beigelTaruiAmplifyModPoly_spec hPoly.p_prime (splitK n + 1) (Nat.succ_pos _)
      (hPoly.polyOf n D) (degBound n) (hPoly.poly_deg n D hWf hVar hLen)
      (fun x => evalPure D (maskToWord n x))
      (hPoly.poly_rep n D hWf hVar hLen)).2.2.1
  represents_eval n D hWf hVar hLen x hx := by
    classical
    have hcond : D.WellFormed ∧ D.varCount = n ∧ (OracleCircuit.encode D).length ≤ D_bound n :=
      ⟨hWf, hVar, hLen⟩
    change (if h : D.WellFormed ∧ D.varCount = n ∧ (OracleCircuit.encode D).length ≤ D_bound n then
      beigelTaruiAmplifyModPoly hPoly.p_prime (splitK n + 1) (Nat.succ_pos _)
        (hPoly.polyOf n D) (degBound n) (hPoly.poly_deg n D h.1 h.2.1 h.2.2)
      else _).evalPolyMask x % p ^ (splitK n + 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact (beigelTaruiAmplifyModPoly_spec hPoly.p_prime (splitK n + 1) (Nat.succ_pos _)
      (hPoly.polyOf n D) (degBound n) (hPoly.poly_deg n D hWf hVar hLen)
      (fun y => evalPure D (maskToWord n y))
      (hPoly.poly_rep n D hWf hVar hLen)).2.2.2 x hx

/-- **Direct Bridge into `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound`:**
Instantiates `AdmitsSymPlusBatchSAT` via `beigelTaruiPoly` (linear degree factor `2k - 1`) and
invokes `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound` to derive `False`. -/
theorem beigelTarui_modPoly_williams_nexp_lower_bound (sys : WilliamsComplexitySystem) {p : ℕ}
    {S D_bound degBound splitK T_compile : ℕ → ℕ}
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hPoly : HasModPDefectPoly p D_bound degBound)
    (hSplit : ∀ n, splitK n ≤ n)
    (hFaster : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (S n + symPlusSatTime splitK
        (fun m => (m + 1) ^ ((2 * (splitK m + 1) - 1) * degBound m)) T_compile n +
        D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) : False :=
  williams_symPlus_implies_nexp_lower_bound sys hEasyAll hDefectAll
    (beigelTarui_modPoly_to_admitsSymPlusBatchSAT hPoly hSplit) hFaster

end PNP.BeigelTarui
