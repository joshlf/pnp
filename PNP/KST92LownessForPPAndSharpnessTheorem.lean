/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.KST92GAInSPPAndGIInLWPPCore

/-!
# `LWPP` Is Low for `PP` and `C=P`, `NP`-Hardness Barriers, and Sharpness (KST 1992)

This module proves the general lowness theorems, `GI`/`GA` instantiations, `NP`-hardness barrier,
sharpness counterexamples, and executable `decide` witnesses for Johannes Köbler, Uwe Schöning,
and Jacobo Torán, *"Graph isomorphism is low for PP"* (*Computational Complexity* 2(4):301–330,
1992, `doi:10.1007/bf01200427`):

1. **Oracle Counting Classes & Uniform Target Normalization (`InPPOracle`, `InCEqPOracle`,
   `InSPPOracle`, `InParityPOracle`, `InLWPPOracle`, `uniformTarget`, `normalizedGap`):**
   - Defines oracle counting classes via adaptive polynomial-depth, polynomial-query-length
     `OracleSignedNTM`s and polynomial-time Turing reductions `PolyTuringRed` (`≤_T^p`);
   - Normalizes any `LWPP` witness `f(y) ∈ {0, h(|y|)}` across all queries `|y| ≤ m(n)` to a
     single common positive target `H(n) := ∏_{ℓ ≤ m(n)} h(ℓ)` via `f'(y) := f(y) · (H(n) / h(|y|))`.

2. **Adaptive Oracle-Tree Elimination & `elimOracleNTM` (`certSum`, `pathCert`,
   `kst92_certSum_eq_scaled_eval`, `elimOracleNTM_gap`):**
   - Proves the adaptive tree-certificate identity `certSum f' H t = H^k · (t.eval A).toInt`
     together with its explicit `2^k` guessed-answer-vector expansion `pathCert`;
   - Compiles ANY adaptive `OracleSignedNTM` `N` and `LWPP` witness `F` into a single concrete
     oracle-free `SignedNTM` (`elimOracleNTM`) of polynomial witness length satisfying
     `(elimOracleNTM ...).gap x = H(|x|)^{q(|x|)} · N.gap A x`.

3. **Flagship Lowness Theorems & `NP`-Completeness Barrier:**
   - **`kst92_LWPP_low_for_PP_and_CEqP`:** `∀ A ∈ InLWPP ℬ, InPPOracle ℬ A = InPP ℬ ∧
     InCEqPOracle ℬ A = InCEqP ℬ` (and `InLWPPOracle ℬ A = InLWPP ℬ`);
   - **`kst92_SPP_low_for_SPP_and_ParityP`:** `∀ A ∈ InSPP ℬ, InSPPOracle ℬ A = InSPP ℬ ∧
     InParityPOracle ℬ A = InParityP ℬ ∧ InPPOracle ℬ A = InPP ℬ ∧ InCEqPOracle ℬ A = InCEqP ℬ`;
   - Instantiates on `GI` and `GA`: `PP^{GI} = PP`, `C=P^{GI} = C=P`, `SPP^{GA} = SPP`,
     `⊕P^{GA} = ⊕P`, `PP^{GA} = PP`, `C=P^{GA} = C=P`;
   - **`kst92_gi_turing_hard_collapses_np_low_pp`:** any language `L ≤_T^p GI` lies in `LWPP` and
     is low for `PP` and `C=P`.

4. **Sharpness Counterexamples & Concrete `decide` Witnesses:**
   - **`raw_iso_count_varies_on_n3`:** `|Iso(E_3, E_3)| = 6 ≠ 2 = |Iso(e_3, e_3)|`, showing raw
     `#Iso` fails the length-uniform `LWPP` condition without stabilizer-orbit normalization;
   - **`even_target_kills_parity`:** for all `n ≥ 2`, `2 ∣ giTarget n`, so `giGapFunc G₀ G₁ % 2 = 0`
     identically across both isomorphic and non-isomorphic pairs;
   - Kernel-checked `decide` witnesses on `n = 1` (`K_1`), `n = 3` (`K_3`, `P_3`, `E_3`, `e_3`,
     and transitive vs. cyclic 3-vertex tournaments), plus an explicit rigid 6-vertex simple graph
     `asymmetricGraph6` (`|Aut| = 1`, `rigidGap = 1`, `gaGap = 0`).
-/

set_option autoImplicit false

namespace PNP.KST92

open scoped BigOperators

/-! ## Section 1: Oracle Counting Classes and Polynomial-Time Turing Reductions -/

/-- Characteristic Boolean function of an arbitrary language `A : Word → Prop`. -/
noncomputable def oracleBool (A : Word → Prop) (y : Word) : Bool :=
  @decide (A y) (Classical.propDecidable (A y))

/-- `oracleBool A y = true` iff `A y`. -/
theorem oracleBool_eq_true_iff (A : Word → Prop) (y : Word) :
    oracleBool A y = true ↔ A y := by
  unfold oracleBool
  exact @decide_eq_true_iff (A y) (Classical.propDecidable (A y))

/-- `oracleBool A y = false` iff `¬ A y`. -/
theorem oracleBool_eq_false_iff (A : Word → Prop) (y : Word) :
    oracleBool A y = false ↔ ¬ A y := by
  unfold oracleBool
  exact @decide_eq_false_iff_not (A y) (Classical.propDecidable (A y))

/-- A function `f : Word → ℤ` belongs to `GapP^A` (relative to `ℬ`) iff it is computed by a
`PolyOracle` `OracleSignedNTM` querying `oracleBool A`. -/
def InGapPOracle (ℬ : GapPBasis) (A : Word → Prop) (f : Word → ℤ) : Prop :=
  ∃ N : OracleSignedNTM, ℬ.PolyOracle N ∧ ∀ x : Word, N.gap (oracleBool A) x = f x

/-- Oracle class `PP^A`: languages `L` with `L x ↔ 0 < f x` for some `f ∈ GapP^A`. -/
def InPPOracle (ℬ : GapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle ℬ A f ∧ ∀ x : Word, L x ↔ 0 < f x

/-- Oracle class `C=P^A`: languages `L` with `L x ↔ f x = 0` for some `f ∈ GapP^A`. -/
def InCEqPOracle (ℬ : GapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle ℬ A f ∧ ∀ x : Word, L x ↔ f x = 0

/-- Oracle class `SPP^A`: languages `L` with a `{0, 1}`-valued `GapP^A` indicator. -/
def InSPPOracle (ℬ : GapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle ℬ A f ∧ ∀ x : Word, (L x → f x = 1) ∧ (¬ L x → f x = 0)

/-- Oracle class `LWPP^A`: languages `L` with a `{0, h(|x|)}`-valued `GapP^A` indicator. -/
def InLWPPOracle (ℬ : GapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ (f : Word → ℤ) (h : ℕ → ℕ),
    InGapPOracle ℬ A f ∧ ℬ.PolyTarget h ∧ (∀ ℓ, 0 < h ℓ) ∧
      ∀ x : Word, (L x → f x = (h x.length : ℤ)) ∧ (¬ L x → f x = 0)

/-- Oracle class `⊕P^A`: languages `L` with `L x ↔ f x % 2 ≠ 0` for some `f ∈ GapP^A`. -/
def InParityPOracle (ℬ : GapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle ℬ A f ∧ ∀ x : Word, L x ↔ f x % 2 ≠ 0

/-- Polynomial-time adaptive Turing reduction `L ≤_T^p A`: a zero-witness (`wLen = 0`)
polynomial-query `OracleSignedNTM` deciding `L` with `{0, 1}` gap relative to `A`. -/
def PolyTuringRed (ℬ : GapPBasis) (L A : Word → Prop) : Prop :=
  ∃ N : OracleSignedNTM, ℬ.PolyOracle N ∧ (∀ n, N.wLen n = 0) ∧
    ∀ x : Word, (L x → N.gap (oracleBool A) x = 1) ∧ (¬ L x → N.gap (oracleBool A) x = 0)

/-- `GapP ⊆ GapP^A` for every oracle `A`. -/
theorem inGapP_subset_inGapPOracle {ℬ : GapPBasis} {A : Word → Prop} {f : Word → ℤ}
    (hf : InGapP ℬ f) : InGapPOracle ℬ A f := by
  obtain ⟨M, hM, hEq⟩ := hf
  exact ⟨M.toOracle, ℬ.poly_toOracle hM, fun x => by rw [SignedNTM.toOracle_gap, hEq x]⟩

/-- `PP ⊆ PP^A` for every oracle `A`. -/
theorem inPP_subset_inPPOracle {ℬ : GapPBasis} {A L : Word → Prop} (hL : InPP ℬ L) :
    InPPOracle ℬ A L :=
  let ⟨f, hf, hSpec⟩ := hL; ⟨f, inGapP_subset_inGapPOracle hf, hSpec⟩

/-- `C=P ⊆ C=P^A` for every oracle `A`. -/
theorem inCEqP_subset_inCEqPOracle {ℬ : GapPBasis} {A L : Word → Prop} (hL : InCEqP ℬ L) :
    InCEqPOracle ℬ A L :=
  let ⟨f, hf, hSpec⟩ := hL; ⟨f, inGapP_subset_inGapPOracle hf, hSpec⟩

/-- `SPP ⊆ SPP^A` for every oracle `A`. -/
theorem inSPP_subset_inSPPOracle {ℬ : GapPBasis} {A L : Word → Prop} (hL : InSPP ℬ L) :
    InSPPOracle ℬ A L :=
  let ⟨f, hf, hSpec⟩ := hL; ⟨f, inGapP_subset_inGapPOracle hf, hSpec⟩

/-- `LWPP ⊆ LWPP^A` for every oracle `A`. -/
theorem inLWPP_subset_inLWPPOracle {ℬ : GapPBasis} {A L : Word → Prop} (hL : InLWPP ℬ L) :
    InLWPPOracle ℬ A L :=
  let ⟨f, h, hf, hT, hpos, hSpec⟩ := hL
  ⟨f, h, inGapP_subset_inGapPOracle hf, hT, hpos, hSpec⟩

/-- `⊕P ⊆ ⊕P^A` for every oracle `A`. -/
theorem inParityP_subset_inParityPOracle {ℬ : GapPBasis} {A L : Word → Prop}
    (hL : InParityP ℬ L) : InParityPOracle ℬ A L :=
  let ⟨f, hf, hSpec⟩ := hL; ⟨f, inGapP_subset_inGapPOracle hf, hSpec⟩

/-- Every `L ≤_T^p A` belongs to `SPP^A` and `LWPP^A`. -/
theorem polyTuringRed_subset_inLWPPOracle {ℬ : GapPBasis} {L A : Word → Prop}
    (hRed : PolyTuringRed ℬ L A) : InSPPOracle ℬ A L ∧ InLWPPOracle ℬ A L := by
  obtain ⟨N, hN, _, hSpec⟩ := hRed
  have hSPP : InSPPOracle ℬ A L := ⟨N.gap (oracleBool A), ⟨N, hN, fun _ => rfl⟩, hSpec⟩
  have hLWPP : InLWPPOracle ℬ A L :=
    ⟨N.gap (oracleBool A), fun _ => 1, ⟨N, hN, fun _ => rfl⟩, ℬ.polyTarget_one,
      fun _ => Nat.one_pos, hSpec⟩
  exact ⟨hSPP, hLWPP⟩

/-! ## Section 2: Uniform Target Normalization and Adaptive Oracle-Tree Elimination -/

/-- Common uniform positive target `H(m) := ∏_{ℓ ≤ m} h(ℓ)` normalizing all queries of length
`≤ m` to the same target value. -/
def uniformTarget (h : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∏ ℓ ∈ Finset.range (m + 1), h ℓ

/-- `uniformTarget h m > 0` whenever `h ℓ > 0` for all `ℓ`. -/
theorem uniformTarget_pos {h : ℕ → ℕ} (hpos : ∀ ℓ, 0 < h ℓ) (m : ℕ) :
    0 < uniformTarget h m :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Finset.one_le_prod fun ℓ _ => hpos ℓ)

/-- Every `h ℓ` with `ℓ ≤ m` divides `uniformTarget h m`. -/
theorem dvd_uniformTarget (h : ℕ → ℕ) {ℓ m : ℕ} (hℓ : ℓ ≤ m) :
    h ℓ ∣ uniformTarget h m :=
  Finset.dvd_prod_of_mem h (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ))

/-- Scaled `LWPP` gap function `f'(y) := f(y) * (uniformTarget h m / h(|y|))`. -/
def normalizedGap (f : Word → ℤ) (h : ℕ → ℕ) (m : ℕ) (y : Word) : ℤ :=
  f y * ((uniformTarget h m / h y.length : ℕ) : ℤ)

/-- On every query `y` with `|y| ≤ m`, `normalizedGap f h m y` takes the uniform value
`uniformTarget h m` if `A y = true` and `0` if `A y = false`. -/
theorem normalizedGap_dichotomy {f : Word → ℤ} {h : ℕ → ℕ} {m : ℕ} {A : Word → Bool}
    {y : Word} (hy : y.length ≤ m)
    (hf : f y = if A y then (h y.length : ℤ) else 0) :
    normalizedGap f h m y = if A y then (uniformTarget h m : ℤ) else 0 := by
  unfold normalizedGap
  rw [hf]
  cases A y with
  | false => simp
  | true =>
      simp only [↓reduceIte, ← Nat.cast_mul]
      rw [Nat.mul_div_cancel' (dvd_uniformTarget h hy)]

/-- Recursive adaptive oracle-certificate sum over an `OracleQueryTree k`:
- At `.leaf s` (with `k` unused query levels remaining): `H ^ k * s.toInt`;
- At `.branch q onFalse onTrue`: `(H - f' q) * onFalse.certSum f' H + f' q * onTrue.certSum f' H`. -/
def OracleQueryTree.certSum (f' : Word → ℤ) (H : ℤ) : {k : ℕ} → OracleQueryTree k → ℤ
  | k, .leaf s => H ^ k * s.toInt
  | _, .branch q onFalse onTrue =>
      (H - f' q) * onFalse.certSum f' H + f' q * onTrue.certSum f' H

/-- **Adaptive Certificate Collapse Theorem (`kst92_certSum_eq_scaled_eval`):**
If every query `y` in `t : OracleQueryTree k` has length `≤ m` and `f' y = if A y then H else 0`,
then `t.certSum f' H = H ^ k * (t.eval A).toInt`. -/
theorem kst92_certSum_eq_scaled_eval {k m : ℕ} {f' : Word → ℤ} {H : ℤ} {A : Word → Bool}
    (t : OracleQueryTree k) (hb : t.QueriesBounded m)
    (hf : ∀ y : Word, y.length ≤ m → f' y = if A y then H else 0) :
    t.certSum f' H = H ^ k * (t.eval A).toInt := by
  induction t with
  | leaf s => rfl
  | branch q onFalse onTrue ihF ihT =>
      rcases hb with ⟨hqLen, hbF, hbT⟩
      unfold OracleQueryTree.certSum OracleQueryTree.eval
      rw [hf q hqLen, ihF hbF, ihT hbT]
      cases A q with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_mul, add_zero]
          ring
      | true =>
          simp only [↓reduceIte, sub_self, zero_mul, zero_add]
          ring

/-- Explicit guessed-answer-vector certificate term `pathCert f' H t b` for `b : Fin k → Bool`:
multiplies `f'(q_r)` when `b r = true` and `H - f'(q_r)` when `b r = false` along the adaptive
transcript induced by `b`, with padded leaf survival on `b = fun _ => false`. -/
def OracleQueryTree.pathCert (f' : Word → ℤ) (H : ℤ) :
    {k : ℕ} → OracleQueryTree k → (Fin k → Bool) → ℤ
  | k, .leaf s, b => if b = fun _ => false then H ^ k * s.toInt else 0
  | _, .branch q onFalse onTrue, b =>
      (if b 0 then f' q else H - f' q) *
        (if b 0 then onTrue.pathCert f' H (fun i => b i.succ)
         else onFalse.pathCert f' H (fun i => b i.succ))

/-- Summing `pathCert f' H t b` over all `2^k` guessed answer vectors `b : Fin k → Bool` equals
`t.certSum f' H` identically. -/
theorem OracleQueryTree.certSum_eq_sum_bitvec {k : ℕ} (f' : Word → ℤ) (H : ℤ)
    (t : OracleQueryTree k) :
    t.certSum f' H = ∑ b : Fin k → Bool, t.pathCert f' H b := by
  induction t with
  | leaf s =>
      simp [OracleQueryTree.certSum, OracleQueryTree.pathCert]
  | branch q onFalse onTrue ihF ihT =>
      symm
      simp only [OracleQueryTree.pathCert]
      refine (Fintype.sum_equiv (headTailBoolEquiv _) _
        (fun p : Bool × (Fin _ → Bool) =>
          (if p.1 then f' q else H - f' q) *
            (if p.1 then onTrue.pathCert f' H p.2 else onFalse.pathCert f' H p.2))
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, ← ihF, ← ihT]
      change _ = (H - f' q) * onFalse.certSum f' H + f' q * onTrue.certSum f' H
      ring

/-- The unique true oracle-answer vector `truePath A t : Fin k → Bool` traced by `t` against
oracle `A` (padded with `false` after early leaf termination). -/
def OracleQueryTree.truePath (A : Word → Bool) : {k : ℕ} → OracleQueryTree k → (Fin k → Bool)
  | _, .leaf _ => fun _ => false
  | _, .branch q onFalse onTrue =>
      Fin.cons (A q) (if A q then onTrue.truePath A else onFalse.truePath A)

/-- **Unique Vector Survival (`kst92_pathCert_unique_survival`):**
Under `f' y = if A y then H else 0` for all queries `|y| ≤ m`, `t.pathCert f' H b` equals
`H^k * (t.eval A).toInt` on the unique true oracle-answer vector `b = t.truePath A`, and `0` on
all other `2^k - 1` vectors `b ≠ t.truePath A`. -/
theorem kst92_pathCert_unique_survival {k m : ℕ} {f' : Word → ℤ} {H : ℤ} {A : Word → Bool}
    (t : OracleQueryTree k) (hb : t.QueriesBounded m)
    (hf : ∀ y : Word, y.length ≤ m → f' y = if A y then H else 0) (b : Fin k → Bool) :
    (b = t.truePath A → t.pathCert f' H b = H ^ k * (t.eval A).toInt) ∧
      (b ≠ t.truePath A → t.pathCert f' H b = 0) := by
  induction t with
  | leaf s =>
      simp only [OracleQueryTree.truePath, OracleQueryTree.pathCert, OracleQueryTree.eval]
      exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  | branch q onFalse onTrue ihF ihT =>
      rcases hb with ⟨hqLen, hbF, hbT⟩
      have hfq := hf q hqLen
      let tail : Fin _ → Bool := fun i => b i.succ
      constructor
      · intro hEq
        have h0 : b 0 = A q := by
          have := congrArg (fun g => g 0) hEq
          simpa [OracleQueryTree.truePath] using this
        have hTail : tail = if A q then onTrue.truePath A else onFalse.truePath A := by
          funext i
          have := congrArg (fun g => g i.succ) hEq
          simpa [tail, OracleQueryTree.truePath] using this
        unfold OracleQueryTree.pathCert OracleQueryTree.eval
        rw [h0, hfq]
        cases hAq : A q with
        | false =>
            simp only [hAq, Bool.false_eq_true, ↓reduceIte, sub_zero] at hTail ⊢
            rw [(ihF hbF tail).1 hTail]
            ring
        | true =>
            simp only [hAq, ↓reduceIte] at hTail ⊢
            rw [(ihT hbT tail).1 hTail]
            ring
      · intro hNe
        unfold OracleQueryTree.pathCert
        rw [hfq]
        by_cases h0 : b 0 = A q
        · have hTailNe : tail ≠ if A q then onTrue.truePath A else onFalse.truePath A := by
            intro hTailEq
            apply hNe
            funext i
            refine Fin.cases ?_ ?_ i
            · simpa [OracleQueryTree.truePath] using h0
            · intro j
              have := congrArg (fun g => g j) hTailEq
              simpa [tail, OracleQueryTree.truePath] using this
          rw [h0]
          cases hAq : A q with
          | false =>
              simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hTailNe ⊢
              rw [(ihF hbF tail).2 hTailNe, mul_zero]
          | true =>
              simp only [hAq, ↓reduceIte] at hTailNe ⊢
              rw [(ihT hbT tail).2 hTailNe, mul_zero]
        · cases hAq : A q <;> cases hb0 : b 0 <;> simp_all

/-! ### Concrete Compilation of Adaptive `OracleSignedNTM` + `LWPP` Witness into `SignedNTM` -/

/-- Witness step size for one adaptive query level in `elimOracleNTM`:
`1` bit for guessed answer `b`, `1` bit for `+H` vs. `-f'(q)`, `wFMax` bits for `F`'s witness,
and `bH` bits for the `FP` scaling scalar `≤ H`. -/
def elimStepLen (bH wFMax : ℕ) : ℕ :=
  ((wFMax + bH) + 1) + 1

/-- Leaf evaluator compiling an `OracleQueryTree k` together with an `LWPP` witness `F` into a
single signed leaf over `k * elimStepLen bH wFMax` bits. -/
def elimTreeLeaf (F : SignedNTM) (h : ℕ → ℕ) (H bH wFMax : ℕ) :
    {k : ℕ} → OracleQueryTree k → Word → LeafSign
  | 0, .leaf s, _ => s
  | k + 1, t, ww =>
      let stepW := elimStepLen bH wFMax
      let wStep := ww.take stepW
      let wRest := ww.drop stepW
      match t with
      | .leaf s =>
          let sStep : LeafSign :=
            match wStep with
            | false :: false :: rest =>
                let wF := rest.take wFMax
                let wSc := rest.drop wFMax
                if allFalse wF && decide (bitsToNat wSc < H) then .accept else .neutral
            | _ => .neutral
          sStep.mul (elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree k) wRest)
      | .branch q onFalse onTrue =>
          let scale := H / h q.length
          match wStep with
          | true :: false :: rest =>
              let wF := rest.take wFMax
              let wSc := rest.drop wFMax
              let sF : LeafSign :=
                if allFalse (wF.drop (F.wLen q.length)) then
                  F.leaf q (wF.take (F.wLen q.length))
                else .neutral
              let sSc : LeafSign := if bitsToNat wSc < scale then .accept else .neutral
              (sF.mul sSc).mul (elimTreeLeaf F h H bH wFMax onTrue wRest)
          | false :: false :: rest =>
              let wF := rest.take wFMax
              let wSc := rest.drop wFMax
              let sStep : LeafSign :=
                if allFalse wF && decide (bitsToNat wSc < H) then .accept else .neutral
              sStep.mul (elimTreeLeaf F h H bH wFMax onFalse wRest)
          | false :: true :: rest =>
              let wF := rest.take wFMax
              let wSc := rest.drop wFMax
              let sF : LeafSign :=
                if allFalse (wF.drop (F.wLen q.length)) then
                  (F.leaf q (wF.take (F.wLen q.length))).neg
                else .neutral
              let sSc : LeafSign := if bitsToNat wSc < scale then .accept else .neutral
              (sF.mul sSc).mul (elimTreeLeaf F h H bH wFMax onFalse wRest)
          | _ => .neutral

/-- Auxiliary lemma: summing a `bH`-bit threshold indicator `< c` over `Fin bH → Bool` equals
`(c : ℤ)` whenever `c ≤ 2 ^ bH`. -/
private theorem sum_bitsToNat_lt (bH c : ℕ) (hc : c ≤ 2 ^ bH) :
    (∑ u : Fin bH → Bool, (if bitsToNat (List.ofFn u) < c then LeafSign.accept else .neutral).toInt) =
      (c : ℤ) := by
  exact SignedNTM.gap_natScalar (fun _ => c) (fun _ => bH) (polyBound_const bH) [] hc

/-- Auxiliary lemma: summing `if allFalse (List.ofFn u) && decide (bitsToNat (List.ofFn v) < H)`
over `(Fin wFMax → Bool) × (Fin bH → Bool)` equals `(H : ℤ)` when `H ≤ 2 ^ bH`. -/
private theorem sum_allFalse_and_lt (wFMax bH H : ℕ) (hH : H ≤ 2 ^ bH) :
    (∑ r : Fin (wFMax + bH) → Bool,
        (if allFalse ((List.ofFn r).take wFMax) && decide (bitsToNat ((List.ofFn r).drop wFMax) < H)
          then LeafSign.accept else .neutral).toInt) = (H : ℤ) := by
  rw [Fintype.sum_equiv (splitBoolEquiv wFMax bH) _
    (fun p : (Fin wFMax → Bool) × (Fin bH → Bool) =>
      (if p.1 = fun _ => false then (1 : ℤ) else 0) *
        (if bitsToNat (List.ofFn p.2) < H then LeafSign.accept else .neutral).toInt)
    (fun r => by
      rw [take_ofFn_split, drop_ofFn_split]
      by_cases hp : (splitBoolEquiv wFMax bH r).1 = fun _ => false
      · rw [(allFalse_ofFn_iff _).mpr hp]
        simp only [hp, ↓reduceIte, Bool.true_and, one_mul, decide_eq_true_eq]
      · have haf : allFalse (List.ofFn (splitBoolEquiv wFMax bH r).1) = false :=
          Bool.eq_false_iff.mpr fun h => hp ((allFalse_ofFn_iff _).mp h)
        simp only [haf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp, zero_mul,
          LeafSign.toInt])]
  rw [Fintype.sum_prod_type]
  trans (∑ u : Fin wFMax → Bool,
      (if u = fun _ => false then (1 : ℤ) else 0) *
        ∑ v : Fin bH → Bool,
          (if bitsToNat (List.ofFn v) < H then LeafSign.accept else .neutral).toInt)
  · refine Finset.sum_congr rfl fun u _ => by
      dsimp only
      rw [Finset.mul_sum]
  · simp_rw [sum_bitsToNat_lt bH H hH]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Auxiliary lemma: summing padded `F.leaf q` times threshold `< scale` over `wFMax + bH` bits
equals `F.gap q * (scale : ℤ)` whenever `F.wLen q.length ≤ wFMax` and `scale ≤ 2 ^ bH`. -/
private theorem sum_padded_F_mul_scale (F : SignedNTM) (q : Word) (wFMax bH scale : ℕ)
    (hw : F.wLen q.length ≤ wFMax) (hSc : scale ≤ 2 ^ bH) :
    (∑ r : Fin (wFMax + bH) → Bool,
        ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
            F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))
          else LeafSign.neutral).mul
          (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
            LeafSign.accept else .neutral)).toInt) = F.gap q * (scale : ℤ) := by
  rw [Fintype.sum_equiv (splitBoolEquiv wFMax bH) _
    (fun p : (Fin wFMax → Bool) × (Fin bH → Bool) =>
      (if allFalse ((List.ofFn p.1).drop (F.wLen q.length)) then
          F.leaf q ((List.ofFn p.1).take (F.wLen q.length))
        else LeafSign.neutral).toInt *
        (if bitsToNat (List.ofFn p.2) < scale then LeafSign.accept else .neutral).toInt)
    (fun r => by simp only [take_ofFn_split, drop_ofFn_split, LeafSign.toInt_mul])]
  rw [Fintype.sum_prod_type]
  have hFactor :
      (∑ x : Fin wFMax → Bool, ∑ y : Fin bH → Bool,
        (if allFalse ((List.ofFn (x, y).1).drop (F.wLen q.length)) then
            F.leaf q ((List.ofFn (x, y).1).take (F.wLen q.length))
          else LeafSign.neutral).toInt *
          (if bitsToNat (List.ofFn (x, y).2) < scale then LeafSign.accept else .neutral).toInt) =
      ∑ u : Fin wFMax → Bool,
        (if allFalse ((List.ofFn u).drop (F.wLen q.length)) then
            F.leaf q ((List.ofFn u).take (F.wLen q.length))
          else LeafSign.neutral).toInt *
          ∑ v : Fin bH → Bool,
            (if bitsToNat (List.ofFn v) < scale then LeafSign.accept else .neutral).toInt := by
    refine Finset.sum_congr rfl fun u _ => by
      dsimp only
      rw [Finset.mul_sum]
  rw [hFactor]
  simp_rw [sum_bitsToNat_lt bH scale hSc]
  have hSumF : (∑ u : Fin wFMax → Bool,
      (if allFalse ((List.ofFn u).drop (F.wLen q.length)) then
          F.leaf q ((List.ofFn u).take (F.wLen q.length))
        else LeafSign.neutral).toInt) = F.gap q := by
    have hEq : F.wLen q.length + (wFMax - F.wLen q.length) = wFMax := Nat.add_sub_of_le hw
    let e : (Fin wFMax → Bool) ≃ (Fin (F.wLen q.length + (wFMax - F.wLen q.length)) → Bool) :=
      Equiv.arrowCongr (finCongr hEq.symm) (Equiv.refl Bool)
    rw [Fintype.sum_equiv e _ (fun u =>
      (if allFalse ((List.ofFn u).drop (F.wLen q.length)) then
          F.leaf q ((List.ofFn u).take (F.wLen q.length))
        else LeafSign.neutral).toInt)]
    · -- Reuse padded sum identity via `splitBoolEquiv`.
      have h1 : ∀ v : Fin (F.wLen q.length + (wFMax - F.wLen q.length)) → Bool,
          (if allFalse ((List.ofFn v).drop (F.wLen q.length)) then
              F.leaf q ((List.ofFn v).take (F.wLen q.length))
            else LeafSign.neutral).toInt =
          if (splitBoolEquiv (F.wLen q.length) (wFMax - F.wLen q.length) v).2 = fun _ => false then
            (F.leaf q (List.ofFn (splitBoolEquiv (F.wLen q.length) (wFMax - F.wLen q.length) v).1)).toInt
          else 0 := by
        intro v
        rw [drop_ofFn_split, take_ofFn_split]
        by_cases hp : (splitBoolEquiv _ _ v).2 = fun _ => false
        · rw [(allFalse_ofFn_iff _).mpr hp]; simp only [hp, ↓reduceIte]
        · have haf : allFalse (List.ofFn (splitBoolEquiv _ _ v).2) = false :=
            Bool.eq_false_iff.mpr fun h => hp ((allFalse_ofFn_iff _).mp h)
          rw [haf]; simp only [hp, Bool.false_eq_true, ↓reduceIte, LeafSign.toInt]
      simp_rw [h1]
      rw [Fintype.sum_equiv (splitBoolEquiv (F.wLen q.length) (wFMax - F.wLen q.length)) _
        (fun p : (Fin (F.wLen q.length) → Bool) × (Fin (wFMax - F.wLen q.length) → Bool) =>
          if p.2 = fun _ => false then (F.leaf q (List.ofFn p.1)).toInt else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      unfold SignedNTM.gap
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro u
      have hOf : List.ofFn (e u) = List.ofFn u := by
        apply List.ext_getElem
        · simp [hEq]
        · intro i h1 h2
          rw [List.getElem_ofFn, List.getElem_ofFn]
          dsimp [e]; congr 1
      rw [hOf]
  have hMul : (∑ u : Fin wFMax → Bool,
      (if allFalse ((List.ofFn u).drop (F.wLen q.length)) then
          F.leaf q ((List.ofFn u).take (F.wLen q.length))
        else LeafSign.neutral).toInt * (scale : ℤ)) =
      (∑ u : Fin wFMax → Bool,
        (if allFalse ((List.ofFn u).drop (F.wLen q.length)) then
            F.leaf q ((List.ofFn u).take (F.wLen q.length))
          else LeafSign.neutral).toInt) * (scale : ℤ) := by
    rw [Finset.sum_mul]
  rw [hMul, hSumF]

private theorem elimTreeLeaf_leaf_succ (F : SignedNTM) (h : ℕ → ℕ) (H bH wFMax k : ℕ)
    (s : LeafSign) (ww : Word) :
    elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree (k + 1)) ww =
      (match ww.take (elimStepLen bH wFMax) with
        | false :: false :: rest =>
            if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
              LeafSign.accept else LeafSign.neutral
        | _ => LeafSign.neutral).mul
      (elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree k)
        (ww.drop (elimStepLen bH wFMax))) := rfl

private theorem elimTreeLeaf_branch (F : SignedNTM) (h : ℕ → ℕ) (H bH wFMax k : ℕ)
    (q : Word) (onFalse onTrue : OracleQueryTree k) (ww : Word) :
    elimTreeLeaf F h H bH wFMax (.branch q onFalse onTrue) ww =
      match ww.take (elimStepLen bH wFMax) with
      | true :: false :: rest =>
          ((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
              F.leaf q ((rest.take wFMax).take (F.wLen q.length))
            else LeafSign.neutral).mul
            (if bitsToNat (rest.drop wFMax) < H / h q.length then
              LeafSign.accept else LeafSign.neutral)).mul
            (elimTreeLeaf F h H bH wFMax onTrue (ww.drop (elimStepLen bH wFMax)))
      | false :: false :: rest =>
          (if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
              LeafSign.accept else LeafSign.neutral).mul
            (elimTreeLeaf F h H bH wFMax onFalse (ww.drop (elimStepLen bH wFMax)))
      | false :: true :: rest =>
          ((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
              (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
            else LeafSign.neutral).mul
            (if bitsToNat (rest.drop wFMax) < H / h q.length then
              LeafSign.accept else LeafSign.neutral)).mul
            (elimTreeLeaf F h H bH wFMax onFalse (ww.drop (elimStepLen bH wFMax)))
      | _ => LeafSign.neutral := rfl

/-- Exact signed-sum evaluation of `elimTreeLeaf` over `k * elimStepLen bH wFMax` bits:
equals `t.certSum (normalizedGap F.gap h m) (uniformTarget h m)`! -/
theorem sum_elimTreeLeaf_eq_certSum (F : SignedNTM) (h : ℕ → ℕ) (m bH wFMax : ℕ)
    (hH : uniformTarget h m ≤ 2 ^ bH)
    (hwF : ∀ y : Word, y.length ≤ m → F.wLen y.length ≤ wFMax) :
    ∀ {k : ℕ} (t : OracleQueryTree k), t.QueriesBounded m →
      (∑ ww : Fin (k * elimStepLen bH wFMax) → Bool,
        (elimTreeLeaf F h (uniformTarget h m) bH wFMax t (List.ofFn ww)).toInt) =
      t.certSum (normalizedGap F.gap h m) (uniformTarget h m : ℤ) := by
  let H := uniformTarget h m
  let stepW := elimStepLen bH wFMax
  intro k
  induction k with
  | zero =>
      intro t _
      cases t with
      | leaf s =>
          let e0 : (Fin (0 * elimStepLen bH wFMax) → Bool) ≃ (Fin 0 → Bool) :=
            Equiv.arrowCongr (finCongr (Nat.zero_mul _)) (Equiv.refl Bool)
          refine (Fintype.sum_equiv e0 _ (fun _ : Fin 0 → Bool => s.toInt) (fun _ => rfl)).trans ?_
          rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
            (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
          simp [OracleQueryTree.certSum]
  | succ k ih =>
      intro t hb
      have hMulEq : (k + 1) * stepW = stepW + k * stepW := by ring
      let eSplit : (Fin ((k + 1) * stepW) → Bool) ≃
          (Fin stepW → Bool) × (Fin (k * stepW) → Bool) :=
        (Equiv.arrowCongr (finCongr hMulEq) (Equiv.refl Bool)).trans
          (splitBoolEquiv stepW (k * stepW))
      have hTakeDrop : ∀ ww : Fin ((k + 1) * stepW) → Bool,
          (List.ofFn ww).take stepW = List.ofFn (eSplit ww).1 ∧
          (List.ofFn ww).drop stepW = List.ofFn (eSplit ww).2 := by
        intro ww
        have hList : List.ofFn ww = List.ofFn (Equiv.arrowCongr (finCongr hMulEq) (Equiv.refl Bool) ww) := by
          apply List.ext_getElem
          · simp [hMulEq]
          · intro i h1 h2
            rw [List.getElem_ofFn, List.getElem_ofFn]
            change ww ⟨i, _⟩ = ww (Fin.cast hMulEq.symm ⟨i, _⟩)
            congr 1
        rw [hList]
        exact ⟨take_ofFn_split _, drop_ofFn_split _⟩
      cases t with
      | leaf s =>
          rw [Fintype.sum_equiv eSplit _
            (fun p : (Fin stepW → Bool) × (Fin (k * stepW) → Bool) =>
              (match List.ofFn p.1 with
                | false :: false :: rest =>
                    if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                      LeafSign.accept else .neutral
                | _ => .neutral).toInt *
              (elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree k) (List.ofFn p.2)).toInt)
            (fun ww => by
              rw [elimTreeLeaf_leaf_succ, LeafSign.toInt_mul]
              rw [(hTakeDrop ww).1, (hTakeDrop ww).2])]
          rw [Fintype.sum_prod_type]
          trans (∑ u : Fin stepW → Bool,
              (match List.ofFn u with
                | false :: false :: rest =>
                    if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                      LeafSign.accept else .neutral
                | _ => .neutral).toInt *
              ∑ wR : Fin (k * stepW) → Bool,
                (elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree k) (List.ofFn wR)).toInt)
          · refine Finset.sum_congr rfl fun u _ => by
              dsimp only
              rw [Finset.mul_sum]
          · have hIHs := ih (.leaf s) trivial
            simp_rw [show (∑ wR : Fin (k * stepW) → Bool,
                (elimTreeLeaf F h H bH wFMax (.leaf s : OracleQueryTree k) (List.ofFn wR)).toInt) =
                (OracleQueryTree.leaf s : OracleQueryTree k).certSum (normalizedGap F.gap h m) (H : ℤ)
              from hIHs]
            have hStepSum : (∑ u : Fin stepW → Bool,
                (match List.ofFn u with
                  | false :: false :: rest =>
                      if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral
                  | _ => .neutral).toInt) = (H : ℤ) := by
              refine (Fintype.sum_equiv (headTailBoolEquiv ((wFMax + bH) + 1)) _
                (fun p1 : Bool × (Fin ((wFMax + bH) + 1) → Bool) =>
                  (match p1.1 :: List.ofFn p1.2 with
                    | false :: false :: rest =>
                        if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                          LeafSign.accept else .neutral
                    | _ => .neutral).toInt)
                (fun u => by
                  have hL : List.ofFn u = u 0 :: List.ofFn (fun i => u i.succ) := ofFn_succ_eq u
                  exact congrArg (fun w =>
                    (match w with
                      | false :: false :: rest =>
                          if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                            LeafSign.accept else .neutral
                      | _ => .neutral).toInt) hL)).trans ?_
              rw [Fintype.sum_prod_type, Fintype.sum_bool]
              dsimp only
              have hTZero : (∑ _v : Fin ((wFMax + bH) + 1) → Bool, LeafSign.neutral.toInt) = 0 := by
                simp [LeafSign.toInt]
              rw [hTZero, zero_add]
              rw [Fintype.sum_equiv (headTailBoolEquiv (wFMax + bH)) _
                (fun p2 : Bool × (Fin (wFMax + bH) → Bool) =>
                  (match false :: p2.1 :: List.ofFn p2.2 with
                    | false :: false :: rest =>
                        if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                          LeafSign.accept else .neutral
                    | _ => .neutral).toInt)
                (fun v => by rw [ofFn_succ_eq]; rfl)]
              rw [Fintype.sum_prod_type, Fintype.sum_bool]
              dsimp only
              have hTZero2 : (∑ _r : Fin (wFMax + bH) → Bool, LeafSign.neutral.toInt) = 0 := by
                simp [LeafSign.toInt]
              rw [hTZero2, zero_add]
              exact sum_allFalse_and_lt wFMax bH H hH
            have hFac : (∑ u : Fin stepW → Bool,
                (match List.ofFn u with
                  | false :: false :: rest =>
                      if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral
                  | _ => .neutral).toInt *
                (OracleQueryTree.leaf s : OracleQueryTree k).certSum (normalizedGap F.gap h m) (H : ℤ)) =
                (∑ u : Fin stepW → Bool,
                  (match List.ofFn u with
                    | false :: false :: rest =>
                        if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                          LeafSign.accept else .neutral
                    | _ => .neutral).toInt) *
                (OracleQueryTree.leaf s : OracleQueryTree k).certSum (normalizedGap F.gap h m) (H : ℤ) := by
              rw [Finset.sum_mul]
            rw [hFac, hStepSum]
            simp only [OracleQueryTree.certSum]
            ring
      | branch q onFalse onTrue =>
          rcases hb with ⟨hqLen, hbF, hbT⟩
          let scale := H / h q.length
          have hScLe : scale ≤ 2 ^ bH := le_trans (Nat.div_le_self H (h q.length)) hH
          have hwq : F.wLen q.length ≤ wFMax := hwF q hqLen
          rw [Fintype.sum_equiv eSplit _
            (fun p : (Fin stepW → Bool) × (Fin (k * stepW) → Bool) =>
              (match List.ofFn p.1 with
                | true :: false :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          F.leaf q ((rest.take wFMax).take (F.wLen q.length))
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn p.2))).toInt
                | false :: false :: rest =>
                    ((if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn p.2))).toInt
                | false :: true :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn p.2))).toInt
                | _ => 0))
            (fun ww => by
              rw [elimTreeLeaf_branch, (hTakeDrop ww).1, (hTakeDrop ww).2]
              cases List.ofFn (eSplit ww).1 with
              | nil => rfl
              | cons b1 rest1 =>
                  cases b1 <;> cases rest1 with
                  | nil => rfl
                  | cons b2 rest2 => cases b2 <;> rfl)]
          rw [Fintype.sum_prod_type]
          dsimp only
          -- Split `wStep` on the first two bits `(b1, b2)`.
          refine (Fintype.sum_equiv (headTailBoolEquiv ((wFMax + bH) + 1)) _
            (fun p1 : Bool × (Fin ((wFMax + bH) + 1) → Bool) =>
              ∑ wR : Fin (k * stepW) → Bool,
                match p1.1 :: List.ofFn p1.2 with
                | true :: false :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          F.leaf q ((rest.take wFMax).take (F.wLen q.length))
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR))).toInt
                | false :: false :: rest =>
                    ((if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | false :: true :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | _ => 0)
            (fun u => by
              refine Finset.sum_congr rfl fun wR _ => by
                change (match List.ofFn u with
                  | true :: false :: rest => _ | false :: false :: rest => _
                  | false :: true :: rest => _ | _ => (0 : ℤ)) = _
                rw [ofFn_succ_eq]
                rfl)).trans ?_
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          dsimp only
          -- True branch (`b1 = true`): contributes `f'(q) * onTrue.certSum`.
          have hTrueBranch :
              (∑ v : Fin ((wFMax + bH) + 1) → Bool, ∑ wR : Fin (k * stepW) → Bool,
                match true :: List.ofFn v with
                | true :: false :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          F.leaf q ((rest.take wFMax).take (F.wLen q.length))
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR))).toInt
                | false :: false :: rest =>
                    ((if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | false :: true :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | _ => 0) =
              normalizedGap F.gap h m q * onTrue.certSum (normalizedGap F.gap h m) (H : ℤ) := by
            refine (Fintype.sum_equiv (headTailBoolEquiv (wFMax + bH)) _
              (fun p2 : Bool × (Fin (wFMax + bH) → Bool) =>
                ∑ wR : Fin (k * stepW) → Bool,
                  match true :: p2.1 :: List.ofFn p2.2 with
                  | true :: false :: rest =>
                      (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                            F.leaf q ((rest.take wFMax).take (F.wLen q.length))
                          else LeafSign.neutral).mul
                        (if bitsToNat (rest.drop wFMax) < scale then
                          LeafSign.accept else .neutral)).mul
                        (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR))).toInt
                  | _ => 0)
              (fun v => by
                refine Finset.sum_congr rfl fun wR _ => by
                  dsimp [headTailBoolEquiv]
                  rw [ofFn_succ_eq]
                  cases v 0 <;> rfl)).trans ?_
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            dsimp only
            simp only [Finset.sum_const_zero, zero_add, LeafSign.toInt_mul]
            have hIHT := ih onTrue hbT
            trans (∑ r : Fin (wFMax + bH) → Bool,
                ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                    F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))
                  else LeafSign.neutral).toInt *
                  (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                    LeafSign.accept else .neutral).toInt) *
                ∑ wR : Fin (k * stepW) → Bool,
                  (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR)).toInt)
            · refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
            · simp_rw [show (∑ wR : Fin (k * stepW) → Bool,
                  (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR)).toInt) =
                  onTrue.certSum (normalizedGap F.gap h m) (H : ℤ) from hIHT]
              have hFac : (∑ r : Fin (wFMax + bH) → Bool,
                  ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                      F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))
                    else LeafSign.neutral).toInt *
                    (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                      LeafSign.accept else .neutral).toInt) *
                  onTrue.certSum (normalizedGap F.gap h m) (H : ℤ)) =
                  (∑ r : Fin (wFMax + bH) → Bool,
                    ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                        F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))
                      else LeafSign.neutral).mul
                      (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                        LeafSign.accept else .neutral)).toInt) *
                  onTrue.certSum (normalizedGap F.gap h m) (H : ℤ) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [LeafSign.toInt_mul]
              rw [hFac, sum_padded_F_mul_scale F q wFMax bH scale hwq hScLe]
              rfl
          -- False branch (`b1 = false`): contributes `(H - f'(q)) * onFalse.certSum`.
          have hFalseBranch :
              (∑ v : Fin ((wFMax + bH) + 1) → Bool, ∑ wR : Fin (k * stepW) → Bool,
                match false :: List.ofFn v with
                | true :: false :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          F.leaf q ((rest.take wFMax).take (F.wLen q.length))
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onTrue (List.ofFn wR))).toInt
                | false :: false :: rest =>
                    ((if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                        LeafSign.accept else .neutral).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | false :: true :: rest =>
                    (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                          (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
                        else LeafSign.neutral).mul
                      (if bitsToNat (rest.drop wFMax) < scale then
                        LeafSign.accept else .neutral)).mul
                      (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                | _ => 0) =
              ((H : ℤ) - normalizedGap F.gap h m q) *
                onFalse.certSum (normalizedGap F.gap h m) (H : ℤ) := by
            refine (Fintype.sum_equiv (headTailBoolEquiv (wFMax + bH)) _
              (fun p2 : Bool × (Fin (wFMax + bH) → Bool) =>
                ∑ wR : Fin (k * stepW) → Bool,
                  match false :: p2.1 :: List.ofFn p2.2 with
                  | false :: false :: rest =>
                      ((if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then
                          LeafSign.accept else .neutral).mul
                        (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                  | false :: true :: rest =>
                      (((if allFalse ((rest.take wFMax).drop (F.wLen q.length)) then
                            (F.leaf q ((rest.take wFMax).take (F.wLen q.length))).neg
                          else LeafSign.neutral).mul
                        (if bitsToNat (rest.drop wFMax) < scale then
                          LeafSign.accept else .neutral)).mul
                        (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR))).toInt
                  | _ => 0)
              (fun v => by
                refine Finset.sum_congr rfl fun wR _ => by
                  dsimp [headTailBoolEquiv]
                  rw [ofFn_succ_eq]
                  cases v 0 <;> rfl)).trans ?_
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            dsimp only
            simp only [LeafSign.toInt_mul]
            have hIHF := ih onFalse hbF
            have hPullNeg :
                (∑ r : Fin (wFMax + bH) → Bool, ∑ wR : Fin (k * stepW) → Bool,
                  ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                      (F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))).neg
                    else LeafSign.neutral).toInt *
                    (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                      LeafSign.accept else .neutral).toInt) *
                  (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR)).toInt) =
                (∑ r : Fin (wFMax + bH) → Bool,
                  ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                      (F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))).neg
                    else LeafSign.neutral).toInt *
                    (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                      LeafSign.accept else .neutral).toInt) *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) := by
              refine Finset.sum_congr rfl fun r _ => by
                rw [← Finset.mul_sum]
                exact congrArg _ hIHF
            have hPullPos :
                (∑ r : Fin (wFMax + bH) → Bool, ∑ wR : Fin (k * stepW) → Bool,
                  (if allFalse ((List.ofFn r).take wFMax) && decide (bitsToNat ((List.ofFn r).drop wFMax) < H) then
                      LeafSign.accept else .neutral).toInt *
                  (elimTreeLeaf F h H bH wFMax onFalse (List.ofFn wR)).toInt) =
                (∑ r : Fin (wFMax + bH) → Bool,
                  (if allFalse ((List.ofFn r).take wFMax) && decide (bitsToNat ((List.ofFn r).drop wFMax) < H) then
                      LeafSign.accept else .neutral).toInt *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) := by
              refine Finset.sum_congr rfl fun r _ => by
                rw [← Finset.mul_sum]
                exact congrArg _ hIHF
            rw [hPullNeg, hPullPos]
            have hNegPart :
                (∑ r : Fin (wFMax + bH) → Bool,
                  ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                      (F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))).neg
                    else LeafSign.neutral).toInt *
                    (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                      LeafSign.accept else .neutral).toInt) *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) =
                -(normalizedGap F.gap h m q *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) := by
              have hEqNeg : ∀ r : Fin (wFMax + bH) → Bool,
                  ((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                      (F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))).neg
                    else LeafSign.neutral).toInt *
                    (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                      LeafSign.accept else .neutral).toInt) *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ) =
                  -(((if allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) then
                        F.leaf q (((List.ofFn r).take wFMax).take (F.wLen q.length))
                      else LeafSign.neutral).mul
                      (if bitsToNat ((List.ofFn r).drop wFMax) < scale then
                        LeafSign.accept else .neutral)).toInt *
                    onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) := by
                intro r
                by_cases ha : allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) = true
                · simp only [ha, ↓reduceIte, LeafSign.toInt_neg, LeafSign.toInt_mul]
                  ring
                · have haf : allFalse (((List.ofFn r).take wFMax).drop (F.wLen q.length)) = false :=
                    Bool.eq_false_iff.mpr ha
                  simp [haf, LeafSign.toInt, LeafSign.mul]
              simp_rw [hEqNeg, Finset.sum_neg_distrib]
              congr 1
              rw [← Finset.sum_mul, sum_padded_F_mul_scale F q wFMax bH scale hwq hScLe]
              rfl
            have hPosPart :
                (∑ r : Fin (wFMax + bH) → Bool,
                  (if allFalse ((List.ofFn r).take wFMax) && decide (bitsToNat ((List.ofFn r).drop wFMax) < H) then
                      LeafSign.accept else .neutral).toInt *
                  onFalse.certSum (normalizedGap F.gap h m) (H : ℤ)) =
                (H : ℤ) * onFalse.certSum (normalizedGap F.gap h m) (H : ℤ) := by
              rw [← Finset.sum_mul, sum_allFalse_and_lt wFMax bH H hH]
            rw [hNegPart, hPosPart]
            ring
          rw [hTrueBranch, hFalseBranch]
          change _ = ((H : ℤ) - normalizedGap F.gap h m q) *
              onFalse.certSum (normalizedGap F.gap h m) (H : ℤ) +
            normalizedGap F.gap h m q *
              onTrue.certSum (normalizedGap F.gap h m) (H : ℤ)
          ring

/-- Concrete oracle-eliminating `SignedNTM` compiling an adaptive `OracleSignedNTM` `N` and an
`LWPP` oracle witness `(F, h)` into a single polynomial-width oracle-free `SignedNTM`. -/
def elimOracleNTM (N : OracleSignedNTM) (F : SignedNTM) (h : ℕ → ℕ)
    (bH wFMax : ℕ → ℕ) (hbH : PolyBound bH) (hwFMax : PolyBound wFMax) : SignedNTM where
  wLen := fun n => N.wLen n + N.qLen n * elimStepLen (bH n) (wFMax n)
  wLen_poly :=
    polyBound_add N.wLen_poly
      (polyBound_mul N.qLen_poly
        (polyBound_add (polyBound_add (polyBound_add hwFMax hbH) (polyBound_const 1))
          (polyBound_const 1)))
  leaf := fun x ww =>
    let wN := ww.take (N.wLen x.length)
    let wTree := ww.drop (N.wLen x.length)
    elimTreeLeaf F h (uniformTarget h (N.mLen x.length)) (bH x.length) (wFMax x.length)
      (N.tree x wN) wTree

/-- **Exact Oracle-Elimination Gap Identity (`elimOracleNTM_gap`):**
Whenever `F` computes the `LWPP` gap of `A` on all queries `|y| ≤ N.mLen |x|`, the compiled
oracle-free machine `elimOracleNTM` satisfies:
`M_sim.gap x = (uniformTarget h (N.mLen |x|)) ^ (N.qLen |x|) * N.gap A x`. -/
theorem elimOracleNTM_gap (N : OracleSignedNTM) (F : SignedNTM) (h : ℕ → ℕ)
    (bH wFMax : ℕ → ℕ) (hbH : PolyBound bH) (hwFMax : PolyBound wFMax)
    (hHBound : ∀ n, uniformTarget h (N.mLen n) ≤ 2 ^ bH n)
    (hwFBound : ∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n)
    (x : Word) (A : Word → Bool)
    (hF : ∀ y : Word, y.length ≤ N.mLen x.length → F.gap y = if A y then (h y.length : ℤ) else 0) :
    (elimOracleNTM N F h bH wFMax hbH hwFMax).gap x =
      ((uniformTarget h (N.mLen x.length) ^ N.qLen x.length : ℕ) : ℤ) * N.gap A x := by
  unfold SignedNTM.gap elimOracleNTM OracleSignedNTM.gap
  dsimp only
  rw [Fintype.sum_equiv (splitBoolEquiv (N.wLen x.length)
        (N.qLen x.length * elimStepLen (bH x.length) (wFMax x.length))) _
    (fun p : (Fin (N.wLen x.length) → Bool) ×
        (Fin (N.qLen x.length * elimStepLen (bH x.length) (wFMax x.length)) → Bool) =>
      (elimTreeLeaf F h (uniformTarget h (N.mLen x.length)) (bH x.length) (wFMax x.length)
        (N.tree x (List.ofFn p.1)) (List.ofFn p.2)).toInt)
    (fun ww => by rw [take_ofFn_split, drop_ofFn_split])]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hEach : ∀ u : Fin (N.wLen x.length) → Bool,
      (∑ v : Fin (N.qLen x.length * elimStepLen (bH x.length) (wFMax x.length)) → Bool,
        (elimTreeLeaf F h (uniformTarget h (N.mLen x.length)) (bH x.length) (wFMax x.length)
          (N.tree x (List.ofFn u)) (List.ofFn v)).toInt) =
      ((uniformTarget h (N.mLen x.length) ^ N.qLen x.length : ℕ) : ℤ) *
        ((N.tree x (List.ofFn u)).eval A).toInt := by
    intro u
    rw [sum_elimTreeLeaf_eq_certSum F h (N.mLen x.length) (bH x.length) (wFMax x.length)
      (hHBound x.length) (hwFBound x.length) (N.tree x (List.ofFn u))
      (N.queries_bounded x (List.ofFn u))]
    rw [kst92_certSum_eq_scaled_eval (N.tree x (List.ofFn u)) (N.queries_bounded x (List.ofFn u))
      (fun y hy => normalizedGap_dichotomy hy (hF y hy))]
    rw [Nat.cast_pow]
  simp_rw [hEach]
  rw [← Finset.mul_sum]

/-- Master `GapP^A` simulation lemma for any `A ∈ InLWPP ℬ`: every `GapP^A` function `g` admits
a `GapP` function `g_sim` and positive `PolyTarget` scale `S` such that
`g_sim x = (S x.length : ℤ) * g x`. -/
theorem kst92_gapPOracle_scaled_in_gapP {ℬ : GapPBasis} {A : Word → Prop} (hA : InLWPP ℬ A)
    {g : Word → ℤ} (hg : InGapPOracle ℬ A g) :
    ∃ (g_sim : Word → ℤ) (S : ℕ → ℕ),
      InGapP ℬ g_sim ∧ ℬ.PolyTarget S ∧ (∀ ℓ, 0 < S ℓ) ∧
        ∀ x : Word, g_sim x = (S x.length : ℤ) * g x := by
  obtain ⟨f, h, ⟨F, hFPoly, hFGap⟩, hTarget, hPos, hSpec⟩ := hA
  obtain ⟨N, hNPoly, hNGap⟩ := hg
  obtain ⟨b, hbPoly, hbBound⟩ := ℬ.polyTarget_bound hTarget
  obtain ⟨rB, hrBPoly, _, hrBBound⟩ := polyBound_comp_envelope hbPoly N.mLen_poly
  obtain ⟨wFMax, hwFPoly, _, hwFBound⟩ := polyBound_comp_envelope F.wLen_poly N.mLen_poly
  let bH : ℕ → ℕ := fun n => (N.mLen n + 1) * rB n
  have hbHPoly : PolyBound bH :=
    polyBound_mul (polyBound_add N.mLen_poly (polyBound_const 1)) hrBPoly
  have hHBound : ∀ n, uniformTarget h (N.mLen n) ≤ 2 ^ bH n := by
    intro n
    unfold uniformTarget
    calc
      ∏ ℓ ∈ Finset.range (N.mLen n + 1), h ℓ
          ≤ ∏ _ℓ ∈ Finset.range (N.mLen n + 1), 2 ^ rB n := by
            refine Finset.prod_le_prod (fun ℓ hℓ => ?_)
            have hℓle : ℓ ≤ N.mLen n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
            exact le_trans (hbBound ℓ) (Nat.pow_le_pow_right (by omega) (hrBBound n ℓ hℓle))
      _ = (2 ^ rB n) ^ (N.mLen n + 1) := by simp
      _ = 2 ^ ((N.mLen n + 1) * rB n) := by rw [← pow_mul, mul_comm]
  have hwFWord : ∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n :=
    fun n y hy => hwFBound n y.length hy
  let M_sim := elimOracleNTM N F h bH wFMax hbHPoly hwFPoly
  have hSimGap : ∀ x A',
      (∀ y, y.length ≤ N.mLen x.length → F.gap y = if A' y then (h y.length : ℤ) else 0) →
      M_sim.gap x =
        ((∏ ℓ ∈ Finset.range (N.mLen x.length + 1), h ℓ) ^ N.qLen x.length : ℤ) * N.gap A' x := by
    intro x A' hA'
    have hEq := elimOracleNTM_gap N F h bH wFMax hbHPoly hwFPoly hHBound hwFWord x A' hA'
    simpa [uniformTarget, Nat.cast_pow] using hEq
  have hMPoly : ℬ.PolySigned M_sim :=
    ℬ.poly_oracle_elim N F h hNPoly hFPoly hTarget M_sim hSimGap
  let S : ℕ → ℕ := fun n => (∏ ℓ ∈ Finset.range (N.mLen n + 1), h ℓ) ^ N.qLen n
  have hSTarget : ℬ.PolyTarget S := ℬ.polyTarget_uniform_pow hTarget N.mLen_poly N.qLen_poly
  have hSPos : ∀ n, 0 < S n := fun n => pow_pos (uniformTarget_pos hPos (N.mLen n)) _
  have hFA : ∀ (x y : Word), y.length ≤ N.mLen x.length →
      F.gap y = if oracleBool A y then (h y.length : ℤ) else 0 := by
    intro _ y _
    rw [hFGap y]
    by_cases hy : A y
    · have ht : oracleBool A y = true := (oracleBool_eq_true_iff A y).mpr hy
      simp [ht, (hSpec y).1 hy]
    · have hf : oracleBool A y = false := (oracleBool_eq_false_iff A y).mpr hy
      simp [hf, (hSpec y).2 hy]
  refine ⟨M_sim.gap, S, ⟨M_sim, hMPoly, fun _ => rfl⟩, hSTarget, hSPos, fun x => ?_⟩
  rw [hSimGap x (oracleBool A) (hFA x), hNGap x]
  simp [S]

/-- Exact `GapP^A = GapP` collapse for every `A ∈ InSPP ℬ` (the `h = 1` specialization where
`S(n) = 1^q = 1`). -/
theorem kst92_SPP_low_for_GapP {ℬ : GapPBasis} {A : Word → Prop} (hA : InSPP ℬ A)
    {g : Word → ℤ} (hg : InGapPOracle ℬ A g) : InGapP ℬ g := by
  obtain ⟨f, ⟨F, hFPoly, hFGap⟩, hSpec⟩ := hA
  obtain ⟨N, hNPoly, hNGap⟩ := hg
  obtain ⟨wFMax, hwFPoly, _, hwFBound⟩ := polyBound_comp_envelope F.wLen_poly N.mLen_poly
  let h1 : ℕ → ℕ := fun _ => 1
  let bH : ℕ → ℕ := fun _ => 0
  have hbHPoly : PolyBound bH := polyBound_const 0
  have hHBound : ∀ n, uniformTarget h1 (N.mLen n) ≤ 2 ^ bH n := fun n => by
    simp [uniformTarget, h1, bH]
  have hwFWord : ∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n :=
    fun n y hy => hwFBound n y.length hy
  let M_sim := elimOracleNTM N F h1 bH wFMax hbHPoly hwFPoly
  have hSimGap : ∀ x A',
      (∀ y, y.length ≤ N.mLen x.length → F.gap y = if A' y then (h1 y.length : ℤ) else 0) →
      M_sim.gap x =
        ((∏ ℓ ∈ Finset.range (N.mLen x.length + 1), h1 ℓ) ^ N.qLen x.length : ℤ) * N.gap A' x := by
    intro x A' hA'
    have hEq := elimOracleNTM_gap N F h1 bH wFMax hbHPoly hwFPoly hHBound hwFWord x A' hA'
    simpa [uniformTarget, Nat.cast_pow] using hEq
  have hMPoly : ℬ.PolySigned M_sim :=
    ℬ.poly_oracle_elim N F h1 hNPoly hFPoly ℬ.polyTarget_one M_sim hSimGap
  refine ⟨M_sim, hMPoly, fun x => ?_⟩
  have hFA : ∀ y, y.length ≤ N.mLen x.length →
      F.gap y = if oracleBool A y then (h1 y.length : ℤ) else 0 := by
    intro y _
    rw [hFGap y]
    by_cases hy : A y
    · have ht : oracleBool A y = true := (oracleBool_eq_true_iff A y).mpr hy
      simp [ht, h1, (hSpec y).1 hy]
    · have hf : oracleBool A y = false := (oracleBool_eq_false_iff A y).mpr hy
      simp [hf, (hSpec y).2 hy]
  rw [hSimGap x (oracleBool A) hFA, hNGap x]
  simp [h1]

/-! ## Section 3: Flagship Lowness Theorems (`LWPP` Low for `PP`, `C=P`, `LWPP`; `SPP` Low for `⊕P`) -/

/-- **Flagship Theorem 1a (`kst92_LWPP_low_for_PP`):**
Every language `A ∈ LWPP` is low for `PP`: `PP^A = PP`. -/
theorem kst92_LWPP_low_for_PP {ℬ : GapPBasis} {A : Word → Prop} (hA : InLWPP ℬ A) :
    InPPOracle ℬ A = InPP ℬ := by
  funext L
  apply propext
  constructor
  · rintro ⟨g, hg, hSpec⟩
    obtain ⟨g_sim, S, hgSim, _, hSPos, hEq⟩ := kst92_gapPOracle_scaled_in_gapP hA hg
    refine ⟨g_sim, hgSim, fun x => ?_⟩
    rw [hSpec x, hEq x]
    have hSposZ : (0 : ℤ) < (S x.length : ℤ) := Int.natCast_pos.mpr (hSPos x.length)
    exact (mul_pos_iff_of_pos_left hSposZ).symm
  · exact inPP_subset_inPPOracle

/-- **Flagship Theorem 1b (`kst92_LWPP_low_for_CEqP`):**
Every language `A ∈ LWPP` is low for `C=P`: `C=P^A = C=P`. -/
theorem kst92_LWPP_low_for_CEqP {ℬ : GapPBasis} {A : Word → Prop} (hA : InLWPP ℬ A) :
    InCEqPOracle ℬ A = InCEqP ℬ := by
  funext L
  apply propext
  constructor
  · rintro ⟨g, hg, hSpec⟩
    obtain ⟨g_sim, S, hgSim, _, hSPos, hEq⟩ := kst92_gapPOracle_scaled_in_gapP hA hg
    refine ⟨g_sim, hgSim, fun x => ?_⟩
    rw [hSpec x, hEq x]
    have hSne : (S x.length : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hSPos x.length))
    exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.mp h0).resolve_left hSne⟩
  · exact inCEqP_subset_inCEqPOracle

/-- **Self-Lowness of `LWPP` (`kst92_LWPP_low_for_LWPP`):**
Every language `A ∈ LWPP` is low for `LWPP` itself: `LWPP^A = LWPP`. -/
theorem kst92_LWPP_low_for_LWPP {ℬ : GapPBasis} {A : Word → Prop} (hA : InLWPP ℬ A) :
    InLWPPOracle ℬ A = InLWPP ℬ := by
  funext L
  apply propext
  constructor
  · rintro ⟨g, hL, hg, hLTarget, hLPos, hSpec⟩
    obtain ⟨g_sim, S, hgSim, hSTarget, hSPos, hEq⟩ := kst92_gapPOracle_scaled_in_gapP hA hg
    refine ⟨g_sim, fun ℓ => S ℓ * hL ℓ, hgSim, ℬ.polyTarget_mul hSTarget hLTarget,
      fun ℓ => Nat.mul_pos (hSPos ℓ) (hLPos ℓ), fun x => ?_⟩
    constructor
    · intro hx
      rw [hEq x, (hSpec x).1 hx, Nat.cast_mul]
    · intro hx
      rw [hEq x, (hSpec x).2 hx, mul_zero]
  · exact inLWPP_subset_inLWPPOracle

/-- **Flagship Theorem 1 (`kst92_LWPP_low_for_PP_and_CEqP`):**
Every `A ∈ LWPP` is simultaneously low for `PP`, `C=P`, and `LWPP`. -/
theorem kst92_LWPP_low_for_PP_and_CEqP {ℬ : GapPBasis} :
    ∀ A : Word → Prop, InLWPP ℬ A →
      InPPOracle ℬ A = InPP ℬ ∧ InCEqPOracle ℬ A = InCEqP ℬ ∧ InLWPPOracle ℬ A = InLWPP ℬ :=
  fun _ hA => ⟨kst92_LWPP_low_for_PP hA, kst92_LWPP_low_for_CEqP hA, kst92_LWPP_low_for_LWPP hA⟩

/-- **`SPP` Is Low for `SPP`, `⊕P`, `PP`, and `C=P` (`kst92_SPP_low_for_SPP_and_ParityP`):**
Because `SPP` has uniform target `1`, exact oracle elimination yields `GapP^A = GapP`, hence
`SPP^A = SPP`, `⊕P^A = ⊕P`, `PP^A = PP`, and `C=P^A = C=P`. -/
theorem kst92_SPP_low_for_SPP_and_ParityP {ℬ : GapPBasis} (A : Word → Prop) (hA : InSPP ℬ A) :
    InSPPOracle ℬ A = InSPP ℬ ∧ InParityPOracle ℬ A = InParityP ℬ ∧
      InPPOracle ℬ A = InPP ℬ ∧ InCEqPOracle ℬ A = InCEqP ℬ := by
  have hSPP : InSPPOracle ℬ A = InSPP ℬ := by
    funext L
    apply propext
    exact ⟨fun ⟨g, hg, hSpec⟩ => ⟨g, kst92_SPP_low_for_GapP hA hg, hSpec⟩, inSPP_subset_inSPPOracle⟩
  have hPar : InParityPOracle ℬ A = InParityP ℬ := by
    funext L
    apply propext
    exact ⟨fun ⟨g, hg, hSpec⟩ => ⟨g, kst92_SPP_low_for_GapP hA hg, hSpec⟩,
      inParityP_subset_inParityPOracle⟩
  exact ⟨hSPP, hPar, kst92_LWPP_low_for_PP (inSPP_subset_inLWPP hA),
    kst92_LWPP_low_for_CEqP (inSPP_subset_inLWPP hA)⟩

/-- **KST92 Main Theorem — Graph Isomorphism Is Low for `PP` and `C=P` (`kst92_gi_low_for_PP_and_CEqP`):**
`PP^{GI} = PP`, `C=P^{GI} = C=P`, and `LWPP^{GI} = LWPP`. -/
theorem kst92_gi_low_for_PP_and_CEqP {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InPPOracle ℬ giLang = InPP ℬ ∧ InCEqPOracle ℬ giLang = InCEqP ℬ ∧
      InLWPPOracle ℬ giLang = InLWPP ℬ :=
  kst92_LWPP_low_for_PP_and_CEqP giLang (kst92_gi_in_LWPP hG).1

/-- **KST92 Main Theorem — Graph Automorphism Is Low for `SPP`, `⊕P`, `PP`, and `C=P`:**
`SPP^{GA} = SPP`, `⊕P^{GA} = ⊕P`, `PP^{GA} = PP`, and `C=P^{GA} = C=P`. -/
theorem kst92_ga_low_for_counting_classes {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InSPPOracle ℬ gaLang = InSPP ℬ ∧ InParityPOracle ℬ gaLang = InParityP ℬ ∧
      InPPOracle ℬ gaLang = InPP ℬ ∧ InCEqPOracle ℬ gaLang = InCEqP ℬ :=
  kst92_SPP_low_for_SPP_and_ParityP gaLang (kst92_ga_and_coga_in_SPP hG).1

/-- **Flagship Theorem 2 — `NP`-Completeness Barrier (`kst92_gi_turing_hard_collapses_np_low_pp`):**
If any language `L` polynomial-time Turing-reduces to `GI` (`L ≤_T^p GI`), then `L ∈ LWPP`,
`PP^L = PP`, and `C=P^L = C=P`. In particular, if every language in a class `𝒞` (such as `NP`)
Turing-reduces to `GI`, then `𝒞 ⊆ LWPP` and every `L ∈ 𝒞` is low for both `PP` and `C=P`. -/
theorem kst92_gi_turing_hard_collapses_np_low_pp {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ)
    (𝒞 : (Word → Prop) → Prop) (hHard : ∀ L, 𝒞 L → PolyTuringRed ℬ L giLang) :
    ∀ L, 𝒞 L →
      InLWPP ℬ L ∧ InPPOracle ℬ L = InPP ℬ ∧ InCEqPOracle ℬ L = InCEqP ℬ := by
  intro L hLC
  have hLWPPOracle : InLWPPOracle ℬ giLang L :=
    (polyTuringRed_subset_inLWPPOracle (hHard L hLC)).2
  have hL : InLWPP ℬ L := by
    have hEq := (kst92_gi_low_for_PP_and_CEqP hG).2.2
    exact (congrFun hEq L).mp hLWPPOracle
  exact ⟨hL, kst92_LWPP_low_for_PP hL, kst92_LWPP_low_for_CEqP hL⟩

/-! ## Section 4: Sharpness Counterexamples and Concrete `decide` Witnesses -/

/-- The edgeless (empty) simple graph on `n` vertices. -/
def emptyGraph (n : ℕ) : Graph n where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  loopless := fun _ => rfl

/-- The complete graph `K_n` on `n` vertices. -/
def completeGraph (n : ℕ) : Graph n where
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by
    by_cases h : u = v <;> simp [h, eq_comm]
  loopless := fun u => by simp

/-- The 3-vertex graph with a single edge `{0, 1}`. -/
def singleEdge3 : Graph 3 where
  adj u v := (u == 0 && v == 1) || (u == 1 && v == 0)
  symm := by decide
  loopless := by decide

/-- The 3-vertex path `0 - 1 - 2` (`P_3`). -/
def path3 : Graph 3 where
  adj u v :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1)
  symm := by decide
  loopless := by decide

/-- An isomorphic relabeling `0 - 2 - 1` of `P_3` with a distinct adjacency matrix. -/
def path3Alt : Graph 3 where
  adj u v :=
    (u == 0 && v == 2) || (u == 2 && v == 0) ||
    (u == 2 && v == 1) || (u == 1 && v == 2)
  symm := by decide
  loopless := by decide

/-- **Sharpness Theorem 1 (`raw_iso_count_varies_on_n3`):**
On `n = 3` vertices, both `(E_3, E_3)` and `(singleEdge3, singleEdge3)` are isomorphic pairs of
equal input length (`2 * 3² = 18` bits), yet `|Iso(E_3, E_3)| = 6` whereas
`|Iso(singleEdge3, singleEdge3)| = 2` (`6 ≠ 2`). Thus raw `#Iso` is NOT length-uniform and does
NOT place `GI ∈ LWPP` without KST92's stabilizer-orbit normalization! -/
theorem raw_iso_count_varies_on_n3 :
    AreIso (emptyGraph 3) (emptyGraph 3) ∧
      AreIso singleEdge3 singleEdge3 ∧
      (encodeGraphPair (emptyGraph 3) (emptyGraph 3)).length =
        (encodeGraphPair singleEdge3 singleEdge3).length ∧
      (isoSet (emptyGraph 3) (emptyGraph 3)).card = 6 ∧
      (isoSet singleEdge3 singleEdge3).card = 2 ∧
      (isoSet (emptyGraph 3) (emptyGraph 3)).card ≠ (isoSet singleEdge3 singleEdge3).card := by
  decide

/-- **Sharpness Theorem 2 (`even_target_kills_parity`):**
For every `n ≥ 2`, `2 ∣ giTarget n = (n!)^(1 + n(n-1)/2)`, and consequently `giGapFunc G₀ G₁ % 2 = 0`
for ALL `n`-vertex graphs `G₀, G₁` (both isomorphic and non-isomorphic). Hence reducing KST92's
`F_{GI}` modulo `2` yields the identically zero parity function on `n ≥ 2` and cannot directly
place `GI ∈ ⊕P`. -/
theorem even_target_kills_parity {n : ℕ} (hn : 2 ≤ n) :
    2 ∣ giTarget n ∧ ∀ G₀ G₁ : Graph n, giGapFunc G₀ G₁ % 2 = 0 := by
  have h2Fact : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) hn
  have h2Pow : 2 ∣ giTarget n := by
    unfold giTarget
    have hExp : 1 ≤ 1 + n * (n - 1) / 2 := by omega
    exact dvd_pow h2Fact (by omega)
  refine ⟨h2Pow, fun G₀ G₁ => ?_⟩
  by_cases hIso : AreIso G₀ G₁
  · rw [(kst92_gi_gap_exact G₀ G₁).1 hIso]
    obtain ⟨k, hk⟩ := h2Pow
    rw [hk, Nat.cast_mul]
    simp
  · rw [(kst92_gi_gap_exact G₀ G₁).2 hIso]
    simp

/-- Explicit 6-vertex asymmetric (rigid) simple graph: path `0 - 1 - 2 - 3 - 4` together with
vertex `5` adjacent to `{1, 2}`. Vertex degrees are `(1, 3, 3, 2, 1, 2)` and the two degree-1
vertices `0` and `4` have neighbors of distinct degrees (`deg 1 = 3 ≠ 2 = deg 3`), forcing every
automorphism to fix all 6 vertices. -/
def asymmetricGraph6 : Graph 6 where
  adj u v :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 3) || (u == 3 && v == 2) ||
    (u == 3 && v == 4) || (u == 4 && v == 3) ||
    (u == 1 && v == 5) || (u == 5 && v == 1) ||
    (u == 2 && v == 5) || (u == 5 && v == 2)
  symm := by decide
  loopless := by decide

/-- Degree of vertex `u` in `G : Graph n`. -/
def vertexDeg {n : ℕ} (G : Graph n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => G.adj u v = true)).card

/-- Any automorphism `π` of `G` preserves vertex degrees. -/
theorem isAut_preserves_vertexDeg {n : ℕ} {G : Graph n} {π : Equiv.Perm (Fin n)}
    (hAut : IsAut G π) (u : Fin n) : vertexDeg G (π u) = vertexDeg G u := by
  unfold vertexDeg
  refine Finset.card_bij (fun v _ => π.symm v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hAut u (π.symm v)
    rw [π.apply_symm_apply] at h1
    rw [← h1]
    exact hv.2
  · intro v₁ _ v₂ _ hEq
    exact π.symm.injective hEq
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hAut u v]; exact hv.2⟩,
      π.symm_apply_apply v⟩

/-- `asymmetricGraph6` is rigid (`|Aut(asymmetricGraph6)| = 1`), yielding a concrete simple-graph
witness with `rigidGap asymmetricGraph6 = 1` and `gaGap asymmetricGraph6 = 0`. -/
theorem asymmetricGraph6_rigid_and_gap :
    IsRigid asymmetricGraph6 ∧ rigidGap asymmetricGraph6 = 1 ∧ gaGap asymmetricGraph6 = 0 := by
  have hRig : IsRigid asymmetricGraph6 := by
    intro π hAut
    have hDeg := fun u => isAut_preserves_vertexDeg hAut u
    have hDegVals : vertexDeg asymmetricGraph6 0 = 1 ∧ vertexDeg asymmetricGraph6 1 = 3 ∧
        vertexDeg asymmetricGraph6 2 = 3 ∧ vertexDeg asymmetricGraph6 3 = 2 ∧
        vertexDeg asymmetricGraph6 4 = 1 ∧ vertexDeg asymmetricGraph6 5 = 2 := by
      decide
    have hAdj01 : asymmetricGraph6.adj 0 1 = true := by decide
    have hAdj43 : asymmetricGraph6.adj 4 3 = true := by decide
    have hAdj32 : asymmetricGraph6.adj 3 2 = true := by decide
    have hAdj15 : asymmetricGraph6.adj 1 5 = true := by decide
    -- `π 0` has degree 1, so `π 0 ∈ {0, 4}`.
    have hπ0_cases : π 0 = 0 ∨ π 0 = 4 := by
      have hd0 : vertexDeg asymmetricGraph6 (π 0) = 1 := by rw [hDeg 0, hDegVals.1]
      generalize hv : π 0 = v at hd0 ⊢
      fin_cases v <;> simp_all
    -- `π 0 ≠ 4` because `0` is adjacent to degree-3 vertex `1`, while `4`'s unique neighbor is `3` (deg 2).
    have hπ0 : π 0 = 0 := by
      rcases hπ0_cases with h0 | h4
      · exact h0
      · exfalso
        have hAdj' : asymmetricGraph6.adj 4 (π 1) = true := by
          rw [← h4, hAut 0 1, hAdj01]
        have hπ1_eq3 : π 1 = 3 := by
          generalize hv : π 1 = v at hAdj' ⊢
          fin_cases v <;> simp_all [asymmetricGraph6]
        have hd1 : vertexDeg asymmetricGraph6 (π 1) = 3 := by rw [hDeg 1, hDegVals.2.1]
        rw [hπ1_eq3, hDegVals.2.2.2.1] at hd1
        omega
    -- `0`'s unique neighbor is `1`, so `π 1 = 1`.
    have hπ1 : π 1 = 1 := by
      have hAdj' : asymmetricGraph6.adj 0 (π 1) = true := by rw [← hπ0, hAut 0 1, hAdj01]
      generalize hv : π 1 = v at hAdj' ⊢
      fin_cases v <;> simp_all [asymmetricGraph6]
    -- `π 4` has degree 1 and `π 4 ≠ π 0 = 0`, so `π 4 = 4`.
    have hπ4 : π 4 = 4 := by
      have hd4 : vertexDeg asymmetricGraph6 (π 4) = 1 := by rw [hDeg 4, hDegVals.2.2.2.2.1]
      have hne : π 4 ≠ 0 := by
        intro heq
        have := π.injective (heq.trans hπ0.symm)
        exact absurd this (by decide)
      generalize hv : π 4 = v at hd4 hne ⊢
      fin_cases v <;> simp_all
    -- `4`'s unique neighbor is `3`, so `π 3 = 3`.
    have hπ3 : π 3 = 3 := by
      have hAdj' : asymmetricGraph6.adj 4 (π 3) = true := by rw [← hπ4, hAut 4 3, hAdj43]
      generalize hv : π 3 = v at hAdj' ⊢
      fin_cases v <;> simp_all [asymmetricGraph6]
    -- `3`'s neighbors are `{2, 4}` and `π 2 ≠ π 4 = 4`, so `π 2 = 2`.
    have hπ2 : π 2 = 2 := by
      have hAdj' : asymmetricGraph6.adj 3 (π 2) = true := by rw [← hπ3, hAut 3 2, hAdj32]
      have hne : π 2 ≠ 4 := by
        intro heq
        have := π.injective (heq.trans hπ4.symm)
        exact absurd this (by decide)
      generalize hv : π 2 = v at hAdj' hne ⊢
      fin_cases v <;> simp_all [asymmetricGraph6]
    -- `1`'s neighbors are `{0, 2, 5}` and `π 5 ∉ {0, 2}`, so `π 5 = 5`.
    have hπ5 : π 5 = 5 := by
      have hAdj' : asymmetricGraph6.adj 1 (π 5) = true := by rw [← hπ1, hAut 1 5, hAdj15]
      have hne0 : π 5 ≠ 0 := fun heq => absurd (π.injective (heq.trans hπ0.symm)) (by decide)
      have hne2 : π 5 ≠ 2 := fun heq => absurd (π.injective (heq.trans hπ2.symm)) (by decide)
      generalize hv : π 5 = v at hAdj' hne0 hne2 ⊢
      fin_cases v <;> simp_all [asymmetricGraph6]
    apply Equiv.ext
    intro u
    fin_cases u <;> assumption
  exact ⟨hRig, kst92_rigidGap_eq_one_of_rigid asymmetricGraph6 hRig,
    (kst92_gaGap_dichotomy asymmetricGraph6).2 hRig⟩

/-- Concrete directed graph on `Fin n` (for small `n = 3` rigid vs. non-rigid `decide` witnesses). -/
structure Digraph (n : ℕ) where
  -- Directed adjacency predicate `adj u v = true` iff `(u, v)` is a directed arc.
  adj : Fin n → Fin n → Bool

/-- Automorphism set of a directed graph `D : Digraph n`. -/
def digraphAutSet {n : ℕ} (D : Digraph n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π => ∀ u v : Fin n, D.adj (π u) (π v) = D.adj u v)

/-- Pointwise stabilizer of a directed graph `D : Digraph n`. -/
def digraphAutStab {n : ℕ} (D : Digraph n) (i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (digraphAutSet D).filter (fun π => ∀ k : Fin n, k.val < i → π k = k)

/-- Transporter coset of a directed graph `D : Digraph n`. -/
def digraphAutTrans {n : ℕ} (D : Digraph n) (i j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  (digraphAutStab D i.val).filter (fun π => π i = j)

/-- KST92 rigidity indicator evaluated on a directed graph `D : Digraph n`. -/
def digraphRigidGap {n : ℕ} (D : Digraph n) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ upperVertices n i,
    (((digraphAutStab D (i.val + 1)).card : ℤ) - ((digraphAutTrans D i j).card : ℤ))

/-- The rigid 3-vertex transitive tournament `0 → 1, 1 → 2, 0 → 2` (`|Aut| = 1`). -/
def transitiveTournament3 : Digraph 3 where
  adj u v := decide (u.val < v.val)

/-- The non-rigid 3-vertex directed cycle `0 → 1 → 2 → 0` (`|Aut| = 3`). -/
def cyclicTournament3 : Digraph 3 where
  adj u v := (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

/-- **Executable `decide` Witnesses (`kst92_decide_witnesses`):**
Kernel-checked `decide` evaluations verifying:
1. Rigid `n = 1` simple graph `K_1` (`rigidGap = 1`, `gaGap = 0`, `giGapFunc = M(1) = 1`);
2. Non-rigid `n = 3` simple graphs `K_3` and `P_3` (`rigidGap = 0`, `gaGap = 1`);
3. Exact `F_{GI} = M(3) = 1296` on isomorphic pairs `(K_3, K_3)` and `(P_3, path3Alt)` (distinct
   adjacency matrices!), and `F_{GI} = 0` on non-isomorphic pairs `(P_3, K_3)` and `(e_3, E_3)`;
4. Rigid vs. non-rigid `n = 3` tournaments (`digraphRigidGap = 1` vs. `0`). -/
theorem kst92_decide_witnesses :
    (rigidGap (emptyGraph 1) = 1 ∧ gaGap (emptyGraph 1) = 0 ∧
      giGapFunc (emptyGraph 1) (emptyGraph 1) = (giTarget 1 : ℤ)) ∧
    (rigidGap (completeGraph 3) = 0 ∧ gaGap (completeGraph 3) = 1 ∧
      rigidGap path3 = 0 ∧ gaGap path3 = 1) ∧
    (giTarget 3 = 1296 ∧
      giGapFunc (completeGraph 3) (completeGraph 3) = (giTarget 3 : ℤ) ∧
      giGapFunc path3 path3Alt = (giTarget 3 : ℤ) ∧
      giGapFunc path3 (completeGraph 3) = 0 ∧
      giGapFunc singleEdge3 (emptyGraph 3) = 0) ∧
    ((digraphAutSet transitiveTournament3).card = 1 ∧
      digraphRigidGap transitiveTournament3 = 1 ∧
      (digraphAutSet cyclicTournament3).card = 3 ∧
      digraphRigidGap cyclicTournament3 = 0) := by
  decide

end PNP.KST92
