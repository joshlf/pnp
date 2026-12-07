/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABRWAlgebraicGeneratorLowerBound

/-!
# Universal All-Field Expander `NW` Generator Lower Bounds & Prime-Field Incomparability

Extends `PNP.ABRWAlgebraicGeneratorLowerBound` from characteristic-`≠ 2` linear generators to
universal characteristic-independent lower bounds across **every** field `[Field F]` for
Polynomial Calculus (`PC_F`), Polynomial Calculus Resolution (`PCR_F`), and Algebraic
Nullstellensatz (`AlgNS_F`) (Alekhnovich–Ben-Sasson–Razborov–Wigderson, *FOCS 2000* /
*SIAM J. Comput.* 34(1):67–88, 2004, `doi:10.1137/S0097539701389944`; Alekhnovich–Razborov,
*FOCS 2001* / *Proc. Steklov Inst. Math.* 242:18–35, 2003; Razborov, *Ann. Math.*
181(2):415–472, 2015, `doi:10.4007/annals.2015.181.2.1`):

1. **Characteristic-`≠ 3` Exponential Lower Bounds for `nwMod3MaskedGen` (`Section 1`):**
   - For `(3 : F) ≠ 0`, instantiates `evalAlgPureList_partition` on `mod3MaskedBaseCircuit 8`
     in `ZModGroupAlg (OmegaExt F) 3 (n + 8)` to establish `Ω(n)` degree, `2^{Ω(n)}` monomial
     size, and `HardFor` across `PC_F`, `PCR_F`, and `AlgNS_F`.

2. **Universal All-Field `nwAllFieldGen` Lower Bounds & Prime-Field Incomparability (`Section 2`):**
   - Unifies `(2 : F) ≠ 0` (`Mod_2` branch) and `(2 : F) = 0` (`(3 : F) ≠ 0`, `Mod_3` branch)
     on the multiplexed circuit `nwAllFieldCircuit n` to establish a single field-independent
     constant `C ≥ 1` with `n / C < π.deg` and `2 ^ (n / C) ≤ π.size` in `PCR_F` for
     **every `[Field F]`**, `HardFor` across all fields for `PC_F`, `PCR_F`, and `AlgNS_F`,
     and `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}` incomparability.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABRWAllFieldGeneratorLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finsetElems finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec
  wordToFinVec_finVecToWord mem_finsetElems nodup_length_le_of_subset)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.DAGResolutionWidthSize (xorList)
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore
open PNP.ExpanderNWGeneratorTauCore
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff
open PNP.AlgebraicProofSimulations
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ABRWAlgebraicGeneratorLowerBound

/-! ## Section 1: Characteristic-`≠ 3` Exponential Lower Bounds for `nwMod3MaskedGen` -/

private theorem cosetROp_finset_sum {K_alg α : Type} [CommRing K_alg] {q m k K : Nat} [NeZero q]
    (M : F2Matrix m k) (b : Fin m → ZMod q) (ζPow : ZMod q → K_alg)
    (s : Finset α) (f : α → ZModGroupAlg K_alg q k) :
    cosetROp M b ζPow K (∑ a ∈ s, f a) = ∑ a ∈ s, cosetROp M b ζPow K (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact cosetROp_zero _ _ _ _
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cosetROp_add, ih]

private theorem algSupportWtLe_zero {K_alg : Type} [CommRing K_alg] {q k : Nat} [NeZero q] (W : Nat) :
    ZModGroupAlg.algSupportWtLe W (0 : ZModGroupAlg K_alg q k) := fun _ h => absurd rfl h

private theorem algSupportWtLe_one {K_alg : Type} [CommRing K_alg] {q k : Nat} [NeZero q] (W : Nat) :
    ZModGroupAlg.algSupportWtLe W (1 : ZModGroupAlg K_alg q k) := fun u hu => by
  rw [ZModGroupAlg.coeff_one] at hu; by_cases h0 : u = 0
  · subst h0; simp [zmodWt]
  · simp [h0] at hu

private theorem algSupportWtLe_one_sub {K_alg : Type} [CommRing K_alg] {q k W : Nat} [NeZero q]
    {x : ZModGroupAlg K_alg q k} (hx : ZModGroupAlg.algSupportWtLe W x) :
    ZModGroupAlg.algSupportWtLe W (1 - x) := fun u hu => by
  rw [ZModGroupAlg.coeff_sub, ZModGroupAlg.coeff_one] at hu
  by_cases h0 : u = 0
  · subst h0; simp [zmodWt]
  · simp only [h0, ↓reduceIte, zero_sub, neg_ne_zero] at hu; exact hx u hu

private theorem nwMultiCircuit_outputs_getElem {d m : Nat} (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (i : Fin m) (q : Fin C.outputs.length) :
    let G := nwMultiCircuit d wireMap C
    G.outputs[i.val * C.outputs.length + q.val]'(by
      rw [(nwMultiCircuit_size d wireMap C).2.1]; exact ProofComplexityGenerators.block_lt i.isLt q.isLt) =
      i.val * C.gates.length + C.outputs[q.val] := by
  have hk_len : ∀ l : List (Fin m),
      (l.flatMap fun k => C.outputs.map fun o => k.val * C.gates.length + o).length =
        l.length * C.outputs.length := fun l => by
    induction l with
    | nil => simp
    | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul]; omega
  have hsplit : ∀ (l : List (Fin m)) (a : Nat) (ha : a < l.length) (b : Nat) (hb : b < C.outputs.length),
      let fl := l.flatMap fun k => C.outputs.map fun o => k.val * C.gates.length + o
      fl[a * C.outputs.length + b]'(by rw [hk_len]; exact ProofComplexityGenerators.block_lt ha hb) =
        (l[a]'ha).val * C.gates.length + C.outputs[b]'hb := fun l => by
    induction l with
    | nil => intro _ ha; exact absurd ha (Nat.not_lt_zero _)
    | cons k ks ih =>
        intro a ha b hb; dsimp only
        cases a with
        | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
            rw [List.getElem_append_left (by simp [hb]), List.getElem_map]; rfl
        | succ a' =>
            have ha' : a' < ks.length := Nat.lt_of_succ_lt_succ ha
            have hhd : (C.outputs.map fun o => k.val * C.gates.length + o).length = C.outputs.length :=
              List.length_map _
            simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by rw [hhd, Nat.succ_mul]; omega)]
            simp only [hhd, show (a' + 1) * C.outputs.length + b - C.outputs.length =
              a' * C.outputs.length + b by rw [Nat.succ_mul]; omega]
            exact ih a' ha' b hb
  simpa [nwMultiCircuit, List.getElem_finRange] using
    hsplit (List.finRange m) i.val (by rw [List.length_finRange]; exact i.isLt) q.val q.isLt

private theorem mod3Idemp_algSupportOn {F : Type} [Field F] {k : Nat}
    {S : Finset (Fin k)} {col : Fin k} (hcol : col ∈ S) (t : ZMod 3) :
    algSupportOn S (mod3Idemp F col t) := by
  have hterm : ∀ s : ZMod 3, algSupportOn S (mod3IdempCoeff F t s •
      (ZModGroupAlg.basis (zmodUnitVec col s) : ZModGroupAlg (OmegaExt F) 3 k)) :=
    fun s => algSupportOn_smul S _ (algSupportOn_unitVec hcol s)
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  dsimp only [mod3Idemp]
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact algSupportOn_add S (hterm 0) (algSupportOn_add S (hterm 1) (hterm 2))

private theorem mod3_row_atom_wt_and_shift {F : Type} [Field F] {k : Nat}
    (S : Finset (Fin k)) (hcard : S.card = 8) (colAt : Fin 8 → Fin k)
    (hcol : ∀ j : Fin 8, colAt j ∈ S) (σ : Fin 8 → ZMod 3) :
    let P := ∏ j : Fin 8, mod3Idemp F (colAt j) (σ j)
    ZModGroupAlg.algSupportWtLe 8 P ∧
      (∏ j : Fin 8, (ZModGroupAlg.basis (zmodUnitVec (colAt j) (1 : ZMod 3)) :
        ZModGroupAlg (OmegaExt F) 3 k)) * P =
        OmegaExt.omegaZModPow F (∑ j : Fin 8, σ j) • P := by
  intro P
  have hsup : algSupportOn S P := by
    have hprod : ∀ s : Finset (Fin 8), algSupportOn S (∏ j ∈ s, mod3Idemp F (colAt j) (σ j)) := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact algSupportOn_one S
      | @insert j s' hj ih =>
          rw [Finset.prod_insert hj]; exact algSupportOn_mul S (mod3Idemp_algSupportOn (hcol j) _) ih
    exact hprod Finset.univ
  have hwt := algSupportOn_imp_wt S hsup; rw [hcard] at hwt; refine ⟨hwt, ?_⟩
  dsimp only [P]; rw [← Finset.prod_mul_distrib]
  have heig : (∏ j : Fin 8, ZModGroupAlg.basis (zmodUnitVec (colAt j) (1 : ZMod 3)) * mod3Idemp F (colAt j) (σ j)) =
      ∏ j : Fin 8, OmegaExt.omegaZModPow F (σ j) • mod3Idemp F (colAt j) (σ j) :=
    Finset.prod_congr rfl fun j _ => by rw [basis_unitVec_mul_mod3Idemp, one_mul]
  have hprod_smul : ∀ (s : Finset (Fin 8)) (c : Fin 8 → OmegaExt F) (a : Fin 8 → ZModGroupAlg (OmegaExt F) 3 k),
      (∏ j ∈ s, c j • a j) = (∏ j ∈ s, c j) • (∏ j ∈ s, a j) := fun s c a => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s' hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, ih,
          ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
  have hpow_sum : (∏ j : Fin 8, OmegaExt.omegaZModPow F (σ j)) = OmegaExt.omegaZModPow F (∑ j : Fin 8, σ j) := by
    have hgen : ∀ s : Finset (Fin 8),
        (∏ j ∈ s, OmegaExt.omegaZModPow F (σ j)) = OmegaExt.omegaZModPow F (∑ j ∈ s, σ j) := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp [OmegaExt.omegaZModPow_zero]
      | @insert j s' hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, OmegaExt.omegaZModPow_add]
    exact hgen Finset.univ
  rw [heig, hprod_smul, hpow_sum]

private noncomputable def mod3GenInVal (F : Type) [Field F] {m : Nat} (k : Nat)
    (mask : Fin m → Bool) (idx : Nat) : ZModGroupAlg (OmegaExt F) 3 k :=
  if h : idx < 2 * k then mod3Idemp F ⟨idx / 2, by omega⟩ (if idx % 2 = 0 then 1 else 2)
  else if h2 : idx < 2 * k + m then if mask ⟨idx - 2 * k, by omega⟩ then 1 else 0 else 0

private theorem mod3GenInVal_idemp {F : Type} [Field F] (h3 : (3 : F) ≠ 0) {m : Nat} (k : Nat)
    (mask : Fin m → Bool) (idx : Nat) : mod3GenInVal F k mask idx ^ 2 = mod3GenInVal F k mask idx := by
  dsimp only [mod3GenInVal]
  by_cases h1 : idx < 2 * k
  · simp only [h1, ↓reduceDIte]
    rw [pow_two, mod3Idemp_mul h3]; simp only [↓reduceIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : idx < 2 * k + m
    · simp only [h2, ↓reduceDIte]
      cases mask ⟨idx - 2 * k, by omega⟩ <;> simp
    · simp only [h2, ↓reduceDIte]; ring

private theorem mod3MaskedCircuit_col_at {m k : Nat} (A : F2Matrix m k) (hwt : HasExactRowWeight A 8)
    (i : Fin m) {idx : Nat} (hidx : idx < 16) :
    let rs := rowSupport A i; let col := rs[idx / 2]'(by dsimp only [rs]; rw [hwt i]; omega)
    col ∈ matrixSetSystem A i ∧
    mod3MaskedWireMap A 8 i idx = if idx % 2 = 0 then 2 * col.val else 2 * col.val + 1 := by
  have hilt : idx / 2 < (rowSupport A i).length := by rw [hwt i]; omega
  refine ⟨mem_finsetElems.mp (by rw [finsetElems_matrixSetSystem]; exact List.getElem_mem hilt), ?_⟩
  dsimp only [mod3MaskedWireMap]
  simp only [show idx < 2 * 8 by omega, ↓reduceIte]; rw [List.getElem?_eq_getElem hilt]

private theorem mod3GenInVal_row_supportOn {F : Type} [Field F] {m k : Nat} (A : F2Matrix m k)
    (hwt : HasExactRowWeight A 8) (mask : Fin m → Bool) (i : Fin m) (idx : Nat) :
    algSupportOn (matrixSetSystem A i) (mod3GenInVal F k mask (mod3MaskedWireMap A 8 i idx)) := by
  by_cases hidx : idx < 16
  · obtain ⟨hmem, hmap⟩ := mod3MaskedCircuit_col_at A hwt i hidx
    let rs := rowSupport A i
    let col : Fin k := rs[idx / 2]'(by dsimp only [rs]; rw [hwt i]; omega)
    have hmem' : col ∈ matrixSetSystem A i := hmem
    have hmap' : mod3MaskedWireMap A 8 i idx =
        if idx % 2 = 0 then 2 * col.val else 2 * col.val + 1 := hmap
    rw [hmap']; dsimp only [mod3GenInVal]
    by_cases he : idx % 2 = 0
    · simp only [he, ↓reduceIte, show 2 * col.val < 2 * k by have := col.isLt; omega, ↓reduceDIte,
        show (2 * col.val) % 2 = 0 by omega]
      have hfin : (⟨2 * col.val / 2, by have := col.isLt; omega⟩ : Fin k) = col :=
        Fin.ext (show 2 * col.val / 2 = col.val by omega)
      rw [hfin]; exact mod3Idemp_algSupportOn hmem' 1
    · simp only [he, ↓reduceIte, show 2 * col.val + 1 < 2 * k by have := col.isLt; omega, ↓reduceDIte,
        show ¬ (2 * col.val + 1) % 2 = 0 by omega]
      have hfin : (⟨(2 * col.val + 1) / 2, by have := col.isLt; omega⟩ : Fin k) = col :=
        Fin.ext (show (2 * col.val + 1) / 2 = col.val by omega)
      rw [hfin]; exact mod3Idemp_algSupportOn hmem' 2
  · dsimp only [mod3MaskedWireMap, mod3GenInVal]
    by_cases heq : idx = 16
    · subst heq
      simp only [show ¬ (16 : Nat) < 2 * 8 by decide, show (16 : Nat) = 2 * 8 by decide, ↓reduceIte,
        show ¬ 2 * k + i.val < 2 * k by omega, show 2 * k + i.val < 2 * k + m by omega, ↓reduceDIte]
      by_cases hm : mask ⟨2 * k + i.val - 2 * k, by omega⟩ = true
      · simp only [hm, ↓reduceIte]; exact algSupportOn_one _
      · simp only [hm, ↓reduceIte]; exact algSupportOn_zero _
    · simp only [show ¬ idx < 2 * 8 by omega, show idx ≠ 2 * 8 by omega, ↓reduceIte,
        show ¬ 2 * k + m < 2 * k by omega, Nat.lt_irrefl, ↓reduceDIte]
      exact algSupportOn_zero _

private theorem nwCircuit_block_wt {K_alg : Type} [CommRing K_alg] {q m k_m k W : Nat} [NeZero q]
    (d : Nat) (M : F2Matrix m k_m) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hpure : IsPureCircuit C) (hpos : 0 < C.gates.length)
    (inVal : Nat → ZModGroupAlg K_alg q k)
    (S : Fin m → Finset (Fin k)) (hSc : ∀ i, (S i).card ≤ W)
    (hloc : ∀ (i : Fin m) (idx : Nat), algSupportOn (S i) (inVal (nwInputMap d (matrixSetSystem M) i.val idx)))
    {r₀ : Nat} (hr₀ : r₀ < (nwCircuit d (matrixSetSystem M) C).gates.length) :
    ZModGroupAlg.algSupportWtLe W
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwCircuit d (matrixSetSystem M) C).gates []).getD r₀ 0) := by
  have hg_len : (nwCircuit d (matrixSetSystem M) C).gates.length = m * C.gates.length :=
    (nwGen_circuit_size_poly d (matrixSetSystem M) C).2.2
  have hr_mul : r₀ < m * C.gates.length := by rw [← hg_len]; exact hr₀
  let i : Fin m := ⟨r₀ / C.gates.length, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hr_mul)⟩
  have hbl := evalAlgPureList_nwGates (R := ZModGroupAlg K_alg q k) d (matrixSetSystem M)
    C hwf hpure inVal m (le_refl m)
  have hrm : r₀ % C.gates.length < C.gates.length := Nat.mod_lt r₀ hpos
  have hqr : i.val * C.gates.length + r₀ % C.gates.length = r₀ := by
    dsimp only [i]; rw [Nat.mul_comm]; exact Nat.div_add_mod r₀ C.gates.length
  have heq : (evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwCircuit d (matrixSetSystem M) C).gates []).getD r₀ 0 =
      (evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ nwInputMap d (matrixSetSystem M) i.val)
        C.gates []).getD (r₀ % C.gates.length) 0 := by
    have h2 := hbl.2 i.val (r₀ % C.gates.length) i.isLt hrm
    rw [hqr] at h2; exact h2
  have hsup := evalAlgPureList_supportOn (S i) _ (hloc i) C.gates [] (fun _ h => nomatch h)
  have hlen : r₀ % C.gates.length < (evalAlgPureList (ZModGroupAlg K_alg q k)
      (inVal ∘ nwInputMap d (matrixSetSystem M) i.val) C.gates []).length := by
    rw [evalAlgPureList_length, List.length_nil, Nat.zero_add]; exact hrm
  have hsup_elt : algSupportOn (S i)
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwCircuit d (matrixSetSystem M) C).gates []).getD r₀ 0) := by
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact hsup _ (List.getElem_mem hlen)
  have hwt := algSupportOn_imp_wt (S i) hsup_elt
  exact fun u hu => le_trans (hwt u hu) (hSc i)

private theorem nwXor_block_wt {K_alg : Type} [CommRing K_alg] {q m k_m k W : Nat} [NeZero q]
    (M : F2Matrix m k_m) (inVal : Nat → ZModGroupAlg K_alg q k)
    (S : Fin m → Finset (Fin k)) (hSc : ∀ i, (S i).card ≤ W)
    (hloc : ∀ (i : Fin m) (idx : Nat), algSupportOn (S i) (inVal (nwInputMap 8 (matrixSetSystem M) i.val idx)))
    {r₀ : Nat} (hr₀ : r₀ < (nwXorCircuit 8 M).gates.length) :
    ZModGroupAlg.algSupportWtLe W
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwXorCircuit 8 M).gates []).getD r₀ 0) :=
  nwCircuit_block_wt 8 M (xorCircuit 8) (xorCircuit_wf 8) (xorCircuit_pure 8) (by decide)
    inVal S hSc hloc hr₀

private theorem nwMultiCircuit_block_wt {K_alg : Type} [CommRing K_alg] {q m d k W : Nat} [NeZero q]
    (wireMap : Fin m → Nat → Nat) (C : MultiOutputCircuit)
    (hwf : C.WellFormed) (hpure : C.IsPure) (hpos : 0 < C.gates.length)
    (inVal : Nat → ZModGroupAlg K_alg q k)
    (S : Fin m → Finset (Fin k)) (hSc : ∀ i, (S i).card ≤ W)
    (hloc : ∀ (i : Fin m) (idx : Nat), algSupportOn (S i) (inVal (wireMap i idx)))
    {r₀ : Nat} (hr₀ : r₀ < (nwMultiCircuit d wireMap C).gates.length) :
    ZModGroupAlg.algSupportWtLe W
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwMultiCircuit d wireMap C).gates []).getD r₀ 0) := by
  have hg_len : (nwMultiCircuit d wireMap C).gates.length = m * C.gates.length :=
    (nwMultiCircuit_size d wireMap C).2.2
  have hr_mul : r₀ < m * C.gates.length := by rw [← hg_len]; exact hr₀
  let i : Fin m := ⟨r₀ / C.gates.length, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hr_mul)⟩
  have hbl := evalAlgPureList_nwMultiGates (R := ZModGroupAlg K_alg q k) wireMap
    C hwf hpure inVal m (le_refl m)
  have hrm : r₀ % C.gates.length < C.gates.length := Nat.mod_lt r₀ hpos
  have hqr : i.val * C.gates.length + r₀ % C.gates.length = r₀ := by
    dsimp only [i]; rw [Nat.mul_comm]; exact Nat.div_add_mod r₀ C.gates.length
  have heq : (evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwMultiCircuit d wireMap C).gates []).getD r₀ 0 =
      (evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ wireMap i)
        C.gates []).getD (r₀ % C.gates.length) 0 := by
    have h2 := hbl.2 i.val i.isLt i.isLt (r₀ % C.gates.length) hrm
    rw [hqr] at h2; exact h2
  have hsup := evalAlgPureList_supportOn (S i) _ (hloc i) C.gates [] (fun _ h => nomatch h)
  have hlen : r₀ % C.gates.length < (evalAlgPureList (ZModGroupAlg K_alg q k)
      (inVal ∘ wireMap i) C.gates []).length := by
    rw [evalAlgPureList_length, List.length_nil, Nat.zero_add]; exact hrm
  have hsup_elt : algSupportOn (S i)
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwMultiCircuit d wireMap C).gates []).getD r₀ 0) := by
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact hsup _ (List.getElem_mem hlen)
  have hwt := algSupportOn_imp_wt (S i) hsup_elt
  exact fun u hu => le_trans (hwt u hu) (hSc i)

private theorem nwMod3_block_wt {K_alg : Type} [CommRing K_alg] {q m k_a k W : Nat} [NeZero q]
    (A : F2Matrix m k_a) (inVal : Nat → ZModGroupAlg K_alg q k)
    (S : Fin m → Finset (Fin k)) (hSc : ∀ i, (S i).card ≤ W)
    (hloc : ∀ (i : Fin m) (idx : Nat), algSupportOn (S i) (inVal (mod3MaskedWireMap A 8 i idx)))
    {r₀ : Nat} (hr₀ : r₀ < (nwMod3MaskedCircuit 8 A).gates.length) :
    ZModGroupAlg.algSupportWtLe W
      ((evalAlgPureList (ZModGroupAlg K_alg q k) inVal (nwMod3MaskedCircuit 8 A).gates []).getD r₀ 0) :=
  nwMultiCircuit_block_wt (d := 2 * k_a + m) (mod3MaskedWireMap A 8) (mod3MaskedBaseCircuit 8)
    (mod3MaskedBaseCircuit_wf 8) (mod3MaskedBaseCircuit_pure 8)
    (by rw [mod3MaskedBaseCircuit_gates_length]; decide) inVal S hSc hloc hr₀

private theorem nwMod3MaskedCircuit_out_val_kill {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {m k r K : Nat} (A : F2Matrix m k) (hexp : IsBoundaryExpander A r 2)
    (hwt : HasExactRowWeight A 8) (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (h16 : 16 < K)
    (b : Word) (t : Nat) (ht : t < 2 * m) :
    let inVal := mod3GenInVal F k (maskOfWord (m := m) b)
    let vals := evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k) inVal (nwMod3MaskedCircuit 8 A).gates []
    let outIdx := (nwMod3MaskedCircuit 8 A).outputs[t]'(by rw [(nwMod3MaskedCircuit_size 8 A).2.1]; exact ht)
    cosetROp A (rhsOfWord (m := m) b) (OmegaExt.omegaZModPow F) K
      (if lookup b t then 1 - vals.getD outIdx 0 else vals.getD outIdx 0) = 0 := by
  intro inVal vals outIdx
  let i : Fin m := ⟨t / 2, by omega⟩; let q : Fin 2 := ⟨t % 2, by omega⟩
  have hq_lt : q.val < (mod3MaskedBaseCircuit 8).outputs.length := by simp [mod3MaskedBaseCircuit]; omega
  let locIn : Nat → ZModGroupAlg (OmegaExt F) 3 k := inVal ∘ mod3MaskedWireMap A 8 i
  let rs := rowSupport A i
  let colAt : Fin 8 → Fin k := fun a => rs[a.val]'(by dsimp only [rs]; rw [hwt i]; exact a.isLt)
  let P : (Fin 8 → ZMod 3) → ZModGroupAlg (OmegaExt F) 3 k := fun σ => ∏ a : Fin 8, mod3Idemp F (colAt a) (σ a)
  have hP_sum1 : (∑ σ : Fin 8 → ZMod 3, P σ) = 1 := by
    calc (∑ σ : Fin 8 → ZMod 3, P σ) = ∏ a : Fin 8, ∑ s : ZMod 3, mod3Idemp F (colAt a) s :=
          (Fintype.prod_sum fun a (s : ZMod 3) => mod3Idemp F (colAt a) s).symm
      _ = ∏ _a : Fin 8, (1 : ZModGroupAlg (OmegaExt F) 3 k) := Finset.prod_congr rfl fun a _ => by
          have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
          rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]
          exact mod3Idemp_sum_eq_one h3 (colAt a)
      _ = 1 := Finset.prod_const_one
  let bitVal : (Fin 8 → ZMod 3) → Nat → Bool := fun σ idx =>
    if h : idx < 16 then
      if idx % 2 = 0 then (encodeZMod3Pair (σ ⟨idx / 2, by omega⟩)).1
      else (encodeZMod3Pair (σ ⟨idx / 2, by omega⟩)).2
    else if idx = 16 then maskOfWord (m := m) b i else false
  let wordOf : (Fin 8 → ZMod 3) → Word := fun σ => finVecToWord (fun idx : Fin 17 => bitVal σ idx.val)
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hin_loc : ∀ (σ : Fin 8 → ZMod 3) (idx : Nat),
      locIn idx * P σ = if bitVal σ idx then P σ else 0 := fun σ idx => by
    by_cases hidx : idx < 16
    · let a : Fin 8 := ⟨idx / 2, by omega⟩
      obtain ⟨_, hmap⟩ := mod3MaskedCircuit_col_at A hwt i hidx
      have hmap' : mod3MaskedWireMap A 8 i idx =
          if idx % 2 = 0 then 2 * (colAt a).val else 2 * (colAt a).val + 1 := hmap
      have hloc : locIn idx = mod3Idemp F (colAt a) (if idx % 2 = 0 then 1 else 2) := by
        dsimp only [locIn, Function.comp_apply]; rw [hmap']; dsimp only [inVal, mod3GenInVal]
        by_cases he : idx % 2 = 0
        · simp only [he, ↓reduceIte, show 2 * (colAt a).val < 2 * k by have := (colAt a).isLt; omega, ↓reduceDIte,
            show (2 * (colAt a).val) % 2 = 0 by omega]
          exact congrArg (mod3Idemp F · 1) (Fin.ext (show 2 * (colAt a).val / 2 = (colAt a).val by omega))
        · simp only [he, ↓reduceIte, show 2 * (colAt a).val + 1 < 2 * k by have := (colAt a).isLt; omega, ↓reduceDIte,
            show ¬ (2 * (colAt a).val + 1) % 2 = 0 by omega]
          exact congrArg (mod3Idemp F · 2) (Fin.ext (show (2 * (colAt a).val + 1) / 2 = (colAt a).val by omega))
      rw [hloc]
      conv_lhs => rw [show P σ = ∏ x : Fin 8, mod3Idemp F (colAt x) (σ x) from rfl]
      rw [← Finset.mul_prod_erase Finset.univ (fun x => mod3Idemp F (colAt x) (σ x)) (Finset.mem_univ a),
        ← mul_assoc, mod3Idemp_mul h3]
      have her := Finset.mul_prod_erase Finset.univ (fun x => mod3Idemp F (colAt x) (σ x)) (Finset.mem_univ a)
      dsimp only [bitVal]; simp only [hidx, ↓reduceDIte]
      change (if (if idx % 2 = 0 then (1 : ZMod 3) else 2) = σ a then mod3Idemp F (colAt a) (σ a) else 0) *
          ∏ x ∈ Finset.univ.erase a, mod3Idemp F (colAt x) (σ x) =
        if (if idx % 2 = 0 then (encodeZMod3Pair (σ a)).1 else (encodeZMod3Pair (σ a)).2) then P σ else 0
      rcases hz3 (σ a) with hsa | hsa | hsa <;> by_cases he : idx % 2 = 0 <;>
        simp only [he, hsa, ↓reduceIte, encodeZMod3Pair, show (1 : ZMod 3) ≠ 0 by decide,
          show (2 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          Bool.false_eq_true, zero_mul]
      · rw [← hsa]; exact her
      · rw [← hsa]; exact her
    · dsimp only [locIn, Function.comp_apply, mod3MaskedWireMap, inVal, mod3GenInVal, bitVal]
      simp only [hidx, ↓reduceDIte, show ¬ idx < 2 * 8 by omega, ↓reduceIte]
      by_cases heq : idx = 16
      · simp only [show idx = 2 * 8 by omega, heq, ↓reduceIte,
          show ¬ 2 * k + i.val < 2 * k by omega, ↓reduceDIte,
          show 2 * k + i.val < 2 * k + m by omega]
        have hi_eq : (⟨2 * k + i.val - 2 * k, by omega⟩ : Fin m) = i :=
          Fin.ext (show 2 * k + i.val - 2 * k = i.val by omega)
        rw [hi_eq]; cases maskOfWord (m := m) b i <;> simp
      · simp only [show idx ≠ 2 * 8 by omega, heq, ↓reduceIte,
          show ¬ 2 * k + m < 2 * k by omega, ↓reduceDIte, Nat.lt_irrefl]
        simp
  have hpart := evalAlgPureList_partition P hP_sum1 locIn bitVal wordOf (fun σ idx => by
    by_cases h17 : idx < 17
    · simpa [wordOf] using lookup_finVecToWord (fun j : Fin 17 => bitVal σ j.val) ⟨idx, h17⟩
    · rw [lookup_of_le (by rw [finVecToWord_length]; omega)]; dsimp only [bitVal]
      simp [show ¬ idx < 16 by omega, show idx ≠ 16 by omega]) hin_loc (mod3MaskedBaseCircuit 8).gates
    (mod3MaskedBaseCircuit_pure 8) ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt)
    ((mod3MaskedBaseCircuit_wf 8).2 _ (List.getElem_mem hq_lt))
  have hblock := evalAlgPureList_nwMultiGates (R := ZModGroupAlg (OmegaExt F) 3 k)
    (mod3MaskedWireMap A 8) (mod3MaskedBaseCircuit 8) (mod3MaskedBaseCircuit_wf 8)
    (mod3MaskedBaseCircuit_pure 8) inVal m (le_refl m)
  have hout_eq : vals.getD outIdx 0 = (evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k) locIn
      (mod3MaskedBaseCircuit 8).gates []).getD ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt) 0 := by
    have hgo := nwMultiCircuit_outputs_getElem (d := 2 * k + m) (mod3MaskedWireMap A 8)
      (mod3MaskedBaseCircuit 8) i ⟨q.val, hq_lt⟩
    have hti : i.val * (mod3MaskedBaseCircuit 8).outputs.length + q.val = t := by
      simp [mod3MaskedBaseCircuit, i, q]; omega
    have hout_idx : outIdx = i.val * (mod3MaskedBaseCircuit 8).gates.length +
        (mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt := by
      have hidx_eq : ∀ (l : List Nat) (a b : Nat) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := fun _ _ _ _ _ h => by subst h; rfl
      exact Eq.trans (hidx_eq _ _ _ _ _ hti.symm) hgo
    rw [hout_idx]
    exact hblock.2 i.val i.isLt i.isLt _ ((mod3MaskedBaseCircuit_wf 8).2 _ (List.getElem_mem hq_lt))
  rw [hout_eq, hpart]
  have hev_base : ∀ σ : Fin 8 → ZMod 3,
      evalPureAt (mod3MaskedBaseCircuit 8).gates (wordOf σ) ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt) =
        if q.val = 0 then xor (encodeZMod3Pair (∑ a : Fin 8, σ a)).1 (maskOfWord (m := m) b i)
        else xor (encodeZMod3Pair (∑ a : Fin 8, σ a)).2 (maskOfWord (m := m) b i) := fun σ => by
    have hev := mod3MaskedBaseCircuit_eval 8 (wordOf σ)
    have hq_map : evalPureAt (mod3MaskedBaseCircuit 8).gates (wordOf σ)
        ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt) =
        let ev := evalMulti (mod3MaskedBaseCircuit 8) (wordOf σ)
        ev[q.val]'(by dsimp only [ev, evalMulti]; rw [List.length_map]; exact hq_lt) := by
      simp only [evalMulti, List.getElem_map]
    have hpair_enc : ∀ x : ZMod 3, pairZMod3 (encodeZMod3Pair x).1 (encodeZMod3Pair x).2 = x := by decide
    have hsum_eq : ((List.range 8).map fun a => pairZMod3 (lookup (wordOf σ) (2 * a))
        (lookup (wordOf σ) (2 * a + 1))).sum = ∑ a : Fin 8, σ a := by
      have hlist : ((List.range 8).map fun a => pairZMod3 (lookup (wordOf σ) (2 * a))
          (lookup (wordOf σ) (2 * a + 1))) = (List.finRange 8).map σ := by
        refine List.ext_getElem (by simp) fun a ha _ => ?_
        have ha8 : a < 8 := by simp at ha; exact ha
        have h0 := lookup_finVecToWord (fun j : Fin 17 => bitVal σ j.val) ⟨2 * a, by omega⟩
        have h1 := lookup_finVecToWord (fun j : Fin 17 => bitVal σ j.val) ⟨2 * a + 1, by omega⟩
        have hb0 : bitVal σ (2 * a) = (encodeZMod3Pair (σ ⟨a, ha8⟩)).1 := by
          dsimp only [bitVal]
          simp only [show 2 * a < 16 by omega, ↓reduceDIte, show (2 * a) % 2 = 0 by omega, ↓reduceIte]
          exact congrArg (fun x => (encodeZMod3Pair x).1) (congrArg σ (Fin.ext (show 2 * a / 2 = a by omega)))
        have hb1 : bitVal σ (2 * a + 1) = (encodeZMod3Pair (σ ⟨a, ha8⟩)).2 := by
          dsimp only [bitVal]
          simp only [show 2 * a + 1 < 16 by omega, ↓reduceDIte, show ¬ (2 * a + 1) % 2 = 0 by omega, ↓reduceIte]
          exact congrArg (fun x => (encodeZMod3Pair x).2) (congrArg σ (Fin.ext (show (2 * a + 1) / 2 = a by omega)))
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        change pairZMod3 (lookup (wordOf σ) (2 * a)) (lookup (wordOf σ) (2 * a + 1)) = σ ⟨a, ha8⟩
        rw [show lookup (wordOf σ) (2 * a) = bitVal σ (2 * a) from h0,
          show lookup (wordOf σ) (2 * a + 1) = bitVal σ (2 * a + 1) from h1, hb0, hb1, hpair_enc]
      rw [hlist, ← Fin.sum_univ_def]
    have hmsk : lookup (wordOf σ) (2 * 8) = maskOfWord (m := m) b i := by
      rw [show lookup (wordOf σ) 16 = bitVal σ 16 from
        lookup_finVecToWord (fun j : Fin 17 => bitVal σ j.val) ⟨16, by omega⟩]; simp [bitVal]
    rw [hq_map]; simp only [hev, hsum_eq, hmsk]
    rcases (by omega : q.val = 0 ∨ q.val = 1) with h | h <;> simp [h]
  have hcard_i : (matrixSetSystem A i).card = 8 := by rw [matrixSetSystem_card]; exact hwt i
  have hkill : ∀ σ : Fin 8 → ZMod 3, (∑ a : Fin 8, σ a) ≠ rhsOfWord (m := m) b i →
      cosetROp A (rhsOfWord (m := m) b) (OmegaExt.omegaZModPow F) K (P σ) = 0 := fun σ hne => by
    have hatom := mod3_row_atom_wt_and_shift (F := F) (matrixSetSystem A i) hcard_i colAt
      (fun a => mem_finsetElems.mp (by rw [finsetElems_matrixSetSystem]; exact List.getElem_mem _)) σ
    have hshift := cosetROp_row_shift A hexp (fun r => Nat.le_of_eq (hwt r)) (rhsOfWord (m := m) b)
      (OmegaExt.omegaZModPow_add F) hK1 h3K (by omega : 8 + 8 < K) i 1 hatom.1
    have hprod_rs : ZModGroupAlg.basis (rowZModVec A i (1 : ZMod 3)) * P σ =
        OmegaExt.omegaZModPow F (∑ a : Fin 8, σ a) • P σ := by
      rw [← rowSupport_basis_prod_pub A i 1]
      have hofn : rs.map (fun v => (ZModGroupAlg.basis (zmodUnitVec v (1 : ZMod 3)) :
            ZModGroupAlg (OmegaExt F) 3 k)) =
          List.ofFn fun j : Fin rs.length => (ZModGroupAlg.basis (zmodUnitVec (rs[j]) (1 : ZMod 3)) :
            ZModGroupAlg (OmegaExt F) 3 k) := List.ext_getElem (by simp) fun u _ _ => by simp
      change (rs.map _).prod * P σ = _; rw [hofn, List.prod_ofFn]
      rw [Fintype.prod_equiv (Fin.castOrderIso (hwt i)).toEquiv
        (fun j : Fin rs.length => (ZModGroupAlg.basis (zmodUnitVec (rs[j]) (1 : ZMod 3)) :
          ZModGroupAlg (OmegaExt F) 3 k))
        (fun a : Fin 8 => (ZModGroupAlg.basis (zmodUnitVec (colAt a) (1 : ZMod 3)) :
          ZModGroupAlg (OmegaExt F) 3 k))
        fun _ => rfl]
      exact hatom.2
    rw [hprod_rs, cosetROp_smul, one_mul] at hshift
    let X := cosetROp A (rhsOfWord (m := m) b) (OmegaExt.omegaZModPow F) K (P σ)
    have hdiff : (OmegaExt.omegaZModPow F (∑ a : Fin 8, σ a) -
        OmegaExt.omegaZModPow F (rhsOfWord (m := m) b i)) • X = 0 := by
      change OmegaExt.omegaZModPow F (∑ a : Fin 8, σ a) • X =
        OmegaExt.omegaZModPow F (rhsOfWord (m := m) b i) • X at hshift
      rw [sub_smul, hshift, sub_self]
    obtain ⟨inv, hinv⟩ := OmegaExt.omegaZModPow_sub_isUnit h3 hne
    have hmul := congrArg (inv • ·) hdiff
    rwa [smul_zero, smul_smul, mul_comm, hinv, one_smul] at hmul
  have hne_rhs : ∀ σ : Fin 8 → ZMod 3,
      evalPureAt (mod3MaskedBaseCircuit 8).gates (wordOf σ)
        ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt) ≠ lookup b t →
      (∑ a : Fin 8, σ a) ≠ rhsOfWord (m := m) b i := fun σ hneq heq => by
    apply hneq; rw [hev_base σ, heq]; have hrec := encodeZMod3Pair_rhsOfWord b i
    rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
    · have ht0 : 2 * i.val = t := by dsimp only [i, q] at hq0 ⊢; omega
      simp only [hq0, ↓reduceIte, hrec.1, ht0]
    · have ht1 : 2 * i.val + 1 = t := by dsimp only [i, q] at hq1 ⊢; omega
      simp only [show q.val ≠ 0 by omega, ↓reduceIte, hrec.2, ht1]
  cases hbt : lookup b t
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [cosetROp_finset_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hp
    · exact hkill σ (hne_rhs σ (by rw [hp, hbt]; decide))
    · exact cosetROp_zero _ _ _ _
  · simp only [↓reduceIte]
    have hcomp : (1 : ZModGroupAlg (OmegaExt F) 3 k) - (∑ σ : Fin 8 → ZMod 3,
        if evalPureAt (mod3MaskedBaseCircuit 8).gates (wordOf σ)
          ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt) then P σ else 0) =
        ∑ σ : Fin 8 → ZMod 3, if !(evalPureAt (mod3MaskedBaseCircuit 8).gates (wordOf σ)
          ((mod3MaskedBaseCircuit 8).outputs[q.val]'hq_lt)) then P σ else 0 := by
      rw [← hP_sum1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => by cases evalPureAt _ _ _ <;> simp
    rw [hcomp, cosetROp_finset_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hp
    · exact hkill σ (hne_rhs σ (by rw [hbt]; cases hv : evalPureAt _ _ _ <;> simp_all))
    · exact cosetROp_zero _ _ _ _

/-- Shared `Mod_3` `cosetROp` engine for `nwMod3MaskedCircuit 8 A` over any field `F` with
`(3 : F) ≠ 0` and `(r, 2)`-boundary expander `A` (`17 ≤ r / 3`): derives `((r / 3) - 9) / 8 < π.deg`
for every `PCProof F ((tauCNF (nwMod3MaskedCircuit 8 A) b).map (clausePoly F))`. -/
theorem nwMod3MaskedCircuit_pc_deg_lb_ne_three {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {m k r : Nat} (A : F2Matrix m k) (_hm_pos : 0 < m)
    (hexp : IsBoundaryExpander A r 2) (hwt : HasExactRowWeight A 8)
    (hK17 : 17 ≤ r / 3) (b : Word) (_hb : b.length = 2 * m)
    (π : PCProof F ((tauCNF (nwMod3MaskedCircuit 8 A) b).map (clausePoly F))) :
    (r / 3 - 9) / 8 < π.deg := by
  let G := nwMod3MaskedCircuit 8 A
  have hwf := nwMod3MaskedCircuit_wf 8 A hwt; have hpure := nwMod3MaskedCircuit_pure 8 A
  have hG_sz := nwMod3MaskedCircuit_size 8 A
  let inVal := mod3GenInVal F k (maskOfWord (m := m) b)
  have hin_idemp : ∀ idx, inVal idx ^ 2 = inVal idx := mod3GenInVal_idemp h3 k _
  let vals := evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k) inVal G.gates []
  have hvals_idemp := evalAlgPureList_idemp _ inVal hin_idemp G.gates [] (fun _ h => nomatch h)
  let gen : Fin (G.inLen + G.gates.length) → ZModGroupAlg (OmegaExt F) 3 k := fun v =>
    if v.val < G.inLen then inVal v.val else vals.getD (v.val - G.inLen) 0
  have hgen_wt : ∀ v, ZModGroupAlg.algSupportWtLe 8 (gen v) := fun v => by
    dsimp only [gen]
    by_cases hv : v.val < G.inLen
    · simp only [hv, ↓reduceIte]; dsimp only [inVal, mod3GenInVal]
      by_cases h2k : v.val < 2 * k
      · simp only [h2k, ↓reduceDIte]
        have hwt1 := algSupportOn_imp_wt ({⟨v.val / 2, by omega⟩} : Finset (Fin k))
          (mod3Idemp_algSupportOn (F := F) (Finset.mem_singleton_self _)
            (if v.val % 2 = 0 then (1 : ZMod 3) else 2))
        rw [Finset.card_singleton] at hwt1; exact fun u hu => le_trans (hwt1 u hu) (by decide)
      · simp only [h2k, ↓reduceDIte]
        by_cases h2km : v.val < 2 * k + m
        · simp only [h2km, ↓reduceDIte]
          split_ifs
          · exact algSupportWtLe_one 8
          · exact algSupportWtLe_zero 8
        · simp only [h2km, ↓reduceDIte]; exact algSupportWtLe_zero 8
    · simp only [hv, ↓reduceIte]
      have hq_lt : v.val - G.inLen < (nwMod3MaskedCircuit 8 A).gates.length := by
        have := v.isLt; dsimp only [G] at hv this ⊢; omega
      exact nwMod3_block_wt A inVal (matrixSetSystem A) (fun i => by rw [matrixSetSystem_card, hwt i])
        (mod3GenInVal_row_supportOn A hwt _) hq_lt
  have hgen_idemp : ∀ v, gen v ^ 2 = gen v := fun v => by
    dsimp only [gen]; split_ifs with hv
    · exact hin_idemp v.val
    · by_cases hq : v.val - G.inLen < vals.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact hvals_idemp _ (List.getElem_mem hq)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hq), Option.getD_none]; ring
  refine pc_deg_lb_of_groupAlg_R_wt A hexp (rhsOfWord (m := m) b) (OmegaExt.omegaZModPow_zero F)
    (OmegaExt.omegaZModPow_add F) (by omega) (Nat.mul_div_le r 3) (by omega)
    (OmegaExt.ofF F) gen hgen_wt hgen_idemp ?_ π
  intro ax hax; obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hax
  dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF, List.nil_append] at hcl_mem
  rcases List.mem_append.mp hcl_mem with hgates | hout
  · have h0 := (gatesCNF_eval₂_eq_zero ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k).comp (OmegaExt.ofF F))
      G b hwf hpure inVal (fun idx _ => hin_idemp idx)).2 cl hgates
    change MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k).comp (OmegaExt.ofF F))
      gen (clausePoly F cl) = 0 at h0
    rw [h0, cosetROp_zero]
  · obtain ⟨t, ht, hev_t⟩ := outClauses_eval₂_eq
      ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k).comp (OmegaExt.ofF F)) G b hwf inVal cl hout
    rw [hev_t]
    exact nwMod3MaskedCircuit_out_val_kill h3 A hexp hwt (by omega) (Nat.mul_div_le r 3) (by omega)
      b t (by rw [← hG_sz.2.1]; exact ht)

/-- **Masked `Mod_3` Boundary-Expander `NW` Generator (`nwMod3MaskedGen`):**
linear-size `6 * (n + 8) → 8 * (n + 8)` generator over `explicitExpanderMat4x (n + 8)` that is
unconditionally hard for `PC_F`, `PCR_F`, and `AlgNS_F` across every field `F` with `(3 : F) ≠ 0`
(including `𝔽₂`). -/
def nwMod3MaskedGen : PCGen where
  circ n := nwMod3MaskedCircuit 8 (explicitExpanderMat4x (n + 8))
  stretch n := by
    have hs := nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))
    show (nwMod3MaskedCircuit 8 _).inLen < (nwMod3MaskedCircuit 8 _).outputs.length
    rw [hs.1, hs.2.1]; omega

/-- Exact `τ`-formula size parameter `nwMod3MaskedGen.tauSize n = 1298 * (n + 8)`. -/
theorem nwMod3MaskedGen_tauSize (n : Nat) : nwMod3MaskedGen.tauSize n = 1298 * (n + 8) := by
  unfold PCGen.tauSize; have hs := nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))
  change (nwMod3MaskedCircuit 8 _).inLen + (nwMod3MaskedCircuit 8 _).gates.length +
    (nwMod3MaskedCircuit 8 _).outputs.length = 1298 * (n + 8)
  rw [hs.1, hs.2.1, hs.2.2]; ring

/-- Degree lower bound in `PC_F` for `nwMod3MaskedGen` whenever `(3 : F) ≠ 0` and `50000 ≤ n`. -/
theorem nwMod3MaskedGen_pc_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    (n : Nat) (hn : 50000 ≤ n) (b : Word) (hb : IsAvoidSolution (nwMod3MaskedGen.circ n) b)
    (π : PCProof F ((tauCNF (nwMod3MaskedGen.circ n) b).map (clausePoly F))) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg := by
  let A := explicitExpanderMat4x (n + 8)
  have hwt := explicitExpanderMat4x_exactRowWeight (n + 8) (by omega)
  have hexp := explicitExpanderMat4x_boundary_expander (n + 8) (by omega)
  have hb_len : b.length = 2 * (4 * (n + 8)) := by
    have h1 := hb.1; change b.length = (nwMod3MaskedCircuit 8 A).outputs.length at h1
    rw [(nwMod3MaskedCircuit_size 8 A).2.1] at h1; exact h1
  exact nwMod3MaskedCircuit_pc_deg_lb_ne_three h3 A (by omega) hexp hwt (by omega) b hb_len π

/-- Degree lower bound in `PCR_F` for `nwMod3MaskedGen` whenever `(3 : F) ≠ 0` and `50000 ≤ n`. -/
theorem nwMod3MaskedGen_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    (n : Nat) (hn : 50000 ≤ n) (b : Word) (hb : IsAvoidSolution (nwMod3MaskedGen.circ n) b)
    (π : PCRProof F (tauCNF (nwMod3MaskedGen.circ n) b)) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg := by
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ : Fin ((nwMod3MaskedGen.circ n).inLen +
    (nwMod3MaskedGen.circ n).gates.length) => ⟨0, Nat.zero_lt_one⟩) π
  exact lt_of_lt_of_le (nwMod3MaskedGen_pc_deg_lb h3 n hn b hb π') hdeg

/-- Exponential `2^{Ω(n)}` `PCR_F` monomial-size lower bound on `nwMod3MaskedGen` for `(3 : F) ≠ 0`. -/
theorem nwMod3MaskedGen_pcr_exp_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    (n : Nat) (hn : 7000000000000 ≤ n) (b : Word) (hb : IsAvoidSolution (nwMod3MaskedGen.circ n) b)
    (π : PCRProof F (tauCNF (nwMod3MaskedGen.circ n) b)) :
    2 ^ (n / 7000000000000) ≤ π.size := by
  have hips := AlekhnovichRazborovExpanderPC.pcr_degree_to_monomial_size_lb
    (fun π' => nwMod3MaskedGen_pcr_deg_lb h3 n (by omega) b hb π') π
  let cmax := cnfMaxLen (tauCNF (nwMod3MaskedGen.circ n) b)
  have hmax3 : cmax ≤ 3 := tauCNF_cnfMaxLen_le (nwMod3MaskedGen.circ n) b
  have hN_eq : (nwMod3MaskedGen.circ n).inLen + (nwMod3MaskedGen.circ n).gates.length = 1290 * (n + 8) := by
    have hs := nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))
    change (nwMod3MaskedCircuit 8 _).inLen + (nwMod3MaskedCircuit 8 _).gates.length = 1290 * (n + 8)
    rw [hs.1, hs.2.2]; ring
  have hw_ge : n / 25000 ≤ ((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1) := by
    rw [Nat.div_div_eq_div_mul (n + 8) 854 3]; omega
  have hexp_ge : n / 7000000000000 ≤ (((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1)) ^ 2 /
      (8 * ((nwMod3MaskedGen.circ n).inLen + (nwMod3MaskedGen.circ n).gates.length)) := by
    rw [hN_eq]; refine (Nat.le_div_iff_mul_le (by omega : 0 < 8 * (1290 * (n + 8)))).mpr ?_
    have hsq : (n / 25000) * (n / 25000) ≤ (((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1)) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hw_ge hw_ge
    have h1 : 25000 * (n / 25000) + 24999 ≥ n := by omega
    have h2' : 7000000000000 * (n / 7000000000000) ≤ n := Nat.mul_div_le n 7000000000000
    exact le_trans (by nlinarith) hsq
  exact le_trans (Nat.pow_le_pow_right (by decide) hexp_ge) hips

/-- Unconditional `HardFor` for `nwMod3MaskedGen` across `PCR_F`, `PC_F`, and `AlgNS_F`
whenever `(3 : F) ≠ 0`. -/
theorem nwMod3MaskedGen_hardFor_ne_three {F : Type} [Field F] (h3 : (3 : F) ≠ 0) :
    HardFor (pcrCNFSystem F) nwMod3MaskedGen ∧
    HardFor (pcCNFSystem F) nwMod3MaskedGen ∧
    HardFor (algNSCNFSystem F) nwMod3MaskedGen := by
  have hpcr : HardFor (pcrCNFSystem F) nwMod3MaskedGen := by
    intro c d
    obtain ⟨n₁, hn₁⟩ := ABSRWGenerator.poly_lt_two_pow_div c d 1298 10385 7000000000000 (by decide)
    refine ⟨max 7000000000000 n₁, fun n hn b hb π => ?_⟩
    have hlb := nwMod3MaskedGen_pcr_exp_lb h3 n (le_trans (le_max_left _ _) hn) b hb π
    have hpoly := hn₁ n (le_trans (le_max_right _ _) hn)
    rw [nwMod3MaskedGen_tauSize, show 1298 * (n + 8) + 1 = 1298 * n + 10385 by ring]
    exact lt_of_lt_of_le hpoly hlb
  have hpc := hardFor_of_bussPSimulates (pcr_p_simulates_pc F) hpcr
  exact ⟨hpcr, hpc, hardFor_of_bussPSimulates (pc_p_simulates_algNS F) hpc⟩

/-! ## Section 2: Universal All-Field `nwAllFieldGen` Lower Bounds & Prime-Field Incomparability -/

private theorem list_getD_snoc {R : Type} (l : List R) (x d : R) (k : Nat) :
    (l ++ [x]).getD k d = if k < l.length then l.getD k d else if k = l.length then x else d := by
  by_cases hlt : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    by_cases heq : k = l.length
    · subst heq; simp only [Nat.sub_self, List.getElem?_singleton, Option.getD_some, ↓reduceIte]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]; simp only [heq, ↓reduceIte]

private theorem evalAlgPureList_muxGates {R : Type} [CommRing R] (sel : Bool) (inVal : Nat → R)
    (s a b : Nat) (acc : List R) (hs : s < acc.length) (ha : a < acc.length) (hb : b < acc.length)
    (hsel : acc.getD s 0 = if sel then 1 else 0) :
    let va := acc.getD a 0; let vb := acc.getD b 0
    evalAlgPureList R inVal (muxGates s a b acc.length) acc = acc ++
      if sel then [0, va, 0, 1 - va, 1, 1 - va, va] else [1, 0, vb, 1, 1 - vb, 1 - vb, vb] := by
  intro va vb
  let L := acc.length
  let vs := acc.getD s 0
  let v0 : R := 1 - vs
  let v1 : R := vs * va
  let v2 : R := v0 * vb
  let v3 : R := 1 - v1
  let v4 : R := 1 - v2
  let v5 : R := v3 * v4
  let v6 : R := 1 - v5
  have hget_ext : ∀ (xs : List R) (i : Nat), i < acc.length → (acc ++ xs).getD i 0 = acc.getD i 0 := fun xs i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  have hget_tail : ∀ (xs : List R) (j : Nat), (acc ++ xs).getD (L + j) 0 = xs.getD j 0 := fun xs j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by dsimp only [L]; omega),
      show L + j - acc.length = j by dsimp only [L]; omega, ← List.getD_eq_getElem?_getD]
  have hstep : evalAlgPureList R inVal (muxGates s a b L) acc = acc ++ [v0, v1, v2, v3, v4, v5, v6] := by
    dsimp only [muxGates, disj2Gates, List.cons_append, List.nil_append]
    rw [evalAlgPureList, gateAlgSem]
    rw [evalAlgPureList, gateAlgSem, hget_ext _ s hs, hget_ext _ a ha,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [evalAlgPureList, gateAlgSem, show L = L + 0 from rfl, hget_tail _ 0, hget_ext _ b hb, List.append_assoc]
    dsimp only [List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [evalAlgPureList, gateAlgSem, hget_tail _ 1, List.append_assoc]
    dsimp only [List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [evalAlgPureList, gateAlgSem, hget_tail _ 2, List.append_assoc]
    dsimp only [List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [evalAlgPureList, gateAlgSem, hget_tail _ 3, hget_tail _ 4, List.append_assoc]
    dsimp only [List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [evalAlgPureList, gateAlgSem, hget_tail _ 5, List.append_assoc]
    dsimp only [List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [evalAlgPureList]; rfl
  rw [hstep]; congr 1
  cases sel <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hsel ⊢
    dsimp only [v0, v1, v2, v3, v4, v5, v6, vs]
    rw [hsel]
    simp only [List.cons.injEq, and_true]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩)

private theorem evalAlgPureList_muxLayerGates {R : Type} [CommRing R] (sel : Bool) (inVal : Nat → R)
    (g₁ g₂ : Nat) (outs₁ outs₂ : List Nat) (acc : List R)
    (hlen : acc.length = g₁ + g₂ + 1) (hsel : acc.getD (g₁ + g₂) 0 = if sel then 1 else 0) :
    ∀ (M : Nat), (∀ r < M, outs₁.getD r 0 < g₁ + g₂ ∧ g₁ + outs₂.getD r 0 < g₁ + g₂) →
      let vals := evalAlgPureList R inVal (muxLayerGates g₁ g₂ outs₁ outs₂ M) acc
      let branchVal := fun r => if sel then acc.getD (outs₁.getD r 0) 0 else acc.getD (g₁ + outs₂.getD r 0) 0
      vals.length = g₁ + g₂ + 1 + 7 * M ∧
      (∀ idx < g₁ + g₂ + 1, vals.getD idx 0 = acc.getD idx 0) ∧
      (∀ r < M, vals.getD (g₁ + g₂ + 1 + 7 * r + 6) 0 = branchVal r) ∧
      (∀ idx, g₁ + g₂ + 1 ≤ idx → idx < g₁ + g₂ + 1 + 7 * M →
        vals.getD idx 0 = 0 ∨ vals.getD idx 0 = 1 ∨
          ∃ r < M, vals.getD idx 0 = branchVal r ∨ vals.getD idx 0 = 1 - branchVal r)
  | 0, _ => ⟨by simp [muxLayerGates, evalAlgPureList, hlen], fun _ _ => rfl,
      fun _ hr => absurd hr (Nat.not_lt_zero _), fun _ h1 h2 => by omega⟩
  | M + 1, hbd => by
      obtain ⟨ih_len, ih_pre, ih_out, ih_mem⟩ :=
        evalAlgPureList_muxLayerGates sel inVal g₁ g₂ outs₁ outs₂ acc hlen hsel M
          fun r hr => hbd r (Nat.lt_succ_of_lt hr)
      let prev := evalAlgPureList R inVal (muxLayerGates g₁ g₂ outs₁ outs₂ M) acc
      have hbM := hbd M (Nat.lt_succ_self M)
      have hm := evalAlgPureList_muxGates sel inVal (g₁ + g₂) (outs₁.getD M 0) (g₁ + outs₂.getD M 0) prev
        (by rw [ih_len]; omega) (by rw [ih_len]; omega) (by rw [ih_len]; omega)
        (by rw [ih_pre _ (by omega)]; exact hsel)
      have hstep : evalAlgPureList R inVal (muxLayerGates g₁ g₂ outs₁ outs₂ (M + 1)) acc =
          prev ++ if sel then [0, acc.getD (outs₁.getD M 0) 0, 0, 1 - acc.getD (outs₁.getD M 0) 0, 1,
            1 - acc.getD (outs₁.getD M 0) 0, acc.getD (outs₁.getD M 0) 0]
          else [1, 0, acc.getD (g₁ + outs₂.getD M 0) 0, 1, 1 - acc.getD (g₁ + outs₂.getD M 0) 0,
            1 - acc.getD (g₁ + outs₂.getD M 0) 0, acc.getD (g₁ + outs₂.getD M 0) 0] := by
        dsimp only [muxLayerGates]; rw [evalAlgPureList_append, ← ih_len, hm, ih_pre _ (by omega), ih_pre _ (by omega)]
      rw [hstep]
      refine ⟨by rw [List.length_append, ih_len]; cases sel <;> (simp; omega), ?_, ?_, ?_⟩
      · intro idx hidx
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
          ← List.getD_eq_getElem?_getD]; exact ih_pre idx hidx
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; omega),
            ← List.getD_eq_getElem?_getD]; exact ih_out r hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih_len]; omega), ih_len,
            show g₁ + g₂ + 1 + 7 * r + 6 - (g₁ + g₂ + 1 + 7 * r) = 6 by omega]
          cases sel <;> simp
      · intro idx h1 h2
        by_cases hlt : idx < g₁ + g₂ + 1 + 7 * M
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih_len]; exact hlt),
            ← List.getD_eq_getElem?_getD]
          rcases ih_mem idx h1 hlt with h0 | h1' | ⟨r, hr, hbr⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr ⟨r, Nat.lt_succ_of_lt hr, hbr⟩)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih_len]; omega), ih_len]
          have hd : idx - (g₁ + g₂ + 1 + 7 * M) < 7 := by omega
          generalize idx - (g₁ + g₂ + 1 + 7 * M) = d at hd
          have hMlt : M < M + 1 := Nat.lt_succ_self M
          rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases sel <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, eq_self_iff_true, true_or, or_true] <;>
            first
            | exact Or.inr (Or.inr ⟨M, hMlt, Or.inl rfl⟩)
            | exact Or.inr (Or.inr ⟨M, hMlt, Or.inr rfl⟩)

private def finMapSupport {d B k : Nat} (w : Fin d → Nat)
    (f : (j : Fin d) → w j < B → Fin k) : Finset (Fin k) :=
  (Finset.univ : Finset (Fin d)).biUnion fun j =>
    if h : w j < B then ({f j h} : Finset (Fin k)) else ∅

private theorem finMapSupport_card_le {d B k : Nat} (w : Fin d → Nat)
    (f : (j : Fin d) → w j < B → Fin k) :
    (finMapSupport w f).card ≤ d := by
  dsimp only [finMapSupport]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ j : Fin d, (if h : w j < B then ({f j h} : Finset (Fin k)) else ∅).card
      ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = d := by simp

private theorem mem_finMapSupport {d B k : Nat} (w : Fin d → Nat)
    (f : (j : Fin d) → w j < B → Fin k) (j : Fin d) (h : w j < B) :
    f j h ∈ finMapSupport w f := by
  dsimp only [finMapSupport]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h]⟩

private theorem muxMulti_eval_wt_idemp {K_alg : Type} [CommRing K_alg] {q k W₀ : Nat} [NeZero q]
    (K M : Nat) (G₁ G₂ : MultiOutputCircuit)
    (hwf₁ : G₁.WellFormed) (hpure₁ : G₁.IsPure) (hwf₂ : G₂.WellFormed) (hpure₂ : G₂.IsPure)
    (hm₁ : G₁.outputs.length = M) (hm₂ : G₂.outputs.length = M)
    (sel : Bool) (inVal : Nat → ZModGroupAlg K_alg q k)
    (hsel : inVal 0 = if sel then 1 else 0) (hin_idemp : ∀ idx, inVal idx ^ 2 = inVal idx)
    (hin_wt : ∀ idx < (muxMultiCircuit K G₁ G₂).inLen, ZModGroupAlg.algSupportWtLe W₀ (inVal idx))
    (hv1_wt : ∀ r₀ < G₁.gates.length, ZModGroupAlg.algSupportWtLe W₀
      ((evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₁.inLen) G₁.gates []).getD r₀ 0))
    (hv2_wt : ∀ r₀ < G₂.gates.length, ZModGroupAlg.algSupportWtLe W₀
      ((evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₂.inLen) G₂.gates []).getD r₀ 0)) :
    let G := muxMultiCircuit K G₁ G₂
    let vals := evalAlgPureList (ZModGroupAlg K_alg q k) inVal G.gates []
    let gen : Fin (G.inLen + G.gates.length) → ZModGroupAlg K_alg q k := fun v =>
      if v.val < G.inLen then inVal v.val else vals.getD (v.val - G.inLen) 0
    (∀ v, ZModGroupAlg.algSupportWtLe W₀ (gen v)) ∧ (∀ v, gen v ^ 2 = gen v) ∧
    (∀ (t : Nat) (ht : t < G.outputs.length),
      vals.getD (G.outputs[t]'ht) 0 =
        if sel then (evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₁.inLen)
            G₁.gates []).getD (G₁.outputs.getD t 0) 0
        else (evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₂.inLen)
            G₂.gates []).getD (G₂.outputs.getD t 0) 0) := by
  intro G vals gen
  let g₁ := G₁.gates.length; let g₂ := G₂.gates.length
  have hG_out : G.outputs.length = M := by simp [G, muxMultiCircuit, hm₁]
  have hG_glen : G.gates.length = g₁ + g₂ + 1 + 7 * M := by
    simp [G, muxMultiCircuit, g₁, g₂, hm₁]; omega
  have hbd : ∀ r < M, G₁.outputs.getD r 0 < g₁ + g₂ ∧ g₁ + G₂.outputs.getD r 0 < g₁ + g₂ := fun r hr => by
    have ho1 : G₁.outputs.getD r 0 < g₁ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm₁]; exact hr), Option.getD_some]
      exact hwf₁.2 _ (List.getElem_mem (by rw [hm₁]; exact hr))
    have ho2 : G₂.outputs.getD r 0 < g₂ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm₂]; exact hr), Option.getD_some]
      exact hwf₂.2 _ (List.getElem_mem (by rw [hm₂]; exact hr))
    exact ⟨by omega, by omega⟩
  let v1 := evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₁.inLen) G₁.gates []
  let v2 := evalAlgPureList (ZModGroupAlg K_alg q k) (inVal ∘ muxInputMap K G₂.inLen) G₂.gates []
  have hl1 : v1.length = g₁ := by rw [evalAlgPureList_length, List.length_nil, Nat.zero_add]
  have hl2 : v2.length = g₂ := by rw [evalAlgPureList_length, List.length_nil, Nat.zero_add]
  have hpre1 : evalAlgPureList (ZModGroupAlg K_alg q k) inVal
      (G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)) [] = v1 := by
    simpa [v1] using evalAlgPureList_reloc (ZModGroupAlg K_alg q k) inVal (muxInputMap K G₁.inLen)
      G₁.inLen 0 G₁.gates hwf₁.1 hpure₁ [] rfl
  have hpre2 : evalAlgPureList (ZModGroupAlg K_alg q k) inVal
      (G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁)) v1 = v1 ++ v2 :=
    evalAlgPureList_reloc (ZModGroupAlg K_alg q k) inVal (muxInputMap K G₂.inLen)
      G₂.inLen g₁ G₂.gates hwf₂.1 hpure₂ v1 hl1
  have hev_eq : vals = evalAlgPureList (ZModGroupAlg K_alg q k) inVal
      (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs M) (v1 ++ v2 ++ [inVal 0]) := by
    have hg_eq : G.gates = G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0) ++
        G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁) ++ [.input 0] ++
        muxLayerGates g₁ g₂ G₁.outputs G₂.outputs M := by
      simp [G, muxMultiCircuit, g₁, g₂, hm₁]
    dsimp only [vals]; rw [hg_eq, evalAlgPureList_append, evalAlgPureList_append,
      evalAlgPureList_append, hpre1, hpre2]; rfl
  have hl12s : (v1 ++ v2 ++ [inVal 0]).length = g₁ + g₂ + 1 := by simp [hl1, hl2]; omega
  have hsel_eq : (v1 ++ v2 ++ [inVal 0]).getD (g₁ + g₂) 0 = if sel then 1 else 0 := by
    rw [list_getD_snoc]; simp [hl1, hl2, hsel]
  have hlayer := evalAlgPureList_muxLayerGates sel inVal g₁ g₂ G₁.outputs G₂.outputs
    (v1 ++ v2 ++ [inVal 0]) hl12s hsel_eq M hbd
  have hget1 : ∀ q < g₁, (v1 ++ v2 ++ [inVal 0]).getD q 0 = v1.getD q 0 := fun q hq => by
    rw [list_getD_snoc]
    simp only [show q < (v1 ++ v2).length by simp [hl1, hl2]; omega, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl1]; exact hq)]
  have hget2 : ∀ q, g₁ ≤ q → q < g₁ + g₂ → (v1 ++ v2 ++ [inVal 0]).getD q 0 = v2.getD (q - g₁) 0 := fun q h1 h2 => by
    rw [list_getD_snoc]
    simp only [show q < (v1 ++ v2).length by simp [hl1, hl2]; omega, ↓reduceIte,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hl1]; exact h1), hl1]
  have hvals_idemp := evalAlgPureList_idemp _ inVal hin_idemp G.gates [] (fun _ h => nomatch h)
  refine ⟨fun v => ?_, fun v => ?_, fun t ht => ?_⟩
  · dsimp only [gen]; split_ifs with hv
    · exact hin_wt v.val hv
    · let q := v.val - G.inLen
      have hq_lt : q < g₁ + g₂ + 1 + 7 * M := by
        have hv_lt : v.val < G.inLen + G.gates.length := v.isLt
        dsimp only [q]; omega
      by_cases hq1 : q < g₁
      · rw [hev_eq, hlayer.2.1 q (by omega), hget1 q hq1]; exact hv1_wt q hq1
      · by_cases hq2 : q < g₁ + g₂
        · rw [hev_eq, hlayer.2.1 q (by omega), hget2 q (by omega) hq2]; exact hv2_wt (q - g₁) (by omega)
        · by_cases hqs : q = g₁ + g₂
          · rw [hev_eq, hlayer.2.1 q (by omega), hqs, hsel_eq]
            cases sel <;> [exact algSupportWtLe_zero W₀; exact algSupportWtLe_one W₀]
          · rcases hlayer.2.2.2 q (by omega) hq_lt with h0 | h1 | ⟨r, hr, hbr⟩
            · rw [hev_eq, h0]; exact algSupportWtLe_zero W₀
            · rw [hev_eq, h1]; exact algSupportWtLe_one W₀
            · have hbw : ZModGroupAlg.algSupportWtLe W₀
                  (if sel then (v1 ++ v2 ++ [inVal 0]).getD (G₁.outputs.getD r 0) 0
                   else (v1 ++ v2 ++ [inVal 0]).getD (g₁ + G₂.outputs.getD r 0) 0) := by
                cases sel
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hget2 _ (by omega) (hbd r hr).2, Nat.add_sub_cancel_left]
                  exact hv2_wt _ (by have := (hbd r hr).2; omega)
                · simp only [↓reduceIte]
                  have ho1 : G₁.outputs.getD r 0 < g₁ := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm₁]; exact hr), Option.getD_some]
                    exact hwf₁.2 _ (List.getElem_mem (by rw [hm₁]; exact hr))
                  rw [hget1 _ ho1]; exact hv1_wt _ ho1
              rw [hev_eq]; rcases hbr with hbr | hbr <;> rw [hbr]
              · exact hbw
              · exact algSupportWtLe_one_sub hbw
  · dsimp only [gen]; split_ifs with hv
    · exact hin_idemp v.val
    · by_cases hq : v.val - G.inLen < vals.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact hvals_idemp _ (List.getElem_mem hq)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hq), Option.getD_none]; ring
  · have htM : t < M := by rw [← hG_out]; exact ht
    have hout_t : G.outputs[t]'ht = g₁ + g₂ + 1 + 7 * t + 6 := by
      have hG_o : G.outputs = (List.range M).map fun i => g₁ + g₂ + 1 + 7 * i + 6 := by
        simp [G, muxMultiCircuit, g₁, g₂, hm₁]
      simp [hG_o]
    rw [hev_eq, hout_t, hlayer.2.2.1 t htM]
    cases sel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hget2 _ (by omega) (hbd t htM).2, Nat.add_sub_cancel_left]
    · simp only [↓reduceIte]
      have ho1 : G₁.outputs.getD t 0 < g₁ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm₁]; exact htM), Option.getD_some]
        exact hwf₁.2 _ (List.getElem_mem (by rw [hm₁]; exact htM))
      rw [hget1 _ ho1]

private theorem muxAllField_pc_deg_lb {F : Type} [Field F] (n : Nat) (hn : 50000 ≤ n)
    (M₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (A : F2Matrix (4 * (n + 8)) (n + 8))
    (hwtM₁ : HasExactRowWeight M₁ 8)
    (hexpM₁ : IsBoundaryExpander M₁ ((4 * (n + 8)) / 604) 2)
    (hwtA : HasExactRowWeight A 8)
    (hexpA : IsBoundaryExpander A ((n + 8) / 854) 2)
    (b : Word) (_hb : b.length = 8 * (n + 8))
    (π : PCProof F ((tauCNF (muxMultiCircuit (6 * (n + 8)) (nwXorCircuit 8 M₁)
      (nwMod3MaskedCircuit 8 A)) b).map (clausePoly F))) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg := by
  let G₁ := nwXorCircuit 8 M₁; let G₂ := nwMod3MaskedCircuit 8 A
  let K := 6 * (n + 8); let M := 8 * (n + 8)
  let G := muxMultiCircuit K G₁ G₂
  have hG₁_sz := nwXorCircuit_size 8 M₁
  have hG₂_sz := nwMod3MaskedCircuit_size 8 A
  have hwf₁ : G₁.WellFormed := nwXorCircuit_wf 8 M₁ hwtM₁
  have hpure₁ : G₁.IsPure := nwXorCircuit_pure 8 M₁
  have hwf₂ : G₂.WellFormed := nwMod3MaskedCircuit_wf 8 A hwtA
  have hpure₂ : G₂.IsPure := nwMod3MaskedCircuit_pure 8 A
  have hm₁ : G₁.outputs.length = M := by dsimp only [G₁, M]; rw [hG₁_sz.2.1]; ring
  have hm₂ : G₂.outputs.length = M := by dsimp only [G₂, M]; rw [hG₂_sz.2.1]; ring
  have hwf : G.WellFormed := muxMultiCircuit_wf K G₁ G₂ hwf₁ hwf₂
    (by dsimp only [G₁, K]; rw [hG₁_sz.1]; omega)
    (by dsimp only [G₂, K]; rw [hG₂_sz.1]; omega) (hm₁.trans hm₂.symm)
  have hpure : G.IsPure := muxMultiCircuit_pure K G₁ G₂ hpure₁ hpure₂
  have hG_out : G.outputs.length = M := by simp [G, muxMultiCircuit, hm₁]
  by_cases h2 : (2 : F) = 0
  · have h3 : (3 : F) ≠ 0 := by
      have h31 : (3 : F) = (2 : F) + 1 := by ring
      rw [h31, h2, zero_add]; exact one_ne_zero
    let k₂ := n + 8; let m₂ := 4 * (n + 8)
    let inVal : Nat → ZModGroupAlg (OmegaExt F) 3 k₂ := fun idx =>
      if idx = 0 then 0 else mod3GenInVal F k₂ (maskOfWord (m := m₂) b) (idx - 1)
    have hin_idemp : ∀ idx, inVal idx ^ 2 = inVal idx := fun idx => by
      dsimp only [inVal]; split_ifs <;> [ring; exact mod3GenInVal_idemp h3 k₂ _ _]
    have hin1_eq : inVal ∘ muxInputMap K G₁.inLen = fun idx =>
        mod3GenInVal F k₂ (maskOfWord (m := m₂) b) (if idx < 4 * (n + 8) then idx else K) := by
      funext idx; dsimp only [inVal, Function.comp_apply, muxInputMap, G₁]
      rw [hG₁_sz.1]
      by_cases hi : idx < 4 * (n + 8)
      · simp only [hi, ↓reduceIte, show idx + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      · simp only [hi, ↓reduceIte, show 1 + K ≠ 0 by omega, Nat.add_sub_cancel_left]
    have hin2_eq : inVal ∘ muxInputMap K G₂.inLen = mod3GenInVal F k₂ (maskOfWord (m := m₂) b) := by
      funext idx; dsimp only [inVal, Function.comp_apply, muxInputMap, G₂]
      rw [hG₂_sz.1]
      by_cases hi : idx < 2 * (n + 8) + 4 * (n + 8)
      · simp only [hi, ↓reduceIte, show idx + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      · simp only [hi, ↓reduceIte, show 1 + K ≠ 0 by omega, Nat.add_sub_cancel_left]
        dsimp only [mod3GenInVal]
        simp only [show ¬ K < 2 * k₂ by dsimp only [K, k₂]; omega, ↓reduceDIte,
          show ¬ K < 2 * k₂ + m₂ by dsimp only [K, k₂, m₂]; omega,
          show ¬ idx < 2 * k₂ by dsimp only [k₂]; omega,
          show ¬ idx < 2 * k₂ + m₂ by dsimp only [k₂, m₂]; omega]
    have hmod3_mem : ∀ (S : Finset (Fin k₂)) (w : Nat),
        (∀ h : w < 2 * k₂, (⟨w / 2, by omega⟩ : Fin k₂) ∈ S) →
        algSupportOn S (mod3GenInVal F k₂ (maskOfWord (m := m₂) b) w) := fun S w hw => by
      dsimp only [mod3GenInVal]
      by_cases h1 : w < 2 * k₂
      · simp only [h1, ↓reduceDIte]; exact mod3Idemp_algSupportOn (hw h1) _
      · simp only [h1, ↓reduceDIte]
        by_cases h2' : w < 2 * k₂ + m₂
        · simp only [h2', ↓reduceDIte]
          split_ifs
          · exact algSupportOn_one S
          · exact algSupportOn_zero S
        · simp only [h2', ↓reduceDIte]; exact algSupportOn_zero S
    obtain ⟨hgen_wt, hgen_idemp, hout_eq⟩ := muxMulti_eval_wt_idemp (W₀ := 8) K M G₁ G₂
      hwf₁ hpure₁ hwf₂ hpure₂ hm₁ hm₂ false inVal rfl hin_idemp
      (fun idx _ => by
        dsimp only [inVal]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte]; exact algSupportWtLe_zero 8
        · simp only [h0, ↓reduceIte]; dsimp only [mod3GenInVal]
          by_cases h1 : idx - 1 < 2 * k₂
          · simp only [h1, ↓reduceDIte]
            have hw := algSupportOn_imp_wt ({⟨(idx - 1) / 2, by omega⟩} : Finset (Fin k₂))
              (mod3Idemp_algSupportOn (F := F) (Finset.mem_singleton_self _)
                (if (idx - 1) % 2 = 0 then (1 : ZMod 3) else 2))
            rw [Finset.card_singleton] at hw; exact fun u hu => le_trans (hw u hu) (by decide)
          · simp only [h1, ↓reduceDIte]
            by_cases h2' : idx - 1 < 2 * k₂ + m₂
            · simp only [h2', ↓reduceDIte]
              split_ifs
              · exact algSupportWtLe_one 8
              · exact algSupportWtLe_zero 8
            · simp only [h2', ↓reduceDIte]; exact algSupportWtLe_zero 8)
      (fun r₀ hr₀ => by
        let wM₁ : Fin (2 * (4 * (n + 8))) → Fin 8 → Nat :=
          fun i j => nwInputMap 8 (matrixSetSystem M₁) i.val j.val
        let fM₁ : (i : Fin (2 * (4 * (n + 8)))) → (j : Fin 8) → wM₁ i j < 2 * k₂ → Fin k₂ :=
          fun i j hw => ⟨wM₁ i j / 2, by omega⟩
        refine nwXor_block_wt M₁ (inVal ∘ muxInputMap K G₁.inLen)
          (fun i => finMapSupport (wM₁ i) (fM₁ i))
          (fun i => finMapSupport_card_le (wM₁ i) (fM₁ i))
          (fun i idx => by
            rw [hin1_eq]; apply hmod3_mem; intro hw
            by_cases hj : idx < 8
            · have hlt : nwInputMap 8 (matrixSetSystem M₁) i.val idx < 4 * (n + 8) := by
                by_contra hge; simp only [hge, ↓reduceIte] at hw; dsimp only [K, k₂] at hw; omega
              simp only [hlt, ↓reduceIte] at hw ⊢
              exact mem_finMapSupport (wM₁ i) (fM₁ i) ⟨idx, hj⟩ hw
            · have heq : nwInputMap 8 (matrixSetSystem M₁) i.val idx = 4 * (n + 8) := by
                dsimp only [nwInputMap]; simp [i.isLt, hj]
              simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hw; dsimp only [K, k₂] at hw; omega) hr₀)
      (fun r₀ hr₀ => by
        rw [hin2_eq]
        exact nwMod3_block_wt A _ (matrixSetSystem A) (fun i => by rw [matrixSetSystem_card, hwtA i])
          (mod3GenInVal_row_supportOn A hwtA _) hr₀)
    refine pc_deg_lb_of_groupAlg_R_wt A hexpA (rhsOfWord (m := m₂) b) (OmegaExt.omegaZModPow_zero F)
      (OmegaExt.omegaZModPow_add F) (by omega) (Nat.mul_div_le _ 3) (by omega)
      (OmegaExt.ofF F) _ hgen_wt hgen_idemp ?_ π
    intro ax hax; obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hax
    dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF, List.nil_append] at hcl_mem
    rcases List.mem_append.mp hcl_mem with hgates | hout
    · have h0 := (gatesCNF_eval₂_eq_zero ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k₂).comp (OmegaExt.ofF F))
        G b hwf hpure inVal (fun idx _ => hin_idemp idx)).2 cl hgates
      change MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k₂).comp (OmegaExt.ofF F))
        _ (clausePoly F cl) = 0 at h0
      rw [h0, cosetROp_zero]
    · obtain ⟨t, ht, hev_t⟩ := outClauses_eval₂_eq
        ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k₂).comp (OmegaExt.ofF F)) G b hwf inVal cl hout
      have htM : t < 2 * m₂ := by rw [hG_out] at ht; dsimp only [M, m₂] at ht ⊢; omega
      have hG₂_out : t < G₂.outputs.length := by rw [hm₂]; dsimp only [M, m₂] at htM ⊢; omega
      have hget : G₂.outputs.getD t 0 = G₂.outputs[t]'hG₂_out := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG₂_out, Option.getD_some]
      have hout_t := hout_eq t ht
      simp only [Bool.false_eq_true, ↓reduceIte, hin2_eq, hget] at hout_t
      have hev_t' : (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar (OmegaExt F) 3 k₂).comp
          (OmegaExt.ofF F)) (fun v : Fin (G.inLen + G.gates.length) =>
            if v.val < G.inLen then inVal v.val
            else (evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k₂) inVal G.gates []).getD
              (v.val - G.inLen) 0)) (clausePoly F cl) =
          if lookup b t then 1 - (evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k₂) inVal G.gates []).getD
              (G.outputs[t]'ht) 0
          else (evalAlgPureList (ZModGroupAlg (OmegaExt F) 3 k₂) inVal G.gates []).getD
              (G.outputs[t]'ht) 0 := hev_t
      rw [hev_t', hout_t]
      exact nwMod3MaskedCircuit_out_val_kill h3 A hexpA hwtA (by omega) (Nat.mul_div_le _ 3) (by omega) b t htM
  · let k₁ := 4 * (n + 8); let m₁ := 2 * (4 * (n + 8))
    let inVal₁ : Nat → ZModGroupAlg F 2 k₁ := fun idx => if h : idx < k₁ then mod2Gen F ⟨idx, h⟩ else 0
    let inVal : Nat → ZModGroupAlg F 2 k₁ := fun idx => if idx = 0 then 1 else inVal₁ (idx - 1)
    have hin_idemp : ∀ idx, inVal idx ^ 2 = inVal idx := fun idx => by
      dsimp only [inVal, inVal₁]; split_ifs with h0 h1 <;> [ring; exact mod2Gen_idemp_pub h2 ⟨idx - 1, h1⟩; ring]
    have hin1_eq : inVal ∘ muxInputMap K G₁.inLen = inVal₁ := by
      funext idx; dsimp only [inVal, inVal₁, Function.comp_apply, muxInputMap, G₁]
      rw [hG₁_sz.1]
      by_cases hi : idx < 4 * (n + 8)
      · simp only [hi, ↓reduceIte, show idx + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      · simp only [hi, ↓reduceIte, show 1 + K ≠ 0 by omega, Nat.add_sub_cancel_left,
          show ¬ K < k₁ by dsimp only [K, k₁]; omega, show ¬ idx < k₁ by dsimp only [k₁]; omega, ↓reduceDIte]
    obtain ⟨hgen_wt, hgen_idemp, hout_eq⟩ := muxMulti_eval_wt_idemp (W₀ := 17) K M G₁ G₂
      hwf₁ hpure₁ hwf₂ hpure₂ hm₁ hm₂ true inVal rfl hin_idemp
      (fun idx _ => by
        dsimp only [inVal, inVal₁]; split_ifs with h0 h1
        · exact algSupportWtLe_one 17
        · have hw := algSupportOn_imp_wt ({⟨idx - 1, h1⟩} : Finset (Fin k₁))
            (mod2Gen_algSupportOn (F := F) ⟨idx - 1, h1⟩)
          rw [Finset.card_singleton] at hw; exact fun u hu => le_trans (hw u hu) (by omega)
        · exact algSupportWtLe_zero 17)
      (fun r₀ hr₀ => by
        rw [hin1_eq]
        exact nwXor_block_wt M₁ inVal₁ (matrixSetSystem M₁)
          (fun i => by rw [matrixSetSystem_card, hwtM₁ i]; decide)
          (fun i idx => by
            by_cases hidx : idx < 8
            · obtain ⟨hmem, hnw⟩ := nwXorCircuit_col_at M₁ hwtM₁ i idx hidx
              let rs := rowSupport M₁ i; let col := rs[idx]'(by dsimp only [rs]; rw [hwtM₁ i]; exact hidx)
              dsimp only [inVal₁]; rw [hnw]; split_ifs with hlt
              · exact algSupportOn_mono (Finset.singleton_subset_iff.mpr hmem) (mod2Gen_algSupportOn col)
              · exact absurd col.isLt hlt
            · dsimp only [inVal₁, nwInputMap]; simp only [i.isLt, ↓reduceDIte, hidx, ↓reduceIte,
                show ¬ (4 * (n + 8) < k₁) by dsimp only [k₁]; omega]
              exact algSupportOn_zero _) hr₀)
      (fun r₀ hr₀ => by
        let wA : Fin (4 * (n + 8)) → Fin 17 → Nat :=
          fun i j => mod3MaskedWireMap A 8 i j.val
        let fA : (i : Fin (4 * (n + 8))) → (j : Fin 17) → wA i j < k₁ → Fin k₁ :=
          fun i j hw => ⟨wA i j, hw⟩
        refine nwMod3_block_wt A (inVal ∘ muxInputMap K G₂.inLen)
          (fun i => finMapSupport (wA i) (fA i))
          (fun i => finMapSupport_card_le (wA i) (fA i))
          (fun i idx => by
            dsimp only [Function.comp_apply, muxInputMap, G₂]; rw [hG₂_sz.1]
            have hltK : mod3MaskedWireMap A 8 i idx < 2 * (n + 8) + 4 * (n + 8) ↔ idx < 17 := by
              by_cases h17 : idx < 17
              · exact ⟨fun _ => h17, fun _ => mod3MaskedWireMap_lt A hwtA i h17⟩
              · have heq : mod3MaskedWireMap A 8 i idx = 2 * (n + 8) + 4 * (n + 8) := by
                  dsimp only [mod3MaskedWireMap]
                  simp only [show ¬ idx < 2 * 8 by omega, ↓reduceIte, show idx ≠ 2 * 8 by omega]
                rw [heq]; exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h h17⟩
            split_ifs with hm
            · dsimp only [inVal, inVal₁]; simp only [show mod3MaskedWireMap A 8 i idx + 1 ≠ 0 by omega,
                ↓reduceIte, Nat.add_sub_cancel]
              split_ifs with hwk
              · have hmem : (⟨mod3MaskedWireMap A 8 i idx, hwk⟩ : Fin k₁) ∈ finMapSupport (wA i) (fA i) :=
                  mem_finMapSupport (wA i) (fA i) ⟨idx, hltK.mp hm⟩ hwk
                exact algSupportOn_mono (Finset.singleton_subset_iff.mpr hmem) (mod2Gen_algSupportOn _)
              · exact algSupportOn_zero _
            · dsimp only [inVal, inVal₁]; simp only [show 1 + K ≠ 0 by omega, ↓reduceIte,
                Nat.add_sub_cancel_left, show ¬ K < k₁ by dsimp only [K, k₁]; omega, ↓reduceDIte]
              exact algSupportOn_zero _) hr₀)
    let bZ : Fin m₁ → ZMod 2 := fun i => if lookup b i.val then 1 else 0
    have hid_hom : ((ZModGroupAlg.ofScalar F 2 k₁).comp (RingHom.id F)) = ZModGroupAlg.ofScalar F 2 k₁ := by
      ext x; rfl
    have hdeg1 : ((4 * (n + 8)) / 604 / 3 - 18) / 17 < π.deg := by
      refine pc_deg_lb_of_groupAlg_R_wt M₁ hexpM₁ bZ (mod2SignPow_zero F) (mod2SignPow_add F)
        (by omega) (Nat.mul_div_le _ 3) (by omega) (RingHom.id F) _ hgen_wt hgen_idemp ?_ π
      intro ax hax; obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hax; rw [hid_hom]
      dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF, List.nil_append] at hcl_mem
      rcases List.mem_append.mp hcl_mem with hgates | hout
      · have h0 := (gatesCNF_eval₂_eq_zero (ZModGroupAlg.ofScalar F 2 k₁) G b hwf hpure inVal
          (fun idx _ => hin_idemp idx)).2 cl hgates
        change MvPolynomial.eval₂Hom (ZModGroupAlg.ofScalar F 2 k₁) _ (clausePoly F cl) = 0 at h0
        rw [h0, cosetROp_zero]
      · obtain ⟨t, ht, hev_t⟩ := outClauses_eval₂_eq (ZModGroupAlg.ofScalar F 2 k₁) G b hwf inVal cl hout
        have htM : t < m₁ := by rw [hG_out] at ht; dsimp only [M, m₁] at ht ⊢; omega
        have hG₁_out : t < G₁.outputs.length := by rw [hm₁]; dsimp only [M, m₁] at htM ⊢; omega
        have hget : G₁.outputs.getD t 0 = G₁.outputs[t]'hG₁_out := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG₁_out, Option.getD_some]
        have hout_t := hout_eq t ht
        simp only [↓reduceIte, hin1_eq, hget] at hout_t
        have hev_t' : (MvPolynomial.eval₂Hom (ZModGroupAlg.ofScalar F 2 k₁)
            (fun v : Fin (G.inLen + G.gates.length) =>
              if v.val < G.inLen then inVal v.val
              else (evalAlgPureList (ZModGroupAlg F 2 k₁) inVal G.gates []).getD
                (v.val - G.inLen) 0)) (clausePoly F cl) =
            if lookup b t then 1 - (evalAlgPureList (ZModGroupAlg F 2 k₁) inVal G.gates []).getD
                (G.outputs[t]'ht) 0
            else (evalAlgPureList (ZModGroupAlg F 2 k₁) inVal G.gates []).getD
                (G.outputs[t]'ht) 0 := hev_t
        rw [hev_t', hout_t]
        exact nwXorCircuit_out_val_kill h2 M₁ hexpM₁ hwtM₁ (by omega) (Nat.mul_div_le _ 3) (by omega) b t htM
    have hD_le : ((n + 8) / 854 / 3 - 9) / 8 ≤ ((4 * (n + 8)) / 604 / 3 - 18) / 17 := by
      rw [Nat.div_div_eq_div_mul (n + 8) 854 3, Nat.div_div_eq_div_mul (4 * (n + 8)) 604 3]; omega
    exact lt_of_le_of_lt hD_le hdeg1

/-- **Uniform All-Field `PC_F` Degree Lower Bound (`nwAllFieldCircuit_pc_deg_lb`):**
for **every** field `F`, `((n + 8) / 854 / 3 - 9) / 8 < π.deg` whenever `50000 ≤ n`. -/
theorem nwAllFieldCircuit_pc_deg_lb {F : Type} [Field F] (n : Nat) (hn : 50000 ≤ n)
    (b : Word) (hb : b.length = 8 * (n + 8))
    (π : PCProof F ((tauCNF (nwAllFieldCircuit n) b).map (clausePoly F))) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg :=
  muxAllField_pc_deg_lb n hn (explicitExpanderMat (4 * (n + 8))) (explicitExpanderMat4x (n + 8))
    (explicitExpanderMat_exactRowWeight (4 * (n + 8)) (by omega))
    (explicitExpanderMat_boundary_expander (4 * (n + 8)) (by omega))
    (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
    (explicitExpanderMat4x_boundary_expander (n + 8) (by omega)) b hb π

/-- Degree lower bound in `PC_F` for `nwAllFieldGen` across **every** field `F` (`50000 ≤ n`). -/
theorem nwAllFieldGen_pc_deg_lb {F : Type} [Field F] (n : Nat) (hn : 50000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (nwAllFieldGen.circ n) b)
    (π : PCProof F ((tauCNF (nwAllFieldGen.circ n) b).map (clausePoly F))) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg :=
  nwAllFieldCircuit_pc_deg_lb n hn b (by simpa [nwAllFieldGen, (nwAllFieldCircuit_size n).2.1] using hb.1) π

/-- Degree lower bound in `PCR_F` for `nwAllFieldGen` across **every** field `F` (`50000 ≤ n`). -/
theorem nwAllFieldGen_pcr_deg_lb {F : Type} [Field F] (n : Nat) (hn : 50000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (nwAllFieldGen.circ n) b)
    (π : PCRProof F (tauCNF (nwAllFieldGen.circ n) b)) :
    ((n + 8) / 854 / 3 - 9) / 8 < π.deg := by
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ : Fin ((nwAllFieldGen.circ n).inLen +
    (nwAllFieldGen.circ n).gates.length) => ⟨0, Nat.zero_lt_one⟩) π
  exact lt_of_lt_of_le (nwAllFieldGen_pc_deg_lb n hn b hb π') hdeg

/-- **Universal All-Field `2^{Ω(n)}` Exponential Monomial-Size Lower Bound (`PCR_F`):**
for **every** field `F`, every `PCR_F` refutation of `τ(nwAllFieldGen)_b` requires size
`≥ 2 ^ (n / 10000000000000)` (`10000000000000 ≤ n`). -/
theorem nwAllFieldGen_pcr_exp_lb_all_fields {F : Type} [Field F]
    (n : Nat) (hn : 10000000000000 ≤ n) (b : Word) (hb : IsAvoidSolution (nwAllFieldGen.circ n) b)
    (π : PCRProof F (tauCNF (nwAllFieldGen.circ n) b)) :
    2 ^ (n / 10000000000000) ≤ π.size := by
  have hips := AlekhnovichRazborovExpanderPC.pcr_degree_to_monomial_size_lb
    (fun π' => nwAllFieldGen_pcr_deg_lb n (by omega) b hb π') π
  let cmax := cnfMaxLen (tauCNF (nwAllFieldGen.circ n) b)
  have hmax3 : cmax ≤ 3 := tauCNF_cnfMaxLen_le (nwAllFieldGen.circ n) b
  have hN_eq : (nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length = 1802 * (n + 8) + 2 := by
    have hs := nwAllFieldCircuit_size n
    have hg1 : (nwAllFieldMod2Branch n).gates.length = 8 * (n + 8) * 57 := by
      have h := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.2
      have hxor : (xorCircuit 8).gates.length = 57 := by decide
      rw [nwAllFieldMod2Branch, h, hxor]; ring
    have hg2 : (nwAllFieldMod3Branch n).gates.length = 4 * (n + 8) * 321 := by
      rw [nwAllFieldMod3Branch, (nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.2]
    change (nwAllFieldCircuit n).inLen + (nwAllFieldCircuit n).gates.length = 1802 * (n + 8) + 2
    rw [hs.1, hs.2.2, hg1, hg2]; ring
  have hw_ge : n / 25000 ≤ ((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1) := by
    rw [Nat.div_div_eq_div_mul (n + 8) 854 3]; omega
  have hexp_ge : n / 10000000000000 ≤ (((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1)) ^ 2 /
      (8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length)) := by
    rw [hN_eq]; refine (Nat.le_div_iff_mul_le (by omega : 0 < 8 * (1802 * (n + 8) + 2))).mpr ?_
    have hsq : (n / 25000) * (n / 25000) ≤ (((n + 8) / 854 / 3 - 9) / 8 + 1 - (cmax + 1)) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hw_ge hw_ge
    have h1 : 25000 * (n / 25000) + 24999 ≥ n := by omega
    have h2' : 10000000000000 * (n / 10000000000000) ≤ n := Nat.mul_div_le n 10000000000000
    exact le_trans (by nlinarith) hsq
  exact le_trans (Nat.pow_le_pow_right (by decide) hexp_ge) hips

/-- **Universal All-Field `HardFor` Theorem (`nwAllFieldGen_hardFor_all_fields`):**
for **every** field `F`, `nwAllFieldGen` is unconditionally hard for `PCR_F`, `PC_F`, and `AlgNS_F`. -/
theorem nwAllFieldGen_hardFor_all_fields (F : Type) [Field F] :
    HardFor (pcrCNFSystem F) nwAllFieldGen ∧
    HardFor (pcCNFSystem F) nwAllFieldGen ∧
    HardFor (algNSCNFSystem F) nwAllFieldGen := by
  have hpcr : HardFor (pcrCNFSystem F) nwAllFieldGen := by
    intro c d
    obtain ⟨n₁, hn₁⟩ := ABSRWGenerator.poly_lt_two_pow_div c d 2000 16001 10000000000000 (by decide)
    refine ⟨max 10000000000000 n₁, fun n hn b hb π => ?_⟩
    have hlb := nwAllFieldGen_pcr_exp_lb_all_fields n (le_trans (le_max_left _ _) hn) b hb π
    have hpoly := hn₁ n (le_trans (le_max_right _ _) hn)
    have hts : nwAllFieldGen.tauSize n + 1 ≤ 2000 * n + 16001 := by
      have := nwAllFieldGen_tauSize_le n; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hts d)) hpoly) hlb
  have hpc := hardFor_of_bussPSimulates (pcr_p_simulates_pc F) hpcr
  exact ⟨hpcr, hpc, hardFor_of_bussPSimulates (pc_p_simulates_algNS F) hpc⟩

/-- **Prime-Field `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}` Incomparability & Generator Separation:**
combines bidirectional `PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3))` and
`PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3))` with explicit `τ(abrwLinearPCGen)`
non-simulation across **every** characteristic-`2` vs non-characteristic-`2` field pair. -/
theorem pcr_prime_field_incomp_via_abrw :
    AlekhnovichRazborovExpanderPC.PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
    AlekhnovichRazborovExpanderPC.PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
    (∀ (F₂ F₃ : Type) [Field F₂] [Field F₃], (2 : F₂) = 0 → (2 : F₃) ≠ 0 →
      ¬ BussFregePHP.PSimulates (pcrCNFSystem F₃) (pcrCNFSystem F₂) ∧
      ¬ BussFregePHP.PSimulates (pcCNFSystem F₃) (pcCNFSystem F₂)) := by
  have hinc := AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability
  refine ⟨hinc.1, hinc.2.1, fun F₂ F₃ _ _ h2 hne => ?_⟩
  refine ⟨fun hsim => hardFor_not_polyBoundedOn
    (hardFor_of_bussPSimulates hsim (abrwLinearPCGen_hardFor_ne_two hne).1)
    (abrwLinearPCGen_polyBoundedOn_char_two h2).2,
    fun hsim => hardFor_not_polyBoundedOn
    (hardFor_of_bussPSimulates hsim (abrwLinearPCGen_hardFor_ne_two hne).2.1)
    (abrwLinearPCGen_polyBoundedOn_char_two h2).1⟩

/-- **Master Module-3 Algebraic Generator Lower-Bound Summary:**
collects the characteristic-`2` phase transition on `abrwLinearPCGen`, the characteristic-`≠ 3`
`nwMod3MaskedGen` lower bounds, the universal all-field `nwAllFieldGen` lower bounds, and
`PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}` incomparability. -/
theorem abrw_algebraic_generator_lower_bound_summary :
    (∀ F : Type, [Field F] →
      ((2 : F) = 0 → PolyBoundedOn (pcCNFSystem F) abrwLinearPCGen ∧
        PolyBoundedOn (pcrCNFSystem F) abrwLinearPCGen) ∧
      ((2 : F) ≠ 0 → HardFor (pcrCNFSystem F) abrwLinearPCGen ∧
        HardFor (pcCNFSystem F) abrwLinearPCGen ∧ HardFor (algNSCNFSystem F) abrwLinearPCGen)) ∧
    (∀ F : Type, [Field F] → (3 : F) ≠ 0 →
      HardFor (pcrCNFSystem F) nwMod3MaskedGen ∧
      HardFor (pcCNFSystem F) nwMod3MaskedGen ∧
      HardFor (algNSCNFSystem F) nwMod3MaskedGen) ∧
    (∀ F : Type, [Field F] →
      HardFor (pcrCNFSystem F) nwAllFieldGen ∧
      HardFor (pcCNFSystem F) nwAllFieldGen ∧
      HardFor (algNSCNFSystem F) nwAllFieldGen) ∧
    (AlekhnovichRazborovExpanderPC.PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
     AlekhnovichRazborovExpanderPC.PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3))) :=
  ⟨fun F => abrwLinearPCGen_char_two_phase_transition F,
   fun _ _ h3 => nwMod3MaskedGen_hardFor_ne_three h3,
   fun F => nwAllFieldGen_hardFor_all_fields F,
   ⟨pcr_prime_field_incomp_via_abrw.1, pcr_prime_field_incomp_via_abrw.2.1⟩⟩


end PNP.ABRWAllFieldGeneratorLowerBound
