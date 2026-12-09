/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QBFPolynomialCalculusDegreeCore

/-!
# Finite-Field `PDL → AC⁰[p]`, `Q-PC` Field Incomparability, & Tree-Like `Q-C-Frege ↔ C-UDL`

This module formalizes Sections 5 and 6 (Lemmas 19–24 and Theorems 25–26) of Olaf Beyersdorff,
Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann (*Polynomial Calculus for Quantified
Boolean Logic: Lower Bounds Through Circuits and Degree*, *MFCS 2024*, LIPIcs 306, pp. 27:1–27:15,
`doi:10.4230/LIPIcs.MFCS.2024.27`), building on `PNP.QBFPolynomialCalculusDegreeCore`:

1. **Finite-Field `PDL → AC⁰[p]` Compilation & `MOD_r` Lower Bounds (Section 1 — Lemmas 19–22):**
   - `symmNandCircuit` and `pdl_to_qpc_qCircuit`: explicit quadratic-gate `NandCircuit` compiler
     for symmetric Boolean functions and reverse `PDL → NormalQPCProof` bridge for
     `qCircuitBlockQBF`.
   - `pdl_extField_to_primeField` (**Lemma 19**): compiling `PDL(𝔽_{p^k})` to `PDL(𝔽_p)` via a
     `ZMod p`-basis with `k`-fold blowup.
   - `pdl_fp_to_ac0p` and `pdl_extField_to_ac0p` (**Proposition 20** & **Corollary 21**): compiling
     `PDL(𝔽_{p^k})` into constant-depth `AC0pDagCircuit n p` of size `O(p · k · |L| + n)`, yielding
     superpolynomial `MOD_r` lower bounds via Smolensky's theorem (**Corollary 22**).
2. **`balance_{2n}` Reductions & Full `Q-PC` Field Incomparability (Section 2 — Prop 23, Cor 24, Thm 25):**
   - `pdl_balance_to_ac0p_modQ` (**Proposition 23**) and `pdl_extField_balance_not_poly`
     (**Corollary 24**): compiling any `PDL(𝔽_p)` for `balance_{2n}` into a constant-depth
     `AC0pDagCircuit n p` of size `O(p · n · |L|)` for `MOD_q`, ruling out polynomial-size
     `PDL(F)` over every finite field `F`.
   - `qpc_finite_field_char_incomparability` (**Theorem 25(1)**) and
     `qpc_finite_vs_charZero_incomparability` (**Theorem 25(2)**), unified in
     `bhks24_thm25_qpc_field_incomparability` (**Theorem 25**): `Q-PC(F) ⋈_p Q-PC(G)` both when
     `F, G` are finite fields of distinct prime characteristics and when `F` is a finite field and
     `G` embeds into `ℂ`.
3. **Unbounded-Alternation Tree-Like `Q-C-Frege ↔ C-UDL` (Section 3 — Theorem 26):**
   - `treeQCFrege_equiv_cudl` (**Theorem 26**): constructive bidirectional polynomial equivalence
     between tree-like `Q-C-Frege` refutation size and `C-UDL` countermodel size for closed prenex
     QBFs of arbitrary (unbounded) quantifier alternation.

## References

- Olaf Beyersdorff, Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann, *Polynomial Calculus
  for Quantified Boolean Logic: Lower Bounds Through Circuits and Degree*, MFCS 2024, LIPIcs 306,
  pp. 27:1–27:15, 2024, `doi:10.4230/LIPIcs.MFCS.2024.27`.
- Olaf Beyersdorff and Luke Hinde, *Characterising tree-like Frege proofs for QBF*, Information
  and Computation 268:104440, 2019, `doi:10.1016/j.ic.2019.05.002`.
- Roman Smolensky, *On representations by low-degree polynomials*, FOCS 1993, pp. 130–138, 1993,
  `doi:10.1109/SFCS.1993.366874`.
-/

set_option autoImplicit false

namespace PNP.QBFPolynomialCalculusDegreeLB

open PNP.BHKS24QBFPolyCalculusPDL
open PNP.QBFPolynomialCalculusDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.Smol93HilbertDimensionCore (Cube)
open PNP.Smol93ExactModAndMajDegreeCore (hammingWeight hammingWeight_le majBool modQBool modQZeroBool)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)

/-! ## Section 1: Finite-Field `PDL → AC⁰[p]` Compilation & Characteristic Incomparability (BHKS §5) -/


/-- **BHKS Proposition 20 (`pdl_fp_to_ac0p`):**
For any prime `p` (`[Fact p.Prime]`), any `L : PDL (ZMod p) n s`, and any output index `z : Fin s`,
there exists an explicit `AC0pDagCircuit n p` `C` of depth `C.depth ≤ 4` (hence `≤ 6`) and size
`C.size ≤ n + (p + 3) * L.size + 2` computing `x ↦ L.eval x z`. -/
theorem pdl_fp_to_ac0p {p n s : Nat} [Fact p.Prime] (L : PDL (ZMod p) n s) (z : Fin s) :
    ∃ C : AC0pDagCircuit n p,
      C.depth ≤ 4 ∧
      C.size ≤ n + (p + 3) * L.size + 2 ∧
      ∀ x : Cube n, C.eval x = L.eval x z := by
  classical
  let R := L.rules.length
  let ruleMons (q : TwinPoly (ZMod p) n) : List (Fin (2 * n) →₀ Nat) :=
    q.support.toList.flatMap fun m => List.replicate (q.coeff m).val m
  let allMons : List (Nat × (Fin (2 * n) →₀ Nat)) :=
    (List.finRange R).flatMap fun rIdx =>
      (ruleMons (L.rules[rIdx.val]'rIdx.isLt).1).map fun m => (rIdx.val, m)
  let M := allMons.length
  let numG := n + M + 3 * R + 2
  let gatesFn (i : Fin numG) : AC0pGateOp (n + i.val) :=
    if _ : i.val < n then
      .not ⟨i.val, by omega⟩
    else if h1 : i.val < n + M then
      let k : Nat := i.val - n
      have hk : k < M := by omega
      let m := (allMons[k]'hk).2
      .bigAnd (m.support.map (mkFinEmb (n + i.val) (fun w => w.val)
        (fun w => by have := w.isLt; omega) (fun _ _ h => Fin.ext h)))
    else if _ : i.val < n + M + R then
      let r : Nat := i.val - (n + M)
      let ks := (Finset.univ : Finset (Fin M)).filter fun k => (allMons[k.val]'k.isLt).1 = r
      .modP (ks.map (mkFinEmb (n + i.val) (fun k => 2 * n + k.val)
        (fun k => by have := k.isLt; omega) (fun _ _ h => Fin.ext (by omega))))
    else if _ : i.val < n + M + 2 * R then
      let r : Nat := i.val - (n + M + R)
      .not ⟨2 * n + M + r, by omega⟩
    else if _ : i.val < n + M + 3 * R + 1 then
      let t : Nat := i.val - (n + M + 2 * R)
      if ht : t < R then
        if (L.rules[t]'ht).2 z then
          let prevZeros := ((Finset.univ : Finset (Fin R)).filter fun j => j.val < t).map
            (mkFinEmb (n + i.val) (fun j => 2 * n + M + R + j.val)
              (fun j => by have := j.isLt; omega)
              (fun _ _ h => Fin.ext (by omega)))
          .bigAnd (insert ⟨2 * n + M + t, by omega⟩ prevZeros)
        else .const false
      else
        if L.defaultOut z then
          .bigAnd ((Finset.univ : Finset (Fin R)).map
            (mkFinEmb (n + i.val) (fun j => 2 * n + M + R + j.val)
              (fun j => by have := j.isLt; omega)
              (fun _ _ h => Fin.ext (by omega))))
        else .const false
    else
      .bigOr ((Finset.univ : Finset (Fin (R + 1))).map
        (mkFinEmb (n + i.val) (fun t => 2 * n + M + 2 * R + t.val)
          (fun t => by have := t.isLt; omega)
          (fun _ _ h => Fin.ext (by omega))))
  let outW : Fin (n + numG) := ⟨n + (n + M + 3 * R + 1), by dsimp only [numG]; omega⟩
  let C : AC0pDagCircuit n p := { numGates := numG, output := outW, gates := gatesFn }
  have hCgates : ∀ i, C.gates i = gatesFn i := fun _ => rfl
  have hCout : C.output = outW := rfl
  -- Bound `M ≤ p * (L.size - 1)` so `C.size ≤ n + (p + 3) * L.size + 2`.
  have hM_le : M + 3 * R ≤ (p + 3) * L.size := by
    have hrm : ∀ q : TwinPoly (ZMod p) n, (ruleMons q).length ≤ p * twinLineSize q := fun q => by
      dsimp only [ruleMons]
      have hlen_fl : ∀ ms : List (Fin (2 * n) →₀ Nat),
          (ms.flatMap fun m => List.replicate (q.coeff m).val m).length ≤ p * ms.length := by
        intro ms; induction ms with
        | nil => simp
        | cons m rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_replicate,
              List.length_cons, Nat.mul_succ]
            have hlt : (q.coeff m).val < p := ZMod.val_lt (q.coeff m)
            omega
      calc (q.support.toList.flatMap fun m => List.replicate (q.coeff m).val m).length
          ≤ p * q.support.toList.length := hlen_fl q.support.toList
        _ = p * q.support.card := by rw [Finset.length_toList]
        _ ≤ p * twinLineSize q := Nat.mul_le_mul_left p (le_max_right 1 _)
    have hall_le : ∀ rs : List (Fin R),
        ((rs.flatMap fun rIdx =>
          (ruleMons (L.rules[rIdx.val]'rIdx.isLt).1).map fun m => (rIdx.val, m))).length +
          3 * rs.length ≤
        (p + 3) * (rs.map fun rIdx => twinLineSize (L.rules[rIdx.val]'rIdx.isLt).1).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons rIdx rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            List.map_cons, List.sum_cons]
          have h1 := hrm (L.rules[rIdx.val]'rIdx.isLt).1
          have h2 : 1 ≤ twinLineSize (L.rules[rIdx.val]'rIdx.isLt).1 := le_max_left 1 _
          nlinarith
    have hfin_map : ((List.finRange R).map fun rIdx =>
        twinLineSize (L.rules[rIdx.val]'rIdx.isLt).1) =
        L.rules.map (fun r => twinLineSize r.1) := by
      apply List.ext_getElem (by simp [R])
      intro i hi1 hi2; simp
    have h0 := hall_le (List.finRange R)
    rw [List.length_finRange, hfin_map] at h0
    dsimp only [PDL.size]
    exact le_trans h0 (by nlinarith)
  -- Layer-by-layer depth and evaluation semantics.
  have hd0 : ∀ w : Fin (2 * n), C.wireDepth ⟨w.val, by dsimp [C, numG]; omega⟩ = 0 := fun w => by
    unfold AC0pDagCircuit.wireDepth
    by_cases hw : w.val < n
    · simp [hw]
    · have h0 : w.val - n < n := by omega
      simp only [hw, ↓reduceDIte, hCgates]; dsimp only [gatesFn]; simp only [h0, ↓reduceDIte]
      unfold AC0pDagCircuit.wireDepth; simp [h0]
  have hev0 : ∀ (x : Cube n) (w : Fin (2 * n)),
      C.evalWire x ⟨w.val, by dsimp [C, numG]; omega⟩ =
        if h : w.val < n then x ⟨w.val, h⟩ else !(x ⟨w.val - n, by omega⟩) := fun x w => by
    unfold AC0pDagCircuit.evalWire
    by_cases hw : w.val < n
    · simp [hw]
    · have h0 : w.val - n < n := by omega
      simp only [hw, ↓reduceDIte, hCgates]; dsimp only [gatesFn]; simp only [h0, ↓reduceDIte]
      unfold AC0pDagCircuit.evalWire; simp [h0]
  have hd1 : ∀ k : Fin M, C.wireDepth ⟨2 * n + k.val, by dsimp [C, numG]; omega⟩ ≤ 1 := fun k => by
    unfold AC0pDagCircuit.wireDepth
    have hnlt : ¬ 2 * n + k.val < n := by omega
    have hnot0 : ¬ n + k.val < n := by omega
    have h1 : n + k.val < n + M := by omega
    have hsub : 2 * n + k.val - n = n + k.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, h1, ↓reduceDIte]
    rw [Nat.one_add]; refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
    rcases Finset.mem_map.mp hu with ⟨w, _, rfl⟩
    exact le_of_eq (hd0 w)
  have hev1 : ∀ (x : Cube n) (k : Fin M),
      C.evalWire x ⟨2 * n + k.val, by dsimp [C, numG]; omega⟩ =
        twinMonSat x (allMons[k.val]'k.isLt).2 := fun x k => by
    unfold AC0pDagCircuit.evalWire
    have hnlt : ¬ 2 * n + k.val < n := by omega
    have hnot0 : ¬ n + k.val < n := by omega
    have h1 : n + k.val < n + M := by omega
    have hsub : 2 * n + k.val - n = n + k.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, h1, ↓reduceDIte, Nat.add_sub_cancel_left, twinMonSat]
    apply decide_eq_decide.mpr
    simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
    · have hw' : C.evalWire x ⟨w.val, by dsimp [C, numG]; omega⟩ = true := h w hw
      rw [hev0 x w] at hw'
      by_cases hlt : w.val < n <;> simp [hlt] at hw' ⊢ <;> exact hw'
    · refine (hev0 x w).trans ?_
      have hw' := h w hw
      by_cases hlt : w.val < n <;> simp [hlt] at hw' ⊢ <;> exact hw'
  have hd2a : ∀ r : Fin R, C.wireDepth ⟨2 * n + M + r.val, by dsimp [C, numG]; omega⟩ ≤ 2 := fun r => by
    unfold AC0pDagCircuit.wireDepth
    have hnlt : ¬ 2 * n + M + r.val < n := by omega
    have hsub : 2 * n + M + r.val - n = n + M + r.val := by omega
    have hnot0 : ¬ n + M + r.val < n := by omega
    have hnot1 : ¬ n + M + r.val < n + M := by omega
    have h2 : n + M + r.val < n + M + R := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, hnot1, h2, ↓reduceDIte]
    rw [Nat.one_add]; refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
    rcases Finset.mem_map.mp hu with ⟨k, _, rfl⟩
    exact hd1 k
  have hev2a : ∀ (x : Cube n) (r : Fin R),
      C.evalWire x ⟨2 * n + M + r.val, by dsimp [C, numG]; omega⟩ =
        decide (evalTwin x (L.rules[r.val]'r.isLt).1 ≠ 0) := fun x r => by
    unfold AC0pDagCircuit.evalWire
    have hnlt : ¬ 2 * n + M + r.val < n := by omega
    have hsub : 2 * n + M + r.val - n = n + M + r.val := by omega
    have hnot0 : ¬ n + M + r.val < n := by omega
    have hnot1 : ¬ n + M + r.val < n + M := by omega
    have h2 : n + M + r.val < n + M + R := by omega
    have hc0 : ¬ 2 * n + M + r.val - n < n := by omega
    have hc1 : ¬ 2 * n + M + r.val - n < n + M := by omega
    have hc2 : 2 * n + M + r.val - n < n + M + R := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hc0, hc1, hc2, ↓reduceDIte]
    have hr_sub : 2 * n + M + r.val - n - (n + M) = r.val := by omega
    let ks := (Finset.univ : Finset (Fin M)).filter fun k =>
      (allMons[k.val]'k.isLt).1 = 2 * n + M + r.val - n - (n + M)
    let emb := mkFinEmb (n + (2 * n + M + r.val - n)) (fun k : Fin M => 2 * n + k.val)
      (fun k => by have := k.isLt; omega) (fun _ _ h => Fin.ext (by omega))
    have hcard_eq : ((ks.map emb).filter
        (fun u => C.evalWire x ⟨u.val, by dsimp [C, numG]; have := u.isLt; have := r.isLt; omega⟩ = true)).card =
        allMons.countP (fun pm => decide (pm.1 = r.val) && twinMonSat x pm.2) := by
      have hmap_flt : (ks.map emb).filter
          (fun u => C.evalWire x ⟨u.val, by dsimp [C, numG]; have := u.isLt; have := r.isLt; omega⟩ = true) =
          (Finset.univ.filter fun k : Fin M =>
            (decide ((allMons[k.val]'k.isLt).1 = r.val) &&
              twinMonSat x (allMons[k.val]'k.isLt).2) = true).map emb := by
        ext u; simp only [Finset.mem_filter, Finset.mem_map, ks, hr_sub, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨k, hkr, rfl⟩, hev_u⟩
          exact ⟨k, ⟨hkr, (hev1 x k).symm.trans hev_u⟩, rfl⟩
        · rintro ⟨k, ⟨hkr, hms⟩, rfl⟩
          exact ⟨⟨k, hkr, rfl⟩, (hev1 x k).trans hms⟩
      rw [hmap_flt, Finset.card_map]
      exact card_filter_fin_eq_countP allMons (fun pm => decide (pm.1 = r.val) && twinMonSat x pm.2)
    rw [hcard_eq]
    -- Evaluate `allMons.countP` modulo `p` via `countP_flatMap_eq_sum`.
    let q_r := (L.rules[r.val]'r.isLt).1
    have hcnt_eq : allMons.countP (fun pm => decide (pm.1 = r.val) && twinMonSat x pm.2) =
        ∑ m ∈ q_r.support, if twinMonSat x m then (q_r.coeff m).val else 0 := by
      dsimp only [allMons]
      rw [countP_flatMap_eq_sum]
      have hmap_r : ((List.finRange R).map fun rIdx =>
          ((ruleMons (L.rules[rIdx.val]'rIdx.isLt).1).map fun m => (rIdx.val, m)).countP
            (fun pm => decide (pm.1 = r.val) && twinMonSat x pm.2)) =
          (List.finRange R).map fun rIdx =>
            if rIdx = r then (ruleMons q_r).countP (twinMonSat x) else 0 := by
        refine List.map_congr_left fun rIdx _ => ?_
        rw [List.countP_map]
        by_cases hrr : rIdx = r
        · subst hrr; simp only [↓reduceIte]; congr 1; funext m; simp [Function.comp]
        · have hne : rIdx.val ≠ r.val := fun h => hrr (Fin.ext h)
          simp only [hrr, ↓reduceIte]
          exact List.countP_eq_zero.mpr fun m _ => by simp [Function.comp, hne]
      rw [hmap_r]
      have hsum_single : ((List.finRange R).map fun rIdx =>
          if rIdx = r then (ruleMons q_r).countP (twinMonSat x) else 0).sum =
          (ruleMons q_r).countP (twinMonSat x) := by
        rw [← Fin.sum_univ_def]; simp
      rw [hsum_single]
      dsimp only [ruleMons]
      rw [countP_flatMap_eq_sum]
      have hrep : ∀ m : Fin (2 * n) →₀ Nat,
          (List.replicate (q_r.coeff m).val m).countP (twinMonSat x) =
            if twinMonSat x m then (q_r.coeff m).val else 0 := fun m => by
        cases hm : twinMonSat x m <;> simp [List.countP_replicate, hm]
      have hmap_m : (q_r.support.toList.map fun m =>
          (List.replicate (q_r.coeff m).val m).countP (twinMonSat x)) =
          q_r.support.toList.map (fun m => if twinMonSat x m then (q_r.coeff m).val else 0) :=
        List.map_congr_left fun m _ => hrep m
      have hsum_toList : ∀ (s : Finset (Fin (2 * n) →₀ Nat)) (f : (Fin (2 * n) →₀ Nat) → Nat),
          (s.toList.map f).sum = ∑ m ∈ s, f m := fun s f => by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hmap_m, hsum_toList]
    rw [hcnt_eq]
    -- Cast to `ZMod p`: `N % p ≠ 0 ↔ (N : ZMod p) ≠ 0`, and `(N : ZMod p) = evalTwin x q_r`!
    have hcast_eq : ((∑ m ∈ q_r.support,
        if twinMonSat x m then (q_r.coeff m).val else 0 : Nat) : ZMod p) =
        evalTwin x q_r := by
      rw [Nat.cast_sum, evalTwin_eq_sum_twinMonSat x q_r]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · exact ZMod.natCast_zmod_val (q_r.coeff m)
      · simp
    apply decide_eq_decide.mpr
    rw [← hcast_eq, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hd2b : ∀ r : Fin R,
      C.wireDepth ⟨2 * n + M + R + r.val, by dsimp [C, numG]; omega⟩ ≤ 2 := fun r => by
    unfold AC0pDagCircuit.wireDepth
    have hnlt : ¬ 2 * n + M + R + r.val < n := by omega
    have hsub : 2 * n + M + R + r.val - n = n + M + R + r.val := by omega
    have hnot0 : ¬ n + M + R + r.val < n := by omega
    have hnot1 : ¬ n + M + R + r.val < n + M := by omega
    have hnot2 : ¬ n + M + R + r.val < n + M + R := by omega
    have h3 : n + M + R + r.val < n + M + 2 * R := by omega
    have hsub2 : n + M + R + r.val - (n + M + R) = r.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, hnot1, hnot2, h3, ↓reduceDIte, hsub2]
    exact hd2a r
  have hev2b : ∀ (x : Cube n) (r : Fin R),
      C.evalWire x ⟨2 * n + M + R + r.val, by dsimp [C, numG]; omega⟩ =
        decide (evalTwin x (L.rules[r.val]'r.isLt).1 = 0) := fun x r => by
    unfold AC0pDagCircuit.evalWire
    have hnlt : ¬ 2 * n + M + R + r.val < n := by omega
    have hsub : 2 * n + M + R + r.val - n = n + M + R + r.val := by omega
    have hnot0 : ¬ n + M + R + r.val < n := by omega
    have hnot1 : ¬ n + M + R + r.val < n + M := by omega
    have hnot2 : ¬ n + M + R + r.val < n + M + R := by omega
    have h3 : n + M + R + r.val < n + M + 2 * R := by omega
    have hsub2 : n + M + R + r.val - (n + M + R) = r.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, hnot1, hnot2, h3, ↓reduceDIte, hsub2, hev2a x r]
    by_cases h0 : evalTwin x (L.rules[r.val]'r.isLt).1 = 0 <;> simp [h0]
  have hd3 : ∀ t : Fin (R + 1),
      C.wireDepth ⟨2 * n + M + 2 * R + t.val, by dsimp [C, numG]; omega⟩ ≤ 3 := fun t => by
    unfold AC0pDagCircuit.wireDepth
    have hnlt : ¬ 2 * n + M + 2 * R + t.val < n := by omega
    have hsub : 2 * n + M + 2 * R + t.val - n = n + M + 2 * R + t.val := by omega
    have hnot0 : ¬ n + M + 2 * R + t.val < n := by omega
    have hnot1 : ¬ n + M + 2 * R + t.val < n + M := by omega
    have hnot2 : ¬ n + M + 2 * R + t.val < n + M + R := by omega
    have hnot3 : ¬ n + M + 2 * R + t.val < n + M + 2 * R := by omega
    have h4 : n + M + 2 * R + t.val < n + M + 3 * R + 1 := by omega
    have hsub3 : n + M + 2 * R + t.val - (n + M + 2 * R) = t.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, hnot1, hnot2, hnot3, h4, ↓reduceDIte, hsub3]
    by_cases ht : t.val < R
    · simp only [ht, ↓reduceDIte]
      by_cases hout_t : (L.rules[t.val]'ht).2 z = true
      · simp only [hout_t, ↓reduceIte]
        rw [Nat.one_add]; refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
        rcases Finset.mem_insert.mp hu with rfl | hmem
        · exact hd2a ⟨t.val, ht⟩
        · rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩
          exact hd2b j
      · simp [hout_t]
    · simp only [ht, ↓reduceDIte]
      by_cases hdft : L.defaultOut z = true
      · simp only [hdft, ↓reduceIte]
        rw [Nat.one_add]; refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
        rcases Finset.mem_map.mp hu with ⟨j, _, rfl⟩
        exact hd2b j
      · simp [hdft]
  have hev3 : ∀ (x : Cube n) (t : Fin (R + 1)),
      C.evalWire x ⟨2 * n + M + 2 * R + t.val, by dsimp [C, numG]; omega⟩ =
        if ht : t.val < R then
          decide ((L.rules[t.val]'ht).2 z = true ∧
            evalTwin x (L.rules[t.val]'ht).1 ≠ 0 ∧
            ∀ j : Fin R, j.val < t.val → evalTwin x (L.rules[j.val]'j.isLt).1 = 0)
        else
          decide (L.defaultOut z = true ∧
            ∀ j : Fin R, evalTwin x (L.rules[j.val]'j.isLt).1 = 0) := fun x t => by
    unfold AC0pDagCircuit.evalWire
    have hnlt : ¬ 2 * n + M + 2 * R + t.val < n := by omega
    have hsub : 2 * n + M + 2 * R + t.val - n = n + M + 2 * R + t.val := by omega
    have hnot0 : ¬ n + M + 2 * R + t.val < n := by omega
    have hnot1 : ¬ n + M + 2 * R + t.val < n + M := by omega
    have hnot2 : ¬ n + M + 2 * R + t.val < n + M + R := by omega
    have hnot3 : ¬ n + M + 2 * R + t.val < n + M + 2 * R := by omega
    have h4 : n + M + 2 * R + t.val < n + M + 3 * R + 1 := by omega
    have hsub3 : n + M + 2 * R + t.val - (n + M + 2 * R) = t.val := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, hnot0, hnot1, hnot2, hnot3, h4, ↓reduceDIte, hsub3]
    by_cases ht : t.val < R
    · simp only [ht, ↓reduceDIte]
      by_cases hout_t : (L.rules[t.val]'ht).2 z = true
      · simp only [hout_t, ↓reduceIte, true_and]
        apply decide_eq_decide.mpr
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨of_decide_eq_true ((hev2a x ⟨t.val, ht⟩).symm.trans h1),
            fun j hj => of_decide_eq_true ((hev2b x j).symm.trans (h2 j hj))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(hev2a x ⟨t.val, ht⟩).trans (decide_eq_true h1),
            fun j hj => (hev2b x j).trans (decide_eq_true (h2 j hj))⟩
      · simp [hout_t]
    · simp only [ht, ↓reduceDIte]
      by_cases hdft : L.defaultOut z = true
      · simp only [hdft, ↓reduceIte, true_and]
        apply decide_eq_decide.mpr
        simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        refine ⟨fun h j => ?_, fun h j => ?_⟩
        · exact of_decide_eq_true ((hev2b x j).symm.trans (h j))
        · exact (hev2b x j).trans (decide_eq_true (h j))
      · simp [hdft]
  refine ⟨C, ?_, ?_, fun x => ?_⟩
  · -- `C.depth ≤ 4`
    rw [AC0pDagCircuit.depth, hCout]; dsimp only [outW]
    unfold AC0pDagCircuit.wireDepth
    have hnlt : ¬ n + (n + M + 3 * R + 1) < n := by omega
    have hsub : n + (n + M + 3 * R + 1) - n = n + M + 3 * R + 1 := by omega
    have h0 : ¬ n + M + 3 * R + 1 < n := by omega
    have h1 : ¬ n + M + 3 * R + 1 < n + M := by omega
    have h2 : ¬ n + M + 3 * R + 1 < n + M + R := by omega
    have h3 : ¬ n + M + 3 * R + 1 < n + M + 2 * R := by omega
    have h4 : ¬ n + M + 3 * R + 1 < n + M + 3 * R + 1 := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, h0, h1, h2, h3, h4, ↓reduceDIte]
    rw [Nat.one_add]; refine Nat.succ_le_succ (Finset.sup_le fun u hu => ?_)
    rcases Finset.mem_map.mp hu with ⟨t, _, rfl⟩
    exact hd3 t
  · -- `C.size ≤ n + (p + 3) * L.size + 2`
    dsimp only [AC0pDagCircuit.size, C, numG]; omega
  · -- `C.eval x = L.eval x z`
    rw [AC0pDagCircuit.eval, hCout]; dsimp only [outW]
    unfold AC0pDagCircuit.evalWire
    have hnlt : ¬ n + (n + M + 3 * R + 1) < n := by omega
    have hsub : n + (n + M + 3 * R + 1) - n = n + M + 3 * R + 1 := by omega
    have h0 : ¬ n + M + 3 * R + 1 < n := by omega
    have h1 : ¬ n + M + 3 * R + 1 < n + M := by omega
    have h2 : ¬ n + M + 3 * R + 1 < n + M + R := by omega
    have h3 : ¬ n + M + 3 * R + 1 < n + M + 2 * R := by omega
    have h4 : ¬ n + M + 3 * R + 1 < n + M + 3 * R + 1 := by omega
    simp only [hnlt, ↓reduceDIte, hCgates]; dsimp only [gatesFn]
    simp only [hsub, h0, h1, h2, h3, h4, ↓reduceDIte]
    -- Equivalence between sequential `pdlEvalRules` and first-firing / fallback disjunction.
    have hpdl_iff : ∀ (rs : List (TwinPoly (ZMod p) n × (Fin s → Bool))),
        pdlEvalRules x L.defaultOut rs z = true ↔
          (∃ (t : Nat) (ht : t < rs.length), (rs[t]'ht).2 z = true ∧
            evalTwin x (rs[t]'ht).1 ≠ 0 ∧
            ∀ (j : Nat) (hj : j < t), evalTwin x (rs[j]'(lt_trans hj ht)).1 = 0) ∨
          (L.defaultOut z = true ∧ ∀ (j : Nat) (hj : j < rs.length), evalTwin x (rs[j]'hj).1 = 0) := by
      intro rs; induction rs with
      | nil => simp [pdlEvalRules]
      | cons hd tl ih =>
          dsimp only [pdlEvalRules]
          split_ifs with hnz
          · constructor
            · intro htr; exact Or.inl ⟨0, Nat.zero_lt_succ _, htr, hnz, fun _ h => (Nat.not_lt_zero _ h).elim⟩
            · rintro (⟨t, ht, htz, _, hall0⟩ | ⟨_, hall0⟩)
              · cases t with
                | zero => exact htz
                | succ t' => exact (hnz (hall0 0 (Nat.zero_lt_succ _))).elim
              · exact (hnz (hall0 0 (Nat.zero_lt_succ _))).elim
          · have hz0 : evalTwin x hd.1 = 0 := Classical.not_not.mp hnz
            rw [ih]
            constructor
            · rintro (⟨t, ht, htz, htnz, hall0⟩ | ⟨hdft, hall0⟩)
              · refine Or.inl ⟨t + 1, Nat.succ_lt_succ ht, htz, htnz, fun j hj => ?_⟩
                cases j with
                | zero => exact hz0
                | succ j' => exact hall0 j' (Nat.lt_of_succ_lt_succ hj)
              · refine Or.inr ⟨hdft, fun j hj => ?_⟩
                cases j with
                | zero => exact hz0
                | succ j' => exact hall0 j' (Nat.lt_of_succ_lt_succ hj)
            · rintro (⟨t, ht, htz, htnz, hall0⟩ | ⟨hdft, hall0⟩)
              · cases t with
                | zero => exact (htnz hz0).elim
                | succ t' =>
                    exact Or.inl ⟨t', Nat.lt_of_succ_lt_succ ht, htz, htnz,
                      fun j hj => hall0 (j + 1) (Nat.succ_lt_succ hj)⟩
              · exact Or.inr ⟨hdft, fun j hj => hall0 (j + 1) (Nat.succ_lt_succ hj)⟩
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change (∃ u ∈ _, _) ↔ pdlEvalRules x L.defaultOut L.rules z = true
    rw [hpdl_iff L.rules]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨t, hevt⟩
      have hevt' := (hev3 x t).symm.trans hevt
      by_cases ht : t.val < R
      · simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hevt'
        exact Or.inl ⟨t.val, ht, hevt'.1, hevt'.2.1, fun j hj => hevt'.2.2 ⟨j, lt_trans hj ht⟩ hj⟩
      · simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hevt'
        exact Or.inr ⟨hevt'.1, fun j hj => hevt'.2 ⟨j, hj⟩⟩
    · rintro (⟨t, ht, htz, htnz, hall0⟩ | ⟨hdft, hall0⟩)
      · have htR : t < R := ht
        refine ⟨⟨t, by omega⟩, (hev3 x ⟨t, by omega⟩).trans ?_⟩
        dsimp; simp only [htR, ↓reduceDIte]
        exact decide_eq_true ⟨htz, htnz, fun j hj => hall0 j.val hj⟩
      · refine ⟨⟨R, Nat.lt_succ_self R⟩, (hev3 x ⟨R, Nat.lt_succ_self R⟩).trans ?_⟩
        have hnltR : ¬ R < R := Nat.lt_irrefl R
        dsimp; simp only [hnltR, ↓reduceDIte]
        exact decide_eq_true ⟨hdft, fun j => hall0 j.val j.isLt⟩

/-- **BHKS Corollary 21 (`pdl_extField_to_ac0p`):**
Over any field `F` with `1 ≤ k` and `e : F ≃+ (Fin k → ZMod p)` (`p` prime), every `L : PDL F n s`
and output bit `z : Fin s` is computed by an explicit `AC0pDagCircuit n p` of depth `≤ 4` (hence
`≤ 6`) and size `≤ n + (p + 3) * (k * L.size) + 2`. -/
theorem pdl_extField_to_ac0p {F : Type} [CommRing F] {p k n s : Nat} [Fact p.Prime] (hk : 1 ≤ k)
    (e : F ≃+ (Fin k → ZMod p)) (L : PDL F n s) (z : Fin s) :
    ∃ C : AC0pDagCircuit n p,
      C.depth ≤ 4 ∧
      C.size ≤ n + (p + 3) * (k * L.size) + 2 ∧
      ∀ x : Cube n, C.eval x = L.eval x z := by
  obtain ⟨L', hL'_ev, _, hL'_sz⟩ := pdl_extField_to_primeField hk e L
  obtain ⟨C, hCd, hCs, hCev⟩ := pdl_fp_to_ac0p L' z
  refine ⟨C, hCd, ?_, fun x => (hCev x).trans (congrFun (hL'_ev x) z)⟩
  calc C.size ≤ n + (p + 3) * L'.size + 2 := hCs
    _ ≤ n + (p + 3) * (k * L.size) + 2 :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL'_sz) n) 2

/-- **BHKS Corollary 22 (`pdl_extField_modR_not_poly`):**
For any finite field `F` of prime characteristic `p` (`[Field F] [Fintype F] [CharP F p]`) and any
distinct prime `r ≠ p`, no polynomial-size `PDL` family over `F` computes `modQZeroBool r n`
(or `modQBool r n`). -/
theorem pdl_extField_modR_not_poly (F : Type) [Field F] [Fintype F] {p r : Nat}
    [Fact p.Prime] [CharP F p] (hr : r.Prime) (hne : p ≠ r) (deg : Nat) :
    (¬ ∃ L : (n : Nat) → PDL F n 1,
        (∀ n, (L n).size ≤ (n + 2) ^ deg) ∧
        (∀ n (x : Cube n), (L n).eval x 0 = modQZeroBool r n x)) ∧
    (¬ ∃ L : (n : Nat) → PDL F n 1,
        (∀ n, (L n).size ≤ (n + 2) ^ deg) ∧
        (∀ n (x : Cube n), (L n).eval x 0 = modQBool r n x)) := by
  obtain ⟨k, hk, ⟨e⟩⟩ := finiteField_addEquiv_fin_zmod F p
  have hmodQ_not : ¬ ∃ L : (n : Nat) → PDL F n 1,
      (∀ n, (L n).size ≤ (n + 2) ^ deg) ∧
      (∀ n (x : Cube n), (L n).eval x 0 = modQBool r n x) := by
    rintro ⟨L, hsz, hev⟩
    have hC : ∀ n, ∃ C : AC0pDagCircuit n p,
        C.depth ≤ 4 ∧ C.size ≤ n + (p + 3) * (k * (n + 2) ^ deg) + 2 ∧
        ∀ x : Cube n, C.eval x = modQBool r n x := fun n => by
      obtain ⟨C, hd, hs, hc⟩ := pdl_extField_to_ac0p hk e (L n) 0
      refine ⟨C, hd, le_trans hs ?_, fun x => (hc x).trans (hev n x)⟩
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k (hsz n))) n) 2
    choose C hCd hCs hCev using hC
    let A : Nat := (p + 3) * k + 3
    have hA_pow : ∃ e_deg : Nat, ∀ n, (C n).size ≤ (n + 2) ^ e_deg := by
      refine ⟨A + deg + 1, fun n => ?_⟩
      have h2A : A ≤ 2 ^ A := le_of_lt (Nat.lt_two_pow_self (n := A))
      have hn2 : 2 ^ A ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
      have hge1 : 1 ≤ (n + 2) ^ deg := Nat.one_le_pow _ _ (by omega)
      have hs1 : (p + 3) * k * (n + 2) ^ deg ≤ (p + 3) * k * ((n + 2) ^ deg * (n + 2)) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      have hs2 : n + 2 ≤ 3 * ((n + 2) ^ deg * (n + 2)) := by
        calc n + 2 = 1 * (n + 2) := (one_mul _).symm
          _ ≤ (3 * (n + 2) ^ deg) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 * ((n + 2) ^ deg * (n + 2)) := by ring
      calc (C n).size ≤ n + (p + 3) * (k * (n + 2) ^ deg) + 2 := hCs n
        _ = (p + 3) * k * (n + 2) ^ deg + (n + 2) := by ring
        _ ≤ (p + 3) * k * ((n + 2) ^ deg * (n + 2)) + 3 * ((n + 2) ^ deg * (n + 2)) :=
            Nat.add_le_add hs1 hs2
        _ = A * ((n + 2) ^ deg * (n + 2) ^ 1) := by dsimp only [A]; simp only [pow_one]; ring
        _ ≤ (n + 2) ^ A * ((n + 2) ^ deg * (n + 2) ^ 1) :=
            Nat.mul_le_mul_right _ (le_trans h2A hn2)
        _ = (n + 2) ^ (A + deg + 1) := by rw [← pow_add, ← pow_add]; ring_nf
    obtain ⟨e_deg, he_sz⟩ := hA_pow
    exact smol93_modQ_not_in_poly_size_ac0p p r 4 e_deg hr hne C hCd he_sz hCev
  refine ⟨?_, hmodQ_not⟩
  rintro ⟨L, hsz, hev⟩
  refine hmodQ_not ⟨fun n =>
    ⟨(L n).rules.map fun rule => (rule.1, fun i => Bool.not (rule.2 i)),
      fun i => Bool.not ((L n).defaultOut i)⟩, fun n => ?_, fun n x => ?_⟩
  · dsimp only [PDL.size]; rw [List.map_map]; exact hsz n
  · have hgen : ∀ rs : List (TwinPoly F n × (Fin 1 → Bool)),
        pdlEvalRules x (fun i => Bool.not ((L n).defaultOut i))
          (rs.map fun rule => (rule.1, fun i => Bool.not (rule.2 i))) 0 =
        Bool.not (pdlEvalRules x (L n).defaultOut rs 0) := by
      intro rs; induction rs with
      | nil => rfl
      | cons rule rest ih => rw [List.map_cons]; dsimp only [pdlEvalRules]; split_ifs; rfl; exact ih
    change pdlEvalRules x _ _ 0 = _
    rw [hgen (L n).rules]; change Bool.not ((L n).eval x 0) = _; rw [hev n x]
    dsimp only [modQZeroBool, modQBool]
    by_cases h : hammingWeight x % r = 0 <;> simp [h]

/-! ### Linear Characteristic-`p` `PDL` & BHKS Theorem 25(1) (Finite-Field Characteristic Incomparability) -/

/-- Linear-size degree-`1` `PDL` for `modQZeroBool p n` over any field `F` of characteristic `p`. -/
theorem pdl_modP_linear_charP (F : Type) [Field F] {p : Nat} [Fact p.Prime] [CharP F p] (n : Nat) :
    ∃ L : PDL F n 1,
      (∀ α : Cube n, L.eval α 0 = modQZeroBool p n α) ∧
      L.deg ≤ 1 ∧
      L.size ≤ n + 2 := by
  classical
  let q : TwinPoly F n := ∑ i : Fin n, MvPolynomial.X (posVar n i)
  let L : PDL F n 1 := { rules := [(q, fun _ => false)], defaultOut := fun _ => true }
  have hq_ev : ∀ α : Cube n, evalTwin α q = ((hammingWeight α : Nat) : F) := fun α => by
    dsimp only [q, evalTwin, hammingWeight]
    rw [map_sum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_X]
    dsimp only [twinAssign, posVar]; simp only [i.isLt, ↓reduceDIte]
    cases α i <;> simp
  refine ⟨L, fun α => ?_, ?_, ?_⟩
  · dsimp only [PDL.eval, L, pdlEvalRules, modQZeroBool]
    rw [hq_ev α]
    by_cases h0 : ((hammingWeight α : Nat) : F) = 0
    · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hdvd : p ∣ hammingWeight α := (CharP.cast_eq_zero_iff F p _).mp h0
      exact (decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp hdvd)).symm
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
      have hndvd : ¬ p ∣ hammingWeight α := fun hd => h0 ((CharP.cast_eq_zero_iff F p _).mpr hd)
      exact (decide_eq_false (fun hm => hndvd (Nat.dvd_iff_mod_eq_zero.mpr hm))).symm
  · rw [pdlDeg_le_iff]; intro r hr
    rcases List.mem_singleton.mp hr with rfl
    dsimp only [twinDeg, AlgebraicProofCore.polyDeg, q]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    simp [MvPolynomial.totalDegree_X]
  · dsimp only [PDL.size, L, twinLineSize, twinSize, AlgebraicProofCore.polySize, q]
    simp only [List.map_singleton, List.sum_singleton]
    have hsupp : (∑ i : Fin n, (MvPolynomial.X (posVar n i) : TwinPoly F n)).support.card ≤ n := by
      calc (∑ i : Fin n, (MvPolynomial.X (posVar n i) : TwinPoly F n)).support.card
          ≤ ∑ i : Fin n, (MvPolynomial.X (posVar n i) : TwinPoly F n).support.card :=
            AlgebraicProofCore.polySize_sum_le _ _
        _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by
            rw [MvPolynomial.X]
            exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
        _ = n := by simp
    omega

/-- Concrete `Q-mod^k` `BlockQBF` family on `n` inputs (`1 ≤ n`) via `symmNandCircuit`. -/
def qModZeroBlockQBF (k n : Nat) (hn : 1 ≤ n) :
    BlockQBF (n + 1 + (symmNandCircuit n hn (fun w => decide (w % k = 0))).gates.length) 1 :=
  qCircuitBlockQBF (symmNandCircuit n hn (fun w => decide (w % k = 0)))
    (symmNandCircuit_spec n hn (fun w => decide (w % k = 0))).2.1

/-- Polynomial bound `((m * (sz + 1)^3)^2 + 1) ≤ (n + 2)^(6 * deg + 2 * k + 11)` for extracted PDLs. -/
theorem poly_pdl_size_sq_bound {m sz n deg c k : Nat}
    (hm : m ≤ (2 ^ k) * (n + 2) ^ 2) (hsz : sz ≤ (n + 2) ^ deg) (hc : c = 6 * deg + 2 * k + 11) :
    (m * (sz + 1) ^ 3) ^ 2 + 1 ≤ (n + 2) ^ c := by
  have h2 : sz + 1 ≤ 2 * (n + 2) ^ deg := by
    have : 1 ≤ (n + 2) ^ deg := Nat.one_le_pow _ _ (by omega)
    omega
  have h3 : (sz + 1) ^ 3 ≤ (2 ^ 3) * (n + 2) ^ (3 * deg) := by
    calc (sz + 1) ^ 3 ≤ (2 * (n + 2) ^ deg) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = (2 ^ 3) * ((n + 2) ^ deg) ^ 3 := by ring
      _ = (2 ^ 3) * (n + 2) ^ (3 * deg) := by rw [← pow_mul, Nat.mul_comm 3 deg]
  have h2pow : 2 ^ (k + 3) ≤ (n + 2) ^ (k + 3) := Nat.pow_le_pow_left (by omega) (k + 3)
  have h5 : m * (sz + 1) ^ 3 ≤ (n + 2) ^ (3 * deg + k + 5) := by
    calc m * (sz + 1) ^ 3 ≤ ((2 ^ k) * (n + 2) ^ 2) * ((2 ^ 3) * (n + 2) ^ (3 * deg)) :=
          Nat.mul_le_mul hm h3
      _ = (2 ^ k * 2 ^ 3) * ((n + 2) ^ (3 * deg) * (n + 2) ^ 2) := by ring
      _ = 2 ^ (k + 3) * (n + 2) ^ (3 * deg + 2) := by rw [← pow_add, ← pow_add]
      _ ≤ (n + 2) ^ (k + 3) * (n + 2) ^ (3 * deg + 2) := Nat.mul_le_mul_right _ h2pow
      _ = (n + 2) ^ (3 * deg + k + 5) := by rw [← pow_add]; congr 1; omega
  have hle_sq : (m * (sz + 1) ^ 3) ^ 2 ≤ (n + 2) ^ (6 * deg + 2 * k + 10) := by
    calc (m * (sz + 1) ^ 3) ^ 2 ≤ ((n + 2) ^ (3 * deg + k + 5)) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = (n + 2) ^ (6 * deg + 2 * k + 10) := by rw [← pow_mul]; congr 1; omega
  have hge1 : 1 ≤ (n + 2) ^ (6 * deg + 2 * k + 10) := Nat.one_le_pow _ _ (by omega)
  subst hc
  calc (m * (sz + 1) ^ 3) ^ 2 + 1
      ≤ (n + 2) ^ (6 * deg + 2 * k + 10) + (n + 2) ^ (6 * deg + 2 * k + 10) :=
        Nat.add_le_add hle_sq hge1
    _ = (n + 2) ^ (6 * deg + 2 * k + 10) * 2 := by ring
    _ ≤ (n + 2) ^ (6 * deg + 2 * k + 10) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (n + 2) ^ (6 * deg + 2 * k + 11) := by rw [← pow_succ]

/-- Quadratic variable-and-gate count bound for `qModZeroBlockQBF` (`symmNandCircuit` on `n` bits). -/
theorem quad_gate_bound_mod (n : Nat) :
    n + 1 + (8 * n ^ 2 + 11 * n + 6) + 3 ≤ (2 ^ 3) * (n + 2) ^ 2 := by
  have h : (2 ^ 3) * (n + 2) ^ 2 = (n + 1 + (8 * n ^ 2 + 11 * n + 6) + 3) + (20 * n + 22) := by
    ring
  omega

/-- **BHKS Theorem 25(1) (`qpc_finite_field_char_incomparability`):**
For any two finite fields `F` and `G` of distinct prime characteristics `p ≠ r`
(`[Field F] [Fintype F] [CharP F p]` and `[Field G] [Fintype G] [CharP G r]`), `Q-PC(F)` and
`Q-PC(G)` are unconditionally `p`-incomparable (`Q-PC(F) ⋈_p Q-PC(G)`):
- `qModZeroBlockQBF p n` admits `NormalQPCProof F` refutations of cubic size
  `≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3)` and existential degree `≤ 1`, yet admits no
  polynomial-size `QPCProof G` family;
- `qModZeroBlockQBF r n` admits `NormalQPCProof G` refutations of cubic size
  `≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3)` and existential degree `≤ 1`, yet admits no
  polynomial-size `QPCProof F` family. -/
theorem qpc_finite_field_char_incomparability
    (F : Type) [Field F] [Fintype F] {p : Nat} [Fact p.Prime] [CharP F p]
    (G : Type) [Field G] [Fintype G] {r : Nat} [Fact r.Prime] [CharP G r] (hne : p ≠ r) :
    ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof F (qModZeroBlockQBF p n hn),
        π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
     (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ π : QPCProof G (qModZeroBlockQBF p n hn), π.size ≤ (n + 2) ^ deg)) ∧
    ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof G (qModZeroBlockQBF r n hn),
        π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
     (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ π : QPCProof F (qModZeroBlockQBF r n hn), π.size ≤ (n + 2) ^ deg)) := by
  have hub_mod : ∀ (K : Type) [Field K] {q : Nat} [Fact q.Prime] [CharP K q]
      (n : Nat) (hn : 1 ≤ n),
      ∃ π : NormalQPCProof K (qModZeroBlockQBF q n hn),
        π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1 := by
    intro K _ q _ _ n hn
    obtain ⟨Lf, hLf_ev, hLf_deg, hLf_sz⟩ := pdl_modP_linear_charP K (p := q) n
    have hsp := symmNandCircuit_spec n hn (fun w => decide (w % q = 0))
    obtain ⟨π, hπ_sz, hπ_deg⟩ := pdl_to_qpc_qCircuit _ hsp.2.1 Lf
      (fun α => (hLf_ev α).trans (hsp.2.2 α).symm)
    refine ⟨π, ?_, le_trans hπ_deg hLf_deg⟩
    let sz : Nat := π.size
    have hπ_sz' : sz ≤
        (n + (symmNandCircuit n hn (fun w => decide (w % q = 0))).gates.length + 3) *
          (Lf.size + 1) := hπ_sz
    rw [hsp.1] at hπ_sz'
    calc π.size = sz := rfl
      _ ≤ (n + (8 * n ^ 2 + 11 * n + 6) + 3) * (Lf.size + 1) := hπ_sz'
      _ ≤ (n + (8 * n ^ 2 + 11 * n + 6) + 3) * ((n + 2) + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hLf_sz 1)
      _ = (8 * n ^ 2 + 12 * n + 9) * (n + 3) := by ring
  have hlb_mod_fin : ∀ (K : Type) [Field K] [Fintype K] {q q' : Nat}
      [Fact q.Prime] [CharP K q] (hq' : q'.Prime) (hne' : q ≠ q') (deg : Nat),
      ¬ ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ π : QPCProof K (qModZeroBlockQBF q' n hn), π.size ≤ (n + 2) ^ deg := by
    intro K _ _ q q' _ _ hq' hne' deg hall
    have hex_pdl : ∀ n, ∃ L : PDL K n 1,
        L.size ≤ (n + 2) ^ (6 * deg + 17) ∧
        ∀ α : Cube n, L.eval α 0 = modQZeroBool q' n α := fun n => by
      by_cases hn0 : n = 0
      · subst hn0
        let c0 : Bool := modQZeroBool q' 0 (fun i => Fin.elim0 i)
        refine ⟨{ rules := [], defaultOut := fun _ => c0 },
          by dsimp only [PDL.size]; exact Nat.one_le_pow _ 2 (by decide), fun α => ?_⟩
        have hα : α = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
        rw [hα]; rfl
      · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
        obtain ⟨π, hπ_sz⟩ := hall n hn
        have hsp := symmNandCircuit_spec n hn (fun w => decide (w % q' = 0))
        obtain ⟨Lf, hLf_ev, hLf_sz⟩ := qpc_qCircuit_extracts_pdl _ hsp.2.1 π
        refine ⟨Lf, ?_, fun α => (hLf_ev α).trans (hsp.2.2 α)⟩
        let sz : Nat := π.size
        have hLf_sz' : Lf.size ≤
            ((n + 1 + (symmNandCircuit n hn (fun w => decide (w % q' = 0))).gates.length + 3) *
              (sz + 1) ^ 3) ^ 2 + 1 := hLf_sz
        rw [hsp.1] at hLf_sz'
        exact le_trans hLf_sz' (poly_pdl_size_sq_bound (quad_gate_bound_mod n) hπ_sz rfl)
    choose L hLsz hLev using hex_pdl
    exact (pdl_extField_modR_not_poly K hq' hne' (6 * deg + 17)).1 ⟨L, hLsz, hLev⟩
  exact ⟨⟨hub_mod F, hlb_mod_fin G (Fact.out : p.Prime) hne.symm⟩,
         ⟨hub_mod G, hlb_mod_fin F (Fact.out : r.Prime) hne⟩⟩

/-! ## Section 2: `balance_{2n}` Reductions & Full `Q-PC` Field Incomparability (BHKS Prop 23, Cor 24, Thm 25) -/

/-- The `balance_{2n}` Boolean function on `2 * n` variables: `true` iff `hammingWeight y = n`. -/
def balanceBool (n : Nat) (y : Cube (2 * n)) : Bool :=
  decide (hammingWeight y = n)

/-- Pad `x : Cube n` to `Cube (2 * n)` with `k` zeros followed by `n - k` ones on coordinates `n..2*n-1`. -/
def padBalanceCube {n : Nat} (k : Nat) (x : Cube n) : Cube (2 * n) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else decide (n + k ≤ i.val)

private theorem hammingWeight_padBalanceCube {n k : Nat} (hk : k ≤ n) (x : Cube n) :
    hammingWeight (padBalanceCube k x) = hammingWeight x + (n - k) := by
  dsimp only [hammingWeight]
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * n) => i.val < n)]
  have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i.val < n),
      if padBalanceCube k x i = true then 1 else 0) =
      ∑ j : Fin n, if x j = true then 1 else 0 := by
    refine (Finset.sum_nbij (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (2 * n)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun ⦃_⦄ _ ⦃_⦄ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)).symm
    dsimp only [padBalanceCube]; simp [j.isLt]
  have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => ¬ i.val < n),
      if padBalanceCube k x i = true then 1 else 0) = n - k := by
    have hR1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => ¬ i.val < n),
        if padBalanceCube k x i = true then 1 else 0) =
        (Finset.univ.filter (fun j : Fin n => k ≤ j.val)).card := by
      rw [Finset.card_filter]
      refine (Finset.sum_nbij (fun j : Fin n => (⟨n + j.val, by omega⟩ : Fin (2 * n)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        (fun ⦃_⦄ _ ⦃_⦄ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun i hi => by
          have hge : n ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun j _ => ?_)).symm
      dsimp only [padBalanceCube]
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [hnot, ↓reduceDIte, decide_eq_true_eq]
      by_cases hkj : k ≤ j.val
      · simp [hkj, show n + k ≤ n + j.val by omega]
      · simp [hkj, show ¬ (n + k ≤ n + j.val) by omega]
    rw [hR1]
    refine (Finset.card_nbij (fun t : Fin (n - k) => (⟨k + t.val, by omega⟩ : Fin n))
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun ⦃_⦄ _ ⦃_⦄ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun j hj => by
        have hge : k ≤ j.val := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)).symm.trans ?_
    simp
  rw [hL, hR]

/-- Underlying `Nat` value of `mkFinEmb bound f hf hinj a` equals `f a`. -/
@[simp] theorem mkFinEmb_val (bound : Nat) {α : Type} (f : α → Nat)
    (hf : ∀ a, f a < bound) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) (a : α) :
    (mkFinEmb bound f hf hinj a).val = f a := rfl

/-- Evaluate an `AC0pGateOp m` mod-`p` against an arbitrary wire-value map `ev : Fin m → Bool`. -/
def evalAC0pGateOp (p : Nat) {m : Nat} (ev : Fin m → Bool) : AC0pGateOp m → Bool
  | .const b => b
  | .not u => !(ev u)
  | .bigOr ws => decide (∃ u ∈ ws, ev u = true)
  | .bigAnd ws => decide (∀ u ∈ ws, ev u = true)
  | .modP ws => decide ((ws.filter fun u => ev u = true).card % p ≠ 0)

/-- Depth of an `AC0pGateOp m` given wire depths `dp : Fin m → Nat`. -/
def depthAC0pGateOp {m : Nat} (dp : Fin m → Nat) : AC0pGateOp m → Nat
  | .const _ => 0
  | .not u => dp u
  | .bigOr ws => 1 + ws.sup dp
  | .bigAnd ws => 1 + ws.sup dp
  | .modP ws => 1 + ws.sup dp

private theorem evalAC0pGateOp_gates_congr {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    {j₁ j₂ : Fin C.numGates} (h : j₁ = j₂) :
    evalAC0pGateOp p (fun u => C.evalWire x ⟨u.val, by omega⟩) (C.gates j₁) =
      evalAC0pGateOp p (fun u => C.evalWire x ⟨u.val, by omega⟩) (C.gates j₂) := by
  subst h; rfl

private theorem depthAC0pGateOp_gates_congr {n p : Nat} (C : AC0pDagCircuit n p)
    {j₁ j₂ : Fin C.numGates} (h : j₁ = j₂) :
    depthAC0pGateOp (fun u => C.wireDepth ⟨u.val, by omega⟩) (C.gates j₁) =
      depthAC0pGateOp (fun u => C.wireDepth ⟨u.val, by omega⟩) (C.gates j₂) := by
  subst h; rfl

private theorem ac0p_evalWire_gate {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    (i : Fin C.numGates) :
    C.evalWire x ⟨n + i.val, by omega⟩ =
      evalAC0pGateOp p (fun u => C.evalWire x ⟨u.val, by omega⟩) (C.gates i) := by
  conv_lhs => unfold AC0pDagCircuit.evalWire
  have hnot : ¬ (n + i.val < n) := by omega
  simp only [hnot, ↓reduceDIte]
  let i₀ : Fin C.numGates := ⟨n + i.val - n, by omega⟩
  have h0 : (match C.gates i₀ with
      | .const b => b
      | .not u => !(C.evalWire x ⟨u.val, by omega⟩)
      | .bigOr ws => decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .bigAnd ws => decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .modP ws =>
          decide ((ws.filter (fun u => C.evalWire x ⟨u.val, by omega⟩ = true)).card % p ≠ 0)) =
      evalAC0pGateOp p (fun u => C.evalWire x ⟨u.val, by omega⟩) (C.gates i₀) := by
    cases C.gates i₀ <;> rfl
  exact h0.trans (evalAC0pGateOp_gates_congr C x (Fin.ext (by dsimp only [i₀]; omega)))

private theorem ac0p_wireDepth_gate {n p : Nat} (C : AC0pDagCircuit n p) (i : Fin C.numGates) :
    C.wireDepth ⟨n + i.val, by omega⟩ =
      depthAC0pGateOp (fun u => C.wireDepth ⟨u.val, by omega⟩) (C.gates i) := by
  conv_lhs => unfold AC0pDagCircuit.wireDepth
  have hnot : ¬ (n + i.val < n) := by omega
  simp only [hnot, ↓reduceDIte]
  let i₀ : Fin C.numGates := ⟨n + i.val - n, by omega⟩
  have h0 : (match C.gates i₀ with
      | .const _ => 0
      | .not u => C.wireDepth ⟨u.val, by omega⟩
      | .bigOr ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
      | .bigAnd ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
      | .modP ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)) =
      depthAC0pGateOp (fun u => C.wireDepth ⟨u.val, by omega⟩) (C.gates i₀) := by
    cases C.gates i₀ <;> rfl
  exact h0.trans (depthAC0pGateOp_gates_congr C (Fin.ext (by dsimp only [i₀]; omega)))

/-- Map wire references of an `AC0pGateOp m₁` along an injective wire-index map `f : Fin m₁ ↪ Fin m₂`. -/
def mapAC0pGateOp {m₁ m₂ : Nat} (f : Fin m₁ ↪ Fin m₂) : AC0pGateOp m₁ → AC0pGateOp m₂
  | .const b => .const b
  | .not u => .not (f u)
  | .bigOr ws => .bigOr (ws.map f)
  | .bigAnd ws => .bigAnd (ws.map f)
  | .modP ws => .modP (ws.map f)

private theorem evalAC0pGateOp_map (p : Nat) {m₁ m₂ : Nat} (f : Fin m₁ ↪ Fin m₂)
    (ev₁ : Fin m₁ → Bool) (ev₂ : Fin m₂ → Bool) (h : ∀ u, ev₂ (f u) = ev₁ u)
    (op : AC0pGateOp m₁) :
    evalAC0pGateOp p ev₂ (mapAC0pGateOp f op) = evalAC0pGateOp p ev₁ op := by
  cases op with
  | const b => rfl
  | not u => dsimp only [mapAC0pGateOp, evalAC0pGateOp]; rw [h u]
  | bigOr ws =>
      dsimp only [mapAC0pGateOp, evalAC0pGateOp]
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro ⟨w, hw, hev⟩; rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
        exact ⟨u, hu, (h u).symm.trans hev⟩
      · rintro ⟨u, hu, hev⟩; exact ⟨f u, Finset.mem_map_of_mem f hu, (h u).trans hev⟩
  | bigAnd ws =>
      dsimp only [mapAC0pGateOp, evalAC0pGateOp]
      refine decide_eq_decide.mpr ⟨fun hall u hu => ?_, fun hall w hw => ?_⟩
      · exact (h u).symm.trans (hall (f u) (Finset.mem_map_of_mem f hu))
      · rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩; exact (h u).trans (hall u hu)
  | modP ws =>
      dsimp only [mapAC0pGateOp, evalAC0pGateOp]
      have hcard : ((ws.map f).filter fun w => ev₂ w = true).card =
          (ws.filter fun u => ev₁ u = true).card := by
        rw [Finset.filter_map]
        exact (Finset.card_map _).trans (congrArg Finset.card (Finset.filter_congr fun u _ => by
          dsimp only [Function.comp]; rw [h u]))
      rw [hcard]

private theorem depthAC0pGateOp_map {m₁ m₂ : Nat} (f : Fin m₁ ↪ Fin m₂)
    (dp₁ : Fin m₁ → Nat) (dp₂ : Fin m₂ → Nat) (h : ∀ u, dp₂ (f u) = dp₁ u)
    (op : AC0pGateOp m₁) :
    depthAC0pGateOp dp₂ (mapAC0pGateOp f op) = depthAC0pGateOp dp₁ op := by
  cases op with
  | const _ => rfl
  | not u => dsimp only [mapAC0pGateOp, depthAC0pGateOp]; exact h u
  | bigOr ws =>
      dsimp only [mapAC0pGateOp, depthAC0pGateOp]; rw [Finset.sup_map]
      exact congrArg (1 + ·) (Finset.sup_congr rfl fun u _ => h u)
  | bigAnd ws =>
      dsimp only [mapAC0pGateOp, depthAC0pGateOp]; rw [Finset.sup_map]
      exact congrArg (1 + ·) (Finset.sup_congr rfl fun u _ => h u)
  | modP ws =>
      dsimp only [mapAC0pGateOp, depthAC0pGateOp]; rw [Finset.sup_map]
      exact congrArg (1 + ·) (Finset.sup_congr rfl fun u _ => h u)

/-- Instantiate the trailing `n` inputs of `C : AC0pDagCircuit (2 * n) p` with `0^k 1^{n-k}` by
prepending `n` constant gates (`wireDepth = 0`), preserving exact wire indices and depth. -/
def ac0pPadBalance {n p : Nat} (C : AC0pDagCircuit (2 * n) p) (k : Nat) : AC0pDagCircuit n p where
  numGates := n + C.numGates
  output := ⟨C.output.val, by have := C.output.isLt; omega⟩
  gates i :=
    if _ : i.val < n then
      .const (decide (k ≤ i.val))
    else
      mapAC0pGateOp
        (mkFinEmb (n + i.val) (α := Fin (2 * n + (i.val - n))) Fin.val
          (fun u => by have := u.isLt; omega) (fun _ _ h => Fin.ext h))
        (C.gates ⟨i.val - n, by omega⟩)

private theorem ac0pPadBalance_spec {n p : Nat} (C : AC0pDagCircuit (2 * n) p) (k : Nat) :
    (ac0pPadBalance C k).size = n + C.size ∧
    (ac0pPadBalance C k).depth = C.depth ∧
    ∀ x : Cube n, (ac0pPadBalance C k).eval x = C.eval (padBalanceCube k x) := by
  let C' := ac0pPadBalance C k
  have hwire : ∀ (t : Nat) (ht : t < 2 * n + C.numGates),
      C'.wireDepth ⟨t, by dsimp only [C', ac0pPadBalance]; omega⟩ = C.wireDepth ⟨t, ht⟩ ∧
      ∀ x : Cube n,
        C'.evalWire x ⟨t, by dsimp only [C', ac0pPadBalance]; omega⟩ =
          C.evalWire (padBalanceCube k x) ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro ht
        by_cases h1 : t < n
        · have h2 : t < 2 * n := by omega
          refine ⟨?_, fun x => ?_⟩
          · unfold AC0pDagCircuit.wireDepth; simp [h1, h2]
          · unfold AC0pDagCircuit.evalWire; simp [h1, h2, padBalanceCube]
        · by_cases h2 : t < 2 * n
          · let i : Fin C'.numGates := ⟨t - n, by dsimp only [C', ac0pPadBalance]; omega⟩
            have hti : (⟨t, by dsimp only [C', ac0pPadBalance]; omega⟩ : Fin (n + C'.numGates)) =
                ⟨n + i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
            have hi_lt : i.val < n := by dsimp only [i]; omega
            refine ⟨?_, fun x => ?_⟩
            · rw [hti, ac0p_wireDepth_gate]
              conv_rhs => unfold AC0pDagCircuit.wireDepth
              dsimp only [C', ac0pPadBalance]
              simp [hi_lt, h2, depthAC0pGateOp]
            · rw [hti, ac0p_evalWire_gate]
              conv_rhs => unfold AC0pDagCircuit.evalWire
              dsimp only [C', ac0pPadBalance]
              simp only [hi_lt, h2, ↓reduceDIte, evalAC0pGateOp, padBalanceCube, h1]
              dsimp only [i]
              by_cases hkj : k ≤ t - n
              · simp [hkj, show n + k ≤ t by omega]
              · simp [hkj, show ¬ (n + k ≤ t) by omega]
          · let i : Fin C'.numGates := ⟨t - n, by dsimp only [C', ac0pPadBalance]; omega⟩
            let j : Fin C.numGates := ⟨t - n - n, by omega⟩
            have hti : (⟨t, by dsimp only [C', ac0pPadBalance]; omega⟩ : Fin (n + C'.numGates)) =
                ⟨n + i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
            have htj : (⟨t, ht⟩ : Fin (2 * n + C.numGates)) = ⟨2 * n + j.val, by omega⟩ :=
              Fin.ext (by dsimp only [j]; omega)
            have hi_not : ¬ (i.val < n) := by dsimp only [i]; omega
            refine ⟨?_, fun x => ?_⟩
            · rw [hti, htj, ac0p_wireDepth_gate, ac0p_wireDepth_gate]
              have hg : C'.gates i =
                  mapAC0pGateOp
                    (mkFinEmb (n + i.val) (α := Fin (2 * n + (i.val - n))) Fin.val
                      (fun u => by have := u.isLt; omega) (fun _ _ h => Fin.ext h))
                    (C.gates j) := by
                dsimp only [C', ac0pPadBalance]; simp only [hi_not, ↓reduceDIte]; rfl
              rw [hg]
              exact depthAC0pGateOp_map _ _ _ (fun u => by
                have hu : u.val < t := by have := u.isLt; dsimp only [j] at this; omega
                exact (ih u.val hu (by omega)).1) (C.gates j)
            · rw [hti, htj, ac0p_evalWire_gate, ac0p_evalWire_gate]
              have hg : C'.gates i =
                  mapAC0pGateOp
                    (mkFinEmb (n + i.val) (α := Fin (2 * n + (i.val - n))) Fin.val
                      (fun u => by have := u.isLt; omega) (fun _ _ h => Fin.ext h))
                    (C.gates j) := by
                dsimp only [C', ac0pPadBalance]; simp only [hi_not, ↓reduceDIte]; rfl
              rw [hg]
              exact evalAC0pGateOp_map p _ _ _ (fun u => by
                have hu : u.val < t := by have := u.isLt; dsimp only [j] at this; omega
                exact (ih u.val hu (by omega)).2 x) (C.gates j)
  have hout := hwire C.output.val C.output.isLt
  exact ⟨rfl, hout.1, hout.2⟩

/-- Combine a uniform-gate-count family `cs : Fin m → AC0pDagCircuit n p` (each with `numGates = S`)
under a top `.bigOr` gate (followed by `.not` when `negOut = true`), adding `≤ 1` to circuit depth. -/
def ac0pBigOrUniform {n p m S : Nat} (negOut : Bool) (cs : Fin m → AC0pDagCircuit n p)
    (hS : ∀ r : Fin m, (cs r).numGates = S) : AC0pDagCircuit n p where
  numGates := m * S + 2
  output := ⟨n + m * S + (if negOut then 1 else 0), by split_ifs <;> omega⟩
  gates idx :=
    if hlt : idx.val < m * S then
      have hSpos : 0 < S := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; simp at hlt
      let r : Fin m := ⟨idx.val / S, (Nat.div_lt_iff_lt_mul hSpos).mpr hlt⟩
      let g : Nat := idx.val % S
      have hgS : g < (cs r).numGates := by rw [hS r]; exact Nat.mod_lt _ hSpos
      have hdecomp : r.val * S + g = idx.val := by
        dsimp only [r, g]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val S
      let shiftEmb : Fin (n + g) ↪ Fin (n + idx.val) :=
        mkFinEmb (n + idx.val)
          (fun u => if u.val < n then u.val else n + r.val * S + (u.val - n))
          (fun u => by have := u.isLt; split_ifs <;> omega)
          (fun u₁ u₂ h => by
            by_cases h1 : u₁.val < n <;> by_cases h2 : u₂.val < n
            · simp only [h1, h2, ↓reduceIte] at h; exact Fin.ext h
            · simp only [h1, h2, ↓reduceIte] at h; omega
            · simp only [h1, h2, ↓reduceIte] at h; omega
            · simp only [h1, h2, ↓reduceIte] at h; exact Fin.ext (by omega))
      mapAC0pGateOp shiftEmb ((cs r).gates ⟨g, hgS⟩)
    else if _ : idx.val = m * S then
      let outWire (r : Fin m) : Fin (n + idx.val) :=
        let w := (cs r).output
        ⟨if w.val < n then w.val else n + r.val * S + (w.val - n), by
          have hw : w.val < n + S := by rw [← hS r]; exact w.isLt
          have hrS : r.val * S + S ≤ m * S := by
            calc r.val * S + S = (r.val + 1) * S := by ring
              _ ≤ m * S := Nat.mul_le_mul_right S r.isLt
          split_ifs <;> omega⟩
      .bigOr ((Finset.univ : Finset (Fin m)).image outWire)
    else
      .not ⟨n + m * S, by have := idx.isLt; omega⟩

private theorem depthAC0p_cs_congr {n p m : Nat} (cs : Fin m → AC0pDagCircuit n p)
    {r₁ r₂ : Fin m} (hr : r₁ = r₂)
    (j₁ : Fin (cs r₁).numGates) (j₂ : Fin (cs r₂).numGates) (hj : j₁.val = j₂.val)
    (dp : Fin (n + j₂.val) → Nat) :
    depthAC0pGateOp (fun u => dp ⟨u.val, by have := u.isLt; omega⟩) ((cs r₁).gates j₁) =
      depthAC0pGateOp dp ((cs r₂).gates j₂) := by
  subst hr; have hj' : j₁ = j₂ := Fin.ext hj; subst hj'; rfl

private theorem evalAC0p_cs_congr {n p m : Nat} (cs : Fin m → AC0pDagCircuit n p)
    {r₁ r₂ : Fin m} (hr : r₁ = r₂)
    (j₁ : Fin (cs r₁).numGates) (j₂ : Fin (cs r₂).numGates) (hj : j₁.val = j₂.val)
    (ev : Fin (n + j₂.val) → Bool) :
    evalAC0pGateOp p (fun u => ev ⟨u.val, by have := u.isLt; omega⟩) ((cs r₁).gates j₁) =
      evalAC0pGateOp p ev ((cs r₂).gates j₂) := by
  subst hr; have hj' : j₁ = j₂ := Fin.ext hj; subst hj'; rfl

private theorem ac0pBigOrUniform_spec {n p m S : Nat} (negOut : Bool)
    (cs : Fin m → AC0pDagCircuit n p) (hS : ∀ r : Fin m, (cs r).numGates = S)
    {D : Nat} (hD : ∀ r : Fin m, (cs r).depth ≤ D) :
    (ac0pBigOrUniform negOut cs hS).size = m * S + 2 ∧
    (ac0pBigOrUniform negOut cs hS).depth ≤ D + 1 ∧
    ∀ x : Cube n,
      (ac0pBigOrUniform negOut cs hS).eval x =
        (if negOut then !decide (∃ r : Fin m, (cs r).eval x = true)
         else decide (∃ r : Fin m, (cs r).eval x = true)) := by
  let U := ac0pBigOrUniform negOut cs hS
  have hcopy : ∀ (r : Fin m) (t : Nat) (ht : t < n + S),
      have hmap_lt : (if t < n then t else n + r.val * S + (t - n)) < n + U.numGates := by
        dsimp only [U, ac0pBigOrUniform]
        have hrS : r.val * S + S ≤ m * S := by
          calc r.val * S + S = (r.val + 1) * S := by ring
            _ ≤ m * S := Nat.mul_le_mul_right S r.isLt
        split_ifs <;> omega
      have ht_cs : t < n + (cs r).numGates := by rw [hS r]; exact ht
      U.wireDepth ⟨if t < n then t else n + r.val * S + (t - n), hmap_lt⟩ =
        (cs r).wireDepth ⟨t, ht_cs⟩ ∧
      ∀ x : Cube n,
        U.evalWire x ⟨if t < n then t else n + r.val * S + (t - n), hmap_lt⟩ =
          (cs r).evalWire x ⟨t, ht_cs⟩ := by
    intro r t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro ht
        by_cases htn : t < n
        · refine ⟨?_, fun x => ?_⟩
          · conv_lhs => unfold AC0pDagCircuit.wireDepth
            conv_rhs => unfold AC0pDagCircuit.wireDepth
            simp [htn]
          · conv_lhs => unfold AC0pDagCircuit.evalWire
            conv_rhs => unfold AC0pDagCircuit.evalWire
            simp [htn]
        · let g : Nat := t - n
          have hgS : g < S := by omega
          have hSpos : 0 < S := by omega
          have hg_cs : g < (cs r).numGates := by rw [hS r]; exact hgS
          have hrS : r.val * S + S ≤ m * S := by
            calc r.val * S + S = (r.val + 1) * S := by ring
              _ ≤ m * S := Nat.mul_le_mul_right S r.isLt
          let idx : Fin U.numGates := ⟨r.val * S + g, by
            dsimp only [U, ac0pBigOrUniform]; omega⟩
          have hidx_lt : idx.val < m * S := by
            dsimp only [idx]; omega
          have hdiv : idx.val / S = r.val := by
            dsimp only [idx]
            rw [Nat.mul_comm r.val S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hgS, Nat.add_zero]
          have hmod : idx.val % S = g := by
            dsimp only [idx]
            rw [Nat.mul_comm r.val S, Nat.mul_add_mod, Nat.mod_eq_of_lt hgS]
          have hmap_lt0 : (if t < n then t else n + r.val * S + (t - n)) < n + U.numGates := by
            dsimp only [U, ac0pBigOrUniform]; simp only [htn, ↓reduceIte]; omega
          have hfinU : (⟨if t < n then t else n + r.val * S + (t - n), hmap_lt0⟩ : Fin (n + U.numGates)) =
              ⟨n + idx.val, by omega⟩ := by
            ext; simp only [htn, ↓reduceIte]; dsimp only [idx, g]; omega
          have hfinC : (⟨t, by rw [hS r]; exact ht⟩ : Fin (n + (cs r).numGates)) =
              ⟨n + (⟨g, hg_cs⟩ : Fin (cs r).numGates).val, by omega⟩ :=
            Fin.ext (by dsimp only [g]; omega)
          have hU_gate : ∀ (dpU : Fin (n + idx.val) → Nat) (dpC : Fin (n + g) → Nat),
              (∀ u : Fin (n + g),
                dpU ⟨if u.val < n then u.val else n + r.val * S + (u.val - n), by
                  have := u.isLt; dsimp only [idx, g] at *; split_ifs <;> omega⟩ = dpC u) →
              depthAC0pGateOp dpU (U.gates idx) = depthAC0pGateOp dpC ((cs r).gates ⟨g, hg_cs⟩) := by
            intro dpU dpC hdp
            dsimp only [U, ac0pBigOrUniform]
            simp only [hidx_lt, ↓reduceDIte]
            refine (depthAC0pGateOp_map _
              (fun u : Fin (n + idx.val % S) => dpC ⟨u.val, by have := u.isLt; omega⟩)
              dpU (fun u => ?_) _).trans ?_
            · exact (congrArg dpU (Fin.ext (by simp [mkFinEmb_val, hdiv]))).trans
                (hdp ⟨u.val, by have := u.isLt; omega⟩)
            · exact depthAC0p_cs_congr cs (Fin.ext hdiv)
                ⟨idx.val % S, by
                  rw [hS ⟨idx.val / S, (Nat.div_lt_iff_lt_mul hSpos).mpr hidx_lt⟩]
                  exact Nat.mod_lt _ hSpos⟩
                ⟨g, hg_cs⟩ hmod dpC
          have hU_eval : ∀ (evU : Fin (n + idx.val) → Bool) (evC : Fin (n + g) → Bool),
              (∀ u : Fin (n + g),
                evU ⟨if u.val < n then u.val else n + r.val * S + (u.val - n), by
                  have := u.isLt; dsimp only [idx, g] at *; split_ifs <;> omega⟩ = evC u) →
              evalAC0pGateOp p evU (U.gates idx) = evalAC0pGateOp p evC ((cs r).gates ⟨g, hg_cs⟩) := by
            intro evU evC hev
            dsimp only [U, ac0pBigOrUniform]
            simp only [hidx_lt, ↓reduceDIte]
            refine (evalAC0pGateOp_map p _
              (fun u : Fin (n + idx.val % S) => evC ⟨u.val, by have := u.isLt; omega⟩)
              evU (fun u => ?_) _).trans ?_
            · exact (congrArg evU (Fin.ext (by simp [mkFinEmb_val, hdiv]))).trans
                (hev ⟨u.val, by have := u.isLt; omega⟩)
            · exact evalAC0p_cs_congr cs (Fin.ext hdiv)
                ⟨idx.val % S, by
                  rw [hS ⟨idx.val / S, (Nat.div_lt_iff_lt_mul hSpos).mpr hidx_lt⟩]
                  exact Nat.mod_lt _ hSpos⟩
                ⟨g, hg_cs⟩ hmod evC
          refine ⟨?_, fun x => ?_⟩
          · rw [hfinU, hfinC, ac0p_wireDepth_gate, ac0p_wireDepth_gate]
            exact hU_gate _ _ fun u => (ih u.val (by have := u.isLt; omega) (by have := u.isLt; omega)).1
          · rw [hfinU, hfinC, ac0p_evalWire_gate, ac0p_evalWire_gate]
            exact hU_eval _ _ fun u => (ih u.val (by have := u.isLt; omega) (by have := u.isLt; omega)).2 x
  let orGate : Fin U.numGates := ⟨m * S, by dsimp only [U, ac0pBigOrUniform]; omega⟩
  let notGate : Fin U.numGates := ⟨m * S + 1, by dsimp only [U, ac0pBigOrUniform]; omega⟩
  let outWire0 (r : Fin m) : Fin (n + (m * S)) :=
    let w := (cs r).output
    ⟨if w.val < n then w.val else n + r.val * S + (w.val - n), by
      have hw : w.val < n + S := by rw [← hS r]; exact w.isLt
      have hrS : r.val * S + S ≤ m * S := by
        calc r.val * S + S = (r.val + 1) * S := by ring
          _ ≤ m * S := Nat.mul_le_mul_right S r.isLt
      split_ifs <;> omega⟩
  have hor_depth : U.wireDepth ⟨n + orGate.val, by omega⟩ ≤ D + 1 := by
    rw [ac0p_wireDepth_gate]
    have hg_or : U.gates orGate = .bigOr ((Finset.univ : Finset (Fin m)).image outWire0) := by
      dsimp only [U, ac0pBigOrUniform, orGate]; simp only [Nat.lt_irrefl, ↓reduceDIte]; rfl
    rw [hg_or]; dsimp only [depthAC0pGateOp]
    rw [Nat.add_comm D 1]
    refine Nat.add_le_add_left (Finset.sup_le fun w hw => ?_) 1
    rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
    have hw_lt : (cs r).output.val < n + S := by rw [← hS r]; exact (cs r).output.isLt
    dsimp only [outWire0]
    rw [(hcopy r (cs r).output.val hw_lt).1]
    exact hD r
  have hor_eval : ∀ x : Cube n,
      U.evalWire x ⟨n + orGate.val, by omega⟩ =
        decide (∃ r : Fin m, (cs r).eval x = true) := fun x => by
    rw [ac0p_evalWire_gate]
    have hg_or : U.gates orGate = .bigOr ((Finset.univ : Finset (Fin m)).image outWire0) := by
      dsimp only [U, ac0pBigOrUniform, orGate]; simp only [Nat.lt_irrefl, ↓reduceDIte]; rfl
    rw [hg_or]; dsimp only [evalAC0pGateOp]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨w, hw, hev⟩
      rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
      have hw_lt : (cs r).output.val < n + S := by rw [← hS r]; exact (cs r).output.isLt
      dsimp only [outWire0] at hev
      exact ⟨r, ((hcopy r (cs r).output.val hw_lt).2 x).symm.trans hev⟩
    · rintro ⟨r, hev⟩
      have hw_lt : (cs r).output.val < n + S := by rw [← hS r]; exact (cs r).output.isLt
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r),
        ((hcopy r (cs r).output.val hw_lt).2 x).trans hev⟩
  refine ⟨rfl, ?_, fun x => ?_⟩
  · change U.wireDepth U.output ≤ D + 1
    by_cases hneg : negOut = true
    · have hout_eq : U.output = ⟨n + notGate.val, by omega⟩ := by
        ext; dsimp only [U, ac0pBigOrUniform, notGate]; simp [hneg]; omega
      rw [hout_eq, ac0p_wireDepth_gate]
      have hnot1 : ¬ (m * S + 1 < m * S) := by omega
      have hg_not : U.gates notGate = .not ⟨n + m * S, by dsimp only [notGate]; omega⟩ := by
        dsimp only [U, ac0pBigOrUniform, notGate]; simp [hnot1]
      rw [hg_not]; dsimp only [depthAC0pGateOp]
      exact hor_depth
    · have hout_eq : U.output = ⟨n + orGate.val, by omega⟩ := by
        ext; dsimp only [U, ac0pBigOrUniform, orGate]; simp [hneg]
      rw [hout_eq]; exact hor_depth
  · change U.evalWire x U.output = _
    by_cases hneg : negOut = true
    · have hout_eq : U.output = ⟨n + notGate.val, by omega⟩ := by
        ext; dsimp only [U, ac0pBigOrUniform, notGate]; simp [hneg]; omega
      rw [hout_eq, ac0p_evalWire_gate]
      have hnot1 : ¬ (m * S + 1 < m * S) := by omega
      have hg_not : U.gates notGate = .not ⟨n + m * S, by dsimp only [notGate]; omega⟩ := by
        dsimp only [U, ac0pBigOrUniform, notGate]; simp [hnot1]
      rw [hg_not]; dsimp only [evalAC0pGateOp]
      simp only [hneg, ↓reduceIte]
      exact congrArg Bool.not (hor_eval x)
    · have hout_eq : U.output = ⟨n + orGate.val, by omega⟩ := by
        ext; dsimp only [U, ac0pBigOrUniform, orGate]; simp [hneg]
      rw [hout_eq]; simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      exact hor_eval x

/-- **BHKS Proposition 23 (`pdl_balance_to_ac0p_modQ`):**
For any prime `p` (`[Fact p.Prime]`), any `q ≥ 1`, and any `L : PDL (ZMod p) (2 * n) 1` computing
`balanceBool n`, there exist constant-depth (`≤ 5 ≤ 8`) `AC0pDagCircuit n p` circuits of size
`≤ (n + 1) * (3 * n + (p + 3) * L.size + 2) + 2` computing `modQZeroBool q n` and `modQBool q n`. -/
theorem pdl_balance_to_ac0p_modQ {p q n : Nat} [Fact p.Prime] (_hq : 1 ≤ q)
    (L : PDL (ZMod p) (2 * n) 1) (hL : ∀ y : Cube (2 * n), L.eval y 0 = balanceBool n y) :
    (∃ C : AC0pDagCircuit n p,
      C.depth ≤ 5 ∧
      C.size ≤ (n + 1) * (3 * n + (p + 3) * L.size + 2) + 2 ∧
      ∀ x : Cube n, C.eval x = modQZeroBool q n x) ∧
    (∃ C : AC0pDagCircuit n p,
      C.depth ≤ 5 ∧
      C.size ≤ (n + 1) * (3 * n + (p + 3) * L.size + 2) + 2 ∧
      ∀ x : Cube n, C.eval x = modQBool q n x) := by
  obtain ⟨C₀, hC₀_d, hC₀_s, hC₀_ev⟩ := pdl_fp_to_ac0p L 0
  let ks : List Nat := (List.range (n + 1)).filter fun k => decide (k % q = 0)
  have hks_len : ks.length ≤ n + 1 :=
    le_trans (List.length_filter_le _ _) (by simp)
  let cs : Fin ks.length → AC0pDagCircuit n p :=
    fun r => ac0pPadBalance C₀ (ks[r.val]'r.isLt)
  have hS : ∀ r : Fin ks.length, (cs r).numGates = n + C₀.numGates := fun _ => rfl
  have hD : ∀ r : Fin ks.length, (cs r).depth ≤ 4 := fun r => by
    rw [(ac0pPadBalance_spec C₀ _).2.1]; exact hC₀_d
  have hsz_bound : ks.length * (n + C₀.numGates) + 2 ≤
      (n + 1) * (3 * n + (p + 3) * L.size + 2) + 2 := by
    have h1 : n + C₀.numGates ≤ 3 * n + (p + 3) * L.size + 2 := by
      change n + C₀.size ≤ _ at *; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hks_len h1) 2
  have hex_iff : ∀ x : Cube n,
      (∃ r : Fin ks.length, (cs r).eval x = true) ↔ hammingWeight x % q = 0 := fun x => by
    constructor
    · rintro ⟨r, hev⟩
      rw [(ac0pPadBalance_spec C₀ _).2.2 x, hC₀_ev, hL] at hev
      have hmem : ks[r.val]'r.isLt ∈ ks := List.getElem_mem r.isLt
      have hfilt := List.mem_filter.mp hmem
      have hkle : ks[r.val]'r.isLt ≤ n := by
        have := List.mem_range.mp hfilt.1; omega
      have hhw := hammingWeight_padBalanceCube hkle x
      dsimp only [balanceBool] at hev
      have heq_n : hammingWeight (padBalanceCube (ks[r.val]'r.isLt) x) = n := of_decide_eq_true hev
      have hx_eq : hammingWeight x = ks[r.val]'r.isLt := by omega
      rw [hx_eq]; exact of_decide_eq_true hfilt.2
    · intro hmod
      have hle : hammingWeight x ≤ n := hammingWeight_le x
      have hmem : hammingWeight x ∈ ks :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hmod⟩
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      dsimp only [cs]
      rw [hget, (ac0pPadBalance_spec C₀ _).2.2 x, hC₀_ev, hL]
      dsimp only [balanceBool]
      rw [hammingWeight_padBalanceCube hle x]; exact decide_eq_true (by omega)
  refine ⟨⟨ac0pBigOrUniform false cs hS, (ac0pBigOrUniform_spec false cs hS hD).2.1,
      by rw [(ac0pBigOrUniform_spec false cs hS hD).1]; exact hsz_bound, fun x => ?_⟩,
    ⟨ac0pBigOrUniform true cs hS, (ac0pBigOrUniform_spec true cs hS hD).2.1,
      by rw [(ac0pBigOrUniform_spec true cs hS hD).1]; exact hsz_bound, fun x => ?_⟩⟩
  · rw [(ac0pBigOrUniform_spec false cs hS hD).2.2 x]
    dsimp only [Bool.false_eq_true, ↓reduceIte, modQZeroBool]
    exact decide_eq_decide.mpr (hex_iff x)
  · rw [(ac0pBigOrUniform_spec true cs hS hD).2.2 x]
    have h0 : decide (∃ r : Fin ks.length, (cs r).eval x = true) = modQZeroBool q n x := by
      dsimp only [modQZeroBool]; exact decide_eq_decide.mpr (hex_iff x)
    simp only [↓reduceIte, h0]
    dsimp only [modQZeroBool, modQBool]
    by_cases hm : hammingWeight x % q = 0 <;> simp [hm]

/-- **BHKS Corollary 24 (`pdl_extField_balance_not_poly`):**
For any finite field `F` of prime characteristic `p` (`[Field F] [Fintype F] [CharP F p]`), no
polynomial-size `PDL` family over `F` computes `balanceBool n` on `2 * n` inputs. -/
theorem pdl_extField_balance_not_poly (F : Type) [Field F] [Fintype F] {p : Nat}
    [Fact p.Prime] [CharP F p] (deg : Nat) :
    ¬ ∃ L : (n : Nat) → PDL F (2 * n) 1,
      (∀ n, (L n).size ≤ (n + 2) ^ deg) ∧
      (∀ n (y : Cube (2 * n)), (L n).eval y 0 = balanceBool n y) := by
  rintro ⟨L, hsz, hev⟩
  obtain ⟨k, hk, ⟨e⟩⟩ := finiteField_addEquiv_fin_zmod F p
  let r : Nat := if p = 2 then 3 else 2
  have hr_prime : r.Prime := by dsimp only [r]; split_ifs <;> decide
  have hr1 : 1 ≤ r := hr_prime.one_le
  have hpr_ne : p ≠ r := by
    dsimp only [r]; by_cases hp2 : p = 2 <;> simp [hp2]
  have hC : ∀ n, ∃ C : AC0pDagCircuit n p,
      C.depth ≤ 5 ∧
      C.size ≤ (n + 1) * (3 * n + (p + 3) * (k * (n + 2) ^ deg) + 2) + 2 ∧
      ∀ x : Cube n, C.eval x = modQBool r n x := fun n => by
    obtain ⟨L', hL'_ev, _, hL'_sz⟩ := pdl_extField_to_primeField hk e (L n)
    have hbal : ∀ y : Cube (2 * n), L'.eval y 0 = balanceBool n y :=
      fun y => (congrFun (hL'_ev y) 0).trans (hev n y)
    obtain ⟨C, hCd, hCs, hCev⟩ := (pdl_balance_to_ac0p_modQ hr1 L' hbal).2
    refine ⟨C, hCd, le_trans hCs ?_, hCev⟩
    have hL'_le : L'.size ≤ k * (n + 2) ^ deg := le_trans hL'_sz (Nat.mul_le_mul_left k (hsz n))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (n + 1)
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (p + 3) hL'_le) (3 * n)) 2)) 2
  choose C hCd hCs hCev using hC
  let A : Nat := (p + 3) * k + 6
  have hpoly : ∀ n, (C n).size ≤ (n + 2) ^ (A + deg + 2) := fun n => by
    have hge1 : 1 ≤ (n + 2) ^ deg := Nat.one_le_pow _ _ (by omega)
    have h2A : A ≤ (n + 2) ^ A :=
      le_trans (le_of_lt (Nat.lt_two_pow_self (n := A))) (Nat.pow_le_pow_left (by omega) A)
    have hinner : 3 * n + (p + 3) * (k * (n + 2) ^ deg) + 2 ≤ A * ((n + 2) ^ deg * (n + 2)) := by
      have h1 : (p + 3) * (k * (n + 2) ^ deg) ≤ (p + 3) * k * ((n + 2) ^ deg * (n + 2)) := by
        calc (p + 3) * (k * (n + 2) ^ deg) = ((p + 3) * k) * (n + 2) ^ deg := by ring
          _ ≤ ((p + 3) * k) * ((n + 2) ^ deg * (n + 2)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : 3 * n + 2 ≤ 5 * ((n + 2) ^ deg * (n + 2)) := by
        have : 3 * n + 2 ≤ 5 * (n + 2) := by omega
        calc 3 * n + 2 ≤ 5 * (n + 2) := this
          _ = (5 * 1) * (n + 2) := by ring
          _ ≤ (5 * (n + 2) ^ deg) * (n + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hge1)
          _ = 5 * ((n + 2) ^ deg * (n + 2)) := by ring
      dsimp only [A]; nlinarith
    have houter : (n + 1) * (A * ((n + 2) ^ deg * (n + 2))) + 2 ≤
        A * ((n + 2) ^ deg * (n + 2) ^ 2) := by
      have hA_pos : 6 ≤ A := by dsimp only [A]; omega
      have hB_pos : 2 ≤ (n + 2) ^ deg * (n + 2) := by nlinarith
      have hsq : A * ((n + 2) ^ deg * (n + 2) ^ 2) =
          (n + 1) * (A * ((n + 2) ^ deg * (n + 2))) + A * ((n + 2) ^ deg * (n + 2)) := by ring
      rw [hsq]; nlinarith
    calc (C n).size ≤ (n + 1) * (3 * n + (p + 3) * (k * (n + 2) ^ deg) + 2) + 2 := hCs n
      _ ≤ (n + 1) * (A * ((n + 2) ^ deg * (n + 2))) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hinner) 2
      _ ≤ A * ((n + 2) ^ deg * (n + 2) ^ 2) := houter
      _ ≤ (n + 2) ^ A * ((n + 2) ^ deg * (n + 2) ^ 2) := Nat.mul_le_mul_right _ h2A
      _ = (n + 2) ^ (A + deg + 2) := by rw [← pow_add, ← pow_add]; ring_nf
  exact smol93_modQ_not_in_poly_size_ac0p p r 5 (A + deg + 2) hr_prime hpr_ne C hCd hpoly hCev

/-- Linear-size degree-`1` `PDL` computing `balanceBool n` over any characteristic-zero field `G`. -/
theorem pdl_balance_linear_charZero (G : Type) [Field G] [CharZero G] (n : Nat) :
    ∃ L : PDL G (2 * n) 1,
      (∀ y : Cube (2 * n), L.eval y 0 = balanceBool n y) ∧
      L.deg ≤ 1 ∧
      L.size ≤ 2 * n + 3 := by
  classical
  let q : TwinPoly G (2 * n) :=
    (∑ i : Fin (2 * n), MvPolynomial.X (posVar (2 * n) i)) + MvPolynomial.C (-(n : G))
  let L : PDL G (2 * n) 1 := { rules := [(q, fun _ => false)], defaultOut := fun _ => true }
  have hq_ev : ∀ y : Cube (2 * n), evalTwin y q = ((hammingWeight y : Nat) : G) - (n : G) := fun y => by
    dsimp only [q, evalTwin, hammingWeight]
    rw [map_add, map_sum, MvPolynomial.eval_C, Finset.card_filter, Nat.cast_sum, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_X]; dsimp only [twinAssign, posVar]; simp only [i.isLt, ↓reduceDIte]
    cases y i <;> simp
  refine ⟨L, fun y => ?_, ?_, ?_⟩
  · dsimp only [PDL.eval, L, pdlEvalRules, balanceBool]
    rw [hq_ev y]
    by_cases h0 : ((hammingWeight y : Nat) : G) - (n : G) = 0
    · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hcast : ((hammingWeight y : Nat) : G) = (n : G) := sub_eq_zero.mp h0
      exact (decide_eq_true (Nat.cast_injective hcast)).symm
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (decide_eq_false (fun heq => h0 (by rw [heq, sub_self]))).symm
  · rw [pdlDeg_le_iff]; intro r hr
    rcases List.mem_singleton.mp hr with rfl
    dsimp only [twinDeg, AlgebraicProofCore.polyDeg, q]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      simp [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · dsimp only [PDL.size, L, twinLineSize, twinSize, AlgebraicProofCore.polySize, q]
    simp only [List.map_singleton, List.sum_singleton]
    have hadd_supp : ((∑ i : Fin (2 * n), (MvPolynomial.X (posVar (2 * n) i) : TwinPoly G (2 * n))) +
        MvPolynomial.C (-(n : G))).support.card ≤ 2 * n + 1 := by
      have h1 : (∑ i : Fin (2 * n), (MvPolynomial.X (posVar (2 * n) i) : TwinPoly G (2 * n))).support.card ≤
          2 * n := by
        calc (∑ i : Fin (2 * n), (MvPolynomial.X (posVar (2 * n) i) : TwinPoly G (2 * n))).support.card
            ≤ ∑ i : Fin (2 * n), (MvPolynomial.X (posVar (2 * n) i) : TwinPoly G (2 * n)).support.card :=
              AlgebraicProofCore.polySize_sum_le _ _
          _ ≤ ∑ _ : Fin (2 * n), 1 := Finset.sum_le_sum fun _ _ => by
              rw [MvPolynomial.X]
              exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
          _ = 2 * n := by simp
      have h2 : (MvPolynomial.C (-(n : G)) : TwinPoly G (2 * n)).support.card ≤ 1 := by
        rw [← MvPolynomial.monomial_zero']
        exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
      have hadd := le_trans (Finset.card_le_card (MvPolynomial.support_add
          (p := ∑ i : Fin (2 * n), (MvPolynomial.X (posVar (2 * n) i) : TwinPoly G (2 * n)))
          (q := MvPolynomial.C (-(n : G))))) (Finset.card_union_le _ _)
      omega
    omega

/-- Concrete `Q-balance_{2n}` `BlockQBF` family on `2 * n` inputs (`1 ≤ n`) via `symmNandCircuit`. -/
def qBalanceBlockQBF (n : Nat) (hn : 1 ≤ n) :
    BlockQBF (2 * n + 1 +
      (symmNandCircuit (2 * n) (by omega) (fun w => decide (w = n))).gates.length) 1 :=
  qCircuitBlockQBF (symmNandCircuit (2 * n) (by omega) (fun w => decide (w = n)))
    (symmNandCircuit_spec (2 * n) (by omega) (fun w => decide (w = n))).2.1

/-- Quadratic variable-and-gate count bound for `qBalanceBlockQBF` (`symmNandCircuit` on `2 * n` bits). -/
theorem quad_gate_bound_balance (n : Nat) :
    2 * n + 1 + (8 * (2 * n) ^ 2 + 11 * (2 * n) + 6) + 3 ≤ (2 ^ 5) * (n + 2) ^ 2 := by
  have h : (2 ^ 5) * (n + 2) ^ 2 =
      (2 * n + 1 + (8 * (2 * n) ^ 2 + 11 * (2 * n) + 6) + 3) + (104 * n + 118) := by ring
  omega

/-- **BHKS Theorem 25(2) (`qpc_finite_vs_charZero_incomparability`):**
For any finite field `F` of prime characteristic `p` (`[Field F] [Fintype F] [CharP F p]`) and any
subfield `G` of `ℂ` (`φ : G →+* ℂ`), `Q-PC(F)` and `Q-PC(G)` are unconditionally `p`-incomparable
(`Q-PC(F) ⋈_p Q-PC(G)`):
- `qModZeroBlockQBF p n` admits cubic-size degree-`1` `NormalQPCProof F` refutations, yet admits
  no polynomial-size `QPCProof G` family (`2^{Ω(n)}` lower bound via `qpc_par_and_modK_exp_size_lb_complex`);
- `qBalanceBlockQBF n` admits cubic-size degree-`1` `NormalQPCProof G` refutations, yet admits
  no polynomial-size `QPCProof F` family (via Corollary 24). -/
theorem qpc_finite_vs_charZero_incomparability
    (F : Type) [Field F] [Fintype F] {p : Nat} [Fact p.Prime] [CharP F p]
    {G : Type} [Field G] (φ : G →+* ℂ) :
    ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof F (qModZeroBlockQBF p n hn),
        π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
     (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ π : QPCProof G (qModZeroBlockQBF p n hn), π.size ≤ (n + 2) ^ deg)) ∧
    ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof G (qBalanceBlockQBF n hn),
        π.size ≤ (32 * n ^ 2 + 24 * n + 9) * (2 * n + 4) ∧ π.existDeg ≤ 1) ∧
     (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
        ∃ π : QPCProof F (qBalanceBlockQBF n hn), π.size ≤ (n + 2) ^ deg)) := by
  have hCharZeroG : CharZero G :=
    ⟨fun a b h => Nat.cast_injective (R := ℂ) (by simpa using congrArg φ h)⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn
    obtain ⟨Lf, hLf_ev, hLf_deg, hLf_sz⟩ := pdl_modP_linear_charP F (p := p) n
    have hsp := symmNandCircuit_spec n hn (fun w => decide (w % p = 0))
    obtain ⟨π, hπ_sz, hπ_deg⟩ := pdl_to_qpc_qCircuit _ hsp.2.1 Lf
      (fun α => (hLf_ev α).trans (hsp.2.2 α).symm)
    refine ⟨π, ?_, le_trans hπ_deg hLf_deg⟩
    let sz : Nat := π.size
    have hπ_sz' : sz ≤
        (n + (symmNandCircuit n hn (fun w => decide (w % p = 0))).gates.length + 3) *
          (Lf.size + 1) := hπ_sz
    rw [hsp.1] at hπ_sz'
    calc π.size = sz := rfl
      _ ≤ (n + (8 * n ^ 2 + 11 * n + 6) + 3) * ((n + 2) + 1) :=
          le_trans hπ_sz' (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLf_sz 1))
      _ = (8 * n ^ 2 + 12 * n + 9) * (n + 3) := by ring
  · intro deg hall
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    let E : Nat := 6 * deg + 18
    let M₀ : Nat := 288 * (p - 1) ^ 2 + 2
    let k : Nat := M₀ * (E + 1)
    let u : Nat := 2 ^ (2 * k)
    let m : Nat := 288 * (p - 1) ^ 2 * u
    have hu_pos : 1 ≤ u := Nat.one_le_pow _ 2 (by decide)
    have hm1 : 1 ≤ m := by
      dsimp only [m]
      have hp1 : 1 ≤ (p - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    obtain ⟨π, hπ_sz⟩ := hall m hm1
    have hsp := symmNandCircuit_spec m hm1 (fun w => decide (w % p = 0))
    have hlb := (qpc_par_and_modK_exp_size_lb_complex φ hm1 hp2).2.2
      (symmNandCircuit m hm1 (fun w => decide (w % p = 0))) hsp.2.1 hsp.2.2 π
    let sz : Nat := π.size
    have hlb' : 2 ^ (((m / (p - 1) + 1) / 2) ^ 2 / (72 * m)) ≤
        2 * (((m + 1 + (symmNandCircuit m hm1 (fun w => decide (w % p = 0))).gates.length + 3) *
          (sz + 1) ^ 3) ^ 2 + 2) := hlb
    rw [hsp.1] at hlb'
    have hrhs_le : 2 * (((m + 1 + (8 * m ^ 2 + 11 * m + 6) + 3) * (sz + 1) ^ 3) ^ 2 + 2) ≤
        (m + 2) ^ E := by
      have h1 := poly_pdl_size_sq_bound (k := 3) (quad_gate_bound_mod m) hπ_sz
        (c := 6 * deg + 17) (by omega)
      have hge2 : 2 ≤ (m + 2) ^ (6 * deg + 17) :=
        le_trans (by omega : 2 ≤ m + 2) (by
          calc m + 2 = (m + 2) ^ 1 := (pow_one _).symm
            _ ≤ (m + 2) ^ (6 * deg + 17) := Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 * (((m + 1 + (8 * m ^ 2 + 11 * m + 6) + 3) * (sz + 1) ^ 3) ^ 2 + 2)
          ≤ 2 * ((m + 2) ^ (6 * deg + 17) + 1) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right h1 1)
        _ ≤ 3 * (m + 2) ^ (6 * deg + 17) := by omega
        _ ≤ (m + 2) * (m + 2) ^ (6 * deg + 17) := Nat.mul_le_mul_right _ (by omega)
        _ = (m + 2) ^ E := by dsimp only [E]; rw [mul_comm, ← pow_succ]
    -- Show `u ≤ ((m / (p - 1) + 1) / 2) ^ 2 / (72 * m)`.
    have hu_le_exp : u ≤ ((m / (p - 1) + 1) / 2) ^ 2 / (72 * m) := by
      let halfU : Nat := 144 * (p - 1) * u
      have hdiv_p : 2 * halfU ≤ m / (p - 1) := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr ?_
        dsimp only [m, halfU]; ring_nf; exact le_rfl
      have hhalf : halfU ≤ (m / (p - 1) + 1) / 2 := by omega
      refine (Nat.le_div_iff_mul_le (by omega : 0 < 72 * m)).mpr ?_
      calc u * (72 * m) = halfU ^ 2 := by dsimp only [m, halfU]; ring
        _ ≤ ((m / (p - 1) + 1) / 2) ^ 2 := Nat.pow_le_pow_left hhalf 2
    -- Show `(m + 2) ^ E < 2 ^ u`.
    have hpoly_lt : (m + 2) ^ E < 2 ^ u := by
      have hm2_le : m + 2 ≤ M₀ * u := by dsimp only [m, M₀]; nlinarith
      have hM₀_le_k : M₀ ≤ k := by dsimp only [k]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hM₀_pow : M₀ ≤ 2 ^ k :=
        le_trans (le_of_lt (Nat.lt_two_pow_self (n := M₀))) (Nat.pow_le_pow_right (by decide) hM₀_le_k)
      have hMu : M₀ * u ≤ 2 ^ (3 * k) := by
        calc M₀ * u ≤ 2 ^ k * 2 ^ (2 * k) := Nat.mul_le_mul_right u hM₀_pow
          _ = 2 ^ (3 * k) := by rw [← pow_add]; congr 1; omega
      have hpowE : (m + 2) ^ E ≤ 2 ^ (3 * k * E) := by
        calc (m + 2) ^ E ≤ (M₀ * u) ^ E := Nat.pow_le_pow_left hm2_le E
          _ ≤ (2 ^ (3 * k)) ^ E := Nat.pow_le_pow_left hMu E
          _ = 2 ^ (3 * k * E) := by rw [← pow_mul]
      have h3E_le_k : 3 * E ≤ k := by
        have hM₀_ge : 4 ≤ M₀ := by
          dsimp only [M₀]; have : 1 ≤ (p - 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
        dsimp only [k]; nlinarith
      have hk_sq : 3 * k * E < u := by
        have h1 : 3 * k * E ≤ k ^ 2 := by
          calc 3 * k * E = k * (3 * E) := by ring
            _ ≤ k * k := Nat.mul_le_mul_left k h3E_le_k
            _ = k ^ 2 := (sq k).symm
        have h2 : k ^ 2 < 2 ^ (2 * k) := by
          calc k ^ 2 < (2 ^ k) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := k)) (by decide)
            _ = 2 ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm]
        exact lt_of_le_of_lt h1 h2
      exact lt_of_le_of_lt hpowE (Nat.pow_lt_pow_right (by decide) hk_sq)
    have h2u_le : 2 ^ u ≤ 2 ^ (((m / (p - 1) + 1) / 2) ^ 2 / (72 * m)) :=
      Nat.pow_le_pow_right (by decide) hu_le_exp
    exact absurd (le_trans h2u_le (le_trans hlb' hrhs_le)) (not_le_of_gt hpoly_lt)
  · intro n hn
    obtain ⟨Lf, hLf_ev, hLf_deg, hLf_sz⟩ := pdl_balance_linear_charZero G n
    have hsp := symmNandCircuit_spec (2 * n) (by omega) (fun w => decide (w = n))
    obtain ⟨π, hπ_sz, hπ_deg⟩ := pdl_to_qpc_qCircuit _ hsp.2.1 Lf
      (fun y => (hLf_ev y).trans (hsp.2.2 y).symm)
    refine ⟨π, ?_, le_trans hπ_deg hLf_deg⟩
    let sz : Nat := π.size
    have hπ_sz' : sz ≤
        (2 * n + (symmNandCircuit (2 * n) (by omega) (fun w => decide (w = n))).gates.length + 3) *
          (Lf.size + 1) := hπ_sz
    rw [hsp.1] at hπ_sz'
    calc π.size = sz := rfl
      _ ≤ (2 * n + (8 * (2 * n) ^ 2 + 11 * (2 * n) + 6) + 3) * ((2 * n + 3) + 1) :=
          le_trans hπ_sz' (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLf_sz 1))
      _ = (32 * n ^ 2 + 24 * n + 9) * (2 * n + 4) := by ring
  · intro deg hall
    have hex_pdl : ∀ n, ∃ L : PDL F (2 * n) 1,
        L.size ≤ (n + 2) ^ (6 * deg + 21) ∧
        ∀ y : Cube (2 * n), L.eval y 0 = balanceBool n y := fun n => by
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨{ rules := [], defaultOut := fun _ => true },
          by dsimp only [PDL.size]; exact Nat.one_le_pow _ 2 (by decide), fun y => ?_⟩
        dsimp only [PDL.eval, pdlEvalRules, balanceBool, hammingWeight]; simp
      · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
        obtain ⟨π, hπ_sz⟩ := hall n hn
        have hsp := symmNandCircuit_spec (2 * n) (by omega) (fun w => decide (w = n))
        obtain ⟨Lf, hLf_ev, hLf_sz⟩ := qpc_qCircuit_extracts_pdl _ hsp.2.1 π
        refine ⟨Lf, ?_, fun y => (hLf_ev y).trans (hsp.2.2 y)⟩
        let sz : Nat := π.size
        have hLf_sz' : Lf.size ≤
            ((2 * n + 1 +
              (symmNandCircuit (2 * n) (by omega) (fun w => decide (w = n))).gates.length + 3) *
              (sz + 1) ^ 3) ^ 2 + 1 := hLf_sz
        rw [hsp.1] at hLf_sz'
        exact le_trans hLf_sz' (poly_pdl_size_sq_bound (k := 5) (quad_gate_bound_balance n) hπ_sz rfl)
    choose L hLsz hLev using hex_pdl
    exact pdl_extField_balance_not_poly F (6 * deg + 21) ⟨L, hLsz, hLev⟩

/-- **BHKS Theorem 25 (`bhks24_thm25_qpc_field_incomparability` — Complete Field Incomparability):**
Unifies both regimes of BHKS Theorem 25:
1. Any two finite fields `F, G` of distinct prime characteristics `p ≠ r` satisfy
   `Q-PC(F) ⋈_p Q-PC(G)`;
2. Any finite field `F` of prime characteristic `p` and any subfield `G` of `ℂ` (`G →+* ℂ`)
   satisfy `Q-PC(F) ⋈_p Q-PC(G)`. -/
theorem bhks24_thm25_qpc_field_incomparability :
    (∀ (F : Type) [Field F] [Fintype F] {p : Nat} [Fact p.Prime] [CharP F p]
       (G : Type) [Field G] [Fintype G] {r : Nat} [Fact r.Prime] [CharP G r],
      p ≠ r →
      ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof F (qModZeroBlockQBF p n hn),
          π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
       (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
          ∃ π : QPCProof G (qModZeroBlockQBF p n hn), π.size ≤ (n + 2) ^ deg)) ∧
      ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof G (qModZeroBlockQBF r n hn),
          π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
       (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
          ∃ π : QPCProof F (qModZeroBlockQBF r n hn), π.size ≤ (n + 2) ^ deg))) ∧
    (∀ (F : Type) [Field F] [Fintype F] {p : Nat} [Fact p.Prime] [CharP F p]
       {G : Type} [Field G] (_ : G →+* ℂ),
      ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof F (qModZeroBlockQBF p n hn),
          π.size ≤ (8 * n ^ 2 + 12 * n + 9) * (n + 3) ∧ π.existDeg ≤ 1) ∧
       (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
          ∃ π : QPCProof G (qModZeroBlockQBF p n hn), π.size ≤ (n + 2) ^ deg)) ∧
      ((∀ (n : Nat) (hn : 1 ≤ n), ∃ π : NormalQPCProof G (qBalanceBlockQBF n hn),
          π.size ≤ (32 * n ^ 2 + 24 * n + 9) * (2 * n + 4) ∧ π.existDeg ≤ 1) ∧
       (∀ deg : Nat, ¬ ∀ (n : Nat) (hn : 1 ≤ n),
          ∃ π : QPCProof F (qBalanceBlockQBF n hn), π.size ≤ (n + 2) ^ deg))) :=
  ⟨fun F _ _ {_} _ _ G _ _ {_} _ _ hne => qpc_finite_field_char_incomparability F G hne,
   fun F _ _ {_} _ _ {_} _ φ => qpc_finite_vs_charZero_incomparability F φ⟩

/-! ## Section 3: Unbounded-Alternation Tree-Like `Q-C-Frege ↔ C-UDL` (BHKS §6 Theorem 26) -/

/-- Closed prenex QBF `Q_0 x_0 ⋯ Q_{n-1} x_{n-1}. φ` with arbitrary (unbounded) quantifier
alternation over `Fin n` ordered from outermost (`0`) to innermost (`n - 1`). -/
structure UnboundedQBF (n : Nat) where
  -- Quantifier (`exist` or `univ`) binding each variable `i : Fin n`.
  quant : Fin n → PNP.QBFProofComplexityCore.Quant
  -- Propositional CNF matrix over `Fin n`.
  matrix : CNF n

/-- Recursive game semantics of `Φ : UnboundedQBF n` starting from prefix position `t ≤ n`. -/
def UnboundedQBF.evalAux {n : Nat} (Φ : UnboundedQBF n) (t : Nat) (α : Cube n) : Bool :=
  if h : t < n then
    match Φ.quant ⟨t, h⟩ with
    | .exist =>
        Φ.evalAux (t + 1) (updateFinAssign α ⟨t, h⟩ false) ||
        Φ.evalAux (t + 1) (updateFinAssign α ⟨t, h⟩ true)
    | .univ =>
        Φ.evalAux (t + 1) (updateFinAssign α ⟨t, h⟩ false) &&
        Φ.evalAux (t + 1) (updateFinAssign α ⟨t, h⟩ true)
  else
    Φ.matrix.eval α
termination_by n - t

/-- Truth value of a closed unbounded-alternation QBF `Φ : UnboundedQBF n`. -/
def UnboundedQBF.eval {n : Nat} (Φ : UnboundedQBF n) : Bool :=
  Φ.evalAux 0 (fun _ => false)

/-- Total symbol size `1 + ∑_{c ∈ matrix} (|c| + 1)` of `Φ.matrix`. -/
def UnboundedQBF.formulaSize {n : Nat} (Φ : UnboundedQBF n) : Nat :=
  Φ.matrix.foldl (fun acc c => acc + c.length + 1) 1

/-- `1 ≤ Φ.formulaSize` for every `Φ : UnboundedQBF n`. -/
theorem UnboundedQBF.formulaSize_pos {n : Nat} (Φ : UnboundedQBF n) :
    1 ≤ Φ.formulaSize := by
  have hgen : ∀ (cs : List (Clause n)) (init : Nat),
      init ≤ cs.foldl (fun acc c => acc + c.length + 1) init := by
    intro cs; induction cs with
    | nil => intro init; exact le_refl init
    | cons c rest ih =>
        intro init; dsimp only [List.foldl_cons]
        exact le_trans (by omega) (ih (init + c.length + 1))
  exact hgen Φ.matrix 1

/-- Boolean circuit representation class `C` over `n` variables closed under constants, literals,
Boolean connectives (`¬, ∧, ∨`), and constant variable restriction with linear size bounds
(as required for `Q-C-Frege^tree` and `C-UDL` in BHKS §6 Theorem 26). -/
structure CircuitClass (n : Nat) where
  -- Underlying circuit or formula syntax type.
  Repr : Type
  -- Boolean evaluation at an assignment `α : Cube n`.
  eval : Cube n → Repr → Bool
  -- Representation size (`≥ 1`).
  size : Repr → Nat
  -- Syntactic variable support in `Fin n`.
  vars : Repr → Finset (Fin n)
  -- Every circuit has positive size.
  size_pos : ∀ c : Repr, 1 ≤ size c
  -- Evaluation depends only on variables in `vars c`.
  eval_congr : ∀ {c : Repr} {α β : Cube n},
    (∀ i ∈ vars c, α i = β i) → eval α c = eval β c
  -- Constant circuit (`false` or `true`).
  constC : Bool → Repr
  -- Semantics of `constC`.
  eval_constC : ∀ (α : Cube n) (b : Bool), eval α (constC b) = b
  -- Variable support of `constC` is empty.
  vars_constC : ∀ b : Bool, vars (constC b) = ∅
  -- Size of `constC` is `1`.
  size_constC : ∀ b : Bool, size (constC b) = 1
  -- Literal circuit `(x_v == s)`.
  litC : Fin n → Bool → Repr
  -- Semantics of `litC`.
  eval_litC : ∀ (α : Cube n) (v : Fin n) (s : Bool), eval α (litC v s) = (α v == s)
  -- Variable support of `litC v s` is contained in `{v}`.
  vars_litC : ∀ (v : Fin n) (s : Bool), vars (litC v s) ⊆ {v}
  -- Size of `litC` is `1`.
  size_litC : ∀ (v : Fin n) (s : Bool), size (litC v s) = 1
  -- Negation combinator.
  notC : Repr → Repr
  -- Semantics of `notC`.
  eval_notC : ∀ (α : Cube n) (c : Repr), eval α (notC c) = !(eval α c)
  -- Negation preserves variable support.
  vars_notC : ∀ c : Repr, vars (notC c) ⊆ vars c
  -- Negation adds at most `1` to size.
  size_notC : ∀ c : Repr, size (notC c) ≤ size c + 1
  -- Conjunction combinator.
  andC : Repr → Repr → Repr
  -- Semantics of `andC`.
  eval_andC : ∀ (α : Cube n) (a b : Repr), eval α (andC a b) = (eval α a && eval α b)
  -- Conjunction support is contained in the union.
  vars_andC : ∀ a b : Repr, vars (andC a b) ⊆ vars a ∪ vars b
  -- Conjunction size is bounded by `size a + size b + 1`.
  size_andC : ∀ a b : Repr, size (andC a b) ≤ size a + size b + 1
  -- Disjunction combinator.
  orC : Repr → Repr → Repr
  -- Semantics of `orC`.
  eval_orC : ∀ (α : Cube n) (a b : Repr), eval α (orC a b) = (eval α a || eval α b)
  -- Disjunction support is contained in the union.
  vars_orC : ∀ a b : Repr, vars (orC a b) ⊆ vars a ∪ vars b
  -- Disjunction size is bounded by `size a + size b + 1`.
  size_orC : ∀ a b : Repr, size (orC a b) ≤ size a + size b + 1
  -- Restriction `c[v / b]` fixing variable `v` to constant `b`.
  substC : Fin n → Bool → Repr → Repr
  -- Semantics of `substC`.
  eval_substC : ∀ (α : Cube n) (v : Fin n) (b : Bool) (c : Repr),
    eval α (substC v b c) = eval (updateFinAssign α v b) c
  -- Restriction eliminates `v` from `vars c`.
  vars_substC : ∀ (v : Fin n) (b : Bool) (c : Repr), vars (substC v b c) ⊆ (vars c).erase v
  -- Restriction never increases circuit size.
  size_substC : ∀ (v : Fin n) (b : Bool) (c : Repr), size (substC v b c) ≤ size c

/-- Concrete Boolean formula syntax witnessing non-vacuous inhabitation of `CircuitClass n`. -/
inductive CExpr (n : Nat) where
  -- Boolean constant leaf.
  | const (b : Bool)
  -- Signed variable literal leaf.
  | varLit (v : Fin n) (s : Bool)
  -- Unary negation node.
  | not (e : CExpr n)
  -- Binary conjunction node.
  | and (e₁ e₂ : CExpr n)
  -- Binary disjunction node.
  | or (e₁ e₂ : CExpr n)

/-- Evaluate a `CExpr n` on `α : Cube n`. -/
def CExpr.eval {n : Nat} (α : Cube n) : CExpr n → Bool
  | .const b => b
  | .varLit v s => α v == s
  | .not e => !(e.eval α)
  | .and e₁ e₂ => e₁.eval α && e₂.eval α
  | .or e₁ e₂ => e₁.eval α || e₂.eval α

/-- Node count (`≥ 1`) of a `CExpr n`. -/
def CExpr.size {n : Nat} : CExpr n → Nat
  | .const _ => 1
  | .varLit _ _ => 1
  | .not e => e.size + 1
  | .and e₁ e₂ => e₁.size + e₂.size + 1
  | .or e₁ e₂ => e₁.size + e₂.size + 1

/-- Variable support of a `CExpr n`. -/
def CExpr.vars {n : Nat} : CExpr n → Finset (Fin n)
  | .const _ => ∅
  | .varLit v _ => {v}
  | .not e => e.vars
  | .and e₁ e₂ => e₁.vars ∪ e₂.vars
  | .or e₁ e₂ => e₁.vars ∪ e₂.vars

/-- Substitute `v ↦ b` throughout a `CExpr n` without increasing size. -/
def CExpr.subst {n : Nat} (v : Fin n) (b : Bool) : CExpr n → CExpr n
  | .const c => .const c
  | .varLit w s => if w = v then .const (b == s) else .varLit w s
  | .not e => .not (e.subst v b)
  | .and e₁ e₂ => .and (e₁.subst v b) (e₂.subst v b)
  | .or e₁ e₂ => .or (e₁.subst v b) (e₂.subst v b)

/-- Concrete inhabited `CircuitClass n` of De Morgan Boolean formulas (`CExpr n`). -/
def deMorganCircuitClass (n : Nat) : CircuitClass n where
  Repr := CExpr n
  eval := CExpr.eval
  size := CExpr.size
  vars := CExpr.vars
  size_pos c := by cases c <;> dsimp only [CExpr.size] <;> omega
  eval_congr {c α β} h := by
    induction c with
    | const b => rfl
    | varLit v s =>
        dsimp only [CExpr.eval, CExpr.vars] at h ⊢
        rw [h v (Finset.mem_singleton_self v)]
    | not e ih =>
        dsimp only [CExpr.eval, CExpr.vars] at h ⊢
        rw [ih h]
    | and e₁ e₂ ih₁ ih₂ =>
        dsimp only [CExpr.eval, CExpr.vars] at h ⊢
        rw [ih₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
            ih₂ (fun i hi => h i (Finset.mem_union_right _ hi))]
    | or e₁ e₂ ih₁ ih₂ =>
        dsimp only [CExpr.eval, CExpr.vars] at h ⊢
        rw [ih₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
            ih₂ (fun i hi => h i (Finset.mem_union_right _ hi))]
  constC := .const
  eval_constC _ _ := rfl
  vars_constC _ := rfl
  size_constC _ := rfl
  litC := .varLit
  eval_litC _ _ _ := rfl
  vars_litC _ _ := Finset.Subset.refl _
  size_litC _ _ := rfl
  notC := .not
  eval_notC _ _ := rfl
  vars_notC _ := Finset.Subset.refl _
  size_notC _ := le_refl _
  andC := .and
  eval_andC _ _ _ := rfl
  vars_andC _ _ := Finset.Subset.refl _
  size_andC _ _ := le_refl _
  orC := .or
  eval_orC _ _ _ := rfl
  vars_orC _ _ := Finset.Subset.refl _
  size_orC _ _ := le_refl _
  substC := CExpr.subst
  eval_substC α v b c := by
    induction c with
    | const _ => rfl
    | varLit w s =>
        dsimp only [CExpr.subst, CExpr.eval, updateFinAssign]
        by_cases hwv : w = v <;> simp [hwv, CExpr.eval]
    | not e ih => dsimp only [CExpr.subst, CExpr.eval]; rw [ih]
    | and e₁ e₂ ih₁ ih₂ => dsimp only [CExpr.subst, CExpr.eval]; rw [ih₁, ih₂]
    | or e₁ e₂ ih₁ ih₂ => dsimp only [CExpr.subst, CExpr.eval]; rw [ih₁, ih₂]
  vars_substC v b c := by
    induction c with
    | const _ => simp [CExpr.subst, CExpr.vars]
    | varLit w s =>
        dsimp only [CExpr.subst, CExpr.vars]
        by_cases hwv : w = v
        · subst hwv; simp [CExpr.vars]
        · simp only [hwv, ↓reduceIte, CExpr.vars]
          intro x hx; rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_singleton_self w⟩
    | not e ih => exact ih
    | and e₁ e₂ ih₁ ih₂ =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · have h1' := Finset.mem_erase.mp (ih₁ h1)
          exact Finset.mem_erase.mpr ⟨h1'.1, Finset.mem_union_left _ h1'.2⟩
        · have h2' := Finset.mem_erase.mp (ih₂ h2)
          exact Finset.mem_erase.mpr ⟨h2'.1, Finset.mem_union_right _ h2'.2⟩
    | or e₁ e₂ ih₁ ih₂ =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · have h1' := Finset.mem_erase.mp (ih₁ h1)
          exact Finset.mem_erase.mpr ⟨h1'.1, Finset.mem_union_left _ h1'.2⟩
        · have h2' := Finset.mem_erase.mp (ih₂ h2)
          exact Finset.mem_erase.mpr ⟨h2'.1, Finset.mem_union_right _ h2'.2⟩
  size_substC v b c := by
    induction c with
    | const _ => exact le_refl 1
    | varLit w s =>
        dsimp only [CExpr.subst]; by_cases hwv : w = v <;> simp [hwv, CExpr.size]
    | not e ih => dsimp only [CExpr.subst, CExpr.size]; omega
    | and e₁ e₂ ih₁ ih₂ => dsimp only [CExpr.subst, CExpr.size]; omega
    | or e₁ e₂ ih₁ ih₂ => dsimp only [CExpr.subst, CExpr.size]; omega

/-- Evaluate a `C-UDL` rule list `(g_1, μ_1), ..., (g_s, μ_s)` with fallback `defOut` on `x`. -/
def cudlEvalRules {n : Nat} (C : CircuitClass n)
    (rules : List (C.Repr × (Fin n → Bool))) (defOut : Fin n → Bool) (x : Cube n) :
    Fin n → Bool :=
  match rules with
  | [] => defOut
  | (g, μ) :: rest => if C.eval x g then μ else cudlEvalRules C rest defOut x

/-- A `C`-Univariate/Universal Decision List (`C-UDL`, BHKS §6 / Beyersdorff–Hinde 2019) over
circuit class `C : CircuitClass n`. -/
structure CUDL {n : Nat} (C : CircuitClass n) where
  -- Ordered list of `(guard, universal_output)` rules.
  rules : List (C.Repr × (Fin n → Bool))
  -- Fallback universal output when no guard fires.
  defaultOut : Fin n → Bool

/-- Evaluate `L : CUDL C` on existential assignment `x : Cube n`. -/
def CUDL.eval {n : Nat} {C : CircuitClass n} (L : CUDL C) (x : Cube n) : Fin n → Bool :=
  cudlEvalRules C L.rules L.defaultOut x

/-- Representation size `1 + ∑_{(g, _) ∈ rules} (C.size g + 1)` of `L : CUDL C`. -/
def CUDL.size {n : Nat} {C : CircuitClass n} (L : CUDL C) : Nat :=
  L.rules.foldl (fun acc r => acc + C.size r.1 + 1) 1

/-- Combined play assignment pairing existential `x` with universal response `L.eval x`. -/
def CUDL.play {n : Nat} {C : CircuitClass n} (Φ : UnboundedQBF n) (L : CUDL C) (x : Cube n) :
    Cube n :=
  fun i => if Φ.quant i == .exist then x i else L.eval x i

/-- Validity and winning condition for `L : CUDL C` as a countermodel of `Φ : UnboundedQBF n`:
every guard mentions only existential variables, each universal variable's response is causal in
preceding existential variables, and the combined play falsifies `Φ.matrix`. -/
structure CUDL.CorrectFor {n : Nat} {C : CircuitClass n} (Φ : UnboundedQBF n) (L : CUDL C) :
    Prop where
  -- Every guard circuit mentions only existential variables of `Φ`.
  existGuards : ∀ r ∈ L.rules, ∀ i ∈ C.vars r.1, Φ.quant i = .exist
  -- Prefix causality: universal variable `u` depends only on existential variables `< u`.
  causal : ∀ u : Fin n, Φ.quant u = .univ → ∀ x y : Cube n,
    (∀ i : Fin n, i.val < u.val → Φ.quant i = .exist → x i = y i) → L.eval x u = L.eval y u
  -- Winning countermodel condition against every existential assignment `x`.
  wins : ∀ x : Cube n, Φ.matrix.eval (L.play Φ x) = false

/-- `L.rules.length + 1 ≤ L.size` for every `L : CUDL C`. -/
theorem CUDL.length_succ_le_size {n : Nat} {C : CircuitClass n} (L : CUDL C) :
    L.rules.length + 1 ≤ L.size := by
  have hgen : ∀ (rs : List (C.Repr × (Fin n → Bool))) (init : Nat),
      init + rs.length ≤ rs.foldl (fun acc r => acc + C.size r.1 + 1) init := by
    intro rs; induction rs with
    | nil => intro init; simp
    | cons r rest ih =>
        intro init; dsimp only [List.foldl_cons, List.length_cons]
        have hp := C.size_pos r.1
        exact le_trans (by omega) (ih (init + C.size r.1 + 1))
  simpa [CUDL.size, Nat.add_comm] using hgen L.rules 1

/-- Every correct `C-UDL` countermodel certifies `Φ.eval = false`. -/
theorem cudl_sound {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} {L : CUDL C}
    (hL : L.CorrectFor Φ) : Φ.eval = false := by
  have hrec : ∀ (rem t : Nat), t + rem = n → ∀ α : Cube n,
      (∀ u : Fin n, u.val < t → Φ.quant u = .univ → α u = L.eval α u) →
      Φ.evalAux t α = false := by
    intro rem; induction rem with
    | zero =>
        intro t ht α hinv
        have htn : t = n := by omega
        subst htn
        unfold UnboundedQBF.evalAux
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        have heq : α = L.play Φ α := by
          funext i; dsimp only [CUDL.play]
          cases hq : Φ.quant i with
          | exist => simp
          | univ => simp [hinv i i.isLt hq]
        rw [heq]; exact hL.wins α
    | succ r ih =>
        intro t ht α hinv
        have hlt : t < n := by omega
        unfold UnboundedQBF.evalAux
        simp only [hlt, ↓reduceDIte]
        cases hq : Φ.quant ⟨t, hlt⟩ with
        | exist =>
            simp only [Bool.or_eq_false_iff]
            have hstep : ∀ b : Bool, Φ.evalAux (t + 1) (updateFinAssign α ⟨t, hlt⟩ b) = false := by
              intro b
              refine ih (t + 1) (by omega) (updateFinAssign α ⟨t, hlt⟩ b) fun u hu hqu => ?_
              have hne : u ≠ ⟨t, hlt⟩ := fun h => by subst h; rw [hq] at hqu; cases hqu
              have hne_val : u.val ≠ t := fun h => hne (Fin.ext h)
              have hult : u.val < t := by omega
              have h1 : updateFinAssign α ⟨t, hlt⟩ b u = α u := by simp [updateFinAssign, hne]
              have h2 : L.eval (updateFinAssign α ⟨t, hlt⟩ b) u = L.eval α u :=
                hL.causal u hqu _ _ fun i hi _ => by
                  have hine : i ≠ ⟨t, hlt⟩ := fun h => by subst h; simp at hi; omega
                  simp [updateFinAssign, hine]
              rw [h1, h2]; exact hinv u hult hqu
            exact ⟨hstep false, hstep true⟩
        | univ =>
            simp only [Bool.and_eq_false_iff]
            let b := L.eval α ⟨t, hlt⟩
            have hb : Φ.evalAux (t + 1) (updateFinAssign α ⟨t, hlt⟩ b) = false := by
              refine ih (t + 1) (by omega) (updateFinAssign α ⟨t, hlt⟩ b) fun u hu hqu => ?_
              have hule : u.val ≤ t := by omega
              have hc : L.eval (updateFinAssign α ⟨t, hlt⟩ b) u = L.eval α u :=
                hL.causal u hqu _ _ fun i hi _ => by
                  have hine : i ≠ ⟨t, hlt⟩ := fun h => by subst h; simp at hi; omega
                  simp [updateFinAssign, hine]
              rw [hc]
              by_cases hut : u = ⟨t, hlt⟩
              · subst hut; simp [updateFinAssign, b]
              · have hne_val : u.val ≠ t := fun h => hut (Fin.ext h)
                have hult : u.val < t := by omega
                simp [updateFinAssign, hut, hinv u hult hqu]
            cases hb_val : b
            · rw [hb_val] at hb; exact Or.inl hb
            · rw [hb_val] at hb; exact Or.inr hb
  exact hrec n 0 (Nat.zero_add n) (fun _ => false) (fun _ hu => absurd hu (Nat.not_lt_zero _))

/-- Tree-like `Q-C-Frege` derivation tree (`Q-C-Frege^tree`, BHKS §6 Theorem 26) over circuit
representation class `C` for an unbounded-alternation prenex QBF `Φ : UnboundedQBF n`. -/
inductive TreeQCFrege {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) where
  -- Matrix clause axiom leaf representing `cl ∈ Φ.matrix`.
  | axiomClause (cl : Clause n) (f : C.Repr)
  -- Nullary propositional tautology leaf (`⊨ f`).
  | sem0 (f : C.Repr)
  -- Unary propositional semantic inference (`d₁.concl ⊨ f`).
  | sem1 (d₁ : TreeQCFrege C Φ) (f : C.Repr)
  -- Binary propositional semantic inference (`d₁.concl ∧ d₂.concl ⊨ f`).
  | sem2 (d₁ d₂ : TreeQCFrege C Φ) (f : C.Repr)
  -- Universal reduction `f ≡ d₁.concl[u / b]` on rightmost variable `u` of `d₁.concl`.
  | univRed (d₁ : TreeQCFrege C Φ) (u : Fin n) (b : Bool) (f : C.Repr)

/-- Root conclusion formula of a `TreeQCFrege` derivation tree. -/
def TreeQCFrege.concl {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    TreeQCFrege C Φ → C.Repr
  | .axiomClause _ f => f
  | .sem0 f => f
  | .sem1 _ f => f
  | .sem2 _ _ f => f
  | .univRed _ _ _ f => f

/-- Total proof size (sum of `C.size` across all tree nodes) of a `TreeQCFrege` derivation. -/
def TreeQCFrege.size {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    TreeQCFrege C Φ → Nat
  | .axiomClause _ f => C.size f
  | .sem0 f => C.size f
  | .sem1 d₁ f => C.size f + d₁.size
  | .sem2 d₁ d₂ f => C.size f + d₁.size + d₂.size
  | .univRed d₁ _ _ f => C.size f + d₁.size

/-- Number of universal-reduction nodes in a `TreeQCFrege` derivation tree. -/
def TreeQCFrege.numUnivRed {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    TreeQCFrege C Φ → Nat
  | .axiomClause _ _ => 0
  | .sem0 _ => 0
  | .sem1 d₁ _ => d₁.numUnivRed
  | .sem2 d₁ d₂ _ => d₁.numUnivRed + d₂.numUnivRed
  | .univRed d₁ _ _ _ => 1 + d₁.numUnivRed

/-- Rule-by-rule soundness conditions for a `TreeQCFrege C Φ` derivation tree. -/
def TreeQCFrege.Valid {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    TreeQCFrege C Φ → Prop
  | .axiomClause cl f =>
      cl ∈ Φ.matrix ∧ ∀ α : Cube n, C.eval α f = Clause.eval cl α
  | .sem0 f =>
      ∀ α : Cube n, C.eval α f = true
  | .sem1 d₁ f =>
      d₁.Valid ∧ ∀ α : Cube n, C.eval α d₁.concl = true → C.eval α f = true
  | .sem2 d₁ d₂ f =>
      d₁.Valid ∧ d₂.Valid ∧
      ∀ α : Cube n, C.eval α d₁.concl = true → C.eval α d₂.concl = true → C.eval α f = true
  | .univRed d₁ u b f =>
      d₁.Valid ∧ Φ.quant u = .univ ∧
      (∀ v ∈ C.vars d₁.concl, v.val ≤ u.val) ∧
      (∀ v ∈ C.vars f, v.val < u.val) ∧
      (∀ α : Cube n, C.eval α f = C.eval (updateFinAssign α u b) d₁.concl)

/-- A complete tree-like `Q-C-Frege` refutation of `Φ : UnboundedQBF n` deriving an identically
false root circuit (`⊥`). -/
structure TreeQCFregeRefutation {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) where
  -- Underlying derivation tree.
  tree : TreeQCFrege C Φ
  -- Every inference step in `tree` is valid.
  valid : tree.Valid
  -- Root conclusion evaluates to `false` under every Boolean assignment.
  refutes : ∀ α : Cube n, C.eval α tree.concl = false

/-- Total proof size of a `TreeQCFregeRefutation`. -/
def TreeQCFregeRefutation.size {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (π : TreeQCFregeRefutation C Φ) : Nat :=
  π.tree.size

private def mergeExistUniv {n : Nat} (Φ : UnboundedQBF n) (x γ : Cube n) : Cube n :=
  fun i => if Φ.quant i == .exist then x i else γ i

private def substUnivList {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (γ : Cube n) : List (Fin n) → C.Repr → C.Repr
  | [], c => c
  | i :: rest, c =>
      let c' := if Φ.quant i == .univ then C.substC i (γ i) c else c
      substUnivList C Φ γ rest c'

private theorem substUnivList_spec {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (γ : Cube n) (vs : List (Fin n)) (c : C.Repr) :
    C.size (substUnivList C Φ γ vs c) ≤ C.size c ∧
    (∀ j ∈ C.vars (substUnivList C Φ γ vs c),
      j ∈ C.vars c ∧ (j ∈ vs → Φ.quant j = .exist)) ∧
    (∀ α : Cube n,
      C.eval α (substUnivList C Φ γ vs c) =
        C.eval (fun i => if i ∈ vs ∧ Φ.quant i = .univ then γ i else α i) c) := by
  induction vs generalizing c with
  | nil =>
      refine ⟨le_refl _, fun j hj => ⟨hj, fun h => by cases h⟩, fun α => ?_⟩
      exact C.eval_congr fun i _ => by simp
  | cons i rest ih =>
      dsimp only [substUnivList]
      cases hq : Φ.quant i with
      | exist =>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          obtain ⟨hsz, hvars, hev⟩ := ih c
          refine ⟨hsz, fun j hj => ⟨(hvars j hj).1, fun hmem => ?_⟩, fun α => ?_⟩
          · rcases List.mem_cons.mp hmem with rfl | hr
            · exact hq
            · exact (hvars j hj).2 hr
          · rw [hev α]; exact C.eval_congr fun k _ => by
              by_cases hki : k = i
              · subst hki; simp [hq]
              · simp [hki]
      | univ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          let c₁ := C.substC i (γ i) c
          obtain ⟨hsz, hvars, hev⟩ := ih c₁
          refine ⟨le_trans hsz (C.size_substC i (γ i) c), fun j hj => ?_, fun α => ?_⟩
          · have h1 := C.vars_substC i (γ i) c (hvars j hj).1
            rcases Finset.mem_erase.mp h1 with ⟨hne, hmem_c⟩
            refine ⟨hmem_c, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact (hne rfl).elim
            · exact (hvars j hj).2 hr
          · rw [hev α]; dsimp only [c₁]; rw [C.eval_substC]
            exact C.eval_congr fun k _ => by
              dsimp only [updateFinAssign]
              by_cases hki : k = i
              · subst hki; simp [hq]
              · simp [hki]

private def substUnivAll {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (γ : Cube n) (c : C.Repr) : C.Repr :=
  substUnivList C Φ γ (List.finRange n) c

private theorem substUnivAll_spec {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (γ : Cube n) (c : C.Repr) :
    C.size (substUnivAll C Φ γ c) ≤ C.size c ∧
    (∀ j ∈ C.vars (substUnivAll C Φ γ c), j ∈ C.vars c ∧ Φ.quant j = .exist) ∧
    (∀ x : Cube n, C.eval x (substUnivAll C Φ γ c) = C.eval (mergeExistUniv Φ x γ) c) := by
  obtain ⟨hsz, hvars, hev⟩ := substUnivList_spec C Φ γ (List.finRange n) c
  refine ⟨hsz, fun j hj => ⟨(hvars j hj).1, (hvars j hj).2 (List.mem_finRange j)⟩, fun x => ?_⟩
  dsimp only [substUnivAll]; rw [hev x]; exact C.eval_congr fun i _ => by
    dsimp only [mergeExistUniv]; simp only [List.mem_finRange i, true_and]
    cases Φ.quant i <;> rfl

private inductive ResTree {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) where
  | hyp (f : C.Repr)
  | axiomClause (cl : Clause n) (f : C.Repr)
  | sem0 (f : C.Repr)
  | sem1 (d₁ : ResTree C Φ) (f : C.Repr)
  | sem2 (d₁ d₂ : ResTree C Φ) (f : C.Repr)
  | univRed (d₁ : ResTree C Φ) (u : Fin n) (b : Bool) (f : C.Repr)

private def ResTree.concl {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    ResTree C Φ → C.Repr
  | .hyp f | .axiomClause _ f | .sem0 f | .sem1 _ f | .sem2 _ _ f | .univRed _ _ _ f => f

private def ResTree.numUnivRed {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    ResTree C Φ → Nat
  | .hyp _ | .axiomClause _ _ | .sem0 _ => 0
  | .sem1 d₁ _ => d₁.numUnivRed
  | .sem2 d₁ d₂ _ => d₁.numUnivRed + d₂.numUnivRed
  | .univRed d₁ _ _ _ => 1 + d₁.numUnivRed

private def ResTree.maxSize {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    ResTree C Φ → Nat
  | .hyp f | .axiomClause _ f | .sem0 f => C.size f
  | .sem1 d₁ f | .univRed d₁ _ _ f => max (C.size f) d₁.maxSize
  | .sem2 d₁ d₂ f => max (C.size f) (max d₁.maxSize d₂.maxSize)

private def TreeQCFrege.toResTree {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    TreeQCFrege C Φ → ResTree C Φ
  | .axiomClause cl f => .axiomClause cl f
  | .sem0 f => .sem0 f
  | .sem1 d₁ f => .sem1 d₁.toResTree f
  | .sem2 d₁ d₂ f => .sem2 d₁.toResTree d₂.toResTree f
  | .univRed d₁ u b f => .univRed d₁.toResTree u b f

private def optMin : Option Nat → Option Nat → Option Nat
  | none, o => o
  | some a, none => some a
  | some a, some b => some (min a b)

private def ResTree.minUniv {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n} :
    ResTree C Φ → Option Nat
  | .hyp _ | .axiomClause _ _ | .sem0 _ => none
  | .sem1 d₁ _ => d₁.minUniv
  | .sem2 d₁ d₂ _ => optMin d₁.minUniv d₂.minUniv
  | .univRed d₁ u _ _ => optMin (some u.val) d₁.minUniv

private def ResTree.AllUnivGe {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (k : Nat) : ResTree C Φ → Prop
  | .hyp _ | .axiomClause _ _ | .sem0 _ => True
  | .sem1 d₁ _ => d₁.AllUnivGe k
  | .sem2 d₁ d₂ _ => d₁.AllUnivGe k ∧ d₂.AllUnivGe k
  | .univRed d₁ u _ _ => k ≤ u.val ∧ d₁.AllUnivGe k

private theorem allUnivGe_mono {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    {a b : Nat} {t : ResTree C Φ} (hab : a ≤ b) : t.AllUnivGe b → t.AllUnivGe a := by
  induction t with
  | hyp _ | axiomClause _ _ | sem0 _ => intro _; trivial
  | sem1 _ _ ih => exact ih
  | sem2 _ _ _ ih1 ih2 => rintro ⟨hA, hB⟩; exact ⟨ih1 hA, ih2 hB⟩
  | univRed _ _ _ _ ih => rintro ⟨hu, hs⟩; exact ⟨le_trans hab hu, ih hs⟩

private theorem allUnivGe_of_minUniv_none {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (k : Nat) {t : ResTree C Φ} (h : t.minUniv = none) : t.AllUnivGe k := by
  induction t with
  | hyp _ | axiomClause _ _ | sem0 _ => trivial
  | sem1 _ _ ih => exact ih h
  | sem2 d₁ d₂ _ ih1 ih2 =>
      dsimp only [ResTree.minUniv] at h
      cases h1 : d₁.minUniv <;> cases h2 : d₂.minUniv <;> simp [h1, h2, optMin] at h
      exact ⟨ih1 h1, ih2 h2⟩
  | univRed d₁ _ _ _ _ =>
      dsimp only [ResTree.minUniv] at h
      cases h1 : d₁.minUniv <;> simp [h1, optMin] at h

private theorem minUniv_spec {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (t : ResTree C Φ) :
    (t.minUniv = none → t.numUnivRed = 0) ∧
    (∀ m : Nat, t.minUniv = some m → t.AllUnivGe m) ∧
    (∀ k : Nat, t.AllUnivGe k → ∀ m : Nat, t.minUniv = some m → k ≤ m) := by
  induction t with
  | hyp _ | axiomClause _ _ | sem0 _ =>
      exact ⟨fun _ => rfl, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | sem1 _ _ ih => exact ih
  | sem2 d₁ d₂ _ ih₁ ih₂ =>
      refine ⟨fun h => ?_, fun m hm => ?_, fun k hk m hm => ?_⟩
      · dsimp only [ResTree.minUniv] at h
        cases h1 : d₁.minUniv <;> cases h2 : d₂.minUniv <;> simp [h1, h2, optMin] at h
        dsimp only [ResTree.numUnivRed]; rw [ih₁.1 h1, ih₂.1 h2]
      · dsimp only [ResTree.minUniv] at hm
        cases h1 : d₁.minUniv <;> cases h2 : d₂.minUniv <;> simp [h1, h2, optMin] at hm
        · subst hm; exact ⟨allUnivGe_of_minUniv_none _ h1, ih₂.2.1 _ h2⟩
        · subst hm; exact ⟨ih₁.2.1 _ h1, allUnivGe_of_minUniv_none _ h2⟩
        · subst hm
          exact ⟨allUnivGe_mono (Nat.min_le_left _ _) (ih₁.2.1 _ h1),
            allUnivGe_mono (Nat.min_le_right _ _) (ih₂.2.1 _ h2)⟩
      · dsimp only [ResTree.minUniv] at hm
        cases h1 : d₁.minUniv <;> cases h2 : d₂.minUniv <;> simp [h1, h2, optMin] at hm
        · subst hm; exact ih₂.2.2 k hk.2 _ h2
        · subst hm; exact ih₁.2.2 k hk.1 _ h1
        · subst hm; exact le_min (ih₁.2.2 k hk.1 _ h1) (ih₂.2.2 k hk.2 _ h2)
  | univRed d₁ u _ _ ih =>
      refine ⟨fun h => ?_, fun m hm => ?_, fun k hk m hm => ?_⟩
      · dsimp only [ResTree.minUniv] at h
        cases h1 : d₁.minUniv <;> simp [h1, optMin] at h
      · dsimp only [ResTree.minUniv] at hm
        cases h1 : d₁.minUniv <;> simp [h1, optMin] at hm
        · subst hm; exact ⟨le_refl _, allUnivGe_of_minUniv_none _ h1⟩
        · subst hm; exact ⟨Nat.min_le_left _ _, allUnivGe_mono (Nat.min_le_right _ _) (ih.2.1 _ h1)⟩
      · dsimp only [ResTree.minUniv] at hm
        cases h1 : d₁.minUniv <;> simp [h1, optMin] at hm
        · subst hm; exact hk.1
        · subst hm; exact le_min hk.1 (ih.2.2 k hk.2 _ h1)

private def ResTree.ResValid {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (uBound : Nat) (γ : Cube n) (G : C.Repr) : ResTree C Φ → Prop
  | .hyp f =>
      (∀ v ∈ C.vars f, v.val < uBound) ∧
      (∀ x : Cube n, C.eval x G = true → C.eval (mergeExistUniv Φ x γ) f = true)
  | .axiomClause cl f =>
      cl ∈ Φ.matrix ∧ ∀ α : Cube n, C.eval α f = Clause.eval cl α
  | .sem0 f =>
      ∀ α : Cube n, C.eval α f = true
  | .sem1 d₁ f =>
      d₁.ResValid uBound γ G ∧ ∀ α : Cube n, C.eval α d₁.concl = true → C.eval α f = true
  | .sem2 d₁ d₂ f =>
      d₁.ResValid uBound γ G ∧ d₂.ResValid uBound γ G ∧
      ∀ α : Cube n, C.eval α d₁.concl = true → C.eval α d₂.concl = true → C.eval α f = true
  | .univRed d₁ u b f =>
      d₁.ResValid uBound γ G ∧ Φ.quant u = .univ ∧
      (∀ v ∈ C.vars d₁.concl, v.val ≤ u.val) ∧
      (∀ v ∈ C.vars f, v.val < u.val) ∧
      (∀ α : Cube n, C.eval α f = C.eval (updateFinAssign α u b) d₁.concl)

private theorem resValid_weaken {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    {u₁ u₂ : Nat} {γ₁ γ₂ : Cube n} {G₁ G₂ : C.Repr} {t : ResTree C Φ}
    (hu : u₁ ≤ u₂)
    (hγ : ∀ w : Fin n, w.val < u₁ → Φ.quant w = .univ → γ₁ w = γ₂ w)
    (hG : ∀ x : Cube n, C.eval x G₂ = true → C.eval x G₁ = true)
    (ht : t.ResValid u₁ γ₁ G₁) :
    t.ResValid u₂ γ₂ G₂ := by
  induction t with
  | hyp f =>
      refine ⟨fun v hv => lt_of_lt_of_le (ht.1 v hv) hu, fun x hx => ?_⟩
      have h1 := ht.2 x (hG x hx)
      have h2 : C.eval (mergeExistUniv Φ x γ₁) f = C.eval (mergeExistUniv Φ x γ₂) f :=
        C.eval_congr fun i hi => by
          dsimp only [mergeExistUniv]
          cases hq : Φ.quant i with
          | exist => rfl
          | univ => simp [hγ i (ht.1 i hi) hq]
      exact h2 ▸ h1
  | axiomClause _ _ | sem0 _ => exact ht
  | sem1 _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | sem2 _ _ _ ih1 ih2 => exact ⟨ih1 ht.1, ih2 ht.2.1, ht.2.2⟩
  | univRed _ _ _ _ ih => exact ⟨ih ht.1, ht.2⟩

private theorem resValid_no_univ_falsifies {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    {uBound : Nat} {γ x : Cube n} {G : C.Repr} {t : ResTree C Φ}
    (h0 : t.numUnivRed = 0) (hv : t.ResValid uBound γ G)
    (hG : C.eval x G = true) (hfalse : C.eval (mergeExistUniv Φ x γ) t.concl = false) :
    Φ.matrix.eval (mergeExistUniv Φ x γ) = false := by
  induction t with
  | hyp f =>
      have ht := hv.2 x hG
      dsimp only [ResTree.concl] at hfalse; rw [ht] at hfalse; cases hfalse
  | axiomClause cl f =>
      dsimp only [ResTree.concl] at hfalse
      rw [hv.2] at hfalse
      dsimp only [CNF.eval]
      exact List.all_eq_false.mpr ⟨cl, hv.1, by simp [hfalse]⟩
  | sem0 f =>
      have ht := hv (mergeExistUniv Φ x γ)
      dsimp only [ResTree.concl] at hfalse; rw [ht] at hfalse; cases hfalse
  | sem1 d₁ f ih =>
      dsimp only [ResTree.numUnivRed] at h0
      refine ih h0 hv.1 ?_
      cases hd : C.eval (mergeExistUniv Φ x γ) d₁.concl
      · rfl
      · have hf := hv.2 _ hd; dsimp only [ResTree.concl] at hfalse; rw [hf] at hfalse; cases hfalse
  | sem2 d₁ d₂ f ih₁ ih₂ =>
      dsimp only [ResTree.numUnivRed] at h0
      cases hd1 : C.eval (mergeExistUniv Φ x γ) d₁.concl
      · exact ih₁ (by omega) hv.1 hd1
      · cases hd2 : C.eval (mergeExistUniv Φ x γ) d₂.concl
        · exact ih₂ (by omega) hv.2.1 hd2
        · have hf := hv.2.2 _ hd1 hd2
          dsimp only [ResTree.concl] at hfalse; rw [hf] at hfalse; cases hfalse
  | univRed _ _ _ _ => dsimp only [ResTree.numUnivRed] at h0; omega

private def extractInnermostAt {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (uMin : Nat) : ResTree C Φ →
      Option (ResTree C Φ × Fin n × Bool × C.Repr × ResTree C Φ)
  | .hyp _ | .axiomClause _ _ | .sem0 _ => none
  | .sem1 d₁ g =>
      match extractInnermostAt uMin d₁ with
      | none => none
      | some (sub, u, b, f, d₁') => some (sub, u, b, f, .sem1 d₁' g)
  | .sem2 d₁ d₂ g =>
      match extractInnermostAt uMin d₁ with
      | some (sub, u, b, f, d₁') => some (sub, u, b, f, .sem2 d₁' d₂ g)
      | none =>
          match extractInnermostAt uMin d₂ with
          | none => none
          | some (sub, u, b, f, d₂') => some (sub, u, b, f, .sem2 d₁ d₂' g)
  | .univRed d₁ u₀ b₀ f₀ =>
      match extractInnermostAt uMin d₁ with
      | some (sub, u, b, f, d₁') => some (sub, u, b, f, .univRed d₁' u₀ b₀ f₀)
      | none =>
          if u₀.val = uMin then some (d₁, u₀, b₀, f₀, .hyp f₀) else none

private theorem extractInnermostAt_none_no_eq {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (uMin : Nat) (t : ResTree C Φ) (hge : t.AllUnivGe uMin) (hnone : extractInnermostAt uMin t = none) :
    t.AllUnivGe (uMin + 1) := by
  induction t with
  | hyp _ | axiomClause _ _ | sem0 _ => trivial
  | sem1 d₁ _ ih =>
      dsimp only [extractInnermostAt] at hnone
      cases hx : extractInnermostAt uMin d₁ <;> simp [hx] at hnone
      exact ih hge hx
  | sem2 d₁ d₂ _ ih₁ ih₂ =>
      dsimp only [extractInnermostAt] at hnone
      cases hx1 : extractInnermostAt uMin d₁ <;> simp [hx1] at hnone
      cases hx2 : extractInnermostAt uMin d₂ <;> simp [hx2] at hnone
      exact ⟨ih₁ hge.1 hx1, ih₂ hge.2 hx2⟩
  | univRed d₁ u₀ _ _ ih =>
      dsimp only [extractInnermostAt] at hnone
      cases hx1 : extractInnermostAt uMin d₁ <;> simp [hx1] at hnone
      have h1 := hge.1
      exact ⟨by omega, ih hge.2 hx1⟩

private theorem extractInnermostAt_of_minUniv {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (uMin : Nat) (t : ResTree C Φ) (hm : t.minUniv = some uMin) :
    (extractInnermostAt uMin t).isSome = true := by
  by_contra hnot
  have hnone : extractInnermostAt uMin t = none := Option.not_isSome_iff_eq_none.mp hnot
  have hge := (minUniv_spec t).2.1 uMin hm
  have hgt := extractInnermostAt_none_no_eq uMin t hge hnone
  have hle := (minUniv_spec t).2.2 (uMin + 1) hgt uMin hm
  omega

private theorem extractInnermostAt_spec {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    {uMin : Nat} {t sub t' : ResTree C Φ} {u : Fin n} {b : Bool} {f : C.Repr}
    (hge : t.AllUnivGe uMin) (hex : extractInnermostAt uMin t = some (sub, u, b, f, t')) :
    u.val = uMin ∧ t'.concl = t.concl ∧
    sub.numUnivRed + t'.numUnivRed + 1 = t.numUnivRed ∧
    C.size f ≤ t.maxSize ∧ sub.maxSize ≤ t.maxSize ∧ t'.maxSize ≤ t.maxSize ∧
    sub.AllUnivGe (u.val + 1) ∧ t'.AllUnivGe u.val ∧
    (∀ {uBound : Nat} {γ : Cube n} {G : C.Repr},
      uBound ≤ uMin → t.ResValid uBound γ G →
      Φ.quant u = .univ ∧ (∀ v ∈ C.vars f, v.val < u.val) ∧
      sub.ResValid (u.val + 1) (updateFinAssign γ u b)
        (C.andC G (C.notC (substUnivAll C Φ γ f))) ∧
      (∀ x : Cube n, C.eval x (C.andC G (C.notC (substUnivAll C Φ γ f))) = true →
        C.eval (mergeExistUniv Φ x (updateFinAssign γ u b)) sub.concl = false) ∧
      t'.ResValid u.val γ (C.andC G (substUnivAll C Φ γ f))) := by
  induction t generalizing t' with
  | hyp _ | axiomClause _ _ | sem0 _ => cases hex
  | sem1 d₁ g ih =>
      dsimp only [extractInnermostAt] at hex
      cases hx : extractInnermostAt uMin d₁ with
      | none => rw [hx] at hex; cases hex
      | some tup =>
          rcases tup with ⟨s, u', b', f', d₁'⟩
          rw [hx] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hu, hcon, hnum, hfsz, hssz, htsz, hsge, htge, hval⟩ := ih hge hx
          refine ⟨hu, rfl, by dsimp only [ResTree.numUnivRed]; omega,
            le_trans hfsz (le_max_right _ _), le_trans hssz (le_max_right _ _),
            max_le (le_max_left _ _) (le_trans htsz (le_max_right _ _)), hsge, htge,
            fun huB hv => ?_⟩
          obtain ⟨hqu, hfvars, hsubV, hsubF, htV⟩ := hval huB hv.1
          exact ⟨hqu, hfvars, hsubV, hsubF, htV, fun α hα => hv.2 α (hcon ▸ hα)⟩
  | sem2 d₁ d₂ g ih₁ ih₂ =>
      dsimp only [extractInnermostAt] at hex
      cases hx1 : extractInnermostAt uMin d₁ with
      | some tup =>
          rcases tup with ⟨s, u', b', f', d₁'⟩
          rw [hx1] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨h1, h2, h3, h4, h5⟩; subst h1 h2 h3 h4 h5
          obtain ⟨hu, hcon, hnum, hfsz, hssz, htsz, hsge, htge, hval⟩ := ih₁ hge.1 hx1
          have hr1 : d₁.maxSize ≤ (ResTree.sem2 d₁ d₂ g).maxSize :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hr2 : d₂.maxSize ≤ (ResTree.sem2 d₁ d₂ g).maxSize :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          refine ⟨hu, rfl, by dsimp only [ResTree.numUnivRed]; omega,
            le_trans hfsz hr1, le_trans hssz hr1,
            max_le (le_max_left _ _) (max_le (le_trans htsz hr1) hr2),
            hsge, ⟨htge, hu ▸ hge.2⟩, fun {uBound γ G} huB hv => ?_⟩
          obtain ⟨hqu, hfvars, hsubV, hsubF, htV⟩ := hval huB hv.1
          have hd2V : d₂.ResValid u'.val γ (C.andC G (substUnivAll C Φ γ f')) :=
            resValid_weaken (hu ▸ huB) (fun _ _ _ => rfl)
              (fun x hx => by rw [C.eval_andC] at hx; exact (Bool.and_eq_true _ _).mp hx |>.1) hv.2.1
          exact ⟨hqu, hfvars, hsubV, hsubF, htV, hd2V, fun α h1 h2 => hv.2.2 α (hcon ▸ h1) h2⟩
      | none =>
          rw [hx1] at hex
          cases hx2 : extractInnermostAt uMin d₂ with
          | none => rw [hx2] at hex; cases hex
          | some tup =>
              rcases tup with ⟨s, u', b', f', d₂'⟩
              rw [hx2] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨h1, h2, h3, h4, h5⟩; subst h1 h2 h3 h4 h5
              obtain ⟨hu, hcon, hnum, hfsz, hssz, htsz, hsge, htge, hval⟩ := ih₂ hge.2 hx2
              have hr1 : d₁.maxSize ≤ (ResTree.sem2 d₁ d₂ g).maxSize :=
                le_trans (le_max_left _ _) (le_max_right _ _)
              have hr2 : d₂.maxSize ≤ (ResTree.sem2 d₁ d₂ g).maxSize :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              refine ⟨hu, rfl, by dsimp only [ResTree.numUnivRed]; omega,
                le_trans hfsz hr2, le_trans hssz hr2,
                max_le (le_max_left _ _) (max_le hr1 (le_trans htsz hr2)),
                hsge, ⟨hu ▸ hge.1, htge⟩, fun {uBound γ G} huB hv => ?_⟩
              obtain ⟨hqu, hfvars, hsubV, hsubF, htV⟩ := hval huB hv.2.1
              have hd1V : d₁.ResValid u'.val γ (C.andC G (substUnivAll C Φ γ f')) :=
                resValid_weaken (hu ▸ huB) (fun _ _ _ => rfl)
                  (fun x hx => by rw [C.eval_andC] at hx; exact (Bool.and_eq_true _ _).mp hx |>.1) hv.1
              exact ⟨hqu, hfvars, hsubV, hsubF, hd1V, htV, fun α h1 h2 => hv.2.2 α h1 (hcon ▸ h2)⟩
  | univRed d₁ u₀ b₀ f₀ ih =>
      dsimp only [extractInnermostAt] at hex
      cases hx1 : extractInnermostAt uMin d₁ with
      | some tup =>
          rcases tup with ⟨s, u', b', f', d₁'⟩
          rw [hx1] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨h1, h2, h3, h4, h5⟩; subst h1 h2 h3 h4 h5
          obtain ⟨hu, hcon, hnum, hfsz, hssz, htsz, hsge, htge, hval⟩ := ih hge.2 hx1
          refine ⟨hu, rfl, by dsimp only [ResTree.numUnivRed]; omega,
            le_trans hfsz (le_max_right _ _), le_trans hssz (le_max_right _ _),
            max_le (le_max_left _ _) (le_trans htsz (le_max_right _ _)),
            hsge, ⟨hu ▸ hge.1, htge⟩, fun huB hv => ?_⟩
          obtain ⟨hqu, hfvars, hsubV, hsubF, htV⟩ := hval huB hv.1
          exact ⟨hqu, hfvars, hsubV, hsubF, htV, hv.2.1,
            by rw [hcon]; exact hv.2.2.1, hv.2.2.2.1, fun α => by rw [hcon]; exact hv.2.2.2.2 α⟩
      | none =>
          rw [hx1] at hex
          by_cases heq : u₀.val = uMin
          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨h1, h2, h3, h4, h5⟩; subst h1 h2 h3 h4 h5
            have hd1_gt := extractInnermostAt_none_no_eq uMin d₁ hge.2 hx1
            refine ⟨heq, rfl, by dsimp only [ResTree.numUnivRed]; omega,
              le_max_left _ _, le_max_right _ _, le_max_left _ _,
              heq ▸ hd1_gt, trivial, fun {uBound γ G} huB hv => ?_⟩
            obtain ⟨hd1V, hqu, _, hfvars, hfev⟩ := hv
            have hsubV : d₁.ResValid (u₀.val + 1) (updateFinAssign γ u₀ b₀)
                (C.andC G (C.notC (substUnivAll C Φ γ f₀))) :=
              resValid_weaken (by omega)
                (fun w hw _ => by
                  have hne : w ≠ u₀ := fun h => by subst h; omega
                  simp [updateFinAssign, hne])
                (fun x hx => by rw [C.eval_andC] at hx; exact (Bool.and_eq_true _ _).mp hx |>.1) hd1V
            have hsubF : ∀ x : Cube n,
                C.eval x (C.andC G (C.notC (substUnivAll C Φ γ f₀))) = true →
                C.eval (mergeExistUniv Φ x (updateFinAssign γ u₀ b₀)) d₁.concl = false := by
              intro x hx
              rw [C.eval_andC] at hx
              have hnot := (Bool.and_eq_true _ _).mp hx |>.2
              rw [C.eval_notC, (substUnivAll_spec C Φ γ f₀).2.2 x] at hnot
              have hff : C.eval (mergeExistUniv Φ x γ) f₀ = false := by
                cases h : C.eval (mergeExistUniv Φ x γ) f₀ <;> simp [h] at hnot ⊢
              rw [hfev] at hff
              have hsame : C.eval (updateFinAssign (mergeExistUniv Φ x γ) u₀ b₀) d₁.concl =
                  C.eval (mergeExistUniv Φ x (updateFinAssign γ u₀ b₀)) d₁.concl :=
                C.eval_congr fun i _ => by
                  dsimp only [updateFinAssign, mergeExistUniv]
                  by_cases hiu : i = u₀
                  · subst hiu; simp [hqu]
                  · simp [hiu]
              exact hsame ▸ hff
            have htV : (ResTree.hyp f₀).ResValid u₀.val γ (C.andC G (substUnivAll C Φ γ f₀)) :=
              ⟨hfvars, fun x hx => by
                rw [C.eval_andC] at hx
                have hf1 := (Bool.and_eq_true _ _).mp hx |>.2
                rwa [(substUnivAll_spec C Φ γ f₀).2.2 x] at hf1⟩
            exact ⟨hqu, hfvars, hsubV, hsubF, htV⟩
          · simp [heq] at hex

private def emitResRules {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) :
    Nat → Cube n → C.Repr → ResTree C Φ → List (C.Repr × Cube n)
  | 0, γ, G, _ => [(G, γ)]
  | fuel + 1, γ, G, t =>
      match t.minUniv with
      | none => [(G, γ)]
      | some uMin =>
          match extractInnermostAt uMin t with
          | none => [(G, γ)]
          | some (sub, u, b, f, t') =>
              let fγ := substUnivAll C Φ γ f
              emitResRules C Φ fuel (updateFinAssign γ u b) (C.andC G (C.notC fγ)) sub ++
              emitResRules C Φ fuel γ (C.andC G fγ) t'

private theorem cudlEvalRules_append_of_fire {n : Nat} (C : CircuitClass n)
    (rs₁ rs₂ : List (C.Repr × Cube n)) (defOut x : Cube n) :
    ((∃ r ∈ rs₁, C.eval x r.1 = true) →
      cudlEvalRules C (rs₁ ++ rs₂) defOut x = cudlEvalRules C rs₁ defOut x) ∧
    ((∀ r ∈ rs₁, C.eval x r.1 = false) →
      cudlEvalRules C (rs₁ ++ rs₂) defOut x = cudlEvalRules C rs₂ defOut x) := by
  induction rs₁ with
  | nil =>
      exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun _ => rfl⟩
  | cons r rest ih =>
      rcases r with ⟨g, μ⟩
      dsimp only [List.cons_append, cudlEvalRules]
      cases hg : C.eval x g
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ⟨r', hr', hev⟩ => ih.1 ⟨r', (List.mem_cons.mp hr').resolve_left
            (fun h => by subst h; rw [hg] at hev; cases hev), hev⟩,
          fun hall => ih.2 (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))⟩
      · simp only [↓reduceIte]
        exact ⟨fun _ => trivial, fun hall => by
          have := hall (g, μ) List.mem_cons_self; rw [hg] at this; cases this⟩

private theorem emitResRules_spec {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (defOut : Cube n) (M : Nat) :
    ∀ (fuel uBound : Nat) (γ : Cube n) (G : C.Repr) (t : ResTree C Φ),
      t.numUnivRed ≤ fuel →
      t.maxSize ≤ M →
      t.AllUnivGe uBound →
      t.ResValid uBound γ G →
      (∀ x : Cube n, C.eval x G = true → C.eval (mergeExistUniv Φ x γ) t.concl = false) →
      (∀ i ∈ C.vars G, Φ.quant i = .exist) →
      let rs := emitResRules C Φ fuel γ G t
      rs.length = t.numUnivRed + 1 ∧
      (∀ r ∈ rs, (∀ i ∈ C.vars r.1, Φ.quant i = .exist) ∧
        C.size r.1 ≤ C.size G + t.numUnivRed * (M + 2) ∧
        (∀ w : Fin n, w.val < uBound → r.2 w = γ w) ∧
        (∀ x : Cube n, C.eval x r.1 = true → C.eval x G = true)) ∧
      (∀ x : Cube n, C.eval x G = true →
        (∃ r ∈ rs, C.eval x r.1 = true) ∧
        Φ.matrix.eval (mergeExistUniv Φ x (cudlEvalRules C rs defOut x)) = false) ∧
      (∀ (w : Fin n), Φ.quant w = .univ → ∀ (x y : Cube n),
        C.eval x G = true → C.eval y G = true →
        (∀ i : Fin n, i.val < w.val → Φ.quant i = .exist → x i = y i) →
        cudlEvalRules C rs defOut x w = cudlEvalRules C rs defOut y w) := by
  intro fuel; induction fuel with
  | zero =>
      intro uBound γ G t hfuel _ _ hv hfals hGex
      have h0 : t.numUnivRed = 0 := by omega
      dsimp only [emitResRules]
      refine ⟨by simp [h0], fun r hr => ?_, fun x hx => ?_, fun _ _ x y hx hy _ => ?_⟩
      · rcases List.mem_singleton.mp hr with rfl
        exact ⟨hGex, by dsimp only; omega, fun _ _ => rfl, fun _ h => h⟩
      · refine ⟨⟨(G, γ), List.mem_singleton_self _, hx⟩, ?_⟩
        dsimp only [cudlEvalRules]; rw [hx]; simp only [↓reduceIte]
        exact resValid_no_univ_falsifies h0 hv hx (hfals x hx)
      · dsimp only [cudlEvalRules]; rw [hx, hy]
  | succ fuel ih =>
      intro uBound γ G t hfuel hM hge hv hfals hGex
      dsimp only
      unfold emitResRules
      cases hm : t.minUniv with
      | none =>
          have h0 : t.numUnivRed = 0 := (minUniv_spec t).1 hm
          dsimp only
          refine ⟨by simp [h0], fun r hr => ?_, fun x hx => ?_, fun _ _ x y hx hy _ => ?_⟩
          · rcases List.mem_singleton.mp hr with rfl
            exact ⟨hGex, by dsimp only; omega, fun _ _ => rfl, fun _ h => h⟩
          · refine ⟨⟨(G, γ), List.mem_singleton_self _, hx⟩, ?_⟩
            dsimp only [cudlEvalRules]; rw [hx]; simp only [↓reduceIte]
            exact resValid_no_univ_falsifies h0 hv hx (hfals x hx)
          · dsimp only [cudlEvalRules]; rw [hx, hy]
      | some uMin =>
          dsimp only
          have his := extractInnermostAt_of_minUniv uMin t hm
          cases hex : extractInnermostAt uMin t with
          | none => rw [hex] at his; cases his
          | some tup =>
              rcases tup with ⟨sub, u, b, f, t'⟩
              dsimp only
              have huB_le : uBound ≤ uMin := (minUniv_spec t).2.2 uBound hge uMin hm
              obtain ⟨hu_eq, hcon, hnum, hfsz, hssz, htsz, hsge, htge, hval⟩ :=
                extractInnermostAt_spec ((minUniv_spec t).2.1 uMin hm) hex
              obtain ⟨hqu, hfvars, hsubV, hsubF, htV⟩ := hval huB_le hv
              let fγ := substUnivAll C Φ γ f
              let G₁ := C.andC G (C.notC fγ)
              let G₂ := C.andC G fγ
              let γ₁ := updateFinAssign γ u b
              have hfγ_sp := substUnivAll_spec C Φ γ f
              have hfγ_sz : C.size fγ ≤ M := le_trans hfγ_sp.1 (le_trans hfsz hM)
              have hG1_sz : C.size G₁ ≤ C.size G + M + 2 := by
                dsimp only [G₁]
                have h1 := C.size_andC G (C.notC fγ)
                have h2 := C.size_notC fγ; omega
              have hG2_sz : C.size G₂ ≤ C.size G + M + 1 := by
                dsimp only [G₂]
                have h1 := C.size_andC G fγ; omega
              have hG1_ex : ∀ i ∈ C.vars G₁, Φ.quant i = .exist := fun i hi => by
                rcases Finset.mem_union.mp (C.vars_andC _ _ hi) with hA | hB
                · exact hGex i hA
                · exact (hfγ_sp.2.1 i (C.vars_notC _ hB)).2
              have hG2_ex : ∀ i ∈ C.vars G₂, Φ.quant i = .exist := fun i hi => by
                rcases Finset.mem_union.mp (C.vars_andC _ _ hi) with hA | hB
                · exact hGex i hA
                · exact (hfγ_sp.2.1 i hB).2
              have htF : ∀ x : Cube n, C.eval x G₂ = true →
                  C.eval (mergeExistUniv Φ x γ) t'.concl = false := fun x hx => by
                rw [hcon]; apply hfals x
                dsimp only [G₂] at hx; rw [C.eval_andC] at hx
                exact (Bool.and_eq_true _ _).mp hx |>.1
              have hih1 := ih (u.val + 1) γ₁ G₁ sub (by omega) (le_trans hssz hM)
                hsge hsubV hsubF hG1_ex
              have hih2 := ih u.val γ G₂ t' (by omega) (le_trans htsz hM)
                htge htV htF hG2_ex
              let rs₁ := emitResRules C Φ fuel γ₁ G₁ sub
              let rs₂ := emitResRules C Φ fuel γ G₂ t'
              refine ⟨by rw [List.length_append, hih1.1, hih2.1]; omega,
                fun r hr => ?_, fun x hx => ?_, fun w hqw x y hx hy hxy => ?_⟩
              · rcases List.mem_append.mp hr with hr1 | hr2
                · obtain ⟨hex1, hsz1, hw1, himp1⟩ := hih1.2.1 r hr1
                  refine ⟨hex1, ?_, fun w hw => ?_, fun x hx1 => ?_⟩
                  · calc C.size r.1 ≤ C.size G₁ + sub.numUnivRed * (M + 2) := hsz1
                      _ ≤ C.size G + (1 + sub.numUnivRed) * (M + 2) := by nlinarith
                      _ ≤ C.size G + t.numUnivRed * (M + 2) :=
                          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
                  · have hw_lt : w.val < u.val := lt_of_lt_of_le hw (hu_eq.symm ▸ huB_le)
                    have hne : w ≠ u := fun h => by subst h; omega
                    rw [hw1 w (by omega)]; simp [γ₁, updateFinAssign, hne]
                  · have h := himp1 x hx1; dsimp only [G₁] at h; rw [C.eval_andC] at h
                    exact (Bool.and_eq_true _ _).mp h |>.1
                · obtain ⟨hex2, hsz2, hw2, himp2⟩ := hih2.2.1 r hr2
                  refine ⟨hex2, ?_, fun w hw => hw2 w (lt_of_lt_of_le hw (hu_eq.symm ▸ huB_le)),
                    fun x hx2 => ?_⟩
                  · calc C.size r.1 ≤ C.size G₂ + t'.numUnivRed * (M + 2) := hsz2
                      _ ≤ C.size G + (1 + t'.numUnivRed) * (M + 2) := by nlinarith
                      _ ≤ C.size G + t.numUnivRed * (M + 2) :=
                          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
                  · have h := himp2 x hx2; dsimp only [G₂] at h; rw [C.eval_andC] at h
                    exact (Bool.and_eq_true _ _).mp h |>.1
              · cases hf_ev : C.eval x fγ
                · have hx1 : C.eval x G₁ = true := by
                    dsimp only [G₁]; rw [C.eval_andC, C.eval_notC, hx, hf_ev]; rfl
                  obtain ⟨hfire1, hwin1⟩ := hih1.2.2.1 x hx1
                  refine ⟨let ⟨r, hr, he⟩ := hfire1; ⟨r, List.mem_append_left _ hr, he⟩, ?_⟩
                  rw [(cudlEvalRules_append_of_fire C rs₁ rs₂ defOut x).1 hfire1]
                  exact hwin1
                · have hx2 : C.eval x G₂ = true := by
                    dsimp only [G₂]; rw [C.eval_andC, hx, hf_ev]; rfl
                  have hnofire1 : ∀ r ∈ rs₁, C.eval x r.1 = false := fun r hr => by
                    cases he : C.eval x r.1
                    · rfl
                    · have h := (hih1.2.1 r hr).2.2.2 x he
                      dsimp only [G₁] at h; rw [C.eval_andC, C.eval_notC, hf_ev] at h; simp at h
                  obtain ⟨hfire2, hwin2⟩ := hih2.2.2.1 x hx2
                  refine ⟨let ⟨r, hr, he⟩ := hfire2; ⟨r, List.mem_append_right _ hr, he⟩, ?_⟩
                  rw [(cudlEvalRules_append_of_fire C rs₁ rs₂ defOut x).2 hnofire1]
                  exact hwin2
              · have hall_out : ∀ {z : Cube n}, C.eval z G = true →
                    (C.eval z fγ = false →
                      cudlEvalRules C (rs₁ ++ rs₂) defOut z = cudlEvalRules C rs₁ defOut z ∧
                      ∃ r ∈ rs₁, C.eval z r.1 = true ∧ cudlEvalRules C rs₁ defOut z = r.2) ∧
                    (C.eval z fγ = true →
                      cudlEvalRules C (rs₁ ++ rs₂) defOut z = cudlEvalRules C rs₂ defOut z ∧
                      ∃ r ∈ rs₂, C.eval z r.1 = true ∧ cudlEvalRules C rs₂ defOut z = r.2) := by
                  intro z hz
                  have hfirst : ∀ (rs : List (C.Repr × Cube n)),
                      (∃ r ∈ rs, C.eval z r.1 = true) →
                      ∃ r ∈ rs, C.eval z r.1 = true ∧ cudlEvalRules C rs defOut z = r.2 := by
                    intro rs; induction rs with
                    | nil => rintro ⟨_, h, _⟩; cases h
                    | cons r0 rest ihr =>
                        intro hexr; dsimp only [cudlEvalRules]
                        cases hc0 : C.eval z r0.1
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          rcases hexr with ⟨r', hr', hev⟩
                          have hmem : r' ∈ rest := (List.mem_cons.mp hr').resolve_left
                            (fun h => by subst h; rw [hc0] at hev; cases hev)
                          obtain ⟨r'', hr'', he'', hout⟩ := ihr ⟨r', hmem, hev⟩
                          exact ⟨r'', List.mem_cons_of_mem _ hr'', he'', hout⟩
                        · simp only [↓reduceIte]
                          exact ⟨r0, List.mem_cons_self, hc0, rfl⟩
                  refine ⟨fun hfz => ?_, fun hfz => ?_⟩
                  · have hz1 : C.eval z G₁ = true := by
                      dsimp only [G₁]; rw [C.eval_andC, C.eval_notC, hz, hfz]; rfl
                    have hf1 := (hih1.2.2.1 z hz1).1
                    exact ⟨(cudlEvalRules_append_of_fire C rs₁ rs₂ defOut z).1 hf1, hfirst rs₁ hf1⟩
                  · have hz2 : C.eval z G₂ = true := by
                      dsimp only [G₂]; rw [C.eval_andC, hz, hfz]; rfl
                    have hnf1 : ∀ r ∈ rs₁, C.eval z r.1 = false := fun r hr => by
                      cases he : C.eval z r.1
                      · rfl
                      · have h := (hih1.2.1 r hr).2.2.2 z he
                        dsimp only [G₁] at h; rw [C.eval_andC, C.eval_notC, hfz] at h; simp at h
                    have hf2 := (hih2.2.2.1 z hz2).1
                    exact ⟨(cudlEvalRules_append_of_fire C rs₁ rs₂ defOut z).2 hnf1, hfirst rs₂ hf2⟩
                by_cases hwu : w.val < u.val
                · have hval_z : ∀ {z : Cube n}, C.eval z G = true →
                      cudlEvalRules C (rs₁ ++ rs₂) defOut z w = γ w := fun {z} hz => by
                    have hne : w ≠ u := fun h => by subst h; omega
                    cases hfz : C.eval z fγ
                    · obtain ⟨heq1, r, hr, _, hout⟩ := (hall_out hz).1 hfz
                      rw [heq1, hout, (hih1.2.1 r hr).2.2.1 w (by omega)]
                      simp [γ₁, updateFinAssign, hne]
                    · obtain ⟨heq2, r, hr, _, hout⟩ := (hall_out hz).2 hfz
                      rw [heq2, hout, (hih2.2.1 r hr).2.2.1 w hwu]
                  rw [hval_z hx, hval_z hy]
                · have hfγ_eq : C.eval x fγ = C.eval y fγ :=
                    C.eval_congr fun i hi => by
                      obtain ⟨hic, hiex⟩ := hfγ_sp.2.1 i hi
                      exact hxy i (lt_of_lt_of_le (hfvars i hic) (by omega)) hiex
                  cases hfx : C.eval x fγ
                  · have hfy : C.eval y fγ = false := hfγ_eq.symm.trans hfx
                    have hx1 : C.eval x G₁ = true := by
                      dsimp only [G₁]; rw [C.eval_andC, C.eval_notC, hx, hfx]; rfl
                    have hy1 : C.eval y G₁ = true := by
                      dsimp only [G₁]; rw [C.eval_andC, C.eval_notC, hy, hfy]; rfl
                    rw [((hall_out hx).1 hfx).1, ((hall_out hy).1 hfy).1]
                    exact hih1.2.2.2 w hqw x y hx1 hy1 hxy
                  · have hfy : C.eval y fγ = true := hfγ_eq.symm.trans hfx
                    have hx2 : C.eval x G₂ = true := by
                      dsimp only [G₂]; rw [C.eval_andC, hx, hfx]; rfl
                    have hy2 : C.eval y G₂ = true := by
                      dsimp only [G₂]; rw [C.eval_andC, hy, hfy]; rfl
                    rw [((hall_out hx).2 hfx).1, ((hall_out hy).2 hfy).1]
                    exact hih2.2.2.2 w hqw x y hx2 hy2 hxy

private theorem toResTree_props {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (d : TreeQCFrege C Φ) :
    d.toResTree.concl = d.concl ∧
    d.toResTree.numUnivRed = d.numUnivRed ∧
    d.toResTree.numUnivRed ≤ d.size ∧
    d.toResTree.maxSize ≤ d.size ∧
    d.toResTree.AllUnivGe 0 ∧
    ∀ (γ : Cube n) (G : C.Repr), d.Valid → d.toResTree.ResValid 0 γ G := by
  induction d with
  | axiomClause cl f =>
      exact ⟨rfl, rfl, Nat.zero_le _, le_refl _, trivial, fun _ _ hv => hv⟩
  | sem0 f =>
      exact ⟨rfl, rfl, Nat.zero_le _, le_refl _, trivial, fun _ _ hv => hv⟩
  | sem1 d₁ f ih =>
      rcases ih with ⟨hc, hn, hn_le, hm_le, hge, hV⟩
      dsimp only [TreeQCFrege.toResTree, ResTree.concl, ResTree.numUnivRed,
        ResTree.maxSize, ResTree.AllUnivGe, TreeQCFrege.concl,
        TreeQCFrege.numUnivRed, TreeQCFrege.size]
      refine ⟨rfl, hn, by omega, max_le (by omega) (le_trans hm_le (by omega)),
        hge, fun γ G hv => ⟨hV γ G hv.1, fun α hα => hv.2 α (hc ▸ hα)⟩⟩
  | sem2 d₁ d₂ f ih₁ ih₂ =>
      rcases ih₁ with ⟨hc1, hn1, hn1_le, hm1_le, hge1, hV1⟩
      rcases ih₂ with ⟨hc2, hn2, hn2_le, hm2_le, hge2, hV2⟩
      dsimp only [TreeQCFrege.toResTree, ResTree.concl, ResTree.numUnivRed,
        ResTree.maxSize, ResTree.AllUnivGe, TreeQCFrege.concl,
        TreeQCFrege.numUnivRed, TreeQCFrege.size]
      refine ⟨rfl, by rw [hn1, hn2], by omega,
        max_le (by omega) (max_le (le_trans hm1_le (by omega)) (le_trans hm2_le (by omega))),
        ⟨hge1, hge2⟩, fun γ G hv => ⟨hV1 γ G hv.1, hV2 γ G hv.2.1,
          fun α h1 h2 => hv.2.2 α (hc1 ▸ h1) (hc2 ▸ h2)⟩⟩
  | univRed d₁ u b f ih =>
      rcases ih with ⟨hc, hn, hn_le, hm_le, hge, hV⟩
      dsimp only [TreeQCFrege.toResTree, ResTree.concl, ResTree.numUnivRed,
        ResTree.maxSize, ResTree.AllUnivGe, TreeQCFrege.concl,
        TreeQCFrege.numUnivRed, TreeQCFrege.size]
      have hp := C.size_pos f
      refine ⟨rfl, by rw [hn], by omega,
        max_le (by omega) (le_trans hm_le (by omega)),
        ⟨Nat.zero_le _, hge⟩, fun γ G hv => ⟨hV γ G hv.1, hv.2.1, by rw [hc]; exact hv.2.2⟩⟩

/-- **BHKS Theorem 26 (Forward Extraction `treeQCFrege_to_cudl`):**
Every tree-like `Q-C-Frege` refutation `π` of an arbitrary-alternation `Φ : UnboundedQBF n`
extracts a valid winning `C-UDL` countermodel `L : CUDL C` with `L.rules.length ≤ π.size + 1`
and total size `L.size ≤ (π.size + 2) ^ 3`. -/
theorem treeQCFrege_to_cudl {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (π : TreeQCFregeRefutation C Φ) :
    ∃ L : CUDL C, L.CorrectFor Φ ∧ L.size ≤ (π.size + 2) ^ 3 := by
  let t0 := π.tree.toResTree
  let def0 : Cube n := fun _ => false
  let G0 := C.constC true
  have hp := toResTree_props π.tree
  -- Wait: unpack `hp` cleanly without `.2.2.2.1.1` typos:
  rcases hp with ⟨hcon, hnum_eq, hnum_le, hmax_le, hge0, hresV⟩
  let rs := emitResRules C Φ t0.numUnivRed def0 G0 t0
  have hsp := emitResRules_spec C Φ def0 π.size t0.numUnivRed 0 def0 G0 t0
    (le_refl _) hmax_le hge0 (hresV def0 G0 π.valid)
    (fun x _ => by rw [hcon]; exact π.refutes _)
    (fun i hi => by rw [C.vars_constC] at hi; exact (Finset.notMem_empty i hi).elim)
  let L : CUDL C := { rules := rs, defaultOut := def0 }
  have hG0_true : ∀ x : Cube n, C.eval x G0 = true := fun x => C.eval_constC x true
  have hcorr : L.CorrectFor Φ :=
    { existGuards := fun r hr i hi => (hsp.2.1 r hr).1 i hi
      causal := fun u hqu x y hxy => hsp.2.2.2 u hqu x y (hG0_true x) (hG0_true y) hxy
      wins := fun x => (hsp.2.2.1 x (hG0_true x)).2 }
  have hfold : ∀ (xs : List (C.Repr × Cube n)) (B init : Nat),
      (∀ r ∈ xs, C.size r.1 ≤ B) →
      xs.foldl (fun acc r => acc + C.size r.1 + 1) init ≤ init + xs.length * (B + 1) := by
    intro xs B; induction xs with
    | nil => intro init _; simp
    | cons r rest ih =>
        intro init hbd; dsimp only [List.foldl_cons, List.length_cons]
        have hr0 := hbd r List.mem_cons_self
        have hrest := ih (init + C.size r.1 + 1) (fun r' hr' => hbd r' (List.mem_cons_of_mem _ hr'))
        nlinarith
  let B := 1 + t0.numUnivRed * (π.size + 2)
  have hsz : L.size ≤ 1 + (t0.numUnivRed + 1) * (B + 1) := by
    dsimp only [L, CUDL.size]
    have h1 := hfold rs B 1 fun r hr => by
      have hs := (hsp.2.1 r hr).2.1
      rw [C.size_constC] at hs; exact hs
    rw [hsp.1] at h1; exact h1
  refine ⟨L, hcorr, le_trans hsz ?_⟩
  let S := π.tree.size
  change 1 + (t0.numUnivRed + 1) * (1 + t0.numUnivRed * (S + 2) + 1) ≤ (S + 2) ^ 3
  have h1 : t0.numUnivRed ≤ S := hnum_le
  have h2 : (t0.numUnivRed + 1) * (1 + t0.numUnivRed * (S + 2) + 1) ≤
      (S + 1) * (S * (S + 2) + 2) :=
    Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right (S + 2) h1; omega)
  have h3 : 1 + (S + 1) * (S * (S + 2) + 2) ≤ (S + 2) ^ 3 := by
    have : (S + 2) ^ 3 = (S + 1) * (S * (S + 2) + 2) + (3 * S ^ 2 + 8 * S + 6) := by ring
    omega
  omega

/-- **Soundness of Unbounded-Alternation Tree-Like `Q-C-Frege` (`treeQCFrege_sound`):**
Every `TreeQCFregeRefutation C Φ` certifies `Φ.eval = false`. -/
theorem treeQCFrege_sound {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (π : TreeQCFregeRefutation C Φ) : Φ.eval = false := by
  obtain ⟨L, hL, _⟩ := treeQCFrege_to_cudl π
  exact cudl_sound hL

private def clauseRepr {n : Nat} (C : CircuitClass n) : Clause n → C.Repr
  | [] => C.constC false
  | l :: rest => C.orC (C.litC l.var l.sign) (clauseRepr C rest)

private theorem clauseRepr_spec {n : Nat} (C : CircuitClass n) (cl : Clause n) :
    C.size (clauseRepr C cl) ≤ 2 * cl.length + 1 ∧
    ∀ α : Cube n, C.eval α (clauseRepr C cl) = Clause.eval cl α := by
  induction cl with
  | nil => exact ⟨by rw [clauseRepr, C.size_constC]; omega, fun α => C.eval_constC α false⟩
  | cons l rest ih =>
      dsimp only [clauseRepr, List.length_cons, Clause.eval, List.any_cons]
      refine ⟨?_, fun α => ?_⟩
      · have h1 := C.size_orC (C.litC l.var l.sign) (clauseRepr C rest)
        rw [C.size_litC] at h1; have := ih.1; omega
      · rw [C.eval_orC, C.eval_litC, ih.2 α]; rfl

private def buildMatrixTree {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) :
    (cs : List (Clause n)) → (∀ cl ∈ cs, cl ∈ Φ.matrix) → TreeQCFrege C Φ
  | [], _ => .sem0 (C.constC true)
  | cl :: rest, hsub =>
      let dRest := buildMatrixTree C Φ rest (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      let dAx : TreeQCFrege C Φ := .axiomClause cl (clauseRepr C cl)
      .sem2 dAx dRest (C.andC dAx.concl dRest.concl)

private theorem buildMatrixTree_spec {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n)
    (cs : List (Clause n)) (hsub : ∀ cl ∈ cs, cl ∈ Φ.matrix) :
    let d := buildMatrixTree C Φ cs hsub
    d.Valid ∧
    (∀ α : Cube n, C.eval α d.concl = cs.all (fun cl => Clause.eval cl α)) ∧
    C.size d.concl ≤ 2 * cs.foldl (fun acc c => acc + c.length + 1) 1 ∧
    d.size ≤ 4 * (cs.foldl (fun acc c => acc + c.length + 1) 1) ^ 2 := by
  have hfold_shift : ∀ (xs : List (Clause n)) (a b : Nat),
      xs.foldl (fun acc c => acc + c.length + 1) (a + b) =
        a + xs.foldl (fun acc c => acc + c.length + 1) b := by
    intro xs; induction xs with
    | nil => intro a b; rfl
    | cons c rest ih =>
        intro a b; dsimp only [List.foldl_cons]
        rw [show a + b + c.length + 1 = a + (b + c.length + 1) by omega]
        exact ih a (b + c.length + 1)
  induction cs with
  | nil =>
      refine ⟨fun α => C.eval_constC α true, fun α => C.eval_constC α true, ?_, ?_⟩ <;>
        (dsimp only [buildMatrixTree, TreeQCFrege.concl, TreeQCFrege.size, List.foldl_nil];
         rw [C.size_constC]; omega)
  | cons cl rest ih =>
      have hsub' : ∀ c ∈ rest, c ∈ Φ.matrix := fun c hc => hsub c (List.mem_cons_of_mem _ hc)
      obtain ⟨hV, hev, hcsz, hdsz⟩ := ih hsub'
      have hcl := clauseRepr_spec C cl
      let F_rest := rest.foldl (fun acc c => acc + c.length + 1) 1
      have hF_eq : (cl :: rest).foldl (fun acc c => acc + c.length + 1) 1 =
          (cl.length + 1) + F_rest := by
        dsimp only [List.foldl_cons]
        rw [show 1 + cl.length + 1 = (cl.length + 1) + 1 by omega]
        exact hfold_shift rest (cl.length + 1) 1
      dsimp only [buildMatrixTree]
      let dRest := buildMatrixTree C Φ rest hsub'
      refine ⟨⟨⟨hsub cl List.mem_cons_self, hcl.2⟩, hV, fun α h1 h2 => ?_⟩,
        fun α => ?_, ?_, ?_⟩
      · rw [C.eval_andC, h1, h2]; rfl
      · change C.eval α (C.andC (clauseRepr C cl) dRest.concl) =
          (Clause.eval cl α && rest.all fun c => Clause.eval c α)
        rw [C.eval_andC, hcl.2 α, hev α]
      · change C.size (C.andC (clauseRepr C cl) dRest.concl) ≤ _
        have h1 := C.size_andC (clauseRepr C cl) dRest.concl
        rw [hF_eq]; change C.size dRest.concl ≤ 2 * F_rest at hcsz; omega
      · change C.size (C.andC (clauseRepr C cl) dRest.concl) +
          C.size (clauseRepr C cl) + dRest.size ≤ _
        have h1 := C.size_andC (clauseRepr C cl) dRest.concl
        rw [hF_eq]
        change C.size dRest.concl ≤ 2 * F_rest at hcsz
        change dRest.size ≤ 4 * F_rest ^ 2 at hdsz
        nlinarith

private def restrictGeList {n : Nat} (C : CircuitClass n) (k : Nat) :
    List (Fin n) → C.Repr → C.Repr
  | [], c => c
  | i :: rest, c =>
      let c' := if k ≤ i.val then C.substC i false c else c
      restrictGeList C k rest c'

private theorem restrictGeList_spec {n : Nat} (C : CircuitClass n) (k : Nat)
    (vs : List (Fin n)) (c : C.Repr) :
    C.size (restrictGeList C k vs c) ≤ C.size c ∧
    (∀ j ∈ C.vars (restrictGeList C k vs c), j ∈ vs → j.val < k) ∧
    (∀ α : Cube n,
      C.eval α (restrictGeList C k vs c) =
        C.eval (fun i => if i ∈ vs ∧ k ≤ i.val then false else α i) c) := by
  induction vs generalizing c with
  | nil =>
      refine ⟨le_refl _, fun _ _ h => (by cases h), fun α => C.eval_congr fun _ _ => by simp⟩
  | cons i rest ih =>
      dsimp only [restrictGeList]
      by_cases hki : k ≤ i.val
      · simp only [hki, ↓reduceIte]
        obtain ⟨hsz, hvars, hev⟩ := ih (C.substC i false c)
        refine ⟨le_trans hsz (C.size_substC i false c), fun j hj hmem => ?_, fun α => ?_⟩
        · rcases List.mem_cons.mp hmem with rfl | hr
          · have hsub_vars : ∀ (xs : List (Fin n)) (c₀ : C.Repr),
                j ∈ C.vars (restrictGeList C k xs c₀) → j ∈ C.vars c₀ := by
              intro xs; induction xs with
              | nil => intro _ h; exact h
              | cons r rs ihrs =>
                  intro c₀ h; dsimp only [restrictGeList] at h
                  by_cases hkr : k ≤ r.val
                  · simp only [hkr, ↓reduceIte] at h
                    exact (Finset.mem_erase.mp (C.vars_substC r false c₀ (ihrs _ h))).2
                  · simp only [hkr, ↓reduceIte] at h
                    exact ihrs c₀ h
            have h1 := Finset.mem_erase.mp (C.vars_substC j false c (hsub_vars rest _ hj))
            exact (h1.1 rfl).elim
          · exact hvars j hj hr
        · rw [hev α, C.eval_substC]
          exact C.eval_congr fun w _ => by
            dsimp only [updateFinAssign]
            by_cases hwi : w = i
            · subst hwi; simp [hki]
            · simp [hwi]
      · simp only [hki, ↓reduceIte]
        obtain ⟨hsz, hvars, hev⟩ := ih c
        refine ⟨hsz, fun j hj hmem => ?_, fun α => ?_⟩
        · rcases List.mem_cons.mp hmem with rfl | hr
          · omega
          · exact hvars j hj hr
        · rw [hev α]; exact C.eval_congr fun w _ => by
            by_cases hwi : w = i
            · subst hwi; simp [hki]
            · simp [hwi]

private def restrictGe {n : Nat} (C : CircuitClass n) (k : Nat) (c : C.Repr) : C.Repr :=
  restrictGeList C k (List.finRange n) c

private theorem restrictGe_spec {n : Nat} (C : CircuitClass n) (k : Nat) (c : C.Repr) :
    C.size (restrictGe C k c) ≤ C.size c ∧
    (∀ j ∈ C.vars (restrictGe C k c), j.val < k) ∧
    (∀ α : Cube n,
      C.eval α (restrictGe C k c) = C.eval (fun i => if i.val < k then α i else false) c) := by
  obtain ⟨hsz, hvars, hev⟩ := restrictGeList_spec C k (List.finRange n) c
  refine ⟨hsz, fun j hj => hvars j hj (List.mem_finRange j), fun α => ?_⟩
  dsimp only [restrictGe]; rw [hev α]
  exact C.eval_congr fun i _ => by
    simp only [List.mem_finRange i, true_and]
    by_cases hlt : i.val < k
    · simp [hlt, show ¬ k ≤ i.val by omega]
    · simp [hlt, show k ≤ i.val by omega]

private def dlBitRules {n : Nat} (C : CircuitClass n) (u : Fin n) (defBit : Bool) :
    List (C.Repr × Cube n) → C.Repr
  | [] => C.constC defBit
  | (g, μ) :: rest =>
      let g' := restrictGe C u.val g
      let acc := dlBitRules C u defBit rest
      if μ u then C.orC g' acc else C.andC (C.notC g') acc

private theorem dlBitRules_spec {n : Nat} (C : CircuitClass n) (u : Fin n) (defBit : Bool)
    (rs : List (C.Repr × Cube n)) :
    C.size (dlBitRules C u defBit rs) ≤
      3 * rs.foldl (fun acc r => acc + C.size r.1 + 1) 1 ∧
    (∀ j ∈ C.vars (dlBitRules C u defBit rs), j.val < u.val) ∧
    (∀ α : Cube n,
      C.eval α (dlBitRules C u defBit rs) =
        cudlEvalRules C rs (fun _ => defBit)
          (fun i => if i.val < u.val then α i else false) u) := by
  have hshift : ∀ (xs : List (C.Repr × Cube n)) (a b : Nat),
      xs.foldl (fun acc r => acc + C.size r.1 + 1) (a + b) =
        a + xs.foldl (fun acc r => acc + C.size r.1 + 1) b := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons r rest ih =>
        intro a b; dsimp only [List.foldl_cons]
        rw [show a + b + C.size r.1 + 1 = a + (b + C.size r.1 + 1) by omega]
        exact ih a (b + C.size r.1 + 1)
  induction rs with
  | nil =>
      refine ⟨by dsimp only [dlBitRules, List.foldl_nil]; rw [C.size_constC]; omega,
        fun j hj => (by dsimp only [dlBitRules] at hj; rw [C.vars_constC] at hj; cases hj),
        fun α => C.eval_constC α defBit⟩
  | cons r rest ih =>
      rcases r with ⟨g, μ⟩
      dsimp only [dlBitRules, cudlEvalRules]
      have hg' := restrictGe_spec C u.val g
      have hfold_eq : ((g, μ) :: rest).foldl (fun acc r => acc + C.size r.1 + 1) 1 =
          (C.size g + 1) + rest.foldl (fun acc r => acc + C.size r.1 + 1) 1 := by
        dsimp only [List.foldl_cons]
        rw [show 1 + C.size g + 1 = (C.size g + 1) + 1 by omega]
        exact hshift rest (C.size g + 1) 1
      cases hμ : μ u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun j hj => ?_, fun α => ?_⟩
        · have h1 := C.size_andC (C.notC (restrictGe C u.val g)) (dlBitRules C u defBit rest)
          have h2 := C.size_notC (restrictGe C u.val g)
          rw [hfold_eq]; have := hg'.1; have := ih.1; omega
        · rcases Finset.mem_union.mp (C.vars_andC _ _ hj) with hA | hB
          · exact hg'.2.1 j (C.vars_notC _ hA)
          · exact ih.2.1 j hB
        · rw [C.eval_andC, C.eval_notC, hg'.2.2 α, ih.2.2 α]
          cases C.eval (fun i => if i.val < u.val then α i else false) g <;> simp [hμ]
      · simp only [↓reduceIte]
        refine ⟨?_, fun j hj => ?_, fun α => ?_⟩
        · have h1 := C.size_orC (restrictGe C u.val g) (dlBitRules C u defBit rest)
          rw [hfold_eq]; have := hg'.1; have := ih.1; omega
        · rcases Finset.mem_union.mp (C.vars_orC _ _ hj) with hA | hB
          · exact hg'.2.1 j hA
          · exact ih.2.1 j hB
        · rw [C.eval_orC, hg'.2.2 α, ih.2.2 α]
          cases C.eval (fun i => if i.val < u.val then α i else false) g <;> simp [hμ]

private def mismatchTerm {n : Nat} (C : CircuitClass n) (L : CUDL C)
    (u : Fin n) (b : Bool) : C.Repr :=
  let dbu := dlBitRules C u (L.defaultOut u) L.rules
  C.orC (C.litC u (!b)) (if b then C.notC dbu else dbu)

private def univBefore {n : Nat} (Φ : UnboundedQBF n) (t : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (u.val < t) && decide (Φ.quant u = .univ))

private def lineAtList {n : Nat} (C : CircuitClass n) (L : CUDL C) (γ : Cube n) :
    List (Fin n) → C.Repr
  | [] => C.constC false
  | u :: rest => C.orC (mismatchTerm C L u (γ u)) (lineAtList C L γ rest)

private def lineAt {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) (L : CUDL C)
    (t : Nat) (γ : Cube n) : C.Repr :=
  lineAtList C L γ (univBefore Φ t)

private theorem lineAt_spec {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) (L : CUDL C)
    (hL : L.CorrectFor Φ) (t : Nat) (γ : Cube n) :
    C.size (lineAt C Φ L t γ) ≤ n * (3 * L.size + 5) + 1 ∧
    (∀ v ∈ C.vars (lineAt C Φ L t γ), v.val < t) ∧
    (∀ α : Cube n,
      C.eval α (lineAt C Φ L t γ) = false ↔
        ∀ u : Fin n, u.val < t → Φ.quant u = .univ → α u = γ u ∧ L.eval α u = γ u) := by
  have hterm : ∀ (u : Fin n) (b : Bool),
      C.size (mismatchTerm C L u b) ≤ 3 * L.size + 4 ∧
      (∀ v ∈ C.vars (mismatchTerm C L u b), v.val ≤ u.val) ∧
      (Φ.quant u = .univ → ∀ α : Cube n,
        C.eval α (mismatchTerm C L u b) = false ↔ (α u = b ∧ L.eval α u = b)) := by
    intro u b
    have hdb := dlBitRules_spec C u (L.defaultOut u) L.rules
    have hdb_eq : ∀ x : Cube n,
        cudlEvalRules C L.rules (fun _ => L.defaultOut u) x u = L.eval x u := by
      intro x; dsimp only [CUDL.eval]
      generalize L.rules = rs
      induction rs with
      | nil => rfl
      | cons r rest ihr =>
          rcases r with ⟨g, μ⟩; dsimp only [cudlEvalRules]
          cases C.eval x g <;> simp [ihr]
    dsimp only [mismatchTerm]
    refine ⟨?_, fun v hv => ?_, fun hqu α => ?_⟩
    · have h1 := C.size_orC (C.litC u (!b))
        (if b then C.notC (dlBitRules C u (L.defaultOut u) L.rules)
         else dlBitRules C u (L.defaultOut u) L.rules)
      rw [C.size_litC] at h1
      have h2 := C.size_notC (dlBitRules C u (L.defaultOut u) L.rules)
      have h3 : C.size (dlBitRules C u (L.defaultOut u) L.rules) ≤ 3 * L.size := hdb.1
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega
    · rcases Finset.mem_union.mp (C.vars_orC _ _ hv) with hA | hB
      · have := Finset.mem_singleton.mp (C.vars_litC u (!b) hA); subst this; exact le_refl _
      · cases b
        · exact le_of_lt (hdb.2.1 v hB)
        · exact le_of_lt (hdb.2.1 v (C.vars_notC _ hB))
    · rw [C.eval_orC, C.eval_litC, Bool.or_eq_false_iff]
      have hcaus : L.eval (fun i => if i.val < u.val then α i else false) u = L.eval α u :=
        hL.causal u hqu _ _ fun i hi _ => by simp [hi]
      have hev_db : C.eval α (dlBitRules C u (L.defaultOut u) L.rules) = L.eval α u := by
        rw [hdb.2.2 α, hdb_eq, hcaus]
      cases b <;> cases hα : α u <;> cases hLu : L.eval α u <;>
        simp [C.eval_notC, hev_db, hLu]
  have hlist : ∀ (us : List (Fin n)),
      (∀ u ∈ us, u.val < t ∧ Φ.quant u = .univ) →
      C.size (lineAtList C L γ us) ≤ us.length * (3 * L.size + 5) + 1 ∧
      (∀ v ∈ C.vars (lineAtList C L γ us), v.val < t) ∧
      (∀ α : Cube n, C.eval α (lineAtList C L γ us) = false ↔
        ∀ u ∈ us, α u = γ u ∧ L.eval α u = γ u) := by
    intro us; induction us with
    | nil =>
        intro _
        refine ⟨by dsimp only [lineAtList]; rw [C.size_constC]; omega,
          fun v hv => (by dsimp only [lineAtList] at hv; rw [C.vars_constC] at hv; cases hv),
          fun α => by simp [lineAtList, C.eval_constC]⟩
    | cons u rest ih =>
        intro hus
        have hu0 := hus u List.mem_cons_self
        obtain ⟨hsz, hvars, hev⟩ := ih (fun w hw => hus w (List.mem_cons_of_mem _ hw))
        have htu := hterm u (γ u)
        dsimp only [lineAtList, List.length_cons]
        refine ⟨?_, fun v hv => ?_, fun α => ?_⟩
        · have h1 := C.size_orC (mismatchTerm C L u (γ u)) (lineAtList C L γ rest)
          have := htu.1; nlinarith
        · rcases Finset.mem_union.mp (C.vars_orC _ _ hv) with hA | hB
          · exact lt_of_le_of_lt (htu.2.1 v hA) hu0.1
          · exact hvars v hB
        · rw [C.eval_orC, Bool.or_eq_false_iff, (htu.2.2 hu0.2 α), hev α]
          exact ⟨fun ⟨h1, h2⟩ w hw => by
            rcases List.mem_cons.mp hw with rfl | hr
            · exact h1
            · exact h2 w hr,
            fun hall => ⟨hall u List.mem_cons_self,
              fun w hw => hall w (List.mem_cons_of_mem _ hw)⟩⟩
  have hmem_ub : ∀ u : Fin n, u ∈ univBefore Φ t ↔ (u.val < t ∧ Φ.quant u = .univ) := by
    intro u; simp [univBefore]
  have hub_len : (univBefore Φ t).length ≤ n :=
    le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨hsz, hvars, hev⟩ := hlist (univBefore Φ t) (fun u hu => (hmem_ub u).mp hu)
  refine ⟨le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hub_len) 1),
    hvars, fun α => (hev α).trans ⟨fun h u hlt hq => h u ((hmem_ub u).mpr ⟨hlt, hq⟩),
      fun h u hu => h u ((hmem_ub u).mp hu).1 ((hmem_ub u).mp hu).2⟩⟩

/-- **BHKS Theorem 26 (Reverse Compilation `cudl_to_treeQCFrege`):**
Every valid winning `C-UDL` countermodel `L : CUDL C` of an arbitrary-alternation
`Φ : UnboundedQBF n` compiles into a valid tree-like `Q-C-Frege` refutation `π` of size
`≤ (4 * n + 2) * L.size * (n * (3 * L.size + 5) + 4 * Φ.formulaSize ^ 2 + 2)`. -/
theorem cudl_to_treeQCFrege {n : Nat} {C : CircuitClass n} {Φ : UnboundedQBF n}
    (L : CUDL C) (hL : L.CorrectFor Φ) :
    ∃ π : TreeQCFregeRefutation C Φ,
      π.size ≤ (4 * n + 2) * L.size *
        (n * (3 * L.size + 5) + 4 * Φ.formulaSize ^ 2 + 2) := by
  let s := L.rules.length
  let ruleOut : Fin (s + 1) → Cube n := fun r =>
    if h : r.val < s then (L.rules[r.val]'h).2 else L.defaultOut
  have hex_rule : ∀ α : Cube n, ∃ r : Fin (s + 1), ∀ u : Fin n, L.eval α u = ruleOut r u := by
    intro α; dsimp only [CUDL.eval]
    have hgen : ∀ (k : Nat) (hk : k ≤ s),
        ∃ idx : Nat, k ≤ idx ∧ idx < s + 1 ∧
          ∀ u : Fin n, cudlEvalRules C (L.rules.drop k) L.defaultOut α u =
            (if h : idx < s then (L.rules[idx]'h).2 u else L.defaultOut u) := by
      intro k; induction hrem : s - k generalizing k with
      | zero =>
          intro hk; have hkeq : k = s := by omega
          subst hkeq; refine ⟨s, le_refl _, Nat.lt_succ_self s, fun u => ?_⟩
          have hd : L.rules.drop s = [] := List.drop_eq_nil_of_le (le_refl _)
          rw [hd]; simp [cudlEvalRules]
      | succ m ih =>
          intro hk; have hklt : k < s := by omega
          have hdrop : L.rules.drop k = (L.rules[k]'hklt) :: L.rules.drop (k + 1) :=
            List.drop_eq_getElem_cons hklt
          rw [hdrop]
          rcases hget : L.rules[k]'hklt with ⟨g, μ⟩
          dsimp only [cudlEvalRules]
          cases C.eval α g
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨idx, hge, hlt, heq⟩ := ih (k + 1) (by omega) (by omega)
            exact ⟨idx, by omega, hlt, heq⟩
          · simp only [↓reduceIte]
            refine ⟨k, le_refl _, by omega, fun u => ?_⟩
            simp [hklt, hget]
    obtain ⟨idx, _, hlt, heq⟩ := hgen 0 (Nat.zero_le s)
    exact ⟨⟨idx, hlt⟩, fun u => by
      have hu := heq u; simp only [List.drop_zero] at hu
      rw [hu]; dsimp only [ruleOut]
      by_cases h : idx < s <;> simp [h]⟩
  let activeSet (t : Nat) (γ : Cube n) : Finset (Fin (s + 1)) :=
    Finset.univ.filter fun r =>
      ∀ u : Fin n, u.val < t → Φ.quant u = .univ → ruleOut r u = γ u
  let matTree := buildMatrixTree C Φ Φ.matrix (fun _ h => h)
  have hmat := buildMatrixTree_spec C Φ Φ.matrix (fun _ h => h)
  let B := n * (3 * L.size + 5) + 4 * Φ.formulaSize ^ 2 + 2
  have hline_le_B : ∀ (t : Nat) (γ : Cube n), C.size (lineAt C Φ L t γ) ≤ B := fun t γ =>
    le_trans (lineAt_spec C Φ L hL t γ).1 (by dsimp only [B]; omega)
  have hmat_le_B : matTree.size ≤ B :=
    le_trans hmat.2.2.2 (by dsimp only [B, UnboundedQBF.formulaSize]; omega)
  have hrec : ∀ (rem t : Nat), t + rem = n → ∀ γ : Cube n,
      let m := (activeSet t γ).card
      ∃ d : TreeQCFrege C Φ,
        d.concl = lineAt C Φ L t γ ∧
        d.Valid ∧
        d.size ≤ (if m = 0 then 1 else 4 * m * rem + 2 * m) * B := by
    intro rem; induction rem with
    | zero =>
        intro t ht γ
        have htn : t = n := by omega
        subst t; dsimp only
        by_cases hm0 : (activeSet n γ).card = 0
        · refine ⟨.sem0 (lineAt C Φ L n γ), rfl, fun α => ?_, ?_⟩
          · obtain ⟨r, hr⟩ := hex_rule α
            have hnot : r ∉ activeSet n γ := by
              rw [Finset.card_eq_zero.mp hm0]; exact Finset.notMem_empty r
            cases hev : C.eval α (lineAt C Φ L n γ)
            · have hall := (lineAt_spec C Φ L hL n γ).2.2 α |>.mp hev
              exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
                fun u hu hq => (hr u).symm.trans (hall u hu hq).2⟩)).elim
            · rfl
          · simp only [hm0, ↓reduceIte, Nat.one_mul, TreeQCFrege.size]
            exact hline_le_B n γ
        · refine ⟨.sem1 matTree (lineAt C Φ L n γ), rfl, ⟨hmat.1, fun α hα => ?_⟩, ?_⟩
          · rw [hmat.2.1 α] at hα
            cases hev : C.eval α (lineAt C Φ L n γ)
            · have hall := (lineAt_spec C Φ L hL n γ).2.2 α |>.mp hev
              have heq_play : α = L.play Φ α := by
                funext i; dsimp only [CUDL.play]
                cases hq : Φ.quant i with
                | exist => simp
                | univ =>
                    have hi := hall i i.isLt hq
                    simp [hi.1, hi.2]
              have hwin := hL.wins α
              rw [← heq_play] at hwin
              dsimp only [CNF.eval] at hwin
              rw [hα] at hwin; cases hwin
            · rfl
          · simp only [hm0, ↓reduceIte, Nat.mul_zero, Nat.zero_add, TreeQCFrege.size]
            have hm1 : 1 ≤ (activeSet n γ).card := Nat.pos_of_ne_zero hm0
            have h1 := hline_le_B n γ
            nlinarith
    | succ r ih =>
        intro t ht γ
        have hlt : t < n := by omega
        dsimp only
        by_cases hm0 : (activeSet t γ).card = 0
        · refine ⟨.sem0 (lineAt C Φ L t γ), rfl, fun α => ?_, ?_⟩
          · obtain ⟨r0, hr0⟩ := hex_rule α
            have hnot : r0 ∉ activeSet t γ := by
              rw [Finset.card_eq_zero.mp hm0]; exact Finset.notMem_empty r0
            cases hev : C.eval α (lineAt C Φ L t γ)
            · have hall := (lineAt_spec C Φ L hL t γ).2.2 α |>.mp hev
              exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r0,
                fun u hu hq => (hr0 u).symm.trans (hall u hu hq).2⟩)).elim
            · rfl
          · simp only [hm0, ↓reduceIte, Nat.one_mul, TreeQCFrege.size]
            exact hline_le_B t γ
        · cases hq : Φ.quant ⟨t, hlt⟩ with
          | exist =>
              have hub_eq : univBefore Φ (t + 1) = univBefore Φ t := by
                dsimp only [univBefore]; congr 1; funext u
                by_cases hut : u.val = t
                · have : u = ⟨t, hlt⟩ := Fin.ext hut; subst this; simp [hq]
                · by_cases h1 : u.val < t
                  · simp [h1, show u.val < t + 1 by omega]
                  · simp [h1, show ¬ u.val < t + 1 by omega]
              have hline_eq : lineAt C Φ L (t + 1) γ = lineAt C Φ L t γ := by
                dsimp only [lineAt]; rw [hub_eq]
              have hact_eq : activeSet (t + 1) γ = activeSet t γ := by
                ext r0; simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun h u hu hqu => h u (by omega) hqu, fun h u hu hqu => ?_⟩
                have hne : u ≠ ⟨t, hlt⟩ := fun he => by subst he; rw [hq] at hqu; cases hqu
                have hnev : u.val ≠ t := fun he => hne (Fin.ext he)
                exact h u (by omega) hqu
              obtain ⟨d₁, hcon1, hval1, hsz1⟩ := ih (t + 1) (by omega) γ
              rw [hline_eq] at hcon1; rw [hact_eq] at hsz1
              refine ⟨d₁, hcon1, hval1, le_trans hsz1 ?_⟩
              simp only [hm0, ↓reduceIte]; nlinarith
          | univ =>
              let u₀ : Fin n := ⟨t, hlt⟩
              let γ₀ := updateFinAssign γ u₀ false
              let γ₁ := updateFinAssign γ u₀ true
              obtain ⟨d₀, hcon0, hval0, hsz0⟩ := ih (t + 1) (by omega) γ₀
              obtain ⟨d₁, hcon1, hval1, hsz1⟩ := ih (t + 1) (by omega) γ₁
              let f₀ := C.substC u₀ false d₀.concl
              let f₁ := C.substC u₀ true d₁.concl
              let uRed0 : TreeQCFrege C Φ := .univRed d₀ u₀ false f₀
              let uRed1 : TreeQCFrege C Φ := .univRed d₁ u₀ true f₁
              have hvars_sub : ∀ (b : Bool) (d' : TreeQCFrege C Φ),
                  d'.concl = lineAt C Φ L (t + 1) (updateFinAssign γ u₀ b) →
                  (∀ v ∈ C.vars d'.concl, v.val ≤ u₀.val) ∧
                  (∀ v ∈ C.vars (C.substC u₀ b d'.concl), v.val < u₀.val) := by
                intro b d' hcon'
                have hv1 : ∀ v ∈ C.vars d'.concl, v.val ≤ u₀.val := fun v hv => by
                  rw [hcon'] at hv
                  have hlt1 := (lineAt_spec C Φ L hL (t + 1) _).2.1 v hv
                  dsimp only [u₀]; omega
                refine ⟨hv1, fun v hv => ?_⟩
                rcases Finset.mem_erase.mp (C.vars_substC u₀ b d'.concl hv) with ⟨hne, hmem⟩
                have hle := hv1 v hmem
                have hnev : v.val ≠ u₀.val := fun he => hne (Fin.ext he)
                omega
              have hv0 := hvars_sub false d₀ hcon0
              have hv1 := hvars_sub true d₁ hcon1
              have hvalid_all : (TreeQCFrege.sem2 uRed0 uRed1 (lineAt C Φ L t γ)).Valid := by
                refine ⟨⟨hval0, hq, hv0.1, hv0.2, fun α => C.eval_substC α u₀ false d₀.concl⟩,
                  ⟨hval1, hq, hv1.1, hv1.2, fun α => C.eval_substC α u₀ true d₁.concl⟩,
                  fun α h0 h1 => ?_⟩
                change C.eval α f₀ = true at h0
                change C.eval α f₁ = true at h1
                dsimp only [f₀, f₁] at h0 h1
                rw [C.eval_substC, hcon0] at h0
                rw [C.eval_substC, hcon1] at h1
                cases hev : C.eval α (lineAt C Φ L t γ)
                · have hall := (lineAt_spec C Φ L hL t γ).2.2 α |>.mp hev
                  have hLu0 : ∀ b : Bool, L.eval (updateFinAssign α u₀ b) u₀ = L.eval α u₀ :=
                    fun b => hL.causal u₀ hq _ _ fun i hi _ => by
                      have hne : i ≠ u₀ := fun h => by subst h; omega
                      simp [updateFinAssign, hne]
                  cases hb : L.eval α u₀
                  · have hf0 : C.eval (updateFinAssign α u₀ false) (lineAt C Φ L (t + 1) γ₀) =
                        false := by
                      refine (lineAt_spec C Φ L hL (t + 1) γ₀).2.2 _ |>.mpr fun w hw hqw => ?_
                      by_cases hwu : w = u₀
                      · subst hwu; simp [γ₀, updateFinAssign, hLu0 false, hb]
                      · have hnev : w.val ≠ t := fun he => hwu (Fin.ext he)
                        have hwlt : w.val < t := by omega
                        have hLw : L.eval (updateFinAssign α u₀ false) w = L.eval α w :=
                          hL.causal w hqw _ _ fun i hi _ => by
                            have hine : i ≠ u₀ := fun h => by subst h; dsimp only [u₀] at hi; omega
                            simp [updateFinAssign, hine]
                        simp [γ₀, updateFinAssign, hwu, hLw, hall w hwlt hqw]
                    rw [hf0] at h0; cases h0
                  · have hf1 : C.eval (updateFinAssign α u₀ true) (lineAt C Φ L (t + 1) γ₁) =
                        false := by
                      refine (lineAt_spec C Φ L hL (t + 1) γ₁).2.2 _ |>.mpr fun w hw hqw => ?_
                      by_cases hwu : w = u₀
                      · subst hwu; simp [γ₁, updateFinAssign, hLu0 true, hb]
                      · have hnev : w.val ≠ t := fun he => hwu (Fin.ext he)
                        have hwlt : w.val < t := by omega
                        have hLw : L.eval (updateFinAssign α u₀ true) w = L.eval α w :=
                          hL.causal w hqw _ _ fun i hi _ => by
                            have hine : i ≠ u₀ := fun h => by subst h; dsimp only [u₀] at hi; omega
                            simp [updateFinAssign, hine]
                        simp [γ₁, updateFinAssign, hwu, hLw, hall w hwlt hqw]
                    rw [hf1] at h1; cases h1
                · rfl
              have hcard_split : (activeSet (t + 1) γ₀).card + (activeSet (t + 1) γ₁).card =
                  (activeSet t γ).card := by
                have hunion : activeSet (t + 1) γ₀ ∪ activeSet (t + 1) γ₁ = activeSet t γ := by
                  ext r0; simp only [activeSet, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  constructor
                  · rintro (h0 | h1) w hw hqw
                    · have hne : w ≠ u₀ := fun h => by subst h; dsimp only [u₀] at hw; omega
                      simpa [γ₀, updateFinAssign, hne] using h0 w (by omega) hqw
                    · have hne : w ≠ u₀ := fun h => by subst h; dsimp only [u₀] at hw; omega
                      simpa [γ₁, updateFinAssign, hne] using h1 w (by omega) hqw
                  · intro h
                    cases hru : ruleOut r0 u₀
                    · refine Or.inl fun w hw hqw => ?_
                      by_cases hwu : w = u₀
                      · subst hwu; simp [γ₀, updateFinAssign, hru]
                      · have hnev : w.val ≠ t := fun he => hwu (Fin.ext he)
                        simp [γ₀, updateFinAssign, hwu, h w (by omega) hqw]
                    · refine Or.inr fun w hw hqw => ?_
                      by_cases hwu : w = u₀
                      · subst hwu; simp [γ₁, updateFinAssign, hru]
                      · have hnev : w.val ≠ t := fun he => hwu (Fin.ext he)
                        simp [γ₁, updateFinAssign, hwu, h w (by omega) hqw]
                have hdisj : Disjoint (activeSet (t + 1) γ₀) (activeSet (t + 1) γ₁) := by
                  rw [Finset.disjoint_left]
                  intro r0 h0 h1
                  have e0 := (Finset.mem_filter.mp h0).2 u₀ (by dsimp only [u₀]; omega) hq
                  have e1 := (Finset.mem_filter.mp h1).2 u₀ (by dsimp only [u₀]; omega) hq
                  simp [γ₀, γ₁, updateFinAssign] at e0 e1
                  rw [e0] at e1; cases e1
                rw [← hunion, Finset.card_union_of_disjoint hdisj]
              refine ⟨.sem2 uRed0 uRed1 (lineAt C Φ L t γ), rfl, hvalid_all, ?_⟩
              dsimp only [TreeQCFrege.size, uRed0, uRed1, f₀, f₁]
              have hfs0 : C.size (C.substC u₀ false d₀.concl) ≤ B :=
                le_trans (C.size_substC _ _ _) (hcon0 ▸ hline_le_B (t + 1) γ₀)
              have hfs1 : C.size (C.substC u₀ true d₁.concl) ≤ B :=
                le_trans (C.size_substC _ _ _) (hcon1 ▸ hline_le_B (t + 1) γ₁)
              have hlt_B := hline_le_B t γ
              let m0 := (activeSet (t + 1) γ₀).card
              let m1 := (activeSet (t + 1) γ₁).card
              change C.size (lineAt C Φ L t γ) + (C.size (C.substC u₀ false d₀.concl) + d₀.size) +
                (C.size (C.substC u₀ true d₁.concl) + d₁.size) ≤ _
              change d₀.size ≤ (if m0 = 0 then 1 else 4 * m0 * r + 2 * m0) * B at hsz0
              change d₁.size ≤ (if m1 = 0 then 1 else 4 * m1 * r + 2 * m1) * B at hsz1
              change m0 + m1 = (activeSet t γ).card at hcard_split
              have hm_pos : 1 ≤ (activeSet t γ).card := Nat.pos_of_ne_zero hm0
              simp only [hm0, ↓reduceIte]
              by_cases hz0 : m0 = 0 <;> by_cases hz1 : m1 = 0 <;>
                simp only [hz0, hz1, ↓reduceIte] at hsz0 hsz1
              · omega
              · have hm1_eq : m1 = (activeSet t γ).card := by omega
                rw [hm1_eq] at hsz1; nlinarith
              · have hm0_eq : m0 = (activeSet t γ).card := by omega
                rw [hm0_eq] at hsz0; nlinarith
              · rw [← hcard_split]; nlinarith
  obtain ⟨d, hcon, hval, hsz⟩ := hrec n 0 (Nat.zero_add n) (fun _ => false)
  have href : ∀ α : Cube n, C.eval α d.concl = false := fun α => by
    rw [hcon]
    have hub0 : univBefore Φ 0 = [] := by
      dsimp only [univBefore]; simp
    dsimp only [lineAt]; rw [hub0]; exact C.eval_constC α false
  have hm_le : (activeSet 0 (fun _ => false)).card ≤ L.size := by
    calc (activeSet 0 (fun _ => false)).card
        ≤ (Finset.univ : Finset (Fin (s + 1))).card := Finset.card_le_univ _
      _ = s + 1 := Finset.card_fin (s + 1)
      _ ≤ L.size := L.length_succ_le_size
  refine ⟨⟨d, hval, href⟩, le_trans hsz ?_⟩
  by_cases hm0 : (activeSet 0 (fun _ => false)).card = 0
  · simp only [hm0, ↓reduceIte, Nat.one_mul]
    have hL1 : 1 ≤ L.size := le_trans (by omega) L.length_succ_le_size
    have h1 : 1 ≤ (4 * n + 2) * L.size := by nlinarith
    calc B = 1 * B := (Nat.one_mul B).symm
      _ ≤ ((4 * n + 2) * L.size) * B := Nat.mul_le_mul_right B h1
  · simp only [hm0, ↓reduceIte]
    have h1 : 4 * (activeSet 0 (fun _ => false)).card * n +
        2 * (activeSet 0 (fun _ => false)).card ≤ (4 * n + 2) * L.size := by nlinarith
    exact Nat.mul_le_mul_right B h1

/-- **BHKS Theorem 26 (`treeQCFrege_equiv_cudl` — Unbounded-Alternation Tree-Like `Q-C-Frege ↔ C-UDL`):**
For every Boolean circuit representation class `C : CircuitClass n` and every closed prenex QBF
`Φ : UnboundedQBF n` of arbitrary (unbounded) quantifier alternation:
1. (`treeQCFrege_to_cudl`) Every tree-like `Q-C-Frege` refutation `π` extracts a correct `C-UDL`
   countermodel of size `≤ (π.size + 2) ^ 3`;
2. (`cudl_to_treeQCFrege`) Every correct `C-UDL` countermodel `L` compiles into a tree-like
   `Q-C-Frege` refutation of size `≤ (4 * n + 2) * L.size * (n * (3 * L.size + 5) + 4 * Φ.formulaSize ^ 2 + 2)`;
3. (`treeQCFrege_sound` / `cudl_sound`) Both systems are sound and mutually complete for false QBFs. -/
theorem treeQCFrege_equiv_cudl {n : Nat} (C : CircuitClass n) (Φ : UnboundedQBF n) :
    (∀ π : TreeQCFregeRefutation C Φ,
      ∃ L : CUDL C, L.CorrectFor Φ ∧ L.size ≤ (π.size + 2) ^ 3) ∧
    (∀ L : CUDL C, L.CorrectFor Φ →
      ∃ π : TreeQCFregeRefutation C Φ,
        π.size ≤ (4 * n + 2) * L.size *
          (n * (3 * L.size + 5) + 4 * Φ.formulaSize ^ 2 + 2)) ∧
    (Nonempty (TreeQCFregeRefutation C Φ) ↔ ∃ L : CUDL C, L.CorrectFor Φ) ∧
    (Nonempty (TreeQCFregeRefutation C Φ) → Φ.eval = false) :=
  ⟨fun π => treeQCFrege_to_cudl π,
   fun L hL => cudl_to_treeQCFrege L hL,
   ⟨fun ⟨π⟩ => let ⟨L, hL, _⟩ := treeQCFrege_to_cudl π; ⟨L, hL⟩,
    fun ⟨L, hL⟩ => let ⟨π, _⟩ := cudl_to_treeQCFrege L hL; ⟨π⟩⟩,
   fun ⟨π⟩ => treeQCFrege_sound π⟩

end PNP.QBFPolynomialCalculusDegreeLB
