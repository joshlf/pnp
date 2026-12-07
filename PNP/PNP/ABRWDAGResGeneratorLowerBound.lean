/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderNWGeneratorTauCore
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Unconditional `2^{Ω(n)}` Expander `NW` Generator Lower Bounds for `DAGRes`

Establishes unconditional `Ω(n)` width and `2^{Ω(n)}` proof-size lower bounds in DAG Resolution
(`DAGRes`), Regular Resolution (`RegularRes`), and Tree-Like Resolution (`TreeRes`) for `τ`-formulas
of expander Nisan–Wigderson generators `NW_{A, f}` across linear, `k`-immune nonlinear, pairwise
quadratic, and multi-characteristic generator families (Alekhnovich–Ben-Sasson–Razborov–Wigderson,
*FOCS 2000* / *SICOMP* 2004).

## Main Results

1. **General `k`-Immune Boundary-Expander `NW` Width & Size Theorem (`Section 1`):**
   - `kImmune_nw_local_sat`: boundary-expander peeling plus `IsKImmune f k` guarantees local
     satisfiability of every `≤ r`-row subsystem whenever `1 ≤ k`, `k ≤ d`, and `d < c + k`.
   - `kImmune_nw_dagRes_width_lb`: every `π : DAGResProof (nwTauCNF d A C (finVecToWord b))`
     satisfies `(c + k - d) * (r / 2 + 1) ≤ k * π.width`.
   - `kImmune_nw_dagRes_exp_lb` and `kImmune_nw_treeRes_exp_lb`: lift the width bound via
     `bsw_dag_width_to_size` and `bsw_tree_width_to_size` to `2^{Ω(n)}` size lower bounds.

2. **Concrete ABRW Generator Families (`Section 2`):**
   - Discharges unconditional `2^{Ω(n)}` lower bounds and `HardFor` for `abrwXorAnd62PCGen`
     (`xorAnd62Fn`, `k = 7`, `d = 8`, non-`𝔽₂`-affine), `abrwLinearPCGen` (`k = 8`), and
     `abrwNonlinearQuadPCGen` across `DAGRes`, `RegularRes`, and `TreeRes`.

3. **Multi-Characteristic All-Field Generator Hardness (`Section 3`):**
   - Constructs a `ValidRowBlockSystem` (`blameDeg = 17`) on `tauCNF (nwAllFieldCircuit n) b`
     preserving consistency of the `Mod_3` branch and multiplexer gates while exploiting the
     `(r, 8, 2)`-boundary-expanding `Mod_2` branch, proving `nwAllFieldGen_hardFor_dagRes`,
     `nwAllFieldGen_hardFor_regularRes`, and `nwAllFieldGen_hardFor_treeRes`.

4. **Synthesis (`Section 4`):**
   - `abrw_dagRes_generator_lower_bound_summary`: unified packaging of all four linear-size
     generator families against `dagResSystem`, `regularResSystem`, and `treeResSystem`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABRWDAGResGeneratorLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finsetElems restrictBit nwGen finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord
  mem_finsetElems nodup_length_le_of_subset)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ExpanderNWGeneratorTauCore

/-! ## Section 1: Unique-Neighbor Counting, Row Patching, & `k`-Immune `NW` Lower Bound -/

/-- Every `nwTauCNF` formula has deduplicated clause width at most `3`. -/
theorem nwTauCNF_cnfWidth_le {m n : Nat} (d : Nat) (A : F2Matrix m n)
    (C : OracleCircuit.Circuit) (b : Word) :
    cnfWidth (nwTauCNF d A C b) ≤ 3 := by
  refine cnfWidth_le_of_all fun cl hcl => ?_
  have hle : ∀ c : Clause (nwTauVars d (matrixSetSystem A) C), clauseWidth c ≤ c.length := by
    intro c
    dsimp only [clauseWidth]
    induction c with
    | nil => exact Nat.le_refl 0
    | cons x xs ih => dsimp only [dedupLits]; cases memBool x xs <;> simp <;> omega
  exact Nat.le_trans (hle cl) (nwTauCNF_width_le d A C b cl hcl)

private theorem dagRes_cast_word {G : MultiOutputCircuit} {b₁ b₂ : Word} (h : b₁ = b₂)
    (π : DAGResProof (tauCNF G b₂)) :
    ∃ π' : DAGResProof (tauCNF G b₁), π'.width = π.width ∧ π'.size = π.size := by
  subst h; exact ⟨π, rfl, rfl⟩

private theorem uniqueNeighbors_sum_rowCount_aux {m n : Nat} (A : F2Matrix m n)
    {I : List (Fin m)} (hnd : I.Nodup) :
    ∀ U : List (Fin n),
      (∀ j ∈ U, ∃ i ∈ I, A i j = true ∧ ∀ i' ∈ I, i' ≠ i → A i' j = false) →
      (I.map fun i => U.countP fun j => A i j).sum = U.length
  | [], _ => by
      simp only [List.countP_nil, List.length_nil]
      clear hnd
      induction I with
      | nil => rfl
      | cons _ _ ih => simp [ih]
  | j :: js, hU => by
      have hj := hU j List.mem_cons_self
      obtain ⟨i₀, hi₀I, hA0, huniq⟩ := hj
      have hsum_j : (I.map fun i => if A i j then 1 else 0).sum = 1 := by
        have haux : ∀ (l : List (Fin m)), l.Nodup →
            (∀ i' ∈ l, i' ≠ i₀ → A i' j = false) →
            (i₀ ∈ l → (l.map fun i => if A i j then 1 else 0).sum = 1) ∧
            (i₀ ∉ l → (l.map fun i => if A i j then 1 else 0).sum = 0) := by
          intro l hnd_l hall
          induction l with
          | nil => exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
          | cons y ys ihl =>
              obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd_l
              obtain ⟨ih_in, ih_out⟩ :=
                ihl hys_nd (fun i' hi' hne => hall i' (List.mem_cons_of_mem y hi') hne)
              refine ⟨fun hin => ?_, fun hout => ?_⟩
              · rcases List.mem_cons.mp hin with rfl | hmem
                · simp only [List.map_cons, List.sum_cons, hA0, ↓reduceIte, ih_out hy_nin]
                · have hne : y ≠ i₀ := fun heq => hy_nin (heq ▸ hmem)
                  have hAy : A y j = false := hall y List.mem_cons_self hne
                  simp only [List.map_cons, List.sum_cons, hAy, Bool.false_eq_true, ↓reduceIte,
                    ih_in hmem, Nat.zero_add]
              · have hne : y ≠ i₀ := fun heq => hout (heq ▸ List.mem_cons_self)
                have hAy : A y j = false := hall y List.mem_cons_self hne
                have hout_ys : i₀ ∉ ys := fun hm => hout (List.mem_cons_of_mem y hm)
                simp only [List.map_cons, List.sum_cons, hAy, Bool.false_eq_true, ↓reduceIte,
                  ih_out hout_ys]
        exact (haux I hnd huniq).1 hi₀I
      have ih := uniqueNeighbors_sum_rowCount_aux A hnd js
        (fun x hx => hU x (List.mem_cons_of_mem j hx))
      have hsplit : (I.map fun i => (j :: js).countP fun x => A i x).sum =
          (I.map fun i => if A i j then 1 else 0).sum +
          (I.map fun i => js.countP fun x => A i x).sum := by
        clear hU hnd hi₀I hA0 huniq hsum_j ih
        induction I with
        | nil => simp
        | cons y ys ihl =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ihl, List.countP_cons]
            cases hAy : A y j <;> simp <;> omega
      rw [hsplit, hsum_j, ih, List.length_cons, Nat.add_comm]

private theorem uniqueNeighbors_sum_rowCount {m n : Nat} (A : F2Matrix m n)
    {I : List (Fin m)} (hnd : I.Nodup) :
    (I.map fun i => (uniqueNeighbors A I).countP fun j => A i j).sum =
      (uniqueNeighbors A I).length :=
  uniqueNeighbors_sum_rowCount_aux A hnd (uniqueNeighbors A I)
    (fun _ hj => let ⟨i, hi, h1, h2, _⟩ := uniqueNeighbor_unique_row A hj; ⟨i, hi, h1, h2⟩)

private theorem exists_row_uniqueCount_gt {m n : Nat} (A : F2Matrix m n)
    {I : List (Fin m)} (hnd : I.Nodup) (_hne : I ≠ []) {K : Nat}
    (hsum : K * I.length < (uniqueNeighbors A I).length) :
    ∃ i₀ ∈ I, K + 1 ≤ (uniqueNeighbors A I).countP fun j => A i₀ j := by
  by_contra hno
  have hle_all : ∀ i ∈ I, (uniqueNeighbors A I).countP (fun j => A i j) ≤ K := by
    intro i hi
    by_contra hgt
    exact hno ⟨i, hi, by omega⟩
  have hsum_le : ∀ l : List (Fin m),
      (∀ i ∈ l, (uniqueNeighbors A I).countP (fun j => A i j) ≤ K) →
      (l.map fun i => (uniqueNeighbors A I).countP fun j => A i j).sum ≤ K * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons y ys ihl =>
        have hy := hl y List.mem_cons_self
        have hys := ihl (fun i hi => hl i (List.mem_cons_of_mem y hi))
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        omega
  have h1 := hsum_le I hle_all
  rw [uniqueNeighbors_sum_rowCount A hnd] at h1
  omega

private theorem nodup_countP_mem_swap {α : Type _} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup →
      xs.countP (fun x => decide (x ∈ ys)) = ys.countP (fun y => decide (y ∈ xs))
  | [], ys, _, _ => by simp
  | x :: xs, ys, hnd_x, hnd_y => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd_x
      have ih := nodup_countP_mem_swap xs ys hxs_nd hnd_y
      rw [List.countP_cons, ih]
      clear ih hxs_nd
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd_y
          have ih2 := ihy hys_nd
          simp only [List.countP_cons, List.mem_cons] at ih2 ⊢
          by_cases hxy : x = y
          · subst hxy
            have hny : ¬ x ∈ ys := hy_nin
            have hnxs : ∀ u ∈ ys, decide (u = x ∨ u ∈ xs) = decide (u ∈ xs) := by
              intro u hu
              have hne : u ≠ x := fun h => hny (h ▸ hu)
              simp [hne]
            have hcp : List.countP (fun u => decide (u = x ∨ u ∈ xs)) ys =
                List.countP (fun u => decide (u ∈ xs)) ys :=
              List.countP_congr fun u hu => by rw [hnxs u hu]
            simp only [hx_nin, decide_eq_true_eq, true_or, ↓reduceIte, hcp]
          · have hnyx : ¬ y = x := fun h => hxy h.symm
            simp only [hxy, false_or, hnyx]
            by_cases hmem : x ∈ ys <;> by_cases hmem2 : y ∈ xs <;>
              simp only [hmem, hmem2, ↓reduceIte, decide_true, decide_false] at ih2 ⊢ <;> omega

private theorem rowSupport_uniqueCount_eq {m n : Nat} (A : F2Matrix m n)
    (U : List (Fin n)) (hU : U.Nodup) (i₀ : Fin m) :
    (rowSupport A i₀).countP (fun j => decide (j ∈ U)) =
      U.countP (fun j => A i₀ j) := by
  rw [nodup_countP_mem_swap _ _ (rowSupport_nodup A i₀) hU]
  refine List.countP_congr fun j _ => ?_
  have hmem := mem_rowSupport_iff A i₀ j
  cases hA : A i₀ j <;> simp [hmem, hA]

private theorem rowSupport_countP_unique_le {m n d : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) (I : List (Fin m)) (i : Fin m) :
    (uniqueNeighbors A I).countP (fun j => A i j) ≤ d := by
  rw [← rowSupport_uniqueCount_eq A (uniqueNeighbors A I) (uniqueNeighbors_nodup A I) i]
  exact Nat.le_trans (List.countP_le_length) (Nat.le_of_eq (hwt i))

/-- Local position-to-column lookup along `rowSupport A i₀`: patches every seed bit in
`A i₀ ∩ uniqueNeighbors A I` to match `xStar : Fin d → Bool`, leaving all other coordinates
identical to `z`. -/
def patchRowOnUnique {m n d : Nat} (A : F2Matrix m n) (hwt : HasExactRowWeight A d)
    (U : List (Fin n)) (i₀ : Fin m) (z : Fin n → Bool) (xStar : Fin d → Bool) :
    Fin n → Bool :=
  let rs := rowSupport A i₀
  fun j =>
    if A i₀ j && decide (j ∈ U) then
      match (List.finRange d).find? fun p : Fin d =>
          decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) = j) with
      | some p => xStar p
      | none => z j
    else z j

private theorem rowSupport_getElem_mem {m n : Nat} (A : F2Matrix m n) (i : Fin m)
    {k : Nat} (hk : k < (rowSupport A i).length) :
    let rs := rowSupport A i
    A i (rs[k]'hk) = true :=
  (mem_rowSupport_iff A i _).mp (List.getElem_mem hk)

private theorem patchRowOnUnique_diff_subset {m n d : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) (U : List (Fin n)) (i₀ : Fin m) (z : Fin n → Bool)
    (xStar : Fin d → Bool) {j : Fin n}
    (hne : patchRowOnUnique A hwt U i₀ z xStar j ≠ z j) :
    j ∈ U ∧ A i₀ j = true := by
  dsimp only [patchRowOnUnique] at hne
  by_cases hcond : (A i₀ j && decide (j ∈ U)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.2, hcond.1⟩
  · have hf : (A i₀ j && decide (j ∈ U)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hne
    exact absurd rfl hne

private theorem patchRowOnUnique_preserves_other {m n d : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) {I : List (Fin m)} {i₀ : Fin m} (hi₀ : i₀ ∈ I)
    (z : Fin n → Bool) (xStar : Fin d → Bool) {i : Fin m} (hi : i ∈ I) (hne : i ≠ i₀) :
    nwRestrict d (matrixSetSystem A) (patchRowOnUnique A hwt (uniqueNeighbors A I) i₀ z xStar)
        i.val =
      nwRestrict d (matrixSetSystem A) z i.val := by
  dsimp only [nwRestrict]
  simp only [i.isLt, ↓reduceDIte]
  congr 1
  funext idx
  dsimp only [restrictBit]
  rw [finsetElems_matrixSetSystem A i]
  let rs := rowSupport A i
  cases hget : rs[idx.val]? with
  | none => rfl
  | some j =>
      have hj_row : A i j = true := (mem_rowSupport_iff A i j).mp (List.mem_of_getElem? hget)
      by_cases hj_u : j ∈ uniqueNeighbors A I
      · obtain ⟨i1, _, _, huniq, _⟩ := uniqueNeighbor_unique_row A hj_u
        have hi_eq : i = i1 := Classical.byContradiction fun hne1 => by
          have hfalse := huniq i hi hne1; rw [hj_row] at hfalse; cases hfalse
        subst hi_eq
        have hAi₀ : A i₀ j = false := huniq i₀ hi₀ hne.symm
        dsimp only [patchRowOnUnique]
        simp [hAi₀]
      · dsimp only [patchRowOnUnique]
        simp [hj_u]

private theorem patchRowOnUnique_self {m n d : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) (U : List (Fin n)) (i₀ : Fin m) (z : Fin n → Bool)
    (xStar : Fin d → Bool)
    (hagree : ∀ p : Fin d,
      let rs := rowSupport A i₀
      rs[p.val]'(by rw [hwt i₀]; exact p.isLt) ∉ U →
      xStar p = z (rs[p.val]'(by rw [hwt i₀]; exact p.isLt))) :
    nwRestrict d (matrixSetSystem A) (patchRowOnUnique A hwt U i₀ z xStar) i₀.val =
      finVecToWord xStar := by
  dsimp only [nwRestrict]
  simp only [i₀.isLt, ↓reduceDIte]
  congr 1
  funext idx
  dsimp only [restrictBit]
  rw [finsetElems_matrixSetSystem A i₀]
  have hlen : idx.val < (rowSupport A i₀).length := by rw [hwt i₀]; exact idx.isLt
  rw [List.getElem?_eq_getElem hlen]
  dsimp only
  let rs := rowSupport A i₀
  let j := rs[idx.val]'hlen
  change patchRowOnUnique A hwt U i₀ z xStar j = xStar idx
  by_cases hj_u : j ∈ U
  · have hA0 : A i₀ j = true := rowSupport_getElem_mem A i₀ hlen
    dsimp only [patchRowOnUnique]
    simp only [hA0, hj_u, decide_true, Bool.and_self, ↓reduceIte]
    let pred : Fin d → Bool := fun p =>
      decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) = j)
    have his : ((List.finRange d).find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨idx, List.mem_finRange idx, by simp [pred, rs, j]⟩
    obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp his
    have hpred_p : pred p = true := List.find?_some hp_eq
    have hrs_eq : rs[p.val]'(by rw [hwt i₀]; exact p.isLt) = rs[idx.val]'hlen :=
      of_decide_eq_true hpred_p
    have hp_val : p.val = idx.val := by
      have hinj := List.nodup_iff_injective_getElem.mp (rowSupport_nodup A i₀)
      have hfin := hinj (a₁ := ⟨p.val, by rw [hwt i₀]; exact p.isLt⟩)
        (a₂ := ⟨idx.val, hlen⟩) hrs_eq
      exact Fin.mk.inj hfin
    have hp_idx : p = idx := Fin.ext hp_val
    change (match (List.finRange d).find? pred with | some p => xStar p | none => z j) =
      xStar idx
    rw [hp_eq, hp_idx]
  · dsimp only [patchRowOnUnique]
    simp only [hj_u, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact (hagree idx hj_u).symm

private theorem nonunique_finset_card_lt {m n d k : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) (U : List (Fin n)) (hU : U.Nodup) (i₀ : Fin m)
    (_hk : 1 ≤ k) (hcnt : d - k + 1 ≤ U.countP fun j => A i₀ j) :
    let rs := rowSupport A i₀
    (Finset.univ.filter fun p : Fin d =>
      !decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) ∈ U)).card < k := by
  let rs := rowSupport A i₀
  let keep : Fin d → Bool := fun p =>
    decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) ∈ U)
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun p => keep p = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hcomp
  have hkeep_eq : (Finset.univ.filter fun p : Fin d => keep p = true).card =
      (List.finRange d).countP keep := by
    have h1 : Finset.univ.filter (fun p : Fin d => keep p = true) =
        ((List.finRange d).filter keep).toFinset := by
      ext p; simp [keep, List.mem_finRange]
    rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _),
      List.countP_eq_length_filter]
  have hmap_rs : (List.finRange d).map (fun p : Fin d =>
      rs[p.val]'(by rw [hwt i₀]; exact p.isLt)) = rs := by
    refine List.ext_getElem (by simp [rs, hwt i₀]) fun t ht1 _ => ?_
    simp [rs]
  have hcount_eq : (List.finRange d).countP keep = U.countP (fun j => A i₀ j) := by
    have hrs_cnt : (List.finRange d).countP keep =
        rs.countP (fun j => decide (j ∈ U)) := by
      rw [← hmap_rs, List.countP_map]
      rfl
    rw [hrs_cnt]
    exact rowSupport_uniqueCount_eq A U hU i₀
  have hnot_card : (Finset.univ.filter fun p : Fin d =>
      !decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) ∈ U)).card +
      U.countP (fun j => A i₀ j) = d := by
    have hnot_eq : (Finset.univ.filter fun p : Fin d =>
        !decide (rs[p.val]'(by rw [hwt i₀]; exact p.isLt) ∈ U)) =
        (Finset.univ.filter fun p : Fin d => ¬ keep p = true) := by
      ext p; simp [keep]
    rw [hnot_eq, Nat.add_comm, ← hcount_eq, ← hkeep_eq]
    exact hcomp
  dsimp only [rs] at hnot_card
  omega

/-- **ABSRW Local Satisfiability for `k`-Immune Boundary Expanders (`kImmune_nw_local_sat`):**
if `A : F2Matrix m n` is an `(r, d, c)`-expander `NW` design (`1 ≤ k`, `k ≤ d`, `d < c + k`) and
`f := fun v => evalPure C (finVecToWord v)` is `k`-immune (`IsKImmune f k`), then every
`≤ r`-row subsystem has a global seed `z : Fin n → Bool` matching any target `bv : Fin m → Bool`. -/
theorem kImmune_nw_local_sat {m n r d c k : Nat} (A : F2Matrix m n)
    (hdes : IsExpanderNWDesign A r d c) (C : OracleCircuit.Circuit)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hcd : d < c + k)
    (himm : IsKImmune (fun v : Fin d → Bool => evalPure C (finVecToWord v)) k)
    (bv : Fin m → Bool) :
    ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ z : Fin n → Bool, ∀ i ∈ I,
        evalPure C (nwRestrict d (matrixSetSystem A) z i.val) = bv i := by
  intro I hnd hlen
  induction hlen_eq : I.length generalizing I with
  | zero =>
      have hnil : I = [] := List.length_eq_zero_iff.mp hlen_eq
      subst hnil
      exact ⟨fun _ => false, fun _ h => by cases h⟩
  | succ t ih =>
      have hne : I ≠ [] := fun h => by rw [h, List.length_nil] at hlen_eq; cases hlen_eq
      have hexp := hdes.2 I hnd hlen
      have hsum : (d - k) * I.length < (uniqueNeighbors A I).length := by
        have hmul : (d - k + 1) * I.length ≤ c * I.length :=
          Nat.mul_le_mul_right I.length (by omega)
        have hpos : 0 < I.length := by rw [hlen_eq]; omega
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      obtain ⟨i₀, hi₀I, hcnt⟩ := exists_row_uniqueCount_gt A hnd hne hsum
      let I' := I.filter fun i => decide (i ≠ i₀)
      have hI'_nd : I'.Nodup := hnd.filter _
      have hI'_lt : I'.length < I.length := by
        have hsub : I'.Sublist I := List.filter_sublist
        have hle := hsub.length_le
        have hne_len : I'.length ≠ I.length := fun heq => by
          have hm : i₀ ∈ I' := (hsub.eq_of_length heq) ▸ hi₀I
          have hne0 := (List.mem_filter.mp hm).2
          simp at hne0
        omega
      have hI'_len : I'.length = t := by
        have hpart : ∀ (l : List (Fin m)), l.Nodup → i₀ ∈ l →
            (l.filter fun i => decide (i ≠ i₀)).length + 1 = l.length := by
          intro l hndl hm
          induction l with
          | nil => cases hm
          | cons y ys ihl =>
              obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hndl
              rw [List.filter_cons]
              rcases List.mem_cons.mp hm with rfl | hmem
              · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hf : ys.filter (fun i => decide (i ≠ i₀)) = ys :=
                  List.filter_eq_self.mpr fun u hu => decide_eq_true (fun h => hy_nin (h ▸ hu))
                rw [hf, List.length_cons]
              · have hne_y : y ≠ i₀ := fun h => hy_nin (h ▸ hmem)
                simp only [decide_eq_true hne_y, ↓reduceIte, List.length_cons]
                have := ihl hys_nd hmem
                omega
        have h := hpart I hnd hi₀I
        dsimp only [I'] at h ⊢; omega
      obtain ⟨z', hz'⟩ := ih I' hI'_nd (by omega) hI'_len
      let U := uniqueNeighbors A I
      let rs := rowSupport A i₀
      let T : Finset (Fin d) := Finset.univ.filter fun p : Fin d =>
        !decide ((rs[p.val]'(by rw [hdes.1 i₀]; exact p.isLt)) ∈ U)
      have hT_lt : T.card < k :=
        nonunique_finset_card_lt A hdes.1 U (uniqueNeighbors_nodup A I) i₀ hk hcnt
      let vals : Fin d → Bool := fun p =>
        z' (rs[p.val]'(by rw [hdes.1 i₀]; exact p.isLt))
      have hchoice := himm T vals hT_lt
      have ⟨xStar, hx_agree, hx_eval⟩ :
          ∃ xStar : Fin d → Bool, (∀ j ∈ T, xStar j = vals j) ∧
            evalPure C (finVecToWord xStar) = bv i₀ := by
        cases hb : bv i₀
        · obtain ⟨x₀, ha0, he0⟩ := hchoice.1; exact ⟨x₀, ha0, he0⟩
        · obtain ⟨x₁, ha1, he1⟩ := hchoice.2; exact ⟨x₁, ha1, he1⟩
      let z := patchRowOnUnique A hdes.1 U i₀ z' xStar
      refine ⟨z, fun i hi => ?_⟩
      by_cases hie : i = i₀
      · subst hie
        have hself := patchRowOnUnique_self A hdes.1 U i z' xStar fun p hp =>
          hx_agree p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simpa [rs] using hp⟩)
        rw [hself, hx_eval]
      · have hi' : i ∈ I' := List.mem_filter.mpr ⟨hi, decide_eq_true hie⟩
        rw [patchRowOnUnique_preserves_other A hdes.1 hi₀I z' xStar hi hie]
        exact hz' i hi'

private noncomputable def nwRowMu {m n d : Nat} (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (bv : Fin m → Bool) (cl : Clause (nwTauVars d (matrixSetSystem A) C)) : Nat := by
  classical
  exact if h : ∃ k : Nat, ∃ I : List (Fin m),
      I.Nodup ∧ I.length = k ∧ ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) I cl
    then Nat.find h else m + 1

private theorem nwRowMu_le_of_implies {m n d : Nat} (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (bv : Fin m → Bool) {I : List (Fin m)} {cl : Clause (nwTauVars d (matrixSetSystem A) C)}
    (hI : ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) I cl) :
    nwRowMu A C bv cl ≤ I.length := by
  classical
  let ded := I.dedup
  have hnd : ded.Nodup := List.nodup_dedup I
  have hlen : ded.length ≤ I.length := (List.dedup_sublist I).length_le
  have hI' : ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) ded cl := fun a ha =>
    hI a fun i hi => ha i (List.mem_dedup.mpr hi)
  have hex : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) J cl :=
    ⟨ded.length, ded, hnd, rfl, hI'⟩
  dsimp only [nwRowMu]
  simp only [hex, ↓reduceDIte]
  exact Nat.le_trans (Nat.find_min' hex ⟨ded, hnd, rfl, hI'⟩) hlen

private theorem nwRowMu_spec {m n d : Nat} (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (bv : Fin m → Bool) {cl : Clause (nwTauVars d (matrixSetSystem A) C)}
    (hex : ∃ I : List (Fin m), ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) I cl) :
    ∃ I : List (Fin m), I.Nodup ∧ I.length = nwRowMu A C bv cl ∧
      ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) I cl ∧
      ∀ i₀ ∈ I, ¬ ImpliesRows (NWRowSat d (matrixSetSystem A) C bv)
        (I.filter fun i => decide (i ≠ i₀)) cl := by
  classical
  obtain ⟨I₀, hI₀⟩ := hex
  let ded := I₀.dedup
  have hnd₁ : ded.Nodup := List.nodup_dedup I₀
  have hI₁ : ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) ded cl := fun a ha =>
    hI₀ a fun i hi => ha i (List.mem_dedup.mpr hi)
  have hexk : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ ImpliesRows (NWRowSat d (matrixSetSystem A) C bv) J cl :=
    ⟨ded.length, ded, hnd₁, rfl, hI₁⟩
  have hmu : nwRowMu A C bv cl = Nat.find hexk := by
    dsimp only [nwRowMu]; simp only [hexk, ↓reduceDIte]
  obtain ⟨I, hnd, hlen, himp⟩ := Nat.find_spec hexk
  refine ⟨I, hnd, by rw [hlen, hmu], himp, fun i₀ hi₀ hfilt => ?_⟩
  let I' := I.filter fun i => decide (i ≠ i₀)
  have hnd' : I'.Nodup := hnd.filter _
  have hlt : I'.length < I.length := by
    have hsub : I'.Sublist I := List.filter_sublist
    have hle := hsub.length_le
    have hne : I'.length ≠ I.length := fun heq => by
      have hm : i₀ ∈ I' := (hsub.eq_of_length heq) ▸ hi₀
      have hne0 := (List.mem_filter.mp hm).2
      simp at hne0
    omega
  exact Nat.find_min hexk (by rw [← hlen]; exact hlt) ⟨I', hnd', rfl, hfilt⟩

private theorem filter_sum_partition {α : Type _} (l : List α) (p : α → Bool) (g : α → Nat) :
    (l.map g).sum = ((l.filter p).map g).sum + ((l.filter fun x => !p x).map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons]
      cases hpx : p x <;> simp [List.map_cons, List.sum_cons, ih] <;> omega

private theorem filter_length_partition {α : Type _} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  have h := filter_sum_partition l p (fun _ => 1)
  have h1 : ∀ xs : List α, (xs.map fun _ => 1).sum = xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih, Nat.add_comm]
  rwa [h1, h1, h1] at h

/-- **General `k`-Immune Boundary-Expander `NW` Width Lower Bound (`kImmune_nw_dagRes_width_lb`):**
for any `(r, d, c)`-expander `NW` design `A : F2Matrix m n` (`2 ≤ r`), any pure well-formed circuit
`C` computing a `k`-immune predicate `f` (`1 ≤ k`, `k ≤ d`, `d < c + k`), and any target vector
`bv : Fin m → Bool`, every `DAGResProof` of `nwTauCNF d A C (finVecToWord bv)` has width
`π.width` satisfying `(c + k - d) * (r / 2 + 1) ≤ k * π.width`. -/
theorem kImmune_nw_dagRes_width_lb {m n r d c k : Nat} (A : F2Matrix m n)
    (hdes : IsExpanderNWDesign A r d c) (hr : 2 ≤ r)
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hcd : d < c + k)
    (himm : IsKImmune (fun v : Fin d → Bool => evalPure C (finVecToWord v)) k)
    (bv : Fin m → Bool)
    (π : DAGResProof (nwTauCNF d A C (finVecToWord bv))) :
    (c + k - d) * (r / 2 + 1) ≤ k * π.width := by
  let cnf := tauCNF (nwCircuit d (matrixSetSystem A) C) (finVecToWord bv)
  let π' : DAGResProof cnf := π
  let RowSat := NWRowSat d (matrixSetSystem A) C bv
  have hunsat : cnf.Unsatisfiable := dagRes_sound π'
  have hlocal_sat : ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ a : Assignment (nwTauVars d (matrixSetSystem A) C), ∀ i ∈ I, RowSat i a := by
    intro I hnd hlen
    obtain ⟨z, hz⟩ := kImmune_nw_local_sat A hdes C hk hkd hcd himm bv I hnd hlen
    let a := nwCanonicalAssign d (matrixSetSystem A) C z
    have hseed : nwSeedOf a = z := by
      funext j; dsimp only [nwSeedOf, a, nwCanonicalAssign]; simp [j.isLt]
    refine ⟨a, fun i hi => ⟨fun o ho => ?_, ?_⟩⟩
    · rw [hseed]
      dsimp only [a, nwCanonicalAssign, nwGateVar]
      have hge : ¬ n + (i.val * C.gates.length + o) < n := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left,
        ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho]
    · rw [hseed]
      exact hz i hi
  have hax_cov : ∀ cl ∈ cnf, ∃ i : Fin m, ImpliesRows RowSat [i] cl :=
    nwRowSat_covers_tauCNF d (matrixSetSystem A) C hwf hpure bv
  have hnil_imp : ImpliesRows RowSat (List.finRange m)
      ([] : Clause (nwTauVars d (matrixSetSystem A) C)) := by
    intro a ha
    exfalso
    have hcnf_true : CNF.eval cnf a = true := by
      rw [CNF.eval_eq_true_iff]
      intro cl hcl
      obtain ⟨i, hi⟩ := hax_cov cl hcl
      exact hi a fun j hj => by obtain rfl := List.mem_singleton.mp hj; exact ha j (List.mem_finRange j)
    have hf := hunsat a
    rw [hcnf_true] at hf; cases hf
  have hnil_gt : r < nwRowMu A C bv ([] : Clause (nwTauVars d (matrixSetSystem A) C)) := by
    by_contra hle
    have hle' : nwRowMu A C bv ([] : Clause (nwTauVars d (matrixSetSystem A) C)) ≤ r := by omega
    obtain ⟨I, hnd, hlen, himp, _⟩ := nwRowMu_spec A C bv ⟨List.finRange m, hnil_imp⟩
    obtain ⟨a, ha⟩ := hlocal_sat I hnd (by rw [hlen]; exact hle')
    have hf := himp a ha
    cases hf
  have hstep_sub : ∀ (prev : List (Clause _)) (s : DAGResStep _),
      s.isValid cnf prev = true →
      (∀ cl ∈ prev, ∃ I, ImpliesRows RowSat I cl) →
      (∃ I, ImpliesRows RowSat I s.clause) ∧
      (nwRowMu A C bv s.clause ≤ 1 ∨
        ∃ c₀ ∈ prev, nwRowMu A C bv s.clause ≤ nwRowMu A C bv c₀ ∨
          ∃ c₁ ∈ prev, ∃ c₂ ∈ prev,
            nwRowMu A C bv s.clause ≤ nwRowMu A C bv c₁ + nwRowMu A C bv c₂) := by
    intro prev s hval hprev
    cases s with
    | axiomClause c =>
        simp only [DAGResStep.isValid, decide_eq_true_eq] at hval
        obtain ⟨i, hi⟩ := hax_cov c hval
        exact ⟨⟨[i], hi⟩, Or.inl (nwRowMu_le_of_implies A C bv hi)⟩
    | weaken idx c =>
        simp only [DAGResStep.isValid] at hval
        cases hg : prev[idx]? with
        | none => rw [hg] at hval; cases hval
        | some c₀ =>
            rw [hg] at hval
            have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hg
            have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl => by
              have h1 := (List.all_eq_true.mp hval) l hl
              exact of_decide_eq_true h1
            obtain ⟨I₀, hI₀⟩ := hprev c₀ hc₀_mem
            obtain ⟨I, _, hlen, himp, _⟩ := nwRowMu_spec A C bv ⟨I₀, hI₀⟩
            have himp' : ImpliesRows RowSat I c := fun a ha => by
              have htrue := himp a ha
              rw [Clause.eval_eq_true_iff] at htrue ⊢
              obtain ⟨l, hl, hlt⟩ := htrue
              exact ⟨l, hsub l hl, hlt⟩
            exact ⟨⟨I, himp'⟩, Or.inr ⟨c₀, hc₀_mem,
              Or.inl (by rw [← hlen]; exact nwRowMu_le_of_implies A C bv himp')⟩⟩
    | resolve v iL iR c =>
        simp only [DAGResStep.isValid] at hval
        cases hgL : prev[iL]? with
        | none => rw [hgL] at hval; cases hval
        | some cL =>
            cases hgR : prev[iR]? with
            | none => rw [hgL, hgR] at hval; cases hval
            | some cR =>
                rw [hgL, hgR] at hval
                simp only [Bool.and_eq_true, List.all_eq_true] at hval
                have hcL_mem : cL ∈ prev := List.mem_of_getElem? hgL
                have hcR_mem : cR ∈ prev := List.mem_of_getElem? hgR
                have hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c := fun l hl => by
                  rcases Bool.or_eq_true_iff.mp (hval.1.2 l hl) with hb | hb
                  · exact Or.inl (of_decide_eq_true hb)
                  · exact Or.inr (of_decide_eq_true hb)
                have hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c := fun l hl => by
                  rcases Bool.or_eq_true_iff.mp (hval.2 l hl) with hb | hb
                  · exact Or.inl (of_decide_eq_true hb)
                  · exact Or.inr (of_decide_eq_true hb)
                obtain ⟨IL, _, hlenL, himpL, _⟩ := nwRowMu_spec A C bv (hprev cL hcL_mem)
                obtain ⟨IR, _, hlenR, himpR, _⟩ := nwRowMu_spec A C bv (hprev cR hcR_mem)
                have himp : ImpliesRows RowSat (IL ++ IR) c := fun a ha => by
                  have hL := himpL a fun i hi => ha i (List.mem_append_left IR hi)
                  have hR := himpR a fun i hi => ha i (List.mem_append_right IL hi)
                  rw [Clause.eval_eq_true_iff] at hL hR ⊢
                  obtain ⟨l₁, hl₁, hlv₁⟩ := hL
                  obtain ⟨l₂, hl₂, hlv₂⟩ := hR
                  rcases hsubL l₁ hl₁ with rfl | h1
                  · rcases hsubR l₂ hl₂ with rfl | h2
                    · dsimp only [Lit.eval] at hlv₁ hlv₂
                      cases hval_v : a v <;> simp [hval_v] at hlv₁ hlv₂
                    · exact ⟨l₂, h2, hlv₂⟩
                  · exact ⟨l₁, h1, hlv₁⟩
                have hle : nwRowMu A C bv c ≤ nwRowMu A C bv cL + nwRowMu A C bv cR := by
                  have h1 := nwRowMu_le_of_implies A C bv himp
                  rw [List.length_append, hlenL, hlenR] at h1
                  exact h1
                exact ⟨⟨IL ++ IR, himp⟩,
                  Or.inr ⟨cL, hcL_mem, Or.inr ⟨cL, hcL_mem, cR, hcR_mem, hle⟩⟩⟩
  have hwalk : ∀ (ss : List (DAGResStep _)) (prev : List (Clause _)),
      dagStepsValid cnf prev ss = true →
      (∀ cl ∈ prev, (∃ I, ImpliesRows RowSat I cl) ∧ nwRowMu A C bv cl ≤ r / 2) →
      (∃ s ∈ ss, r / 2 < nwRowMu A C bv s.clause) →
      ∃ s ∈ ss, (∃ I, ImpliesRows RowSat I s.clause) ∧
        r / 2 < nwRowMu A C bv s.clause ∧ nwRowMu A C bv s.clause ≤ r := by
    intro ss
    induction ss with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons s rest ih =>
        intro prev hv hprev hbig
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hex_s, hsub_s⟩ := hstep_sub prev s hv.1 (fun cl hcl => (hprev cl hcl).1)
        by_cases hgt : r / 2 < nwRowMu A C bv s.clause
        · refine ⟨s, List.mem_cons_self, hex_s, hgt, ?_⟩
          rcases hsub_s with h1 | ⟨c₀, hc₀, hle0 | ⟨c₁, hc₁, c₂, hc₂, hle12⟩⟩
          · omega
          · have := (hprev c₀ hc₀).2; omega
          · have h1 := (hprev c₁ hc₁).2
            have h2 := (hprev c₂ hc₂).2
            omega
        · have hle_s : nwRowMu A C bv s.clause ≤ r / 2 := by omega
          have hbig_rest : ∃ s' ∈ rest, r / 2 < nwRowMu A C bv s'.clause := by
            obtain ⟨s', hs', hgt'⟩ := hbig
            rcases List.mem_cons.mp hs' with rfl | hrest
            · exact False.elim (hgt hgt')
            · exact ⟨s', hrest, hgt'⟩
          have hprev' : ∀ cl ∈ prev ++ [s.clause],
              (∃ I, ImpliesRows RowSat I cl) ∧ nwRowMu A C bv cl ≤ r / 2 := by
            intro cl hcl
            rcases List.mem_append.mp hcl with h1 | h2
            · exact hprev cl h1
            · obtain rfl := List.mem_singleton.mp h2
              exact ⟨hex_s, hle_s⟩
          obtain ⟨s', hs', hex', hgt', hle'⟩ := ih (prev ++ [s.clause]) hv.2 hprev' hbig_rest
          exact ⟨s', List.mem_cons_of_mem s hs', hex', hgt', hle'⟩
  have hbig_last : ∃ s ∈ π'.steps, r / 2 < nwRowMu A C bv s.clause := by
    refine ⟨π'.steps.getLast π'.nonempty, List.getLast_mem π'.nonempty, ?_⟩
    rw [π'.last_nil]; omega
  obtain ⟨sStar, hsStar_mem, hexStar, hgtStar, hleStar⟩ :=
    hwalk π'.steps [] π'.valid (fun _ h => by cases h) hbig_last
  obtain ⟨IStar, hndStar, hlenStar, himpStar, hminStar⟩ := nwRowMu_spec A C bv hexStar
  have hI_le : IStar.length ≤ r := by rw [hlenStar]; exact hleStar
  have hexp := hdes.2 IStar hndStar hI_le
  let cl := sStar.clause
  let U := uniqueNeighbors A IStar
  let blameRow : Fin (nwTauVars d (matrixSetSystem A) C) → Option (Fin m) := fun v =>
    if hv : v.val < n then
      IStar.find? fun i => A i ⟨v.val, hv⟩
    else
      let rowIdx := (v.val - n) / C.gates.length
      if hi : rowIdx < m then some ⟨rowIdx, hi⟩ else none
  let blamedRows : List (Fin m) := (dedupLits cl).filterMap fun l => blameRow l.var
  let isHit : Fin m → Bool := fun i => decide (i ∈ blamedRows)
  let I_hit := IStar.filter isHit
  let I_miss := IStar.filter fun i => !isHit i
  have hhit_sub : ∀ i ∈ I_hit, i ∈ blamedRows := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2
  have hhit_le_cl : I_hit.length ≤ clauseWidth cl := by
    have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hndStar.filter _) hhit_sub
    have h2 : blamedRows.length ≤ (dedupLits cl).length := List.length_filterMap_le _ _
    exact Nat.le_trans h1 h2
  have hmiss_cnt : ∀ i₀ ∈ I_miss, U.countP (fun j => A i₀ j) ≤ d - k := by
    intro i₀ hi₀_miss
    have hi₀_mem : i₀ ∈ IStar := (List.mem_filter.mp hi₀_miss).1
    have hi₀_nin : i₀ ∉ blamedRows := by
      have hf := (List.mem_filter.mp hi₀_miss).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, isHit] at hf
      exact hf
    by_contra hgt
    have hcnt : d - k + 1 ≤ U.countP (fun j => A i₀ j) := by omega
    have hnot := hminStar i₀ hi₀_mem
    have hex_bad : ∃ a : Assignment (nwTauVars d (matrixSetSystem A) C),
        (∀ i ∈ IStar.filter (fun i => decide (i ≠ i₀)), RowSat i a) ∧
          Clause.eval cl a = false := by
      by_contra hno
      apply hnot
      intro a ha
      cases hcl : Clause.eval cl a with
      | true => rfl
      | false => exact False.elim (hno ⟨a, ha, hcl⟩)
    obtain ⟨a, ha_sat, ha_false⟩ := hex_bad
    let z := nwSeedOf a
    let rs := rowSupport A i₀
    let T : Finset (Fin d) := Finset.univ.filter fun p : Fin d =>
      !decide ((rs[p.val]'(by rw [hdes.1 i₀]; exact p.isLt)) ∈ U)
    have hT_lt : T.card < k :=
      nonunique_finset_card_lt A hdes.1 U (uniqueNeighbors_nodup A IStar) i₀ hk hcnt
    let vals : Fin d → Bool := fun p => z (rs[p.val]'(by rw [hdes.1 i₀]; exact p.isLt))
    have hchoice := himm T vals hT_lt
    have ⟨xStar, hx_agree, hx_eval⟩ :
        ∃ xStar : Fin d → Bool, (∀ j ∈ T, xStar j = vals j) ∧
          evalPure C (finVecToWord xStar) = bv i₀ := by
      cases hb : bv i₀
      · obtain ⟨x₀, ha0, he0⟩ := hchoice.1; exact ⟨x₀, ha0, he0⟩
      · obtain ⟨x₁, ha1, he1⟩ := hchoice.2; exact ⟨x₁, ha1, he1⟩
    let z' := patchRowOnUnique A hdes.1 U i₀ z xStar
    let vals₀ := evalGates emptyOracle (nwRestrict d (matrixSetSystem A) z' i₀.val) C.gates []
    let a' : Assignment (nwTauVars d (matrixSetSystem A) C) := fun v =>
      if hv : v.val < n then z' ⟨v.val, hv⟩
      else if (v.val - n) / C.gates.length = i₀.val then lookup vals₀ ((v.val - n) % C.gates.length)
      else a v
    have ha'_seed : nwSeedOf a' = z' := by
      funext j; dsimp only [nwSeedOf, a']; simp [j.isLt]
    have ha'_sat : ∀ i ∈ IStar, RowSat i a' := by
      intro i hi
      by_cases heq : i = i₀
      · subst heq
        refine ⟨fun o ho => ?_, ?_⟩
        · rw [ha'_seed]
          dsimp only [a', nwGateVar]
          have hge : ¬ n + (i.val * C.gates.length + o) < n := by omega
          simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left,
            ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho, ↓reduceIte]
          rfl
        · rw [ha'_seed, patchRowOnUnique_self A hdes.1 U i z xStar fun p hp =>
            hx_agree p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simpa [rs] using hp⟩)]
          exact hx_eval
      · have hi_filt : i ∈ IStar.filter (fun r => decide (r ≠ i₀)) :=
          List.mem_filter.mpr ⟨hi, decide_eq_true heq⟩
        obtain ⟨hblk, hout⟩ := ha_sat i hi_filt
        have hrestr : nwRestrict d (matrixSetSystem A) (nwSeedOf a') i.val =
            nwRestrict d (matrixSetSystem A) (nwSeedOf a) i.val := by
          rw [ha'_seed]
          exact patchRowOnUnique_preserves_other A hdes.1 hi₀_mem z xStar hi heq
        refine ⟨fun o ho => ?_, by rw [hrestr]; exact hout⟩
        rw [hrestr]
        dsimp only [a', nwGateVar]
        have hge : ¬ n + (i.val * C.gates.length + o) < n := by omega
        have hdiv : (n + (i.val * C.gates.length + o) - n) / C.gates.length = i.val := by
          rw [Nat.add_sub_cancel_left]; exact ProofComplexityGenerators.block_div ho
        have hne_i : i.val ≠ i₀.val := fun h => heq (Fin.ext h)
        simp only [hge, ↓reduceDIte, hdiv, hne_i, ↓reduceIte]
        exact hblk o ho
    have hcl_true : Clause.eval cl a' = true := himpStar a' ha'_sat
    have ha_agree_cl : ∀ l ∈ cl, a' l.var = a l.var := by
      intro l hl
      have hl_ded : l ∈ dedupLits cl := (mem_dedupLits).mpr hl
      by_cases hv : l.var.val < n
      · dsimp only [a']; simp only [hv, ↓reduceDIte]
        by_contra hdiff
        obtain ⟨hj_u, hAj0⟩ := patchRowOnUnique_diff_subset A hdes.1 U i₀ z xStar hdiff
        obtain ⟨i1, hi1, _, huniq1, _⟩ := uniqueNeighbor_unique_row A hj_u
        have heq_i : i₀ = i1 := Classical.byContradiction fun hne => by
          have := huniq1 i₀ hi₀_mem hne; rw [hAj0] at this; cases this
        subst heq_i
        have hfind : IStar.find? (fun i => A i ⟨l.var.val, hv⟩) = some i₀ := by
          have his : (IStar.find? (fun i => A i ⟨l.var.val, hv⟩)).isSome = true :=
            List.find?_isSome.mpr ⟨i₀, hi₀_mem, hAj0⟩
          obtain ⟨i2, hi2_eq⟩ := Option.isSome_iff_exists.mp his
          have hi2_mem := List.mem_of_find?_eq_some hi2_eq
          have hAi2 : A i2 ⟨l.var.val, hv⟩ = true := by simpa using List.find?_some hi2_eq
          have heq2 : i2 = i₀ := Classical.byContradiction fun hne => by
            have := huniq1 i2 hi2_mem hne; rw [hAi2] at this; cases this
          rw [hi2_eq, heq2]
        have hmem_bl : i₀ ∈ blamedRows := List.mem_filterMap.mpr ⟨l, hl_ded, by
          dsimp only [blameRow]; simp only [hv, ↓reduceDIte, hfind]⟩
        exact hi₀_nin hmem_bl
      · dsimp only [a']; simp only [hv, ↓reduceDIte]
        by_cases hdiv : (l.var.val - n) / C.gates.length = i₀.val
        · exfalso
          have hmem_bl : i₀ ∈ blamedRows := List.mem_filterMap.mpr ⟨l, hl_ded, by
            dsimp only [blameRow]
            simp only [hv, ↓reduceDIte, hdiv, i₀.isLt, Fin.eta]⟩
          exact hi₀_nin hmem_bl
        · simp [hdiv]
    have hcl_eq : Clause.eval cl a' = Clause.eval cl a := by
      have hany : ∀ cs : Clause (nwTauVars d (matrixSetSystem A) C),
          (∀ l ∈ cs, a' l.var = a l.var) →
          cs.any (fun l => Lit.eval l a') = cs.any (fun l => Lit.eval l a) := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons l ls ih_ls =>
            simp only [List.any_cons, Lit.eval, hcs l List.mem_cons_self]
            congr 1
            exact ih_ls (fun l' hl' => hcs l' (List.mem_cons_of_mem l hl'))
      exact hany cl ha_agree_cl
    rw [hcl_eq, ha_false] at hcl_true
    cases hcl_true
  have hsum_all := uniqueNeighbors_sum_rowCount A hndStar
  rw [filter_sum_partition IStar isHit fun i => U.countP fun j => A i j] at hsum_all
  have hhit_sum : (I_hit.map fun i => U.countP fun j => A i j).sum ≤ d * I_hit.length := by
    have hle : ∀ l : List (Fin m), (l.map fun i => U.countP fun j => A i j).sum ≤ d * l.length :=
      fun l => by
        induction l with
        | nil => simp
        | cons y ys ihl =>
            have hy : U.countP (fun j => A y j) ≤ d :=
              rowSupport_countP_unique_le A hdes.1 IStar y
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    exact hle I_hit
  have hmiss_sum :
      (I_miss.map fun i => U.countP fun j => A i j).sum ≤ (d - k) * I_miss.length := by
    have hle : ∀ l : List (Fin m), (∀ i ∈ l, U.countP (fun j => A i j) ≤ d - k) →
        (l.map fun i => U.countP fun j => A i j).sum ≤ (d - k) * l.length := fun l hl => by
      induction l with
      | nil => simp
      | cons y ys ihl =>
          have hy := hl y List.mem_cons_self
          have hys := ihl (fun i hi => hl i (List.mem_cons_of_mem y hi))
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    exact hle I_miss hmiss_cnt
  have hlen_part := filter_length_partition IStar isHit
  have hU_le : c * IStar.length ≤ d * I_hit.length + (d - k) * I_miss.length :=
    Nat.le_trans hexp (by rw [← hsum_all]; exact Nat.add_le_add hhit_sum hmiss_sum)
  have hdk_eq : d = (d - k) + k := by omega
  have hcd_eq : c = (c + k - d) + (d - k) := by omega
  have hcomb : (c + k - d) * IStar.length ≤ k * I_hit.length := by
    have h1 : (c + k - d) * IStar.length + (d - k) * IStar.length = c * IStar.length := by
      conv_rhs => rw [hcd_eq]
      exact (Nat.add_mul _ _ _).symm
    have h2 : d * I_hit.length + (d - k) * I_miss.length =
        k * I_hit.length + (d - k) * IStar.length := by
      calc d * I_hit.length + (d - k) * I_miss.length
          = ((d - k) + k) * I_hit.length + (d - k) * I_miss.length := by rw [← hdk_eq]
        _ = (d - k) * I_hit.length + k * I_hit.length + (d - k) * I_miss.length := by
            rw [Nat.add_mul]
        _ = k * I_hit.length + ((d - k) * I_hit.length + (d - k) * I_miss.length) := by omega
        _ = k * I_hit.length + (d - k) * (I_hit.length + I_miss.length) := by
            rw [Nat.mul_add]
        _ = k * I_hit.length + (d - k) * IStar.length := by rw [← hlen_part]
    omega
  have hw_le : clauseWidth cl ≤ π'.width := clauseWidth_le_dagStepsWidth hsStar_mem
  have hI_hit_w : I_hit.length ≤ π.width := Nat.le_trans hhit_le_cl hw_le
  have hr_half : r / 2 + 1 ≤ IStar.length := by rw [hlenStar]; exact hgtStar
  exact Nat.le_trans (Nat.mul_le_mul_left _ hr_half)
    (Nat.le_trans hcomb (Nat.mul_le_mul_left k hI_hit_w))

/-- **General `k`-Immune Boundary-Expander `NW` Exponential `DAGRes` Size Bound
(`kImmune_nw_dagRes_exp_lb`):**
lifts `kImmune_nw_dagRes_width_lb` via `bsw_dag_width_to_size` and `nwTauCNF_width_le` to
`2 ^ ((W - 3) ^ 2 / (8 * (n + m * C.gates.length))) ≤ π.size`. -/
theorem kImmune_nw_dagRes_exp_lb {m n r d c k : Nat} (A : F2Matrix m n)
    (hdes : IsExpanderNWDesign A r d c) (hr : 2 ≤ r)
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hcd : d < c + k)
    (himm : IsKImmune (fun v : Fin d → Bool => evalPure C (finVecToWord v)) k)
    (bv : Fin m → Bool) :
    let W := ((c + k - d) * (r / 2 + 1)) / k
    let N := n + m * C.gates.length
    (∀ π : DAGResProof (nwTauCNF d A C (finVecToWord bv)), W ≤ π.width) ∧
    (∀ π : DAGResProof (nwTauCNF d A C (finVecToWord bv)),
      2 ^ ((W - 3) ^ 2 / (8 * N)) ≤ π.size) := by
  intro W N
  have hw_all : ∀ π : DAGResProof (nwTauCNF d A C (finVecToWord bv)), W ≤ π.width := fun π =>
    Nat.div_le_of_le_mul (kImmune_nw_dagRes_width_lb A hdes hr C hwf hpure hk hkd hcd himm bv π)
  have hN_eq : nwTauVars d (matrixSetSystem A) C = N :=
    nwTauVars_eq d (matrixSetSystem A) C
  have hcw : cnfWidth (nwTauCNF d A C (finVecToWord bv)) ≤ 3 :=
    nwTauCNF_cnfWidth_le d A C (finVecToWord bv)
  refine ⟨hw_all, fun π => ?_⟩
  have hbsw := bsw_dag_width_to_size hw_all π
  have hbsw' : 2 ^ ((W - cnfWidth (nwTauCNF d A C (finVecToWord bv))) ^ 2 / (8 * N)) ≤ π.size := by
    simpa only [hN_eq] using hbsw
  refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw'
  have hsub : W - 3 ≤ W - cnfWidth (nwTauCNF d A C (finVecToWord bv)) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-- **General `k`-Immune Boundary-Expander `NW` Exponential `TreeRes` Size Bound
(`kImmune_nw_treeRes_exp_lb`):**
every `TreeResProof` of `nwTauCNF d A C (finVecToWord bv)` has size at least `2 ^ (W - 3)`. -/
theorem kImmune_nw_treeRes_exp_lb {m n r d c k : Nat} (A : F2Matrix m n)
    (hdes : IsExpanderNWDesign A r d c) (hr : 2 ≤ r)
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hcd : d < c + k)
    (himm : IsKImmune (fun v : Fin d → Bool => evalPure C (finVecToWord v)) k)
    (bv : Fin m → Bool)
    (t : TreeResProof (nwTauCNF d A C (finVecToWord bv))) :
    2 ^ (((c + k - d) * (r / 2 + 1)) / k - 3) ≤ t.tree.size := by
  have hw_all :=
    (kImmune_nw_dagRes_exp_lb A hdes hr C hwf hpure hk hkd hcd himm bv).1
  have htree_w : ∀ t' : TreeResProof (nwTauCNF d A C (finVecToWord bv)),
      ((c + k - d) * (r / 2 + 1)) / k ≤ treeResWidth t'.tree := fun t' => by
    obtain ⟨π', _, hweq⟩ := treeRes_embeds_in_dagRes t'
    rw [← hweq]; exact hw_all π'
  have hbsw := (bsw_tree_width_to_size htree_w t).2.1
  have hcw : cnfWidth (nwTauCNF d A C (finVecToWord bv)) ≤ 3 :=
    nwTauCNF_cnfWidth_le d A C (finVecToWord bv)
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hbsw

/-! ## Section 2: Unconditional `2^{Ω(n)}` Hardness of `abrwXorAnd62PCGen`, Linear, & Quad `NW` -/

/-- **Theorem 2A — Explicit Exponential `DAGRes` Lower Bound for `abrwXorAnd62PCGen`:**
for every `n ≥ 40000` and every range-avoidance witness `b` of `abrwXorAnd62PCGen.circ n`,
every `π : DAGResProof (tauCNF (abrwXorAnd62PCGen.circ n) b)` has width `≥ (n + 8) / 8456` and
size `≥ 2 ^ ((n + 8) / 10000000000000)`. -/
theorem abrwXorAnd62PCGen_dagRes_exp_lower_bound (n : Nat) (hn : 40000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (abrwXorAnd62PCGen.circ n) b)
    (π : DAGResProof (tauCNF (abrwXorAnd62PCGen.circ n) b)) :
    (n + 8) / 8456 ≤ π.width ∧ 2 ^ ((n + 8) / 10000000000000) ≤ π.size := by
  let m0 := n + 8
  let A := explicitExpanderMat m0
  have hm0 : 40008 ≤ m0 := by dsimp only [m0]; omega
  have hblen : b.length = 2 * m0 := by
    have h1 := hb.1
    rw [abrwXorAnd62PCGen_outputs_length] at h1
    exact h1
  let bv : Fin (2 * m0) → Bool := wordToFinVec (2 * m0) b
  have hbeq : finVecToWord bv = b := finVecToWord_wordToFinVec hblen
  have hdes := explicitExpanderMat_isExpanderNWDesign m0 (by omega)
  have hr : 2 ≤ m0 / 604 := by dsimp only [m0]; omega
  have himm : IsKImmune (fun v : Fin 8 → Bool => evalPure (xorAndCircuit 6) (finVecToWord v)) 7 := by
    have heq : (fun v : Fin 8 → Bool => evalPure (xorAndCircuit 6) (finVecToWord v)) =
        xorAnd62Fn := funext evalPure_xorAnd62_eq
    rw [heq]
    exact xorAnd62Fn_isKImmune
  have hlb := kImmune_nw_dagRes_exp_lb A hdes hr (xorAndCircuit 6) (xorAndCircuit_wf 6)
    (xorAndCircuit_pure 6) (by omega) (by omega) (by omega) himm bv
  obtain ⟨π', hw_eq, hs_eq⟩ := dagRes_cast_word
    (G := nwCircuit 8 (explicitNWSetSystem m0) (xorAndCircuit 6)) hbeq π
  have hc_eq : nwTauCNF 8 A (xorAndCircuit 6) (finVecToWord bv) =
      tauCNF (abrwXorAnd62PCGen.circ n) (finVecToWord bv) := rfl
  rw [hc_eq] at hlb
  have hw := hw_eq ▸ hlb.1 π'
  have hs := hs_eq ▸ hlb.2 π'
  let W := ((2 + 7 - 8) * ((m0 / 604) / 2 + 1)) / 7
  have hW_ge : m0 / 8456 ≤ W := by
    dsimp only [W]; omega
  refine ⟨Nat.le_trans hW_ge hw, ?_⟩
  have hN_eq : m0 + 2 * m0 * (xorAndCircuit 6).gates.length = 103 * m0 := by
    have hg : (xorAndCircuit 6).gates.length = 51 := by decide
    rw [hg]; ring
  rw [hN_eq] at hs
  have hW3 : m0 / 50000 ≤ W - 3 := by
    dsimp only [W]
    by_cases h50 : m0 < 50000
    · rw [Nat.div_eq_of_lt h50]; exact Nat.zero_le _
    · omega
  have hexp_ge : m0 / 10000000000000 ≤ (W - 3) ^ 2 / (8 * (103 * m0)) := by
    by_cases hq0 : m0 / 10000000000000 = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hm0_big : 10000000000000 ≤ m0 := by omega
      have hm0_pos : 0 < 8 * (103 * m0) := by omega
      refine (Nat.le_div_iff_mul_le hm0_pos).mpr ?_
      have hsq : (m0 / 50000) * (m0 / 50000) ≤ (W - 3) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hW3 hW3
      have hmul : (m0 / 10000000000000) * (8 * (103 * m0)) ≤ (m0 / 50000) * (m0 / 50000) := by
        have h1 : 50000 * (m0 / 50000) + 49999 ≥ m0 := by omega
        have h2 : 10000000000000 * (m0 / 10000000000000) ≤ m0 := Nat.mul_div_le m0 10000000000000
        nlinarith
      exact Nat.le_trans hmul hsq
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_ge) hs

/-- Unconditional discharge of `ProofComplexityGenerators.HardFor dagResSystem abrwXorAnd62PCGen`. -/
theorem abrwXorAnd62PCGen_hardFor_dagRes : HardFor dagResSystem abrwXorAnd62PCGen := by
  intro c d
  obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div c d 105 841 10000000000000 (by omega)
  refine ⟨max 40000 n₁, fun n hn b hb π => ?_⟩
  have hlb := (abrwXorAnd62PCGen_dagRes_exp_lower_bound n (Nat.le_trans (Nat.le_max_left _ _) hn) b hb π).2
  have hpoly := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hts : abrwXorAnd62PCGen.tauSize n + 1 ≤ 105 * n + 841 := by
    have := abrwXorAnd62PCGen_tauSize_le n; omega
  have hpoly' : c * (abrwXorAnd62PCGen.tauSize n + 1) ^ d < 2 ^ (n / 10000000000000) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hts d)) hpoly
  have hdiv : n / 10000000000000 ≤ (n + 8) / 10000000000000 := Nat.div_le_div_right (by omega)
  exact Nat.lt_of_lt_of_le hpoly' (Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv) hlb)

/-- Unconditional discharge of `ProofComplexityGenerators.HardFor regularResSystem abrwXorAnd62PCGen`. -/
theorem abrwXorAnd62PCGen_hardFor_regularRes : HardFor regularResSystem abrwXorAnd62PCGen :=
  hardFor_of_pSimulates dagRes_pSimulates_regularRes abrwXorAnd62PCGen_hardFor_dagRes

/-- Unconditional discharge of `ProofComplexityGenerators.HardFor treeResSystem abrwXorAnd62PCGen`. -/
theorem abrwXorAnd62PCGen_hardFor_treeRes : HardFor treeResSystem abrwXorAnd62PCGen :=
  hardFor_of_pSimulates regularRes_pSimulates_treeRes abrwXorAnd62PCGen_hardFor_regularRes

/-- Unconditional `HardFor dagResSystem abrwLinearPCGen` (`explicitABSRWGen`). -/
theorem abrwLinearPCGen_hardFor_dagRes : HardFor dagResSystem abrwLinearPCGen :=
  unconditional_hardFor_dagRes

/-- Unconditional `HardFor regularResSystem abrwLinearPCGen`. -/
theorem abrwLinearPCGen_hardFor_regularRes : HardFor regularResSystem abrwLinearPCGen :=
  unconditional_hardFor_regularRes

/-- Unconditional `HardFor treeResSystem abrwLinearPCGen`. -/
theorem abrwLinearPCGen_hardFor_treeRes : HardFor treeResSystem abrwLinearPCGen :=
  unconditional_hardFor_treeRes

/-- Unconditional `HardFor dagResSystem abrwNonlinearQuadPCGen` (`nonlinearABSRWGen`). -/
theorem abrwNonlinearQuadPCGen_hardFor_dagRes : HardFor dagResSystem abrwNonlinearQuadPCGen :=
  unconditional_nonlinear_hardFor_dagRes

/-- Unconditional `HardFor regularResSystem abrwNonlinearQuadPCGen`. -/
theorem abrwNonlinearQuadPCGen_hardFor_regularRes :
    HardFor regularResSystem abrwNonlinearQuadPCGen :=
  hardFor_of_pSimulates dagRes_pSimulates_regularRes abrwNonlinearQuadPCGen_hardFor_dagRes

/-- Unconditional `HardFor treeResSystem abrwNonlinearQuadPCGen`. -/
theorem abrwNonlinearQuadPCGen_hardFor_treeRes : HardFor treeResSystem abrwNonlinearQuadPCGen :=
  hardFor_of_pSimulates regularRes_pSimulates_treeRes abrwNonlinearQuadPCGen_hardFor_regularRes

/-! ## Section 3: Multi-Characteristic `nwAllFieldGen` Exponential `DAGRes` Hardness -/

private theorem nwMultiGates_getElem {m : Nat} (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (q : Nat) (hq : q < m * C.gates.length) (hCpos : 0 < C.gates.length) :
    let i := q / C.gates.length
    let o := q % C.gates.length
    have hi : i < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    have ho : o < C.gates.length := Nat.mod_lt q hCpos
    let gs := nwMultiGates wireMap C m
    gs[q]'(by rw [nwMultiGates_length]; exact hq) =
      relocGate (wireMap ⟨i, hi⟩) (i * C.gates.length) (C.gates[o]'ho) := by
  dsimp only
  have hgen : (k : Nat) → (hk_le : k ≤ m) → (q' : Nat) → (hq'_lt : q' < k * C.gates.length) →
      let i' := q' / C.gates.length
      let o' := q' % C.gates.length
      have hi' : i' < m := Nat.lt_of_lt_of_le
        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq'_lt (Nat.mul_comm _ _))) hk_le
      have ho' : o' < C.gates.length := Nat.mod_lt q' hCpos
      let gsk := nwMultiGates wireMap C k
      gsk[q']'(by rw [nwMultiGates_length]; exact hq'_lt) =
        relocGate (wireMap ⟨i', hi'⟩) (i' * C.gates.length) (C.gates[o']'ho') := by
    intro k
    induction k with
    | zero => intro _ q' hq'; rw [Nat.zero_mul] at hq'; exact absurd hq' (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk q' hq'
        dsimp only [nwMultiGates]
        by_cases hlt : q' < k * C.gates.length
        · have h1 : q' < (nwMultiGates wireMap C k).length := by rw [nwMultiGates_length]; exact hlt
          let prev := nwMultiGates wireMap C k
          let tail := C.gates.map (relocGate (if h : k < m then wireMap ⟨k, h⟩ else fun _ => 0)
            (k * C.gates.length))
          let full := prev ++ tail
          have hfull_len : q' < full.length := by
            dsimp only [full, prev, tail]
            rw [List.length_append, nwMultiGates_length, List.length_map]
            exact Nat.succ_mul k C.gates.length ▸ hq'
          have hget : full[q']'hfull_len = prev[q']'h1 := by
            exact Option.some.inj (by
              dsimp only [full]
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h1,
                List.getElem?_append_left h1])
          exact hget.trans (ih (Nat.le_of_lt hk) q' hlt)
        · have hge : (nwMultiGates wireMap C k).length ≤ q' := by rw [nwMultiGates_length]; omega
          have hi'_eq : q' / C.gates.length = k := by
            rw [Nat.succ_mul] at hq'
            have h1 : k ≤ q' / C.gates.length := (Nat.le_div_iff_mul_le hCpos).mpr (by omega)
            have h2 : q' / C.gates.length < k + 1 :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.succ_mul k C.gates.length ▸ hq')
            omega
          let o' := q' % C.gates.length
          have ho' : o' < C.gates.length := Nat.mod_lt q' hCpos
          have harith : q' - (nwMultiGates wireMap C k).length = o' := by
            rw [nwMultiGates_length, ← hi'_eq]
            have hdiv := Nat.div_add_mod q' C.gates.length
            rw [Nat.mul_comm] at hdiv
            omega
          have hhk : k < m := hk
          let prev := nwMultiGates wireMap C k
          let tail := C.gates.map (relocGate (if h : k < m then wireMap ⟨k, h⟩ else fun _ => 0)
            (k * C.gates.length))
          have hmap_len : o' < tail.length := by dsimp only [tail]; rw [List.length_map]; exact ho'
          let full := prev ++ tail
          have hfull_len : q' < full.length := by
            dsimp only [full, prev, tail]
            rw [List.length_append, nwMultiGates_length, List.length_map]
            exact Nat.succ_mul k C.gates.length ▸ hq'
          have hget : full[q']'hfull_len = tail[o']'hmap_len := by
            exact Option.some.inj (by
              dsimp only [full]
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem hmap_len,
                List.getElem?_append_right hge, harith])
          rw [hget]
          dsimp only [tail]
          rw [List.getElem_map]
          simp only [hhk, ↓reduceDIte, hi'_eq, o']
  exact hgen m (Nat.le_refl m) q hq

private theorem xorCircuit_8_gates_len : (xorCircuit 8).gates.length = 57 := by decide
private theorem xorCircuit_8_out : (xorCircuit 8).output = 56 := by decide

private theorem mod3MaskedBaseCircuit_8_gates_len :
    (mod3MaskedBaseCircuit 8).gates.length = 321 := by
  rw [mod3MaskedBaseCircuit_gates_length]

private theorem mod3MaskedBaseCircuit_8_outputs :
    (mod3MaskedBaseCircuit 8).outputs = [313, 320] := rfl

private theorem list_get_of_getElem?_eq_some {α : Type*} {xs : List α} {q : Nat}
    (hq : q < xs.length) {v : α} (h : xs[q]? = some v) : xs.get ⟨q, hq⟩ = v := by
  rw [List.get_eq_getElem]
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem hq, h])

private theorem nwCircuit_8_gates_getElem?_aux {M : Nat} (A : F2Matrix (2 * M) M)
    (C : OracleCircuit.Circuit) (hC : C.gates.length = 57) (q : Nat)
    (hq : q < (2 * M) * 57) (ho : q % 57 < C.gates.length) :
    (nwCircuit 8 (matrixSetSystem A) C).gates[q]? =
      some (relocGate (nwInputMap 8 (matrixSetSystem A) (q / 57))
        ((q / 57) * 57) (C.gates[q % 57]'ho)) := by
  dsimp only [nwCircuit]
  have hlt : q < (2 * M) * C.gates.length := by rw [hC]; exact hq
  have hi_lt : q / 57 < 2 * M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hdiv : q / 57 * C.gates.length + q % 57 = q := by
    rw [hC, Nat.mul_comm]; exact Nat.div_add_mod q 57
  have hg := nwGates_getElem 8 (matrixSetSystem A) C (2 * M) (Nat.le_refl _) (q / 57) (q % 57)
    hi_lt ho
  have hq' : q / 57 * C.gates.length + q % 57 < (nwGates 8 (matrixSetSystem A) C (2 * M)).length := by
    rw [nwGates_length, hdiv]; exact hlt
  conv_lhs => rw [← hdiv]
  rw [List.getElem?_eq_getElem hq', hg]
  have heq_mul : q / 57 * C.gates.length = q / 57 * 57 := by rw [hC]
  exact congrArg (fun off => some (relocGate (nwInputMap 8 (matrixSetSystem A) (q / 57)) off
    (C.gates[q % 57]'ho))) heq_mul

private theorem nwAllFieldMod2Branch_gates_get (n q : Nat)
    (hq : q < (nwAllFieldMod2Branch n).gates.length)
    (hq_mul : q < 8 * (n + 8) * 57)
    (ho : q % 57 < (xorCircuit 8).gates.length) :
    (nwAllFieldMod2Branch n).gates.get ⟨q, hq⟩ =
      relocGate (nwInputMap 8 (matrixSetSystem (explicitExpanderMat (4 * (n + 8)))) (q / 57))
        ((q / 57) * 57) ((xorCircuit 8).gates[q % 57]'ho) := by
  refine list_get_of_getElem?_eq_some hq ?_
  dsimp only [nwAllFieldMod2Branch, nwXorCircuit]
  exact nwCircuit_8_gates_getElem?_aux (explicitExpanderMat (4 * (n + 8))) (xorCircuit 8)
    xorCircuit_8_gates_len q (by omega) ho

private theorem relocGate_idx_congr {m : Nat} (wireMap : Fin m → Nat → Nat)
    {C : MultiOutputCircuit} {i₁ i₂ : Fin m} (hi : i₁ = i₂)
    {off₁ off₂ : Nat} (hoff : off₁ = off₂)
    {o₁ o₂ : Nat} (ho : o₁ = o₂) (h1 : o₁ < C.gates.length) (h2 : o₂ < C.gates.length) :
    relocGate (wireMap i₁) off₁ (C.gates[o₁]'h1) = relocGate (wireMap i₂) off₂ (C.gates[o₂]'h2) := by
  subst hi; subst hoff; subst ho; rfl

private theorem nwMultiCircuit_gates_getElem?_aux {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (hC : C.gates.length = 321) (q₂ : Nat)
    (hi₂ : q₂ / 321 < m) (ho₂ : q₂ % 321 < C.gates.length) :
    (nwMultiCircuit d wireMap C).gates[q₂]? =
      some (relocGate (wireMap ⟨q₂ / 321, hi₂⟩) ((q₂ / 321) * 321) (C.gates[q₂ % 321]'ho₂)) := by
  dsimp only [nwMultiCircuit]
  have ho₂_321 : q₂ % 321 < 321 := Nat.mod_lt q₂ (by omega)
  have hdiv_lt : q₂ < m * 321 := by
    have hbl := ProofComplexityGenerators.block_lt hi₂ ho₂_321
    have hd := Nat.div_add_mod q₂ 321
    omega
  have hlt : q₂ < m * C.gates.length := by rw [hC]; exact hdiv_lt
  have hq₂ : q₂ < (nwMultiGates wireMap C m).length := by rw [nwMultiGates_length]; exact hlt
  have hg := nwMultiGates_getElem wireMap C q₂ hlt (by rw [hC]; omega)
  dsimp only at hg
  rw [List.getElem?_eq_getElem hq₂, hg]
  have hdiv1 : q₂ / C.gates.length = q₂ / 321 := by rw [hC]
  have hmod1 : q₂ % C.gates.length = q₂ % 321 := by rw [hC]
  have h1_lt : q₂ % C.gates.length < C.gates.length := Nat.mod_lt q₂ (by rw [hC]; omega)
  exact congrArg some (relocGate_idx_congr wireMap (Fin.ext hdiv1) (by rw [hdiv1, hC]) hmod1 h1_lt ho₂)

private theorem nwAllFieldMod3Branch_gates_get (n q₂ : Nat)
    (hq₂ : q₂ < (nwAllFieldMod3Branch n).gates.length)
    (hi₂ : q₂ / 321 < 4 * (n + 8))
    (ho₂ : q₂ % 321 < (mod3MaskedBaseCircuit 8).gates.length) :
    (nwAllFieldMod3Branch n).gates.get ⟨q₂, hq₂⟩ =
      relocGate (mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨q₂ / 321, hi₂⟩)
        ((q₂ / 321) * 321) ((mod3MaskedBaseCircuit 8).gates[q₂ % 321]'ho₂) := by
  refine list_get_of_getElem?_eq_some hq₂ ?_
  dsimp only [nwAllFieldMod3Branch, nwMod3MaskedCircuit]
  exact nwMultiCircuit_gates_getElem?_aux (2 * (n + 8) + 4 * (n + 8))
    (mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8)
    (mod3MaskedBaseCircuit 8) mod3MaskedBaseCircuit_8_gates_len q₂ hi₂ ho₂

/-- Variable count of `tauCNF (nwAllFieldCircuit n) b`. -/
def allFieldTauVars (n : Nat) : Nat :=
  (nwAllFieldCircuit n).inLen + (nwAllFieldCircuit n).gates.length

private theorem allFieldTauVars_eq (n : Nat) :
    allFieldTauVars n =
      1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * (8 * (n + 8))) := by
  have hs := nwAllFieldCircuit_size n
  have hg1 : (nwAllFieldMod2Branch n).gates.length = 8 * (n + 8) * 57 := by
    dsimp only [nwAllFieldMod2Branch]
    have h := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.2
    rw [h, xorCircuit_8_gates_len]; ring
  have hg2 : (nwAllFieldMod3Branch n).gates.length = 4 * (n + 8) * 321 := by
    dsimp only [nwAllFieldMod3Branch]
    have h := (nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.2
    rw [h]
  rw [allFieldTauVars, hs.1, hs.2.2, hg1, hg2]; omega

private def allFieldSeedVar (n : Nat) (j : Fin (4 * (n + 8))) : Fin (allFieldTauVars n) :=
  ⟨1 + j.val, by rw [allFieldTauVars_eq]; omega⟩

private def allFieldG1GateVar (n : Nat) (q : Fin (8 * (n + 8))) (o : Nat) (ho : o < 57) :
    Fin (allFieldTauVars n) :=
  ⟨1 + 6 * (n + 8) + (q.val * 57 + o), by
    rw [allFieldTauVars_eq]
    have hbl := ProofComplexityGenerators.block_lt q.isLt ho
    omega⟩

private def allFieldG2GateVar (n : Nat) (i₂ : Fin (4 * (n + 8))) (o₂ : Nat) (ho₂ : o₂ < 321) :
    Fin (allFieldTauVars n) :=
  ⟨1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)), by
    rw [allFieldTauVars_eq]
    have hbl := ProofComplexityGenerators.block_lt i₂.isLt ho₂
    omega⟩

private def allFieldSelGateVar (n : Nat) : Fin (allFieldTauVars n) :=
  ⟨1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321), by
    rw [allFieldTauVars_eq]; omega⟩

private def allFieldMuxGateVar (n : Nat) (q : Fin (8 * (n + 8))) (r : Fin 7) :
    Fin (allFieldTauVars n) :=
  ⟨1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val), by
    rw [allFieldTauVars_eq]
    have hq := q.isLt
    have hr := r.isLt
    omega⟩

private def muxGateTargetVal (ov : Bool) (r : Fin 7) : Bool :=
  match r.val with
  | 0 => false
  | 1 => ov
  | 2 => false
  | 3 => !ov
  | 4 => true
  | 5 => !ov
  | _ => ov

private def g2BlameCols (n : Nat) (i₂ : Fin (4 * (n + 8))) : List (Fin (4 * (n + 8))) :=
  (List.range 17).filterMap fun idx =>
    let w := mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx
    if hw : w < 4 * (n + 8) then some ⟨w, hw⟩ else none

private theorem g2BlameCols_length_le (n : Nat) (i₂ : Fin (4 * (n + 8))) :
    (g2BlameCols n i₂).length ≤ 17 :=
  Nat.le_trans (List.length_filterMap_le _ _) (by simp)

private def allFieldG2Word {n : Nat} (a : Assignment (allFieldTauVars n))
    (i₂ : Fin (4 * (n + 8))) : Word :=
  (List.finRange 17).map fun idx : Fin 17 =>
    let w := mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val
    a ⟨1 + w, by
      have hlt : w < 2 * (n + 8) + 4 * (n + 8) := mod3MaskedWireMap_lt
        (explicitExpanderMat4x (n + 8)) (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
        i₂ idx.isLt
      rw [allFieldTauVars_eq]; omega⟩

private theorem allFieldG2Word_length {n : Nat} (a : Assignment (allFieldTauVars n))
    (i₂ : Fin (4 * (n + 8))) : (allFieldG2Word a i₂).length = 17 := by
  simp [allFieldG2Word]

private theorem allFieldG2Word_eq_of_not_in_blame {n : Nat}
    (a a' : Assignment (allFieldTauVars n)) {j : Fin (4 * (n + 8))}
    (hagree_other : ∀ v : Fin (allFieldTauVars n),
      v.val < 1 + 6 * (n + 8) → v ≠ allFieldSeedVar n j → a' v = a v)
    (i₂ : Fin (4 * (n + 8))) (hnin : j ∉ g2BlameCols n i₂) :
    allFieldG2Word a' i₂ = allFieldG2Word a i₂ := by
  dsimp only [allFieldG2Word]
  refine List.map_congr_left fun idx _ => ?_
  let w := mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val
  have hw_lt : w < 2 * (n + 8) + 4 * (n + 8) := mod3MaskedWireMap_lt
    (explicitExpanderMat4x (n + 8)) (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
    i₂ idx.isLt
  have hne : ⟨1 + w, by rw [allFieldTauVars_eq]; omega⟩ ≠ allFieldSeedVar n j := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [allFieldSeedVar] at hv
    have hw_eq : w = j.val := by omega
    have hw_small : w < 4 * (n + 8) := by have := j.isLt; omega
    have hmem : j ∈ g2BlameCols n i₂ := List.mem_filterMap.mpr ⟨idx.val, List.mem_range.mpr idx.isLt, by
      dsimp only [w] at hw_small hw_eq ⊢
      simp only [hw_small, ↓reduceDIte]
      exact congrArg some (Fin.ext hw_eq)⟩
    exact hnin hmem
  have hlt_in : (⟨1 + w, by rw [allFieldTauVars_eq]; omega⟩ : Fin (allFieldTauVars n)).val <
      1 + 6 * (n + 8) := by
    dsimp only; omega
  exact hagree_other _ hlt_in hne

private def allFieldSeedOf (n : Nat) (a : Assignment (allFieldTauVars n)) :
    Fin (4 * (n + 8)) → Bool :=
  fun j => a (allFieldSeedVar n j)

private def allFieldValid (n : Nat) (a : Assignment (allFieldTauVars n)) : Prop :=
  a ⟨0, by rw [allFieldTauVars_eq]; omega⟩ = true ∧
  a (allFieldSelGateVar n) = true ∧
  (∀ (i₂ : Fin (4 * (n + 8))) (o₂ : Nat) (ho₂ : o₂ < 321),
    a (allFieldG2GateVar n i₂ o₂ ho₂) =
      evalPureAt (mod3MaskedBaseCircuit 8).gates (allFieldG2Word a i₂) o₂) ∧
  (∀ (q : Fin (8 * (n + 8))) (r : Fin 7),
    a (allFieldMuxGateVar n q r) =
      muxGateTargetVal (a (allFieldG1GateVar n q 56 (by decide))) r)

private def allFieldRowSatOf (n : Nat) (A₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Fin (2 * (4 * (n + 8)))) (a : Assignment (allFieldTauVars n)) : Prop :=
  let vals := evalGates emptyOracle
    (nwRestrict 8 (matrixSetSystem A₁) (allFieldSeedOf n a) q.val) (xorCircuit 8).gates []
  (∀ (o : Nat) (ho : o < 57), a (allFieldG1GateVar n ⟨q.val, by omega⟩ o ho) = lookup vals o) ∧
  lookup vals 56 = bv q

private abbrev allFieldRowSat (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Fin (2 * (4 * (n + 8)))) (a : Assignment (allFieldTauVars n)) : Prop :=
  allFieldRowSatOf n (explicitExpanderMat (4 * (n + 8))) bv q a

private theorem relocGate_comp (f₁ f₂ : Nat → Nat) (o₁ o₂ : Nat) (g : OracleCircuit.Gate) :
    relocGate f₁ o₁ (relocGate f₂ o₂ g) = relocGate (fun idx => f₁ (f₂ idx)) (o₁ + o₂) g := by
  cases g <;> simp [relocGate, Nat.add_assoc]

private theorem gateClauses_reloc_eval_gen {N : Nat} (G : MultiOutputCircuit) (b : Word)
    (a : Assignment N) (C_inLen : Nat) (C_gates : List OracleCircuit.Gate)
    (hCwf : ∀ i (hi : i < C_gates.length), (C_gates[i]'hi).valid C_inLen i = true)
    (hCpure : ∀ g ∈ C_gates, isPureGate g = true)
    (wMap : Nat → Nat) (baseOff : Nat) (q o : Nat) (hq_eq : q = baseOff + o)
    (ho : o < C_gates.length) (w : Word)
    (hvar_q : varVal a (genIdx G (constStudent b) 0 q) = evalPureAt C_gates w o)
    (hin : ∀ idx : Nat, idx < C_inLen →
      varVal a (genInIdx N G (constStudent b) 0 (wMap idx)) = lookup w idx)
    (href : ∀ t : Nat, t < o →
      (decide (baseOff + t < q) && varVal a (genIdx G (constStudent b) 0 (baseOff + t))) =
      (decide (t < o) && evalPureAt C_gates w t)) :
    (gateClauses N (genInIdx N G (constStudent b) 0) (genIdx G (constStudent b) 0)
      q (relocGate wMap baseOff (C_gates[o]'ho))).eval a = true := by
  subst hq_eq
  rw [gateClauses_eval, beq_iff_eq, hvar_q]
  unfold evalPureAt
  have hcons := evalGates_consistent_acc w C_gates [] o ho
  rw [List.length_nil, Nat.zero_add] at hcons
  rw [hcons]
  have hgv := hCwf o ho
  have hgp := hCpure _ (List.getElem_mem ho)
  revert hgv hgp
  cases C_gates[o]'ho with
  | falsum => intro _ _; rfl
  | verum => intro _ _; rfl
  | input idx =>
      intro hgv _
      dsimp only [relocGate, gateSem]
      exact (hin idx (of_decide_eq_true hgv)).symm
  | neg u =>
      intro hgv _
      dsimp only [relocGate, gateSem]
      rw [href u (of_decide_eq_true hgv)]
      rfl
  | conj u v =>
      intro hgv _
      simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [relocGate, gateSem]
      rw [href u hgv.1, href v hgv.2]
      rfl
  | oracle _ => intro _ hgp; cases hgp

private theorem muxLayerGates_getElem? (g₁ g₂ : Nat) (outs₁ outs₂ : List Nat) (M idx : Nat)
    (hidx : idx < 7 * M) :
    let lay := muxLayerGates g₁ g₂ outs₁ outs₂ M
    lay[idx]? =
      let mg := muxGates (g₁ + g₂) (outs₁.getD (idx / 7) 0) (g₁ + outs₂.getD (idx / 7) 0)
        (g₁ + g₂ + 1 + 7 * (idx / 7))
      some (mg[idx % 7]'(by dsimp only [mg]; rw [muxGates_length]; exact Nat.mod_lt _ (by omega))) := by
  induction M with
  | zero => rw [Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
  | succ u ih =>
      by_cases hlt : idx < 7 * u
      · have hlen_u : (muxLayerGates g₁ g₂ outs₁ outs₂ u).length = 7 * u :=
          muxLayerGates_length _ _ _ _ u
        let layU := muxLayerGates g₁ g₂ outs₁ outs₂ u
        let mgU := muxGates (g₁ + g₂) (outs₁.getD u 0) (g₁ + outs₂.getD u 0) (g₁ + g₂ + 1 + 7 * u)
        let layU1 := layU ++ mgU
        change layU1[idx]? = _
        dsimp only [layU1]
        rw [List.getElem?_append_left (by dsimp only [layU]; rw [hlen_u]; exact hlt)]
        exact ih hlt
      · have hlen_u : (muxLayerGates g₁ g₂ outs₁ outs₂ u).length = 7 * u :=
          muxLayerGates_length _ _ _ _ u
        have hdiv_u : idx / 7 = u := by
          have h1 : u ≤ idx / 7 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h2 : idx / 7 < u + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ] at hidx; omega)
          omega
        have har : idx - 7 * u = idx % 7 := by
          have := Nat.div_add_mod idx 7
          rw [hdiv_u] at this; omega
        let layU := muxLayerGates g₁ g₂ outs₁ outs₂ u
        let mgU := muxGates (g₁ + g₂) (outs₁.getD u 0) (g₁ + outs₂.getD u 0) (g₁ + g₂ + 1 + 7 * u)
        let layU1 := layU ++ mgU
        change layU1[idx]? = _
        dsimp only [layU1]
        rw [List.getElem?_append_right (by dsimp only [layU]; rw [hlen_u]; omega), hlen_u, har]
        rw [List.getElem?_eq_getElem (by dsimp only [mgU]; rw [muxGates_length]; exact Nat.mod_lt _ (by omega))]
        exact congrArg (fun k =>
          let mgK := muxGates (g₁ + g₂) (outs₁.getD k 0) (g₁ + outs₂.getD k 0) (g₁ + g₂ + 1 + 7 * k)
          some (mgK[idx % 7]'(by dsimp only [mgK]; rw [muxGates_length]; exact Nat.mod_lt _ (by omega))))
          hdiv_u.symm

private theorem muxMultiCircuit_gate_get_aux (K M : Nat) (G₁ G₂ : MultiOutputCircuit)
    (hm1 : G₁.outputs.length = M) (hm2 : G₂.outputs.length = M)
    (q : Nat) (hq : q < (muxMultiCircuit K G₁ G₂).gates.length) :
    let G := muxMultiCircuit K G₁ G₂
    let g₁ := G₁.gates.length
    let g₂ := G₂.gates.length
    G.gates.get ⟨q, hq⟩ =
      if h1 : q < g₁ then
        relocGate (muxInputMap K G₁.inLen) 0 (G₁.gates.get ⟨q, h1⟩)
      else if h2 : q < g₁ + g₂ then
        relocGate (muxInputMap K G₂.inLen) g₁ (G₂.gates.get ⟨q - g₁, by omega⟩)
      else if q = g₁ + g₂ then
        .input 0
      else
        let t := (q - (g₁ + g₂ + 1)) / 7
        let r := (q - (g₁ + g₂ + 1)) % 7
        have hr : r < 7 := Nat.mod_lt _ (by omega)
        let mg := muxGates (g₁ + g₂) (G₁.outputs.getD t 0) (g₁ + G₂.outputs.getD t 0)
          (g₁ + g₂ + 1 + 7 * t)
        mg[r]'(by simp [mg]; exact hr) := by
  dsimp only
  let g₁ := G₁.gates.length
  let g₂ := G₂.gates.length
  let p1 := G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)
  let p2 := G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁)
  let p12 := p1 ++ p2
  let p12s := p12 ++ [.input 0]
  let ml := muxLayerGates g₁ g₂ G₁.outputs G₂.outputs M
  let allGs := p12s ++ ml
  have hp1 : p1.length = g₁ := by dsimp only [p1, g₁]; rw [List.length_map]
  have hp2 : p2.length = g₂ := by dsimp only [p2, g₂]; rw [List.length_map]
  have hp12s : p12s.length = g₁ + g₂ + 1 := by simp [p12s, p12, hp1, hp2]; omega
  have hml : ml.length = 7 * M := muxLayerGates_length _ _ _ _ M
  have hgates_eq : (muxMultiCircuit K G₁ G₂).gates = allGs := by
    dsimp only [muxMultiCircuit, allGs, p12s, p12, p1, p2, ml, g₁, g₂]
    rw [hm1]
  refine list_get_of_getElem?_eq_some hq ?_
  rw [hgates_eq]
  by_cases h1 : q < G₁.gates.length
  · simp only [eq_true h1, ↓reduceDIte]
    have hq1 : q < p1.length := by rw [hp1]; exact h1
    have hq12 : q < p12.length := by dsimp only [p12]; rw [List.length_append]; omega
    have hq12s : q < p12s.length := by dsimp only [p12s]; rw [List.length_append]; omega
    dsimp only [allGs, p12s, p12]
    rw [List.getElem?_append_left hq12s, List.getElem?_append_left hq12,
      List.getElem?_append_left hq1, List.getElem?_eq_getElem hq1]
    dsimp only [p1]
    rw [List.getElem_map, List.get_eq_getElem]
  · simp only [eq_false h1, ↓reduceDIte]
    by_cases h2 : q < G₁.gates.length + G₂.gates.length
    · simp only [eq_true h2, ↓reduceDIte]
      have hq2 : q - g₁ < p2.length := by rw [hp2]; dsimp only [g₁, g₂] at *; omega
      have hq12 : q < p12.length := by
        dsimp only [p12]; rw [List.length_append, hp1, hp2]; dsimp only [g₁, g₂]; omega
      have hq12s : q < p12s.length := by dsimp only [p12s]; rw [List.length_append]; omega
      dsimp only [allGs, p12s, p12]
      rw [List.getElem?_append_left hq12s, List.getElem?_append_left hq12,
        List.getElem?_append_right (by rw [hp1]; dsimp only [g₁] at *; omega), hp1,
        List.getElem?_eq_getElem hq2]
      dsimp only [p2]
      rw [List.getElem_map, List.get_eq_getElem]
    · simp only [eq_false h2, ↓reduceDIte]
      by_cases h3 : q = G₁.gates.length + G₂.gates.length
      · simp only [eq_true h3, ↓reduceIte]
        have hq12s : g₁ + g₂ < p12s.length := by rw [hp12s]; omega
        dsimp only [allGs, p12s, p12]
        have hq12s' : G₁.gates.length + G₂.gates.length < p12s.length := hq12s
        rw [List.getElem?_append_left (by rw [h3]; exact hq12s'),
          List.getElem?_append_right (by rw [List.length_append, hp1, hp2]; dsimp only [g₁, g₂]; omega),
          List.length_append, hp1, hp2, h3]
        dsimp only [g₁, g₂]
        rw [Nat.sub_self]
        rfl
      · simp only [eq_false h3, ↓reduceIte]
        let q3 := q - (g₁ + g₂ + 1)
        have hq3_lt : q3 < 7 * M := by
          have hlen_all : (muxMultiCircuit K G₁ G₂).gates.length = g₁ + g₂ + 1 + 7 * M := by
            rw [hgates_eq]; dsimp only [allGs]; rw [List.length_append, hp12s, hml]
          dsimp only [g₁, g₂] at *; omega
        dsimp only [allGs]
        rw [List.getElem?_append_right (by rw [hp12s]; dsimp only [g₁, g₂] at *; omega), hp12s]
        exact muxLayerGates_getElem? g₁ g₂ G₁.outputs G₂.outputs M q3 hq3_lt

private theorem allFieldMod2Branch_gates_len (n : Nat) :
    (nwAllFieldMod2Branch n).gates.length = 8 * (n + 8) * 57 := by
  dsimp only [nwAllFieldMod2Branch]
  rw [(nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.2, xorCircuit_8_gates_len]; ring

private theorem allFieldMod3Branch_gates_len (n : Nat) :
    (nwAllFieldMod3Branch n).gates.length = 4 * (n + 8) * 321 := by
  dsimp only [nwAllFieldMod3Branch]
  rw [(nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.2,
    show 2 + 38 * 8 + 15 = 321 by norm_num]

private theorem allFieldCircuit_gate_get (n : Nat) (q : Nat)
    (hq : q < (nwAllFieldCircuit n).gates.length) :
    let G := nwAllFieldCircuit n
    let G₁ := nwAllFieldMod2Branch n
    let G₂ := nwAllFieldMod3Branch n
    let g₁ := G₁.gates.length
    let g₂ := G₂.gates.length
    let K := 6 * (n + 8)
    G.gates.get ⟨q, hq⟩ =
      if h1 : q < g₁ then
        relocGate (muxInputMap K (4 * (n + 8))) 0 (G₁.gates.get ⟨q, h1⟩)
      else if h2 : q < g₁ + g₂ then
        relocGate (muxInputMap K K) g₁ (G₂.gates.get ⟨q - g₁, by omega⟩)
      else if q = g₁ + g₂ then
        .input 0
      else
        let t := (q - (g₁ + g₂ + 1)) / 7
        let r := (q - (g₁ + g₂ + 1)) % 7
        have hr : r < 7 := Nat.mod_lt _ (by omega)
        let mg := muxGates (g₁ + g₂) (G₁.outputs.getD t 0) (g₁ + G₂.outputs.getD t 0)
          (g₁ + g₂ + 1 + 7 * t)
        mg[r]'(by simp [mg]; exact hr) := by
  have hm1 : (nwAllFieldMod2Branch n).outputs.length = 8 * (n + 8) := by
    dsimp only [nwAllFieldMod2Branch]; rw [(nwXorCircuit_size 8 _).2.1]; ring
  have hm2 : (nwAllFieldMod3Branch n).outputs.length = 8 * (n + 8) := by
    dsimp only [nwAllFieldMod3Branch]; rw [(nwMod3MaskedCircuit_size 8 _).2.1]; ring
  have hg1_in : (nwAllFieldMod2Branch n).inLen = 4 * (n + 8) := by
    dsimp only [nwAllFieldMod2Branch]; rw [(nwXorCircuit_size 8 _).1]
  have hg2_in : (nwAllFieldMod3Branch n).inLen = 6 * (n + 8) := by
    dsimp only [nwAllFieldMod3Branch]; rw [(nwMod3MaskedCircuit_size 8 _).1]; ring
  have heq := muxMultiCircuit_gate_get_aux (6 * (n + 8)) (8 * (n + 8))
    (nwAllFieldMod2Branch n) (nwAllFieldMod3Branch n) hm1 hm2 q hq
  dsimp only at heq
  rw [hg1_in, hg2_in] at heq
  exact heq

private theorem relocGate_list_get_congr (f : Nat → Nat) (off₁ off₂ : Nat) (hoff : off₁ = off₂)
    (xs : List OracleCircuit.Gate) {i₁ i₂ : Nat} (hi : i₁ = i₂)
    (h1 : i₁ < xs.length) (h2 : i₂ < xs.length) :
    relocGate f off₁ (xs.get ⟨i₁, h1⟩) = relocGate f off₂ (xs.get ⟨i₂, h2⟩) := by
  subst hoff; subst hi; rfl

private theorem allFieldCircuit_gate_get_g1 (n q : Nat)
    (hq : q < (nwAllFieldCircuit n).gates.length) (h1 : q < 8 * (n + 8) * 57) :
    (nwAllFieldCircuit n).gates.get ⟨q, hq⟩ =
      relocGate (muxInputMap (6 * (n + 8)) (4 * (n + 8))) 0
        ((nwAllFieldMod2Branch n).gates.get ⟨q, by rw [allFieldMod2Branch_gates_len]; exact h1⟩) := by
  have heq := allFieldCircuit_gate_get n q hq
  have h1' : q < (nwAllFieldMod2Branch n).gates.length := by
    rw [allFieldMod2Branch_gates_len]; exact h1
  dsimp only at heq
  simp only [eq_true h1', ↓reduceDIte] at heq
  exact heq

private theorem allFieldCircuit_gate_get_g2 (n q : Nat)
    (hq : q < (nwAllFieldCircuit n).gates.length)
    (h1 : ¬ q < 8 * (n + 8) * 57)
    (h2 : q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321) :
    (nwAllFieldCircuit n).gates.get ⟨q, hq⟩ =
      relocGate (muxInputMap (6 * (n + 8)) (6 * (n + 8))) (8 * (n + 8) * 57)
        ((nwAllFieldMod3Branch n).gates.get ⟨q - 8 * (n + 8) * 57, by
          rw [allFieldMod3Branch_gates_len]; omega⟩) := by
  have heq := allFieldCircuit_gate_get n q hq
  have hg1 := allFieldMod2Branch_gates_len n
  have hg2 := allFieldMod3Branch_gates_len n
  have h1' : ¬ q < (nwAllFieldMod2Branch n).gates.length := by omega
  have h2' : q < (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length := by
    omega
  dsimp only at heq
  simp only [eq_false h1', eq_true h2', ↓reduceDIte] at heq
  exact heq.trans (relocGate_list_get_congr (muxInputMap (6 * (n + 8)) (6 * (n + 8)))
    (nwAllFieldMod2Branch n).gates.length (8 * (n + 8) * 57) hg1
    (nwAllFieldMod3Branch n).gates (by omega) _ _)

private theorem allFieldCircuit_gate_get_sel (n q : Nat)
    (hq : q < (nwAllFieldCircuit n).gates.length)
    (_h1 : ¬ q < 8 * (n + 8) * 57)
    (_h2 : ¬ q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (h3 : q = 8 * (n + 8) * 57 + 4 * (n + 8) * 321) :
    (nwAllFieldCircuit n).gates.get ⟨q, hq⟩ = .input 0 := by
  have heq := allFieldCircuit_gate_get n q hq
  have hg1 := allFieldMod2Branch_gates_len n
  have hg2 := allFieldMod3Branch_gates_len n
  have h1' : ¬ q < (nwAllFieldMod2Branch n).gates.length := by omega
  have h2' : ¬ q < (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length := by
    omega
  have h3' : q = (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length := by
    omega
  dsimp only at heq
  simp only [eq_false h1', eq_false h2', eq_true h3', ↓reduceDIte, ↓reduceIte] at heq
  exact heq

private def muxGatesGet (sel a b base : Nat) (r : Fin 7) : OracleCircuit.Gate :=
  match r.val with
  | 0 => .neg sel
  | 1 => .conj sel a
  | 2 => .conj base b
  | 3 => .neg (base + 1)
  | 4 => .neg (base + 2)
  | 5 => .conj (base + 3) (base + 4)
  | _ => .neg (base + 5)

private theorem muxGatesGet_eq (sel a b base : Nat) (r : Fin 7) :
    let mg := muxGates sel a b base
    mg[r.val]'(by dsimp only [mg]; rw [muxGates_length]; exact r.isLt) =
      muxGatesGet sel a b base r := by
  rcases r with ⟨r, hr⟩
  interval_cases r <;> rfl

private theorem allFieldCircuit_gate_get_mux (n q : Nat)
    (hq : q < (nwAllFieldCircuit n).gates.length)
    (_h1 : ¬ q < 8 * (n + 8) * 57)
    (_h2 : ¬ q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (h3 : q ≠ 8 * (n + 8) * 57 + 4 * (n + 8) * 321) :
    let g₁ := 8 * (n + 8) * 57
    let g₂ := 4 * (n + 8) * 321
    let t := (q - (g₁ + g₂ + 1)) / 7
    let r := (q - (g₁ + g₂ + 1)) % 7
    have hr : r < 7 := Nat.mod_lt _ (by omega)
    (nwAllFieldCircuit n).gates.get ⟨q, hq⟩ =
      muxGatesGet (g₁ + g₂) ((nwAllFieldMod2Branch n).outputs.getD t 0)
        (g₁ + (nwAllFieldMod3Branch n).outputs.getD t 0) (g₁ + g₂ + 1 + 7 * t) ⟨r, hr⟩ := by
  have heq := allFieldCircuit_gate_get n q hq
  have hg1 := allFieldMod2Branch_gates_len n
  have hg2 := allFieldMod3Branch_gates_len n
  have h1' : ¬ q < (nwAllFieldMod2Branch n).gates.length := by omega
  have h2' : ¬ q < (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length := by
    omega
  have h3' : q ≠ (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length := by
    omega
  dsimp only at heq
  simp only [eq_false h1', eq_false h2', eq_false h3', ↓reduceDIte, ↓reduceIte] at heq
  rw [heq, hg1, hg2]
  exact muxGatesGet_eq _ _ _ _
    ⟨(q - (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1)) % 7, Nat.mod_lt _ (by omega)⟩

private theorem gatesCNF_mem_split_get {N : Nat} (inIdx gateIdx : Nat → Nat)
    (gs : List OracleCircuit.Gate) (j : Nat) {c : Clause N}
    (hc : c ∈ gatesCNF N inIdx gateIdx j gs) :
    ∃ (k : Nat) (hk : k < gs.length), c ∈ gateClauses N inIdx gateIdx (j + k) (gs.get ⟨k, hk⟩) := by
  obtain ⟨k, hk, hmem⟩ := gatesCNF_mem_split inIdx gateIdx gs j hc
  exact ⟨k, hk, by rwa [List.get_eq_getElem]⟩

private theorem outClauses_mem_split_get {N : Nat} (G : MultiOutputCircuit) (St : Student) (i : Nat)
    (os : List Nat) (j : Nat) {c : Clause N} (hc : c ∈ outClauses N G St i j os) :
    ∃ (t : Nat) (ht : t < os.length),
      c ∈ termsToClauses [refTerm N (genIdx G St i) G.gates.length (os.get ⟨t, ht⟩) false,
            wireTerm N G St i (St.move i (j + t)) true] ∨
      c ∈ termsToClauses [refTerm N (genIdx G St i) G.gates.length (os.get ⟨t, ht⟩) true,
            wireTerm N G St i (St.move i (j + t)) false] := by
  obtain ⟨t, ht, hmem⟩ := outClauses_mem_split G St i os j hc
  refine ⟨t, ht, ?_⟩
  rw [List.get_eq_getElem]
  exact hmem

private theorem allField_axiom_g1 (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Nat) (hq : q < (nwAllFieldCircuit n).gates.length) (h1 : q < 8 * (n + 8) * 57)
    (cl : Clause (allFieldTauVars n))
    (hcl_q : cl ∈ gateClauses (allFieldTauVars n)
      (genInIdx (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      q ((nwAllFieldCircuit n).gates.get ⟨q, hq⟩)) :
    ∃ i : Fin (2 * (4 * (n + 8))),
      ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [i] cl := by
  let b := finVecToWord bv
  let G := nwAllFieldCircuit n
  let K := 6 * (n + 8)
  let M := 8 * (n + 8)
  let N := allFieldTauVars n
  have hN : G.inLen + G.gates.length = N := rfl
  have hK_eq : G.inLen = 1 + K := by have h := (nwAllFieldCircuit_size n).1; dsimp only [G, K]; omega
  let iVal := q / 57
  let oVal := q % 57
  have hi_lt : iVal < 2 * (4 * (n + 8)) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega : q < M * 57) (by ring))
  have hi_M : iVal < M := by omega
  have ho_lt : oVal < 57 := Nat.mod_lt q (by omega)
  have hq_eq : iVal * 57 + oVal = q := by
    dsimp only [iVal, oVal]; rw [Nat.mul_comm]; exact Nat.div_add_mod q 57
  refine ⟨⟨iVal, hi_lt⟩, fun a _ ha => ?_⟩
  obtain ⟨hblk, _⟩ := ha ⟨iVal, hi_lt⟩ List.mem_cons_self
  have hsat_gc : (gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) q (G.gates.get ⟨q, hq⟩)).eval a = true := by
    rw [allFieldCircuit_gate_get_g1 n q hq h1]
    have hCwf := xorCircuit_wf 8
    have hCpure := xorCircuit_pure 8
    have hC_len : (xorCircuit 8).gates.length = 57 := xorCircuit_8_gates_len
    have ho_c : oVal < (xorCircuit 8).gates.length := by rw [hC_len]; exact ho_lt
    have hg1_get := nwAllFieldMod2Branch_gates_get n q (by rw [allFieldMod2Branch_gates_len]; exact h1)
      (by omega) ho_c
    rw [hg1_get, relocGate_comp, Nat.zero_add]
    let A₁ := explicitExpanderMat (4 * (n + 8))
    let w₁ := nwRestrict 8 (matrixSetSystem A₁) (allFieldSeedOf n a) iVal
    have hvar_q : varVal a (genIdx G (constStudent b) 0 q) = evalPureAt (xorCircuit 8).gates w₁ oVal := by
      dsimp only [genIdx, constStudent, varVal, evalPureAt, w₁]
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + q < N := by rw [← hN, hK_eq]; exact Nat.add_lt_add_left hq _
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldG1GateVar n ⟨iVal, hi_M⟩ oVal ho_lt :=
          Fin.ext (by dsimp only [allFieldG1GateVar]; omega)
        rw [hfin]
        exact hblk oVal ho_lt
      · exfalso; exact hv_lt hltN
    have hin_eq : ∀ idx : Nat, idx < (xorCircuit 8).varCount →
        varVal a (genInIdx N G (constStudent b) 0
          (muxInputMap K (4 * (n + 8)) (nwInputMap 8 (matrixSetSystem A₁) iVal idx))) =
        lookup w₁ idx := by
      intro idx _
      rw [← lookup_nwInputMap 8 (matrixSetSystem A₁) (allFieldSeedOf n a) hi_lt idx]
      by_cases hlt : nwInputMap 8 (matrixSetSystem A₁) iVal idx < 4 * (n + 8)
      · simp only [muxInputMap, hlt, ↓reduceIte]
        have hlt1 : nwInputMap 8 (matrixSetSystem A₁) iVal idx + 1 < G.inLen := by rw [hK_eq]; omega
        dsimp only [genInIdx]
        simp only [hlt1, Nat.zero_mul, Nat.zero_add, ↓reduceIte]
        have hltN : nwInputMap 8 (matrixSetSystem A₁) iVal idx + 1 < N := by rw [← hN, hK_eq]; omega
        dsimp only [varVal]
        split_ifs with hv_lt
        · have hfin : (⟨_, hv_lt⟩ : Fin N) =
              allFieldSeedVar n ⟨nwInputMap 8 (matrixSetSystem A₁) iVal idx, hlt⟩ :=
            Fin.ext (by dsimp [allFieldSeedVar]; omega)
          rw [hfin]
          exact (lookup_finVecToWord (allFieldSeedOf n a)
            ⟨nwInputMap 8 (matrixSetSystem A₁) iVal idx, hlt⟩).symm
        · exfalso; exact hv_lt hltN
      · simp only [muxInputMap, hlt, ↓reduceIte]
        have hlt1 : ¬ 1 + K < G.inLen := by rw [hK_eq]; omega
        dsimp only [genInIdx]
        simp only [eq_false hlt1, ↓reduceIte]
        have hge : (finVecToWord (allFieldSeedOf n a)).length ≤
            nwInputMap 8 (matrixSetSystem A₁) iVal idx := by
          rw [finVecToWord_length]; exact Nat.le_of_not_lt hlt
        exact (varVal_self a).trans (lookup_of_le hge).symm
    have href_eq : ∀ t : Nat, t < oVal →
        (decide (iVal * 57 + t < q) && varVal a (genIdx G (constStudent b) 0 (iVal * 57 + t))) =
        (decide (t < oVal) && evalPureAt (xorCircuit 8).gates w₁ t) := by
      intro t ht
      have hltq : iVal * 57 + t < q := by omega
      have ht57 : t < 57 := Nat.lt_trans ht ho_lt
      simp only [hltq, ht, decide_true, Bool.true_and, genIdx, constStudent,
        List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + (iVal * 57 + t) < N := by
        rw [← hN, hK_eq]; exact Nat.add_lt_add_left (lt_trans hltq hq) _
      dsimp only [varVal]
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldG1GateVar n ⟨iVal, hi_M⟩ t ht57 :=
          Fin.ext rfl
        rw [hfin]
        exact hblk t ht57
      · exfalso; exact hv_lt hltN
    exact gateClauses_reloc_eval_gen G b a (xorCircuit 8).varCount (xorCircuit 8).gates
      (fun i hi => hCwf.2 ⟨i, hi⟩) hCpure
      (fun idx => muxInputMap K (4 * (n + 8)) (nwInputMap 8 (matrixSetSystem A₁) iVal idx))
      (iVal * 57) q oVal hq_eq.symm ho_c w₁ hvar_q hin_eq href_eq
  exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q

private theorem allField_axiom_g2 (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Nat) (hq : q < (nwAllFieldCircuit n).gates.length)
    (h1 : ¬ q < 8 * (n + 8) * 57) (h2 : q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (cl : Clause (allFieldTauVars n))
    (hcl_q : cl ∈ gateClauses (allFieldTauVars n)
      (genInIdx (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      q ((nwAllFieldCircuit n).gates.get ⟨q, hq⟩)) :
    ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [] cl := by
  let b := finVecToWord bv
  let G := nwAllFieldCircuit n
  let g₁ := 8 * (n + 8) * 57
  let K := 6 * (n + 8)
  let N := allFieldTauVars n
  have hN : G.inLen + G.gates.length = N := rfl
  have hK_eq : G.inLen = 1 + K := by have h := (nwAllFieldCircuit_size n).1; dsimp only [G, K]; omega
  intro a hval _
  have hsat_gc : (gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) q (G.gates.get ⟨q, hq⟩)).eval a = true := by
    rw [allFieldCircuit_gate_get_g2 n q hq h1 h2]
    let q₂ := q - g₁
    have hq₂ : q₂ < 4 * (n + 8) * 321 := by dsimp only [q₂, g₁]; omega
    let i₂ := q₂ / 321
    let o₂ := q₂ % 321
    have hi₂ : i₂ < 4 * (n + 8) :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq₂ (Nat.mul_comm _ _))
    have ho₂ : o₂ < 321 := Nat.mod_lt q₂ (by omega)
    have hq₂_eq : q = (g₁ + i₂ * 321) + o₂ := by
      have hd := Nat.div_add_mod q₂ 321
      dsimp only [i₂, o₂, q₂, g₁] at hd ⊢; omega
    have ho₂_len : o₂ < (mod3MaskedBaseCircuit 8).gates.length := by
      rw [mod3MaskedBaseCircuit_8_gates_len]; exact ho₂
    have hG2_get := nwAllFieldMod3Branch_gates_get n q₂
      (by rw [allFieldMod3Branch_gates_len]; exact hq₂) hi₂ ho₂_len
    rw [hG2_get, relocGate_comp]
    let w₂ := allFieldG2Word a ⟨i₂, hi₂⟩
    have hvar_q : varVal a (genIdx G (constStudent b) 0 q) =
        evalPureAt (mod3MaskedBaseCircuit 8).gates w₂ o₂ := by
      dsimp only [genIdx, constStudent, varVal]
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + q < N := by rw [← hN, hK_eq]; exact Nat.add_lt_add_left hq _
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldG2GateVar n ⟨i₂, hi₂⟩ o₂ ho₂ := by
          have hd := Nat.div_add_mod q₂ 321
          exact Fin.ext (by dsimp [allFieldG2GateVar, i₂, o₂, q₂, g₁] at hd ⊢; omega)
        rw [hfin]
        exact hval.2.2.1 ⟨i₂, hi₂⟩ o₂ ho₂
      · exfalso; exact hv_lt hltN
    have hw₂_wf := mod3MaskedBaseCircuit_wf 8
    have hin_eq : ∀ idx : Nat, idx < (mod3MaskedBaseCircuit 8).inLen →
        varVal a (genInIdx N G (constStudent b) 0 (muxInputMap K K
          (mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx))) =
        lookup w₂ idx := by
      intro idx hidx_in
      have hidx : idx < 17 := hidx_in
      have hmlt : mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx < K := by
        have h := mod3MaskedWireMap_lt (explicitExpanderMat4x (n + 8))
          (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega)) ⟨i₂, hi₂⟩ hidx
        dsimp only [K]; omega
      simp only [muxInputMap, hmlt, ↓reduceIte]
      have hlt_in : mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx + 1 <
          G.inLen := by rw [hK_eq]; omega
      dsimp only [genInIdx]
      simp only [hlt_in, Nat.zero_mul, Nat.zero_add, ↓reduceIte]
      have hltN : mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx + 1 < N := by
        rw [← hN, hK_eq]; omega
      dsimp only [varVal]
      split_ifs with hv_lt
      · have hlen_w : idx < w₂.length := by rw [allFieldG2Word_length]; exact hidx
        rw [lookup_eq_getElem hlen_w]
        have hopt : w₂[idx]? =
            some (a ⟨1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx, by
              have := mod3MaskedWireMap_lt (explicitExpanderMat4x (n + 8))
                (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega)) ⟨i₂, hi₂⟩ hidx
              rw [allFieldTauVars_eq]; omega⟩) := by
          dsimp only [w₂, allFieldG2Word]
          rw [List.getElem?_map,
            List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hidx),
            List.getElem_finRange, Option.map_some]
          rfl
        have hget_eq := Option.some.inj ((List.getElem?_eq_getElem hlen_w).symm.trans hopt)
        rw [hget_eq]
        exact congrArg a (Fin.ext (Nat.add_comm _ _))
      · exfalso; exact hv_lt hltN
    have href_eq : ∀ t : Nat, t < o₂ →
        (decide (g₁ + i₂ * 321 + t < q) &&
          varVal a (genIdx G (constStudent b) 0 (g₁ + i₂ * 321 + t))) =
        (decide (t < o₂) && evalPureAt (mod3MaskedBaseCircuit 8).gates w₂ t) := by
      intro t ht
      have hltq : g₁ + i₂ * 321 + t < q := by omega
      have ht321 : t < 321 := Nat.lt_trans ht ho₂
      simp only [hltq, ht, decide_true, Bool.true_and, genIdx, constStudent,
        List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + (g₁ + i₂ * 321 + t) < N := by
        rw [← hN, hK_eq]; exact Nat.add_lt_add_left (lt_trans hltq hq) _
      dsimp only [varVal]
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldG2GateVar n ⟨i₂, hi₂⟩ t ht321 :=
          Fin.ext (by dsimp [allFieldG2GateVar, g₁]; omega)
        rw [hfin]
        exact hval.2.2.1 ⟨i₂, hi₂⟩ t ht321
      · exfalso; exact hv_lt hltN
    exact gateClauses_reloc_eval_gen G b a (mod3MaskedBaseCircuit 8).inLen
      (mod3MaskedBaseCircuit 8).gates (fun i hi => hw₂_wf.1 i hi)
      (mod3MaskedBaseCircuit_pure 8)
      (fun idx => muxInputMap K K
        (mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 ⟨i₂, hi₂⟩ idx))
      (g₁ + i₂ * 321) q o₂ hq₂_eq ho₂_len w₂ hvar_q hin_eq href_eq
  exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q

private theorem allField_axiom_sel (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Nat) (hq : q < (nwAllFieldCircuit n).gates.length)
    (h1 : ¬ q < 8 * (n + 8) * 57) (h2 : ¬ q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (h3 : q = 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (cl : Clause (allFieldTauVars n))
    (hcl_q : cl ∈ gateClauses (allFieldTauVars n)
      (genInIdx (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      q ((nwAllFieldCircuit n).gates.get ⟨q, hq⟩)) :
    ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [] cl := by
  let b := finVecToWord bv
  let G := nwAllFieldCircuit n
  let g₁ := 8 * (n + 8) * 57
  let g₂ := 4 * (n + 8) * 321
  let K := 6 * (n + 8)
  let N := allFieldTauVars n
  have hN : G.inLen + G.gates.length = N := rfl
  have hK_eq : G.inLen = 1 + K := by have h := (nwAllFieldCircuit_size n).1; dsimp only [G, K]; omega
  intro a hval _
  have hsat_gc : (gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) q (G.gates.get ⟨q, hq⟩)).eval a = true := by
    rw [gateClauses_eval, beq_iff_eq, allFieldCircuit_gate_get_sel n q hq h1 h2 h3]
    dsimp only [genIdx, genInIdx, constStudent, gateSem]
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
    have hlt0 : 0 < 1 + K := by omega
    have hltN0 : 0 < N := by dsimp only [N]; rw [allFieldTauVars_eq]; omega
    have hG_len : G.gates.length = g₁ + g₂ + 1 + 7 * (8 * (n + 8)) := by
      have hs := (nwAllFieldCircuit_size n).2.2
      rw [allFieldMod2Branch_gates_len, allFieldMod3Branch_gates_len] at hs
      exact hs
    have hltNs : 1 + K + (g₁ + g₂) < N := by rw [← hN, hK_eq, hG_len]; omega
    simp only [hlt0, ↓reduceIte]
    have hv_sel : varVal a (1 + K + q) = a (allFieldSelGateVar n) := by
      dsimp only [varVal]
      split_ifs with hv1
      · have hfin : (⟨_, hv1⟩ : Fin N) = allFieldSelGateVar n :=
          Fin.ext (by dsimp [allFieldSelGateVar]; rw [h3])
        rw [hfin]
      · exfalso; exact hv1 (by rw [h3]; exact hltNs)
    have hv_zero : varVal a 0 = a ⟨0, by rw [allFieldTauVars_eq]; omega⟩ := by
      dsimp only [varVal]
      split_ifs with hv2
      · rfl
      · exfalso; exact hv2 hltN0
    rw [hv_sel, hv_zero, hval.2.1, hval.1]
  exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q

private theorem allField_axiom_mux (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (q : Nat) (hq : q < (nwAllFieldCircuit n).gates.length)
    (h1 : ¬ q < 8 * (n + 8) * 57) (h2 : ¬ q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (h3 : q ≠ 8 * (n + 8) * 57 + 4 * (n + 8) * 321)
    (cl : Clause (allFieldTauVars n))
    (hcl_q : cl ∈ gateClauses (allFieldTauVars n)
      (genInIdx (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
      q ((nwAllFieldCircuit n).gates.get ⟨q, hq⟩)) :
    ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [] cl := by
  let b := finVecToWord bv
  let G := nwAllFieldCircuit n
  let g₁ := 8 * (n + 8) * 57
  let g₂ := 4 * (n + 8) * 321
  let K := 6 * (n + 8)
  let M := 8 * (n + 8)
  let N := allFieldTauVars n
  have hN : G.inLen + G.gates.length = N := rfl
  have hK_eq : G.inLen = 1 + K := by have h := (nwAllFieldCircuit_size n).1; dsimp only [G, K]; omega
  have hG_len : G.gates.length = g₁ + g₂ + 1 + 7 * M := by
    have hs := (nwAllFieldCircuit_size n).2.2
    rw [allFieldMod2Branch_gates_len, allFieldMod3Branch_gates_len] at hs
    exact hs
  intro a hval _
  have hsat_gc : (gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) q (G.gates.get ⟨q, hq⟩)).eval a = true := by
    rw [gateClauses_eval, beq_iff_eq, allFieldCircuit_gate_get_mux n q hq h1 h2 h3]
    let q₃ := q - (g₁ + g₂ + 1)
    let t := q₃ / 7
    let r := q₃ % 7
    have hq_ge : g₁ + g₂ + 1 ≤ q := by dsimp only [g₁, g₂]; omega
    have hq_lt_G : q < g₁ + g₂ + 1 + 7 * M := by rw [← hG_len]; exact hq
    have ht : t < M := by
      dsimp only [t, q₃]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hr : r < 7 := Nat.mod_lt q₃ (by omega)
    have hq_eq : q = g₁ + g₂ + 1 + 7 * t + r := by
      have hd := Nat.div_add_mod q₃ 7
      dsimp only [t, r, q₃] at *; omega
    have hmux_lhs : varVal a (genIdx G (constStudent b) 0 q) =
        muxGateTargetVal (a (allFieldG1GateVar n ⟨t, ht⟩ 56 (by decide))) ⟨r, hr⟩ := by
      dsimp only [genIdx, constStudent, varVal]
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + q < N := by rw [← hN, hK_eq]; exact Nat.add_lt_add_left hq _
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldMuxGateVar n ⟨t, ht⟩ ⟨r, hr⟩ :=
          Fin.ext (by dsimp [allFieldMuxGateVar, g₁, g₂]; omega)
        rw [hfin]
        exact hval.2.2.2 ⟨t, ht⟩ ⟨r, hr⟩
      · exfalso; exact hv_lt hltN
    have ho1_eq : (nwAllFieldMod2Branch n).outputs.getD t 0 = t * 57 + 56 := by
      rw [List.getD_eq_getElem?_getD]
      have ht_2m : t < 2 * (4 * (n + 8)) := by dsimp only [M] at ht; omega
      dsimp only [nwAllFieldMod2Branch, nwXorCircuit, nwCircuit]
      rw [List.getElem?_map, List.getElem?_range ht_2m, Option.map_some, Option.getD_some,
        xorCircuit_8_gates_len, xorCircuit_8_out]
    have hsel_v : (decide (g₁ + g₂ < q) && varVal a (genIdx G (constStudent b) 0 (g₁ + g₂))) = true := by
      have hltq : g₁ + g₂ < q := by omega
      dsimp only [genIdx, constStudent, varVal]
      simp only [hltq, decide_true, Bool.true_and, List.length_nil, Nat.zero_mul,
        Nat.zero_add, Nat.add_zero, hK_eq]
      have hltNs : 1 + K + (g₁ + g₂) < N := by rw [← hN, hK_eq, hG_len]; omega
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldSelGateVar n :=
          Fin.ext (by dsimp [allFieldSelGateVar, g₁, g₂])
        rw [hfin]; exact hval.2.1
      · exfalso; exact hv_lt hltNs
    have ha_o1 : (decide (t * 57 + 56 < q) &&
        varVal a (genIdx G (constStudent b) 0 (t * 57 + 56))) =
        a (allFieldG1GateVar n ⟨t, ht⟩ 56 (by decide)) := by
      have hltq : t * 57 + 56 < q := by
        have := ProofComplexityGenerators.block_lt ht (by omega : 56 < 57)
        omega
      dsimp only [genIdx, constStudent, varVal]
      simp only [hltq, decide_true, Bool.true_and, List.length_nil, Nat.zero_mul,
        Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + (t * 57 + 56) < N := by
        have := ProofComplexityGenerators.block_lt ht (by omega : 56 < 57)
        rw [← hN, hK_eq, hG_len]; omega
      split_ifs with hv_lt
      · congr 1
      · exfalso; exact hv_lt hltN
    have hbase_v : ∀ r' : Fin 7, r'.val < r →
        (decide (g₁ + g₂ + 1 + 7 * t + r'.val < q) &&
          varVal a (genIdx G (constStudent b) 0 (g₁ + g₂ + 1 + 7 * t + r'.val))) =
        muxGateTargetVal (a (allFieldG1GateVar n ⟨t, ht⟩ 56 (by decide))) r' := by
      intro r' hr'
      have hltq : g₁ + g₂ + 1 + 7 * t + r'.val < q := by omega
      dsimp only [genIdx, constStudent, varVal]
      simp only [hltq, decide_true, Bool.true_and, List.length_nil, Nat.zero_mul,
        Nat.zero_add, Nat.add_zero, hK_eq]
      have hltN : 1 + K + (g₁ + g₂ + 1 + 7 * t + r'.val) < N := by
        rw [← hN, hK_eq, hG_len]; have := r'.isLt; omega
      split_ifs with hv_lt
      · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldMuxGateVar n ⟨t, ht⟩ r' :=
          Fin.ext (by dsimp [allFieldMuxGateVar, g₁, g₂])
        rw [hfin]; exact hval.2.2.2 ⟨t, ht⟩ r'
      · exfalso; exact hv_lt hltN
    rw [hmux_lhs, ho1_eq]
    let rf : Fin 7 := ⟨r, hr⟩
    have hrf_k : ∀ (k : Nat) (hk : k < 7), r = k → rf = ⟨k, hk⟩ := fun _ _ h => Fin.ext h
    change muxGateTargetVal (a (allFieldG1GateVar n ⟨t, ht⟩ 56 _)) rf =
      gateSem (fun idx => varVal a (genInIdx N G (constStudent b) 0 idx))
        (fun u => decide (u < q) && varVal a (genIdx G (constStudent b) 0 u))
        (muxGatesGet (g₁ + g₂) (t * 57 + 56)
          (g₁ + (nwAllFieldMod3Branch n).outputs.getD t 0) (g₁ + g₂ + 1 + 7 * t) rf)
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hcases with hr_val | hr_val | hr_val | hr_val | hr_val | hr_val | hr_val
    · rw [hrf_k 0 (by decide) hr_val]
      change false = gateSem _ _ (.neg (g₁ + g₂))
      dsimp only [gateSem]
      rw [hsel_v]; rfl
    · rw [hrf_k 1 (by decide) hr_val]
      change a (allFieldG1GateVar n ⟨t, ht⟩ 56 _) = gateSem _ _ (.conj (g₁ + g₂) (t * 57 + 56))
      dsimp only [gateSem]
      rw [hsel_v, ha_o1]; simp
    · rw [hrf_k 2 (by decide) hr_val]
      change false = gateSem _ _
        (.conj (g₁ + g₂ + 1 + 7 * t) (g₁ + (nwAllFieldMod3Branch n).outputs.getD t 0))
      dsimp only [gateSem]
      have h0 := hbase_v ⟨0, by omega⟩ (by dsimp only; omega)
      dsimp only [muxGateTargetVal] at h0
      rw [Nat.add_zero] at h0
      rw [h0]; rfl
    · rw [hrf_k 3 (by decide) hr_val]
      change (!(a (allFieldG1GateVar n ⟨t, ht⟩ 56 _))) =
        gateSem _ _ (.neg (g₁ + g₂ + 1 + 7 * t + 1))
      dsimp only [gateSem]
      have h1v := hbase_v ⟨1, by omega⟩ (by dsimp only; omega)
      dsimp only [muxGateTargetVal] at h1v
      rw [h1v]; rfl
    · rw [hrf_k 4 (by decide) hr_val]
      change true = gateSem _ _ (.neg (g₁ + g₂ + 1 + 7 * t + 2))
      dsimp only [gateSem]
      have h2v := hbase_v ⟨2, by omega⟩ (by dsimp only; omega)
      dsimp only [muxGateTargetVal] at h2v
      rw [h2v]; rfl
    · rw [hrf_k 5 (by decide) hr_val]
      change (!(a (allFieldG1GateVar n ⟨t, ht⟩ 56 _))) =
        gateSem _ _ (.conj (g₁ + g₂ + 1 + 7 * t + 3) (g₁ + g₂ + 1 + 7 * t + 4))
      dsimp only [gateSem]
      have h3v := hbase_v ⟨3, by omega⟩ (by dsimp only; omega)
      have h4v := hbase_v ⟨4, by omega⟩ (by dsimp only; omega)
      dsimp only [muxGateTargetVal] at h3v h4v
      rw [h3v, h4v]; simp
    · rw [hrf_k 6 (by decide) hr_val]
      change a (allFieldG1GateVar n ⟨t, ht⟩ 56 _) = gateSem _ _ (.neg (g₁ + g₂ + 1 + 7 * t + 5))
      dsimp only [gateSem]
      have h5v := hbase_v ⟨5, by omega⟩ (by dsimp only; omega)
      dsimp only [muxGateTargetVal] at h5v
      rw [h5v]; simp
  exact (CNF.eval_eq_true_iff _ a).mp hsat_gc cl hcl_q

private theorem allField_axiom_out (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (t : Nat) (ht : t < (nwAllFieldCircuit n).outputs.length)
    (cl : Clause (allFieldTauVars n))
    (hcl_t : cl ∈ termsToClauses
        [refTerm (allFieldTauVars n) (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
          (nwAllFieldCircuit n).gates.length ((nwAllFieldCircuit n).outputs.get ⟨t, ht⟩) false,
        wireTerm (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0
          ((constStudent (finVecToWord bv)).move 0 (0 + t)) true] ∨
      cl ∈ termsToClauses
        [refTerm (allFieldTauVars n) (genIdx (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0)
          (nwAllFieldCircuit n).gates.length ((nwAllFieldCircuit n).outputs.get ⟨t, ht⟩) true,
        wireTerm (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent (finVecToWord bv)) 0
          ((constStudent (finVecToWord bv)).move 0 (0 + t)) false]) :
    ∃ i : Fin (2 * (4 * (n + 8))),
      ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [i] cl := by
  let b := finVecToWord bv
  let G := nwAllFieldCircuit n
  let g₁ := (nwAllFieldMod2Branch n).gates.length
  let g₂ := (nwAllFieldMod3Branch n).gates.length
  let K := 6 * (n + 8)
  let M := 8 * (n + 8)
  let N := allFieldTauVars n
  have hN : G.inLen + G.gates.length = N := rfl
  have hg1_eq : g₁ = M * 57 := by
    rw [show g₁ = (nwAllFieldMod2Branch n).gates.length from rfl, allFieldMod2Branch_gates_len]
  have hg2_eq : g₂ = (4 * (n + 8)) * 321 := by
    rw [show g₂ = (nwAllFieldMod3Branch n).gates.length from rfl, allFieldMod3Branch_gates_len]
  have hK_eq : G.inLen = 1 + K := by have h := (nwAllFieldCircuit_size n).1; dsimp only [G, K]; omega
  have hM_eq : G.outputs.length = M := (nwAllFieldCircuit_size n).2.1
  have ht_M : t < M := by have h : t < G.outputs.length := ht; omega
  have ht_2 : t < 2 * (4 * (n + 8)) := by dsimp only [M] at ht_M; omega
  refine ⟨⟨t, ht_2⟩, fun a hval ha => ?_⟩
  obtain ⟨hblk, hout_eq⟩ := ha ⟨t, ht_2⟩ List.mem_cons_self
  have hGt_eq : G.outputs.get ⟨t, ht⟩ = g₁ + g₂ + 1 + 7 * t + 6 := by
    refine list_get_of_getElem?_eq_some ht ?_
    have hlen1 : t < (nwAllFieldMod2Branch n).outputs.length := by
      dsimp only [nwAllFieldMod2Branch]; rw [(nwXorCircuit_size 8 _).2.1]; dsimp only [M] at ht_M; omega
    dsimp only [G, nwAllFieldCircuit, muxMultiCircuit, g₁, g₂]
    rw [List.getElem?_map, List.getElem?_range hlen1, Option.map_some]
  have hGt_lt : g₁ + g₂ + 1 + 7 * t + 6 < G.gates.length := by
    rw [(nwAllFieldCircuit_size n).2.2]; omega
  have href_val : ∀ s : Bool,
      (refTerm N (genIdx G (constStudent b) 0) G.gates.length (G.outputs.get ⟨t, ht⟩) s).eval a =
        (bv ⟨t, ht_2⟩ == s) := by
    intro s
    rw [refTerm_eval, hGt_eq]
    dsimp only [genIdx, constStudent, varVal]
    simp only [hGt_lt, decide_true, Bool.true_and, List.length_nil, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero, hK_eq]
    have hltN : 1 + K + (g₁ + g₂ + 1 + 7 * t + 6) < N := by rw [← hN, hK_eq]; omega
    split_ifs with hv_lt
    · have hfin : (⟨_, hv_lt⟩ : Fin N) = allFieldMuxGateVar n ⟨t, ht_M⟩ ⟨6, by omega⟩ :=
        Fin.ext (by dsimp [allFieldMuxGateVar, hg1_eq, hg2_eq, M]; omega)
      rw [hfin, hval.2.2.2 ⟨t, ht_M⟩ ⟨6, by omega⟩]
      dsimp only [muxGateTargetVal]
      rw [hblk 56 (by omega), hout_eq]
      rfl
    · exfalso; exact hv_lt hltN
  have hwire_val : ∀ s : Bool,
      (wireTerm N G (constStudent b) 0 ((constStudent b).move 0 (0 + t)) s).eval a =
        (bv ⟨t, ht_2⟩ == s) := by
    intro s
    rw [Nat.zero_add]
    dsimp only [constStudent, wireTerm, TseitinTerm.eval, b]
    rw [lookup_finVecToWord bv ⟨t, ht_2⟩]
  rcases hcl_t with h1 | h2
  · have hev : (termsToClauses [refTerm N (genIdx G (constStudent b) 0) G.gates.length
          (G.outputs.get ⟨t, ht⟩) false,
        wireTerm N G (constStudent b) 0 ((constStudent b).move 0 (0 + t)) true]).eval a = true := by
      rw [termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false, href_val false, hwire_val true]
      cases bv ⟨t, ht_2⟩ <;> rfl
    exact (CNF.eval_eq_true_iff _ a).mp hev cl h1
  · have hev : (termsToClauses [refTerm N (genIdx G (constStudent b) 0) G.gates.length
          (G.outputs.get ⟨t, ht⟩) true,
        wireTerm N G (constStudent b) 0 ((constStudent b).move 0 (0 + t)) false]).eval a = true := by
      rw [termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false, href_val true, hwire_val false]
      cases bv ⟨t, ht_2⟩ <;> rfl
    exact (CNF.eval_eq_true_iff _ a).mp hev cl h2

private theorem tauCNF_eq_append (G : MultiOutputCircuit) (b : Word) :
    tauCNF G b =
      gatesCNF (G.inLen + G.gates.length)
        (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
        (genIdx G (constStudent b) 0) 0 G.gates ++
      outClauses (G.inLen + G.gates.length) G (constStudent b) 0 0 G.outputs := rfl

private theorem allField_axiom_covered (n : Nat) (bv : Fin (2 * (4 * (n + 8))) → Bool) :
    let b := finVecToWord bv
    ∀ cl ∈ tauCNF (nwAllFieldCircuit n) b,
      ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [] cl ∨
      ∃ i : Fin (2 * (4 * (n + 8))),
        ImpliesValidRows (allFieldValid n) (allFieldRowSat n bv) [i] cl := by
  intro b cl hcl
  have hsplit := tauCNF_eq_append (nwAllFieldCircuit n) b
  change tauCNF (nwAllFieldCircuit n) b =
      gatesCNF (allFieldTauVars n)
        (genInIdx (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent b) 0)
        (genIdx (nwAllFieldCircuit n) (constStudent b) 0) 0 (nwAllFieldCircuit n).gates ++
      outClauses (allFieldTauVars n) (nwAllFieldCircuit n) (constStudent b) 0 0
        (nwAllFieldCircuit n).outputs at hsplit
  rw [hsplit] at hcl
  rcases List.mem_append.mp hcl with hg_mem | ho_mem
  · obtain ⟨q, hq, hcl_q⟩ := gatesCNF_mem_split_get _ _ (nwAllFieldCircuit n).gates 0 hg_mem
    rw [Nat.zero_add] at hcl_q
    by_cases h1 : q < 8 * (n + 8) * 57
    · exact Or.inr (allField_axiom_g1 n bv q hq h1 cl hcl_q)
    · by_cases h2 : q < 8 * (n + 8) * 57 + 4 * (n + 8) * 321
      · exact Or.inl (allField_axiom_g2 n bv q hq h1 h2 cl hcl_q)
      · by_cases h3 : q = 8 * (n + 8) * 57 + 4 * (n + 8) * 321
        · exact Or.inl (allField_axiom_sel n bv q hq h1 h2 h3 cl hcl_q)
        · exact Or.inl (allField_axiom_mux n bv q hq h1 h2 h3 cl hcl_q)
  · obtain ⟨t, ht, hcl_t⟩ := outClauses_mem_split_get (nwAllFieldCircuit n)
      (constStudent b) 0 (nwAllFieldCircuit n).outputs 0 ho_mem
    exact Or.inr (allField_axiom_out n bv t ht cl hcl_t)

private theorem nwRestrict_eq_of_row_agree {m n d : Nat} (A : F2Matrix m n)
    (z₁ z₂ : Fin n → Bool) (i : Fin m) (hagree : ∀ j : Fin n, A i j = true → z₁ j = z₂ j) :
    nwRestrict d (matrixSetSystem A) z₁ i.val = nwRestrict d (matrixSetSystem A) z₂ i.val := by
  dsimp only [nwRestrict]
  simp only [i.isLt, ↓reduceDIte]
  congr 1
  funext idx
  dsimp only [restrictBit]
  let elems := finsetElems (matrixSetSystem A i)
  cases hget : elems[idx.val]? with
  | none => rfl
  | some p =>
      have hp_mem : p ∈ rowSupport A i := by
        rw [← finsetElems_matrixSetSystem A i]
        exact List.mem_of_getElem? hget
      exact hagree p (List.mem_filter.mp hp_mem).2

private theorem nwXorCircuit_8_lookup_eq {M : Nat} (A₁ : F2Matrix (2 * M) M)
    (z : Fin M → Bool) (i : Fin (2 * M)) :
    lookup (evalMulti (nwXorCircuit 8 A₁) (finVecToWord z)) i.val =
      lookup (evalGates emptyOracle (nwRestrict 8 (matrixSetSystem A₁) z i.val)
        (xorCircuit 8).gates []) 56 := by
  have hlen_o : i.val < (evalMulti (nwXorCircuit 8 A₁) (finVecToWord z)).length := by
    rw [evalMulti_length, (nwXorCircuit_size 8 A₁).2.1]; exact i.isLt
  rw [lookup_eq_getElem hlen_o]
  dsimp only [evalMulti, nwXorCircuit, nwCircuit]
  let outIdxs := List.map (fun j => j * (xorCircuit 8).gates.length + (xorCircuit 8).output)
    (List.range (2 * M))
  let outVals := List.map
    (evalPureAt (nwGates 8 (matrixSetSystem A₁) (xorCircuit 8) (2 * M)) (finVecToWord z)) outIdxs
  have hlen_map : i.val < outIdxs.length := by
    dsimp only [outIdxs]; rw [List.length_map, List.length_range]; exact i.isLt
  calc outVals[i.val]'(by dsimp only [outVals]; rw [List.length_map]; exact hlen_map)
      = evalPureAt (nwGates 8 (matrixSetSystem A₁) (xorCircuit 8) (2 * M)) (finVecToWord z)
          (outIdxs[i.val]'hlen_map) := List.getElem_map _
    _ = evalPureAt (nwGates 8 (matrixSetSystem A₁) (xorCircuit 8) (2 * M)) (finVecToWord z)
          (i.val * 57 + 56) := by
        dsimp only [outIdxs]
        rw [List.getElem_map, List.getElem_range, xorCircuit_8_gates_len, xorCircuit_8_out]
    _ = lookup (evalGates emptyOracle (nwRestrict 8 (matrixSetSystem A₁) z i.val)
          (xorCircuit 8).gates []) 56 := by
        dsimp only [evalPureAt]
        have h := lookup_nwGates 8 (matrixSetSystem A₁) (xorCircuit 8) z (2 * M)
          (Nat.le_refl _) i.val i.isLt 56 (by decide)
        rwa [xorCircuit_8_gates_len] at h

private def allFieldLocalAssign (n : Nat)
    (A₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (z : Fin (4 * (n + 8)) → Bool) : Assignment (allFieldTauVars n) :=
  let aBase : Assignment (allFieldTauVars n) := fun v =>
    if hv0 : v.val = 0 then true
    else if hv1 : v.val < 1 + 4 * (n + 8) then z ⟨v.val - 1, by omega⟩
    else false
  fun v =>
    if hv2 : v.val < 1 + 6 * (n + 8) then aBase v
    else if hv3 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 then
      let rel := v.val - (1 + 6 * (n + 8))
      lookup (evalGates emptyOracle
        (nwRestrict 8 (matrixSetSystem A₁) z (rel / 57)) (xorCircuit 8).gates []) (rel % 57)
    else if hv4 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then
      let rel := v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)
      let i₂ := rel / 321
      if hi₂ : i₂ < 4 * (n + 8) then
        evalPureAt (mod3MaskedBaseCircuit 8).gates (allFieldG2Word aBase ⟨i₂, hi₂⟩) (rel % 321)
      else false
    else if hv5 : v.val = 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then true
    else
      let rel := v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1)
      let q := rel / 7
      let r := rel % 7
      if hq : q < 8 * (n + 8) then
        let ov := lookup (evalGates emptyOracle
          (nwRestrict 8 (matrixSetSystem A₁) z q) (xorCircuit 8).gates []) 56
        muxGateTargetVal ov ⟨r, Nat.mod_lt _ (by omega)⟩
      else false

private theorem allField_local_sat_of (n : Nat)
    (A₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (hwt₁ : HasExactRowWeight A₁ 8)
    (hexp₁ : IsBoundaryExpander A₁ ((4 * (n + 8)) / 604) 2) (_hr2 : 2 ≤ (4 * (n + 8)) / 604)
    (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (I : List (Fin (2 * (4 * (n + 8))))) (hnd : I.Nodup) (hlen : I.length ≤ (4 * (n + 8)) / 604) :
    ∃ a : Assignment (allFieldTauVars n), allFieldValid n a ∧
      ∀ i ∈ I, allFieldRowSatOf n A₁ bv i a := by
  obtain ⟨z, hz⟩ := boundaryExpander_subsys_sat A₁ hexp₁ (by omega : 1 ≤ 2) bv I hnd hlen
  let aBase : Assignment (allFieldTauVars n) := fun v =>
    if hv0 : v.val = 0 then true
    else if hv1 : v.val < 1 + 4 * (n + 8) then z ⟨v.val - 1, by omega⟩
    else false
  let a := allFieldLocalAssign n A₁ z
  have ha_g2Word : ∀ i₂, allFieldG2Word a i₂ = allFieldG2Word aBase i₂ := fun i₂ => by
    dsimp only [allFieldG2Word]
    refine List.map_congr_left fun idx _ => ?_
    have hlt : mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val <
        2 * (n + 8) + 4 * (n + 8) := mod3MaskedWireMap_lt
      (explicitExpanderMat4x (n + 8)) (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
      i₂ idx.isLt
    have hltK : 1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val <
        1 + 6 * (n + 8) := by omega
    have hv0 : 1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val ≠ 0 := by omega
    dsimp only [a, allFieldLocalAssign, aBase]; simp only [hltK, hv0, ↓reduceDIte]
  have ha_seed : allFieldSeedOf n a = z := by
    funext j
    dsimp only [allFieldSeedOf, allFieldSeedVar, a, allFieldLocalAssign]
    have h1 : 1 + j.val < 1 + 6 * (n + 8) := by have := j.isLt; omega
    have h2 : ¬ 1 + j.val = 0 := by omega
    have h3 : 1 + j.val < 1 + 4 * (n + 8) := by have := j.isLt; omega
    simp only [h1, h2, h3, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have ha_g1 : ∀ (q : Fin (8 * (n + 8))) (o : Nat) (ho : o < 57),
      a (allFieldG1GateVar n q o ho) = lookup (evalGates emptyOracle
        (nwRestrict 8 (matrixSetSystem A₁) z q.val) (xorCircuit 8).gates []) o := by
    intro q o ho
    dsimp only [allFieldG1GateVar, a, allFieldLocalAssign]
    have hbl := ProofComplexityGenerators.block_lt q.isLt ho
    have h2 : ¬ 1 + 6 * (n + 8) + (q.val * 57 + o) < 1 + 6 * (n + 8) := by omega
    have h3 : 1 + 6 * (n + 8) + (q.val * 57 + o) < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    simp only [h2, ↓reduceDIte, h3, Nat.add_sub_cancel_left,
      ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho]
  refine ⟨a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [a, allFieldLocalAssign]; simp
  · dsimp only [allFieldSelGateVar, a, allFieldLocalAssign]
    have h1 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have h4 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) =
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    simp only [h1, h2, h3, eq_true h4, ↓reduceDIte, ↓reduceIte]
  · intro i₂ o₂ ho₂
    rw [ha_g2Word]
    dsimp only [allFieldG2GateVar, a, allFieldLocalAssign]
    have hbl := ProofComplexityGenerators.block_lt i₂.isLt ho₂
    have h1 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    have h3 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have har : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) -
        (1 + 6 * (n + 8) + 8 * (n + 8) * 57) = i₂.val * 321 + o₂ := by omega
    simp only [h1, h2, h3, ↓reduceDIte, har,
      ProofComplexityGenerators.block_div ho₂, ProofComplexityGenerators.block_mod ho₂,
      i₂.isLt]
    rfl
  · intro q r
    rw [ha_g1 q 56 (by decide)]
    dsimp only [allFieldMuxGateVar, a, allFieldLocalAssign]
    have hq := q.isLt
    have hr := r.isLt
    have h1 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
        1 + 6 * (n + 8) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have h4 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) ≠
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have har : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) -
        (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1) = 7 * q.val + r.val := by omega
    have hdiv : (7 * q.val + r.val) / 7 = q.val := by
      rw [Nat.mul_comm]; exact ProofComplexityGenerators.block_div hr
    have hmod : (7 * q.val + r.val) % 7 = r.val := by
      rw [Nat.mul_comm]; exact ProofComplexityGenerators.block_mod hr
    have hq2 : q.val < 8 * (n + 8) := hq
    simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, har, hdiv, hmod, hq2]
  · intro i hi
    refine ⟨fun o ho => ?_, ?_⟩
    · rw [ha_seed]; exact ha_g1 ⟨i.val, by omega⟩ o ho
    · rw [ha_seed]
      have h1 := nwXorCircuit_eval 8 A₁ (fun r => by rw [hwt₁ r]) z
      have h2 := congrArg (fun w => lookup w i.val) h1
      rw [lookup_finVecToWord (f2MatVec A₁ z) i] at h2
      dsimp only [f2MatVec] at h2
      rw [← nwXorCircuit_8_lookup_eq A₁ z i, h2]
      exact hz i hi

private def allFieldRepairAssign (n : Nat)
    (A₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (a : Assignment (allFieldTauVars n)) (i₀ : Fin (2 * (4 * (n + 8))))
    (z' : Fin (4 * (n + 8)) → Bool) : Assignment (allFieldTauVars n) :=
  let vals₀ := evalGates emptyOracle
    (nwRestrict 8 (matrixSetSystem A₁) z' i₀.val) (xorCircuit 8).gates []
  let aPre : Assignment (allFieldTauVars n) := fun v =>
    if hv : 1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8) then z' ⟨v.val - 1, by omega⟩ else a v
  fun v =>
    if hv : 1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8) then z' ⟨v.val - 1, by omega⟩
    else if hv1 : v.val < 1 + 6 * (n + 8) then a v
    else if hv2 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 then
      let rel := v.val - (1 + 6 * (n + 8))
      if rel / 57 = i₀.val then lookup vals₀ (rel % 57) else a v
    else if hv3 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then
      let rel := v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)
      let i₂ := rel / 321
      if hi₂ : i₂ < 4 * (n + 8) then
        evalPureAt (mod3MaskedBaseCircuit 8).gates (allFieldG2Word aPre ⟨i₂, hi₂⟩) (rel % 321)
      else a v
    else if hv4 : v.val = 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then a v
    else
      let rel := v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1)
      let q := rel / 7
      let r := rel % 7
      if hq : q = i₀.val then
        muxGateTargetVal (lookup vals₀ 56) ⟨r, Nat.mod_lt _ (by omega)⟩
      else a v

private theorem allField_unique_flip_repair_of (n : Nat)
    (A₁ : F2Matrix (2 * (4 * (n + 8))) (4 * (n + 8)))
    (hwt₁ : HasExactRowWeight A₁ 8)
    (bv : Fin (2 * (4 * (n + 8))) → Bool)
    (I : List (Fin (2 * (4 * (n + 8))))) (j : Fin (4 * (n + 8)))
    (i₀ : Fin (2 * (4 * (n + 8)))) (_hi₀ : i₀ ∈ I) (hA0 : A₁ i₀ j = true)
    (huniq : ∀ i ∈ I, i ≠ i₀ → A₁ i j = false)
    (a : Assignment (allFieldTauVars n)) (hval : allFieldValid n a)
    (ha_other : ∀ i ∈ I, i ≠ i₀ → allFieldRowSatOf n A₁ bv i a) :
    ∃ a' : Assignment (allFieldTauVars n), allFieldValid n a' ∧
      (∀ i ∈ I, allFieldRowSatOf n A₁ bv i a') ∧
      ∀ v : Fin (allFieldTauVars n), a' v ≠ a v → j ∈
        (if hv0 : v.val = 0 then []
        else if hv1 : v.val < 1 + 4 * (n + 8) then [⟨v.val - 1, by omega⟩]
        else if hv2 : v.val < 1 + 6 * (n + 8) then []
        else if hv3 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 then
          let q := (v.val - (1 + 6 * (n + 8))) / 57
          if hq : q < 2 * (4 * (n + 8)) then rowSupport A₁ ⟨q, hq⟩ else []
        else if hv4 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then
          let i₂ := (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) / 321
          if hi₂ : i₂ < 4 * (n + 8) then g2BlameCols n ⟨i₂, hi₂⟩ else []
        else if hv5 : v.val = 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 then []
        else
          let q := (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1)) / 7
          if hq : q < 2 * (4 * (n + 8)) then rowSupport A₁ ⟨q, hq⟩ else []) := by
  let z := allFieldSeedOf n a
  let doFlip : Bool := decide (f2Dot (A₁ i₀) z ≠ bv i₀)
  let z' : Fin (4 * (n + 8)) → Bool := if doFlip then ABSRWGenerator.flipBit z j else z
  let vals₀ := evalGates emptyOracle
    (nwRestrict 8 (matrixSetSystem A₁) z' i₀.val) (xorCircuit 8).gates []
  let aPre : Assignment (allFieldTauVars n) := fun v =>
    if hv : 1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8) then z' ⟨v.val - 1, by omega⟩ else a v
  have haPre_agree : ∀ v : Fin (allFieldTauVars n),
      v.val < 1 + 6 * (n + 8) → v ≠ allFieldSeedVar n j → aPre v = a v := by
    intro v _ hne
    dsimp only [aPre]
    by_cases hv : 1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)
    · simp only [eq_true hv, ↓reduceDIte]
      cases hdf : doFlip with
      | false =>
          have hz'_eq : z' = z := by simp [z', hdf]
          rw [hz'_eq]
          dsimp only [z, allFieldSeedOf, allFieldSeedVar]
          congr 1; exact Fin.ext (by have := hv.1; dsimp; omega)
      | true =>
          have hz'_eq : z' = ABSRWGenerator.flipBit z j := by simp [z', hdf]
          rw [hz'_eq]
          have hne_j : (⟨v.val - 1, by omega⟩ : Fin (4 * (n + 8))) ≠ j := fun h => hne (Fin.ext (by
            have hval_e := congrArg Fin.val h
            have hv1 := hv.1
            dsimp only [allFieldSeedVar]
            dsimp at hval_e ⊢
            omega))
          rw [flipBit_ne z hne_j]
          dsimp only [z, allFieldSeedOf, allFieldSeedVar]
          congr 1; exact Fin.ext (by have := hv.1; dsimp; omega)
    · simp only [eq_false hv, ↓reduceDIte]
  let a' := allFieldRepairAssign n A₁ a i₀ z'
  have ha'_g2Word : ∀ i₂, allFieldG2Word a' i₂ = allFieldG2Word aPre i₂ := fun i₂ => by
    dsimp only [allFieldG2Word]
    refine List.map_congr_left fun idx _ => ?_
    have hlt : mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val <
        2 * (n + 8) + 4 * (n + 8) := mod3MaskedWireMap_lt
      (explicitExpanderMat4x (n + 8)) (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
      i₂ idx.isLt
    have hltK : 1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val <
        1 + 6 * (n + 8) := by omega
    have hge1 : 1 ≤ 1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val := by omega
    dsimp only [a', allFieldRepairAssign, aPre]
    by_cases hm : 1 + mod3MaskedWireMap (explicitExpanderMat4x (n + 8)) 8 i₂ idx.val < 1 + 4 * (n + 8)
    · simp only [hge1, hm, and_self, ↓reduceDIte]
    · simp only [hge1, hm, and_false, ↓reduceDIte, hltK]
  have ha'_seed : allFieldSeedOf n a' = z' := by
    funext col
    dsimp only [allFieldSeedOf, a', allFieldRepairAssign]
    have h1 : 1 ≤ (allFieldSeedVar n col).val ∧ (allFieldSeedVar n col).val < 1 + 4 * (n + 8) := by
      dsimp only [allFieldSeedVar]; exact ⟨by omega, by omega⟩
    simp only [eq_true h1, ↓reduceDIte]
    dsimp only [allFieldSeedVar]
    congr 1; exact Fin.ext (by dsimp; omega)
  have ha'_g1_self : ∀ (o : Nat) (ho : o < 57),
      a' (allFieldG1GateVar n ⟨i₀.val, by omega⟩ o ho) = lookup vals₀ o := by
    intro o ho
    dsimp only [allFieldG1GateVar, a', allFieldRepairAssign]
    have hi0_lt : i₀.val < 8 * (n + 8) := by have := i₀.isLt; omega
    have hbl := ProofComplexityGenerators.block_lt hi0_lt ho
    have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (i₀.val * 57 + o) ∧
        1 + 6 * (n + 8) + (i₀.val * 57 + o) < 1 + 4 * (n + 8)) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (i₀.val * 57 + o) < 1 + 6 * (n + 8) := by omega
    have h3 : 1 + 6 * (n + 8) + (i₀.val * 57 + o) < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left,
      ProofComplexityGenerators.block_div ho, ProofComplexityGenerators.block_mod ho, ↓reduceIte]
    rfl
  refine ⟨a', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only [a', allFieldRepairAssign]; simpa using hval.1
  · dsimp only [allFieldSelGateVar, a', allFieldRepairAssign]
    have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) ∧
        1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) < 1 + 4 * (n + 8)) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) := by omega
    have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    have h4 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have h4a : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321) =
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    simp only [h1, h2, h3, eq_false h4, eq_true h4a, ↓reduceDIte, ↓reduceIte]
    exact hval.2.1
  · intro i₂ o₂ ho₂
    rw [ha'_g2Word]
    dsimp only [allFieldG2GateVar, a', allFieldRepairAssign]
    have hbl := ProofComplexityGenerators.block_lt i₂.isLt ho₂
    have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) ∧
        1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) < 1 + 4 * (n + 8)) := by omega
    have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) := by omega
    have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
    have h4 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) <
        1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
    have har : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + (i₂.val * 321 + o₂)) -
        (1 + 6 * (n + 8) + 8 * (n + 8) * 57) = i₂.val * 321 + o₂ := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, har,
      ProofComplexityGenerators.block_div ho₂, ProofComplexityGenerators.block_mod ho₂, i₂.isLt]
    rfl
  · intro q r
    by_cases hqi : q.val = i₀.val
    · have hq_eq : (⟨i₀.val, by have := i₀.isLt; omega⟩ : Fin (8 * (n + 8))) = q :=
        Fin.ext hqi.symm
      rw [← hq_eq, ha'_g1_self 56 (by decide)]
      dsimp only [allFieldMuxGateVar, a', allFieldRepairAssign]
      have hq : i₀.val < 8 * (n + 8) := by have := i₀.isLt; omega
      have hr := r.isLt
      have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) ∧
          1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) <
            1 + 4 * (n + 8)) := by omega
      have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) <
          1 + 6 * (n + 8) := by omega
      have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) <
          1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
      have h4 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) <
          1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
      have h5 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) ≠
          1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
      have har : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * i₀.val + r.val) -
          (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1) = 7 * i₀.val + r.val := by omega
      have hdiv : (7 * i₀.val + r.val) / 7 = i₀.val := by
        rw [Nat.mul_comm]; exact ProofComplexityGenerators.block_div hr
      have hmod : (7 * i₀.val + r.val) % 7 = r.val := by
        rw [Nat.mul_comm]; exact ProofComplexityGenerators.block_mod hr
      simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, h5, ↓reduceDIte, har, hdiv, hmod, ↓reduceIte]
      dsimp only [vals₀]
    · have hg1_unch : a' (allFieldG1GateVar n q 56 (by decide)) =
          a (allFieldG1GateVar n q 56 (by decide)) := by
        dsimp only [allFieldG1GateVar, a', allFieldRepairAssign]
        have hbl := ProofComplexityGenerators.block_lt q.isLt (by omega : 56 < 57)
        have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (q.val * 57 + 56) ∧
            1 + 6 * (n + 8) + (q.val * 57 + 56) < 1 + 4 * (n + 8)) := by omega
        have h2 : ¬ 1 + 6 * (n + 8) + (q.val * 57 + 56) < 1 + 6 * (n + 8) := by omega
        have h3 : 1 + 6 * (n + 8) + (q.val * 57 + 56) < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
        simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left,
          ProofComplexityGenerators.block_div (by omega : 56 < 57), hqi, ↓reduceIte]
      have hmux_unch : a' (allFieldMuxGateVar n q r) = a (allFieldMuxGateVar n q r) := by
        dsimp only [allFieldMuxGateVar, a', allFieldRepairAssign]
        have hq := q.isLt
        have hr := r.isLt
        have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) ∧
            1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
              1 + 4 * (n + 8)) := by omega
        have h2 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
            1 + 6 * (n + 8) := by omega
        have h3 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
            1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
        have h4 : ¬ 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) <
            1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
        have h5 : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) ≠
            1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 := by omega
        have har : 1 + 6 * (n + 8) + (8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1 + 7 * q.val + r.val) -
            (1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321 + 1) = 7 * q.val + r.val := by omega
        have hdiv : (7 * q.val + r.val) / 7 = q.val := by
          rw [Nat.mul_comm]; exact ProofComplexityGenerators.block_div hr
        simp only [h1, h2, h3, h4, h5, ↓reduceDIte, har, hdiv, hqi, ↓reduceIte]
      rw [hmux_unch, hg1_unch]
      exact hval.2.2.2 q r
  · intro i hi
    by_cases heq : i = i₀
    · subst heq
      refine ⟨fun o ho => ?_, ?_⟩
      · rw [ha'_seed]; exact ha'_g1_self o ho
      · rw [ha'_seed]
        have hev : lookup (evalGates emptyOracle
            (nwRestrict 8 (matrixSetSystem A₁) z' i.val) (xorCircuit 8).gates []) 56 =
            f2Dot (A₁ i) z' := by
          have h1 := nwXorCircuit_eval 8 A₁ (fun r => by rw [hwt₁ r]) z'
          have h2 := congrArg (fun w => lookup w i.val) h1
          rw [lookup_finVecToWord (f2MatVec A₁ z') i] at h2
          dsimp only [f2MatVec] at h2
          rw [← nwXorCircuit_8_lookup_eq A₁ z' i, h2]
        rw [hev]
        cases hdf : doFlip with
        | false =>
            have hz'_eq : z' = z := by simp [z', hdf]
            rw [hz'_eq]
            dsimp only [z]
            by_contra hne
            exact absurd (decide_eq_true hne) (by simpa [doFlip] using hdf)
        | true =>
            have hz'_eq : z' = ABSRWGenerator.flipBit z j := by simp [z', hdf]
            have hne := of_decide_eq_true (by simpa [doFlip] using hdf)
            rw [hz'_eq, f2Dot_flipBit, hA0]
            cases h1 : f2Dot (A₁ i) z <;> cases h2 : bv i <;> simp_all
    · have hneq_v : i.val ≠ i₀.val := fun h => heq (Fin.ext h)
      obtain ⟨hblk, hout⟩ := ha_other i hi heq
      have hrestr : nwRestrict 8 (matrixSetSystem A₁) z' i.val =
          nwRestrict 8 (matrixSetSystem A₁) z i.val := by
        refine nwRestrict_eq_of_row_agree A₁ z' z i fun p hA => ?_
        by_cases hpj : p = j
        · subst hpj; rw [huniq i hi heq] at hA; cases hA
        · cases hdf : doFlip with
          | false => simp [z', hdf]
          | true => simp [z', hdf, flipBit_ne z hpj]
      refine ⟨fun o ho => ?_, by rw [ha'_seed, hrestr]; exact hout⟩
      rw [ha'_seed, hrestr]
      dsimp only [allFieldG1GateVar, a', allFieldRepairAssign]
      have hi_lt : i.val < 8 * (n + 8) := by have := i.isLt; omega
      have hbl := ProofComplexityGenerators.block_lt hi_lt ho
      have h1 : ¬ (1 ≤ 1 + 6 * (n + 8) + (i.val * 57 + o) ∧
          1 + 6 * (n + 8) + (i.val * 57 + o) < 1 + 4 * (n + 8)) := by omega
      have h2 : ¬ 1 + 6 * (n + 8) + (i.val * 57 + o) < 1 + 6 * (n + 8) := by omega
      have h3 : 1 + 6 * (n + 8) + (i.val * 57 + o) < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 := by omega
      simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left,
        ProofComplexityGenerators.block_div ho, hneq_v, ↓reduceIte]
      exact hblk o ho
  · intro v hv
    dsimp only
    by_cases hv0 : v.val = 0
    · exfalso; dsimp only [a', allFieldRepairAssign] at hv
      have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
      have h2 : v.val < 1 + 6 * (n + 8) := by omega
      simp only [hv0, h1, ↓reduceDIte, h2] at hv
      exact hv rfl
    · by_cases hv1 : v.val < 1 + 4 * (n + 8)
      · simp only [hv0, ↓reduceDIte, hv1, List.mem_singleton]
        dsimp only [a', allFieldRepairAssign] at hv
        have h1 : 1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8) := ⟨by omega, hv1⟩
        simp only [eq_true h1, ↓reduceDIte] at hv
        cases hdf : doFlip with
        | false =>
            have hz'_eq : z' = z := by simp [z', hdf]
            rw [hz'_eq] at hv
            have heqv : z ⟨v.val - 1, by omega⟩ = a v := by
              dsimp only [z, allFieldSeedOf, allFieldSeedVar]
              congr 1; exact Fin.ext (by dsimp; omega)
            exact absurd heqv hv
        | true =>
            have hz'_eq : z' = ABSRWGenerator.flipBit z j := by simp [z', hdf]
            rw [hz'_eq] at hv
            by_contra hne_j
            have hne' : (⟨v.val - 1, by omega⟩ : Fin (4 * (n + 8))) ≠ j := fun h => hne_j h.symm
            rw [flipBit_ne z hne'] at hv
            have heqv : z ⟨v.val - 1, by omega⟩ = a v := by
              dsimp only [z, allFieldSeedOf, allFieldSeedVar]
              congr 1; exact Fin.ext (by dsimp; omega)
            exact hv heqv
      · by_cases hv2 : v.val < 1 + 6 * (n + 8)
        · exfalso
          dsimp only [a', allFieldRepairAssign] at hv
          have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
          simp only [h1, ↓reduceDIte, hv2] at hv
          exact hv rfl
        · by_cases hv3 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57
          · simp only [hv0, hv1, hv2, hv3, ↓reduceDIte]
            dsimp only [a', allFieldRepairAssign] at hv
            have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
            simp only [h1, hv2, hv3, ↓reduceDIte] at hv
            split_ifs at hv with hq
            · have hql : (v.val - (1 + 6 * (n + 8))) / 57 < 2 * (4 * (n + 8)) := by
                rw [hq]; exact i₀.isLt
              simp only [hql, ↓reduceDIte]
              have hfin : (⟨(v.val - (1 + 6 * (n + 8))) / 57, hql⟩ : Fin (2 * (4 * (n + 8)))) = i₀ :=
                Fin.ext hq
              rw [hfin]
              exact (mem_rowSupport_iff A₁ i₀ j).mpr hA0
            · exact absurd rfl hv
          · by_cases hv4 : v.val < 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321
            · simp only [hv0, hv1, hv2, hv3, hv4, ↓reduceDIte]
              dsimp only [a', allFieldRepairAssign] at hv
              have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
              simp only [h1, hv2, hv3, hv4, ↓reduceDIte] at hv
              have hi₂ : (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) / 321 < 4 * (n + 8) :=
                Nat.div_lt_of_lt_mul (by omega)
              simp only [hi₂, ↓reduceDIte] at hv ⊢
              by_contra hnin
              have hweq := allFieldG2Word_eq_of_not_in_blame a aPre haPre_agree
                ⟨(v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) / 321, hi₂⟩ hnin
              rw [hweq] at hv
              have ho₂ : (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) % 321 < 321 :=
                Nat.mod_lt _ (by omega)
              have hval_g2 := hval.2.2.1
                ⟨(v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) / 321, hi₂⟩
                ((v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) % 321) ho₂
              have hfin : allFieldG2GateVar n
                  ⟨(v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) / 321, hi₂⟩
                  ((v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) % 321) ho₂ = v := by
                apply Fin.ext
                dsimp only [allFieldG2GateVar]
                have hd := Nat.div_add_mod (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57)) 321
                rw [Nat.mul_comm] at hd
                omega
              rw [hfin] at hval_g2
              exact hv hval_g2.symm
            · by_cases hv5 : v.val = 1 + 6 * (n + 8) + 8 * (n + 8) * 57 + 4 * (n + 8) * 321
              · exfalso
                dsimp only [a', allFieldRepairAssign] at hv
                have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
                simp only [eq_false h1, eq_false hv2, eq_false hv3, eq_false hv4, eq_true hv5,
                  ↓reduceDIte, ↓reduceIte] at hv
                exact hv rfl
              · simp only [hv0, hv1, hv2, hv3, hv4, hv5, ↓reduceDIte, ↓reduceIte]
                dsimp only [a', allFieldRepairAssign] at hv
                have h1 : ¬ (1 ≤ v.val ∧ v.val < 1 + 4 * (n + 8)) := by omega
                simp only [h1, hv2, hv3, hv4, hv5, ↓reduceDIte, ↓reduceIte] at hv
                split_ifs at hv with hq
                · have hql : (v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57 +
                      4 * (n + 8) * 321 + 1)) / 7 < 2 * (4 * (n + 8)) := by
                    rw [hq]; exact i₀.isLt
                  simp only [hql, ↓reduceDIte]
                  have hfin : (⟨(v.val - (1 + 6 * (n + 8) + 8 * (n + 8) * 57 +
                      4 * (n + 8) * 321 + 1)) / 7, hql⟩ : Fin (2 * (4 * (n + 8)))) = i₀ :=
                    Fin.ext hq
                  rw [hfin]
                  exact (mem_rowSupport_iff A₁ i₀ j).mpr hA0
                · exact absurd rfl hv

private theorem nwAllFieldGen_dagRes_width_lb (n : Nat) (hn : 40000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (nwAllFieldGen.circ n) b)
    (π : DAGResProof (tauCNF (nwAllFieldGen.circ n) b)) :
    (n + 8) / 2600 ≤ π.width := by
  let A₁ := explicitExpanderMat (4 * (n + 8))
  have hm0 : 160032 ≤ 4 * (n + 8) := by omega
  have hblen : b.length = 2 * (4 * (n + 8)) := by
    have h1 := hb.1
    change b.length = (nwAllFieldCircuit n).outputs.length at h1
    rw [h1, (nwAllFieldCircuit_size n).2.1]; ring
  let bv : Fin (2 * (4 * (n + 8))) → Bool := wordToFinVec (2 * (4 * (n + 8))) b
  have hbeq : finVecToWord bv = b := finVecToWord_wordToFinVec hblen
  obtain ⟨π', hw_eq, _⟩ := dagRes_cast_word (G := nwAllFieldCircuit n) hbeq π
  have hwt₁ : HasExactRowWeight A₁ 8 := explicitExpanderMat_exactRowWeight (4 * (n + 8)) (by omega)
  have hexp₁ : IsBoundaryExpander A₁ ((4 * (n + 8)) / 604) 2 :=
    explicitExpanderMat_boundary_expander (4 * (n + 8)) (by omega)
  let K := 6 * (n + 8)
  let M := 8 * (n + 8)
  let S : ValidRowBlockSystem (allFieldTauVars n) (2 * (4 * (n + 8))) (4 * (n + 8))
      (tauCNF (nwAllFieldCircuit n) (finVecToWord bv)) :=
    { Valid := allFieldValid n
      RowSat := allFieldRowSat n bv
      mat := A₁
      r := (4 * (n + 8)) / 604
      cExp := 2
      blameDeg := 17
      blameCols := fun v =>
        if hv0 : v.val = 0 then []
        else if hv1 : v.val < 1 + 4 * (n + 8) then [⟨v.val - 1, by omega⟩]
        else if hv2 : v.val < 1 + K then []
        else if hv3 : v.val < 1 + K + M * 57 then
          let q := (v.val - (1 + K)) / 57
          if hq : q < 2 * (4 * (n + 8)) then rowSupport A₁ ⟨q, hq⟩ else []
        else if hv4 : v.val < 1 + K + M * 57 + 4 * (n + 8) * 321 then
          let i₂ := (v.val - (1 + K + M * 57)) / 321
          if hi₂ : i₂ < 4 * (n + 8) then g2BlameCols n ⟨i₂, hi₂⟩ else []
        else if hv5 : v.val = 1 + K + M * 57 + 4 * (n + 8) * 321 then []
        else
          let q := (v.val - (1 + K + M * 57 + 4 * (n + 8) * 321 + 1)) / 7
          if hq : q < 2 * (4 * (n + 8)) then rowSupport A₁ ⟨q, hq⟩ else []
      blameDeg_le := fun v => by
        dsimp only
        split_ifs <;> try simp only [List.length_nil, List.length_singleton]
        all_goals first | exact Nat.zero_le 17 | omega | exact g2BlameCols_length_le n _ |
          (rw [hwt₁ _]; omega)
      boundary_exp := hexp₁
      axiom_covered := allField_axiom_covered n bv
      local_sat := fun I hnd hlen =>
        allField_local_sat_of n A₁ hwt₁ hexp₁ (by omega) bv I hnd hlen
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a hval ha_other => by
        obtain ⟨a', ha'v, ha'r, ha'b⟩ :=
          allField_unique_flip_repair_of n A₁ hwt₁ bv I j i₀ hi₀ hA0 huniq a hval ha_other
        exact ⟨a', ha'v, ha'r, fun v hv => ha'b v hv.symm⟩ }
  have hr : 2 ≤ S.r := by dsimp only [S]; omega
  have hwid := bsw_expander_width_lb S hr π'
  have hmul : 2 * (((4 * (n + 8)) / 604) / 2 + 1) ≤ 17 * π.width := hw_eq ▸ hwid
  omega

/-- **Theorem 3A — Explicit Exponential `DAGRes` Lower Bound for Multi-Characteristic `nwAllFieldGen`:**
for every `n ≥ 40000` and every range-avoidance witness `b` of `nwAllFieldGen.circ n`, every
`π : DAGResProof (tauCNF (nwAllFieldGen.circ n) b)` satisfies `(n + 8) / 2600 ≤ π.width` and
`2 ^ ((n + 8) / 1000000000000) ≤ π.size`. -/
theorem nwAllFieldGen_dagRes_exp_lower_bound (n : Nat) (hn : 40000 ≤ n)
    (b : Word) (hb : IsAvoidSolution (nwAllFieldGen.circ n) b)
    (π : DAGResProof (tauCNF (nwAllFieldGen.circ n) b)) :
    (n + 8) / 2600 ≤ π.width ∧ 2 ^ ((n + 8) / 1000000000000) ≤ π.size := by
  have hwid_lb : (n + 8) / 2600 ≤ π.width := nwAllFieldGen_dagRes_width_lb n hn b hb π
  refine ⟨hwid_lb, ?_⟩
  have hw_all : ∀ π'' : DAGResProof (tauCNF (nwAllFieldGen.circ n) b), (n + 8) / 2600 ≤ π''.width :=
    fun π'' => nwAllFieldGen_dagRes_width_lb n hn b hb π''
  have hbsw := bsw_dag_width_to_size hw_all π
  have hcw : cnfWidth (tauCNF (nwAllFieldGen.circ n) b) ≤ 3 :=
    cnfWidth_le_of_all (fun c hc => Nat.le_trans (length_dedupLits_le c)
      (tauCNF_width_le (nwAllFieldGen.circ n) b c hc))
  have hN_le : (nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length ≤ 2000 * (n + 8) :=
    Nat.le_trans (Nat.le_add_right _ _) (nwAllFieldGen_tauSize_le n)
  have hW3 : (n + 8) / 3500 ≤ (n + 8) / 2600 - 3 := by omega
  have hW3_c : (n + 8) / 3500 ≤ (n + 8) / 2600 - cnfWidth (tauCNF (nwAllFieldGen.circ n) b) := by omega
  have hden_le : 8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length) ≤
      16000 * (n + 8) := by omega
  have hexp_ge : (n + 8) / 1000000000000 ≤
      ((n + 8) / 2600 - cnfWidth (tauCNF (nwAllFieldGen.circ n) b)) ^ 2 /
        (8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length)) := by
    by_cases hq0 : (n + 8) / 1000000000000 = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hm_big : 1000000000000 ≤ n + 8 := by omega
      have hpos : 0 < 8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length) := by
        have hgi : (nwAllFieldGen.circ n).inLen = 6 * (n + 8) + 1 := (nwAllFieldCircuit_size n).1
        omega
      refine (Nat.le_div_iff_mul_le hpos).mpr ?_
      have hsq : ((n + 8) / 3500) * ((n + 8) / 3500) ≤
          ((n + 8) / 2600 - cnfWidth (tauCNF (nwAllFieldGen.circ n) b)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hW3_c hW3_c
      have hmul : ((n + 8) / 1000000000000) *
            (8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length)) ≤
          ((n + 8) / 3500) * ((n + 8) / 3500) := by
        have h1 : 3500 * ((n + 8) / 3500) + 3499 ≥ n + 8 := by omega
        have h2 : 1000000000000 * ((n + 8) / 1000000000000) ≤ n + 8 :=
          Nat.mul_div_le (n + 8) 1000000000000
        have h3 : (n + 8) / 1000000000000 *
              (8 * ((nwAllFieldGen.circ n).inLen + (nwAllFieldGen.circ n).gates.length)) ≤
            (n + 8) / 1000000000000 * (16000 * (n + 8)) := Nat.mul_le_mul_left _ hden_le
        have h4 : ((n + 8) / 1000000000000) * (16000 * (n + 8)) ≤
            ((n + 8) / 3500) * ((n + 8) / 3500) := by nlinarith
        exact Nat.le_trans h3 h4
      exact Nat.le_trans hmul hsq
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_ge) hbsw

/-- Unconditional discharge of `ProofComplexityGenerators.HardFor dagResSystem nwAllFieldGen`. -/
theorem nwAllFieldGen_hardFor_dagRes : HardFor dagResSystem nwAllFieldGen := by
  intro c d
  obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div c d 2000 16001 1000000000000 (by omega)
  refine ⟨max 40000 n₁, fun n hn b hb π => ?_⟩
  have hlb := (nwAllFieldGen_dagRes_exp_lower_bound n (Nat.le_trans (Nat.le_max_left _ _) hn) b hb π).2
  have hpoly := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hts : nwAllFieldGen.tauSize n + 1 ≤ 2000 * n + 16001 := by
    have := nwAllFieldGen_tauSize_le n; omega
  have hpoly' : c * (nwAllFieldGen.tauSize n + 1) ^ d < 2 ^ (n / 1000000000000) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hts d)) hpoly
  have hdiv : n / 1000000000000 ≤ (n + 8) / 1000000000000 := Nat.div_le_div_right (by omega)
  exact Nat.lt_of_lt_of_le hpoly' (Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv) hlb)

/-- Unconditional `HardFor regularResSystem nwAllFieldGen`. -/
theorem nwAllFieldGen_hardFor_regularRes : HardFor regularResSystem nwAllFieldGen :=
  hardFor_of_pSimulates dagRes_pSimulates_regularRes nwAllFieldGen_hardFor_dagRes

/-- Unconditional `HardFor treeResSystem nwAllFieldGen`. -/
theorem nwAllFieldGen_hardFor_treeRes : HardFor treeResSystem nwAllFieldGen :=
  hardFor_of_pSimulates regularRes_pSimulates_treeRes nwAllFieldGen_hardFor_regularRes

/-! ## Section 4: Unified `DAGRes` / `RegularRes` / `TreeRes` ABRW Generator Synthesis -/

/-- **Unconditional ABRW `DAGRes` Generator Lower Bound Summary
(`abrw_dagRes_generator_lower_bound_summary`):**
all four linear-size Nisan–Wigderson boundary-expander generator families (`abrwLinearPCGen`,
`abrwXorAnd62PCGen`, `abrwNonlinearQuadPCGen`, and `nwAllFieldGen`) are unconditionally hard
for `dagResSystem`, `regularResSystem`, and `treeResSystem` (`¬ PolyBoundedOn`), with zero
unproved premises. -/
theorem abrw_dagRes_generator_lower_bound_summary :
    (abrwLinearPCGen.PolySize ∧
      HardFor dagResSystem abrwLinearPCGen ∧
      HardFor regularResSystem abrwLinearPCGen ∧
      HardFor treeResSystem abrwLinearPCGen ∧
      ¬ PolyBoundedOn dagResSystem abrwLinearPCGen) ∧
    (abrwXorAnd62PCGen.PolySize ∧
      HardFor dagResSystem abrwXorAnd62PCGen ∧
      HardFor regularResSystem abrwXorAnd62PCGen ∧
      HardFor treeResSystem abrwXorAnd62PCGen ∧
      ¬ PolyBoundedOn dagResSystem abrwXorAnd62PCGen) ∧
    (abrwNonlinearQuadPCGen.PolySize ∧
      HardFor dagResSystem abrwNonlinearQuadPCGen ∧
      HardFor regularResSystem abrwNonlinearQuadPCGen ∧
      HardFor treeResSystem abrwNonlinearQuadPCGen ∧
      ¬ PolyBoundedOn dagResSystem abrwNonlinearQuadPCGen) ∧
    (nwAllFieldGen.PolySize ∧
      HardFor dagResSystem nwAllFieldGen ∧
      HardFor regularResSystem nwAllFieldGen ∧
      HardFor treeResSystem nwAllFieldGen ∧
      ¬ PolyBoundedOn dagResSystem nwAllFieldGen) :=
  ⟨⟨explicitABSRWGen_polySize, abrwLinearPCGen_hardFor_dagRes, abrwLinearPCGen_hardFor_regularRes,
      abrwLinearPCGen_hardFor_treeRes, hardFor_not_polyBoundedOn abrwLinearPCGen_hardFor_dagRes⟩,
   ⟨abrwXorAnd62PCGen_polySize, abrwXorAnd62PCGen_hardFor_dagRes, abrwXorAnd62PCGen_hardFor_regularRes,
      abrwXorAnd62PCGen_hardFor_treeRes, hardFor_not_polyBoundedOn abrwXorAnd62PCGen_hardFor_dagRes⟩,
   ⟨nonlinearABSRWGen_polySize, abrwNonlinearQuadPCGen_hardFor_dagRes,
      abrwNonlinearQuadPCGen_hardFor_regularRes, abrwNonlinearQuadPCGen_hardFor_treeRes,
      hardFor_not_polyBoundedOn abrwNonlinearQuadPCGen_hardFor_dagRes⟩,
   ⟨nwAllFieldGen_polySize, nwAllFieldGen_hardFor_dagRes, nwAllFieldGen_hardFor_regularRes,
      nwAllFieldGen_hardFor_treeRes, hardFor_not_polyBoundedOn nwAllFieldGen_hardFor_dagRes⟩⟩

end PNP.ABRWDAGResGeneratorLowerBound
