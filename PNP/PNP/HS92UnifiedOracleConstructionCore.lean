/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/

import PNP.HS92BermanCollapseAndOracleBaseCore

/-!
# Homer–Selman (1992): Unified Three-Band Oracle Construction & Core Structural Theorems

This module constructs the single concrete three-band oracle `hs92Oracle : Word → Bool` via a
stage-by-stage finite-extension construction (`stageState : Nat → StageState`) and proves all
simultaneous relativized structural properties of Homer & Selman (1992):

1. **BGS Separation (`hs92_P_ne_NP`)**: `P^{hs92Oracle} ≠ NP^{hs92Oracle}` via Band-2 diagonalization.
2. **Exponential Collapse (`hs92_EXP_eq_Sigma2`)**: `EXP^{hs92Oracle} = Σ_2^{P, hs92Oracle}` via
   Band-1 `Σ_2`-grid coding of the universal `E`-language.
3. **No `P`-Inseparable Disjoint `NP` Pairs (`hs92_no_pInseparable_disjoint_np_pairs`)**: via
   Substage-2 pair killing and Rackoff's polynomial-time iterative prefix-search separator querying
   the Band-0 oracle `q0Oracle`.
4. **Isomorphism & Disjoint-Union Corollaries**: `UP = P`, `NP ∩ coNP = P`, all
   `Σ_2^{P, hs92Oracle}`-complete sets are `p`-isomorphic, and `NP^{hs92Oracle}`-complete sets are
   closed under tagged disjoint union (`hs92_unified_oracle_theorem`).

## References

- S. Homer and A. L. Selman (1992), *Oracles for Structural Properties: The Isomorphism Problem
  and Public-Key Cryptography*, J. Comput. System Sci. 44(2):287–301,
  `doi:10.1016/0022-0000(92)90023-c` (preliminary version: SCT '89, pp. 3–11,
  `doi:10.1109/sct.1989.41809`).
-/

namespace PNP.HS92

/-! ## Section 3: Three-Band Stage-by-Stage Unified Oracle Construction (`hs92Oracle`) -/

/-- Band-1 `Σ_2`-grid query word `band1Grid z u v`. -/
def band1Grid (z u v : Word) : Word := tagBand1 (pairWord z (pairWord u v))

/-- Band-2 diagonalization query word `band2Diag x w`. -/
def band2Diag (x w : Word) : Word := tagBand2 (pairWord x w)

/-- Every `band1Grid` query lies outside Band 0. -/
@[simp] theorem isBand0_band1Grid (z u v : Word) : isBand0 (band1Grid z u v) = false := rfl

/-- Every `band2Diag` query lies outside Band 0. -/
@[simp] theorem isBand0_band2Diag (x w : Word) : isBand0 (band2Diag x w) = false := rfl

/-- Injectivity of `band1Grid`. -/
theorem band1Grid_inj {z₁ u₁ v₁ z₂ u₂ v₂ : Word}
    (h : band1Grid z₁ u₁ v₁ = band1Grid z₂ u₂ v₂) : z₁ = z₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  simp only [band1Grid, tagBand1, List.cons.injEq, true_and] at h
  have h1 := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h1
  have h2 := congrArg unpairWord h1.2
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

/-- Injectivity of `band2Diag`. -/
theorem band2Diag_inj {x₁ w₁ x₂ w₂ : Word} (h : band2Diag x₁ w₁ = band2Diag x₂ w₂) :
    x₁ = x₂ ∧ w₁ = w₂ := by
  simp only [band2Diag, tagBand2, List.cons.injEq, true_and] at h
  have h1 := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1

/-- Band-1 grid queries and Band-2 diagonalization queries are disjoint. -/
theorem band1Grid_ne_band2Diag (z u v x w : Word) : band1Grid z u v ≠ band2Diag x w :=
  tagBand1_ne_tagBand2 _ _

/-- Relativized Band-2 diagonalization witness language `diagLang A ∈ NP^A`. -/
noncomputable def diagLang (A : Oracle) (x : Word) : Bool :=
  @decide (∃ w : Word, w.length = x.length ∧ A (band2Diag x w) = true) (Classical.propDecidable _)

/-- `diagLang A` belongs to `NP^A` for every oracle `A`. -/
theorem diagLang_inNP (A : Oracle) : InNP A (diagLang A) := by
  let V : Word → Bool := fun z =>
    let x := evalPrim .fst z; let w := evalPrim .snd z
    decide (w.length = x.length) && A (band2Diag x w)
  have hV : InP A V := by
    have hx := inFP_fst A; have hw := inFP_snd A
    have hlen : InP A (fun z => decide ((evalPrim .snd z).length = (evalPrim .fst z).length)) :=
      inP_of_eq (inP_and (inFP_leLen hw hx) (inFP_leLen hx hw))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp; omega)
    have hq : InP A (fun z => A (band2Diag (evalPrim .fst z) (evalPrim .snd z))) :=
      inP_query (inFP_comp (inFP_pair hx hw) (inFP_consBit A true))
    exact inP_of_eq (inP_and hlen hq) (fun z => by simp [V, band2Diag, tagBand2])
  refine ⟨V, 0, 1, hV, fun x => ?_⟩
  simp only [diagLang, @decide_eq_true_eq _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨w, hwl, hA⟩
    exact ⟨w, by unfold polyBound; simp; omega, by simp [V, evalPrim, hwl, hA]⟩
  · rintro ⟨w, _, hVw⟩
    simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hVw
    exact ⟨w, hVw.1, hVw.2⟩

/-- Universal `E^A` language on Band-1 coding inputs `z = pairWord codeW (pairWord padW inp)`:
accepts when `padW.length < z.length` and `decodeProg (bitsToNat codeW)` accepts `inp` within
`2 ^ padW.length` steps. -/
def universalELang (A : Oracle) (z : Word) : Bool :=
  let codeW := evalPrim .fst z
  let r := evalPrim .snd z
  let padW := evalPrim .fst r
  let inp := evalPrim .snd r
  let fuel := if padW.length < z.length then 2 ^ padW.length else 1
  (runProg A (decodeProg (bitsToNat codeW)) inp fuel).1 == some [true]

-- Stage threshold `bgsNeed k` ensuring `polyBound c d (3 * m + 10) ≤ 2 ^ m` for machine index `k`.
private noncomputable def bgsNeed (k : Nat) : Nat :=
  let cd := Nat.unpair (Nat.unpair k).2
  Classical.choose (polyBound_three_mul_le_two_pow_eventually cd.1 cd.2)

/-- Strictly increasing BGS diagonalization stage schedule `bgsStage : Nat → Nat`. -/
noncomputable def bgsStage : Nat → Nat
  | 0 => max (bgsNeed 0) 2
  | k + 1 => max (bgsStage k + 1) (bgsNeed (k + 1))

/-- `bgsStage` is strictly increasing. -/
theorem bgsStage_strictMono : StrictMono bgsStage :=
  strictMono_nat_of_lt_succ fun k => by
    simp only [bgsStage]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- Lower bound `k ≤ bgsStage k`. -/
theorem le_bgsStage (k : Nat) : k ≤ bgsStage k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : bgsStage k < bgsStage (k + 1) := bgsStage_strictMono (Nat.lt_succ_self k)
    omega

/-- Clock domination at stage `bgsStage k`: `polyBound c d (3 * bgsStage k + 10) ≤ 2 ^ bgsStage k`. -/
theorem bgsStage_clock (k : Nat) :
    let cd := Nat.unpair (Nat.unpair k).2
    polyBound cd.1 cd.2 (3 * bgsStage k + 10) ≤ 2 ^ bgsStage k := by
  have hge : bgsNeed k ≤ bgsStage k := by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_right _ _
  exact Classical.choose_spec (polyBound_three_mul_le_two_pow_eventually _ _) (bgsStage k) hge

-- Helper: deduplicate a list of words without increasing length.
private def dedupWords : List Word → List Word
  | [] => []
  | x :: xs => if x ∈ xs then dedupWords xs else x :: dedupWords xs

private theorem dedupWords_length_le (l : List Word) : (dedupWords l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupWords]
  | cons x xs ih =>
    simp only [dedupWords]
    split_ifs <;> simp <;> omega

private theorem mem_dedupWords_iff {l : List Word} {x : Word} : x ∈ dedupWords l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupWords]
  | cons y ys ih =>
    simp only [dedupWords]
    split_ifs with h
    · rw [ih]; constructor
      · exact fun hx => List.mem_cons_of_mem y hx
      · intro hx; cases List.mem_cons.mp hx with
        | inl heq => rw [heq]; exact h
        | inr hmem => exact hmem
    · simp [ih]

-- Helper: freeze unfixed Band-1/2 queries `qs` to `false`, preserving `TabNoConflict`.
private def freezeDefaultFalse (fixed : List (Word × Bool)) (qs : List Word) : List (Word × Bool) :=
  (dedupWords (qs.filter (fun q => !isBand0 q && (tableLookupList fixed q).isNone))).map (fun q => (q, false))

private theorem freezeDefaultFalse_length_le (fixed : List (Word × Bool)) (qs : List Word) :
    (freezeDefaultFalse fixed qs).length ≤ qs.length := by
  unfold freezeDefaultFalse
  rw [List.length_map]
  exact le_trans (dedupWords_length_le _) (List.length_filter_le _ _)

private theorem freezeDefaultFalse_mem_iff {fixed : List (Word × Bool)} {qs : List Word} {q : Word} {b : Bool} :
    (q, b) ∈ freezeDefaultFalse fixed qs ↔
      b = false ∧ q ∈ qs ∧ isBand0 q = false ∧ tableLookupList fixed q = none := by
  unfold freezeDefaultFalse
  simp only [List.mem_map, Prod.mk.injEq, mem_dedupWords_iff, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨q', ⟨hq', hb0, hnone⟩, rfl, rfl⟩; exact ⟨rfl, hq', hb0, hnone⟩
  · rintro ⟨rfl, hq, hb0, hnone⟩; exact ⟨q, ⟨hq, hb0, hnone⟩, rfl, rfl⟩

private theorem tabNoConflict_append_freezeDefaultFalse {fixed : List (Word × Bool)}
    (hnc : TabNoConflict fixed) (qs : List Word) :
    TabNoConflict (fixed ++ freezeDefaultFalse fixed qs) := by
  intro q b₁ b₂ h1 h2
  simp only [List.mem_append] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hnc q b₁ b₂ h1 h2
  · rw [freezeDefaultFalse_mem_iff] at h2
    exact absurd h1 (not_mem_of_tableLookupList_eq_none h2.2.2.2 b₁)
  · rw [freezeDefaultFalse_mem_iff] at h1
    exact absurd h2 (not_mem_of_tableLookupList_eq_none h1.2.2.2 b₂)
  · rw [freezeDefaultFalse_mem_iff] at h1 h2; rw [h1.1, h2.1]

private theorem freezeDefaultFalse_covers {fixed : List (Word × Bool)} {qs : List Word} {q : Word}
    (hq : q ∈ qs) (hb0 : isBand0 q = false) :
    (q, patchOracle q0Oracle fixed q) ∈ fixed ++ freezeDefaultFalse fixed qs := by
  simp only [patchOracle, hb0, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  cases hlu : tableLookupList fixed q with
  | some b => exact Or.inl (mem_of_tableLookupList_eq_some hlu)
  | none => exact Or.inr (freezeDefaultFalse_mem_iff.mpr ⟨rfl, hq, hb0, hlu⟩)

-- Helper: freeze unfixed entries from a key-distinct Band-1/2 entry list `entries`.
private def freezeFreshEntries (fixed entries : List (Word × Bool)) : List (Word × Bool) :=
  entries.filter (fun e => (tableLookupList fixed e.1).isNone)

private theorem freezeFreshEntries_length_le (fixed entries : List (Word × Bool)) :
    (freezeFreshEntries fixed entries).length ≤ entries.length :=
  List.length_filter_le _ _

private theorem tabNoConflict_append_freezeFreshEntries {fixed entries : List (Word × Bool)}
    (hncF : TabNoConflict fixed) (hncE : TabNoConflict entries) :
    TabNoConflict (fixed ++ freezeFreshEntries fixed entries) := by
  intro q b₁ b₂ h1 h2
  simp only [List.mem_append, freezeFreshEntries, List.mem_filter, Option.isNone_iff_eq_none] at h1 h2
  rcases h1 with h1 | ⟨h1, hn1⟩ <;> rcases h2 with h2 | ⟨h2, hn2⟩
  · exact hncF q b₁ b₂ h1 h2
  · exact absurd h1 (not_mem_of_tableLookupList_eq_none hn2 b₁)
  · exact absurd h2 (not_mem_of_tableLookupList_eq_none hn1 b₂)
  · exact hncE q b₁ b₂ h1 h2

-- Extract row `u` from a Band-1 grid query for a given `z`.
private def extractGridRow (z q : Word) : Option Word :=
  match q with
  | false :: true :: rest =>
    match unpairWord rest with
    | some (z', r2) => if z' = z then (unpairWord r2).map Prod.fst else none
    | none => none
  | _ => none

-- Extract column `v` from a Band-1 grid query for a given `(z, u)`.
private def extractGridCol (z u q : Word) : Option Word :=
  match q with
  | false :: true :: rest =>
    match unpairWord rest with
    | some (z', r2) =>
      if z' = z then
        match unpairWord r2 with
        | some (u', v) => if u' = u then some v else none
        | none => none
      else none
    | none => none
  | _ => none

-- Extract `x` from a Band-2 diagonal query `band2Diag x w`.
private def extractDiagX (q : Word) : Option Word :=
  match q with
  | true :: rest => (unpairWord rest).map Prod.fst
  | _ => none

-- Extract `w` from a Band-2 diagonal query `band2Diag x w` for a fixed `x`.
private def extractDiagW (x q : Word) : Option Word :=
  match q with
  | true :: rest =>
    match unpairWord rest with
    | some (x', w) => if x' = x then some w else none
    | none => none
  | _ => none

private theorem extractGridRow_band1Grid (z u v : Word) : extractGridRow z (band1Grid z u v) = some u := by
  simp [extractGridRow, band1Grid, tagBand1]

private theorem extractGridCol_band1Grid (z u v : Word) : extractGridCol z u (band1Grid z u v) = some v := by
  simp [extractGridCol, band1Grid, tagBand1]

private theorem extractDiagX_band2Diag (x w : Word) : extractDiagX (band2Diag x w) = some x := by
  simp [extractDiagX, band2Diag, tagBand2]

private theorem extractDiagW_band2Diag (x w : Word) : extractDiagW x (band2Diag x w) = some w := by
  simp [extractDiagW, band2Diag, tagBand2]

/-- State carried across stages of the unified Homer–Selman oracle construction. -/
structure StageState where
  -- All Band-1/2 oracle entries fixed so far (monotonically extended).
  fixed : List (Word × Bool)
  -- All simulation and pair-killing queries added so far (bounded by `2 ^ (2 * m + 2)`).
  simQueries : List Word
  -- List of killed disjoint-pair indices `Nat.pair i j`.
  killed : List Nat

-- All `(u, v)` cells of length `L × L` for Band-1 `Σ_2`-grid coding.
private def gridCells (L : Nat) : List (Word × Word) :=
  (wordsOfLen L).flatMap (fun u => (wordsOfLen L).map (fun v => (u, v)))

private theorem gridCells_length (L : Nat) : (gridCells L).length = 2 ^ L * 2 ^ L := by
  unfold gridCells
  have h : ∀ l : List Word,
      (l.flatMap (fun u => (wordsOfLen L).map (fun v => (u, v)))).length = l.length * 2 ^ L := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp [List.flatMap_cons, List.length_append, List.length_map, wordsOfLen_length, ih,
        Nat.succ_mul, Nat.add_comm]
  rw [h, wordsOfLen_length]

private theorem mem_gridCells_iff {L : Nat} {uv : Word × Word} :
    uv ∈ gridCells L ↔ uv.1.length = L ∧ uv.2.length = L := by
  rcases uv with ⟨u, v⟩
  simp only [gridCells, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨u', hu', v', hv', rfl, rfl⟩; exact ⟨hu', hv'⟩
  · rintro ⟨hu, hv⟩; exact ⟨u, hu, v, hv, rfl, rfl⟩

-- Grid entries written for word `z` of length `m` during Substage 1.
open Classical in
private noncomputable def expCodeGrid (m : Nat) (z : Word) (acc : Bool) (sim1 : List Word) :
    List (Word × Bool) :=
  let L := 2 * m + 4
  let pred : Word × Word → Bool :=
    if acc then
      let touchedRows := sim1.filterMap (extractGridRow z)
      if h : ∃ u : Word, u.length = L ∧ u ∉ touchedRows then
        fun uv => decide (uv.1 = Classical.choose h)
      else fun _ => false
    else fun _ => false
  (gridCells L).map (fun uv => (band1Grid z uv.1 uv.2, pred uv))

private theorem expCodeGrid_length (m : Nat) (z : Word) (acc : Bool) (sim1 : List Word) :
    (expCodeGrid m z acc sim1).length = 2 ^ (4 * m + 8) := by
  unfold expCodeGrid
  rw [List.length_map, gridCells_length, ← Nat.pow_add]
  congr 1; omega

private theorem expCodeGrid_tabNoConflict (m : Nat) (z : Word) (acc : Bool) (sim1 : List Word) :
    TabNoConflict (expCodeGrid m z acc sim1) := by
  unfold expCodeGrid
  intro q b₁ b₂ h1 h2
  simp only [List.mem_map, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨⟨u1, v1⟩, _, hq1, rfl⟩
  rcases h2 with ⟨⟨u2, v2⟩, _, hq2, rfl⟩
  have hinj := band1Grid_inj (hq1.trans hq2.symm)
  have hu : u1 = u2 := hinj.2.1
  have hv : v1 = v2 := hinj.2.2
  subst hu; subst hv; rfl

private theorem expCodeGrid_mem (m : Nat) (z : Word) (acc : Bool) (sim1 : List Word)
    {e : Word × Bool} (he : e ∈ expCodeGrid m z acc sim1) :
    ∃ u v, u.length = 2 * m + 4 ∧ v.length = 2 * m + 4 ∧ e.1 = band1Grid z u v := by
  unfold expCodeGrid at he
  simp only [List.mem_map] at he
  rcases he with ⟨⟨u, v⟩, huv, rfl⟩
  rw [mem_gridCells_iff] at huv
  exact ⟨u, v, huv.1, huv.2, rfl⟩

-- Substage 1 single-word coding step for `z ∈ wordsOfLen m`.
open Classical in
private noncomputable def expCodeOne (m : Nat) (st : StageState) (z : Word) : StageState :=
  let codeW := evalPrim .fst z
  let r := evalPrim .snd z
  let padW := evalPrim .fst r
  let inp := evalPrim .snd r
  let fuel := if padW.length < m then 2 ^ padW.length else 1
  let res := runProg (patchOracle q0Oracle st.fixed) (decodeProg (bitsToNat codeW)) inp fuel
  let simNew := freezeDefaultFalse st.fixed res.2.2
  let fixed1 := st.fixed ++ simNew
  let sim1 := st.simQueries ++ simNew.map Prod.fst
  let freshGrid := freezeFreshEntries fixed1 (expCodeGrid m z (res.1 == some [true]) sim1)
  ⟨fixed1 ++ freshGrid, sim1, st.killed⟩

-- Substage 1: code all `z ∈ wordsOfLen m` into Band-1 `Σ_2`-grids.
private noncomputable def substage1 (m : Nat) (st : StageState) : StageState :=
  (wordsOfLen m).foldl (expCodeOne m) st

-- Witness bundle for Substage 2 pair-killing at stage `m`.
private structure PairKillWitness where
  x : Word
  w₁ : Word
  w₂ : Word
  Δ : List (Word × Bool)

-- Validity predicate for a Substage 2 pair-killing witness at stage `m`.
private def PairKillValid (m : Nat) (fixed : List (Word × Bool)) (pIdx : Nat)
    (w : PairKillWitness) : Prop :=
  let ij := Nat.unpair pIdx
  let p1 := Nat.unpair ij.1; let cd1 := Nat.unpair p1.2
  let p2 := Nat.unpair ij.2; let cd2 := Nat.unpair p2.2
  polyBound cd1.1 cd1.2 w.x.length + polyBound cd2.1 cd2.2 w.x.length ≤ 2 ^ m ∧
  w.w₁.length ≤ polyBound cd1.1 cd1.2 w.x.length ∧
  w.w₂.length ≤ polyBound cd2.1 cd2.2 w.x.length ∧
  w.Δ.length ≤ 2 ^ m ∧
  (∀ e ∈ w.Δ, isBand0 e.1 = false) ∧
  TabNoConflict (fixed ++ w.Δ) ∧
  (let r₁ := runProg (patchOracle q0Oracle (fixed ++ w.Δ)) (decodeProg p1.1) (pairWord w.x w.w₁)
      (polyBound cd1.1 cd1.2 w.x.length)
   r₁.1 = some [true] ∧ ∀ q' ∈ r₁.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ fixed ++ w.Δ) ∧
  (let r₂ := runProg (patchOracle q0Oracle (fixed ++ w.Δ)) (decodeProg p2.1) (pairWord w.x w.w₂)
      (polyBound cd2.1 cd2.2 w.x.length)
   r₂.1 = some [true] ∧ ∀ q' ∈ r₂.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ fixed ++ w.Δ)

-- Existence predicate for Substage 2 pair-killing at stage `m`.
private def PairKillCond (m : Nat) (fixed : List (Word × Bool)) (pIdx : Nat) : Prop :=
  ∃ w : PairKillWitness, PairKillValid m fixed pIdx w

-- Substage 2 single-pair killing check for `pIdx = Nat.pair i j ≤ m`.
open Classical in
private noncomputable def pairKillOne (m : Nat) (st : StageState) (pIdx : Nat) : StageState :=
  if pIdx ∈ st.killed then st
  else if h : PairKillCond m st.fixed pIdx then
    let Δ := (Classical.choose h).Δ
    ⟨st.fixed ++ Δ, st.simQueries ++ Δ.map Prod.fst, pIdx :: st.killed⟩
  else st

-- Substage 2: attempt to kill every active pair `pIdx ≤ m`.
private noncomputable def substage2 (m : Nat) (st : StageState) : StageState :=
  (List.range (m + 1)).foldl (pairKillOne m) st

-- Substage 3: if `m = bgsStage k`, diagonalize against deterministic `P`-machine `k` on Band 2.
open Classical in
private noncomputable def substage3 (m : Nat) (st : StageState) : StageState :=
  if hk : ∃ k : Nat, bgsStage k = m then
    let k := Classical.choose hk
    let pk := Nat.unpair k; let cd := Nat.unpair pk.2
    let L := 3 * m + 10
    let touchedX := st.simQueries.filterMap extractDiagX
    if hx : ∃ x : Word, x.length = L ∧ x ∉ touchedX then
      let xk := Classical.choose hx
      let res := runProg (patchOracle q0Oracle st.fixed) (decodeProg pk.1) xk (polyBound cd.1 cd.2 L)
      let simNew := freezeDefaultFalse st.fixed res.2.2
      let fixed1 := st.fixed ++ simNew
      let sim1 := st.simQueries ++ simNew.map Prod.fst
      if res.1 == some [true] then
        let diagEntries := (wordsOfLen L).map (fun w => (band2Diag xk w, false))
        ⟨fixed1 ++ freezeFreshEntries fixed1 diagEntries, sim1, st.killed⟩
      else
        let touchedW := sim1.filterMap (extractDiagW xk)
        if hw : ∃ w : Word, w.length = L ∧ w ∉ touchedW then
          let wk := Classical.choose hw
          ⟨fixed1 ++ freezeFreshEntries fixed1 [(band2Diag xk wk, true)], sim1, st.killed⟩
        else ⟨fixed1, sim1, st.killed⟩
    else st
  else st

/-- Stage-by-stage state sequence `stageState : Nat → StageState` of the unified oracle construction. -/
noncomputable def stageState : Nat → StageState
  | 0 => ⟨[], [], []⟩
  | m + 1 => substage3 m (substage2 m (substage1 m (stageState m)))

/-- **The Unified Homer–Selman (1992) Concrete Oracle `hs92Oracle`:**
Answers Band-0 queries via `q0Oracle` and Band-1/2 queries via the monotonic limit of `stageState`. -/
noncomputable def hs92Oracle : Oracle := fun q =>
  if isBand0 q then q0Oracle q
  else @decide (∃ m : Nat, (q, true) ∈ (stageState m).fixed) (Classical.propDecidable _)

/-- `hs92Oracle` agrees identically with `q0Oracle` on Band 0. -/
theorem hs92Oracle_band0 {q : Word} (hb : isBand0 q = true) : hs92Oracle q = q0Oracle q := by
  simp [hs92Oracle, hb]

-- Prefix monotonicity helper: `expCodeOne`, `pairKillOne`, `substage3` only append to `fixed`.
private theorem expCodeOne_fixed_prefix (m : Nat) (st : StageState) (z : Word) :
    ∃ ext, (expCodeOne m st z).fixed = st.fixed ++ ext := by
  dsimp only [expCodeOne]
  exact ⟨_, List.append_assoc _ _ _⟩

private theorem substage1_fixed_prefix (m : Nat) (st : StageState) :
    ∃ ext, (substage1 m st).fixed = st.fixed ++ ext := by
  unfold substage1
  generalize wordsOfLen m = ws
  induction ws generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons z zs ih =>
    obtain ⟨e1, h1⟩ := expCodeOne_fixed_prefix m st z
    obtain ⟨e2, h2⟩ := ih (expCodeOne m st z)
    exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

open Classical in
private theorem pairKillOne_fixed_prefix (m : Nat) (st : StageState) (pIdx : Nat) :
    ∃ ext, (pairKillOne m st pIdx).fixed = st.fixed ++ ext := by
  unfold pairKillOne
  by_cases h1 : pIdx ∈ st.killed
  · simp [h1]
  · by_cases h2 : PairKillCond m st.fixed pIdx
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; exact ⟨_, rfl⟩
    · simp [h1, h2]

private theorem substage2_fixed_prefix (m : Nat) (st : StageState) :
    ∃ ext, (substage2 m st).fixed = st.fixed ++ ext := by
  unfold substage2
  generalize List.range (m + 1) = ps
  induction ps generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons p ps ih =>
    obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m st p
    obtain ⟨e2, h2⟩ := ih (pairKillOne m st p)
    exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

open Classical in
private theorem substage3_fixed_prefix (m : Nat) (st : StageState) :
    ∃ ext, (substage3 m st).fixed = st.fixed ++ ext := by
  unfold substage3
  by_cases hk : ∃ k : Nat, bgsStage k = m
  · simp only [hk, ↓reduceDIte]
    set k := Classical.choose hk
    set pk := Nat.unpair k
    set cd := Nat.unpair pk.2
    by_cases hx : ∃ x : Word, x.length = 3 * m + 10 ∧ x ∉ st.simQueries.filterMap extractDiagX
    · simp only [hx, ↓reduceDIte]
      set xk := Classical.choose hx
      set res := runProg (patchOracle q0Oracle st.fixed) (decodeProg pk.1) xk
        (polyBound cd.1 cd.2 (3 * m + 10))
      by_cases hacc : (res.1 == some [true]) = true
      · simp only [hacc, ↓reduceIte]; exact ⟨_, List.append_assoc _ _ _⟩
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : ∃ w : Word, w.length = 3 * m + 10 ∧
            w ∉ (st.simQueries ++ (freezeDefaultFalse st.fixed res.2.2).map Prod.fst).filterMap
              (extractDiagW xk)
        · simp only [hw, ↓reduceDIte]; exact ⟨_, List.append_assoc _ _ _⟩
        · simp only [hw, ↓reduceDIte]; exact ⟨_, rfl⟩
    · simp only [hx, ↓reduceDIte]; exact ⟨[], by simp⟩
  · simp only [hk, ↓reduceDIte]; exact ⟨[], by simp⟩

/-- Monotonicity of `stageState`: every entry fixed at stage `m₁` remains fixed at all `m₂ ≥ m₁`. -/
theorem stageState_fixed_mono {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    ∀ e ∈ (stageState m₁).fixed, e ∈ (stageState m₂).fixed := by
  induction m₂ with
  | zero =>
    have hm0 : m₁ = 0 := by omega
    subst hm0; exact fun _ h => h
  | succ m ih =>
    cases eq_or_lt_of_le hle with
    | inl h => subst h; exact fun _ he => he
    | inr hlt =>
      intro e he
      have hm := ih (Nat.lt_succ_iff.mp hlt) e he
      obtain ⟨e1, h1⟩ := substage1_fixed_prefix m (stageState m)
      obtain ⟨e2, h2⟩ := substage2_fixed_prefix m (substage1 m (stageState m))
      obtain ⟨e3, h3⟩ := substage3_fixed_prefix m (substage2 m (substage1 m (stageState m)))
      rw [stageState, h3, h2, h1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))

-- Core invariant maintained across all stages `m` of `stageState m`.
private def StageInv (m : Nat) (st : StageState) : Prop :=
  (∀ e ∈ st.fixed, isBand0 e.1 = false) ∧
  TabNoConflict st.fixed ∧
  st.fixed.length ≤ 2 ^ (5 * m + 12) ∧
  st.simQueries.length ≤ 2 ^ (2 * m + 2) ∧
  ∀ e ∈ st.fixed,
    e.1 ∈ st.simQueries ∨
    (∃ z u v, z.length < m ∧ e.1 = band1Grid z u v) ∨
    (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)

-- Invariant preservation through Substage 1 (folding over `wordsOfLen m`).
private theorem substage1_inv (m : Nat) (st : StageState) (hInv : StageInv m st) :
    let st1 := substage1 m st
    (∀ e ∈ st1.fixed, isBand0 e.1 = false) ∧
    TabNoConflict st1.fixed ∧
    st1.fixed.length ≤ st.fixed.length + 2 ^ m * (2 ^ m + 2 ^ (4 * m + 8)) ∧
    st1.simQueries.length ≤ st.simQueries.length + 2 ^ (2 * m) ∧
    (∀ e ∈ st1.fixed,
      e.1 ∈ st1.simQueries ∨
      (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
  have hfold : ∀ (ws : List Word) (s : StageState),
      (∀ z ∈ ws, z.length = m) →
      (∀ e ∈ s.fixed, isBand0 e.1 = false) →
      TabNoConflict s.fixed →
      (∀ e ∈ s.fixed, e.1 ∈ s.simQueries ∨
        (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) →
      let s' := ws.foldl (expCodeOne m) s
      (∀ e ∈ s'.fixed, isBand0 e.1 = false) ∧
      TabNoConflict s'.fixed ∧
      s'.fixed.length ≤ s.fixed.length + ws.length * (2 ^ m + 2 ^ (4 * m + 8)) ∧
      s'.simQueries.length ≤ s.simQueries.length + ws.length * 2 ^ m ∧
      (∀ e ∈ s'.fixed, e.1 ∈ s'.simQueries ∨
        (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
    intro ws; induction ws with
    | nil =>
      intro s _ hb hnc hsrc; exact ⟨hb, hnc, by simp, by simp, hsrc⟩
    | cons z zs ih =>
      intro s hlen hb hnc hsrc
      rw [List.foldl_cons]
      have hz : z.length = m := hlen z (by simp)
      set s1 := expCodeOne m s z
      set fuel := if (evalPrim .fst (evalPrim .snd z)).length < m then
        2 ^ (evalPrim .fst (evalPrim .snd z)).length else 1
      set res := runProg (patchOracle q0Oracle s.fixed) (decodeProg (bitsToNat (evalPrim .fst z)))
        (evalPrim .snd (evalPrim .snd z)) fuel
      have hfuel_le : fuel ≤ 2 ^ m := by
        unfold fuel
        split_ifs with hlt
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.one_le_pow m 2 (by omega)
      have hqlen : res.2.2.length ≤ 2 ^ m := by
        have hinv := (runProg_invariants (patchOracle q0Oracle s.fixed) fuel
          (decodeProg (bitsToNat (evalPrim .fst z))) (evalPrim .snd (evalPrim .snd z))).2.1
        change res.2.2.length + res.2.1 ≤ fuel at hinv
        omega
      have hs1_b0 : ∀ e ∈ s1.fixed, isBand0 e.1 = false := by
        intro e he; simp only [s1, expCodeOne, List.mem_append] at he
        rcases he with (he | he) | he
        · exact hb e he
        · exact (freezeDefaultFalse_mem_iff.mp he).2.2.1
        · simp only [freezeFreshEntries, List.mem_filter] at he
          obtain ⟨u, v, _, _, heq⟩ := expCodeGrid_mem m z _ _ he.1
          rw [heq]; rfl
      have hs1_nc : TabNoConflict s1.fixed := by
        dsimp only [s1, expCodeOne]
        exact tabNoConflict_append_freezeFreshEntries (tabNoConflict_append_freezeDefaultFalse hnc _)
          (expCodeGrid_tabNoConflict m z _ _)
      have hs1_simLen : s1.simQueries.length ≤ s.simQueries.length + 2 ^ m := by
        simp only [s1, expCodeOne, List.length_append, List.length_map]
        have := freezeDefaultFalse_length_le s.fixed res.2.2
        change s.simQueries.length + (freezeDefaultFalse s.fixed res.2.2).length ≤ s.simQueries.length + 2 ^ m
        omega
      have hs1_fixLen : s1.fixed.length ≤ s.fixed.length + (2 ^ m + 2 ^ (4 * m + 8)) := by
        simp only [s1, expCodeOne, List.length_append]
        have h1 := freezeDefaultFalse_length_le s.fixed res.2.2
        have h2 := freezeFreshEntries_length_le (s.fixed ++ freezeDefaultFalse s.fixed res.2.2)
          (expCodeGrid m z (res.1 == some [true]) (s.simQueries ++ (freezeDefaultFalse s.fixed res.2.2).map Prod.fst))
        rw [expCodeGrid_length] at h2
        change s.fixed.length + (freezeDefaultFalse s.fixed res.2.2).length +
          (freezeFreshEntries (s.fixed ++ freezeDefaultFalse s.fixed res.2.2)
            (expCodeGrid m z (res.1 == some [true])
              (s.simQueries ++ (freezeDefaultFalse s.fixed res.2.2).map Prod.fst))).length ≤ _
        omega
      have hs1_src : ∀ e ∈ s1.fixed, e.1 ∈ s1.simQueries ∨
          (∃ z' u v, z'.length ≤ m ∧ e.1 = band1Grid z' u v) ∨
          (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w) := by
        intro e he; simp only [s1, expCodeOne, List.mem_append] at he
        rcases he with (he | he) | he
        · rcases hsrc e he with h1 | h2 | h3
          · exact Or.inl (by simp only [s1, expCodeOne, List.mem_append]; exact Or.inl h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · exact Or.inl (by simp only [s1, expCodeOne, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩)
        · simp only [freezeFreshEntries, List.mem_filter] at he
          obtain ⟨u, v, _, _, heq⟩ := expCodeGrid_mem m z _ _ he.1
          exact Or.inr (Or.inl ⟨z, u, v, by omega, heq⟩)
      obtain ⟨hb', hnc', hfl', hsl', hsrc'⟩ := ih s1 (fun z' hz' => hlen z' (by simp [hz'])) hs1_b0 hs1_nc hs1_src
      refine ⟨hb', hnc', ?_, ?_, hsrc'⟩
      · simp only [List.length_cons]; nlinarith
      · simp only [List.length_cons]; nlinarith
  have h1 := hfold (wordsOfLen m) st (fun z hz => (mem_wordsOfLen_iff m z).mp hz) hInv.1 hInv.2.1
    (fun e he => by
      rcases hInv.2.2.2.2 e he with h1 | ⟨z, u, v, hzl, hq⟩ | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨z, u, v, by omega, hq⟩)
      · exact Or.inr (Or.inr h3))
  rcases h1 with ⟨hb, hnc, hfl, hsl, hsrc⟩
  rw [wordsOfLen_length] at hfl hsl
  have hpow2 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow2] at hsl
  exact ⟨hb, hnc, hfl, hsl, hsrc⟩

-- Invariant preservation through Substage 2 (folding over `List.range (m + 1)`).
open Classical in
private theorem substage2_inv (m : Nat) (st : StageState)
    (hb : ∀ e ∈ st.fixed, isBand0 e.1 = false) (hnc : TabNoConflict st.fixed)
    (hsrc : ∀ e ∈ st.fixed, e.1 ∈ st.simQueries ∨
      (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) :
    let st2 := substage2 m st
    (∀ e ∈ st2.fixed, isBand0 e.1 = false) ∧
    TabNoConflict st2.fixed ∧
    st2.fixed.length ≤ st.fixed.length + (m + 1) * 2 ^ m ∧
    st2.simQueries.length ≤ st.simQueries.length + (m + 1) * 2 ^ m ∧
    (∀ e ∈ st2.fixed, e.1 ∈ st2.simQueries ∨
      (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
  have hfold : ∀ (ps : List Nat) (s : StageState),
      (∀ e ∈ s.fixed, isBand0 e.1 = false) →
      TabNoConflict s.fixed →
      (∀ e ∈ s.fixed, e.1 ∈ s.simQueries ∨
        (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) →
      let s' := ps.foldl (pairKillOne m) s
      (∀ e ∈ s'.fixed, isBand0 e.1 = false) ∧
      TabNoConflict s'.fixed ∧
      s'.fixed.length ≤ s.fixed.length + ps.length * 2 ^ m ∧
      s'.simQueries.length ≤ s.simQueries.length + ps.length * 2 ^ m ∧
      (∀ e ∈ s'.fixed, e.1 ∈ s'.simQueries ∨
        (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
    intro ps; induction ps with
    | nil => intro s hb0 hnc0 hsrc0; exact ⟨hb0, hnc0, by simp, by simp, hsrc0⟩
    | cons p ps ih =>
      intro s hb0 hnc0 hsrc0
      rw [List.foldl_cons]
      set s1 := pairKillOne m s p
      have hs1 : (∀ e ∈ s1.fixed, isBand0 e.1 = false) ∧ TabNoConflict s1.fixed ∧
          s1.fixed.length ≤ s.fixed.length + 2 ^ m ∧ s1.simQueries.length ≤ s.simQueries.length + 2 ^ m ∧
          (∀ e ∈ s1.fixed, e.1 ∈ s1.simQueries ∨
            (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
            (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
        dsimp only [s1, pairKillOne]
        by_cases h1 : p ∈ s.killed
        · simp only [h1, ↓reduceIte]
          exact ⟨hb0, hnc0, Nat.le_add_right _ _, Nat.le_add_right _ _, hsrc0⟩
        · by_cases h2 : PairKillCond m s.fixed p
          · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            have hspec : PairKillValid m s.fixed p (Classical.choose h2) := Classical.choose_spec h2
            rcases hspec with ⟨_, _, _, hΔlen, hΔb0, hΔnc, _, _⟩
            refine ⟨fun e he => by
              simp only [List.mem_append] at he; rcases he with he | he; exact hb0 e he; exact hΔb0 e he,
              hΔnc, by simp; omega, by simp; omega, fun e he => by
                simp only [List.mem_append] at he
                rcases he with he | he
                · rcases hsrc0 e he with ha | hb' | hc
                  · exact Or.inl (List.mem_append_left _ ha)
                  · exact Or.inr (Or.inl hb')
                  · exact Or.inr (Or.inr hc)
                · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
          · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            exact ⟨hb0, hnc0, Nat.le_add_right _ _, Nat.le_add_right _ _, hsrc0⟩
      obtain ⟨hb', hnc', hfl', hsl', hsrc'⟩ := ih s1 hs1.1 hs1.2.1 hs1.2.2.2.2
      exact ⟨hb', hnc', by simp only [List.length_cons]; nlinarith,
        by simp only [List.length_cons]; nlinarith, hsrc'⟩
  simpa [substage2, List.length_range] using hfold (List.range (m + 1)) st hb hnc hsrc

-- Invariant preservation through Substage 3.
open Classical in
private theorem substage3_inv (m : Nat) (st : StageState)
    (hb : ∀ e ∈ st.fixed, isBand0 e.1 = false) (hnc : TabNoConflict st.fixed)
    (hsrc : ∀ e ∈ st.fixed, e.1 ∈ st.simQueries ∨
      (∃ z u v, z.length ≤ m ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) :
    let st3 := substage3 m st
    (∀ e ∈ st3.fixed, isBand0 e.1 = false) ∧
    TabNoConflict st3.fixed ∧
    st3.fixed.length ≤ st.fixed.length + (2 ^ m + 2 ^ (3 * m + 10)) ∧
    st3.simQueries.length ≤ st.simQueries.length + 2 ^ m ∧
    (∀ e ∈ st3.fixed, e.1 ∈ st3.simQueries ∨
      (∃ z u v, z.length < m + 1 ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m + 1 ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
  have hsrcLift : ∀ e ∈ st.fixed, e.1 ∈ st.simQueries ∨
      (∃ z u v, z.length < m + 1 ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m + 1 ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w) := fun e he => by
    rcases hsrc e he with h1 | ⟨z, u, v, hz, hq⟩ | ⟨r, x, w, hr, hx, hq⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨z, u, v, by omega, hq⟩)
    · exact Or.inr (Or.inr ⟨r, x, w, by omega, hx, hq⟩)
  dsimp only [substage3]
  by_cases hk : ∃ k : Nat, bgsStage k = m
  · simp only [hk, ↓reduceDIte]
    set k := Classical.choose hk
    set pk := Nat.unpair k
    set cd := Nat.unpair pk.2
    have hclk : polyBound cd.1 cd.2 (3 * m + 10) ≤ 2 ^ m := by
      have hkm : bgsStage k = m := Classical.choose_spec hk
      have := bgsStage_clock k; rw [hkm] at this; exact this
    by_cases hx : ∃ x : Word, x.length = 3 * m + 10 ∧ x ∉ st.simQueries.filterMap extractDiagX
    · simp only [hx, ↓reduceDIte]
      set xk := Classical.choose hx
      set res := runProg (patchOracle q0Oracle st.fixed) (decodeProg pk.1) xk (polyBound cd.1 cd.2 (3 * m + 10))
      have hqle : res.2.2.length ≤ 2 ^ m := by
        have hinv := (runProg_invariants (patchOracle q0Oracle st.fixed)
          (polyBound cd.1 cd.2 (3 * m + 10)) (decodeProg pk.1) xk).2.1
        change res.2.2.length + res.2.1 ≤ polyBound cd.1 cd.2 (3 * m + 10) at hinv
        omega
      by_cases hacc : (res.1 == some [true]) = true
      · simp only [hacc, ↓reduceIte]
        have hncDiag : TabNoConflict ((wordsOfLen (3 * m + 10)).map (fun w => (band2Diag xk w, false))) := by
          intro q b₁ b₂ h1 h2
          simp only [List.mem_map, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, rfl⟩; rfl
        refine ⟨?_, tabNoConflict_append_freezeFreshEntries (tabNoConflict_append_freezeDefaultFalse hnc _) hncDiag,
          ?_, ?_, ?_⟩
        · intro e he; simp only [List.mem_append, freezeFreshEntries, List.mem_filter, List.mem_map] at he
          rcases he with (he | he) | ⟨⟨_, _, rfl⟩, _⟩
          · exact hb e he
          · exact (freezeDefaultFalse_mem_iff.mp he).2.2.1
          · rfl
        · simp only [List.length_append]
          have h1 := freezeDefaultFalse_length_le st.fixed res.2.2
          have h2 := freezeFreshEntries_length_le (st.fixed ++ freezeDefaultFalse st.fixed res.2.2)
            ((wordsOfLen (3 * m + 10)).map (fun w => (band2Diag xk w, false)))
          simp only [List.length_map, wordsOfLen_length] at h2; omega
        · simp only [List.length_append, List.length_map]
          have := freezeDefaultFalse_length_le st.fixed res.2.2; omega
        · intro e he; simp only [List.mem_append, freezeFreshEntries, List.mem_filter, List.mem_map] at he
          rcases he with (he | he) | ⟨⟨w, _, rfl⟩, _⟩
          · rcases hsrcLift e he with h1 | h2 | h3
            · exact Or.inl (List.mem_append_left _ h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
          · exact Or.inr (Or.inr ⟨m, xk, w, Nat.lt_succ_self m, (Classical.choose_spec hx).1, rfl⟩)
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : ∃ w : Word, w.length = 3 * m + 10 ∧
            w ∉ (st.simQueries ++ (freezeDefaultFalse st.fixed res.2.2).map Prod.fst).filterMap (extractDiagW xk)
        · simp only [hw, ↓reduceDIte]
          have hnc1 : TabNoConflict [(band2Diag xk (Classical.choose hw), true)] := by
            intro q b₁ b₂ h1 h2; simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2; rw [h1.2, h2.2]
          refine ⟨?_, tabNoConflict_append_freezeFreshEntries (tabNoConflict_append_freezeDefaultFalse hnc _) hnc1,
            ?_, ?_, ?_⟩
          · intro e he; simp only [List.mem_append, freezeFreshEntries, List.mem_filter, List.mem_singleton] at he
            rcases he with (he | he) | ⟨rfl, _⟩
            · exact hb e he
            · exact (freezeDefaultFalse_mem_iff.mp he).2.2.1
            · rfl
          · simp only [List.length_append]
            have h1 := freezeDefaultFalse_length_le st.fixed res.2.2
            have h2 := freezeFreshEntries_length_le (st.fixed ++ freezeDefaultFalse st.fixed res.2.2)
              [(band2Diag xk (Classical.choose hw), true)]
            have hpos : 1 ≤ 2 ^ (3 * m + 10) := Nat.one_le_pow _ _ (by omega)
            simp only [List.length_singleton] at h2; omega
          · simp only [List.length_append, List.length_map]
            have := freezeDefaultFalse_length_le st.fixed res.2.2; omega
          · intro e he; simp only [List.mem_append, freezeFreshEntries, List.mem_filter, List.mem_singleton] at he
            rcases he with (he | he) | ⟨rfl, _⟩
            · rcases hsrcLift e he with h1 | h2 | h3
              · exact Or.inl (List.mem_append_left _ h1)
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr h3)
            · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
            · exact Or.inr (Or.inr ⟨m, xk, Classical.choose hw, Nat.lt_succ_self m,
                (Classical.choose_spec hx).1, rfl⟩)
        · simp only [hw, ↓reduceDIte]
          refine ⟨fun e he => by
            simp only [List.mem_append] at he; rcases he with he | he
            · exact hb e he
            · exact (freezeDefaultFalse_mem_iff.mp he).2.2.1,
            tabNoConflict_append_freezeDefaultFalse hnc _,
            by simp only [List.length_append]
               have h1 := freezeDefaultFalse_length_le st.fixed res.2.2
               have h0 : 0 ≤ 2 ^ (3 * m + 10) := Nat.zero_le _
               omega,
            by simp only [List.length_append, List.length_map]
               have := freezeDefaultFalse_length_le st.fixed res.2.2; omega,
            fun e he => by
              simp only [List.mem_append] at he; rcases he with he | he
              · rcases hsrcLift e he with h1 | h2 | h3
                · exact Or.inl (List.mem_append_left _ h1)
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr h3)
              · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
    · simp only [hx, ↓reduceDIte]
      exact ⟨hb, hnc, Nat.le_add_right _ _, Nat.le_add_right _ _, hsrcLift⟩
  · simp only [hk, ↓reduceDIte]
    exact ⟨hb, hnc, Nat.le_add_right _ _, Nat.le_add_right _ _, hsrcLift⟩

/-- Full stage invariant theorem for `stageState m`. -/
theorem stageState_invariants (m : Nat) :
    (∀ e ∈ (stageState m).fixed, isBand0 e.1 = false) ∧
    TabNoConflict (stageState m).fixed ∧
    (stageState m).fixed.length ≤ 2 ^ (5 * m + 12) ∧
    (stageState m).simQueries.length ≤ 2 ^ (2 * m + 2) ∧
    (∀ e ∈ (stageState m).fixed,
      e.1 ∈ (stageState m).simQueries ∨
      (∃ z u v, z.length < m ∧ e.1 = band1Grid z u v) ∨
      (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
  induction m with
  | zero =>
    refine ⟨by simp [stageState], (fun _ _ _ h => by cases h), by simp [stageState],
      by simp [stageState], by simp [stageState]⟩
  | succ m ih =>
    obtain ⟨hb1, hnc1, hfl1, hsl1, hsrc1⟩ := substage1_inv m (stageState m) ih
    obtain ⟨hb2, hnc2, hfl2, hsl2, hsrc2⟩ := substage2_inv m _ hb1 hnc1 hsrc1
    obtain ⟨hb3, hnc3, hfl3, hsl3, hsrc3⟩ := substage3_inv m _ hb2 hnc2 hsrc2
    refine ⟨hb3, hnc3, ?_, ?_, hsrc3⟩
    · -- `fixed.length ≤ 2 ^ (5 * (m + 1) + 12)`:
      have hF0 := ih.2.2.1
      have h1 : 2 ^ m * (2 ^ m + 2 ^ (4 * m + 8)) ≤ 2 ^ (5 * m + 9) := by
        have ha : 2 ^ m ≤ 2 ^ (4 * m + 8) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 2 ^ m * (2 ^ (4 * m + 8) + 2 ^ (4 * m + 8)) = 2 ^ (5 * m + 9) := by
          rw [← two_mul, ← Nat.pow_succ', ← Nat.pow_add]
          congr 1; omega
        have : 2 ^ m * (2 ^ m + 2 ^ (4 * m + 8)) ≤ 2 ^ m * (2 ^ (4 * m + 8) + 2 ^ (4 * m + 8)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : (m + 1) * 2 ^ m ≤ 2 ^ (2 * m + 1) := by
        have hm : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        calc (m + 1) * 2 ^ m ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hm
          _ = 2 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have h2' : 2 ^ (2 * m + 1) ≤ 2 ^ (5 * m + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ m + 2 ^ (3 * m + 10) ≤ 2 ^ (5 * m + 11) := by
        have ha : 2 ^ m ≤ 2 ^ (5 * m + 10) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 2 ^ (3 * m + 10) ≤ 2 ^ (5 * m + 10) := Nat.pow_le_pow_right (by omega) (by omega)
        have hsp : 2 ^ (5 * m + 11) = 2 ^ (5 * m + 10) + 2 ^ (5 * m + 10) := by rw [Nat.pow_succ]; omega
        omega
      have hsp1 : 2 ^ (5 * m + 12) = 4 * 2 ^ (5 * m + 10) := by
        rw [show 5 * m + 12 = (5 * m + 10) + 2 by omega, Nat.pow_add]; norm_num; ring
      have hsp2 : 2 ^ (5 * m + 10) = 2 * 2 ^ (5 * m + 9) := by rw [Nat.pow_succ]; omega
      have hsp4 : 2 ^ (5 * m + 11) = 2 * 2 ^ (5 * m + 10) := by rw [Nat.pow_succ]; omega
      have hsp3 : 2 ^ (5 * (m + 1) + 12) = 32 * 2 ^ (5 * m + 12) := by
        rw [show 5 * (m + 1) + 12 = (5 * m + 12) + 5 by omega, Nat.pow_add]; norm_num; ring
      change (substage3 m (substage2 m (substage1 m (stageState m)))).fixed.length ≤ 2 ^ (5 * (m + 1) + 12)
      omega
    · -- `simQueries.length ≤ 2 ^ (2 * (m + 1) + 2)`:
      have hS0 := ih.2.2.2.1
      have hm : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : (m + 1) * 2 ^ m ≤ 2 * 2 ^ (2 * m) := by
        calc (m + 1) * 2 ^ m ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hm
          _ = 2 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
          _ = 2 * 2 ^ (2 * m) := by rw [Nat.pow_succ]; ring
      have h3 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsp0 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
      have hsp1 : 2 ^ (2 * (m + 1) + 2) = 16 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, Nat.pow_add]; norm_num; ring
      change (substage3 m (substage2 m (substage1 m (stageState m)))).simQueries.length ≤ 2 ^ (2 * (m + 1) + 2)
      omega

/-- Consistency of `hs92Oracle` with every stage table `(stageState m).fixed`. -/
theorem hs92Oracle_mem_stage (m : Nat) {q : Word} {b : Bool} (hm : (q, b) ∈ (stageState m).fixed) :
    hs92Oracle q = b := by
  have hb0 : isBand0 q = false := (stageState_invariants m).1 (q, b) hm
  simp only [hs92Oracle, hb0, Bool.false_eq_true, ↓reduceIte]
  cases b with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) ⟨m, hm⟩
  | false =>
    apply @decide_eq_false _ (Classical.propDecidable _)
    rintro ⟨m', hm'⟩
    have hm1 := stageState_fixed_mono (le_max_left m m') (q, false) hm
    have hm2 := stageState_fixed_mono (le_max_right m m') (q, true) hm'
    have hEq := (stageState_invariants (max m m')).2.1 q false true hm1 hm2
    cases hEq

/-! ## Section 4: Main Theorems for `hs92Oracle` (`P ≠ NP`, `EXP = Σ_2^P`, No Inseparable `NP` Pairs) -/

-- Helper: if `T ⊆ (stageState m).fixed` and `T` covers every Band-1/2 query made by `p` under
-- `patchOracle q0Oracle T`, then `hs92Oracle` produces the exact same run as `patchOracle q0Oracle T`.
private theorem runProg_hs92_eq_patch {m : Nat} {T : List (Word × Bool)}
    {p : OracleWordProg} {x : Word} {t : Nat}
    (hTsub : ∀ e ∈ T, e ∈ (stageState m).fixed)
    (hcov : ∀ q ∈ (runProg (patchOracle q0Oracle T) p x t).2.2,
      isBand0 q = false → ∃ b, (q, b) ∈ T) :
    runProg hs92Oracle p x t = runProg (patchOracle q0Oracle T) p x t := by
  have hncT : TabNoConflict T := fun q b₁ b₂ h1 h2 =>
    (stageState_invariants m).2.1 q b₁ b₂ (hTsub _ h1) (hTsub _ h2)
  symm
  apply runProg_congr
  intro q hq
  by_cases hb0 : isBand0 q = true
  · simp [patchOracle, hs92Oracle, hb0]
  · have hb0f : isBand0 q = false := by cases h : isBand0 q <;> simp_all
    obtain ⟨b, hbT⟩ := hcov q hq hb0f
    have hhs : hs92Oracle q = b := hs92Oracle_mem_stage m (hTsub _ hbT)
    have hlu : tableLookupList T q = some b := tableLookupList_eq_some_of_mem hncT hbT
    simp [patchOracle, hb0f, hlu, hhs]

-- Helper: `patchOracle q0Oracle (T ++ freezeDefaultFalse T qs)` agrees with `patchOracle q0Oracle T`
-- on every query in `qs`, and covers all Band-1/2 queries in `qs`.
private theorem runProg_patch_freezeDefaultFalse {T : List (Word × Bool)}
    (hncT : TabNoConflict T) (p : OracleWordProg) (x : Word) (t : Nat) :
    let r := runProg (patchOracle q0Oracle T) p x t
    let T' := T ++ freezeDefaultFalse T r.2.2
    runProg (patchOracle q0Oracle T') p x t = r ∧
    ∀ q ∈ (runProg (patchOracle q0Oracle T') p x t).2.2,
      isBand0 q = false → ∃ b, (q, b) ∈ T' := by
  set r := runProg (patchOracle q0Oracle T) p x t
  set T' := T ++ freezeDefaultFalse T r.2.2
  have hnc' : TabNoConflict T' := tabNoConflict_append_freezeDefaultFalse hncT r.2.2
  have heq : runProg (patchOracle q0Oracle T') p x t = r := by
    symm
    apply runProg_congr
    intro q hq
    by_cases hb0 : isBand0 q = true
    · simp [patchOracle, hb0]
    · have hb0f : isBand0 q = false := by cases h : isBand0 q <;> simp_all
      have hcov := freezeDefaultFalse_covers (fixed := T) hq hb0f
      have hlu := tableLookupList_eq_some_of_mem hnc' hcov
      simp [patchOracle, hb0f, hlu]
  refine ⟨heq, fun q hq hb0f => ?_⟩
  rw [heq] at hq
  exact ⟨patchOracle q0Oracle T q, freezeDefaultFalse_covers hq hb0f⟩

-- Helper: any prefix `before` of a `Nodup` list `before ++ z :: after` does not contain `z`.
private theorem not_mem_before_of_nodup_append {α : Type} {before after : List α} {z : α}
    (hnd : (before ++ z :: after).Nodup) : z ∉ before := by
  rw [List.nodup_append] at hnd
  intro hz
  exact hnd.2.2 z hz z (List.mem_cons_self ..) rfl

-- Helper: `substage1` fold preserves `fixed` inclusion and tracks newly added Band-1 grid entries.
private theorem expCodeOne_fold_inv (m : Nat) :
    ∀ (ws : List Word) (s : StageState),
      (∀ z ∈ ws, z.length = m) →
      (∀ e ∈ s.fixed, isBand0 e.1 = false) →
      TabNoConflict s.fixed →
      (∀ e ∈ s.fixed, e.1 ∈ s.simQueries ∨
        (∃ z u v, (z.length < m ∨ z ∈ ([] : List Word)) ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) →
      let s' := ws.foldl (expCodeOne m) s
      (∀ e ∈ s.fixed, e ∈ s'.fixed) ∧
      (∀ e ∈ s'.fixed, isBand0 e.1 = false) ∧
      TabNoConflict s'.fixed ∧
      s'.simQueries.length ≤ s.simQueries.length + ws.length * 2 ^ m ∧
      (∀ e ∈ s'.fixed, e.1 ∈ s'.simQueries ∨
        (∃ z u v, (z.length < m ∨ z ∈ ws) ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
  have hgen : ∀ (ws acc : List Word) (s : StageState),
      (∀ z ∈ ws, z.length = m) →
      (∀ e ∈ s.fixed, isBand0 e.1 = false) →
      TabNoConflict s.fixed →
      (∀ e ∈ s.fixed, e.1 ∈ s.simQueries ∨
        (∃ z u v, (z.length < m ∨ z ∈ acc) ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) →
      let s' := ws.foldl (expCodeOne m) s
      (∀ e ∈ s.fixed, e ∈ s'.fixed) ∧
      (∀ e ∈ s'.fixed, isBand0 e.1 = false) ∧
      TabNoConflict s'.fixed ∧
      s'.simQueries.length ≤ s.simQueries.length + ws.length * 2 ^ m ∧
      (∀ e ∈ s'.fixed, e.1 ∈ s'.simQueries ∨
        (∃ z u v, (z.length < m ∨ z ∈ acc ++ ws) ∧ e.1 = band1Grid z u v) ∨
        (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w)) := by
    intro ws; induction ws with
    | nil =>
      intro acc s _ hb hnc hsrc
      refine ⟨fun _ h => h, hb, hnc, by simp, by simpa using hsrc⟩
    | cons z zs ih =>
      intro acc s hlen hb hnc hsrc
      rw [List.foldl_cons]
      set s1 := expCodeOne m s z
      set fuel := if (evalPrim .fst (evalPrim .snd z)).length < m then
        2 ^ (evalPrim .fst (evalPrim .snd z)).length else 1
      set res := runProg (patchOracle q0Oracle s.fixed) (decodeProg (bitsToNat (evalPrim .fst z)))
        (evalPrim .snd (evalPrim .snd z)) fuel
      have hfuel_le : fuel ≤ 2 ^ m := by
        unfold fuel; split_ifs with hlt
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.one_le_pow m 2 (by omega)
      have hqlen : res.2.2.length ≤ 2 ^ m := by
        have hi := (runProg_invariants (patchOracle q0Oracle s.fixed) fuel
          (decodeProg (bitsToNat (evalPrim .fst z))) (evalPrim .snd (evalPrim .snd z))).2.1
        change res.2.2.length + res.2.1 ≤ fuel at hi; omega
      have hs_sub : ∀ e ∈ s.fixed, e ∈ s1.fixed := by
        obtain ⟨ext, hext⟩ := expCodeOne_fixed_prefix m s z
        intro e he; rw [hext]; exact List.mem_append_left _ he
      have hs1_b0 : ∀ e ∈ s1.fixed, isBand0 e.1 = false := by
        intro e he; simp only [s1, expCodeOne, List.mem_append] at he
        rcases he with (he | he) | he
        · exact hb e he
        · exact (freezeDefaultFalse_mem_iff.mp he).2.2.1
        · simp only [freezeFreshEntries, List.mem_filter] at he
          obtain ⟨u, v, _, _, heq⟩ := expCodeGrid_mem m z _ _ he.1; rw [heq]; rfl
      have hs1_nc : TabNoConflict s1.fixed := by
        dsimp only [s1, expCodeOne]
        exact tabNoConflict_append_freezeFreshEntries (tabNoConflict_append_freezeDefaultFalse hnc _)
          (expCodeGrid_tabNoConflict m z _ _)
      have hs1_simLen : s1.simQueries.length ≤ s.simQueries.length + 2 ^ m := by
        simp only [s1, expCodeOne, List.length_append, List.length_map]
        have := freezeDefaultFalse_length_le s.fixed res.2.2
        change s.simQueries.length + (freezeDefaultFalse s.fixed res.2.2).length ≤ s.simQueries.length + 2 ^ m
        omega
      have hs1_src : ∀ e ∈ s1.fixed, e.1 ∈ s1.simQueries ∨
          (∃ z' u v, (z'.length < m ∨ z' ∈ acc ++ [z]) ∧ e.1 = band1Grid z' u v) ∨
          (∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ e.1 = band2Diag x w) := by
        intro e he; simp only [s1, expCodeOne, List.mem_append] at he
        rcases he with (he | he) | he
        · rcases hsrc e he with h1 | ⟨z', u, v, hzm, hq⟩ | h3
          · exact Or.inl (by simp only [s1, expCodeOne, List.mem_append]; exact Or.inl h1)
          · refine Or.inr (Or.inl ⟨z', u, v, ?_, hq⟩)
            rcases hzm with hlt | hmem
            · exact Or.inl hlt
            · exact Or.inr (List.mem_append_left _ hmem)
          · exact Or.inr (Or.inr h3)
        · exact Or.inl (by simp only [s1, expCodeOne, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩)
        · simp only [freezeFreshEntries, List.mem_filter] at he
          obtain ⟨u, v, _, _, heq⟩ := expCodeGrid_mem m z _ _ he.1
          exact Or.inr (Or.inl ⟨z, u, v, Or.inr (List.mem_append_right _ (by simp)), heq⟩)
      obtain ⟨hsub', hb', hnc', hsl', hsrc'⟩ :=
        ih (acc ++ [z]) s1 (fun z' hz' => hlen z' (by simp [hz'])) hs1_b0 hs1_nc hs1_src
      refine ⟨fun e he => hsub' e (hs_sub e he), hb', hnc', ?_, ?_⟩
      · simp only [List.length_cons]; nlinarith
      · intro e he
        rcases hsrc' e he with h1 | ⟨z', u, v, hzm, hq⟩ | h3
        · exact Or.inl h1
        · refine Or.inr (Or.inl ⟨z', u, v, ?_, hq⟩)
          simpa [List.append_assoc] using hzm
        · exact Or.inr (Or.inr h3)
  intro ws s hlen hb hnc hsrc
  simpa using hgen ws [] s hlen hb hnc hsrc

-- Helper: `substage1` fold over `after` only extends `fixed`.
private theorem foldl_expCodeOne_fixed_prefix (m : Nat) (ws : List Word) (s : StageState) :
    ∃ ext, (ws.foldl (expCodeOne m) s).fixed = s.fixed ++ ext := by
  induction ws generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons z zs ih =>
    obtain ⟨e1, h1⟩ := expCodeOne_fixed_prefix m s z
    obtain ⟨e2, h2⟩ := ih (expCodeOne m s z)
    exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

/-- **Band-1 `Σ_2`-Grid Coding Equivalence:** For every input `z`, `universalELang hs92Oracle z`
holds if and only if there exists a row `u` of length `2 * z.length + 4` whose entire row
`v ↦ hs92Oracle (band1Grid z u v)` (over all `v` of length `2 * z.length + 4`) is `true`. -/
theorem hs92_universalELang_iff_grid (z : Word) :
    universalELang hs92Oracle z = true ↔
      ∃ u : Word, u.length = 2 * z.length + 4 ∧
        ∀ v : Word, v.length = 2 * z.length + 4 → hs92Oracle (band1Grid z u v) = true := by
  set m := z.length
  have hzmem : z ∈ wordsOfLen m := (mem_wordsOfLen_iff m z).mpr rfl
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hzmem
  have hnotbef : z ∉ before := not_mem_before_of_nodup_append (hsplit ▸ wordsOfLen_nodup m)
  set st0 := stageState m
  set stZ := before.foldl (expCodeOne m) st0
  set stZ' := expCodeOne m stZ z
  have hInv0 := stageState_invariants m
  have hbef_len : ∀ w ∈ before, w.length = m := fun w hw =>
    (mem_wordsOfLen_iff m w).mp (hsplit ▸ List.mem_append_left _ hw)
  have hbef_sz : before.length < 2 ^ m := by
    have h1 := congrArg List.length hsplit
    rw [wordsOfLen_length, List.length_append, List.length_cons] at h1; omega
  obtain ⟨_, hZb0, hZnc, hZsimLen, hZsrc⟩ :=
    expCodeOne_fold_inv m before st0 hbef_len hInv0.1 hInv0.2.1
      (fun e he => by
        rcases hInv0.2.2.2.2 e he with h1 | ⟨z', u, v, hzl, hq⟩ | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨z', u, v, Or.inl hzl, hq⟩)
        · exact Or.inr (Or.inr h3))
  have hZ'_sub : ∀ e ∈ stZ'.fixed, e ∈ (stageState (m + 1)).fixed := by
    obtain ⟨ea, ha⟩ := foldl_expCodeOne_fixed_prefix m after stZ'
    obtain ⟨e2, h2⟩ := substage2_fixed_prefix m (substage1 m st0)
    obtain ⟨e3, h3⟩ := substage3_fixed_prefix m (substage2 m (substage1 m st0))
    have hsub1 : substage1 m st0 = after.foldl (expCodeOne m) stZ' := by
      unfold substage1; rw [hsplit, List.foldl_append, List.foldl_cons]
    intro e he
    rw [stageState, h3, h2, hsub1, ha]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))
  set codeW := evalPrim .fst z
  set r := evalPrim .snd z
  set padW := evalPrim .fst r
  set inp := evalPrim .snd r
  set fuel := if padW.length < m then 2 ^ padW.length else 1
  set res := runProg (patchOracle q0Oracle stZ.fixed) (decodeProg (bitsToNat codeW)) inp fuel
  set simNew := freezeDefaultFalse stZ.fixed res.2.2
  set fixed1 := stZ.fixed ++ simNew
  set sim1 := stZ.simQueries ++ simNew.map Prod.fst
  have hfix1_sub : ∀ e ∈ fixed1, e ∈ (stageState (m + 1)).fixed := fun e he =>
    hZ'_sub e (by dsimp only [stZ', expCodeOne]; exact List.mem_append_left _ he)
  have hrun_eq : runProg hs92Oracle (decodeProg (bitsToNat codeW)) inp fuel = res := by
    obtain ⟨hp1, hcov1⟩ := runProg_patch_freezeDefaultFalse hZnc (decodeProg (bitsToNat codeW)) inp fuel
    have hhs := runProg_hs92_eq_patch (m := m + 1) hfix1_sub hcov1
    rw [hhs, hp1]
  have huniv : universalELang hs92Oracle z = (res.1 == some [true]) := by
    unfold universalELang; dsimp only [codeW, r, padW, inp, fuel] at hrun_eq ⊢; rw [hrun_eq]
  have hfuel_le : fuel ≤ 2 ^ m := by
    unfold fuel; split_ifs with hlt
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.one_le_pow m 2 (by omega)
  have hqlen : res.2.2.length ≤ 2 ^ m := by
    have hi := (runProg_invariants (patchOracle q0Oracle stZ.fixed) fuel
      (decodeProg (bitsToNat codeW)) inp).2.1
    change res.2.2.length + res.2.1 ≤ fuel at hi; omega
  have hsim1_lt : sim1.length < 2 ^ (2 * m + 4) := by
    have h1 : simNew.length ≤ res.2.2.length := freezeDefaultFalse_length_le stZ.fixed res.2.2
    have hS0 : st0.simQueries.length ≤ 2 ^ (2 * m + 2) := hInv0.2.2.2.1
    have hZsim : stZ.simQueries.length ≤ st0.simQueries.length + before.length * 2 ^ m := hZsimLen
    have hbm : before.length * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (Nat.le_of_lt hbef_sz)
    have hp2 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsp0 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
    have hsp1 : 2 ^ (2 * m + 4) = 16 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    simp only [sim1, List.length_append, List.length_map]; omega
  -- Any `band1Grid z u v` already in `fixed1` must appear in `sim1`!
  have hfixed1_grid : ∀ u v b, (band1Grid z u v, b) ∈ fixed1 → band1Grid z u v ∈ sim1 := by
    intro u v b hmem
    simp only [fixed1, List.mem_append] at hmem
    rcases hmem with hZ | hNew
    · rcases hZsrc _ hZ with hsim | ⟨z', u', v', hzm, hq⟩ | ⟨r', x', w', _, _, hq⟩
      · exact List.mem_append_left _ hsim
      · have hzEq := (band1Grid_inj hq).1; subst hzEq
        rcases hzm with hlt | hbef
        · omega
        · exact absurd hbef hnotbef
      · exact absurd hq (band1Grid_ne_band2Diag _ _ _ _ _)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(band1Grid z u v, b), hNew, rfl⟩)
  rw [huniv]
  constructor
  · intro hacc
    have hrows_lt : (sim1.filterMap (extractGridRow z)).length < 2 ^ (2 * m + 4) :=
      lt_of_le_of_lt (List.length_filterMap_le _ _) hsim1_lt
    have hexU : ∃ u : Word, u.length = 2 * m + 4 ∧ u ∉ sim1.filterMap (extractGridRow z) :=
      exists_fresh_in_wordsOfLen (2 * m + 4) _ hrows_lt
    set uStar := Classical.choose hexU
    have huStar := Classical.choose_spec hexU
    refine ⟨uStar, huStar.1, fun v hv => ?_⟩
    have hnone : tableLookupList fixed1 (band1Grid z uStar v) = none := by
      cases hlu : tableLookupList fixed1 (band1Grid z uStar v) with
      | none => rfl
      | some b =>
        have hsim := hfixed1_grid uStar v b (mem_of_tableLookupList_eq_some hlu)
        have hrow : uStar ∈ sim1.filterMap (extractGridRow z) :=
          List.mem_filterMap.mpr ⟨band1Grid z uStar v, hsim, extractGridRow_band1Grid z uStar v⟩
        exact absurd hrow huStar.2
    have hmemGrid : (band1Grid z uStar v, true) ∈ expCodeGrid m z (res.1 == some [true]) sim1 := by
      unfold expCodeGrid
      simp only [hacc, ↓reduceIte, hexU, ↓reduceDIte, List.mem_map]
      refine ⟨(uStar, v), mem_gridCells_iff.mpr ⟨huStar.1, hv⟩, ?_⟩
      simp [uStar]
    have hmemFresh : (band1Grid z uStar v, true) ∈
        freezeFreshEntries fixed1 (expCodeGrid m z (res.1 == some [true]) sim1) := by
      simp only [freezeFreshEntries, List.mem_filter, Option.isNone_iff_eq_none]
      exact ⟨hmemGrid, hnone⟩
    have hmemZ' : (band1Grid z uStar v, true) ∈ stZ'.fixed := by
      simp only [stZ', expCodeOne, List.mem_append]; exact Or.inr hmemFresh
    exact hs92Oracle_mem_stage (m + 1) (hZ'_sub _ hmemZ')
  · rintro ⟨u, hu, hall⟩
    by_contra hnot
    have haccF : (res.1 == some [true]) = false := by
      cases h : (res.1 == some [true]) <;> simp_all
    have hcols_lt : (sim1.filterMap (extractGridCol z u)).length < 2 ^ (2 * m + 4) :=
      lt_of_le_of_lt (List.length_filterMap_le _ _) hsim1_lt
    obtain ⟨v, hv, hvnot⟩ := exists_fresh_in_wordsOfLen (2 * m + 4) _ hcols_lt
    have hnone : tableLookupList fixed1 (band1Grid z u v) = none := by
      cases hlu : tableLookupList fixed1 (band1Grid z u v) with
      | none => rfl
      | some b =>
        have hsim := hfixed1_grid u v b (mem_of_tableLookupList_eq_some hlu)
        have hcol : v ∈ sim1.filterMap (extractGridCol z u) :=
          List.mem_filterMap.mpr ⟨band1Grid z u v, hsim, extractGridCol_band1Grid z u v⟩
        exact absurd hcol hvnot
    have hmemGrid : (band1Grid z u v, false) ∈ expCodeGrid m z (res.1 == some [true]) sim1 := by
      unfold expCodeGrid
      simp only [haccF, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨(u, v), mem_gridCells_iff.mpr ⟨hu, hv⟩, rfl⟩
    have hmemFresh : (band1Grid z u v, false) ∈
        freezeFreshEntries fixed1 (expCodeGrid m z (res.1 == some [true]) sim1) := by
      simp only [freezeFreshEntries, List.mem_filter, Option.isNone_iff_eq_none]
      exact ⟨hmemGrid, hnone⟩
    have hmemZ' : (band1Grid z u v, false) ∈ stZ'.fixed := by
      simp only [stZ', expCodeOne, List.mem_append]; exact Or.inr hmemFresh
    have hhs := hs92Oracle_mem_stage (m + 1) (hZ'_sub _ hmemZ')
    rw [hall v hv] at hhs; cases hhs

/-- `universalELang hs92Oracle` lies in `Σ_2^{P, hs92Oracle}`. -/
theorem hs92_universalELang_inSigma2 : InSigma2 hs92Oracle (universalELang hs92Oracle) := by
  let V : Word → Bool := fun z =>
    let x := evalPrim .fst z; let r := evalPrim .snd z
    let u := evalPrim .fst r; let v := evalPrim .snd r
    let L := 2 * x.length + 4
    decide (u.length = L) && (!decide (v.length = L) || hs92Oracle (band1Grid x u v))
  have hV : InP hs92Oracle V := by
    have hx := inFP_fst hs92Oracle
    have hr := inFP_snd hs92Oracle
    have hu := inFP_comp hr (inFP_fst hs92Oracle)
    have hv := inFP_comp hr (inFP_snd hs92Oracle)
    have hL : InFP hs92Oracle (fun z => List.replicate (2 * (evalPrim .fst z).length + 4) true) :=
      inFP_of_eq (inFP_comp hx (inFP_polyPad hs92Oracle 1 1))
        (fun z => by congr 1; unfold polyBound; ring)
    have huEq : InP hs92Oracle (fun z =>
        decide ((evalPrim .fst (evalPrim .snd z)).length = 2 * (evalPrim .fst z).length + 4)) :=
      inP_of_eq (inP_and (inFP_leLen hu hL) (inFP_leLen hL hu))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp; omega)
    have hvEq : InP hs92Oracle (fun z =>
        decide ((evalPrim .snd (evalPrim .snd z)).length = 2 * (evalPrim .fst z).length + 4)) :=
      inP_of_eq (inP_and (inFP_leLen hv hL) (inFP_leLen hL hv))
        (fun z => by apply Bool.eq_iff_iff.mpr; simp; omega)
    have hq : InP hs92Oracle (fun z =>
        hs92Oracle (band1Grid (evalPrim .fst z) (evalPrim .fst (evalPrim .snd z))
          (evalPrim .snd (evalPrim .snd z)))) :=
      inP_query (inFP_comp (inFP_pair hx (inFP_pair hu hv)) (inFP_tagBand hs92Oracle false true))
    exact inP_of_eq (inP_and huEq (inP_or (inP_compl hvEq) hq))
      (fun z => by simp [V, band1Grid, tagBand1])
  refine ⟨V, 1, 1, 1, 1, hV, fun z => ?_⟩
  rw [hs92_universalELang_iff_grid]
  have hpoly : 2 * z.length + 4 = polyBound 1 1 z.length := by
    unfold polyBound; simp only [Nat.pow_one]; omega
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, by omega, fun v _ => ?_⟩
    simp only [V, evalPrim, unpairWord_pairWord, hu, decide_true, Bool.true_and,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hv : v.length = 2 * z.length + 4
    · exact Or.inr (hall v hv)
    · exact Or.inl hv
  · rintro ⟨u, _, hall⟩
    have h0 := hall [] (by simp)
    simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨u, h0.1, fun v hv => ?_⟩
    have hv' := hall v (by omega)
    simp only [V, evalPrim, unpairWord_pairWord, h0.1, hv, decide_true, Bool.true_and,
      Bool.not_true, Bool.false_or] at hv'
    exact hv'

/-- Every language in `E^{hs92Oracle}` lies in `Σ_2^{P, hs92Oracle}`. -/
theorem hs92_E_subset_Sigma2 : ∀ L, InE hs92Oracle L → InSigma2 hs92Oracle L := by
  intro L ⟨p, c, hp⟩
  let f : Word → Word := fun x =>
    pairWord (natToBits (encodeProg p)) (pairWord (List.replicate (polyBound c 1 x.length) true) x)
  have hf : InFP hs92Oracle f :=
    inFP_pair (inFP_const hs92Oracle (natToBits (encodeProg p)))
      (inFP_pair (inFP_polyPad hs92Oracle c 1) (inFP_id hs92Oracle))
  have hred : ∀ x, L x = universalELang hs92Oracle (f x) := by
    intro x
    unfold universalELang
    simp only [f, evalPrim, unpairWord_pairWord, bitsToNat_natToBits, decodeProg_encodeProg,
      List.length_replicate, pairWord_length]
    have hlt : polyBound c 1 x.length <
        2 * (natToBits (encodeProg p)).length + (2 * polyBound c 1 x.length + x.length + 1) + 1 := by omega
    simp only [hlt, ↓reduceIte]
    have hge : 2 ^ ((c + 1) * (x.length + 2)) ≤ 2 ^ polyBound c 1 x.length :=
      Nat.le_of_eq (by unfold polyBound; simp)
    have hmono := runProg_fst_mono (hp x) hge
    rw [hmono]
    cases L x <;> decide
  exact inSigma2_closed_under_polyRed hf hred hs92_universalELang_inSigma2

/-- **Homer–Selman Theorem 1 (EXP Collapse):** `EXP^{hs92Oracle} = Σ_2^{P, hs92Oracle}`. -/
theorem hs92_EXP_eq_Sigma2 : ∀ L, InEXP hs92Oracle L ↔ InSigma2 hs92Oracle L := fun L =>
  ⟨(inE_subset_inSigma2_iff_inEXP_subset_inSigma2 hs92Oracle).mp hs92_E_subset_Sigma2 L,
   fun h => inSigma2_subset_inEXP h⟩

open Classical in
/-- **BGS Separation Under `hs92Oracle`:** `diagLang hs92Oracle ∈ NP^{hs92Oracle} \ P^{hs92Oracle}`,
so `P^{hs92Oracle} ≠ NP^{hs92Oracle}`. -/
theorem hs92_P_ne_NP :
    InNP hs92Oracle (diagLang hs92Oracle) ∧ ¬ InP hs92Oracle (diagLang hs92Oracle) := by
  refine ⟨diagLang_inNP hs92Oracle, ?_⟩
  rintro ⟨p, c, d, hp⟩
  set k := Nat.pair (encodeProg p) (Nat.pair c d)
  set m := bgsStage k
  set L := 3 * m + 10
  set st0 := stageState m
  set st1 := substage1 m st0
  set st2 := substage2 m st1
  have hInv0 := stageState_invariants m
  obtain ⟨hb1, hnc1, _, hsl1, hsrc1⟩ := substage1_inv m st0 hInv0
  obtain ⟨hb2, hnc2, _, hsl2, hsrc2⟩ := substage2_inv m st1 hb1 hnc1 hsrc1
  have hst2_sim_lt : st2.simQueries.length < 2 ^ L := by
    have hS0 : st0.simQueries.length ≤ 2 ^ (2 * m + 2) := hInv0.2.2.2.1
    have hS1 : st1.simQueries.length ≤ st0.simQueries.length + 2 ^ (2 * m) := hsl1
    have hS2 : st2.simQueries.length ≤ st1.simQueries.length + (m + 1) * 2 ^ m := hsl2
    have hm : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : (m + 1) * 2 ^ m ≤ 2 * 2 ^ (2 * m) := by
      calc (m + 1) * 2 ^ m ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hm
        _ = 2 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ = 2 * 2 ^ (2 * m) := by rw [Nat.pow_succ]; ring
    have hsp0 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
    have hsp1 : 2 ^ (2 * m + 4) = 16 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
    have hle : 2 ^ (2 * m + 4) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    omega
  have hkEx : ∃ k' : Nat, bgsStage k' = m := ⟨k, rfl⟩
  have hkCh : Classical.choose hkEx = k := bgsStage_strictMono.injective (Classical.choose_spec hkEx)
  have hxEx : ∃ x : Word, x.length = L ∧ x ∉ st2.simQueries.filterMap extractDiagX :=
    exists_fresh_in_wordsOfLen L _ (lt_of_le_of_lt (List.length_filterMap_le _ _) hst2_sim_lt)
  set xk := Classical.choose hxEx
  have hxk_len : xk.length = L := (Classical.choose_spec hxEx).1
  have hxk_not : xk ∉ st2.simQueries.filterMap extractDiagX := (Classical.choose_spec hxEx).2
  -- No `band2Diag xk w` appears anywhere in `st2.fixed`.
  have hst2_no_xk : ∀ w b, (band2Diag xk w, b) ∉ st2.fixed := by
    intro w b hmem
    rcases hsrc2 _ hmem with hsim | ⟨_, _, _, _, hq⟩ | ⟨r', x', w', hr', hx', hq⟩
    · exact hxk_not (List.mem_filterMap.mpr ⟨band2Diag xk w, hsim, extractDiagX_band2Diag xk w⟩)
    · exact absurd hq.symm (band1Grid_ne_band2Diag _ _ _ _ _)
    · have hxEq := (band2Diag_inj hq).1; rw [hxEq] at hxk_len; omega
  have hpk : Nat.unpair k = (encodeProg p, Nat.pair c d) := Nat.unpair_pair _ _
  have hcd : Nat.unpair (Nat.unpair k).2 = (c, d) := by rw [hpk]; exact Nat.unpair_pair _ _
  set res := runProg (patchOracle q0Oracle st2.fixed) (decodeProg (Nat.unpair k).1) xk
    (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
  set simNew := freezeDefaultFalse st2.fixed res.2.2
  set fixed1 := st2.fixed ++ simNew
  set sim1 := st2.simQueries ++ simNew.map Prod.fst
  have hsub3_eq : stageState (m + 1) =
      if res.1 == some [true] then
        ⟨fixed1 ++ freezeFreshEntries fixed1 ((wordsOfLen L).map (fun w => (band2Diag xk w, false))),
         sim1, st2.killed⟩
      else if hw : ∃ w : Word, w.length = L ∧ w ∉ sim1.filterMap (extractDiagW xk) then
        ⟨fixed1 ++ freezeFreshEntries fixed1 [(band2Diag xk (Classical.choose hw), true)],
         sim1, st2.killed⟩
      else ⟨fixed1, sim1, st2.killed⟩ := by
    rw [stageState]; change substage3 m st2 = _
    unfold substage3
    have hxEx' : ∃ x : Word, x.length = 3 * m + 10 ∧ x ∉ st2.simQueries.filterMap extractDiagX := hxEx
    simp only [hkEx, hkCh, hxEx', ↓reduceDIte]
    rfl
  have hfix1_sub : ∀ e ∈ fixed1, e ∈ (stageState (m + 1)).fixed := by
    intro e he; rw [hsub3_eq]
    by_cases hacc : (res.1 == some [true]) = true
    · simp only [hacc, ↓reduceIte]; exact List.mem_append_left _ he
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : ∃ w : Word, w.length = L ∧ w ∉ sim1.filterMap (extractDiagW xk)
      · simp only [hw, ↓reduceDIte]; exact List.mem_append_left _ he
      · simp only [hw, ↓reduceDIte]; exact he
  have hrun_eq : runProg hs92Oracle p xk (polyBound c d xk.length) = res := by
    obtain ⟨hp1, hcov1⟩ := runProg_patch_freezeDefaultFalse hnc2
      (decodeProg (Nat.unpair k).1) xk
      (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
    have hhs := runProg_hs92_eq_patch (m := m + 1) hfix1_sub hcov1
    have hpEq : decodeProg (Nat.unpair k).1 = p := by rw [hpk, decodeProg_encodeProg]
    have hcdEq : polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L =
        polyBound c d xk.length := by rw [hcd, hxk_len]
    rw [← hpEq, ← hcdEq, hhs, hp1]
  have hpxk : (runProg hs92Oracle p xk (polyBound c d xk.length)).1 =
      some (boolToWord (diagLang hs92Oracle xk)) := hp xk
  rw [hrun_eq] at hpxk
  by_cases hacc : (res.1 == some [true]) = true
  · -- Machine accepts `xk`: Substage 3 freezes all `band2Diag xk w` to `false`.
    have hresT : res.1 = some [true] := by simpa using hacc
    rw [hresT] at hpxk
    have hdiagT : diagLang hs92Oracle xk = true := by
      cases hd : diagLang hs92Oracle xk
      · rw [hd] at hpxk; simp [boolToWord] at hpxk
      · rfl
    simp only [diagLang, @decide_eq_true_eq _ (Classical.propDecidable _)] at hdiagT
    rcases hdiagT with ⟨w, hwl, hwA⟩
    have hwL : w.length = L := by omega
    have hmemF : (band2Diag xk w, false) ∈ (stageState (m + 1)).fixed := by
      rw [hsub3_eq]; simp only [hacc, ↓reduceIte]
      cases hlu : tableLookupList fixed1 (band2Diag xk w) with
      | none =>
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [hlu]⟩)
        exact List.mem_map.mpr ⟨w, (mem_wordsOfLen_iff L w).mpr hwL, rfl⟩
      | some b =>
        have hmem1 := mem_of_tableLookupList_eq_some hlu
        simp only [fixed1, List.mem_append] at hmem1
        rcases hmem1 with h2 | hnew
        · exact absurd h2 (hst2_no_xk w b)
        · have hbf : b = false := (freezeDefaultFalse_mem_iff.mp hnew).1
          subst hbf; exact List.mem_append_left _ (List.mem_append_right _ hnew)
    have hhsF := hs92Oracle_mem_stage (m + 1) hmemF
    rw [hwA] at hhsF; cases hhsF
  · -- Machine rejects `xk`: Substage 3 finds a fresh witness `wk` and sets `band2Diag xk wk := true`.
    have hclk : polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L ≤ 2 ^ m :=
      bgsStage_clock k
    have hqle : res.2.2.length ≤ 2 ^ m := by
      have hi := (runProg_invariants (patchOracle q0Oracle st2.fixed)
        (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
        (decodeProg (Nat.unpair k).1) xk).2.1
      change res.2.2.length + res.2.1 ≤ _ at hi; omega
    have hsim1_lt : sim1.length < 2 ^ L := by
      have h1 : simNew.length ≤ res.2.2.length := freezeDefaultFalse_length_le st2.fixed res.2.2
      have hS0 : st0.simQueries.length ≤ 2 ^ (2 * m + 2) := hInv0.2.2.2.1
      have hS1 : st1.simQueries.length ≤ st0.simQueries.length + 2 ^ (2 * m) := hsl1
      have hS2 : st2.simQueries.length ≤ st1.simQueries.length + (m + 1) * 2 ^ m := hsl2
      have hm : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : (m + 1) * 2 ^ m ≤ 2 * 2 ^ (2 * m) := by
        calc (m + 1) * 2 ^ m ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hm
          _ = 2 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
          _ = 2 * 2 ^ (2 * m) := by rw [Nat.pow_succ]; ring
      have h3 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsp0 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
      have hsp1 : 2 ^ (2 * m + 4) = 16 * 2 ^ (2 * m) := by rw [Nat.pow_add]; norm_num; ring
      have hle : 2 ^ (2 * m + 4) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
      simp only [sim1, List.length_append, List.length_map]; omega
    have hwEx : ∃ w : Word, w.length = L ∧ w ∉ sim1.filterMap (extractDiagW xk) :=
      exists_fresh_in_wordsOfLen L _ (lt_of_le_of_lt (List.length_filterMap_le _ _) hsim1_lt)
    set wk := Classical.choose hwEx
    have hwk_len : wk.length = L := (Classical.choose_spec hwEx).1
    have hwk_not : wk ∉ sim1.filterMap (extractDiagW xk) := (Classical.choose_spec hwEx).2
    have hnone : tableLookupList fixed1 (band2Diag xk wk) = none := by
      cases hlu : tableLookupList fixed1 (band2Diag xk wk) with
      | none => rfl
      | some b =>
        have hmem1 := mem_of_tableLookupList_eq_some hlu
        simp only [fixed1, List.mem_append] at hmem1
        rcases hmem1 with h2 | hnew
        · exact absurd h2 (hst2_no_xk wk b)
        · have hsm : band2Diag xk wk ∈ sim1 :=
            List.mem_append_right _ (List.mem_map.mpr ⟨(band2Diag xk wk, b), hnew, rfl⟩)
          exact absurd (List.mem_filterMap.mpr ⟨band2Diag xk wk, hsm, extractDiagW_band2Diag xk wk⟩) hwk_not
    have hmemT : (band2Diag xk wk, true) ∈ (stageState (m + 1)).fixed := by
      rw [hsub3_eq]; simp only [hacc, Bool.false_eq_true, ↓reduceIte, hwEx, ↓reduceDIte]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp [wk], by simp [hnone]⟩)
    have hhsT := hs92Oracle_mem_stage (m + 1) hmemT
    have hdiagT : diagLang hs92Oracle xk = true := by
      simp only [diagLang, @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨wk, by omega, hhsT⟩
    rw [hdiagT] at hpxk
    simp only [boolToWord, ↓reduceIte] at hpxk
    rw [hpxk] at hacc; simp at hacc

/-! ### Substage-2 Non-Killing and Rackoff Iterative Separator (`NoPInseparableDisjointNPPairs`) -/

-- Helper: `pairKillOne` fold monotonicity on `killed` and stage-`m` witness extraction.
private theorem pairKillOne_killed_mono (m : Nat) (st : StageState) (pIdx : Nat) :
    ∀ p ∈ st.killed, p ∈ (pairKillOne m st pIdx).killed := by
  unfold pairKillOne
  by_cases h1 : pIdx ∈ st.killed
  · simp [h1]
  · by_cases h2 : PairKillCond m st.fixed pIdx
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; intro p hp; exact List.mem_cons_of_mem _ hp
    · simp [h1, h2]

private theorem foldl_pairKillOne_killed_mono (m : Nat) (ps : List Nat) (st : StageState) :
    ∀ p ∈ st.killed, p ∈ (ps.foldl (pairKillOne m) st).killed := by
  induction ps generalizing st with
  | nil => exact fun _ h => h
  | cons q qs ih =>
    intro p hp; rw [List.foldl_cons]
    exact ih _ p (pairKillOne_killed_mono m st q p hp)

private theorem expCodeOne_killed_eq (m : Nat) (st : StageState) (z : Word) :
    (expCodeOne m st z).killed = st.killed := rfl

private theorem substage1_killed_eq (m : Nat) (st : StageState) :
    (substage1 m st).killed = st.killed := by
  unfold substage1; generalize wordsOfLen m = ws
  induction ws generalizing st with
  | nil => rfl
  | cons z zs ih => rw [List.foldl_cons, ih, expCodeOne_killed_eq]

open Classical in
private theorem substage3_killed_eq (m : Nat) (st : StageState) :
    (substage3 m st).killed = st.killed := by
  unfold substage3; dsimp only; split_ifs <;> rfl

-- Helper: if `pIdx` is newly added to `killed` during `ps.foldl (pairKillOne m) st`, then
-- `PairKillCond` held at some intermediate state whose `fixed ++ Δ` is contained in the final `fixed`.
private theorem pairKill_witness_of_newly_killed (m : Nat) (pIdx : Nat) :
    ∀ (ps : List Nat) (st : StageState),
      pIdx ∉ st.killed → pIdx ∈ (ps.foldl (pairKillOne m) st).killed →
      ∃ (F : List (Word × Bool)) (w : PairKillWitness),
        PairKillValid m F pIdx w ∧
        ∀ e ∈ F ++ w.Δ, e ∈ (ps.foldl (pairKillOne m) st).fixed := by
  intro ps; induction ps with
  | nil => intro st hnot hin; exact absurd hin hnot
  | cons q qs ih =>
    intro st hnot hin
    rw [List.foldl_cons] at hin ⊢
    by_cases hnow : pIdx ∈ (pairKillOne m st q).killed
    · unfold pairKillOne at hnow
      by_cases h1 : q ∈ st.killed
      · simp only [h1, ↓reduceIte] at hnow; exact absurd hnow hnot
      · by_cases h2 : PairKillCond m st.fixed q
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte] at hnow
          have hqp : pIdx = q := by
            cases List.mem_cons.mp hnow with
            | inl h => exact h
            | inr h => exact absurd h hnot
          subst hqp
          obtain ⟨ext, hext⟩ := substage2_fixed_prefix_list m qs (pairKillOne m st pIdx)
          refine ⟨st.fixed, Classical.choose h2, Classical.choose_spec h2, fun e he => ?_⟩
          rw [hext]
          have hfx : (pairKillOne m st pIdx).fixed = st.fixed ++ (Classical.choose h2).Δ := by
            unfold pairKillOne; simp [h1, h2]
          rw [hfx]; exact List.mem_append_left _ he
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte] at hnow; exact absurd hnow hnot
    · exact ih (pairKillOne m st q) hnow hin
where
  substage2_fixed_prefix_list (m : Nat) (qs : List Nat) (s : StageState) :
      ∃ ext, (qs.foldl (pairKillOne m) s).fixed = s.fixed ++ ext := by
    induction qs generalizing s with
    | nil => exact ⟨[], by simp⟩
    | cons r rs ih =>
      obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m s r
      obtain ⟨e2, h2⟩ := ih (pairKillOne m s r)
      exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

-- Helper: if `pIdx` is NEVER killed in any `stageState`, then at every stage `m ≥ pIdx`,
-- there exists a stage-`(m+1)`-consistent table `F` of size `≤ 2 ^ (5 * (m + 1) + 12)`
-- where `¬ PairKillCond m F pIdx`.
private theorem stage_unkilled_table {pIdx m : Nat} (hle : pIdx ≤ m)
    (hnever : ∀ r : Nat, pIdx ∉ (stageState r).killed) :
    ∃ F : List (Word × Bool),
      (∀ e ∈ F, e ∈ (stageState (m + 1)).fixed) ∧
      F.length ≤ 2 ^ (5 * (m + 1) + 12) ∧
      ¬ PairKillCond m F pIdx := by
  have hmemR : pIdx ∈ List.range (m + 1) := List.mem_range.mpr (by omega)
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hmemR
  set st1 := substage1 m (stageState m)
  set sBefore := before.foldl (pairKillOne m) st1
  have hnotK : pIdx ∉ sBefore.killed := by
    intro hk
    have h2 : pIdx ∈ (substage2 m st1).killed := by
      unfold substage2; rw [hsplit, List.foldl_append, List.foldl_cons]
      exact foldl_pairKillOne_killed_mono m after _ pIdx (pairKillOne_killed_mono m sBefore pIdx pIdx hk)
    have h3 : pIdx ∈ (stageState (m + 1)).killed := by
      rw [stageState, substage3_killed_eq]; exact h2
    exact hnever (m + 1) h3
  have hnoKill : ¬ PairKillCond m sBefore.fixed pIdx := by
    intro hcond
    have h1 : pIdx ∈ (pairKillOne m sBefore pIdx).killed := by
      unfold pairKillOne; simp [hnotK, hcond]
    have h2 : pIdx ∈ (substage2 m st1).killed := by
      unfold substage2; rw [hsplit, List.foldl_append, List.foldl_cons]
      exact foldl_pairKillOne_killed_mono m after _ pIdx h1
    have h3 : pIdx ∈ (stageState (m + 1)).killed := by
      rw [stageState, substage3_killed_eq]; exact h2
    exact hnever (m + 1) h3
  have hsub : ∀ e ∈ sBefore.fixed, e ∈ (stageState (m + 1)).fixed := by
    have hfold_pref : ∀ (qs : List Nat) (s : StageState),
        ∃ ext, (qs.foldl (pairKillOne m) s).fixed = s.fixed ++ ext := by
      intro qs; induction qs with
      | nil => intro s; exact ⟨[], by simp⟩
      | cons r rs ih =>
        intro s; obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m s r
        obtain ⟨e2, h2⟩ := ih (pairKillOne m s r)
        exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩
    obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m sBefore pIdx
    obtain ⟨e2, h2⟩ := hfold_pref after (pairKillOne m sBefore pIdx)
    obtain ⟨e3, h3⟩ := substage3_fixed_prefix m (substage2 m st1)
    have hsub2 : (substage2 m st1).fixed = sBefore.fixed ++ (e1 ++ e2) := by
      unfold substage2; rw [hsplit, List.foldl_append, List.foldl_cons, h2, h1, List.append_assoc]
    intro e he
    rw [stageState, h3, hsub2]; exact List.mem_append_left _ (List.mem_append_left _ he)
  have hlen : sBefore.fixed.length ≤ (stageState (m + 1)).fixed.length := by
    have hfold_pref : ∀ (qs : List Nat) (s : StageState),
        ∃ ext, (qs.foldl (pairKillOne m) s).fixed = s.fixed ++ ext := by
      intro qs; induction qs with
      | nil => intro s; exact ⟨[], by simp⟩
      | cons r rs ih =>
        intro s; obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m s r
        obtain ⟨e2, h2⟩ := ih (pairKillOne m s r)
        exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩
    obtain ⟨e1, h1⟩ := pairKillOne_fixed_prefix m sBefore pIdx
    obtain ⟨e2, h2⟩ := hfold_pref after (pairKillOne m sBefore pIdx)
    obtain ⟨e3, h3⟩ := substage3_fixed_prefix m (substage2 m st1)
    have hsub2 : (substage2 m st1).fixed = sBefore.fixed ++ (e1 ++ e2) := by
      unfold substage2; rw [hsplit, List.foldl_append, List.foldl_cons, h2, h1, List.append_assoc]
    rw [stageState, h3, hsub2, List.length_append, List.length_append]; omega
  exact ⟨sBefore.fixed, hsub, le_trans hlen (stageState_invariants (m + 1)).2.2.1, hnoKill⟩

-- Helper: true Band-1/2 trace of `runProg hs92Oracle` on any accepting computation.
private noncomputable def trueTrace (qs : List Word) : List (Word × Bool) :=
  (qs.filter (fun q => !isBand0 q)).map (fun q => (q, hs92Oracle q))

private theorem trueTrace_length_le (qs : List Word) : (trueTrace qs).length ≤ qs.length := by
  unfold trueTrace; rw [List.length_map]; exact List.length_filter_le _ _

private theorem trueTrace_agrees (qs : List Word) {e : Word × Bool} (he : e ∈ trueTrace qs) :
    isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2 := by
  unfold trueTrace at he
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
  rcases he with ⟨q, ⟨_, hb0⟩, rfl⟩; exact ⟨hb0, rfl⟩

private theorem trueTrace_covers {qs : List Word} {q : Word} (hq : q ∈ qs) (hb0 : isBand0 q = false) :
    (q, hs92Oracle q) ∈ trueTrace qs :=
  List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hb0]⟩, rfl⟩

private theorem tabNoConflict_of_agrees {T : List (Word × Bool)}
    (hA : ∀ e ∈ T, hs92Oracle e.1 = e.2) : TabNoConflict T := by
  intro q b₁ b₂ h1 h2
  have e1 : hs92Oracle q = b₁ := hA (q, b₁) h1
  have e2 : hs92Oracle q = b₂ := hA (q, b₂) h2
  rw [← e1, e2]

-- Helper: prefix-extension inner loop for Rackoff extraction using `q0Oracle`.
private noncomputable def rackoffExtStep (code C D : Nat) (st : Word) : Word :=
  let xt := evalPrim .fst st
  let pref := evalPrim .snd st
  let x := evalPrim .fst xt
  let tabW := evalPrim .snd xt
  let t := polyBound C D x.length
  let q0 := extQueryRaw code x t tabW (pref ++ [false])
  let q1 := extQueryRaw code x t tabW (pref ++ [true])
  let pref' :=
    if hs92Oracle q0 then pref ++ [false]
    else if hs92Oracle q1 then pref ++ [true]
    else pref
  pairWord xt pref'

-- Helper: `rackoffExtStep` lies in `InFP hs92Oracle`.
private theorem rackoffExtStep_inFP (code C D : Nat) :
    InFP hs92Oracle (rackoffExtStep code C D) := by
  have hxt := inFP_fst hs92Oracle
  have hpref := inFP_snd hs92Oracle
  have hx := inFP_comp hxt (inFP_fst hs92Oracle)
  have htab := inFP_comp hxt (inFP_snd hs92Oracle)
  have huT : InFP hs92Oracle (fun st => unary (polyBound C D (evalPrim .fst (evalPrim .fst st)).length)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hx (inFP_polyPad hs92Oracle C D))
      (inFP_const hs92Oracle [false])) (inFP_appendPair hs92Oracle))
      (fun st => by simp [unary, evalPrim])
  have hMkPref (b : Bool) : InFP hs92Oracle (fun st => evalPrim .snd st ++ [b]) :=
    inFP_of_eq (inFP_comp (inFP_pair hpref (inFP_const hs92Oracle [b])) (inFP_appendPair hs92Oracle))
      (fun st => by simp [evalPrim])
  have hMkQ (b : Bool) : InFP hs92Oracle (fun st =>
      extQueryRaw code (evalPrim .fst (evalPrim .fst st))
        (polyBound C D (evalPrim .fst (evalPrim .fst st)).length)
        (evalPrim .snd (evalPrim .fst st)) (evalPrim .snd st ++ [b])) :=
    inFP_of_eq (inFP_comp (inFP_pair huT (inFP_pair (inFP_const hs92Oracle (natToBits code))
      (inFP_pair hx (inFP_pair htab (hMkPref b))))) (inFP_tagBand hs92Oracle false false))
      (fun st => by rfl)
  have hq0 := inP_query (hMkQ false)
  have hq1 := inP_query (hMkQ true)
  have hpref' := inFP_if hq0 (hMkPref false) (inFP_if hq1 (hMkPref true) hpref)
  refine inFP_of_eq (inFP_pair hxt hpref') (fun st => ?_)
  dsimp only [rackoffExtStep]
  by_cases h0 : hs92Oracle (extQueryRaw code (evalPrim .fst (evalPrim .fst st))
      (polyBound C D (evalPrim .fst (evalPrim .fst st)).length)
      (evalPrim .snd (evalPrim .fst st)) (evalPrim .snd st ++ [false])) = true
  · simp [h0, boolToWord]
  · by_cases h1 : hs92Oracle (extQueryRaw code (evalPrim .fst (evalPrim .fst st))
        (polyBound C D (evalPrim .fst (evalPrim .fst st)).length)
        (evalPrim .snd (evalPrim .fst st)) (evalPrim .snd st ++ [true])) = true
    · simp [h0, h1, boolToWord]
    · simp [h0, h1, boolToWord]

-- Semantic invariant of the prefix-extension loop: if `q0Oracle (extQueryRaw code x t tabW []) = true`,
-- then after `M` steps (where `M` exceeds the max code length `(pairWord (pairWord w (encodeTable Δ)) []).length`),
-- the extracted `pref` equals `pairWord (pairWord w (encodeTable Δ)) []` for some valid `(w, Δ)`.
private theorem rackoffExt_sound (code C D : Nat) (x tabW : Word)
    (hinit : q0Oracle (extQueryRaw code x (polyBound C D x.length) tabW []) = true) :
    let t := polyBound C D x.length
    let M := 2 * (2 * t + t * (4 * t + 10) + 1) + 2
    let out := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
      (List.replicate M true) (pairWord (pairWord x tabW) []))
    ∃ (w : Word) (Δ : List (Word × Bool)),
      w.length ≤ t ∧ Δ.length ≤ t ∧
      (∀ e ∈ Δ, isBand0 e.1 = false ∧ e.1.length < t) ∧
      TabNoConflict (decodeTable tabW ++ Δ) ∧
      (let r := runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ)) (decodeProg code) (pairWord x w) t
       r.1 = some [true] ∧
       ∀ q' ∈ r.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ decodeTable tabW ++ Δ) ∧
      out = pairWord (pairWord w (encodeTable Δ)) [] := by
  set t := polyBound C D x.length
  set M := 2 * (2 * t + t * (4 * t + 10) + 1) + 2
  have hstep_pres : ∀ (k : Nat) (pref : Word),
      q0Oracle (extQueryRaw code x t tabW pref) = true →
      let fin := iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
        (List.replicate k true) (pairWord (pairWord x tabW) pref)
      evalPrim .fst fin = pairWord x tabW ∧
      q0Oracle (extQueryRaw code x t tabW (evalPrim .snd fin)) = true ∧
      ((evalPrim .snd fin).length = pref.length + k ∨
        (q0Oracle (extQueryRaw code x t tabW (evalPrim .snd fin ++ [false])) = false ∧
         q0Oracle (extQueryRaw code x t tabW (evalPrim .snd fin ++ [true])) = false)) := by
    intro k; induction k with
    | zero =>
      intro pref hq; simp [iterCountdown, evalPrim, hq]
    | succ k ih =>
      intro pref hq
      rw [List.replicate_succ, iterCountdown]
      have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
      have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
      have hstep : rackoffExtStep code C D (evalPrim .snd (pairWord (true :: List.replicate k true)
          (pairWord (pairWord x tabW) pref))) =
          pairWord (pairWord x tabW)
            (if q0Oracle (extQueryRaw code x t tabW (pref ++ [false])) then pref ++ [false]
             else if q0Oracle (extQueryRaw code x t tabW (pref ++ [true])) then pref ++ [true]
             else pref) := by
        dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
        rw [hs92Oracle_band0 (isBand0_extQueryRaw ..), hs92Oracle_band0 (isBand0_extQueryRaw ..)]
      rw [hstep]
      by_cases h0 : q0Oracle (extQueryRaw code x t tabW (pref ++ [false])) = true
      · simp only [h0, ↓reduceIte]
        obtain ⟨hf, hq', hdisj⟩ := ih (pref ++ [false]) h0
        refine ⟨hf, hq', ?_⟩
        rcases hdisj with hlen | hstop
        · exact Or.inl (by simp at hlen; omega)
        · exact Or.inr hstop
      · have h0f : q0Oracle (extQueryRaw code x t tabW (pref ++ [false])) = false := by
          cases h : q0Oracle (extQueryRaw code x t tabW (pref ++ [false])) <;> simp_all
        by_cases h1 : q0Oracle (extQueryRaw code x t tabW (pref ++ [true])) = true
        · simp only [h0f, Bool.false_eq_true, ↓reduceIte, h1]
          obtain ⟨hf, hq', hdisj⟩ := ih (pref ++ [true]) h1
          refine ⟨hf, hq', ?_⟩
          rcases hdisj with hlen | hstop
          · exact Or.inl (by simp at hlen; omega)
          · exact Or.inr hstop
        · have h1f : q0Oracle (extQueryRaw code x t tabW (pref ++ [true])) = false := by
            cases h : q0Oracle (extQueryRaw code x t tabW (pref ++ [true])) <;> simp_all
          simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte]
          -- Fixed point: `pref` stops changing for the remaining `k` steps!
          have hfix : ∀ (j : Nat),
              iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
                (List.replicate j true) (pairWord (pairWord x tabW) pref) =
              pairWord (pairWord x tabW) pref := by
            intro j; induction j with
            | zero => rfl
            | succ j ihj =>
              rw [List.replicate_succ, iterCountdown]
              have hs' : rackoffExtStep code C D (evalPrim .snd (pairWord (true :: List.replicate j true)
                  (pairWord (pairWord x tabW) pref))) = pairWord (pairWord x tabW) pref := by
                dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
                rw [hs92Oracle_band0 (isBand0_extQueryRaw ..), hs92Oracle_band0 (isBand0_extQueryRaw ..),
                  h0f, h1f]
                rfl
              rw [hs', ihj]
          rw [hfix k, hfst, hsnd]
          exact ⟨rfl, hq, Or.inr ⟨h0f, h1f⟩⟩
  obtain ⟨_, hqfin, hdisj⟩ := hstep_pres M [] hinit
  set out := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
    (List.replicate M true) (pairWord (pairWord x tabW) []))
  rw [q0Oracle_extQueryRaw_iff] at hqfin
  rcases hqfin with ⟨w, Δ, hw, hΔ, hΔb, hnc, hrun, hpref⟩
  have hcodeLen : (pairWord (pairWord w (encodeTable Δ)) []).length < M := by
    have h1 := encodeTable_length_le Δ t (fun e he => Nat.le_of_lt (hΔb e he).2)
    have h2 : Δ.length * (2 * t + 3) ≤ t * (4 * t + 10) :=
      Nat.mul_le_mul hΔ (by omega)
    simp only [pairWord_length, List.length_nil]; unfold M; omega
  have hstop : q0Oracle (extQueryRaw code x t tabW (out ++ [false])) = false ∧
      q0Oracle (extQueryRaw code x t tabW (out ++ [true])) = false := by
    rcases hdisj with hlen | hstop
    · have hle := List.IsPrefix.length_le hpref
      simp only [List.length_nil, Nat.zero_add] at hlen; omega
    · exact hstop
  refine ⟨w, Δ, hw, hΔ, hΔb, hnc, hrun, ?_⟩
  rcases hpref with ⟨rest, hrest⟩
  cases rest with
  | nil => simpa [out] using hrest
  | cons b bs =>
    have hnext : q0Oracle (extQueryRaw code x t tabW (out ++ [b])) = true := by
      rw [q0Oracle_extQueryRaw_iff]
      exact ⟨w, Δ, hw, hΔ, hΔb, hnc, hrun, ⟨bs, by rw [← hrest]; simp⟩⟩
    cases b
    · rw [hstop.1] at hnext; cases hnext
    · rw [hstop.2] at hnext; cases hnext

-- Helper: scan `tabΔ` (`encodeTable Δ` entries `pairWord (b :: q) rest`) and prepend every entry
-- with `hs92Oracle q ≠ b` as `pairWord (hs92Oracle q :: q) tabW`.
private noncomputable def rackoffScanStep (st : Word) : Word :=
  let tabΔ := evalPrim .fst st
  let tabW := evalPrim .snd st
  if tabΔ.isEmpty then st
  else
    let hd := evalPrim .fst tabΔ
    let tl := evalPrim .snd tabΔ
    let q := hd.tail
    let b := hd.getD 0 false
    let real := hs92Oracle q
    let tabW' := if real == b then tabW else pairWord (real :: q) tabW
    pairWord tl tabW'

-- Helper lemmas for `decodeTable` without recursive simp looping.
private theorem decodeTable_nil_eq : decodeTable [] = [] := by
  rw [decodeTable]; rfl

private theorem decodeTable_cons_eq (q : Word) (b : Bool) (tabW : Word) :
    decodeTable (pairWord (b :: q) tabW) = (q, b) :: decodeTable tabW := by
  rw [decodeTable]
  split
  · rename_i heq; rw [unpairWord_pairWord] at heq; cases heq
  · rename_i entry rest heq; rw [unpairWord_pairWord] at heq; cases heq; rfl

private theorem rackoffScanStep_inFP : InFP hs92Oracle rackoffScanStep := by
  have hΔ := inFP_fst hs92Oracle
  have hW := inFP_snd hs92Oracle
  have hhd := inFP_comp hΔ (inFP_fst hs92Oracle)
  have htl := inFP_comp hΔ (inFP_snd hs92Oracle)
  have hq : InFP hs92Oracle (fun st => (evalPrim .fst (evalPrim .fst st)).tail) :=
    inFP_comp hhd (inFP_tail hs92Oracle)
  have hbW : InFP hs92Oracle (fun st => boolToWord ((evalPrim .fst (evalPrim .fst st)).getD 0 false)) :=
    inFP_of_eq (inFP_comp (inFP_pair hhd (inFP_const hs92Oracle [])) (inFP_getBitPair hs92Oracle))
      (fun st => by simp [evalPrim])
  have hreal : InP hs92Oracle (fun st => hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail) :=
    inP_query hq
  have hsame : InFP hs92Oracle (fun st =>
      boolToWord (boolToWord (hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail) ==
        boolToWord ((evalPrim .fst (evalPrim .fst st)).getD 0 false))) :=
    inFP_of_eq (inFP_comp (inFP_pair hreal hbW) (inFP_eqPair hs92Oracle))
      (fun st => by simp [evalPrim])
  have hEntry : InFP hs92Oracle (fun st =>
      hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail :: (evalPrim .fst (evalPrim .fst st)).tail) :=
    inFP_of_eq (inFP_if hreal (inFP_comp hq (inFP_consBit hs92Oracle true))
      (inFP_comp hq (inFP_consBit hs92Oracle false)))
      (fun st => by
        by_cases hr : hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail = true
        · simp [hr, boolToWord]
        · have hrf : hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail = false := by
            cases h : hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail <;> simp_all
          simp [hrf, boolToWord])
  have hadd := inFP_pair hEntry hW
  have hW' := inFP_if hsame hW hadd
  have hres := inFP_if (inFP_comp hΔ (inFP_isNonEmpty hs92Oracle)) (inFP_pair htl hW') (inFP_id hs92Oracle)
  refine inFP_of_eq hres (fun st => ?_)
  dsimp only [rackoffScanStep]
  cases hE : (evalPrim .fst st).isEmpty
  · cases hR : hs92Oracle (evalPrim .fst (evalPrim .fst st)).tail <;>
      cases hB : (evalPrim .fst (evalPrim .fst st)).getD 0 false <;>
      simp [boolToWord]
  · simp [boolToWord]

-- Semantic effect of `rackoffScanStep` over `k ≥ Δ.length` iterations on `encodeTable Δ`.
private theorem rackoffScan_sound :
    ∀ (k : Nat) (Δ : List (Word × Bool)) (tabW : Word),
      Δ.length ≤ k →
      (∀ e ∈ Δ, isBand0 e.1 = false) →
      let out := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
        (List.replicate k true) (pairWord (encodeTable Δ) tabW))
      (∀ e ∈ decodeTable tabW, e ∈ decodeTable out) ∧
      (∀ e ∈ decodeTable out, e ∈ decodeTable tabW ∨
        ∃ b', (e.1, b') ∈ Δ ∧ hs92Oracle e.1 = e.2 ∧ isBand0 e.1 = false) ∧
      (∀ e ∈ Δ, hs92Oracle e.1 ≠ e.2 → (e.1, hs92Oracle e.1) ∈ decodeTable out) := by
  intro k; induction k with
  | zero =>
    intro Δ tabW hle _
    cases Δ with
    | nil => simp [iterCountdown, evalPrim]
    | cons _ _ => simp at hle
  | succ k ih =>
    intro Δ tabW hle hb0
    rw [List.replicate_succ, iterCountdown]
    have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
    have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
    cases Δ with
    | nil =>
      have hs : rackoffScanStep (evalPrim .snd (pairWord (true :: List.replicate k true)
          (pairWord (encodeTable []) tabW))) = pairWord (encodeTable []) tabW := by
        dsimp only [rackoffScanStep]; rw [hsnd, hfst, hsnd]; rfl
      rw [hs]; exact ih [] tabW (by simp) (by simp)
    | cons e es =>
      rcases e with ⟨q, b⟩
      have hne : (encodeTable ((q, b) :: es)).isEmpty = false := by
        simp [encodeTable, pairWord]
      have hs : rackoffScanStep (evalPrim .snd (pairWord (true :: List.replicate k true)
          (pairWord (encodeTable ((q, b) :: es)) tabW))) =
          pairWord (encodeTable es)
            (if hs92Oracle q == b then tabW else pairWord (hs92Oracle q :: q) tabW) := by
        dsimp only [rackoffScanStep]
        rw [hsnd, hfst, hsnd, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, encodeTable, hfst, hsnd, List.tail_cons,
          List.getD_cons_zero]
      rw [hs]
      set tabW1 := if hs92Oracle q == b then tabW else pairWord (hs92Oracle q :: q) tabW
      obtain ⟨hsub, hsrc, hdis⟩ := ih es tabW1 (by simp at hle; omega)
        (fun e' he' => hb0 e' (List.mem_cons_of_mem _ he'))
      have hdec1 : ∀ e', e' ∈ decodeTable tabW1 ↔
          e' ∈ decodeTable tabW ∨ (hs92Oracle q ≠ b ∧ e' = (q, hs92Oracle q)) := by
        intro e'
        by_cases hEq : hs92Oracle q = b
        · simp [tabW1, hEq]
        · have hbw : (hs92Oracle q == b) = false := beq_false_of_ne hEq
          have hdec : decodeTable (pairWord (hs92Oracle q :: q) tabW) =
              (q, hs92Oracle q) :: decodeTable tabW := decodeTable_cons_eq q (hs92Oracle q) tabW
          simp only [tabW1, hbw, Bool.false_eq_true, ↓reduceIte, hdec, List.mem_cons]
          constructor
          · rintro (rfl | hOld); exact Or.inr ⟨hEq, rfl⟩; exact Or.inl hOld
          · rintro (hOld | ⟨_, rfl⟩); exact Or.inr hOld; exact Or.inl rfl
      refine ⟨fun e' he' => hsub e' ((hdec1 e').mpr (Or.inl he')), ?_, ?_⟩
      · intro e' he'
        rcases hsrc e' he' with h1 | ⟨b', hmem, hA, hb0'⟩
        · rcases (hdec1 e').mp h1 with hOld | ⟨_, rfl⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨b, List.mem_cons_self .., rfl, hb0 (q, b) (List.mem_cons_self ..)⟩
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hmem, hA, hb0'⟩
      · intro e' he' hneq
        cases List.mem_cons.mp he' with
        | inl hEq =>
          subst hEq
          exact hsub _ ((hdec1 _).mpr (Or.inr ⟨hneq, rfl⟩))
        | inr hmem => exact hdis e' hmem hneq

-- Monotonicity of `IterStateBound` in the length bound `B`.
private theorem iterStateBound_mono {step : Word → Word} {B₁ B₂ : Nat} {cnt st : Word}
    (h : IterStateBound step B₁ cnt st) (hle : B₁ ≤ B₂) :
    IterStateBound step B₂ cnt st := by
  induction cnt generalizing st with
  | nil => trivial
  | cons _ cs ih => exact ⟨le_trans h.1 hle, ih h.2⟩

-- Length bound on `rackoffScanStep` states (each step increases `snd` by at most `2 * B + 8`).
private theorem rackoffScan_state_bound :
    ∀ (k : Nat) (tabΔ tabW : Word) (B : Nat),
      tabΔ.length ≤ B →
      IterStateBound (fun p => rackoffScanStep (evalPrim .snd p))
        (2 * B + (tabW.length + k * (2 * B + 8)) + 2)
        (List.replicate k true) (pairWord tabΔ tabW) := by
  intro k; induction k with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
    intro tabΔ tabW B hB
    rw [List.replicate_succ]; simp only [IterStateBound]
    have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
    have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
    have hle_self : ∀ w : Word, (evalPrim .fst w).length ≤ w.length ∧ (evalPrim .snd w).length ≤ w.length := by
      intro w; cases hu : unpairWord w with
      | none => simp [evalPrim, hu]
      | some pr =>
        have h := unpairWord_sound hu; simp only [evalPrim, hu]; rw [h, pairWord_length]; omega
    have htail : ∀ w : Word, w.tail.length ≤ w.length := fun w => by cases w <;> simp
    constructor
    · simp only [pairWord_length]; omega
    · have hs1 : rackoffScanStep (evalPrim .snd (pairWord (true :: List.replicate k true) (pairWord tabΔ tabW))) =
          if tabΔ.isEmpty then pairWord tabΔ tabW
          else
            let hd := evalPrim .fst tabΔ
            let tl := evalPrim .snd tabΔ
            let q := hd.tail
            let real := hs92Oracle q
            pairWord tl (if real == hd.getD 0 false then tabW else pairWord (real :: q) tabW) := by
        dsimp only [rackoffScanStep]; rw [hsnd, hfst, hsnd]
      rw [hs1]
      by_cases hE : tabΔ.isEmpty = true
      · simp only [hE, ↓reduceIte]
        have hmono := ih tabΔ tabW B hB
        have hmul : k * (2 * B + 8) ≤ (k + 1) * (2 * B + 8) := Nat.mul_le_mul_right _ (Nat.le_succ k)
        exact iterStateBound_mono hmono (by omega)
      · simp only [hE]
        set hd := evalPrim .fst tabΔ
        set tl := evalPrim .snd tabΔ
        set q := hd.tail
        set real := hs92Oracle q
        set tabW' := if real == hd.getD 0 false then tabW else pairWord (real :: q) tabW
        have htlB : tl.length ≤ B := le_trans (hle_self tabΔ).2 hB
        have hqB : q.length ≤ B := le_trans (htail hd) (le_trans (hle_self tabΔ).1 hB)
        have hW'len : tabW'.length ≤ tabW.length + (2 * B + 8) := by
          dsimp only [tabW']; split_ifs
          · omega
          · rw [pairWord_length, List.length_cons]; omega
        have hsub := ih tl tabW' B htlB
        exact iterStateBound_mono hsub (by nlinarith)

-- Prefix-extension sound lemma for any step count `M ≥ M₀`.
private theorem rackoffExt_sound_ge (code C D : Nat) (x tabW : Word)
    (hinit : q0Oracle (extQueryRaw code x (polyBound C D x.length) tabW []) = true)
    (M : Nat) (hM : 2 * (2 * polyBound C D x.length +
      polyBound C D x.length * (4 * polyBound C D x.length + 10) + 1) + 2 ≤ M) :
    let t := polyBound C D x.length
    let out := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
      (List.replicate M true) (pairWord (pairWord x tabW) []))
    ∃ (w : Word) (Δ : List (Word × Bool)),
      w.length ≤ t ∧ Δ.length ≤ t ∧
      (∀ e ∈ Δ, isBand0 e.1 = false ∧ e.1.length < t) ∧
      TabNoConflict (decodeTable tabW ++ Δ) ∧
      (let r := runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ)) (decodeProg code) (pairWord x w) t
       r.1 = some [true] ∧
       ∀ q' ∈ r.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ decodeTable tabW ++ Δ) ∧
      out = pairWord (pairWord w (encodeTable Δ)) [] := by
  set t := polyBound C D x.length
  set M₀ := 2 * (2 * t + t * (4 * t + 10) + 1) + 2
  obtain ⟨w, Δ, hw, hΔ, hΔb, hnc, hrun, hEq0⟩ := rackoffExt_sound code C D x tabW hinit
  have hsp : List.replicate M true = List.replicate M₀ true ++ List.replicate (M - M₀) true := by
    rw [← List.replicate_add]; congr 1; omega
  have hApp : ∀ (a b st : Word),
      iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p)) (a ++ b) st =
      iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p)) b
        (iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p)) a st) := by
    intro a; induction a with
    | nil => intro _ _; rfl
    | cons _ as iha =>
      intro b st; simp only [List.cons_append, iterCountdown, evalPrim, unpairWord_pairWord]; exact iha _ _
  set s0 := pairWord (pairWord w (encodeTable Δ)) []
  have hst0_eq : iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
      (List.replicate M₀ true) (pairWord (pairWord x tabW) []) =
      pairWord (pairWord x tabW) s0 := by
    have hpair : ∀ (k : Nat) (pref : Word),
        ∃ p', iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
          (List.replicate k true) (pairWord (pairWord x tabW) pref) = pairWord (pairWord x tabW) p' := by
      intro k; induction k with
      | zero => intro pref; exact ⟨pref, rfl⟩
      | succ k ih =>
        intro pref; rw [List.replicate_succ, iterCountdown]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]; exact ih _
    obtain ⟨p', hp'⟩ := hpair M₀ []
    rw [hp'] at hEq0 ⊢
    have : evalPrim .snd (pairWord (pairWord x tabW) p') = p' := by simp [evalPrim]
    rw [this] at hEq0; rw [hEq0]
  have hnoExt (b : Bool) : q0Oracle (extQueryRaw code x t tabW (s0 ++ [b])) = false := by
    by_contra hne
    have hT : q0Oracle (extQueryRaw code x t tabW (s0 ++ [b])) = true := by
      cases h : q0Oracle (extQueryRaw code x t tabW (s0 ++ [b])) <;> simp_all
    rw [q0Oracle_extQueryRaw_iff] at hT
    rcases hT with ⟨w', Δ', _, _, _, _, _, hpref⟩
    have hpref0 : s0 <+: pairWord (pairWord w' (encodeTable Δ')) [] :=
      List.IsPrefix.trans ⟨[b], rfl⟩ hpref
    have heq := pairWord_nil_prefix_eq hpref0
    have hle := List.IsPrefix.length_le hpref
    rw [← heq] at hle
    simp only [s0, List.length_append, List.length_singleton] at hle
    omega
  have hfix : ∀ (j : Nat),
      iterCountdown (fun p => rackoffExtStep code C D (evalPrim .snd p))
        (List.replicate j true) (pairWord (pairWord x tabW) s0) = pairWord (pairWord x tabW) s0 := by
    intro j; induction j with
    | zero => rfl
    | succ j ihj =>
      rw [List.replicate_succ, iterCountdown]
      have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
      have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
      have hs : rackoffExtStep code C D (evalPrim .snd (pairWord (true :: List.replicate j true)
          (pairWord (pairWord x tabW) s0))) = pairWord (pairWord x tabW) s0 := by
        dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
        rw [hs92Oracle_band0 (isBand0_extQueryRaw ..), hs92Oracle_band0 (isBand0_extQueryRaw ..),
          hnoExt false, hnoExt true]; rfl
      rw [hs, ihj]
  refine ⟨w, Δ, hw, hΔ, hΔb, hnc, hrun, ?_⟩
  rw [hsp, hApp, hst0_eq, hfix (M - M₀)]; simp [evalPrim, s0]

-- Helper: one outer Rackoff iteration on state `pairWord x tabW`.
private noncomputable def rackoffOuterStep (code₁ C₁ D₁ C_ext D_ext : Nat) (st : Word) : Word :=
  let x := evalPrim .fst st
  let tabW := evalPrim .snd st
  let t₁ := polyBound C₁ D₁ x.length
  if hs92Oracle (extQueryRaw code₁ x t₁ tabW []) then
    let codeWD := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
      (List.replicate (polyBound C_ext D_ext x.length) true) (pairWord (pairWord x tabW) []))
    let tabΔ := evalPrim .snd (evalPrim .fst codeWD)
    let tabW' := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
      (List.replicate t₁ true) (pairWord tabΔ tabW))
    pairWord x tabW'
  else st

-- Helper: Rackoff separator predicate on input `x`.
private noncomputable def rackoffSep (code₁ C₁ D₁ C_ext D_ext C_iter D_iter : Nat) (x : Word) : Bool :=
  let fin := iterCountdown (fun p => rackoffOuterStep code₁ C₁ D₁ C_ext D_ext (evalPrim .snd p))
    (List.replicate (polyBound C_iter D_iter x.length) true) (pairWord x [])
  hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) (evalPrim .snd fin) [])

-- `rackoffOuterStep` lies in `InFP hs92Oracle`.
private theorem rackoffOuterStep_inFP (code₁ C₁ D₁ C_ext D_ext : Nat) :
    InFP hs92Oracle (rackoffOuterStep code₁ C₁ D₁ C_ext D_ext) := by
  have hx := inFP_fst hs92Oracle
  have htab := inFP_snd hs92Oracle
  have huT : InFP hs92Oracle (fun st => unary (polyBound C₁ D₁ (evalPrim .fst st).length)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hx (inFP_polyPad hs92Oracle C₁ D₁))
      (inFP_const hs92Oracle [false])) (inFP_appendPair hs92Oracle))
      (fun st => by simp [unary, evalPrim])
  have hqInit : InP hs92Oracle (fun st =>
      hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
        (evalPrim .snd st) [])) :=
    inP_query (inFP_of_eq (inFP_comp (inFP_pair huT (inFP_pair (inFP_const hs92Oracle (natToBits code₁))
      (inFP_pair hx (inFP_pair htab (inFP_const hs92Oracle []))))) (inFP_tagBand hs92Oracle false false))
      (fun st => by rfl))
  have hExtLoop : InFP hs92Oracle (fun st =>
      iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
        (List.replicate (polyBound C_ext D_ext (evalPrim .fst st).length) true)
        (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) [])) := by
    refine inFP_iterCountdown (cb := C_ext + 8) (db := max D_ext 1)
      (inFP_comp hx (inFP_polyPad hs92Oracle C_ext D_ext))
      (inFP_pair (inFP_pair hx htab) (inFP_const hs92Oracle []))
      (inFP_comp (inFP_snd hs92Oracle) (rackoffExtStep_inFP code₁ C₁ D₁)) ?_
    intro st
    have hst_len : (pairWord (evalPrim .fst st) (evalPrim .snd st)).length ≤ st.length + 1 := by
      cases hu : unpairWord st with
      | none => simp [evalPrim, hu, pairWord_length]
      | some pr =>
        have hs := unpairWord_sound hu
        simp only [evalPrim, hu]; rw [← hs]; omega
    have hxle : (evalPrim .fst st).length ≤ st.length := by
      cases hu : unpairWord st with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    have hExtBd : ∀ (k : Nat) (pref : Word),
        IterStateBound (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
          (2 * (st.length + 1) + (pref.length + k) + 2)
          (List.replicate k true) (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) pref) := by
      intro k; induction k with
      | zero => intro _; trivial
      | succ k ih =>
        intro pref; rw [List.replicate_succ]; simp only [IterStateBound]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        constructor
        · rw [pairWord_length]; omega
        · have hstep1 : rackoffExtStep code₁ C₁ D₁ (evalPrim .snd
              (pairWord (true :: List.replicate k true)
                (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) pref))) =
              pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st))
                (if hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
                    (evalPrim .snd st) (pref ++ [false])) then pref ++ [false]
                 else if hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
                    (evalPrim .snd st) (pref ++ [true])) then pref ++ [true]
                 else pref) := by
            dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
          rw [hstep1]
          split_ifs
          · have h := ih (pref ++ [false]); simp only [List.length_append, List.length_singleton] at h
            exact iterStateBound_mono h (by omega)
          · have h := ih (pref ++ [true]); simp only [List.length_append, List.length_singleton] at h
            exact iterStateBound_mono h (by omega)
          · exact iterStateBound_mono (ih pref) (by omega)
    have h1 := hExtBd (polyBound C_ext D_ext (evalPrim .fst st).length) []
    have hleB : 2 * (st.length + 1) + (0 + polyBound C_ext D_ext (evalPrim .fst st).length) + 2 ≤
        polyBound (C_ext + 8) (max D_ext 1) st.length := by
      have hP := polyBound_mono_n (c := C_ext) (d := D_ext) hxle
      have hP2 := polyBound_mono_cd (n := st.length) (le_refl C_ext) (le_max_left D_ext 1)
      have hst1 : st.length + 2 ≤ (st.length + 2) ^ max D_ext 1 := by
        calc st.length + 2 = (st.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (st.length + 2) ^ max D_ext 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpos : 1 ≤ (st.length + 2) ^ max D_ext 1 := Nat.one_le_pow _ _ (by omega)
      unfold polyBound at hP hP2 ⊢; nlinarith
    exact iterStateBound_mono h1 (by simpa using hleB)
  have hTabΔ : InFP hs92Oracle (fun st =>
      evalPrim .snd (evalPrim .fst (evalPrim .snd (iterCountdown
        (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
        (List.replicate (polyBound C_ext D_ext (evalPrim .fst st).length) true)
        (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) []))))) :=
    inFP_comp (inFP_comp (inFP_comp hExtLoop (inFP_snd hs92Oracle)) (inFP_fst hs92Oracle))
      (inFP_snd hs92Oracle)
  have hCodeWD_len : ∀ st : Word,
      (evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
        (List.replicate (polyBound C_ext D_ext (evalPrim .fst st).length) true)
        (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) []))).length ≤
      polyBound C_ext D_ext (evalPrim .fst st).length := by
    intro st
    have hstep : ∀ (k : Nat) (pref : Word),
        (evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
          (List.replicate k true) (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) pref))).length ≤
        pref.length + k := by
      intro k; induction k with
      | zero => intro pref; simp [iterCountdown, evalPrim]
      | succ k ih =>
        intro pref; rw [List.replicate_succ, iterCountdown]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        have hstep1 : rackoffExtStep code₁ C₁ D₁ (evalPrim .snd
            (pairWord (true :: List.replicate k true)
              (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) pref))) =
            pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st))
              (if hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
                  (evalPrim .snd st) (pref ++ [false])) then pref ++ [false]
               else if hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
                  (evalPrim .snd st) (pref ++ [true])) then pref ++ [true]
               else pref) := by
          dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
        rw [hstep1]
        split_ifs
        · have := ih (pref ++ [false]); simp at this; omega
        · have := ih (pref ++ [true]); simp at this; omega
        · have := ih pref; omega
    simpa using hstep (polyBound C_ext D_ext (evalPrim .fst st).length) []
  have hScanLoop : InFP hs92Oracle (fun st =>
      iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
        (List.replicate (polyBound C₁ D₁ (evalPrim .fst st).length) true)
        (pairWord (evalPrim .snd (evalPrim .fst (evalPrim .snd (iterCountdown
          (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
          (List.replicate (polyBound C_ext D_ext (evalPrim .fst st).length) true)
          (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) [])))))
          (evalPrim .snd st))) := by
    refine inFP_iterCountdown (cb := 4 * (C₁ + 1) * (C_ext + 12) + 20) (db := D₁ + max D_ext 1)
      (inFP_comp hx (inFP_polyPad hs92Oracle C₁ D₁))
      (inFP_pair hTabΔ htab)
      (inFP_comp (inFP_snd hs92Oracle) rackoffScanStep_inFP) ?_
    intro st
    have hxle : (evalPrim .fst st).length ≤ st.length := by
      cases hu : unpairWord st with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    have htab_le : (evalPrim .snd st).length ≤ st.length := by
      cases hu : unpairWord st with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    have hsub_len : ∀ w : Word, (evalPrim .fst w).length ≤ w.length ∧ (evalPrim .snd w).length ≤ w.length := by
      intro w; cases hu : unpairWord w with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    have hΔlen : (evalPrim .snd (evalPrim .fst (evalPrim .snd (iterCountdown
          (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
          (List.replicate (polyBound C_ext D_ext (evalPrim .fst st).length) true)
          (pairWord (pairWord (evalPrim .fst st) (evalPrim .snd st)) []))))).length ≤
        polyBound C_ext D_ext st.length :=
      le_trans (hsub_len _).2 (le_trans (hsub_len _).1 (le_trans (hCodeWD_len st) (polyBound_mono_n hxle)))
    have h1 := rackoffScan_state_bound (polyBound C₁ D₁ (evalPrim .fst st).length) _ (evalPrim .snd st)
      (polyBound C_ext D_ext st.length) hΔlen
    have hB_le : 2 * polyBound C_ext D_ext st.length +
        ((evalPrim .snd st).length + polyBound C₁ D₁ (evalPrim .fst st).length *
          (2 * polyBound C_ext D_ext st.length + 8)) + 2 ≤
        polyBound (4 * (C₁ + 1) * (C_ext + 12) + 20) (D₁ + max D_ext 1) st.length := by
      set X := (st.length + 2) ^ (D₁ + max D_ext 1)
      have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
      have hstX : st.length + 2 ≤ X := by
        calc st.length + 2 = (st.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (st.length + 2) ^ (D₁ + max D_ext 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hP1 := polyBound_mono_n (c := C₁) (d := D₁) hxle
      have hPext := polyBound_mono_cd (n := st.length) (le_refl C_ext) (le_max_left D_ext 1)
      have hpos1 : 1 ≤ (st.length + 2) ^ max D_ext 1 := Nat.one_le_pow _ _ (by omega)
      have h2ext : 2 * polyBound C_ext D_ext st.length + 8 ≤
          2 * polyBound (C_ext + 10) (max D_ext 1) st.length := by
        unfold polyBound at hPext ⊢; nlinarith
      have hprod : polyBound C₁ D₁ (evalPrim .fst st).length *
          (2 * polyBound C_ext D_ext st.length + 8) ≤
          2 * (((C₁ + 1) * (C_ext + 11) + 1) * X) := by
        have hm := polyBound_mul_le C₁ D₁ (C_ext + 10) (max D_ext 1) st.length
        calc polyBound C₁ D₁ (evalPrim .fst st).length * (2 * polyBound C_ext D_ext st.length + 8)
            ≤ polyBound C₁ D₁ st.length * (2 * polyBound (C_ext + 10) (max D_ext 1) st.length) :=
              Nat.mul_le_mul hP1 h2ext
          _ = 2 * (polyBound C₁ D₁ st.length * polyBound (C_ext + 10) (max D_ext 1) st.length) := by ring
          _ ≤ 2 * polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) st.length :=
              Nat.mul_le_mul_left 2 hm
          _ = 2 * (((C₁ + 1) * (C_ext + 11) + 1) * X) := by rfl
      have hPext2 : polyBound C_ext D_ext st.length ≤ (C_ext + 12) * X := by
        have h := polyBound_mono_cd (n := st.length) (c₁ := C_ext) (c₂ := C_ext + 11)
          (d₁ := D_ext) (d₂ := D₁ + max D_ext 1) (by omega) (by omega)
        simpa [polyBound, X] using h
      have hC1 : C_ext + 12 ≤ (C₁ + 1) * (C_ext + 12) := Nat.le_mul_of_pos_left _ (by omega)
      have hC2 : (C₁ + 1) * (C_ext + 11) ≤ (C₁ + 1) * (C_ext + 12) := Nat.mul_le_mul_left _ (by omega)
      have hA1 : (C_ext + 12) * X ≤ ((C₁ + 1) * (C_ext + 12)) * X := Nat.mul_le_mul_right X hC1
      have hA2 : ((C₁ + 1) * (C_ext + 11)) * X ≤ ((C₁ + 1) * (C_ext + 12)) * X := Nat.mul_le_mul_right X hC2
      change 2 * polyBound C_ext D_ext st.length +
          ((evalPrim .snd st).length + polyBound C₁ D₁ (evalPrim .fst st).length *
            (2 * polyBound C_ext D_ext st.length + 8)) + 2 ≤
          (4 * (C₁ + 1) * (C_ext + 12) + 20 + 1) * X
      set A := ((C₁ + 1) * (C_ext + 12)) * X
      have hgoal : (4 * (C₁ + 1) * (C_ext + 12) + 20 + 1) * X = 4 * A + 21 * X := by ring
      rw [hgoal]
      have hprod' : polyBound C₁ D₁ (evalPrim .fst st).length *
          (2 * polyBound C_ext D_ext st.length + 8) ≤ 2 * A + 2 * X := by
        have : 2 * (((C₁ + 1) * (C_ext + 11) + 1) * X) =
            2 * (((C₁ + 1) * (C_ext + 11)) * X) + 2 * X := by ring
        omega
      omega
    exact iterStateBound_mono h1 hB_le
  have hBranch := inFP_pair hx (inFP_comp hScanLoop (inFP_snd hs92Oracle))
  refine inFP_of_eq (inFP_if hqInit hBranch (inFP_id hs92Oracle)) (fun st => ?_)
  dsimp only [rackoffOuterStep]
  by_cases h : hs92Oracle (extQueryRaw code₁ (evalPrim .fst st) (polyBound C₁ D₁ (evalPrim .fst st).length)
    (evalPrim .snd st) []) = true <;> simp [h, boolToWord]

-- `rackoffSep` lies in `InP hs92Oracle`.
private theorem rackoffSep_inP (code₁ C₁ D₁ C_ext D_ext C_iter D_iter : Nat) :
    InP hs92Oracle (rackoffSep code₁ C₁ D₁ C_ext D_ext C_iter D_iter) := by
  let C_outerB := 4 * (C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 20
  let D_outerB := D_iter + D₁ + max D_ext 1
  have hOuterLoop : InFP hs92Oracle (fun x =>
      iterCountdown (fun p => rackoffOuterStep code₁ C₁ D₁ C_ext D_ext (evalPrim .snd p))
        (List.replicate (polyBound C_iter D_iter x.length) true) (pairWord x [])) := by
    refine inFP_iterCountdown (cb := C_outerB) (db := D_outerB)
      (inFP_polyPad hs92Oracle C_iter D_iter)
      (inFP_pair (inFP_id hs92Oracle) (inFP_const hs92Oracle []))
      (inFP_comp (inFP_snd hs92Oracle) (rackoffOuterStep_inFP code₁ C₁ D₁ C_ext D_ext)) ?_
    intro x
    set B_step := polyBound C₁ D₁ x.length * (2 * polyBound C_ext D_ext x.length + 8)
    have hOuterInv : ∀ (k : Nat) (tabW : Word),
        IterStateBound (fun p => rackoffOuterStep code₁ C₁ D₁ C_ext D_ext (evalPrim .snd p))
          (2 * x.length + (tabW.length + k * B_step) + 2)
          (List.replicate k true) (pairWord x tabW) := by
      intro k; induction k with
      | zero => intro _; trivial
      | succ k ih =>
        intro tabW; rw [List.replicate_succ]; simp only [IterStateBound]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        have htail : ∀ w : Word, w.tail.length ≤ w.length := fun w => by cases w <;> simp
        constructor
        · rw [pairWord_length]; omega
        · have hstepO : rackoffOuterStep code₁ C₁ D₁ C_ext D_ext
              (evalPrim .snd (pairWord (true :: List.replicate k true) (pairWord x tabW))) =
              if hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW []) then
                let codeWD := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
                  (List.replicate (polyBound C_ext D_ext x.length) true) (pairWord (pairWord x tabW) []))
                let tabΔ := evalPrim .snd (evalPrim .fst codeWD)
                let tabW' := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
                  (List.replicate (polyBound C₁ D₁ x.length) true) (pairWord tabΔ tabW))
                pairWord x tabW'
              else pairWord x tabW := by
            dsimp only [rackoffOuterStep]; rw [hsnd, hfst, hsnd]
          rw [hstepO]
          split_ifs
          · set codeWD := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
              (List.replicate (polyBound C_ext D_ext x.length) true) (pairWord (pairWord x tabW) []))
            set tabΔ := evalPrim .snd (evalPrim .fst codeWD)
            set tabW' := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
              (List.replicate (polyBound C₁ D₁ x.length) true) (pairWord tabΔ tabW))
            have hCodeLen : codeWD.length ≤ polyBound C_ext D_ext x.length := by
              have hstep : ∀ (j : Nat) (pref : Word),
                  (evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
                    (List.replicate j true) (pairWord (pairWord x tabW) pref))).length ≤ pref.length + j := by
                intro j; induction j with
                | zero => intro pref; simp [iterCountdown, evalPrim]
                | succ j ihj =>
                  intro pref; rw [List.replicate_succ, iterCountdown]
                  have hstep1 : rackoffExtStep code₁ C₁ D₁ (evalPrim .snd
                      (pairWord (true :: List.replicate j true) (pairWord (pairWord x tabW) pref))) =
                      pairWord (pairWord x tabW)
                        (if hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW (pref ++ [false]))
                         then pref ++ [false]
                         else if hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW (pref ++ [true]))
                         then pref ++ [true]
                         else pref) := by
                    dsimp only [rackoffExtStep]; rw [hsnd, hfst, hsnd, hfst, hsnd]
                  rw [hstep1]
                  split_ifs
                  · have := ihj (pref ++ [false]); simp at this; omega
                  · have := ihj (pref ++ [true]); simp at this; omega
                  · have := ihj pref; omega
              simpa using hstep (polyBound C_ext D_ext x.length) []
            have hsub_len : ∀ w : Word, (evalPrim .fst w).length ≤ w.length ∧ (evalPrim .snd w).length ≤ w.length := by
              intro w; cases hu : unpairWord w with
              | none => simp [evalPrim, hu]
              | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
            have hΔlen : tabΔ.length ≤ polyBound C_ext D_ext x.length :=
              le_trans (hsub_len _).2 (le_trans (hsub_len _).1 hCodeLen)
            have hScanLen : ∀ (j : Nat) (dW wW : Word), dW.length ≤ polyBound C_ext D_ext x.length →
                (evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
                  (List.replicate j true) (pairWord dW wW))).length ≤
                wW.length + j * (2 * polyBound C_ext D_ext x.length + 8) := by
              intro j; induction j with
              | zero => intro dW wW _; simp [iterCountdown, evalPrim]
              | succ j ihj =>
                intro dW wW hdB; rw [List.replicate_succ, iterCountdown]
                have hs1 : rackoffScanStep (evalPrim .snd (pairWord (true :: List.replicate j true)
                    (pairWord dW wW))) =
                    if dW.isEmpty then pairWord dW wW
                    else
                      let hd := evalPrim .fst dW
                      let tl := evalPrim .snd dW
                      let q := hd.tail
                      let real := hs92Oracle q
                      pairWord tl (if real == hd.getD 0 false then wW else pairWord (real :: q) wW) := by
                  dsimp only [rackoffScanStep]; rw [hsnd, hfst, hsnd]
                rw [hs1]
                split_ifs
                · have := ihj dW wW hdB; nlinarith
                · set hd := evalPrim .fst dW
                  set tl := evalPrim .snd dW
                  set q := hd.tail
                  set real := hs92Oracle q
                  have htl : tl.length ≤ polyBound C_ext D_ext x.length := le_trans (hsub_len dW).2 hdB
                  have hq : q.length ≤ polyBound C_ext D_ext x.length :=
                    le_trans (htail hd) (le_trans (hsub_len dW).1 hdB)
                  have hw1 : (if real == hd.getD 0 false then wW else pairWord (real :: q) wW).length ≤
                      wW.length + (2 * polyBound C_ext D_ext x.length + 8) := by
                    split_ifs
                    · omega
                    · rw [pairWord_length, List.length_cons]; omega
                  have := ihj tl (if real == hd.getD 0 false then wW else pairWord (real :: q) wW) htl; nlinarith
            have hW' : tabW'.length ≤ tabW.length + B_step := hScanLen _ _ _ hΔlen
            exact iterStateBound_mono (ih tabW') (by nlinarith)
          · exact iterStateBound_mono (ih tabW) (by nlinarith)
    have h1 := hOuterInv (polyBound C_iter D_iter x.length) []
    have hB_le : 2 * x.length + (0 + polyBound C_iter D_iter x.length * B_step) + 2 ≤
        polyBound C_outerB D_outerB x.length := by
      set X := (x.length + 2) ^ D_outerB
      have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
      have hxX : x.length + 2 ≤ X := by
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ D_outerB := Nat.pow_le_pow_right (by omega) (by unfold D_outerB; omega)
      have hPext := polyBound_mono_cd (n := x.length) (le_refl C_ext) (le_max_left D_ext 1)
      have hposE : 1 ≤ (x.length + 2) ^ max D_ext 1 := Nat.one_le_pow _ _ (by omega)
      have h2ext : 2 * polyBound C_ext D_ext x.length + 8 ≤
          2 * polyBound (C_ext + 10) (max D_ext 1) x.length := by
        unfold polyBound at hPext ⊢; nlinarith
      have hB1 : B_step ≤ 2 * polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length := by
        have hm := polyBound_mul_le C₁ D₁ (C_ext + 10) (max D_ext 1) x.length
        calc B_step ≤ polyBound C₁ D₁ x.length * (2 * polyBound (C_ext + 10) (max D_ext 1) x.length) :=
              Nat.mul_le_mul_left _ h2ext
          _ = 2 * (polyBound C₁ D₁ x.length * polyBound (C_ext + 10) (max D_ext 1) x.length) := by ring
          _ ≤ 2 * polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length :=
              Nat.mul_le_mul_left 2 hm
      have hProd : polyBound C_iter D_iter x.length * B_step ≤
          2 * (((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 1) * X) := by
        have hm := polyBound_mul_le C_iter D_iter ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length
        have hm2 : polyBound C_iter D_iter x.length *
            polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length ≤
            polyBound ((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1)) D_outerB x.length :=
          le_trans hm (polyBound_mono_cd (le_refl _) (by unfold D_outerB; omega))
        calc polyBound C_iter D_iter x.length * B_step
            ≤ polyBound C_iter D_iter x.length *
              (2 * polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length) :=
              Nat.mul_le_mul_left _ hB1
          _ = 2 * (polyBound C_iter D_iter x.length *
              polyBound ((C₁ + 1) * (C_ext + 11)) (D₁ + max D_ext 1) x.length) := by ring
          _ ≤ 2 * polyBound ((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1)) D_outerB x.length :=
              Nat.mul_le_mul_left 2 hm2
          _ = 2 * (((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 1) * X) := rfl
      set A := ((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1)) * X
      have hProd' : polyBound C_iter D_iter x.length * B_step ≤ 2 * A + 2 * X := by
        have : 2 * (((C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 1) * X) = 2 * A + 2 * X := by ring
        omega
      change 2 * x.length + (0 + polyBound C_iter D_iter x.length * B_step) + 2 ≤
        (4 * (C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 20 + 1) * X
      have hgoal : (4 * (C_iter + 1) * ((C₁ + 1) * (C_ext + 11) + 1) + 20 + 1) * X =
          4 * A + 21 * X := by ring
      rw [hgoal]; omega
    exact iterStateBound_mono h1 (by simpa using hB_le)
  have huT : InFP hs92Oracle (fun x => unary (polyBound C₁ D₁ x.length)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_polyPad hs92Oracle C₁ D₁)
      (inFP_const hs92Oracle [false])) (inFP_appendPair hs92Oracle))
      (fun x => by simp [unary, evalPrim])
  exact inP_query (inFP_of_eq (inFP_comp (inFP_pair huT (inFP_pair (inFP_const hs92Oracle (natToBits code₁))
    (inFP_pair (inFP_id hs92Oracle) (inFP_pair (inFP_comp hOuterLoop (inFP_snd hs92Oracle))
      (inFP_const hs92Oracle []))))) (inFP_tagBand hs92Oracle false false))
    (fun x => by rfl))

-- Helper: `2 * (2 * t + t * (4 * t + 10) + 1) + 2 ≤ polyBound (40 * (C₁ + 1)^2 + 40) (2 * D₁) n`.
private theorem rackoff_ext_budget_le (C₁ D₁ n : Nat) :
    let t := polyBound C₁ D₁ n
    2 * (2 * t + t * (4 * t + 10) + 1) + 2 ≤ polyBound (40 * (C₁ + 1) ^ 2 + 40) (2 * D₁) n := by
  set t := polyBound C₁ D₁ n
  set X := (n + 2) ^ (2 * D₁)
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have ht_sq : t * t = (C₁ + 1) ^ 2 * X := by
    unfold t polyBound X; rw [two_mul, Nat.pow_add]; ring
  have ht_le : t ≤ (C₁ + 1) * X := by
    have hpow : (n + 2) ^ D₁ ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
    unfold t polyBound; exact Nat.mul_le_mul_left _ hpow
  have hC1 : C₁ + 1 ≤ (C₁ + 1) ^ 2 := by nlinarith
  have ht_le2 : t ≤ (C₁ + 1) ^ 2 * X := le_trans ht_le (Nat.mul_le_mul_right X hC1)
  change 2 * (2 * t + t * (4 * t + 10) + 1) + 2 ≤ (40 * (C₁ + 1) ^ 2 + 40 + 1) * X
  set A := (C₁ + 1) ^ 2 * X
  have hlhs : 2 * (2 * t + t * (4 * t + 10) + 1) + 2 = 8 * (t * t) + 24 * t + 4 := by ring
  have hrhs : (40 * (C₁ + 1) ^ 2 + 40 + 1) * X = 40 * A + 41 * X := by ring
  rw [hlhs, hrhs, ht_sq]; omega

-- Helper: filter-length strict drop when a predicate becomes strictly stronger at a witness `a₀ ∈ l`.
private theorem filter_length_lt_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (himp : ∀ a, p a = true → q a = true) {a₀ : α} (hmem : a₀ ∈ l)
    (hq0 : q a₀ = true) (hp0 : p a₀ = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hle : (xs.filter p).length ≤ (xs.filter q).length := by
      clear ih hmem a₀ hq0 hp0
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hp : p y <;> cases hq : q y <;> (simp_all; try omega)
    cases List.mem_cons.mp hmem with
    | inl hEq =>
      subst hEq; simp only [hp0, hq0, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    | inr htail =>
      have hlt := ih htail
      cases hp : p x <;> cases hq : q x <;> (simp_all; try omega)

-- Helper: whenever `F_m` is an unkilled stage table and `Δ₂` is the true Band-1/2 trace of `p₂` on `(x, w₂)`,
-- any accepting patched trace `Δ₁` of `code₁` on `(x, w₁)` extending `tabW` must conflict with `hs92Oracle`
-- on some query in `U = dedupWords (F_m.map Prod.fst ++ Δ₂.map Prod.fst)`.
private theorem rackoff_exists_conflict
    {code₁ C₁ D₁ C₂ D₂ m : Nat} {p₂ : OracleWordProg}
    {x w₁ w₂ tabW : Word} {F_m Δ₁ Δ₂ : List (Word × Bool)}
    (ht_le_2m : polyBound C₁ D₁ x.length + polyBound C₂ D₂ x.length ≤ 2 ^ m)
    (hw1 : w₁.length ≤ polyBound C₁ D₁ x.length)
    (hw2C : w₂.length ≤ polyBound C₂ D₂ x.length)
    (hΔ₂_len : Δ₂.length ≤ polyBound C₂ D₂ x.length)
    (hΔ₂_A : ∀ e ∈ Δ₂, isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2)
    (hΔ₂_cov : ∀ q ∈ (runProg hs92Oracle p₂ (pairWord x w₂) (polyBound C₂ D₂ x.length)).2.2,
      isBand0 q = false → (q, hs92Oracle q) ∈ Δ₂)
    (hrun2 : (runProg hs92Oracle p₂ (pairWord x w₂) (polyBound C₂ D₂ x.length)).1 = some [true])
    (hFm_A : ∀ e ∈ F_m, hs92Oracle e.1 = e.2)
    (hFm_noKill : ¬ PairKillCond m F_m (Nat.pair (Nat.pair code₁ (Nat.pair C₁ D₁))
      (Nat.pair (encodeProg p₂) (Nat.pair C₂ D₂))))
    (hA : ∀ e ∈ decodeTable tabW, isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2)
    (hnc1 : TabNoConflict (decodeTable tabW ++ Δ₁))
    (hr1_acc : (runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ₁))
      (decodeProg code₁) (pairWord x w₁) (polyBound C₁ D₁ x.length)).1 = some [true])
    (hr1_cov : ∀ q ∈ (runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ₁))
      (decodeProg code₁) (pairWord x w₁) (polyBound C₁ D₁ x.length)).2.2,
      isBand0 q = false → ∃ b, (q, b) ∈ decodeTable tabW ++ Δ₁) :
    ∃ e ∈ Δ₁, e.1 ∈ dedupWords (F_m.map Prod.fst ++ Δ₂.map Prod.fst) ∧ hs92Oracle e.1 ≠ e.2 := by
  set t₁ := polyBound C₁ D₁ x.length
  set t₂ := polyBound C₂ D₂ x.length
  set U := dedupWords (F_m.map Prod.fst ++ Δ₂.map Prod.fst)
  by_contra hnoHit; push Not at hnoHit
  set r₁ := runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ₁)) (decodeProg code₁) (pairWord x w₁) t₁
  set Δ₁_act := (r₁.2.2.filter (fun q => !isBand0 q)).map
    (fun q => (q, patchOracle q0Oracle (decodeTable tabW ++ Δ₁) q))
  set Δ' := (Δ₁_act ++ Δ₂).filter (fun e => (tableLookupList F_m e.1).isNone)
  have hΔ₁_act_len : Δ₁_act.length ≤ t₁ := by
    unfold Δ₁_act; rw [List.length_map]
    have hi := (runProg_invariants (patchOracle q0Oracle (decodeTable tabW ++ Δ₁)) t₁
      (decodeProg code₁) (pairWord x w₁)).2.1
    change r₁.2.2.length + r₁.2.1 ≤ t₁ at hi
    exact le_trans (List.length_filter_le _ _) (by omega)
  have hΔ'_len : Δ'.length ≤ 2 ^ m := by
    have h1 : Δ'.length ≤ (Δ₁_act ++ Δ₂).length := List.length_filter_le _ _
    rw [List.length_append] at h1
    exact le_trans h1 (le_trans (Nat.add_le_add hΔ₁_act_len hΔ₂_len) ht_le_2m)
  have hΔ₁_act_U : ∀ e ∈ Δ₁_act, e.1 ∈ U → hs92Oracle e.1 = e.2 := by
    intro e he hU
    unfold Δ₁_act at he
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
    rcases he with ⟨q, ⟨hq, hb0⟩, rfl⟩
    obtain ⟨b, hb⟩ := hr1_cov q hq hb0
    have hlu := tableLookupList_eq_some_of_mem hnc1 hb
    simp only [patchOracle, hb0, Bool.false_eq_true, ↓reduceIte, hlu]
    simp only [List.mem_append] at hb
    rcases hb with hT | hD
    · exact (hA _ hT).2
    · exact hnoHit (q, b) hD hU
  have hΔ₁_act_nc : TabNoConflict Δ₁_act := by
    intro q b₁ b₂ h1 h2
    unfold Δ₁_act at h1 h2
    simp only [List.mem_map, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨q1, _, rfl, rfl⟩; rcases h2 with ⟨q2, _, hqeq, rfl⟩
    rw [hqeq]
  have hnc' : TabNoConflict (F_m ++ Δ') := by
    intro q b₁ b₂ h1 h2
    simp only [List.mem_append] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hFm_A (q, b₁) h1).symm.trans (hFm_A (q, b₂) h2)
    · simp only [Δ', List.mem_filter, Option.isNone_iff_eq_none] at h2
      exact absurd h1 (not_mem_of_tableLookupList_eq_none h2.2 b₁)
    · simp only [Δ', List.mem_filter, Option.isNone_iff_eq_none] at h1
      exact absurd h2 (not_mem_of_tableLookupList_eq_none h1.2 b₂)
    · simp only [Δ', List.mem_filter, List.mem_append] at h1 h2
      rcases h1.1 with ha1 | hb1 <;> rcases h2.1 with ha2 | hb2
      · exact hΔ₁_act_nc q b₁ b₂ ha1 ha2
      · have hqU : q ∈ U := mem_dedupWords_iff.mpr (List.mem_append_right _
          (List.mem_map.mpr ⟨(q, b₂), hb2, rfl⟩))
        exact (hΔ₁_act_U (q, b₁) ha1 hqU).symm.trans (hΔ₂_A (q, b₂) hb2).2
      · have hqU : q ∈ U := mem_dedupWords_iff.mpr (List.mem_append_right _
          (List.mem_map.mpr ⟨(q, b₁), hb1, rfl⟩))
        exact (hΔ₂_A (q, b₁) hb1).2.symm.trans (hΔ₁_act_U (q, b₂) ha2 hqU)
      · exact (hΔ₂_A (q, b₁) hb1).2.symm.trans (hΔ₂_A (q, b₂) hb2).2
  have hΔ'_b0 : ∀ e ∈ Δ', isBand0 e.1 = false := by
    intro e he; simp only [Δ', List.mem_filter, List.mem_append] at he
    rcases he.1 with h1 | h2
    · unfold Δ₁_act at h1; simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at h1
      rcases h1 with ⟨_, ⟨_, hb0⟩, rfl⟩; exact hb0
    · exact (hΔ₂_A e h2).1
  have hr1_eq : runProg (patchOracle q0Oracle (F_m ++ Δ')) (decodeProg code₁) (pairWord x w₁) t₁ = r₁ := by
    symm; apply runProg_congr
    intro q hq
    by_cases hb0 : isBand0 q = true
    · simp [patchOracle, hb0]
    · have hb0f : isBand0 q = false := by cases h : isBand0 q <;> simp_all
      set val := patchOracle q0Oracle (decodeTable tabW ++ Δ₁) q
      have hact : (q, val) ∈ Δ₁_act :=
        List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hb0f]⟩, rfl⟩
      have hmem : (q, val) ∈ F_m ++ Δ' := by
        cases hlu : tableLookupList F_m q with
        | none =>
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_append_left _ hact, by simp [hlu]⟩)
        | some bf =>
          have hFm := mem_of_tableLookupList_eq_some hlu
          have hqU : q ∈ U := mem_dedupWords_iff.mpr (List.mem_append_left _
            (List.mem_map.mpr ⟨(q, bf), hFm, rfl⟩))
          have heqV : bf = val := (hFm_A (q, bf) hFm).symm.trans (hΔ₁_act_U (q, val) hact hqU)
          rw [← heqV]; exact List.mem_append_left _ hFm
      have hlu' := tableLookupList_eq_some_of_mem hnc' hmem
      simp [patchOracle, hb0f, hlu', val]
  have hr2_eq : runProg (patchOracle q0Oracle (F_m ++ Δ')) p₂ (pairWord x w₂) t₂ =
      runProg hs92Oracle p₂ (pairWord x w₂) t₂ := by
    symm; apply runProg_congr
    intro q hq
    by_cases hb0 : isBand0 q = true
    · rw [hs92Oracle_band0 hb0]; simp [patchOracle, hb0]
    · have hb0f : isBand0 q = false := by cases h : isBand0 q <;> simp_all
      have hmem : (q, hs92Oracle q) ∈ F_m ++ Δ' := by
        cases hlu : tableLookupList F_m q with
        | none =>
          exact List.mem_append_right _ (List.mem_filter.mpr
            ⟨List.mem_append_right _ (hΔ₂_cov q hq hb0f), by simp [hlu]⟩)
        | some bf =>
          have hFm := mem_of_tableLookupList_eq_some hlu
          have hEq : hs92Oracle q = bf := hFm_A (q, bf) hFm
          rw [hEq]; exact List.mem_append_left _ hFm
      have hlu' := tableLookupList_eq_some_of_mem hnc' hmem
      simp [patchOracle, hb0f, hlu']
  apply hFm_noKill
  refine ⟨⟨x, w₁, w₂, Δ'⟩, ?_⟩
  unfold PairKillValid
  have hunp : Nat.unpair (Nat.pair (Nat.pair code₁ (Nat.pair C₁ D₁))
      (Nat.pair (encodeProg p₂) (Nat.pair C₂ D₂))) =
      (Nat.pair code₁ (Nat.pair C₁ D₁), Nat.pair (encodeProg p₂) (Nat.pair C₂ D₂)) := Nat.unpair_pair _ _
  have hunp1 : Nat.unpair (Nat.pair code₁ (Nat.pair C₁ D₁)) = (code₁, Nat.pair C₁ D₁) := Nat.unpair_pair _ _
  have hcd1 : Nat.unpair (Nat.pair C₁ D₁) = (C₁, D₁) := Nat.unpair_pair _ _
  have hunp2 : Nat.unpair (Nat.pair (encodeProg p₂) (Nat.pair C₂ D₂)) =
      (encodeProg p₂, Nat.pair C₂ D₂) := Nat.unpair_pair _ _
  have hcd2 : Nat.unpair (Nat.pair C₂ D₂) = (C₂, D₂) := Nat.unpair_pair _ _
  simp only [hunp, hunp1, hcd1, hunp2, hcd2, decodeProg_encodeProg]
  refine ⟨ht_le_2m, hw1, hw2C, hΔ'_len, hΔ'_b0, hnc', ?_, ?_⟩
  · rw [hr1_eq]; refine ⟨hr1_acc, fun q hq hb0f => ?_⟩
    set val := patchOracle q0Oracle (decodeTable tabW ++ Δ₁) q
    have hact : (q, val) ∈ Δ₁_act :=
      List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hb0f]⟩, rfl⟩
    cases hlu : tableLookupList F_m q with
    | none =>
      exact ⟨val, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_append_left _ hact, by simp [hlu]⟩)⟩
    | some bf => exact ⟨bf, List.mem_append_left _ (mem_of_tableLookupList_eq_some hlu)⟩
  · rw [hr2_eq]; refine ⟨hrun2, fun q hq hb0f => ?_⟩
    cases hlu : tableLookupList F_m q with
    | none =>
      exact ⟨hs92Oracle q, List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_append_right _ (hΔ₂_cov q hq hb0f), by simp [hlu]⟩)⟩
    | some bf => exact ⟨bf, List.mem_append_left _ (mem_of_tableLookupList_eq_some hlu)⟩

/-- **Homer–Selman Theorem 2 (No `P`-Inseparable Disjoint `NP` Pairs):**
Under `hs92Oracle`, every disjoint pair of `NP^{hs92Oracle}` languages is `P^{hs92Oracle}`-separable. -/
theorem hs92_no_pInseparable_disjoint_np_pairs :
    NoPInseparableDisjointNPPairs hs92Oracle := by
  intro L₁ L₂ hDisj
  rcases hDisj.1 with ⟨V₁, cw₁, dw₁, hV₁, hL₁⟩
  rcases hDisj.2.1 with ⟨V₂, cw₂, dw₂, hV₂, hL₂⟩
  -- Wrap witness-length bounds directly inside `V₁'` and `V₂'`.
  let V₁' : Word → Bool := fun z =>
    decide ((evalPrim .snd z).length ≤ polyBound cw₁ dw₁ (evalPrim .fst z).length) && V₁ z
  let V₂' : Word → Bool := fun z =>
    decide ((evalPrim .snd z).length ≤ polyBound cw₂ dw₂ (evalPrim .fst z).length) && V₂ z
  have hV₁' : InP hs92Oracle V₁' :=
    inP_of_eq (inP_and (inFP_leLen (inFP_snd hs92Oracle)
      (inFP_comp (inFP_fst hs92Oracle) (inFP_polyPad hs92Oracle cw₁ dw₁))) hV₁)
      (fun z => by simp only [V₁', List.length_replicate])
  have hV₂' : InP hs92Oracle V₂' :=
    inP_of_eq (inP_and (inFP_leLen (inFP_snd hs92Oracle)
      (inFP_comp (inFP_fst hs92Oracle) (inFP_polyPad hs92Oracle cw₂ dw₂))) hV₂)
      (fun z => by simp only [V₂', List.length_replicate])
  rcases hV₁' with ⟨p₁, cp₁, dp₁, hp₁⟩
  rcases hV₂' with ⟨p₂, cp₂, dp₂, hp₂⟩
  -- Unified polynomial bounds `polyBound Cᵢ Dᵢ x.length` dominating both witness length and verifier time.
  let cPair₁ := 2 + cw₁ + 2
  let dPair₁ := max dw₁ 1
  let C₁ := max cw₁ ((cp₁ + 1) * (cPair₁ + 3) ^ dp₁) + 2
  let D₁ := max dw₁ (dp₁ * dPair₁)
  let cPair₂ := 2 + cw₂ + 2
  let dPair₂ := max dw₂ 1
  let C₂ := max cw₂ ((cp₂ + 1) * (cPair₂ + 3) ^ dp₂) + 2
  let D₂ := max dw₂ (dp₂ * dPair₂)
  have hDom₁ : ∀ x w : Word, w.length ≤ polyBound cw₁ dw₁ x.length →
      w.length ≤ polyBound C₁ D₁ x.length ∧
      polyBound cp₁ dp₁ (pairWord x w).length ≤ polyBound C₁ D₁ x.length := by
    intro x w hw
    have h1 : polyBound cw₁ dw₁ x.length ≤ polyBound C₁ D₁ x.length :=
      polyBound_mono_cd (by omega) (le_max_left _ _)
    have hlen : (pairWord x w).length ≤ polyBound cPair₁ dPair₁ x.length := by
      rw [pairWord_length]
      have hx : x.length + 2 ≤ (x.length + 2) ^ dPair₁ := by
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ dPair₁ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hwb : polyBound cw₁ dw₁ x.length ≤ polyBound cw₁ dPair₁ x.length :=
        polyBound_mono_cd (le_refl _) (le_max_left _ _)
      have hpos : 1 ≤ (x.length + 2) ^ dPair₁ := Nat.one_le_pow _ _ (by omega)
      unfold cPair₁ polyBound at hw hwb ⊢; nlinarith
    have h2 : polyBound cp₁ dp₁ (pairWord x w).length ≤ polyBound C₁ D₁ x.length :=
      le_trans (polyBound_mono_n hlen)
        (le_trans (polyBound_comp_le cp₁ dp₁ cPair₁ dPair₁ x.length)
          (polyBound_mono_cd (by omega) (le_max_right _ _)))
    exact ⟨le_trans hw h1, h2⟩
  have hDom₂ : ∀ x w : Word, w.length ≤ polyBound cw₂ dw₂ x.length →
      w.length ≤ polyBound C₂ D₂ x.length ∧
      polyBound cp₂ dp₂ (pairWord x w).length ≤ polyBound C₂ D₂ x.length := by
    intro x w hw
    have h1 : polyBound cw₂ dw₂ x.length ≤ polyBound C₂ D₂ x.length :=
      polyBound_mono_cd (by omega) (le_max_left _ _)
    have hlen : (pairWord x w).length ≤ polyBound cPair₂ dPair₂ x.length := by
      rw [pairWord_length]
      have hx : x.length + 2 ≤ (x.length + 2) ^ dPair₂ := by
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ dPair₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hwb : polyBound cw₂ dw₂ x.length ≤ polyBound cw₂ dPair₂ x.length :=
        polyBound_mono_cd (le_refl _) (le_max_left _ _)
      have hpos : 1 ≤ (x.length + 2) ^ dPair₂ := Nat.one_le_pow _ _ (by omega)
      unfold cPair₂ polyBound at hw hwb ⊢; nlinarith
    have h2 : polyBound cp₂ dp₂ (pairWord x w).length ≤ polyBound C₂ D₂ x.length :=
      le_trans (polyBound_mono_n hlen)
        (le_trans (polyBound_comp_le cp₂ dp₂ cPair₂ dPair₂ x.length)
          (polyBound_mono_cd (by omega) (le_max_right _ _)))
    exact ⟨le_trans hw h1, h2⟩
  let i₁ := Nat.pair (encodeProg p₁) (Nat.pair C₁ D₁)
  let i₂ := Nat.pair (encodeProg p₂) (Nat.pair C₂ D₂)
  let pIdx := Nat.pair i₁ i₂
  -- Step 1: `pIdx` is NEVER killed at any stage `r`, because `L₁` and `L₂` are disjoint!
  have hnever : ∀ r : Nat, pIdx ∉ (stageState r).killed := by
    intro r
    induction r with
    | zero => simp [stageState]
    | succ m ih =>
      intro hin
      rw [stageState, substage3_killed_eq] at hin
      have hnot1 : pIdx ∉ (substage1 m (stageState m)).killed := by
        rw [substage1_killed_eq]; exact ih
      obtain ⟨F, w, hval, hFsub⟩ :=
        pairKill_witness_of_newly_killed m pIdx (List.range (m + 1)) (substage1 m (stageState m))
          hnot1 hin
      have hsubM : ∀ e ∈ F ++ w.Δ, e ∈ (stageState (m + 1)).fixed := by
        obtain ⟨e3, h3⟩ := substage3_fixed_prefix m (substage2 m (substage1 m (stageState m)))
        intro e he; rw [stageState, h3]; exact List.mem_append_left _ (hFsub e he)
      rcases hval with ⟨_, _, _, _, _, _, ⟨hr1, hcov1⟩, ⟨hr2, hcov2⟩⟩
      have hunp : Nat.unpair pIdx = (i₁, i₂) := Nat.unpair_pair _ _
      have hunp1 : Nat.unpair i₁ = (encodeProg p₁, Nat.pair C₁ D₁) := Nat.unpair_pair _ _
      have hcd1 : Nat.unpair (Nat.pair C₁ D₁) = (C₁, D₁) := Nat.unpair_pair _ _
      have hunp2 : Nat.unpair i₂ = (encodeProg p₂, Nat.pair C₂ D₂) := Nat.unpair_pair _ _
      have hcd2 : Nat.unpair (Nat.pair C₂ D₂) = (C₂, D₂) := Nat.unpair_pair _ _
      simp only [hunp, hunp1, hcd1, hunp2, hcd2, decodeProg_encodeProg] at hr1 hcov1 hr2 hcov2
      have hhs1 := runProg_hs92_eq_patch (m := m + 1) hsubM hcov1
      have hhs2 := runProg_hs92_eq_patch (m := m + 1) hsubM hcov2
      rw [← hhs1] at hr1; rw [← hhs2] at hr2
      -- Both `p₁` and `p₂` accept on `w.x` under `hs92Oracle`, contradicting `L₁ ∩ L₂ = ∅`!
      have hacc1 : V₁' (pairWord w.x w.w₁) = true := by
        have h1 := hp₁ (pairWord w.x w.w₁)
        have h2 := runProg_fst_mono hr1 (le_max_left (polyBound C₁ D₁ w.x.length)
          (polyBound cp₁ dp₁ (pairWord w.x w.w₁).length))
        have h3 := runProg_fst_mono h1 (le_max_right (polyBound C₁ D₁ w.x.length)
          (polyBound cp₁ dp₁ (pairWord w.x w.w₁).length))
        rw [h2] at h3; dsimp only at h3
        cases hv : V₁' (pairWord w.x w.w₁)
        · rw [hv] at h3; simp [boolToWord] at h3
        · rfl
      have hacc2 : V₂' (pairWord w.x w.w₂) = true := by
        have h1 := hp₂ (pairWord w.x w.w₂)
        have h2 := runProg_fst_mono hr2 (le_max_left (polyBound C₂ D₂ w.x.length)
          (polyBound cp₂ dp₂ (pairWord w.x w.w₂).length))
        have h3 := runProg_fst_mono h1 (le_max_right (polyBound C₂ D₂ w.x.length)
          (polyBound cp₂ dp₂ (pairWord w.x w.w₂).length))
        rw [h2] at h3; dsimp only at h3
        cases hv : V₂' (pairWord w.x w.w₂)
        · rw [hv] at h3; simp [boolToWord] at h3
        · rfl
      simp only [V₁', evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hacc1
      simp only [V₂', evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hacc2
      exact hDisj.2.2 w.x ⟨(hL₁ w.x).mpr ⟨w.w₁, hacc1.1, hacc1.2⟩,
        (hL₂ w.x).mpr ⟨w.w₂, hacc2.1, hacc2.2⟩⟩
  -- Step 2: Construct Rackoff's iterative `P^{hs92Oracle}` separator `sep`.
  let Dsum := max D₁ D₂
  let Csum := C₁ + C₂ + 2
  let Kbase := 2 ^ (18 + 5 * pIdx) * (2 * (Csum + 1)) ^ 5
  let C_iter := Kbase + C₂ + 4
  let D_iter := 5 * Dsum
  let C_ext := 40 * (C₁ + 1) ^ 2 + 40
  let D_ext := 2 * D₁
  let code₁ := encodeProg p₁
  let stepO : Word → Word := rackoffOuterStep code₁ C₁ D₁ C_ext D_ext
  let sep : Word → Bool := rackoffSep code₁ C₁ D₁ C_ext D_ext C_iter D_iter
  have hSepP : InP hs92Oracle sep := rackoffSep_inP code₁ C₁ D₁ C_ext D_ext C_iter D_iter
  -- Step 3: Prove `IsPSeparator hs92Oracle L₁ L₂ sep`!
  refine ⟨sep, hSepP, ?_, ?_⟩
  · -- Soundness on `L₁`: if `L₁ x = true`, every intermediate `tabW` agrees with `hs92Oracle`,
    -- so the true trace `Δ₁` is always a valid extension, hence `sep x = true`.
    intro x hL1x
    obtain ⟨w₁, hw₁, hV1x⟩ := (hL₁ x).mp hL1x
    have hV1'x : V₁' (pairWord x w₁) = true := by
      simp [V₁', evalPrim, hw₁, hV1x]
    have ⟨hw1C, htp1⟩ := hDom₁ x w₁ hw₁
    have hrun1 : (runProg hs92Oracle p₁ (pairWord x w₁) (polyBound C₁ D₁ x.length)).1 = some [true] := by
      have h := runProg_fst_mono (hp₁ (pairWord x w₁)) htp1
      simpa [hV1'x, boolToWord] using h
    -- Loop invariant: `decodeTable tabW` always agrees with `hs92Oracle`!
    have hAgrees : ∀ (k : Nat) (tabW : Word),
        (∀ e ∈ decodeTable tabW, isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2) →
        let fin := iterCountdown (fun p => stepO (evalPrim .snd p))
          (List.replicate k true) (pairWord x tabW)
        evalPrim .fst fin = x ∧
        ∀ e ∈ decodeTable (evalPrim .snd fin), isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2 := by
      intro k; induction k with
      | zero =>
        intro tabW hA
        exact ⟨by simp [iterCountdown, evalPrim], fun e he => hA e (by simpa [iterCountdown, evalPrim] using he)⟩
      | succ k ih =>
        intro tabW hA; rw [List.replicate_succ, iterCountdown]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        have hsO : stepO (evalPrim .snd (pairWord (true :: List.replicate k true) (pairWord x tabW))) =
            if hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW []) then
              let codeWD := evalPrim .snd (iterCountdown (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
                (List.replicate (polyBound C_ext D_ext x.length) true) (pairWord (pairWord x tabW) []))
              let tabΔ := evalPrim .snd (evalPrim .fst codeWD)
              let tabW' := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
                (List.replicate (polyBound C₁ D₁ x.length) true) (pairWord tabΔ tabW))
              pairWord x tabW'
            else pairWord x tabW := by
          dsimp only [stepO, rackoffOuterStep]; rw [hsnd, hfst, hsnd]
        rw [hsO]
        by_cases hq : hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW []) = true
        · simp only [hq, ↓reduceIte]
          rw [hs92Oracle_band0 (isBand0_extQueryRaw ..)] at hq
          have hMle := rackoff_ext_budget_le C₁ D₁ x.length
          have hExt := rackoffExt_sound_ge code₁ C₁ D₁ x tabW hq (polyBound C_ext D_ext x.length) hMle
          rcases hExt with ⟨w, Δ, _, hΔlen, hΔb0, _, _, hcodeEq⟩
          have htabΔ_eq : evalPrim .snd (evalPrim .fst (evalPrim .snd (iterCountdown
              (fun p => rackoffExtStep code₁ C₁ D₁ (evalPrim .snd p))
              (List.replicate (polyBound C_ext D_ext x.length) true)
              (pairWord (pairWord x tabW) [])))) = encodeTable Δ := by
            rw [hcodeEq]; simp [evalPrim]
          rw [htabΔ_eq]
          obtain ⟨_, hsrc, _⟩ := rackoffScan_sound (polyBound C₁ D₁ x.length) Δ tabW hΔlen
            (fun e he => (hΔb0 e he).1)
          apply ih
          intro e he
          rcases hsrc e he with hOld | ⟨_, _, hEq, hb0⟩
          · exact hA e hOld
          · exact ⟨hb0, hEq⟩
        · simp only [hq]; exact ih tabW hA
    obtain ⟨_, hFinA⟩ := hAgrees (polyBound C_iter D_iter x.length) [] (by rw [decodeTable_nil_eq]; simp)
    set tabFin := evalPrim .snd (iterCountdown (fun p => stepO (evalPrim .snd p))
      (List.replicate (polyBound C_iter D_iter x.length) true) (pairWord x []))
    dsimp only [sep, rackoffSep]
    rw [hs92Oracle_band0 (isBand0_extQueryRaw ..), q0Oracle_extQueryRaw_iff]
    set t₁ := polyBound C₁ D₁ x.length
    set qs₁ := (runProg hs92Oracle p₁ (pairWord x w₁) t₁).2.2
    set Δ₁ := trueTrace qs₁
    have hΔ₁_len : Δ₁.length ≤ t₁ := by
      have hi := (runProg_invariants hs92Oracle t₁ p₁ (pairWord x w₁)).2.1
      change qs₁.length + _ ≤ t₁ at hi
      exact le_trans (trueTrace_length_le qs₁) (by omega)
    have hΔ₁_b : ∀ e ∈ Δ₁, isBand0 e.1 = false ∧ e.1.length < t₁ := by
      intro e he
      unfold Δ₁ trueTrace at he
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at he
      rcases he with ⟨q, ⟨hq, hb0⟩, rfl⟩
      exact ⟨hb0, (runProg_invariants hs92Oracle t₁ p₁ (pairWord x w₁)).2.2.1 q hq⟩
    have hnc : TabNoConflict (decodeTable tabFin ++ Δ₁) := by
      apply tabNoConflict_of_agrees
      intro e he; simp only [List.mem_append] at he
      rcases he with h1 | h2
      · exact (hFinA e h1).2
      · exact (trueTrace_agrees qs₁ h2).2
    have hcongr : runProg (patchOracle q0Oracle (decodeTable tabFin ++ Δ₁)) (decodeProg code₁)
        (pairWord x w₁) t₁ = runProg hs92Oracle p₁ (pairWord x w₁) t₁ := by
      rw [show decodeProg code₁ = p₁ from decodeProg_encodeProg p₁]
      symm; apply runProg_congr
      intro q hq
      by_cases hb0 : isBand0 q = true
      · simp [patchOracle, hs92Oracle, hb0]
      · have hb0f : isBand0 q = false := by cases h : isBand0 q <;> simp_all
        have hmem : (q, hs92Oracle q) ∈ decodeTable tabFin ++ Δ₁ :=
          List.mem_append_right _ (trueTrace_covers hq hb0f)
        have hlu := tableLookupList_eq_some_of_mem hnc hmem
        simp [patchOracle, hb0f, hlu]
    refine ⟨w₁, Δ₁, hw1C, hΔ₁_len, hΔ₁_b, hnc, ?_, List.nil_prefix⟩
    rw [hcongr]
    exact ⟨hrun1, fun q hq hb0f => ⟨hs92Oracle q, List.mem_append_right _ (trueTrace_covers hq hb0f)⟩⟩
  · -- Soundness on `L₂`: if `L₂ x = true`, suppose for contradiction `sep x = true`.
    intro x hL2x
    by_contra hsepF
    have hsepT : sep x = true := by cases h : sep x <;> simp_all
    obtain ⟨w₂, hw₂, hV2x⟩ := (hL₂ x).mp hL2x
    have hV2'x : V₂' (pairWord x w₂) = true := by simp [V₂', evalPrim, hw₂, hV2x]
    have ⟨hw2C, htp2⟩ := hDom₂ x w₂ hw₂
    set t₁ := polyBound C₁ D₁ x.length
    set t₂ := polyBound C₂ D₂ x.length
    have hrun2 : (runProg hs92Oracle p₂ (pairWord x w₂) t₂).1 = some [true] := by
      have h := runProg_fst_mono (hp₂ (pairWord x w₂)) htp2
      simpa [hV2'x, boolToWord] using h
    set qs₂ := (runProg hs92Oracle p₂ (pairWord x w₂) t₂).2.2
    set Δ₂ := trueTrace qs₂
    have hΔ₂_len : Δ₂.length ≤ t₂ := by
      have hi := (runProg_invariants hs92Oracle t₂ p₂ (pairWord x w₂)).2.1
      change qs₂.length + _ ≤ t₂ at hi
      exact le_trans (trueTrace_length_le qs₂) (by omega)
    -- Pick stage `m := max pIdx (Nat.log 2 (t₁ + t₂ + 1) + 1)`.
    set m := max pIdx (Nat.log 2 (t₁ + t₂ + 1) + 1)
    have hm_ge : pIdx ≤ m := le_max_left _ _
    have ht_le_2m : t₁ + t₂ ≤ 2 ^ m := by
      have h1 : t₁ + t₂ + 1 < 2 ^ (Nat.log 2 (t₁ + t₂ + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) _
      have h2 : 2 ^ (Nat.log 2 (t₁ + t₂ + 1) + 1) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      omega
    obtain ⟨F_m, hFm_sub, hFm_len, hFm_noKill⟩ := stage_unkilled_table hm_ge hnever
    -- Show `F_m.length + Δ₂.length < polyBound C_iter D_iter x.length`!
    have h2m_le : 2 ^ m ≤ 2 ^ pIdx * (2 * (t₁ + t₂ + 1)) := by
      have hlog : 2 ^ (Nat.log 2 (t₁ + t₂ + 1) + 1) ≤ 2 * (t₁ + t₂ + 1) := by
        rw [Nat.pow_succ]; have := Nat.pow_log_le_self 2 (show t₁ + t₂ + 1 ≠ 0 by omega); omega
      cases max_choice pIdx (Nat.log 2 (t₁ + t₂ + 1) + 1) with
      | inl h =>
        have hmEq : m = pIdx := h
        rw [hmEq]; have : 1 ≤ 2 * (t₁ + t₂ + 1) := by omega
        calc 2 ^ pIdx = 2 ^ pIdx * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ pIdx * (2 * (t₁ + t₂ + 1)) := Nat.mul_le_mul_left _ this
      | inr h =>
        have hmEq : m = Nat.log 2 (t₁ + t₂ + 1) + 1 := h
        rw [hmEq]; have hpos : 1 ≤ 2 ^ pIdx := Nat.one_le_pow _ _ (by omega)
        calc 2 ^ (Nat.log 2 (t₁ + t₂ + 1) + 1) ≤ 2 * (t₁ + t₂ + 1) := hlog
          _ = 1 * (2 * (t₁ + t₂ + 1)) := (Nat.one_mul _).symm
          _ ≤ 2 ^ pIdx * (2 * (t₁ + t₂ + 1)) := Nat.mul_le_mul_right _ hpos
    have hIter_gt : F_m.length + Δ₂.length < polyBound C_iter D_iter x.length := by
      have hsum_le : t₁ + t₂ + 1 ≤ polyBound Csum Dsum x.length := by
        have h1 : t₁ ≤ polyBound C₁ Dsum x.length := polyBound_mono_cd (le_refl _) (le_max_left _ _)
        have h2 : t₂ ≤ polyBound C₂ Dsum x.length := polyBound_mono_cd (le_refl _) (le_max_right _ _)
        have hpos : 1 ≤ (x.length + 2) ^ Dsum := Nat.one_le_pow _ _ (by omega)
        unfold Csum polyBound at h1 h2 ⊢; nlinarith
      have h5pow : 2 ^ (5 * (m + 1) + 12) = 2 ^ 17 * (2 ^ m) ^ 5 := by
        rw [show 5 * (m + 1) + 12 = 17 + 5 * m by omega, Nat.pow_add, Nat.pow_mul']
      have h2m5 : (2 ^ m) ^ 5 ≤ (2 ^ pIdx) ^ 5 * (2 * polyBound Csum Dsum x.length) ^ 5 := by
        calc (2 ^ m) ^ 5 ≤ (2 ^ pIdx * (2 * polyBound Csum Dsum x.length)) ^ 5 :=
              Nat.pow_le_pow_left (le_trans h2m_le (Nat.mul_le_mul_left _ (by omega))) 5
          _ = (2 ^ pIdx) ^ 5 * (2 * polyBound Csum Dsum x.length) ^ 5 := Nat.mul_pow _ _ _
      have hpoly5 : (2 * polyBound Csum Dsum x.length) ^ 5 ≤
          (2 * (Csum + 1)) ^ 5 * (x.length + 2) ^ (5 * Dsum) := by
        have h1 : 2 * polyBound Csum Dsum x.length = (2 * (Csum + 1)) * (x.length + 2) ^ Dsum := by
          unfold polyBound; ring
        rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm Dsum 5]
      have h17 : 2 ^ 17 * (2 ^ pIdx) ^ 5 ≤ 2 ^ (18 + 5 * pIdx) := by
        rw [← Nat.pow_mul, Nat.mul_comm pIdx 5, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hFm_bd : 2 ^ (5 * (m + 1) + 12) ≤ Kbase * (x.length + 2) ^ D_iter := by
        unfold Kbase D_iter
        calc 2 ^ (5 * (m + 1) + 12) = 2 ^ 17 * (2 ^ m) ^ 5 := h5pow
          _ ≤ 2 ^ 17 * ((2 ^ pIdx) ^ 5 * (2 * polyBound Csum Dsum x.length) ^ 5) := Nat.mul_le_mul_left _ h2m5
          _ = (2 ^ 17 * (2 ^ pIdx) ^ 5) * (2 * polyBound Csum Dsum x.length) ^ 5 := by ring
          _ ≤ 2 ^ (18 + 5 * pIdx) * ((2 * (Csum + 1)) ^ 5 * (x.length + 2) ^ (5 * Dsum)) :=
              Nat.mul_le_mul h17 hpoly5
          _ = (2 ^ (18 + 5 * pIdx) * (2 * (Csum + 1)) ^ 5) * (x.length + 2) ^ (5 * Dsum) := by ring
      have ht2_bd : t₂ ≤ (C₂ + 1) * (x.length + 2) ^ D_iter :=
        polyBound_mono_cd (le_refl C₂) (by unfold D_iter Dsum; omega)
      have hpos : 1 ≤ (x.length + 2) ^ D_iter := Nat.one_le_pow _ _ (by omega)
      change F_m.length + Δ₂.length < (Kbase + C₂ + 4 + 1) * (x.length + 2) ^ D_iter
      set X := (x.length + 2) ^ D_iter
      have hrhs : (Kbase + C₂ + 4 + 1) * X = Kbase * X + (C₂ + 1) * X + 4 * X := by ring
      rw [hrhs]; omega
    -- Target query set `U := dedupWords (F_m.map Prod.fst ++ Δ₂.map Prod.fst)`.
    set U := dedupWords (F_m.map Prod.fst ++ Δ₂.map Prod.fst)
    have hU_len : U.length ≤ F_m.length + Δ₂.length := by
      have h1 := dedupWords_length_le (F_m.map Prod.fst ++ Δ₂.map Prod.fst)
      simp only [List.length_append, List.length_map] at h1; exact h1
    -- Measure function: number of elements of `U` NOT yet in `decodeTable tabW`.
    let rem (tabW : Word) : Nat := (U.filter (fun q => (tableLookupList (decodeTable tabW) q).isNone)).length
    -- Key progress lemma: if `tabW` agrees with `hs92Oracle` and `q0Oracle` returns `true` at `tabW`,
    -- then one outer step keeps `tabW'` agreeing with `hs92Oracle` AND strictly decreases `rem`!
    have hProgress : ∀ tabW : Word,
        (∀ e ∈ decodeTable tabW, isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2) →
        hs92Oracle (extQueryRaw code₁ x t₁ tabW []) = true →
        let st' := stepO (pairWord x tabW)
        evalPrim .fst st' = x ∧
        (∀ e ∈ decodeTable (evalPrim .snd st'), isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2) ∧
        rem (evalPrim .snd st') < rem tabW := by
      intro tabW hA hq
      have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
      have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
      have hq0 : q0Oracle (extQueryRaw code₁ x t₁ tabW []) = true := by
        rwa [hs92Oracle_band0 (isBand0_extQueryRaw ..)] at hq
      have hMle := rackoff_ext_budget_le C₁ D₁ x.length
      obtain ⟨w₁, Δ₁, hw1, hΔ1_len, hΔ1_b0, hnc1, ⟨hr1_acc, hr1_cov⟩, hcodeEq⟩ :=
        rackoffExt_sound_ge code₁ C₁ D₁ x tabW hq0 (polyBound C_ext D_ext x.length) hMle
      set tabW' := evalPrim .snd (iterCountdown (fun p => rackoffScanStep (evalPrim .snd p))
        (List.replicate t₁ true) (pairWord (encodeTable Δ₁) tabW))
      have hst'_eq : stepO (pairWord x tabW) = pairWord x tabW' := by
        dsimp only [stepO, rackoffOuterStep]; rw [hfst, hsnd, hq]
        simp only [↓reduceIte, hcodeEq, hfst, hsnd]; rfl
      dsimp only
      rw [hst'_eq, hfst, hsnd]
      obtain ⟨hsubW, hsrcW, hdisW⟩ := rackoffScan_sound t₁ Δ₁ tabW hΔ1_len (fun e he => (hΔ1_b0 e he).1)
      have hA' : ∀ e ∈ decodeTable tabW', isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2 := by
        intro e he; rcases hsrcW e he with hOld | ⟨_, _, hEq, hb0⟩
        · exact hA e hOld
        · exact ⟨hb0, hEq⟩
      refine ⟨rfl, hA', ?_⟩
      -- Show `∃ e ∈ Δ₁, e.1 ∈ U ∧ hs92Oracle e.1 ≠ e.2` via `rackoff_exists_conflict`.
      have hexHit : ∃ e ∈ Δ₁, e.1 ∈ U ∧ hs92Oracle e.1 ≠ e.2 :=
        rackoff_exists_conflict ht_le_2m hw1 hw2C hΔ₂_len
          (fun e he => trueTrace_agrees qs₂ he)
          (fun q hq hb0 => trueTrace_covers hq hb0)
          hrun2 (fun e he => hs92Oracle_mem_stage (m + 1) (hFm_sub e he))
          hFm_noKill hA hnc1 hr1_acc hr1_cov
      -- Use `hexHit` to show `rem tabW' < rem tabW`!
      rcases hexHit with ⟨⟨qHit, bHit⟩, hHitΔ, hHitU, hHitNeq⟩
      have hNotInW : tableLookupList (decodeTable tabW) qHit = none := by
        cases hlu : tableLookupList (decodeTable tabW) qHit with
        | none => rfl
        | some bOld =>
          have hOld := mem_of_tableLookupList_eq_some hlu
          have hEq := hnc1 qHit bOld bHit (List.mem_append_left _ hOld) (List.mem_append_right _ hHitΔ)
          have hAold := (hA _ hOld).2
          rw [hEq] at hAold; exact absurd hAold hHitNeq
      have hInW' : (tableLookupList (decodeTable tabW') qHit).isNone = false := by
        have hmem := hdisW (qHit, bHit) hHitΔ hHitNeq
        have hlu := tableLookupList_eq_some_of_mem (tabNoConflict_of_agrees (fun e he => (hA' e he).2)) hmem
        simp [hlu]
      have hMonoNone : ∀ q, (tableLookupList (decodeTable tabW') q).isNone = true →
          (tableLookupList (decodeTable tabW) q).isNone = true := by
        intro q hnone'
        cases hlu : tableLookupList (decodeTable tabW) q with
        | none => rfl
        | some bOld =>
          have hmem' := hsubW _ (mem_of_tableLookupList_eq_some hlu)
          have hlu' := tableLookupList_eq_some_of_mem (tabNoConflict_of_agrees (fun e he => (hA' e he).2)) hmem'
          rw [hlu'] at hnone'; cases hnone'
      exact filter_length_lt_of_imp hMonoNone hHitU (by simp [hNotInW]) hInW'
    -- Run induction over the `polyBound C_iter D_iter x.length` outer iterations!
    have hLoopProg : ∀ (k : Nat) (tabW : Word),
        (∀ e ∈ decodeTable tabW, isBand0 e.1 = false ∧ hs92Oracle e.1 = e.2) →
        hs92Oracle (extQueryRaw code₁ x t₁
          (evalPrim .snd (iterCountdown (fun p => stepO (evalPrim .snd p))
            (List.replicate k true) (pairWord x tabW))) []) = true →
        k ≤ rem tabW := by
      intro k; induction k with
      | zero => intro _ _ _; exact Nat.zero_le _
      | succ k ih =>
        intro tabW hA hfinT
        rw [List.replicate_succ, iterCountdown] at hfinT
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        by_cases hq : hs92Oracle (extQueryRaw code₁ x t₁ tabW []) = true
        · obtain ⟨_, hA', hlt⟩ := hProgress tabW hA hq
          set st' := stepO (pairWord x tabW)
          have hst'Eq : st' = pairWord x (evalPrim .snd st') := by
            dsimp only [st', stepO, rackoffOuterStep]; rw [hfst, hsnd, hq]; simp [hsnd]
          rw [hsnd] at hfinT
          change hs92Oracle (extQueryRaw code₁ x t₁
            (evalPrim .snd (iterCountdown (fun p => stepO (evalPrim .snd p))
              (List.replicate k true) st')) []) = true at hfinT
          rw [hst'Eq] at hfinT
          have hkle := ih (evalPrim .snd st') hA' hfinT
          omega
        · have hqf : hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW []) = false := by
            cases h : hs92Oracle (extQueryRaw code₁ x (polyBound C₁ D₁ x.length) tabW [])
            · rfl
            · exact absurd h hq
          have hstuck : ∀ j : Nat,
              iterCountdown (fun p => stepO (evalPrim .snd p))
                (List.replicate j true) (pairWord x tabW) = pairWord x tabW := by
            intro j; induction j with
            | zero => rfl
            | succ j ihj =>
              rw [List.replicate_succ, iterCountdown]
              have hs : stepO (evalPrim .snd (pairWord (true :: List.replicate j true)
                  (pairWord x tabW))) = pairWord x tabW := by
                dsimp only [stepO, rackoffOuterStep]; rw [hsnd, hfst, hsnd, hqf]; rfl
              rw [hs, ihj]
          have hs0 : stepO (evalPrim .snd (pairWord (true :: List.replicate k true)
              (pairWord x tabW))) = pairWord x tabW := by
            dsimp only [stepO, rackoffOuterStep]; rw [hsnd, hfst, hsnd, hqf]; rfl
          rw [hs0, hstuck k, hsnd] at hfinT
          exact absurd hfinT hq
    have hcontra := hLoopProg (polyBound C_iter D_iter x.length) [] (by rw [decodeTable_nil_eq]; simp) hsepT
    have hrem0 : rem [] ≤ U.length := List.length_filter_le _ _
    omega

/-- Corollary: `NP^{hs92Oracle} ∩ coNP^{hs92Oracle} = P^{hs92Oracle}`. -/
theorem hs92_np_inter_conp_eq_p (L : Word → Bool)
    (h1 : InNP hs92Oracle L) (h2 : InCoNP hs92Oracle L) : InP hs92Oracle L :=
  noInsep_implies_np_inter_conp_eq_p hs92_no_pInseparable_disjoint_np_pairs h1 h2

/-- Corollary: `UP^{hs92Oracle} = P^{hs92Oracle}`. -/
theorem hs92_up_eq_p (L : Word → Bool) (h : InUP hs92Oracle L) : InP hs92Oracle L :=
  noInsep_implies_up_eq_p hs92_no_pInseparable_disjoint_np_pairs h

/-- **Homer–Selman Theorem 3 (`Σ_2^P`-Isomorphism):**
All `Σ_2^{P, hs92Oracle}`-complete languages are `p`-isomorphic relative to `hs92Oracle`. -/
theorem hs92_all_sigma2_complete_pIsomorphic {L₁ L₂ : Word → Bool}
    (h1 : IsSigma2Complete hs92Oracle L₁) (h2 : IsSigma2Complete hs92Oracle L₂) :
    PIsomorphic hs92Oracle L₁ L₂ :=
  exp_in_sigma2_and_noInsep_implies_sigma2_complete_pIsomorphic
    (fun L hL => (hs92_EXP_eq_Sigma2 L).mp hL)
    hs92_no_pInseparable_disjoint_np_pairs h1 h2

/-- **Homer–Selman Theorem 4 (`NP`-Complete Disjoint Union Closure):**
Under `hs92Oracle`, the union `A₁ ∪ A₂` of any disjoint `NP^{hs92Oracle}` languages with `A₁`
`NP^{hs92Oracle}`-complete is `NP^{hs92Oracle}`-complete. -/
theorem hs92_npComplete_closed_disjoint_union {A₁ A₂ : Word → Bool}
    (hDisj : DisjointNPPair hs92Oracle A₁ A₂) (hComp : IsNPComplete hs92Oracle A₁) :
    IsNPComplete hs92Oracle (fun x => A₁ x || A₂ x) :=
  noInsep_implies_npComplete_disjoint_union_closed
    ⟨diagLang hs92Oracle, hs92_P_ne_NP⟩
    hs92_no_pInseparable_disjoint_np_pairs hDisj hComp

/-- **Unified Homer–Selman (1992) Main Theorem:**
There exists a single concrete oracle `O = hs92Oracle` relative to which simultaneously:
1. `P^O ≠ NP^O` (witnessed by `diagLang O ∈ NP^O \ P^O`),
2. `EXP^O = Σ_2^{P,O}`,
3. every disjoint pair of `NP^O` languages is `P^O`-separable (hence `UP^O = P^O` and `NP^O ∩ coNP^O = P^O`),
4. all `Σ_2^{P,O}`-complete languages are `p`-isomorphic, and
5. the `NP^O`-complete languages are closed under disjoint union with any disjoint `NP^O` set. -/
theorem hs92_unified_oracle_theorem :
    ∃ O : Oracle,
      (∃ L, InNP O L ∧ ¬ InP O L) ∧
      (∀ L, InEXP O L ↔ InSigma2 O L) ∧
      NoPInseparableDisjointNPPairs O ∧
      (∀ L, InUP O L → InP O L) ∧
      (∀ L₁ L₂, IsSigma2Complete O L₁ → IsSigma2Complete O L₂ → PIsomorphic O L₁ L₂) ∧
      (∀ A₁ A₂, DisjointNPPair O A₁ A₂ → IsNPComplete O A₁ →
        IsNPComplete O (fun x => A₁ x || A₂ x)) :=
  ⟨hs92Oracle,
   ⟨diagLang hs92Oracle, hs92_P_ne_NP⟩,
   hs92_EXP_eq_Sigma2,
   hs92_no_pInseparable_disjoint_np_pairs,
   hs92_up_eq_p,
   fun _ _ h1 h2 => hs92_all_sigma2_complete_pIsomorphic h1 h2,
   fun _ _ hD hC => hs92_npComplete_closed_disjoint_union hD hC⟩

end PNP.HS92
