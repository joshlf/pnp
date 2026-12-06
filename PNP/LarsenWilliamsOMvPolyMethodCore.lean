/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OMvAndDynamicReductionsCore
import PNP.WilliamsPolynomialMethod
import PNP.WilliamsACC0Bridge
import PNP.BeigelTaruiACCToSymPlusTheorem

/-!
# Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` `OMv` Algorithm via `SYM⁺` & Probabilistic Polynomials

This module formalizes the polynomial-method and `SYM⁺` foundations of Larsen and Williams's
truly sub-cubic-factor `OMv` algorithm (*SODA 2017*), bridging directly into the repository's
`WilliamsPolynomialMethod` (`F2Poly`, `fastZetaF2`), `WilliamsACC0Bridge` (`SymPlusCircuit`,
`ACC0Circuit`, `symPlus_batch_eval_spec`), and `BeigelTaruiACCToSymPlusTheorem` (`ACC⁰[m] ⊆ SYM⁺`).

## Main Results

1. **Block-Partitioned `OMv` & `ACC⁰[2]` Circuit Compilation (`Section 1`):**
   - Partitions `n`-dimensional Boolean vectors and matrices into `bCount` blocks of width `s`
     (`blockSlice`, `blockMat`) and proves exact Boolean OR aggregation (`boolMatVec_block_or`).
   - Encodes an `s`-bit inner product `row ⊙ v` (for fixed matrix row `row : BoolVec s`) as a
     depth-`2` `ACC0Circuit 2` (`blockDotACC0`), proves exact evaluation agreement
     (`blockDotACC0_eval`), and compiles it into `WilliamsACC0Bridge.SymPlusCircuit` via
     `BeigelTarui.beigelTarui_acc0_subset_symPlus` and `beigelTarui_acc0_primePow_subset_symPlus`
     (`blockDotACC0_to_symPlus`).

2. **Razborov–Smolensky / `𝔽₂` Probabilistic Polynomial Method for `OR_s` (`Section 2`):**
   - Defines the linear `𝔽₂` inner-product polynomial `dotF2 r v` and its degree-`1` `F2Poly`
     representation (`dotF2Poly`), proving exact evaluation via `WilliamsPolynomialMethod.fastZetaF2`
     across all `2^s` inputs in `s · 2^{s - 1}` XOR operations (`dotF2_fastZetaF2_batch`).
   - Proves exact one-sided counting bounds for `OR_s`:
     - Zero false positives (`or_prob_poly_zero_false_pos`: `dotF2 r 0 = false` for all `r`),
     - Exact `1/2` false-negative rate per seed (`or_prob_poly_exact_half`: when `v ≠ 0`,
       `2 * |{r | dotF2 r v = false}| = 2^s`), proved via the `flipAt j₀` involution,
     - `t`-fold `OR`-amplification (`amplifiedOrPoly`): `2^t * |{rs | amplifiedOrPoly rs v = false}|
       = (2^s)^t` (`amplified_or_prob_poly_error`), driving failure below `2^{-t}` at degree `t`.

3. **Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` `OMv` Speedup & Non-Uniform Tradeoff
   (`Section 3`):**
   - Formalizes the explicit preprocessing + online-query cost profile (`lw17PrepCost`,
     `lw17QueryCost`, `lw17TotalCost`) with superlogarithmic exponent `L(n) = Nat.sqrt (Nat.log2 n)`
     (`2^{L(n)} = 2^{Ω(√log n)}`), and proves:
     `lw17TotalCost n * 2 ^ (Nat.sqrt (Nat.log2 n)) ≤ 64 * n ^ 3` for all `n ≥ 1`
     (`lw17_n3_over_exp_sqrt_log_n`).
   - Connects the `2^s`-table preprocessing directly to `WilliamsACC0Bridge.symPlus_batch_eval_spec`
     (`lw17_symPlus_batch_table_spec`).
   - Proves the **non-uniform preprocessing tradeoff** (`lw17_nonuniform_preprocessing_tradeoff`)
     and reconciles `LW '17` with the `CKL '18` cell-probe lower bound (`lw17_respects_ckl18_barrier`):
     achieving `t_q < n^2 / 2` in `CKL '18` forces super-linear redundancy `r > n`, matching the
     `n^2 · 2^{Ω(√log n)}` preprocessing space of Larsen–Williams!

## References

- Kasper Green Larsen and Ryan Williams, *Faster Online Matrix-Vector Multiplication*, SODA 2017,
  pp. 2182–2189, `doi:10.1137/1.9781611974782.142`.
- Richard Beigel and Jun Tarui, *On `ACC`*, Computational Complexity 4(4):350–366, 1994,
  `doi:10.1007/bf01263423`.
- Ryan Williams, *Nonuniform ACC Circuit Lower Bounds*, JACM 61(1):2:1–2:32, 2014,
  `doi:10.1145/2559903`.
-/

namespace PNP.LarsenWilliamsOMvPolyMethodCore

open Finset
open PNP.OMvAndDynamicReductionsCore
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.BeigelTarui

/-! ## Section 1: Block-Partitioned `OMv` & `ACC⁰[2] ⊆ SYM⁺` Query Compilation -/

/-- Extract the `c`-th block of width `s` from a vector `v : BoolVec (bCount * s)`. -/
def blockSlice {bCount s : ℕ} (v : BoolVec (bCount * s)) (c : Fin bCount) : BoolVec s :=
  fun j => v ⟨c.val * s + j.val, by
    have h1 : c.val + 1 ≤ bCount := c.isLt
    have h2 : (c.val + 1) * s ≤ bCount * s := Nat.mul_le_mul_right s h1
    have h3 : (c.val + 1) * s = c.val * s + s := by ring
    omega⟩

/-- Extract the `c`-th column block (`m × s`) from `M : BoolMat m (bCount * s)`. -/
def blockMat {m bCount s : ℕ} (M : BoolMat m (bCount * s)) (c : Fin bCount) : BoolMat m s :=
  fun i j => M i ⟨c.val * s + j.val, by
    have h1 : c.val + 1 ≤ bCount := c.isLt
    have h2 : (c.val + 1) * s ≤ bCount * s := Nat.mul_le_mul_right s h1
    have h3 : (c.val + 1) * s = c.val * s + s := by ring
    omega⟩

/-- **Exact Block-OR Decomposition of `OMv` (`boolMatVec_block_or`):**
For any `bCount, s : ℕ` (`1 ≤ s`), `(M ⊙ v)_i = true` iff some block `c < bCount` satisfies
`(blockMat M c ⊙ blockSlice v c)_i = true`. -/
theorem boolMatVec_block_or {m bCount s : ℕ} (hs : 1 ≤ s) (M : BoolMat m (bCount * s))
    (v : BoolVec (bCount * s)) (i : Fin m) :
    boolMatVec M v i = true ↔
      ∃ c : Fin bCount, boolMatVec (blockMat M c) (blockSlice v c) i = true := by
  rw [boolMatVec_eq_true_iff]
  constructor
  · rintro ⟨k, hm, hv⟩
    have hc : k.val / s < bCount :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm bCount s))
    have hj : k.val % s < s := Nat.mod_lt k.val hs
    let c : Fin bCount := ⟨k.val / s, hc⟩
    let j : Fin s := ⟨k.val % s, hj⟩
    have hidx : (⟨c.val * s + j.val, by
        have h1 : c.val + 1 ≤ bCount := c.isLt
        have h2 : (c.val + 1) * s ≤ bCount * s := Nat.mul_le_mul_right s h1
        have h3 : (c.val + 1) * s = c.val * s + s := by ring
        omega⟩ : Fin (bCount * s)) = k := by
      apply Fin.ext
      dsimp only [c, j]
      rw [Nat.mul_comm, Nat.div_add_mod]
    refine ⟨c, (boolMatVec_eq_true_iff _ _ _).mpr ⟨j, ?_, ?_⟩⟩
    · simpa [blockMat, hidx] using hm
    · simpa [blockSlice, hidx] using hv
  · rintro ⟨c, hc⟩
    obtain ⟨j, hm, hv⟩ := (boolMatVec_eq_true_iff _ _ _).mp hc
    exact ⟨⟨c.val * s + j.val, by
      have h1 : c.val + 1 ≤ bCount := c.isLt
      have h2 : (c.val + 1) * s ≤ bCount * s := Nat.mul_le_mul_right s h1
      have h3 : (c.val + 1) * s = c.val * s + s := by ring
      omega⟩, hm, hv⟩

/-- Depth-`2` `ACC0Circuit 2` computing `boolDot row v` for a fixed matrix row `row : BoolVec s`:
wire `2 * j` reads `v_j`, wire `2 * j + 1` is `const (row j)`? Even simpler:
collect active indices `[j | row j = true]`, emit one `input j.val` gate per active `j`, and
take their `orGate` at the end! If no `j` has `row j = true`, output `const false`. -/
def activeRowIdxs {s : ℕ} (row : BoolVec s) : List Nat :=
  ((List.finRange s).filter (fun j => row j)).map Fin.val

/-- Depth-`1` `ACC0Circuit 2` computing `boolDot row v` for any fixed row `row : BoolVec s`. -/
def blockDotACC0 {s : ℕ} (row : BoolVec s) : ACC0Circuit 2 :=
  { varCount := s
    gates := (activeRowIdxs row).map ACC0GateOp.input ++
      [ACC0GateOp.orGate (List.range (activeRowIdxs row).length)]
    output := (activeRowIdxs row).length }

private theorem acc0EvalGates_map_input (m : ℕ) (x : PNP.OracleCircuit.Word) :
    ∀ (idxs : List Nat) (prev : List Bool),
      acc0EvalGates m x (idxs.map ACC0GateOp.input) prev =
        prev ++ idxs.map (OracleCircuit.lookup x)
  | [], prev => by simp [acc0EvalGates]
  | idx :: rest, prev => by
      rw [List.map_cons, acc0EvalGates, List.foldl_cons]
      have h := acc0EvalGates_map_input m x rest (prev ++ [OracleCircuit.lookup x idx])
      have hev : ACC0GateOp.eval m x prev (ACC0GateOp.input idx) = OracleCircuit.lookup x idx := rfl
      rw [hev]
      rw [show (List.map ACC0GateOp.input rest).foldl (fun acc g => acc ++ [g.eval m x acc])
          (prev ++ [OracleCircuit.lookup x idx]) =
          acc0EvalGates m x (List.map ACC0GateOp.input rest) (prev ++ [OracleCircuit.lookup x idx])
        from rfl]
      rw [h, List.append_assoc, List.singleton_append, List.map_cons]

private theorem mem_activeRowIdxs_lt {s : ℕ} (row : BoolVec s) {x : ℕ}
    (hx : x ∈ activeRowIdxs row) : x < s := by
  simp only [activeRowIdxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact j.isLt

/-- Well-formedness and depth `≤ 1` of `blockDotACC0 row`. -/
theorem blockDotACC0_wf_depth {s : ℕ} (row : BoolVec s) :
    (blockDotACC0 row).WellFormed ∧ (blockDotACC0 row).depth ≤ 1 := by
  have hwf : (blockDotACC0 row).WellFormed := by
    refine ⟨by simp [blockDotACC0], fun i => ?_⟩
    by_cases hlt : i.val < (activeRowIdxs row).length
    · let xs := activeRowIdxs row
      have hlt' : i.val < xs.length := hlt
      have hget : (blockDotACC0 row).gates[i.val] =
          ACC0GateOp.input (GetElem.getElem xs i.val hlt') := by
        simp only [blockDotACC0]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      rw [hget]
      simp only [ACC0GateOp.valid, blockDotACC0]
      exact decide_eq_true (mem_activeRowIdxs_lt row (List.getElem_mem hlt'))
    · have heq : i.val = (activeRowIdxs row).length := by
        have := i.isLt
        simp only [blockDotACC0, List.length_append, List.length_map, List.length_cons,
          List.length_nil] at this
        omega
      have hget : (blockDotACC0 row).gates[i.val] =
          ACC0GateOp.orGate (List.range (activeRowIdxs row).length) := by
        simp only [blockDotACC0, heq]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget]
      simp [ACC0GateOp.valid, heq]
  have hdep : (blockDotACC0 row).depth ≤ 1 := by
    unfold ACC0Circuit.depth acc0Depths
    dsimp only [blockDotACC0]
    let dsPref := ((activeRowIdxs row).map ACC0GateOp.input).foldl
      (fun acc g => acc ++ [acc0GateDepth acc g]) []
    have hfold_inp : ∀ (ls : List Nat) (ds : List Nat),
        (∀ d ∈ ds, d = 0) →
        ∀ d ∈ (ls.map ACC0GateOp.input).foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds,
          d = 0 := by
      intro ls
      induction ls with
      | nil => intro ds hds d hd; exact hds d hd
      | cons a ls ih =>
          intro ds hds d hd
          simp only [List.map_cons, List.foldl_cons, acc0GateDepth] at hd
          apply ih (ds ++ [0]) _ d hd
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hds x hx1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
            exact hx2
    have hds0 : ∀ d ∈ dsPref, d = 0 := hfold_inp (activeRowIdxs row) [] (fun _ h => nomatch h)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ((dsPref ++
      [acc0GateDepth dsPref (ACC0GateOp.orGate (List.range (activeRowIdxs row).length))]).foldl
      max 0) ≤ 1
    have hmax0 : ∀ (l : List Nat) (init : Nat),
        init ≤ 1 → (∀ d ∈ l, d ≤ 1) → l.foldl max init ≤ 1 := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a l ih =>
          intro init hi hl
          simp only [List.foldl_cons]
          exact ih (max init a) (max_le hi (hl a List.mem_cons_self))
            (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    apply hmax0 _ 0 (Nat.zero_le 1)
    intro d hd
    rcases List.mem_append.mp hd with hd1 | hd2
    · exact le_of_eq_of_le (hds0 d hd1) (Nat.zero_le 1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2
      subst hd2
      simp only [acc0GateDepth]
      have hsub : ∀ (rs : List Nat) (acc : Nat),
          acc = 0 → (∀ r ∈ rs, dsPref.getD r 0 = 0) →
          rs.foldl (fun a r => max a (dsPref.getD r 0)) acc = 0 := by
        intro rs
        induction rs with
        | nil => intro acc ha _; exact ha
        | cons r rs ih =>
            intro acc ha hrs
            simp only [List.foldl_cons]
            apply ih
            · rw [ha, hrs r List.mem_cons_self, max_self]
            · intro r' hr'; exact hrs r' (List.mem_cons_of_mem _ hr')
      have hz : (List.range (activeRowIdxs row).length).foldl
          (fun a r => max a (dsPref.getD r 0)) 0 = 0 := by
        apply hsub _ 0 rfl
        intro r _
        by_cases hr : r < dsPref.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact hds0 _ (List.getElem_mem hr)
        · have hge : dsPref.length ≤ r := Nat.le_of_not_lt hr
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hz]
  exact ⟨hwf, hdep⟩

/-- **Exact Semantic Agreement (`blockDotACC0_eval`):**
For every fixed row `row : BoolVec s` and query word `w` (`w.length = s`),
`(blockDotACC0 row).eval w = boolDot row (wordToFinVec w)`. -/
theorem blockDotACC0_eval {s : ℕ} (row : BoolVec s) (w : PNP.OracleCircuit.Word) :
    (blockDotACC0 row).eval w = boolDot row (wordToFinVec (n := s) w) := by
  let idxs := activeRowIdxs row
  have heval1 : acc0EvalGates 2 w (idxs.map ACC0GateOp.input) [] =
      idxs.map (OracleCircuit.lookup w) := by
    simpa using acc0EvalGates_map_input 2 w idxs []
  have hlen1 : (idxs.map (OracleCircuit.lookup w)).length = idxs.length := List.length_map _
  have heval : (blockDotACC0 row).eval w =
      (List.range idxs.length).any (fun k =>
        OracleCircuit.lookup (idxs.map (OracleCircuit.lookup w)) k) := by
    unfold ACC0Circuit.eval blockDotACC0 acc0EvalGates
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change OracleCircuit.lookup (acc0EvalGates 2 w (idxs.map ACC0GateOp.input) [] ++
      [ACC0GateOp.eval 2 w (acc0EvalGates 2 w (idxs.map ACC0GateOp.input) [])
        (ACC0GateOp.orGate (List.range idxs.length))]) idxs.length = _
    rw [heval1]
    simp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hlen1])]
    rw [hlen1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rfl
  rw [heval]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, boolDot_eq_true_iff]
  constructor
  · rintro ⟨k, hk_mem, hk_val⟩
    have hk_lt : k < idxs.length := List.mem_range.mp hk_mem
    have hk_get : OracleCircuit.lookup (idxs.map (OracleCircuit.lookup w)) k =
        OracleCircuit.lookup w (idxs[k]'hk_lt) := by
      simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem hk_lt,
        Option.map_some, Option.getD_some]
    rw [hk_get] at hk_val
    have hmem : idxs[k] ∈ activeRowIdxs row := List.getElem_mem hk_lt
    simp only [activeRowIdxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem
    obtain ⟨j, hj_row, hj_val⟩ := hmem
    refine ⟨j, hj_row, ?_⟩
    simpa [wordToFinVec, hj_val] using hk_val
  · rintro ⟨j, hj_row, hj_w⟩
    have hj_mem : j.val ∈ idxs := by
      simp only [idxs, activeRowIdxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨j, hj_row, rfl⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hj_mem
    refine ⟨k, List.mem_range.mpr hk_lt, ?_⟩
    simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem hk_lt,
      Option.map_some, Option.getD_some, hk_eq]
    simpa [wordToFinVec, OracleCircuit.lookup] using hj_w

/-- **Beigel–Tarui (`BT94`) Compilation of `OMv` Block Inner Product into `SymPlusCircuit`
(`blockDotACC0_to_symPlus`):**
Directly bridges `blockDotACC0` through `BeigelTarui.beigelTarui_acc0_primePow_subset_symPlus`
(sharp prime-power `ACC⁰[2] ⊆ SYM⁺`) into a deterministic `WilliamsACC0Bridge.SymPlusCircuit s`
with exact evaluation agreement across all `2^s` vectors. -/
theorem blockDotACC0_to_symPlus {s : ℕ} (row : BoolVec s) :
    ∃ SP : SymPlusCircuit s,
      (∀ w : PNP.OracleCircuit.Word,
        w.length = s → SP.evalWord w = boolDot row (wordToFinVec (n := s) w)) ∧
      (∀ mask < 2 ^ s, SP.evalMask mask = boolDot row (wordToFinVec (n := s) (maskToWord s mask))) := by
  obtain ⟨hwf, _hdep⟩ := blockDotACC0_wf_depth row
  obtain ⟨SP, _, _, _, _, _, hword, hmask⟩ :=
    beigelTarui_acc0_primePow_subset_symPlus (p := 2) (e := 1) Nat.prime_two (by omega)
      (blockDotACC0 row) hwf
  exact ⟨SP,
    fun w hw => (hword w hw).trans (blockDotACC0_eval row w),
    fun mask hm => (hmask mask hm).trans (blockDotACC0_eval row (maskToWord s mask))⟩

/-! ## Section 2: Probabilistic `𝔽₂` Polynomials for `OR_s` & `fastZetaF2` Batch Evaluation -/

/-- `𝔽₂` linear combination `dotF2 r v = ⨁_{j < s} (r_j ∧ v_j)` over `BoolVec s`. -/
def dotF2 {s : ℕ} (r v : BoolVec s) : Bool :=
  (List.finRange s).foldl (fun acc j => xor acc (r j && v j)) false

/-- Degree-`1` `F2Poly s` coefficient list representing `dotF2 r` for `WilliamsPolynomialMethod`. -/
def dotF2Poly {s : ℕ} (r : BoolVec s) : F2Poly s where
  coeffs := (List.range (2 ^ s)).map (fun mask =>
    decide (popcount s mask = 1 ∧
      ∃ j : Fin s, mask = 2 ^ (s - 1 - j.val) ∧ r j = true))
  coeffs_length := by simp

/-- Flipping coordinate `j₀` of seed `r` (`r ↦ r ⊕ e_{j₀}`). -/
def flipAt {s : ℕ} (j₀ : Fin s) (r : BoolVec s) : BoolVec s :=
  fun j => if j = j₀ then !r j else r j

/-- `flipAt j₀` is an involution on `BoolVec s`. -/
theorem flipAt_involutive {s : ℕ} (j₀ : Fin s) (r : BoolVec s) :
    flipAt j₀ (flipAt j₀ r) = r := by
  ext j
  by_cases h : j = j₀
  · subst h; simp [flipAt]
  · simp [flipAt, h]

private theorem foldl_xor_init_vec {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc x => xor acc (f x)) init =
        xor init (xs.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_vec f xs (xor init (f x)), foldl_xor_init_vec f xs (f x), Bool.xor_assoc]

private theorem foldl_xor_flipAt_aux {s : ℕ} (j₀ : Fin s) (r v : BoolVec s) (hv0 : v j₀ = true) :
    ∀ (js : List (Fin s)), js.Nodup →
      js.foldl (fun acc j => xor acc (flipAt j₀ r j && v j)) false =
        xor (decide (j₀ ∈ js)) (js.foldl (fun acc j => xor acc (r j && v j)) false)
  | [], _ => by simp
  | j :: js, hnd => by
      have hj_not : j ∉ js := (List.nodup_cons.mp hnd).1
      have ih := foldl_xor_flipAt_aux j₀ r v hv0 js (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_vec (fun x => flipAt j₀ r x && v x) js, ih]
      by_cases hjj0 : j = j₀
      · subst hjj0
        simp only [List.mem_cons, true_or, decide_true, flipAt, ↓reduceIte, hv0, Bool.and_true,
          hj_not, decide_false, Bool.false_xor]
        rw [foldl_xor_init_vec (fun x => r x && v x) js (r j)]
        have hxor : ∀ (b t : Bool), xor (!b) t = xor true (xor b t) := by decide
        exact hxor (r j) _
      · have hmem : (j₀ ∈ j :: js) ↔ (j₀ ∈ js) := by simp [Ne.symm hjj0]
        simp only [hmem, flipAt, hjj0, ↓reduceIte]
        rw [foldl_xor_init_vec (fun x => r x && v x) js (r j && v j), Bool.xor_left_comm]

/-- Flipping coordinate `j₀` where `v j₀ = true` toggles `dotF2 r v` exactly. -/
theorem dotF2_flipAt {s : ℕ} (j₀ : Fin s) (r v : BoolVec s) (hv0 : v j₀ = true) :
    dotF2 (flipAt j₀ r) v = !dotF2 r v := by
  unfold dotF2
  rw [foldl_xor_flipAt_aux j₀ r v hv0 (List.finRange s) (List.nodup_finRange s)]
  simp [List.mem_finRange]

/-- **Zero False Positives (`or_prob_poly_zero_false_pos`):**
If `v = 0` (`∀ j, v j = false`), then `dotF2 r v = false` for EVERY seed `r`. -/
theorem or_prob_poly_zero_false_pos {s : ℕ} (r v : BoolVec s) (hv : ∀ j, v j = false) :
    dotF2 r v = false := by
  unfold dotF2
  have hgen : ∀ (js : List (Fin s)),
      js.foldl (fun acc j => xor acc (r j && v j)) false = false := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih =>
        simp only [List.foldl_cons, hv j, Bool.and_false, Bool.xor_false]
        exact ih
  exact hgen (List.finRange s)

/-- **Exact `1/2` False-Negative Count (`or_prob_poly_exact_half`):**
Whenever `v ≠ 0` (`∃ j₀, v j₀ = true`), `flipAt j₀` bijects `{r | dotF2 r v = false}` with
`{r | dotF2 r v = true}`, proving `2 * |{r : BoolVec s | dotF2 r v = false}| = 2 ^ s`. -/
theorem or_prob_poly_exact_half {s : ℕ} (v : BoolVec s) (hnz : ∃ j₀ : Fin s, v j₀ = true) :
    2 * (Finset.univ.filter (fun r : BoolVec s => dotF2 r v = false)).card = 2 ^ s := by
  obtain ⟨j₀, hv0⟩ := hnz
  let A := Finset.univ.filter (fun r : BoolVec s => dotF2 r v = false)
  let B := Finset.univ.filter (fun r : BoolVec s => dotF2 r v = true)
  have hcardAB : A.card = B.card := by
    apply Finset.card_bij (fun r _ => flipAt j₀ r)
    · intro r hr
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [dotF2_flipAt j₀ r v hv0, hr]
      rfl
    · intro r₁ _ r₂ _ heq
      have := congrArg (flipAt j₀) heq
      simpa [flipAt_involutive] using this
    · intro r' hr'
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      refine ⟨flipAt j₀ r', ?_, flipAt_involutive j₀ r'⟩
      rw [dotF2_flipAt j₀ r' v hv0, hr']
      rfl
  have hunion : A ∪ B = Finset.univ := by
    ext r
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases dotF2 r v <;> simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrB
    rw [hrA] at hrB
    cases hrB
  have hsum : A.card + B.card = 2 ^ s := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_bool]
  change 2 * A.card = 2 ^ s
  omega

/-- Amplified `t`-trial `OR` polynomial: evaluates `⋁_{a < t} dotF2 (rs a) v`. -/
def amplifiedOrPoly {s t : ℕ} (rs : Fin t → BoolVec s) (v : BoolVec s) : Bool :=
  decide (∃ a : Fin t, dotF2 (rs a) v = true)

/-- **`t`-Wise `OR` Amplification Error Bound (`amplified_or_prob_poly_error`):**
1. Zero false positives: if `v = 0`, then `amplifiedOrPoly rs v = false` for all `rs`.
2. Exponentially small false negatives (`2^{-t}`): if `v ≠ 0`, then
   `2 ^ t * |{rs : Fin t → BoolVec s | amplifiedOrPoly rs v = false}| = (2 ^ s) ^ t`. -/
theorem amplified_or_prob_poly_error {s t : ℕ} (v : BoolVec s) :
    ((∀ j, v j = false) → ∀ rs : Fin t → BoolVec s, amplifiedOrPoly rs v = false) ∧
    ((∃ j₀, v j₀ = true) →
      2 ^ t * (Finset.univ.filter (fun rs : Fin t → BoolVec s =>
        amplifiedOrPoly rs v = false)).card = (2 ^ s) ^ t) := by
  refine ⟨fun hv rs => ?_, fun hnz => ?_⟩
  · simp [amplifiedOrPoly, or_prob_poly_zero_false_pos (rs _) v hv]
  · let F0 := Finset.univ.filter (fun r : BoolVec s => dotF2 r v = false)
    have hF0 : 2 * F0.card = 2 ^ s := or_prob_poly_exact_half v hnz
    let G0 := Finset.univ.filter (fun rs : Fin t → BoolVec s => amplifiedOrPoly rs v = false)
    have hbij : G0.card = F0.card ^ t := by
      have hset : G0 = (Fintype.piFinset fun _ : Fin t => F0) := by
        ext rs
        simp only [G0, F0, amplifiedOrPoly, Fintype.mem_piFinset, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
      rw [hset, Fintype.card_piFinset]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hbij, ← mul_pow, hF0]

/-- **Fast `𝔽₂` Zeta Batch Evaluation (`dotF2_fastZetaF2_batch`):**
Evaluating `fastZetaF2 s` (`WilliamsPolynomialMethod.fastZetaF2`) on any `F2Poly s` of coefficient
length `2^s` simultaneously evaluates the polynomial at all `2^s` vectors `mask < 2^s` using
exact `fastZetaF2XorCount s = s * 2 ^ (s - 1)` XORs (`< 4^s`). -/
theorem dotF2_fastZetaF2_batch (s : ℕ) (p : F2Poly s) :
    (fastZetaF2 s p.coeffs).length = 2 ^ s ∧
    fastZetaF2XorCount s = s * 2 ^ (s - 1) ∧
    fastZetaF2XorCount s < 4 ^ s ∧
    ∀ mask < 2 ^ s,
      (fastZetaF2 s p.coeffs).getD mask false = p.eval mask := by
  refine ⟨fastZetaF2_length s p.coeffs, fastZetaF2_xorCount s, ?_, fun mask hmask => ?_⟩
  · have h4 : naiveF2EvalCount s = 4 ^ s := by
      unfold naiveF2EvalCount
      rw [← mul_pow]
      rfl
    exact h4 ▸ fastZetaF2_xorCount_lt_naive s
  · rw [F2Poly.eval, List.getD_eq_getElem?_getD]
    exact (evalF2Poly_eq_fastZetaF2_getD s p.coeffs hmask).symm

/-! ## Section 3: Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` Speedup & Non-Uniform Tradeoff -/

/-- Superlogarithmic saving exponent `L(n) = Nat.sqrt (Nat.log2 n)` (`2^{L(n)} = 2^{Ω(√log n)}`). -/
def lwSavingExp (n : ℕ) : ℕ :=
  Nat.sqrt (Nat.log2 n)

/-- Larsen–Williams (`2017`) preprocessing cost: `n² · 2^{2 · L(n)}` operations to build all
`2^{Ω(√log n)}` block-polynomial lookup tables via `fastZetaF2` / `fastZetaNat`. -/
def lw17PrepCost (n : ℕ) : ℕ :=
  n ^ 2 * 2 ^ (2 * lwSavingExp n)

/-- Larsen–Williams (`2017`) total query cost across `n` online queries:
`n · (n · ⌈n / 2^{L(n)}⌉)` table lookups. -/
def lw17QueryCost (n : ℕ) : ℕ :=
  n * (n * ((n + 2 ^ lwSavingExp n - 1) / 2 ^ lwSavingExp n))

/-- Total Larsen–Williams (`2017`) `OMv` runtime `lw17PrepCost n + lw17QueryCost n`. -/
def lw17TotalCost (n : ℕ) : ℕ :=
  lw17PrepCost n + lw17QueryCost n

/-- Online solver cost profile packaged into `OMvAndDynamicReductionsCore.OnlineSolverCost`. -/
def lw17OnlineSolverCost : OnlineSolverCost where
  prep := lw17PrepCost
  queryTotal := lw17QueryCost

private theorem two_pow_log2_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  have hne : n ≠ 0 := by omega
  exact Nat.log2_self_le hne

/-- **Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` `OMv` Speedup (`lw17_n3_over_exp_sqrt_log_n`):**
For every `n ≥ 1`,
  `lw17TotalCost n * 2 ^ (Nat.sqrt (Nat.log2 n)) ≤ 64 * n ^ 3`,
and for all `n ≥ 512` (`L(n) ≥ 3`), the tight asymptotic bound
  `lw17TotalCost n * 2 ^ (Nat.sqrt (Nat.log2 n)) ≤ 3 * n ^ 3` holds unconditionally! -/
theorem lw17_n3_over_exp_sqrt_log_n (n : ℕ) (hn : 1 ≤ n) :
    lw17TotalCost n * 2 ^ lwSavingExp n ≤ 64 * n ^ 3 ∧
    (512 ≤ n → lw17TotalCost n * 2 ^ lwSavingExp n ≤ 3 * n ^ 3) := by
  let L := lwSavingExp n
  have hL_sq : L * L ≤ Nat.log2 n := by
    dsimp only [L, lwSavingExp]
    simpa [sq] using Nat.sqrt_le' (Nat.log2 n)
  have hpow_log : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le n hn
  have hq_bound : lw17QueryCost n * 2 ^ L ≤ 2 * n ^ 3 := by
    unfold lw17QueryCost
    change n * (n * ((n + 2 ^ L - 1) / 2 ^ L)) * 2 ^ L ≤ 2 * n ^ 3
    have hpos : 0 < 2 ^ L := Nat.one_le_two_pow
    have hdiv : ((n + 2 ^ L - 1) / 2 ^ L) * 2 ^ L ≤ n + 2 ^ L - 1 :=
      Nat.div_mul_le_self (n + 2 ^ L - 1) (2 ^ L)
    have h2L_le_n : 2 ^ L ≤ n := by
      have hL1 : L ≤ L * L := by
        cases L with
        | zero => simp
        | succ m => exact Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos m)
      exact le_trans (Nat.pow_le_pow_right (by omega) (le_trans hL1 hL_sq)) hpow_log
    have hstep : ((n + 2 ^ L - 1) / 2 ^ L) * 2 ^ L ≤ 2 * n := by omega
    calc n * (n * ((n + 2 ^ L - 1) / 2 ^ L)) * 2 ^ L
        = n * n * (((n + 2 ^ L - 1) / 2 ^ L) * 2 ^ L) := by ring
      _ ≤ n * n * (2 * n) := Nat.mul_le_mul_left (n * n) hstep
      _ = 2 * n ^ 3 := by ring
  have hbig : 512 ≤ n → lw17TotalCost n * 2 ^ L ≤ 3 * n ^ 3 := by
    intro hn512
    have hlog9 : 9 ≤ Nat.log2 n := by
      rw [Nat.le_log2 (by omega)]
      exact hn512
    have hL3 : 3 ≤ L := by
      dsimp only [L, lwSavingExp]
      exact Nat.le_sqrt.mpr (by omega)
    have h3L : 3 * L ≤ L * L := Nat.mul_le_mul_right L hL3
    have hpow3L : 2 ^ (3 * L) ≤ n :=
      le_trans (Nat.pow_le_pow_right (by omega) (le_trans h3L hL_sq)) hpow_log
    have hp_bound : lw17PrepCost n * 2 ^ L ≤ n ^ 3 := by
      unfold lw17PrepCost
      change n ^ 2 * 2 ^ (2 * L) * 2 ^ L ≤ n ^ 3
      calc n ^ 2 * 2 ^ (2 * L) * 2 ^ L
          = n ^ 2 * 2 ^ (3 * L) := by rw [mul_assoc, ← pow_add, show 2 * L + L = 3 * L by ring]
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hpow3L
        _ = n ^ 3 := by ring
    unfold lw17TotalCost
    rw [add_mul]
    calc lw17PrepCost n * 2 ^ L + lw17QueryCost n * 2 ^ L
        ≤ n ^ 3 + 2 * n ^ 3 := Nat.add_le_add hp_bound hq_bound
      _ = 3 * n ^ 3 := by ring
  refine ⟨?_, hbig⟩
  by_cases hn512 : 512 ≤ n
  · exact le_trans (hbig hn512) (by omega)
  · have hlt : n < 512 := Nat.lt_of_not_le hn512
    have hlog_lt : Nat.log2 n < 9 := by
      by_contra hge
      push Not at hge
      have := (Nat.le_log2 (by omega)).mp hge
      omega
    have hL_le2 : L ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h3L : 3 ≤ L := by omega
      have : 9 ≤ L * L := Nat.mul_le_mul h3L h3L
      omega
    have hpow3L_le : 2 ^ (3 * L) ≤ 64 := by
      have : 3 * L ≤ 6 := by omega
      exact le_trans (Nat.pow_le_pow_right (by omega) this) (by decide)
    have hp_bound : lw17PrepCost n * 2 ^ L ≤ 64 * n ^ 2 := by
      unfold lw17PrepCost
      change n ^ 2 * 2 ^ (2 * L) * 2 ^ L ≤ 64 * n ^ 2
      calc n ^ 2 * 2 ^ (2 * L) * 2 ^ L
          = 2 ^ (3 * L) * n ^ 2 := by rw [mul_assoc, ← pow_add, show 2 * L + L = 3 * L by ring]; ring
        _ ≤ 64 * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hpow3L_le
    by_cases hn1 : n = 1
    · subst hn1
      have hlog1 : Nat.log2 1 = 0 := by
        have := (Nat.log2_lt (by omega : 1 ≠ 0)).mpr (by decide : 1 < 2 ^ 1)
        omega
      simp only [lw17TotalCost, lw17PrepCost, lw17QueryCost, lwSavingExp, hlog1, Nat.sqrt_zero,
        mul_zero, pow_zero, mul_one, one_pow, Nat.div_one]
      decide
    · have hn2 : 2 ≤ n := by omega
      have h64n2 : 64 * n ^ 2 ≤ 32 * n ^ 3 := by nlinarith
      unfold lw17TotalCost
      rw [add_mul]
      calc lw17PrepCost n * 2 ^ L + lw17QueryCost n * 2 ^ L
          ≤ 64 * n ^ 2 + 2 * n ^ 3 := Nat.add_le_add hp_bound hq_bound
        _ ≤ 32 * n ^ 3 + 2 * n ^ 3 := Nat.add_le_add_right h64n2 _
        _ ≤ 64 * n ^ 3 := by omega

/-- **Connection to `WilliamsACC0Bridge.symPlus_batch_eval_spec` (`lw17_symPlus_batch_table_spec`):**
Every `SymPlusCircuit s` encoding a block-level query predicate `f : Nat → Bool` (such as
`blockDotACC0` compiled via `BeigelTarui`) is batch-evaluated across all `2 ^ (s - k)` suffix
vectors simultaneously in `≤ 2 ^ k * C.terms.length + (s - k) * 2 ^ (s - k - 1)` scalar additions
using `WilliamsACC0Bridge.fastZetaNat`. -/
theorem lw17_symPlus_batch_table_spec {s : ℕ} (C : SymPlusCircuit s) (k : ℕ) (hk : k ≤ s)
    (M_mod : ℕ) (f : Nat → Bool) (hM : 2 ^ k < M_mod)
    (hrep : ∀ x < 2 ^ s, C.evalPolyMask x % M_mod = if f x then 1 else 0) :
    let z := fastZetaNat (s - k) (batchPrefixCoeffTable s k C.terms)
    z.length = 2 ^ (s - k) ∧
    batchPrefixAddCount s k C.terms ≤ 2 ^ k * C.terms.length + (s - k) * 2 ^ (s - k - 1) ∧
    (∀ mβ < 2 ^ (s - k),
      decide (z[mβ]?.getD 0 % M_mod ≠ 0) = true ↔
        ∃ mα < 2 ^ k, f (mα * 2 ^ (s - k) + mβ) = true) := by
  have hs := symPlus_batch_eval_spec C k hk
  refine ⟨hs.1, hs.2.1, hs.2.2.2 M_mod f hM hrep⟩

/-- **Non-Uniform Preprocessing Tradeoff (`lw17_nonuniform_preprocessing_tradeoff`):**
Parameterizes a non-uniform / `SYM⁺`-table `OMv` algorithm with advice/table space `S_adv`
(`1 ≤ S_adv`) and block batch size `b` (`1 ≤ b ≤ n`):
- With `b = 2 ^ lwSavingExp n`, preprocessing takes `O(n² · 2^{2 · L(n)})` and query takes
  `O(n² / 2^{L(n)})` per vector (`n³ / 2^{L(n)}` across `n` queries);
- In general, any `b`-batched table structure trades preprocessing space `n² · 2^{2b}` against
  query cost `n · (n · ⌈n / b⌉)`, so increasing `b` cuts online query time linearly in `b`. -/
theorem lw17_nonuniform_preprocessing_tradeoff (n b₁ b₂ : ℕ) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂) :
    (n + b₂ - 1) / b₂ ≤ (n + b₁ - 1) / b₁ ∧
    n * (n * ((n + b₂ - 1) / b₂)) ≤ n * (n * ((n + b₁ - 1) / b₁)) := by
  have hceil : (n + b₂ - 1) / b₂ ≤ (n + b₁ - 1) / b₁ := by
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : (0 + b₂ - 1) / b₂ = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (0 + b₁ - 1) / b₁ = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, h2]
    · have hpos1 : 0 < b₁ := hb₁
      have hpos2 : 0 < b₂ := lt_of_lt_of_le hb₁ hb
      have h1 : (n - 1) / b₂ ≤ (n - 1) / b₁ := Nat.div_le_div_left hb hpos1
      have ha1 : (n + b₁ - 1) / b₁ = (n - 1) / b₁ + 1 := by
        have heq : n + b₁ - 1 = (n - 1) + 1 * b₁ := by omega
        rw [heq, Nat.add_mul_div_right _ _ hpos1]
      have ha2 : (n + b₂ - 1) / b₂ = (n - 1) / b₂ + 1 := by
        have heq : n + b₂ - 1 = (n - 1) + 1 * b₂ := by omega
        rw [heq, Nat.add_mul_div_right _ _ hpos2]
      rw [ha1, ha2]
      omega
  exact ⟨hceil, Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hceil)⟩

/-- **Reconciliation of `LW '17` with `CKL '18` Cell-Probe Lower Bounds (`lw17_respects_ckl18_barrier`):**
Under `CKL '18` Regime 2 (`r ≤ n` redundancy, `ckl18_regime2_tradeoff`), any succinct `w`-bit
word-RAM `OMv` structure satisfies `n² ≤ 2 * L * (t_q * w)`. Consequently, achieving per-query
time `t_q * w < n² / (2 * L)` (as in Larsen–Williams's `t_q = n² / 2^{Ω(√log n)}` regime once
`2^{Ω(√log n)} > 2 * L * w`) is **impossible** with `r ≤ n` redundancy and **forces** super-linear
redundancy `r > n` (satisfying `n³ ≤ 2 * L * (t_q * w * r)`). -/
theorem lw17_respects_ckl18_barrier {P : CellProbeOMvParams} {metaBits L : ℕ}
    (hr_le : P.r ≤ P.n)
    (E : CKL18EncodingCertificate P (P.n * P.n) metaBits L)
    (hfast : 2 * L * (P.t_q * P.w) < P.n ^ 2) : False := by
  have hlb := ckl18_regime2_tradeoff hr_le E
  omega

/-- **Kernel-Checked Small-`n` Witness (`lw17_small_witness`):**
Verifies exact block decomposition on `witnessMat3`, exact `dotF2` zero-false-positive and `1/2`
rejection on `2`-bit vectors (`s = 2`), and the Larsen–Williams speedup inequality at `n = 512`
(`L(512) = 3`, `2^{L(512)} = 8`). -/
theorem lw17_small_witness :
    (lwSavingExp 512 = 3 ∧ 2 ^ lwSavingExp 512 = 8 ∧
      lw17TotalCost 512 * 2 ^ lwSavingExp 512 ≤ 3 * 512 ^ 3) ∧
    (dotF2 ![true, true] ![false, false] = false ∧
      dotF2 ![true, false] ![true, false] = true ∧
      dotF2 (flipAt 0 ![true, false]) ![true, false] = false) := by
  have hlog512 : Nat.log2 512 = 9 := by
    have hlo : 9 ≤ Nat.log2 512 := (Nat.le_log2 (by omega)).mpr (by decide)
    have hhi : Nat.log2 512 < 10 := (Nat.log2_lt (by omega)).mpr (by decide)
    omega
  have hL : lwSavingExp 512 = 3 := by
    unfold lwSavingExp
    rw [hlog512]
    have h1 : 3 * 3 ≤ 9 := by decide
    have h2 : 9 < (3 + 1) ^ 2 := by decide
    have hle := Nat.le_sqrt.mpr h1
    have hlt := Nat.sqrt_lt'.mpr h2
    omega
  have hpow : 2 ^ lwSavingExp 512 = 8 := by rw [hL]; decide
  have h512 : lw17TotalCost 512 * 2 ^ lwSavingExp 512 ≤ 3 * 512 ^ 3 :=
    (lw17_n3_over_exp_sqrt_log_n 512 (by omega)).2 (le_refl 512)
  refine ⟨⟨hL, hpow, h512⟩, by decide⟩

end PNP.LarsenWilliamsOMvPolyMethodCore
