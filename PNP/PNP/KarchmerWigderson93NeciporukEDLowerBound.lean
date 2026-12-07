/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarchmerWigderson93SpanModPLCore
import PNP.Gal01SpanSizeCharCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Log

/-!
# Karchmer–Wigderson (1993) Nečiporuk `Ω(n^{3/2} / log n)` General Span Program Lower Bound

This module formalizes the Nečiporuk-method lower bound of Karchmer and Wigderson (*SCT* 1993,
`doi:10.1109/SCT.1993.336536`) for general (non-monotone) span programs `SpanProgram F n` over
every **finite** field `F`, together with the sharp `[Fintype F]` necessity boundary and the
matching polynomial upper bound placing Element Distinctness inside `SP_F(O(n²)) ⊆ Mod_p L / poly`:

1. **Finite-Field Grassmannian Subspace Counting & Infinite-Field Counterexample (Section 1):**
   - Proves `card_submodules_le_pow_sq`: over any finite field `[Field F] [Fintype F]`, the number
     of linear subspaces of `Fin d → F` is at most `|F| ^ (d * d)`.
   - Defines computable Gaussian binomial coefficients `gaussianBinom q d k` and total subspace
     counts `totalSubspaces q d`, certifying the exact finite-field Grassmannian counts over `𝔽₂`
     (`2, 5, 16, 67, 374`) and `𝔽₃` (`2, 6, 28`) via a `Classical.choice`-free `decide` witness
     (`finite_grassmannian_counts_witness`).
   - Proves `infinite_submodules_charZero` and `infinite_submodules_rat_fin2`: over every
     characteristic-`0` field (and specifically `ℚ`), `Fin 2 → F` already has infinitely many
     subspaces (`Infinite (Submodule ℚ (Fin 2 → ℚ))`), proving why the `[Fintype F]` hypothesis is
     strictly necessary for the subspace-counting step.

2. **Karchmer–Wigderson (1993) Nečiporuk Block-Subspace Lemma (Section 2):**
   - For any variable block `B ⊆ Fin n`, defines the induced block subfunctions `BlockSubfn f B a`
     and exact subfunction count `numSubfunctions f B`.
   - Proves `kw93_neciporuk_block_bound`: for any `[Field F] [Fintype F]` and any `SpanProgram F n`
     computing `f`, the outside-row span pullback `V_out(a).comap T ≤ (Fin (s_B + 1) → F)`
     uniquely determines `BlockSubfn f B a`, forcing
     `numSubfunctions f B ≤ |F| ^ ((spBlockRows S B + 1) ^ 2)`.
   - Derives the partitioned block lower bound `kw93_neciporuk_partition_lb`.

3. **Element Distinctness `ED_{m,k}` & Unconditional `Ω(n^{3/2} / log n)` Lower Bound (Section 3):**
   - Defines computable `elemDistinctFn m k : Assignment (m * k) → Bool` testing whether `m`
     disjoint `k`-bit blocks are pairwise distinct.
   - Proves `ed_choose_le_numSubfunctions` and `ed_choose_plus_one_le_numSubfunctions`: every block
     of `elemDistinctFn m k` realizes at least `C(2 ^ k, m - 1)` distinct subfunctions (and
     `C(2 ^ k, m - 1) + 1` for `m ≥ 3`, `m - 1 ≤ 2 ^ k`).
   - Certifies via a `Classical.choice`-free `decide` witness (`ed3_subfunctions_and_lb_witness`)
     that `elemDistinctFn 3 3` has exactly `29 = C(8, 2) + 1` distinct block-`0` subfunctions,
     exceeding `totalSubspaces 2 3 = 16`.
   - Sets `m = 2 ^ r`, `k = 2 * r`, `n = 2 * r * 2 ^ r` and proves the unconditional finite-field
     Karchmer–Wigderson Nečiporuk lower bound (`kw93_ed_neciporuk_lb`):
     `n ^ 3 ≤ 64 * (Nat.log 2 |F| + 1) * (Nat.log 2 n) ^ 2 * (minSPSize F (elemDistinctFn m k)) ^ 2`,
     i.e. `minSPSize F (ED_n) = Ω_F(n^{3/2} / log n)` over every finite field `F` (and
     `Ω_p(n^{3/2} / log n)` for every `ModPBP (ZMod p)` via `modPBPToSP_spec`).

4. **Quadratic Upper Bound & Explicit Scope Boundary Relative to `P/poly` (Section 4):**
   - Constructs an explicit `BoolFormula (m * k)` of leaf size `≤ 4 * m ^ 2 * k` computing
     `elemDistinctFn m k`, compiling via `compileBoolFormulaToSP` into a `SpanProgram F (m * k)`
     of size `≤ 4 * m ^ 2 * k ≤ 4 * n ^ 2` over **every** field `F` (`ed_sp_quadratic_ub`).
   - Explicitly records why the Nečiporuk method (`Ω(n^{3/2} / log n)` for general span programs,
     `Ω(n² / log n)` for general `B₂` formulas) cannot reach superpolynomial `P/poly` lower bounds
     (which are obstructed by the Razborov–Rudich natural proofs barrier, *JCSS* 1997,
     `doi:10.1006/jcss.1997.1494`).

## Prior Art & External Credit

Related Lean 4 span-program formalizations appear in the open-source
`https://github.com/cslib-community/cslib-frontier` repository
(`Computability/Circuit/SpanProgram/*`); this module is self-contained on top of
`PNP.KarchmerWigderson93SpanModPLCore` and `PNP.Gal01SpanSizeCharCore`.

## Main References

- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, Proc. 8th Annual Structure in
  Complexity Theory Conference (SCT '93), pp. 102–111, `doi:10.1109/SCT.1993.336536`.
- Eduard I. Nečiporuk (1966), *"On a Boolean function"*, Doklady Akademii Nauk SSSR
  **169**(4):765–766 (English translation: *Soviet Math. Dokl.* **7**(4):999–1000).
- Alexander A. Razborov and Steven Rudich (1997), *"Natural proofs"*, J. Comput. Syst. Sci.
  **55**(1):24–35, `doi:10.1006/jcss.1997.1494`.
-/

namespace PNP.KarchmerWigderson93NeciporukEDLowerBound

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit)
open PNP.PudlakSgallSpanProgramCore (SpanProgram spAccepts BoolFormula compileBoolFormulaToSP
  compileBoolFormulaToSP_spec)
open PNP.KarchmerWigderson93ModPBPDetCore (ModPBP)
open PNP.KarchmerWigderson93SpanModPLCore (modPBPToSP modPBPToSP_spec)
open PNP.Gal01SpanSizeCharCore (SPComputes SPSizeLE minSPSize)

/-! ## Section 1: Finite-Field Grassmannian Subspace Counting & Infinite-Field Counterexample -/

open scoped Classical in
/-- **Finite-Field Grassmannian Upper Bound (`card_submodules_le_pow_sq`):**
Over any finite field `[Field F] [Fintype F]`, the total number of `F`-linear subspaces of
`Fin d → F` is at most `|F| ^ (d * d)` (since every subspace has a basis of size `≤ d` and is
therefore the row span of some `d × d` matrix over `F`). -/
theorem card_submodules_le_pow_sq (F : Type) [Field F] [Fintype F] (d : Nat) :
    Fintype.card (Submodule F (Fin d → F)) ≤ (Fintype.card F) ^ (d * d) := by
  let rowSpan : (Fin d → Fin d → F) → Submodule F (Fin d → F) :=
    fun M => Submodule.span F (Set.range M)
  have hsurj : Function.Surjective rowSpan := by
    intro U
    let k := Module.finrank F U
    have hkd : k ≤ d := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
    let b := Module.finBasis F U
    let M : Fin d → Fin d → F := fun i =>
      if h : i.val < k then (b ⟨i.val, h⟩).val else 0
    refine ⟨M, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only [M]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]; exact (b ⟨i.val, hi⟩).property
      · simp only [hi, ↓reduceDIte]; exact U.zero_mem
    · intro v hv
      have hrep := b.sum_repr ⟨v, hv⟩
      have hval : v = ∑ j : Fin k, (b.repr ⟨v, hv⟩ j) • (b j).val := by
        have h1 := congrArg Subtype.val hrep.symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hval]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ?_
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hkd⟩, ?_⟩
      dsimp only [M]
      simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have hle := Fintype.card_le_of_surjective rowSpan hsurj
  have hcard : Fintype.card (Fin d → Fin d → F) = (Fintype.card F) ^ (d * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  exact hcard ▸ hle

/-- Computable `q`-falling-factorial product `∏_{i < k} (q ^ (d - i) - 1)`. -/
def qProd (q d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => qProd q d k * (q ^ (d - k) - 1)

/-- Computable Gaussian binomial coefficient `[d choose k]_q` counting `k`-dimensional subspaces
of `𝔽_q ^ d` (`k ≤ d`). -/
def gaussianBinom (q d k : Nat) : Nat :=
  qProd q d k / qProd q k k

/-- Computable total number of linear subspaces of `𝔽_q ^ d`: `∑_{k = 0}^d [d choose k]_q`. -/
def totalSubspaces (q d : Nat) : Nat :=
  ((List.range (d + 1)).map (gaussianBinom q d)).sum

/-- **Choice-Free `decide` Witness 2 (`finite_grassmannian_counts_witness`):**
Verifies in `[propext, Quot.sound]` the exact finite-field Grassmannian subspace counts over
`𝔽₂` (`2, 5, 16, 67, 374` for `d = 1..5`) and `𝔽₃` (`2, 6, 28` for `d = 1..3`), together with
the `≤ q ^ (d * d)` upper bound used in Nečiporuk subspace counting. -/
theorem finite_grassmannian_counts_witness :
    totalSubspaces 2 1 = 2 ∧
    totalSubspaces 2 2 = 5 ∧
    totalSubspaces 2 3 = 16 ∧
    totalSubspaces 2 4 = 67 ∧
    totalSubspaces 2 5 = 374 ∧
    totalSubspaces 3 1 = 2 ∧
    totalSubspaces 3 2 = 6 ∧
    totalSubspaces 3 3 = 28 ∧
    totalSubspaces 2 3 ≤ 2 ^ (3 * 3) ∧
    totalSubspaces 2 4 ≤ 2 ^ (4 * 4) ∧
    totalSubspaces 3 3 ≤ 3 ^ (3 * 3) := by
  decide

/-- **Infinite-Field Counterexample (`infinite_submodules_charZero`):**
Over ANY characteristic-`0` field `F`, the `2`-dimensional vector space `Fin 2 → F` already
contains infinitely many distinct `1`-dimensional subspaces `span {![1, k]}` (`k : Nat`).
Hence the `[Fintype F]` assumption in `card_submodules_le_pow_sq` and `kw93_neciporuk_block_bound`
is strictly necessary and cannot be removed over `ℚ` or `ℝ`. -/
theorem infinite_submodules_charZero (F : Type) [Field F] [CharZero F] :
    Infinite (Submodule F (Fin 2 → F)) := by
  let line : Nat → Submodule F (Fin 2 → F) := fun k =>
    Submodule.span F ({![(1 : F), (k : F)]} : Set (Fin 2 → F))
  refine Infinite.of_injective line ?_
  intro m n hmn
  have hmem : ![(1 : F), (m : F)] ∈ line n := by
    rw [← hmn]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : c * 1 = 1 := by
    have := congrFun hc 0
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have h1 : c * (n : F) = (m : F) := by
    have := congrFun hc 1
    simpa [Pi.smul_apply, smul_eq_mul] using this
  rw [mul_one] at h0
  rw [h0, one_mul] at h1
  exact Nat.cast_injective h1.symm

/-- **Concrete `ℚ` Specialization (`infinite_submodules_rat_fin2`):**
`Fin 2 → ℚ` has infinitely many linear subspaces (`Infinite (Submodule ℚ (Fin 2 → ℚ))`). -/
theorem infinite_submodules_rat_fin2 : Infinite (Submodule ℚ (Fin 2 → ℚ)) :=
  infinite_submodules_charZero ℚ

/-! ## Section 2: Karchmer–Wigderson (1993) Nečiporuk Block-Subspace Lemma -/

/-- Override assignment `a` on the coordinates in block `B` using `y : B → Bool`. -/
def overrideBlock {n : Nat} (B : Finset (Fin n)) (a : Assignment n) (y : B → Bool) :
    Assignment n :=
  fun i => if h : i ∈ B then y ⟨i, h⟩ else a i

/-- The block subfunction of `f` on `B` induced by fixing all coordinates outside `B` to `a`. -/
def BlockSubfn {n : Nat} (f : Assignment n → Bool) (B : Finset (Fin n)) (a : Assignment n) :
    (B → Bool) → Bool :=
  fun y => f (overrideBlock B a y)

/-- The finite set of all distinct subfunctions of `f` obtainable on block `B` by varying the
assignment outside `B`. -/
def blockSubfnSet {n : Nat} (f : Assignment n → Bool) (B : Finset (Fin n)) :
    Finset ((B → Bool) → Bool) :=
  Finset.univ.image (BlockSubfn f B)

/-- Number of distinct subfunctions of `f` on variable block `B`. -/
def numSubfunctions {n : Nat} (f : Assignment n → Bool) (B : Finset (Fin n)) : Nat :=
  (blockSubfnSet f B).card

/-- Number of rows in span program `S` whose literal variable lies in block `B`. -/
def spBlockRows {F : Type} [Field F] {n : Nat} (S : SpanProgram F n) (B : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun i : Fin S.rows => (S.label i).var ∈ B).card

/-- Helper: a `SpanProgram F n` satisfies `minSPSize F f ≤ S.size` when it computes `f`. -/
theorem minSPSize_le_of_computes {F : Type} [Field F] {n : Nat} {f : Assignment n → Bool}
    (S : SpanProgram F n) (hS : SPComputes S f) :
    minSPSize F f ≤ S.size :=
  Nat.sInf_le ⟨S, hS, le_rfl⟩

/-- Helper: any uniform lower bound `m ≤ S.size` over all `S` computing `f` yields
`m ≤ minSPSize F f` (using existence of some finite span program computing `f` via
`compileBoolFormulaToSP` or `SPSizeLE` nonemptiness). -/
theorem le_minSPSize_of_lb {F : Type} [Field F] {n : Nat} {f : Assignment n → Bool} {m : Nat}
    (hne : ∃ s, SPSizeLE F f s)
    (hlb : ∀ S : SpanProgram F n, SPComputes S f → m ≤ S.size) :
    m ≤ minSPSize F f := by
  refine le_csInf hne ?_
  rintro s ⟨S, hS, hle⟩
  exact le_trans (hlb S hS) hle

open scoped Classical in
/-- **Karchmer–Wigderson (1993) Nečiporuk Subspace-Counting Lemma (`kw93_neciporuk_block_bound`):**
Let `F` be a **finite** field and let `S : SpanProgram F n` compute `f`. For every variable block
`B ⊆ Fin n`, letting `s_B = spBlockRows S B`, the outside-row span pullback into `F^{s_B + 1}`
uniquely determines the block subfunction `BlockSubfn f B a`, forcing
`numSubfunctions f B ≤ |F| ^ ((s_B + 1) * (s_B + 1))`. -/
theorem kw93_neciporuk_block_bound {F : Type} [Field F] [Fintype F] {n : Nat}
    {f : Assignment n → Bool} (S : SpanProgram F n) (hS : SPComputes S f) (B : Finset (Fin n)) :
    numSubfunctions f B ≤ (Fintype.card F) ^ ((spBlockRows S B + 1) * (spBlockRows S B + 1)) := by
  let IB : Finset (Fin S.rows) := Finset.univ.filter fun i : Fin S.rows => (S.label i).var ∈ B
  let sB : Nat := IB.card
  let eIdx : Fin sB ≃ {i : Fin S.rows // i ∈ IB} :=
    (Fintype.equivFinOfCardEq (by simp [sB])).symm
  -- Linear map `T : (Fin (sB + 1) → F) →ₗ[F] (Fin S.cols → F)` sending
  -- `c ↦ c 0 • S.target + ∑ r, c r.succ • S.mat (eIdx r)`.
  let T : (Fin (sB + 1) → F) →ₗ[F] (Fin S.cols → F) :=
    { toFun := fun c k =>
        c 0 * S.target k + ∑ r : Fin sB, c r.succ * S.mat (eIdx r).val k
      map_add' := fun c₁ c₂ => by
        funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun a c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc] }
  -- Outside-row active subspace `Vout a` for outside assignment `a`.
  let Vout (a : Assignment n) : Submodule F (Fin S.cols → F) :=
    Submodule.span F {v : Fin S.cols → F |
      ∃ i : Fin S.rows, i ∉ IB ∧ (S.label i).eval a = true ∧ v = S.mat i}
  -- Pullback subspace `U a : Submodule F (Fin (sB + 1) → F)`.
  let U (a : Assignment n) : Submodule F (Fin (sB + 1) → F) :=
    (Vout a).comap T
  -- Key characterization: acceptance on `overrideBlock B a y` depends only on `y` and `U a`.
  have hacc_iff : ∀ (a : Assignment n) (y : B → Bool),
      spAccepts S (overrideBlock B a y) ↔
      ∃ cIn : Fin sB → F,
        (∀ r : Fin sB,
          (let l := S.label (eIdx r).val
           let bVal := y ⟨l.var, (Finset.mem_filter.mp (eIdx r).property).2⟩
           (if l.sign then bVal else !bVal) = false) → cIn r = 0) ∧
        Fin.cons (1 : F) (fun r => -cIn r) ∈ U a := by
    intro a y
    let x := overrideBlock B a y
    have hlit_in : ∀ r : Fin sB,
        (S.label (eIdx r).val).eval x =
          (let l := S.label (eIdx r).val
           let bVal := y ⟨l.var, (Finset.mem_filter.mp (eIdx r).property).2⟩
           if l.sign then bVal else !bVal) := by
      intro r
      have hmemB : (S.label (eIdx r).val).var ∈ B := (Finset.mem_filter.mp (eIdx r).property).2
      dsimp only [Lit.eval, x, overrideBlock]
      simp only [hmemB, ↓reduceDIte]
      cases (S.label (eIdx r).val).sign <;> cases y ⟨(S.label (eIdx r).val).var, hmemB⟩ <;> rfl
    have hlit_out : ∀ i : Fin S.rows, i ∉ IB → (S.label i).eval x = (S.label i).eval a := by
      intro i hi
      have hnotB : (S.label i).var ∉ B := by
        intro hmem; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
      dsimp only [Lit.eval, x, overrideBlock]
      simp only [hnotB, ↓reduceDIte]
    constructor
    · rintro ⟨c, hsupp, hspan⟩
      refine ⟨fun r => c (eIdx r).val, ?_, ?_⟩
      · intro r hf
        exact hsupp (eIdx r).val (by rw [hlit_in r]; exact hf)
      · change T (Fin.cons (1 : F) (fun r => -c (eIdx r).val)) ∈ Vout a
        have hT_eq : T (Fin.cons (1 : F) (fun r => -c (eIdx r).val)) =
            ∑ i ∈ Finset.univ \ IB, c i • S.mat i := by
          funext k
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ, one_mul,
            neg_mul, Finset.sum_neg_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsplit : (∑ i : Fin S.rows, c i * S.mat i k) =
              (∑ i ∈ IB, c i * S.mat i k) + (∑ i ∈ Finset.univ \ IB, c i * S.mat i k) := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff)]
            congr 1; ext i; by_cases hi : i ∈ IB <;> simp [hi]
          have hIB_eq : (∑ r : Fin sB, c (eIdx r).val * S.mat (eIdx r).val k) =
              ∑ i ∈ IB, c i * S.mat i k := by
            rw [← Finset.sum_coe_sort IB (fun i => c i * S.mat i k)]
            exact Equiv.sum_comp eIdx (fun i : {i : Fin S.rows // i ∈ IB} => c i.val * S.mat i.val k)
          rw [← hspan k, hsplit, hIB_eq]; ring
        rw [hT_eq]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hnotIB : i ∉ IB := (Finset.mem_sdiff.mp hi).2
        cases ha_ev : (S.label i).eval a with
        | false =>
            have h0 : c i = 0 := hsupp i (by rw [hlit_out i hnotIB, ha_ev])
            rw [h0, zero_smul]; exact (Vout a).zero_mem
        | true =>
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hnotIB, ha_ev, rfl⟩)
    · rintro ⟨cIn, hsuppIn, hmemU⟩
      have hmemV : T (Fin.cons (1 : F) (fun r => -cIn r)) ∈ Vout a := hmemU
      -- Express any element of `Vout a` as a linear combination of active outside rows.
      have hv_rep : ∀ v ∈ Vout a, ∃ cOut : Fin S.rows → F,
          (∀ i, i ∈ IB → cOut i = 0) ∧
          (∀ i, (S.label i).eval a = false → cOut i = 0) ∧
          v = ∑ i : Fin S.rows, cOut i • S.mat i := by
        intro v hv
        refine Submodule.span_induction (p := fun v _ => ∃ cOut : Fin S.rows → F,
          (∀ i, i ∈ IB → cOut i = 0) ∧
          (∀ i, (S.label i).eval a = false → cOut i = 0) ∧
          v = ∑ i : Fin S.rows, cOut i • S.mat i) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i₀, hi₀_out, hi₀_act, rfl⟩
          refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
          · intro i hi
            have hne : i ≠ i₀ := fun h => hi₀_out (h ▸ hi)
            simp [hne]
          · intro i hf
            have hne : i ≠ i₀ := fun h => by rw [h, hi₀_act] at hf; cases hf
            simp [hne]
          · symm; rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ i₀) h
        · exact ⟨0, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
        · rintro v₁ v₂ _ _ ⟨c₁, h1a, h1b, rfl⟩ ⟨c₂, h2a, h2b, rfl⟩
          refine ⟨fun i => c₁ i + c₂ i,
            fun i hi => by dsimp only; rw [h1a i hi, h2a i hi, add_zero],
            fun i hf => by dsimp only; rw [h1b i hf, h2b i hf, add_zero], ?_⟩
          simp only [add_smul, Finset.sum_add_distrib]
        · rintro r v _ ⟨c₁, h1a, h1b, rfl⟩
          refine ⟨fun i => r * c₁ i,
            fun i hi => by dsimp only; rw [h1a i hi, mul_zero],
            fun i hf => by dsimp only; rw [h1b i hf, mul_zero], ?_⟩
          simp only [Finset.smul_sum, mul_smul]
      obtain ⟨cOut, hcOut_IB, hcOut_act, hVeq⟩ := hv_rep _ hmemV
      let c : Fin S.rows → F := fun i =>
        if hi : i ∈ IB then cIn (eIdx.symm ⟨i, hi⟩) else cOut i
      refine ⟨c, ?_, fun k => ?_⟩
      · intro i hf
        dsimp only [c]
        by_cases hi : i ∈ IB
        · simp only [hi, ↓reduceDIte]
          have h1 := hlit_in (eIdx.symm ⟨i, hi⟩)
          have hsub : eIdx (eIdx.symm ⟨i, hi⟩) = ⟨i, hi⟩ := eIdx.apply_symm_apply ⟨i, hi⟩
          have h2 : (S.label (eIdx (eIdx.symm ⟨i, hi⟩)).val).eval x = false := by
            rw [hsub]; exact hf
          exact hsuppIn (eIdx.symm ⟨i, hi⟩) (by dsimp only; rw [← h1]; exact h2)
        · simp only [hi, ↓reduceDIte]
          exact hcOut_act i (by rw [← hlit_out i hi]; exact hf)
      · have hTk := congrFun hVeq k
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ, one_mul,
          neg_mul, Finset.sum_neg_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hTk
        have hsplit : (∑ i : Fin S.rows, c i * S.mat i k) =
            (∑ i ∈ IB, c i * S.mat i k) + (∑ i ∈ Finset.univ \ IB, c i * S.mat i k) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff)]
          congr 1; ext i; by_cases hi : i ∈ IB <;> simp [hi]
        have hIB_sum : (∑ i ∈ IB, c i * S.mat i k) =
            ∑ r : Fin sB, cIn r * S.mat (eIdx r).val k := by
          rw [← Finset.sum_coe_sort IB (fun i => c i * S.mat i k)]
          rw [← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [c]
          simp only [(eIdx r).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        have hout_sum : (∑ i ∈ Finset.univ \ IB, c i * S.mat i k) =
            ∑ i : Fin S.rows, cOut i * S.mat i k := by
          have h1 : (∑ i : Fin S.rows, cOut i * S.mat i k) =
              (∑ i ∈ IB, cOut i * S.mat i k) + (∑ i ∈ Finset.univ \ IB, cOut i * S.mat i k) := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff)]
            congr 1; ext i; by_cases hi : i ∈ IB <;> simp [hi]
          have h0 : (∑ i ∈ IB, cOut i * S.mat i k) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hcOut_IB i hi, zero_mul]
          rw [h1, h0, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnotIB : i ∉ IB := (Finset.mem_sdiff.mp hi).2
          simp only [c, hnotIB, ↓reduceDIte]
        rw [hsplit, hIB_sum, hout_sum, ← hTk]; ring
  -- Deduce `U a₁ = U a₂ → BlockSubfn f B a₁ = BlockSubfn f B a₂`.
  have hfactor : ∀ a₁ a₂ : Assignment n, U a₁ = U a₂ → BlockSubfn f B a₁ = BlockSubfn f B a₂ := by
    intro a₁ a₂ hUeq
    funext y
    dsimp only [BlockSubfn]
    have hiff : f (overrideBlock B a₁ y) = true ↔ f (overrideBlock B a₂ y) = true := by
      rw [← hS, ← hS, hacc_iff a₁ y, hacc_iff a₂ y, hUeq]
    cases h1 : f (overrideBlock B a₁ y) <;> cases h2 : f (overrideBlock B a₂ y)
    · rfl
    · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
    · exact absurd (hiff.mp h1) (by rw [h2]; decide)
    · rfl
  -- Count via image of `U` in `Submodule F (Fin (sB + 1) → F)`.
  have hcard_le : numSubfunctions f B ≤ (Finset.univ.image U).card := by
    let decode : Submodule F (Fin (sB + 1) → F) → (B → Bool) → Bool := fun W =>
      if h : ∃ a : Assignment n, U a = W then BlockSubfn f B (Classical.choose h) else fun _ => false
    have hsub : blockSubfnSet f B ⊆ (Finset.univ.image U).image decode := by
      intro g hg
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
      refine Finset.mem_image.mpr ⟨U a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
      have hex : ∃ a' : Assignment n, U a' = U a := ⟨a, rfl⟩
      dsimp only [decode]; simp only [hex, ↓reduceDIte]
      exact hfactor (Classical.choose hex) a (Classical.choose_spec hex)
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsub_le : (Finset.univ.image U).card ≤ Fintype.card (Submodule F (Fin (sB + 1) → F)) :=
    Finset.card_le_univ _
  exact le_trans hcard_le (le_trans hsub_le (card_submodules_le_pow_sq F (sB + 1)))

/-- **Partitioned Nečiporuk Sum Bound (`sum_spBlockRows_le`):**
For any family of pairwise disjoint blocks `B : Fin m → Finset (Fin n)`, the block row counts
sum to at most `S.size`. -/
theorem sum_spBlockRows_le {F : Type} [Field F] {n m : Nat} (S : SpanProgram F n)
    (B : Fin m → Finset (Fin n)) (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) :
    (∑ j : Fin m, spBlockRows S (B j)) ≤ S.size := by
  classical
  let R : Fin m → Finset (Fin S.rows) := fun j =>
    Finset.univ.filter fun i : Fin S.rows => (S.label i).var ∈ B j
  have hRdisj : (Finset.univ : Finset (Fin m)).toSet.PairwiseDisjoint R := by
    intro j₁ _ j₂ _ hne
    change Disjoint (R j₁) (R j₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Finset.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  calc (∑ j : Fin m, spBlockRows S (B j))
      = (Finset.univ.biUnion R).card := (Finset.card_biUnion hRdisj).symm
    _ ≤ (Finset.univ : Finset (Fin S.rows)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = S.size := by simp [SpanProgram.size]

/-- **Partitioned Nečiporuk Lower Bound (`kw93_neciporuk_partition_lb`):**
If `B : Fin m → Finset (Fin n)` are pairwise disjoint blocks and every block `j` has strictly more
than `|F| ^ (L * L)` distinct subfunctions of `f`, then every `SpanProgram F n` computing `f` has
size at least `m * L`. -/
theorem kw93_neciporuk_partition_lb {F : Type} [Field F] [Fintype F] {n m L : Nat}
    {f : Assignment n → Bool} (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂))
    (hsub : ∀ j : Fin m, (Fintype.card F) ^ (L * L) < numSubfunctions f (B j))
    (S : SpanProgram F n) (hS : SPComputes S f) :
    m * L ≤ S.size := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrow : ∀ j : Fin m, L ≤ spBlockRows S (B j) := by
    intro j
    have h1 := lt_of_lt_of_le (hsub j) (kw93_neciporuk_block_bound S hS (B j))
    by_contra hlt
    push Not at hlt
    have hsq : (spBlockRows S (B j) + 1) * (spBlockRows S (B j) + 1) ≤ L * L :=
      Nat.mul_le_mul hlt hlt
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) hsq
    omega
  calc m * L = ∑ _j : Fin m, L := by simp
    _ ≤ ∑ j : Fin m, spBlockRows S (B j) := Finset.sum_le_sum fun j _ => hrow j
    _ ≤ S.size := sum_spBlockRows_le S B hdisj

/-! ## Section 3: Element Distinctness `ED_{m,k}` & Unconditional `Ω(n^{3/2} / log n)` Lower Bound -/

/-- Coordinate `j * k + t` inside `Fin (m * k)` for block `j : Fin m` and bit `t : Fin k`. -/
def edCoord {m k : Nat} (j : Fin m) (t : Fin k) : Fin (m * k) :=
  ⟨j.val * k + t.val, by
    have hj : j.val + 1 ≤ m := j.isLt
    have ht : t.val < k := t.isLt
    calc j.val * k + t.val < j.val * k + k := Nat.add_lt_add_left ht _
      _ = (j.val + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hj⟩

/-- Block index `v / k : Fin m` of coordinate `v : Fin (m * k)`. -/
def edBlockOf {m k : Nat} (v : Fin (m * k)) : Fin m :=
  ⟨v.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm m k))⟩

/-- Bit offset `v % k : Fin k` of coordinate `v : Fin (m * k)` when `1 ≤ k`. -/
def edBitOf {m k : Nat} (hk : 1 ≤ k) (v : Fin (m * k)) : Fin k :=
  ⟨v.val % k, Nat.mod_lt v.val (by omega)⟩

private theorem edBlockOf_edCoord {m k : Nat} (hk : 1 ≤ k) (j : Fin m) (t : Fin k) :
    edBlockOf (edCoord j t) = j := by
  apply Fin.ext
  dsimp only [edBlockOf, edCoord]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt, Nat.add_zero]

private theorem edBitOf_edCoord {m k : Nat} (hk : 1 ≤ k) (j : Fin m) (t : Fin k) :
    edBitOf hk (edCoord j t) = t := by
  apply Fin.ext
  dsimp only [edBitOf, edCoord]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

/-- Extract the `k`-bit string stored in the `j`-th block of an `(m * k)`-bit assignment. -/
def edBlockBits {m k : Nat} (x : Assignment (m * k)) (j : Fin m) : Assignment k :=
  fun t => x (edCoord j t)

/-- Variable block `j` of Element Distinctness `ED_{m,k}`: `{j * k + t | t < k}`. -/
def edBlock (m k : Nat) (j : Fin m) : Finset (Fin (m * k)) :=
  Finset.univ.image fun t : Fin k => edCoord j t

/-- The `m` variable blocks `edBlock m k j` are pairwise disjoint. -/
theorem edBlock_pairwise_disjoint (m k : Nat) :
    Pairwise fun j₁ j₂ : Fin m => Disjoint (edBlock m k j₁) (edBlock m k j₂) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨t₁, _, ht₁⟩ := Finset.mem_image.mp hv₁
  obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp hv₂
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 t₁))
  have hblk := congrArg edBlockOf (ht₁.trans ht₂.symm)
  rw [edBlockOf_edCoord hkpos, edBlockOf_edCoord hkpos] at hblk
  exact hne hblk

/-- **Element Distinctness (`elemDistinctFn m k`):**
Returns `true` iff all `m` blocks of `k` bits are pairwise distinct (`∀ i ≠ j, block i ≠ block j`). -/
def elemDistinctFn (m k : Nat) (x : Assignment (m * k)) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if i == j then true
      else !(List.finRange k).all fun t => edBlockBits x i t == edBlockBits x j t

/-- Exact semantic characterization of `elemDistinctFn m k`. -/
theorem elemDistinctFn_eq_true_iff {m k : Nat} (x : Assignment (m * k)) :
    elemDistinctFn m k x = true ↔ ∀ i j : Fin m, i ≠ j → edBlockBits x i ≠ edBlockBits x j := by
  unfold elemDistinctFn
  rw [List.all_eq_true]
  constructor
  · intro h i j hij heq
    have hi := List.all_eq_true.mp (h i (List.mem_finRange i)) j (List.mem_finRange j)
    have hne : (i == j) = false := beq_false_of_ne hij
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hi
    have hall : ((List.finRange k).all fun t => edBlockBits x i t == edBlockBits x j t) = true :=
      List.all_eq_true.mpr fun t _ => by rw [heq]; exact beq_self_eq_true _
    rw [hall] at hi; cases hi
  · intro h i _
    refine List.all_eq_true.mpr fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i == j) = false := beq_false_of_ne hij
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
      cases hall : (List.finRange k).all fun t => edBlockBits x i t == edBlockBits x j t with
      | false => rfl
      | true =>
          exfalso
          apply h i j hij
          funext t
          have ht := List.all_eq_true.mp hall t (List.mem_finRange t)
          exact beq_iff_eq.mp ht

/-- **Block Subfunction Lower Bound for Element Distinctness (`ed_choose_le_numSubfunctions`):**
On any block `j₀ : Fin m`, `elemDistinctFn m k` realizes at least `C(2 ^ k, m - 1)` distinct
subfunctions (one for each `(m - 1)`-element subset of forbidden `k`-bit strings placed in the
other `m - 1` blocks). -/
theorem ed_choose_le_numSubfunctions (m k : Nat) (hk : 1 ≤ k) (j₀ : Fin m) :
    Nat.choose (2 ^ k) (m - 1) ≤ numSubfunctions (elemDistinctFn m k) (edBlock m k j₀) := by
  classical
  let families := Finset.powersetCard (m - 1) (Finset.univ : Finset (Assignment k))
  have hcard_fam : families.card = Nat.choose (2 ^ k) (m - 1) := by
    simp [families, Finset.card_powersetCard, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard_fam]
  have hcard_other : Fintype.card {i : Fin m // i ≠ j₀} = m - 1 := by
    have h1 : Fintype.card {i : Fin m // i ≠ j₀} = (Finset.univ.erase j₀).card := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  -- Build a bijection `bij S : {i : Fin m // i ≠ j₀} ≃ S` for each `S ∈ families`.
  let bijOf (S : {S : Finset (Assignment k) // S ∈ families}) : {i : Fin m // i ≠ j₀} ≃ S.val :=
    Fintype.equivOfCardEq
      (hcard_other.trans (by rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp S.property).2 :
        Fintype.card S.val = m - 1).symm)
  let aOf (S : {S : Finset (Assignment k) // S ∈ families}) : Assignment (m * k) :=
    fun v =>
      let i := edBlockOf v
      if hi : i = j₀ then false else (bijOf S ⟨i, hi⟩).val (edBitOf hk v)
  have haOf_block : ∀ (S : {S : Finset (Assignment k) // S ∈ families}) (i : Fin m) (hi : i ≠ j₀),
      edBlockBits (aOf S) i = (bijOf S ⟨i, hi⟩).val := by
    intro S i hi
    funext t
    dsimp only [edBlockBits, aOf]
    rw [edBlockOf_edCoord hk i t, edBitOf_edCoord hk i t]
    simp only [hi, ↓reduceDIte]
  let decodeY (y : edBlock m k j₀ → Bool) : Assignment k :=
    fun t => y ⟨edCoord j₀ t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  have hsubfn_iff : ∀ (S : {S : Finset (Assignment k) // S ∈ families}) (y : edBlock m k j₀ → Bool),
      BlockSubfn (elemDistinctFn m k) (edBlock m k j₀) (aOf S) y = true ↔ decodeY y ∉ S.val := by
    intro S y
    let x := overrideBlock (edBlock m k j₀) (aOf S) y
    have hx_j0 : edBlockBits x j₀ = decodeY y := by
      funext t
      dsimp only [edBlockBits, x, overrideBlock, decodeY]
      have hm : edCoord j₀ t ∈ edBlock m k j₀ := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
      simp only [hm, ↓reduceDIte]
    have hx_other : ∀ i : Fin m, i ≠ j₀ → edBlockBits x i = edBlockBits (aOf S) i := by
      intro i hi
      funext t
      dsimp only [edBlockBits, x, overrideBlock]
      have hnm : edCoord i t ∉ edBlock m k j₀ :=
        Finset.disjoint_left.mp (edBlock_pairwise_disjoint m k hi)
          (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
      simp only [hnm, ↓reduceDIte]
    dsimp only [BlockSubfn]
    rw [elemDistinctFn_eq_true_iff]
    constructor
    · intro hdistinct hmem
      let i : {i : Fin m // i ≠ j₀} := (bijOf S).symm ⟨decodeY y, hmem⟩
      have heq : edBlockBits x j₀ = edBlockBits x i.val := by
        rw [hx_j0, hx_other i.val i.property, haOf_block S i.val i.property]
        exact (congrArg Subtype.val ((bijOf S).apply_symm_apply ⟨decodeY y, hmem⟩)).symm
      exact hdistinct j₀ i.val i.property.symm heq
    · intro hnotmem i₁ i₂ hne heq
      by_cases h1 : i₁ = j₀
      · have h2 : i₂ ≠ j₀ := by intro h2'; exact hne (h1.trans h2'.symm)
        rw [h1, hx_j0, hx_other i₂ h2, haOf_block S i₂ h2] at heq
        exact hnotmem (heq ▸ (bijOf S ⟨i₂, h2⟩).property)
      · by_cases h2 : i₂ = j₀
        · rw [h2, hx_other i₁ h1, haOf_block S i₁ h1, hx_j0] at heq
          exact hnotmem (heq.symm ▸ (bijOf S ⟨i₁, h1⟩).property)
        · rw [hx_other i₁ h1, hx_other i₂ h2, haOf_block S i₁ h1, haOf_block S i₂ h2] at heq
          have hinj := (bijOf S).injective (Subtype.ext heq)
          exact hne (congrArg Subtype.val hinj)
  -- Injection from `families` into `blockSubfnSet`.
  refine Finset.card_le_card_of_injOn
    (fun S => if h : S ∈ families then BlockSubfn (elemDistinctFn m k) (edBlock m k j₀) (aOf ⟨S, h⟩)
              else fun _ => false)
    (fun S hS => by
      have hS' : S ∈ families := Finset.mem_coe.mp hS
      simp only [hS', ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨aOf ⟨S, hS'⟩, Finset.mem_univ _, rfl⟩)
    (fun S₁ hS₁ S₂ hS₂ heq => ?_)
  have h1 : S₁ ∈ families := Finset.mem_coe.mp hS₁
  have h2 : S₂ ∈ families := Finset.mem_coe.mp hS₂
  simp only [h1, h2, ↓reduceDIte] at heq
  ext w
  let y : edBlock m k j₀ → Bool := fun v => w (edBitOf hk v.val)
  have hy_eq : decodeY y = w := by
    funext t
    dsimp only [decodeY, y]
    rw [edBitOf_edCoord hk j₀ t]
  have hiff1 := hsubfn_iff ⟨S₁, h1⟩ y
  have hiff2 := hsubfn_iff ⟨S₂, h2⟩ y
  rw [hy_eq] at hiff1 hiff2
  have hby : BlockSubfn (elemDistinctFn m k) (edBlock m k j₀) (aOf ⟨S₁, h1⟩) y =
      BlockSubfn (elemDistinctFn m k) (edBlock m k j₀) (aOf ⟨S₂, h2⟩) y :=
    congrFun heq y
  rw [hby] at hiff1
  exact not_iff_not.mp (hiff1.symm.trans hiff2)

/-- Encode a `3`-bit natural number `v < 8` as a `3`-bit Boolean vector. -/
def natToBits3 (v : Nat) (t : Fin 3) : Bool :=
  (v / 2 ^ t.val) % 2 == 1

/-- Build the `9`-bit input for `elemDistinctFn 3 3` from three `3`-bit block values `(b0, b1, b2)`. -/
def ed3Input (b0 b1 b2 : Nat) : Assignment (3 * 3) :=
  fun i =>
    let blk := i.val / 3
    let bit : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    if blk = 0 then natToBits3 b0 bit
    else if blk = 1 then natToBits3 b1 bit
    else natToBits3 b2 bit

/-- Bitmask (`0..255`) representing the `8`-entry truth table of `elemDistinctFn 3 3` on block `0`
when blocks `1` and `2` are fixed to `(b1, b2)`. -/
def ed3Block0Mask (b1 b2 : Nat) : Nat :=
  ((List.range 8).map fun b0 => if elemDistinctFn 3 3 (ed3Input b0 b1 b2) then 2 ^ b0 else 0).sum

/-- Exact computable count of distinct block-`0` subfunctions of `elemDistinctFn 3 3`. -/
def ed3Block0SubfnCount : Nat :=
  (((List.range 8).flatMap fun b1 => (List.range 8).map fun b2 => ed3Block0Mask b1 b2).eraseDups).length

/-- **Choice-Free `decide` Witness 3 (`ed3_subfunctions_and_lb_witness`):**
Verifies in `[propext, Quot.sound]` that `elemDistinctFn 3 3` has exactly `29 = C(8, 2) + 1`
distinct subfunctions on block `0` (all `28` two-element forbidden sets plus the constant-`false`
subfunction when `b1 = b2`), strictly exceeding `totalSubspaces 2 3 = 16` (`#subspaces(𝔽₂³)`)
and `2 ^ (2 * 2) = 16`, and bounded by `totalSubspaces 2 4 = 67`. -/
theorem ed3_subfunctions_and_lb_witness :
    ed3Block0SubfnCount = 29 ∧
    Nat.choose (2 ^ 3) (3 - 1) + 1 = 29 ∧
    totalSubspaces 2 3 < ed3Block0SubfnCount ∧
    ed3Block0SubfnCount ≤ totalSubspaces 2 4 ∧
    2 ^ (2 * 2) < Nat.choose (2 ^ 3) (3 - 1) := by
  decide

/-- Elementary binomial lower bound: `m ^ (m - 1) ≤ Nat.choose (m ^ 2) (m - 1)` for `1 ≤ m`. -/
theorem pow_le_choose_sq {m : Nat} (hm : 1 ≤ m) :
    m ^ (m - 1) ≤ Nat.choose (m ^ 2) (m - 1) := by
  have hfac_pos : 0 < (m - 1).factorial := Nat.factorial_pos (m - 1)
  suffices h : m ^ (m - 1) * (m - 1).factorial ≤ (m - 1).factorial * Nat.choose (m ^ 2) (m - 1) by
    rw [Nat.mul_comm] at h; exact Nat.le_of_mul_le_mul_left h hfac_pos
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc : ∀ t : Nat, t ≤ m - 1 → m ^ t * t.factorial ≤ (m ^ 2).descFactorial t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.pow_succ]
        have hstep : m * (t + 1) ≤ m ^ 2 - t := by
          have h1 : t + 1 ≤ m - 1 := ht
          have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
          have h2 : m * (t + 1) + t ≤ m * m := by nlinarith
          have hsq : m ^ 2 = m * m := by ring
          omega
        calc (m ^ t * m) * ((t + 1) * t.factorial)
            = (m * (t + 1)) * (m ^ t * t.factorial) := by ring
          _ ≤ (m ^ 2 - t) * (m ^ 2).descFactorial t := Nat.mul_le_mul hstep (ih (by omega))
  exact hdesc (m - 1) le_rfl

/-- Parameterized input size of the balanced Element Distinctness family:
`m = 2 ^ r` blocks of `k = 2 * r` bits, total `n = 2 ^ r * (2 * r)` variables. -/
def edBalancedVars (r : Nat) : Nat :=
  2 ^ r * (2 * r)

/-- Balanced Element Distinctness Boolean function on `edBalancedVars r = 2 ^ r * (2 * r)` bits. -/
def edBalancedFn (r : Nat) : Assignment (edBalancedVars r) → Bool :=
  elemDistinctFn (2 ^ r) (2 * r)

/-- **Karchmer–Wigderson (1993) Unconditional `Ω(n^{3/2} / log n)` Span Program Lower Bound
(`kw93_ed_neciporuk_lb`):**
Over every **finite** field `[Field F] [Fintype F]`, letting `b := Nat.log 2 (Fintype.card F) + 1`,
for every `r ≥ 8 * b` with `n = edBalancedVars r = 2 ^ r * (2 * r)`, EVERY `SpanProgram F n`
computing `edBalancedFn r` satisfies
`n ^ 3 ≤ 64 * b * (Nat.log 2 n) ^ 2 * S.size ^ 2`
(i.e. `S.size ≥ n^{3/2} / (8 * √b * log₂ n) = Ω_F(n^{3/2} / log n)`). -/
theorem kw93_ed_neciporuk_lb (F : Type) [Field F] [Fintype F] (r : Nat)
    (hr : 8 * (Nat.log 2 (Fintype.card F) + 1) ≤ r)
    (S : SpanProgram F (edBalancedVars r)) (hS : SPComputes S (edBalancedFn r)) :
    (edBalancedVars r) ^ 3 ≤
      64 * (Nat.log 2 (Fintype.card F) + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 * S.size ^ 2 := by
  let q := Fintype.card F
  let b := Nat.log 2 q + 1
  let m := 2 ^ r
  let k := 2 * r
  let n := edBalancedVars r
  have hrb : 8 * b ≤ r := hr
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hb1 : 1 ≤ b := Nat.succ_pos _
  have hr2 : 2 ≤ r := by omega
  have hm4 : 4 ≤ m := by
    change 2 ^ 2 ≤ 2 ^ r; exact Nat.pow_le_pow_right (by decide) hr2
  have hq_lt : q < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  -- Every block `j : Fin m` satisfies `r * (m - 1) ≤ b * (s_j + 1) ^ 2`.
  have hblock_sq : ∀ j : Fin m, r * (m - 1) ≤ b * (spBlockRows S (edBlock m k j) + 1) ^ 2 := by
    intro j
    have hpow2k : 2 ^ k = m ^ 2 := by
      dsimp only [k, m]; rw [Nat.mul_comm, Nat.pow_mul]
    have hpow_m : m ^ (m - 1) = 2 ^ (r * (m - 1)) := by
      dsimp only [m]; rw [← Nat.pow_mul]
    have h1 : 2 ^ (r * (m - 1)) ≤ Nat.choose (2 ^ k) (m - 1) := by
      rw [hpow2k, ← hpow_m]; exact pow_le_choose_sq (by omega)
    have h2 : Nat.choose (2 ^ k) (m - 1) ≤ numSubfunctions (edBalancedFn r) (edBlock m k j) :=
      ed_choose_le_numSubfunctions m k (by omega) j
    have h3 : numSubfunctions (edBalancedFn r) (edBlock m k j) ≤
        q ^ ((spBlockRows S (edBlock m k j) + 1) * (spBlockRows S (edBlock m k j) + 1)) :=
      kw93_neciporuk_block_bound S hS (edBlock m k j)
    have h4 : q ^ ((spBlockRows S (edBlock m k j) + 1) * (spBlockRows S (edBlock m k j) + 1)) ≤
        2 ^ (b * (spBlockRows S (edBlock m k j) + 1) ^ 2) := by
      calc q ^ ((spBlockRows S (edBlock m k j) + 1) * (spBlockRows S (edBlock m k j) + 1))
          ≤ (2 ^ b) ^ ((spBlockRows S (edBlock m k j) + 1) ^ 2) := by
            rw [Nat.pow_two]; exact Nat.pow_le_pow_left (le_of_lt hq_lt) _
        _ = 2 ^ (b * (spBlockRows S (edBlock m k j) + 1) ^ 2) := (Nat.pow_mul 2 b _).symm
    have hpow_le : 2 ^ (r * (m - 1)) ≤ 2 ^ (b * (spBlockRows S (edBlock m k j) + 1) ^ 2) :=
      le_trans h1 (le_trans h2 (le_trans h3 h4))
    by_contra hgt
    push Not at hgt
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    omega
  -- Pigeonhole: some block `j₀` has `m * s_{j₀} ≤ S.size`.
  have hpig : ∃ j₀ : Fin m, m * spBlockRows S (edBlock m k j₀) ≤ S.size := by
    by_contra hall
    push Not at hall
    have hsum_gt : m * S.size < m * ∑ j : Fin m, spBlockRows S (edBlock m k j) := by
      rw [Finset.mul_sum]
      have h1 : m * S.size = ∑ _j : Fin m, S.size := by simp
      rw [h1]
      exact Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun j _ => hall j)
    have hsum_le := sum_spBlockRows_le S (edBlock m k) (edBlock_pairwise_disjoint m k)
    have hmul_le := Nat.mul_le_mul_left m hsum_le
    omega
  obtain ⟨j₀, hj₀⟩ := hpig
  set s0 := spBlockRows S (edBlock m k j₀)
  have hs0_bound : r * (m - 1) ≤ b * (s0 + 1) ^ 2 := hblock_sq j₀
  -- Because `r ≥ 8 * b` and `m ≥ 4`, we have `4 * b < r * (m - 1)`, forcing `s0 ≥ 1`, hence `m ≤ S.size`.
  have hs0_ge1 : 1 ≤ s0 := by
    by_contra h0
    have hs0z : s0 = 0 := by omega
    rw [hs0z] at hs0_bound
    have hm1 : 3 ≤ m - 1 := by omega
    have : 4 * b < r * (m - 1) := by nlinarith
    nlinarith
  have hm_le_S : m ≤ S.size := by
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * s0 := Nat.mul_le_mul_left m hs0_ge1
      _ ≤ S.size := hj₀
  -- Multiply `r * (m - 1) ≤ b * (s0 + 1)^2` by `m^2`:
  -- `m^2 * r * (m - 1) ≤ b * (m * s0 + m)^2 ≤ b * (2 * S.size)^2 = 4 * b * S.size^2`.
  have hmain : m ^ 2 * (r * (m - 1)) ≤ 4 * b * S.size ^ 2 := by
    have hms : m * (s0 + 1) ≤ 2 * S.size := by
      calc m * (s0 + 1) = m * s0 + m := by ring
        _ ≤ S.size + S.size := Nat.add_le_add hj₀ hm_le_S
        _ = 2 * S.size := by ring
    calc m ^ 2 * (r * (m - 1))
        ≤ m ^ 2 * (b * (s0 + 1) ^ 2) := Nat.mul_le_mul_left _ hs0_bound
      _ = b * (m * (s0 + 1)) ^ 2 := by ring
      _ ≤ b * (2 * S.size) ^ 2 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left hms 2)
      _ = 4 * b * S.size ^ 2 := by ring
  -- Compare `n ^ 3 = 8 * r ^ 3 * m ^ 3` against `16 * r ^ 2 * (m ^ 2 * r * (m - 1))`.
  have h2m : m ≤ 2 * (m - 1) := by omega
  have hr_le_log : r ≤ Nat.log 2 n := by
    have h2r_le : 2 ^ r ≤ n := by
      dsimp only [n, edBalancedVars]
      exact Nat.le_mul_of_pos_right (2 ^ r) (by omega)
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      dsimp only [n, edBalancedVars]; positivity)).mpr h2r_le
  have hr2_le : r ^ 2 ≤ (Nat.log 2 n) ^ 2 := Nat.pow_le_pow_left hr_le_log 2
  calc n ^ 3 = (m * (2 * r)) ^ 3 := rfl
    _ = 8 * r ^ 2 * (m ^ 2 * r * m) := by ring
    _ ≤ 8 * r ^ 2 * (m ^ 2 * r * (2 * (m - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2m)
    _ = 16 * r ^ 2 * (m ^ 2 * (r * (m - 1))) := by ring
    _ ≤ 16 * r ^ 2 * (4 * b * S.size ^ 2) := Nat.mul_le_mul_left _ hmain
    _ = (64 * b * S.size ^ 2) * r ^ 2 := by ring
    _ ≤ (64 * b * S.size ^ 2) * (Nat.log 2 n) ^ 2 := Nat.mul_le_mul_left _ hr2_le
    _ = 64 * b * (Nat.log 2 n) ^ 2 * S.size ^ 2 := by ring

/-- **Matching `ModPBP (ZMod p)` Lower Bound Corollary (`kw93_ed_modPBP_neciporuk_lb`):**
Because `modPBPToSP` compiles any `ModPBP (ZMod p) n` into a `SpanProgram (ZMod p) n` of size
`≤ 2 * B.edges.length ≤ 2 * B.size`, every `Mod_p`-branching program computing `edBalancedFn r`
requires size `Ω_p(n^{3/2} / log n)`. -/
theorem kw93_ed_modPBP_neciporuk_lb (p : Nat) [Fact p.Prime] (r : Nat)
    (hr : 8 * (Nat.log 2 p + 1) ≤ r)
    (B : ModPBP (ZMod p) (edBalancedVars r))
    (hB : ∀ x, B.Accepts x ↔ edBalancedFn r x = true) :
    (edBalancedVars r) ^ 3 ≤
      256 * (Nat.log 2 p + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 * B.size ^ 2 := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hr' : 8 * (Nat.log 2 (Fintype.card (ZMod p)) + 1) ≤ r := by rwa [hcard]
  have hsp := modPBPToSP_spec B
  have hcomp : SPComputes (modPBPToSP B) (edBalancedFn r) := fun x => (hsp.2 x).trans (hB x)
  have hlb := kw93_ed_neciporuk_lb (ZMod p) r hr' (modPBPToSP B) hcomp
  rw [hcard] at hlb
  have hsz : (modPBPToSP B).size ≤ 2 * B.size := by
    have he : B.edges.length ≤ B.size := by dsimp [ModPBP.size]; omega
    exact le_trans hsp.1 (Nat.mul_le_mul_left 2 he)
  have hsq : (modPBPToSP B).size ^ 2 ≤ 4 * B.size ^ 2 := by
    calc (modPBPToSP B).size ^ 2 ≤ (2 * B.size) ^ 2 := Nat.pow_le_pow_left hsz 2
      _ = 4 * B.size ^ 2 := by ring
  calc (edBalancedVars r) ^ 3
      ≤ 64 * (Nat.log 2 p + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 * (modPBPToSP B).size ^ 2 := hlb
    _ ≤ 64 * (Nat.log 2 p + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 * (4 * B.size ^ 2) :=
        Nat.mul_le_mul_left _ hsq
    _ = 256 * (Nat.log 2 p + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 * B.size ^ 2 := by ring

/-! ## Section 4: Quadratic Formula / Span Program Upper Bound & `P/poly` Scope Boundary -/

/-- Conjunction of a list of `BoolFormula n`s. -/
def boolFormulaAndList {n : Nat} : List (BoolFormula n) → BoolFormula n
  | [] => .const true
  | φ :: φs => .and φ (boolFormulaAndList φs)

/-- Disjunction of a list of `BoolFormula n`s. -/
def boolFormulaOrList {n : Nat} : List (BoolFormula n) → BoolFormula n
  | [] => .const false
  | φ :: φs => .or φ (boolFormulaOrList φs)

private theorem boolFormulaAndList_eval {n : Nat} (φs : List (BoolFormula n)) (x : Assignment n) :
    (boolFormulaAndList φs).eval x = φs.all (fun φ => φ.eval x) := by
  induction φs with
  | nil => rfl
  | cons φ tl ih => simp [boolFormulaAndList, BoolFormula.eval, ih]

private theorem boolFormulaOrList_eval {n : Nat} (φs : List (BoolFormula n)) (x : Assignment n) :
    (boolFormulaOrList φs).eval x = φs.any (fun φ => φ.eval x) := by
  induction φs with
  | nil => rfl
  | cons φ tl ih => simp [boolFormulaOrList, BoolFormula.eval, ih]

private theorem boolFormulaAndList_leaves_le {n : Nat} (φs : List (BoolFormula n)) (B : Nat)
    (h : ∀ φ ∈ φs, φ.leafCount ≤ B) : (boolFormulaAndList φs).leafCount ≤ φs.length * B := by
  induction φs with
  | nil => simp [boolFormulaAndList, BoolFormula.leafCount]
  | cons φ tl ih =>
      simp only [boolFormulaAndList, BoolFormula.leafCount, List.length_cons]
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))
      nlinarith

private theorem boolFormulaOrList_leaves_le {n : Nat} (φs : List (BoolFormula n)) (B : Nat)
    (h : ∀ φ ∈ φs, φ.leafCount ≤ B) : (boolFormulaOrList φs).leafCount ≤ φs.length * B := by
  induction φs with
  | nil => simp [boolFormulaOrList, BoolFormula.leafCount]
  | cons φ tl ih =>
      simp only [boolFormulaOrList, BoolFormula.leafCount, List.length_cons]
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))
      nlinarith

/-- Explicit `4`-leaf `BoolFormula` testing `x_u ≠ x_v`: `(x_u ∧ ¬x_v) ∨ (¬x_u ∧ x_v)`. -/
def bitNeqFormula {n : Nat} (u v : Fin n) : BoolFormula n :=
  .or (.and (.literal ⟨u, true⟩) (.literal ⟨v, false⟩))
      (.and (.literal ⟨u, false⟩) (.literal ⟨v, true⟩))

private theorem list_all_congr_eq {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Explicit `BoolFormula (m * k)` computing `elemDistinctFn m k` with leaf count `≤ 4 * m ^ 2 * k`. -/
def edBoolFormula (m k : Nat) : BoolFormula (m * k) :=
  boolFormulaAndList <| (List.finRange m).map fun i =>
    boolFormulaAndList <| (List.finRange m).map fun j =>
      if i == j then .const true
      else boolFormulaOrList <| (List.finRange k).map fun t =>
        bitNeqFormula (edCoord i t) (edCoord j t)

/-- Exact specification of `edBoolFormula m k`: leaf count `≤ 4 * m ^ 2 * k` and exact evaluation
equal to `elemDistinctFn m k`. -/
theorem edBoolFormula_spec (m k : Nat) :
    (edBoolFormula m k).leafCount ≤ 4 * m ^ 2 * k ∧
    ∀ x : Assignment (m * k), (edBoolFormula m k).eval x = elemDistinctFn m k x := by
  refine ⟨?_, fun x => ?_⟩
  · unfold edBoolFormula
    have houter := boolFormulaAndList_leaves_le
      ((List.finRange m).map fun i =>
        boolFormulaAndList <| (List.finRange m).map fun j =>
          if i == j then .const true
          else boolFormulaOrList <| (List.finRange k).map fun t =>
            bitNeqFormula (edCoord i t) (edCoord j t))
      (m * (4 * k)) (fun φ hφ => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
        have hinner := boolFormulaAndList_leaves_le
          ((List.finRange m).map fun j =>
            if i == j then .const true
            else boolFormulaOrList <| (List.finRange k).map fun t =>
              bitNeqFormula (edCoord i t) (edCoord j t))
          (4 * k) (fun ψ hψ => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
            by_cases hij : (i == j) = true
            · simp [hij, BoolFormula.leafCount]
            · have hijf : (i == j) = false := Bool.eq_false_iff.mpr hij
              simp only [hijf, Bool.false_eq_true, ↓reduceIte]
              have hor := boolFormulaOrList_leaves_le
                ((List.finRange k).map fun t =>
                  bitNeqFormula (edCoord i t) (edCoord j t)) 4
                (fun χ hχ => by
                  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hχ
                  simp [bitNeqFormula, BoolFormula.leafCount])
              simpa [Nat.mul_comm] using hor)
        simpa using hinner)
    have hlen : ((List.finRange m).map fun i =>
        boolFormulaAndList <| (List.finRange m).map fun j =>
          if i == j then .const true
          else boolFormulaOrList <| (List.finRange k).map fun t =>
            bitNeqFormula (edCoord i t) (edCoord j t)).length = m := by
      simp
    rw [hlen] at houter
    calc (edBoolFormula m k).leafCount ≤ m * (m * (4 * k)) := houter
      _ = 4 * m ^ 2 * k := by ring
  · unfold edBoolFormula elemDistinctFn
    rw [boolFormulaAndList_eval, List.all_map]
    refine list_all_congr_eq (List.finRange m) _ _ fun i _ => ?_
    dsimp only [Function.comp_def]
    rw [boolFormulaAndList_eval, List.all_map]
    refine list_all_congr_eq (List.finRange m) _ _ fun j _ => ?_
    dsimp only [Function.comp_def]
    by_cases hij : (i == j) = true
    · simp [hij, BoolFormula.eval]
    · have hijf : (i == j) = false := Bool.eq_false_iff.mpr hij
      simp only [hijf, Bool.false_eq_true, ↓reduceIte]
      rw [boolFormulaOrList_eval, List.any_map]
      cases hall : (List.finRange k).all fun t => edBlockBits x i t == edBlockBits x j t with
      | true =>
          simp only [Bool.not_true]
          cases hany : (List.finRange k).any ((fun φ => φ.eval x) ∘ fun t =>
              bitNeqFormula (edCoord i t) (edCoord j t)) with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨t, htmem, htev⟩ := List.any_eq_true.mp hany
              have hteq := beq_iff_eq.mp (List.all_eq_true.mp hall t htmem)
              dsimp only [Function.comp_def, bitNeqFormula, BoolFormula.eval, Lit.eval] at htev
              dsimp only [edBlockBits] at hteq
              rw [hteq] at htev
              cases x (edCoord j t) <;> simp at htev
      | false =>
          simp only [Bool.not_false]
          have hex : ∃ t ∈ List.finRange k, edBlockBits x i t ≠ edBlockBits x j t := by
            by_contra hno
            push Not at hno
            have ht : ((List.finRange k).all fun t => edBlockBits x i t == edBlockBits x j t) = true :=
              List.all_eq_true.mpr fun t ht => beq_iff_eq.mpr (hno t ht)
            rw [ht] at hall; cases hall
          obtain ⟨t, htmem, htne⟩ := hex
          refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
          dsimp only [Function.comp_def, bitNeqFormula, BoolFormula.eval, Lit.eval]
          dsimp only [edBlockBits] at htne
          cases h1 : x (edCoord i t) <;> cases h2 : x (edCoord j t)
          · exact absurd (h1.trans h2.symm) htne
          · simp
          · simp
          · exact absurd (h1.trans h2.symm) htne

/-- **Quadratic Span Program Upper Bound for Element Distinctness (`ed_sp_quadratic_ub`):**
Over EVERY field `F` (finite or infinite), `elemDistinctFn m k` is computed by a `SpanProgram F`
of size `≤ 4 * m ^ 2 * k` (hence `≤ 4 * n ^ 2` for `n = m * k`, placing `ED_n` inside
`SP_F(O(n²)) ⊆ Mod_p L / poly ⊆ P / poly`). -/
theorem ed_sp_quadratic_ub (F : Type) [Field F] (m k : Nat) :
    ∃ S : SpanProgram F (m * k),
      S.size ≤ 4 * m ^ 2 * k ∧ SPComputes S (elemDistinctFn m k) := by
  have hf := edBoolFormula_spec m k
  have hsp := compileBoolFormulaToSP_spec F (edBoolFormula m k)
  refine ⟨compileBoolFormulaToSP F (edBoolFormula m k), le_trans hsp.1 hf.1, fun x => ?_⟩
  rw [hsp.2 x, hf.2 x]

/-- **Unified `Ω(n^{3/2} / log n)` Lower Bound & `O(n²)` Upper Bound on `minSPSize`
(`kw93_ed_minSPSize_sandwich`):**
For every finite field `F` and every `r ≥ 8 * (Nat.log 2 |F| + 1)`, with `n = edBalancedVars r`:
1. `n ^ 3 ≤ 64 * (Nat.log 2 |F| + 1) * (Nat.log 2 n) ^ 2 * (minSPSize F (edBalancedFn r)) ^ 2`
   (unconditional `Ω_F(n^{3/2} / log n)` lower bound);
2. `minSPSize F (edBalancedFn r) ≤ 4 * n ^ 2`
   (polynomial upper bound, showing that Nečiporuk lower bounds on `ED_n` stay strictly below
   superpolynomial `P/poly` separation — which faces the Razborov–Rudich natural proofs barrier). -/
theorem kw93_ed_minSPSize_sandwich (F : Type) [Field F] [Fintype F] (r : Nat)
    (hr : 8 * (Nat.log 2 (Fintype.card F) + 1) ≤ r) :
    (edBalancedVars r) ^ 3 ≤
      64 * (Nat.log 2 (Fintype.card F) + 1) * (Nat.log 2 (edBalancedVars r)) ^ 2 *
        (minSPSize F (edBalancedFn r)) ^ 2 ∧
    minSPSize F (edBalancedFn r) ≤ 4 * (edBalancedVars r) ^ 2 := by
  obtain ⟨S₀, hS₀sz, hS₀comp⟩ := ed_sp_quadratic_ub F (2 ^ r) (2 * r)
  have hne : ∃ s, SPSizeLE F (edBalancedFn r) s := ⟨S₀.size, S₀, hS₀comp, le_rfl⟩
  have hmin_mem : SPSizeLE F (edBalancedFn r) (minSPSize F (edBalancedFn r)) :=
    Nat.sInf_mem hne
  obtain ⟨Smin, hSmin_comp, hSmin_sz⟩ := hmin_mem
  have hlb := kw93_ed_neciporuk_lb F r hr Smin hSmin_comp
  refine ⟨le_trans hlb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSmin_sz 2)), ?_⟩
  have hub_n : 4 * (2 ^ r) ^ 2 * (2 * r) ≤ 4 * (edBalancedVars r) ^ 2 := by
    dsimp only [edBalancedVars]
    have h1 : 1 ≤ 2 * r := by omega
    calc 4 * (2 ^ r) ^ 2 * (2 * r)
        = (4 * (2 ^ r) ^ 2 * (2 * r)) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 * (2 ^ r) ^ 2 * (2 * r)) * (2 * r) := Nat.mul_le_mul_left _ h1
      _ = 4 * (2 ^ r * (2 * r)) ^ 2 := by ring
  exact le_trans (minSPSize_le_of_computes S₀ hS₀comp) (le_trans hS₀sz hub_n)

end PNP.KarchmerWigderson93NeciporukEDLowerBound
