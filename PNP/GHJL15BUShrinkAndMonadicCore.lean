/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHJL15TreeGrammarCore

/-!
# `TreeBiSection`, Sharp DAG Separations, and `BU-Shrink` (`GHJL 2015`)

This module builds on `PNP.GHJL15TreeGrammarCore` to formalize the algorithmic and structural
combinatorial results of Ganardi, Hucke, Jeż, Lohrey, and Noeth (*FSTTCS 2014* / *JCSS* 2017,
`arXiv:1407.4286v3`), strictly in the `0`-BB combinatorial setting (excluding logspace, pointer-RAM,
and `coRP` PIT statements):

1. **`TreeBiSection` (`Corollary 14`, `Theorem 15`, & `Example 7` witness):**
   - Executable modified derivation tree builder `treeBiSectionDeriv` and minimal-DAG compacted
     `CNFTSLP` construction for binary trees (`r = 2`, max rank `≤ 3`, `O(n / log_σ n)` size,
     `O(log n)` depth) and general bounded-rank trees (`r ≥ 1`, max rank `≤ r + 1`,
     `O(n * log(σ + r) * r * log r / log n)` size, `O(r * log n)` depth).
2. **Sharp DAG Separation Families (`Theorems 11 & 13`):**
   - Explicit ranked tree families over `{a, b, c}` (`a ∈ F_0, b ∈ F_1, c ∈ F_2`) proving that
     logarithmic depth alone does not yield sublinear DAG size (`|t_n| = Θ(n)`, `depth = Θ(log n)`,
     `dagSize ≥ n`), and that even hereditary logarithmic depth (`depth(s) = O(log |s|)` for every
     subtree `s`) leaves minimal DAG size `Ω(n log log n / log n)`.
3. **`BU-Shrink` (`Lemma 18`, `Theorem 19`, & combinatorial `Theorem 20`):**
   - Bottom-up pattern-tree contraction `buShrinkPass`, pure-`ℕ` proof of
     `k * (|t_p| - 2) ≤ 4 * r * n` (`Lemma 18`), pattern-forest DAG + start-rule size bound
     `O(n * r * log(σ + r) / log n)` (`Theorem 19`), and combinatorial `BU-Shrink + TreeBiSection`
     CNF TSLP construction via `spliceDeriv` (`Theorem 20`), removing `Theorem 15`'s `log r`
     factor while maintaining `O(r * log n)` depth.

The companion module `PNP.GHJL15NoncommCircuitTheorem` builds directly on `Corollary 14` here to
formalize Section 7 of the paper: the full rank-`≤ 3` monadic TSLP reduction (`Lemma 21`),
bilinear noncommutative circuit compilation (`Lemma 22`), and the main `O(n log m / log n)`
formula-to-circuit theorem (`Theorem 23`) over arbitrary semirings. -/

set_option autoImplicit false

namespace PNP.GHJL15BUShrinkAndMonadicCore

open scoped BigOperators
open PNP.GHJL15TreeGrammarCore

/-! ## Section 1: `TreeBiSection` (`Corollary 14` and `Theorem 15`) -/

/-- Fuel-bounded structural `TreeBiSection` modified derivation tree builder `D_t^*`
(GHJL15 Section 5.1/5.5). -/
def treeBiSectionDerivFuel {α : Type} : Nat → Nat → RTree α → FullBinTree (DerivLabel α)
  | 0, _, .param _ => .leaf (.slot 0)
  | 0, _, .node f cs => .leaf (.term f cs.length)
  | _ + 1, _, .param _ => .leaf (.slot 0)
  | fuel + 1, r, .node f cs =>
    if 2 ≤ (RTree.node f cs).size then
      let res :=
        if (RTree.node f cs).rank ≤ r then findBalancedSplitGo (RTree.node f cs).size (.node f cs)
        else findMinimalRankGe2 (.node f cs)
      .branch (.slot res.1.slot)
        (treeBiSectionDerivFuel fuel r res.1.toTop)
        (treeBiSectionDerivFuel fuel r res.2.renumberParams)
    else .leaf (.term f cs.length)

/-- Executable `TreeBiSection` modified derivation tree builder `D_t^*` (GHJL15 Section 5.1/5.5). -/
def treeBiSectionDeriv {α : Type} (r : Nat) (t : RTree α) : FullBinTree (DerivLabel α) :=
  treeBiSectionDerivFuel t.size r t

/-- Every valid pattern of `size = 1` has the exact form `node f (range a |>.map param)`. -/
theorem eq_term_of_size_one_valid {α : Type} {t : RTree α}
    (hv : t.IsValid) (hsz : t.size = 1) :
    ∃ f a, t = .node f ((List.range a).map RTree.param) := by
  cases t with
  | param _ => simp [RTree.size] at hsz
  | node f cs =>
    have hcs0 : RTree.size.sizeList cs = 0 := by simp [RTree.size] at hsz; omega
    have hall : ∀ c ∈ cs, ∃ j, c = .param j := by
      clear hv hsz
      induction cs with
      | nil => intro c hc; cases hc
      | cons x xs ih =>
        simp only [RTree.size.sizeList, Nat.add_eq_zero_iff] at hcs0
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hxs
        · cases c with
          | param j => exact ⟨j, rfl⟩
          | node _ _ => simp [RTree.size] at hcs0
        · exact ih hcs0.2 c hxs
    have hmap : cs = (RTree.paramList.paramListList cs).map RTree.param := by
      clear hv hsz hcs0
      induction cs with
      | nil => rfl
      | cons x xs ih =>
        rcases hall x (by simp) with ⟨j, rfl⟩
        have ih' := ih (fun c hc => hall c (by simp [hc]))
        simp only [RTree.paramList.paramListList, RTree.paramList, List.cons_append,
          List.nil_append, List.map_cons]
        congr 1
    refine ⟨f, cs.length, ?_⟩
    have hpl : RTree.paramList.paramListList cs = List.range cs.length := by
      have hlen : (RTree.paramList.paramListList cs).length = cs.length := by
        simpa using congrArg List.length hmap.symm
      simpa [RTree.IsValid, RTree.rank, RTree.paramList, hlen] using hv
    conv_lhs => rw [hmap, hpl]

/-- Master inductive invariant of `treeBiSectionDerivFuel`: exact evaluation, leaf count, rank
bound, `(2r + 3)`-balance, label set, and geometric depth shrinkage every `2` levels. -/
theorem treeBiSectionDerivFuel_spec {α : Type} [DecidableEq α]
    (r : Nat) (hr : 1 ≤ r) (arity : α → Nat) :
    ∀ (fuel : Nat) (t : RTree α),
      t.size ≤ fuel →
      t.IsValid → 1 ≤ t.size → t.maxArity ≤ r → t.rank ≤ r + 1 → t.IsRanked arity →
      let D := treeBiSectionDerivFuel fuel r t
      IsValidDeriv D ∧
      evalDeriv D = t ∧
      D.leafCount = t.size ∧
      D.WeaklyBalanced (2 * r + 3) ∧
      (t.rank ≤ r → 2 ≤ t.size → D.NodeBalanced (2 * r + 3)) ∧
      (∀ s ∈ D.subtrees, (evalDeriv s).rank ≤ r + 1) ∧
      D.labels ⊆ t.labels.image (fun f => DerivLabel.term f (arity f)) ∪
        (Finset.range (r + 1)).image DerivLabel.slot ∧
      (2 * r + 4) ^ (if t.rank ≤ r then (D.depth + 1) / 2 else D.depth / 2) ≤
        (2 * r + 3) ^ (if t.rank ≤ r then (D.depth + 1) / 2 else D.depth / 2) * t.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro t hle _ hpos; omega
  | succ fuel ih =>
    intro t hle hv hpos hma hrk hran
    cases t with
    | param _ => simp only [RTree.size] at hpos; omega
    | node f cs =>
      by_cases h2 : 2 ≤ (RTree.node f cs).size
      · have hsplit_props :
            let res := if (RTree.node f cs).rank ≤ r
              then findBalancedSplitGo (RTree.node f cs).size (.node f cs)
              else findMinimalRankGe2 (.node f cs)
            res.1 ≠ .hole ∧
            res.1.fill res.2 = .node f cs ∧
            1 ≤ res.1.toTop.size ∧
            1 ≤ res.2.renumberParams.size ∧
            res.1.toTop.size + res.2.renumberParams.size = (RTree.node f cs).size ∧
            res.1.toTop.rank ≤ r + 1 ∧
            res.2.renumberParams.rank ≤ r ∧
            (¬ (RTree.node f cs).rank ≤ r → res.1.toTop.rank ≤ r) ∧
            ((RTree.node f cs).rank ≤ r →
              (2 * r + 4) * res.1.toTop.size ≤ (2 * r + 3) * (RTree.node f cs).size ∧
              (2 * r + 4) * res.2.renumberParams.size ≤ (2 * r + 3) * (RTree.node f cs).size ∧
              res.1.toTop.size ≤ (2 * r + 3) * res.2.renumberParams.size ∧
              res.2.renumberParams.size ≤ (2 * r + 3) * res.1.toTop.size) := by
          dsimp only
          split_ifs with hle
          · rcases ghjl15_lemma6_balanced_split hr (.node f cs) h2 hma with
              ⟨hne, hfill, hts, hss, hadd, hlb, hub⟩
            have hren := RTree.renumberParams_isValid
              (findBalancedSplitGo (RTree.node f cs).size (.node f cs)).2
            have hrks :=
              ((findBalancedSplitGo (RTree.node f cs).size (.node f cs)).1.rank_spec
                (findBalancedSplitGo (RTree.node f cs).size (.node f cs)).2).2
            rw [hfill] at hrks
            have htop_rk_pos :
                1 ≤ (findBalancedSplitGo (RTree.node f cs).size (.node f cs)).1.toTop.rank := by
              have := ((findBalancedSplitGo (RTree.node f cs).size (.node f cs)).1.rank_spec
                (findBalancedSplitGo (RTree.node f cs).size (.node f cs)).2).1
              omega
            refine ⟨hne, hfill, hts, by rw [hren.2.2.1]; exact hss, by rw [hren.2.2.1]; exact hadd,
              by omega, by rw [hren.2.1]; omega, fun h => absurd hle h, fun _ => ?_⟩
            rw [hren.2.2.1]
            refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
          · have hrk_eq : (RTree.node f cs).rank = r + 1 := by omega
            rcases ruzzo_rank_reduce_split hr (.node f cs) hrk_eq hma with
              ⟨hne, hfill, hts, hss, hadd, htr, hsr⟩
            have hren := RTree.renumberParams_isValid (findMinimalRankGe2 (.node f cs)).2
            refine ⟨hne, hfill, hts, by rw [hren.2.2.1]; exact hss, by rw [hren.2.2.1]; exact hadd,
              by omega, by rw [hren.2.1]; exact hsr, fun _ => htr, fun h => absurd h hle⟩
        set res := if (RTree.node f cs).rank ≤ r
          then findBalancedSplitGo (RTree.node f cs).size (.node f cs)
          else findMinimalRankGe2 (.node f cs)
        rcases hsplit_props with ⟨hne, hfill, hts, hss, hadd, htr, hsr, hred, hbal⟩
        have hlt_pair : res.1.toTop.size < (RTree.node f cs).size ∧
            res.2.renumberParams.size < (RTree.node f cs).size := ⟨by omega, by omega⟩
        have htop_v := (RTree.renumberParams_isValid (res.1.fill (.param 0))).1
        have hsub_v := (RTree.renumberParams_isValid res.2).1
        have hma_both := PatCtx.maxArity_le (r := r) res.1 res.2 (by rw [hfill]; exact hma)
        have hran_both := PatCtx.isRanked_split arity res.1 res.2 (by rw [hfill]; exact hran)
        have hlab_both := PatCtx.labels_subset res.1 res.2
        rw [hfill] at hlab_both
        have hren_ma : res.2.renumberParams.maxArity ≤ r := by
          rw [(RTree.renumberParams_isValid res.2).2.2.2]; exact hma_both.2
        have hren_ran : res.2.renumberParams.IsRanked arity :=
          RTree.renumberFrom_isRanked arity res.2 0 hran_both.2
        have hren_lab : res.2.renumberParams.labels ⊆ (RTree.node f cs).labels := by
          rw [RTree.renumberParams, RTree.renumberFrom_labels]; exact hlab_both.2
        rcases ih res.1.toTop (by omega) htop_v hts hma_both.1 htr
          hran_both.1 with ⟨hvl, hevl, hlcl, hwbl, hnbl, hsubl, hlabl, hdepl⟩
        rcases ih res.2.renumberParams (by omega) hsub_v hss hren_ma
          (by omega) hren_ran with ⟨hvr, hevr, hlcr, hwbr, hnbr, hsubr, hlabr, hdepr⟩
        have hD_eq : treeBiSectionDerivFuel (fuel + 1) r (.node f cs) =
            .branch (.slot res.1.slot) (treeBiSectionDerivFuel fuel r res.1.toTop)
              (treeBiSectionDerivFuel fuel r res.2.renumberParams) := by
          simp [treeBiSectionDerivFuel, h2, res]
        rw [hD_eq]
        have hslot_lt : res.1.slot < (evalDeriv (treeBiSectionDerivFuel fuel r res.1.toTop)).rank := by
          rw [hevl]; exact (res.1.rank_spec res.2).1
        have hev_all : evalDeriv (.branch (.slot res.1.slot)
            (treeBiSectionDerivFuel fuel r res.1.toTop)
            (treeBiSectionDerivFuel fuel r res.2.renumberParams)) =
            .node f cs := by
          simp only [evalDeriv, hevl, hevr]
          rw [← hfill]
          exact PatCtx.composeAt_toTop_of_valid (by rw [hfill]; exact hv)
        have hnb_self : (RTree.node f cs).rank ≤ r → 2 ≤ (RTree.node f cs).size →
            FullBinTree.NodeBalanced (2 * r + 3) (.branch (.slot res.1.slot)
              (treeBiSectionDerivFuel fuel r res.1.toTop)
              (treeBiSectionDerivFuel fuel r res.2.renumberParams)) := by
          intro hle _
          rcases hbal hle with ⟨_, _, h1, h2⟩
          simp only [FullBinTree.NodeBalanced, hlcl, hlcr]
          exact ⟨h2, h1⟩
        refine ⟨⟨hvl, hvr, hslot_lt⟩, hev_all, by simp [FullBinTree.leafCount, hlcl, hlcr, hadd],
          ?_, hnb_self, ?_, ?_, ?_⟩
        · refine ⟨⟨?_, ?_⟩, hwbl, hwbr⟩
          · cases htl : treeBiSectionDerivFuel fuel r res.1.toTop with
            | leaf _ => trivial
            | branch _ bl br =>
              by_cases hle : (RTree.node f cs).rank ≤ r
              · exact Or.inl (by rw [← htl]; exact hnb_self hle h2)
              · refine Or.inr ?_
                have hszl : 2 ≤ res.1.toTop.size := by
                  rw [← hlcl, htl]; simp only [FullBinTree.leafCount]
                  have := bl.leafCount_pos
                  have := br.leafCount_pos
                  omega
                rw [← htl]; exact hnbl (hred hle) hszl
          · cases htr' : treeBiSectionDerivFuel fuel r res.2.renumberParams with
            | leaf _ => trivial
            | branch _ bl br =>
              refine Or.inr ?_
              have hszr : 2 ≤ res.2.renumberParams.size := by
                rw [← hlcr, htr']; simp only [FullBinTree.leafCount]
                have := bl.leafCount_pos
                have := br.leafCount_pos
                omega
              rw [← htr']; exact hnbr hsr hszr
        · intro s hs
          simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
          rcases hs with rfl | hsl | hsr'
          · rw [hev_all]; exact hrk
          · exact hsubl s hsl
          · exact hsubr s hsr'
        · intro lbl hlbl
          simp only [FullBinTree.labels, Finset.mem_insert, Finset.mem_union] at hlbl
          rcases hlbl with rfl | hll | hlr
          · apply Finset.mem_union_right
            rw [Finset.mem_image]
            refine ⟨res.1.slot, Finset.mem_range.mpr ?_, rfl⟩
            have := (res.1.rank_spec res.2).1; omega
          · have hmem := hlabl hll
            simp only [Finset.mem_union, Finset.mem_image] at hmem ⊢
            rcases hmem with ⟨a, ha, rfl⟩ | hslotm
            · exact Or.inl ⟨a, hlab_both.1 ha, rfl⟩
            · exact Or.inr hslotm
          · have hmem := hlabr hlr
            simp only [Finset.mem_union, Finset.mem_image] at hmem ⊢
            rcases hmem with ⟨a, ha, rfl⟩ | hslotm
            · exact Or.inl ⟨a, hren_lab ha, rfl⟩
            · exact Or.inr hslotm
        · set Dl := treeBiSectionDerivFuel fuel r res.1.toTop
          set Dr := treeBiSectionDerivFuel fuel r res.2.renumberParams
          simp only [FullBinTree.depth]
          have hpow_mono : ∀ {a b : Nat}, a ≤ b →
              (2 * r + 4) ^ a * (2 * r + 3) ^ b ≤ (2 * r + 4) ^ b * (2 * r + 3) ^ a := by
            intro a b hab
            have hsplit : b = a + (b - a) := by omega
            rw [hsplit, Nat.pow_add, Nat.pow_add]
            have hle_p : (2 * r + 3) ^ (b - a) ≤ (2 * r + 4) ^ (b - a) :=
              Nat.pow_le_pow_left (by omega) _
            calc
              (2 * r + 4) ^ a * ((2 * r + 3) ^ a * (2 * r + 3) ^ (b - a))
                  = ((2 * r + 4) ^ a * (2 * r + 3) ^ a) * (2 * r + 3) ^ (b - a) := by ring
              _ ≤ ((2 * r + 4) ^ a * (2 * r + 3) ^ a) * (2 * r + 4) ^ (b - a) :=
                  Nat.mul_le_mul_left _ hle_p
              _ = (2 * r + 4) ^ a * (2 * r + 4) ^ (b - a) * (2 * r + 3) ^ a := by ring
          have hstep_from : ∀ (c : RTree α) (e_c e_p : Nat),
              (2 * r + 4) ^ e_c ≤ (2 * r + 3) ^ e_c * c.size →
              (2 * r + 4) * c.size ≤ (2 * r + 3) * (RTree.node f cs).size →
              e_p ≤ e_c + 1 →
              (2 * r + 4) ^ e_p ≤ (2 * r + 3) ^ e_p * (RTree.node f cs).size := by
            intro c e_c e_p hec hshrink hep
            have h1 : (2 * r + 4) ^ (e_c + 1) ≤
                (2 * r + 3) ^ (e_c + 1) * (RTree.node f cs).size := by
              calc
                (2 * r + 4) ^ (e_c + 1)
                    = (2 * r + 4) * (2 * r + 4) ^ e_c := by rw [pow_succ']
                _ ≤ (2 * r + 4) * ((2 * r + 3) ^ e_c * c.size) := Nat.mul_le_mul_left _ hec
                _ = (2 * r + 3) ^ e_c * ((2 * r + 4) * c.size) := by ring
                _ ≤ (2 * r + 3) ^ e_c * ((2 * r + 3) * (RTree.node f cs).size) :=
                    Nat.mul_le_mul_left _ hshrink
                _ = (2 * r + 3) ^ (e_c + 1) * (RTree.node f cs).size := by rw [pow_succ']; ring
            have hpm := hpow_mono hep
            have hmul : (2 * r + 3) ^ (e_c + 1) * (2 * r + 4) ^ e_p ≤
                (2 * r + 3) ^ (e_c + 1) * ((2 * r + 3) ^ e_p * (RTree.node f cs).size) := by
              calc
                (2 * r + 3) ^ (e_c + 1) * (2 * r + 4) ^ e_p
                    = (2 * r + 4) ^ e_p * (2 * r + 3) ^ (e_c + 1) := by ring
                _ ≤ (2 * r + 4) ^ (e_c + 1) * (2 * r + 3) ^ e_p := hpm
                _ ≤ ((2 * r + 3) ^ (e_c + 1) * (RTree.node f cs).size) * (2 * r + 3) ^ e_p :=
                    Nat.mul_le_mul_right _ h1
                _ = (2 * r + 3) ^ (e_c + 1) * ((2 * r + 3) ^ e_p * (RTree.node f cs).size) := by
                    ring
            exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
          by_cases hle : (RTree.node f cs).rank ≤ r
          · simp only [hle, ↓reduceIte]
            rcases hbal hle with ⟨hsh1, hsh2, _, _⟩
            by_cases hlr_cmp : Dr.depth ≤ Dl.depth
            · rw [Nat.max_eq_left hlr_cmp]
              have hdl : (2 * r + 4) ^ (Dl.depth / 2) ≤
                  (2 * r + 3) ^ (Dl.depth / 2) * res.1.toTop.size := by
                split_ifs at hdepl with htl
                · have hpm := hpow_mono (show Dl.depth / 2 ≤ (Dl.depth + 1) / 2 by omega)
                  have hm : (2 * r + 3) ^ ((Dl.depth + 1) / 2) * (2 * r + 4) ^ (Dl.depth / 2) ≤
                      (2 * r + 3) ^ ((Dl.depth + 1) / 2) *
                        ((2 * r + 3) ^ (Dl.depth / 2) * res.1.toTop.size) := by
                    calc
                      (2 * r + 3) ^ ((Dl.depth + 1) / 2) * (2 * r + 4) ^ (Dl.depth / 2)
                          = (2 * r + 4) ^ (Dl.depth / 2) * (2 * r + 3) ^ ((Dl.depth + 1) / 2) := by
                            ring
                      _ ≤ (2 * r + 4) ^ ((Dl.depth + 1) / 2) * (2 * r + 3) ^ (Dl.depth / 2) := hpm
                      _ ≤ ((2 * r + 3) ^ ((Dl.depth + 1) / 2) * res.1.toTop.size) *
                            (2 * r + 3) ^ (Dl.depth / 2) := Nat.mul_le_mul_right _ hdepl
                      _ = (2 * r + 3) ^ ((Dl.depth + 1) / 2) *
                            ((2 * r + 3) ^ (Dl.depth / 2) * res.1.toTop.size) := by ring
                  exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos (by omega))
                · exact hdepl
              exact hstep_from res.1.toTop (Dl.depth / 2) ((Dl.depth + 1 + 1) / 2) hdl hsh1
                (by omega)
            · rw [Nat.max_eq_right (by omega)]
              simp only [hsr, ↓reduceIte] at hdepr
              exact hstep_from res.2.renumberParams ((Dr.depth + 1) / 2) ((Dr.depth + 1 + 1) / 2)
                hdepr hsh2 (by omega)
          · simp only [hle, ↓reduceIte]
            have htr' := hred hle
            simp only [htr', ↓reduceIte] at hdepl
            simp only [hsr, ↓reduceIte] at hdepr
            by_cases hlr_cmp : Dr.depth ≤ Dl.depth
            · rw [Nat.max_eq_left hlr_cmp]
              exact le_trans hdepl (Nat.mul_le_mul_left _ (by omega))
            · rw [Nat.max_eq_right (by omega)]
              exact le_trans hdepr (Nat.mul_le_mul_left _ (by omega))
      · have hsz1 : (RTree.node f cs).size = 1 := by omega
        rcases eq_term_of_size_one_valid hv hsz1 with ⟨f', a, heq⟩
        injection heq with hf hcs_eq
        subst hf
        have hD_eq : treeBiSectionDerivFuel (fuel + 1) r (.node f cs) =
            .leaf (.term f cs.length) := by
          simp [treeBiSectionDerivFuel, h2]
        rw [hD_eq]
        have hlen_a : cs.length = a := by rw [hcs_eq]; simp
        have harity : cs.length = arity f := hran.1
        refine ⟨trivial, ?_, by simp [FullBinTree.leafCount, hsz1], trivial,
          fun _ h2' => absurd h2' h2, ?_, ?_, ?_⟩
        · simp [evalDeriv, hcs_eq]
        · intro s hs
          simp only [FullBinTree.subtrees, Finset.mem_singleton] at hs
          subst hs
          have hev1 : evalDeriv (.leaf (.term f cs.length)) = .node f cs := by
            simp [evalDeriv, hcs_eq]
          rw [hev1]; exact hrk
        · intro lbl hlbl
          simp only [FullBinTree.labels, Finset.mem_singleton] at hlbl
          subst hlbl
          apply Finset.mem_union_left
          rw [Finset.mem_image]
          exact ⟨f, by simp [RTree.labels], by rw [harity]⟩
        · split_ifs <;> simp [FullBinTree.depth, hsz1]

/-- Master inductive invariant of `treeBiSectionDeriv`: exact evaluation, leaf count, rank bound,
`(2r + 3)`-balance, label set, and geometric depth shrinkage every `2` levels. -/
theorem treeBiSectionDeriv_spec {α : Type} [DecidableEq α]
    (r : Nat) (hr : 1 ≤ r) (arity : α → Nat) (t : RTree α)
    (hv : t.IsValid) (hpos : 1 ≤ t.size) (hma : t.maxArity ≤ r) (hrk : t.rank ≤ r + 1)
    (hran : t.IsRanked arity) :
    let D := treeBiSectionDeriv r t
    IsValidDeriv D ∧
    evalDeriv D = t ∧
    D.leafCount = t.size ∧
    D.WeaklyBalanced (2 * r + 3) ∧
    (t.rank ≤ r → 2 ≤ t.size → D.NodeBalanced (2 * r + 3)) ∧
    (∀ s ∈ D.subtrees, (evalDeriv s).rank ≤ r + 1) ∧
    D.labels ⊆ t.labels.image (fun f => DerivLabel.term f (arity f)) ∪
      (Finset.range (r + 1)).image DerivLabel.slot ∧
    (2 * r + 4) ^ (if t.rank ≤ r then (D.depth + 1) / 2 else D.depth / 2) ≤
      (2 * r + 3) ^ (if t.rank ≤ r then (D.depth + 1) / 2 else D.depth / 2) * t.size :=
  treeBiSectionDerivFuel_spec r hr arity t.size t (Nat.le_refl _) hv hpos hma hrk hran

/-- Pure-`ℕ` depth bound from geometric shrinkage: if `(M + 1) ^ (d / 2) ≤ M ^ (d / 2) * n`
and `2 * M ^ s ≤ (M + 1) ^ s`, then `d ≤ 2 * s * (Nat.log 2 n + 1) + 1`. -/
theorem depth_le_of_geom_shrink {M s d n : Nat} (hM : 1 ≤ M) (_hn : 1 ≤ n)
    (hstep : 2 * M ^ s ≤ (M + 1) ^ s)
    (hshrink : (M + 1) ^ (d / 2) ≤ M ^ (d / 2) * n) :
    d ≤ 2 * s * (Nat.log 2 n + 1) + 1 := by
  by_contra hgt
  set k := Nat.log 2 n + 1
  have hge : s * k ≤ d / 2 := by
    have h2 : 2 * (s * k) ≤ d := by nlinarith
    omega
  have hpow : 2 ^ k * M ^ (s * k) ≤ (M + 1) ^ (s * k) := by
    have h1 := Nat.pow_le_pow_left hstep k
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    exact h1
  have hmono : (M + 1) ^ (s * k) * M ^ (d / 2) ≤ (M + 1) ^ (d / 2) * M ^ (s * k) := by
    have hsp : d / 2 = s * k + (d / 2 - s * k) := by omega
    rw [hsp, Nat.pow_add, Nat.pow_add]
    have hle : M ^ (d / 2 - s * k) ≤ (M + 1) ^ (d / 2 - s * k) :=
      Nat.pow_le_pow_left (by omega) _
    calc
      (M + 1) ^ (s * k) * (M ^ (s * k) * M ^ (d / 2 - s * k))
          = ((M + 1) ^ (s * k) * M ^ (s * k)) * M ^ (d / 2 - s * k) := by ring
      _ ≤ ((M + 1) ^ (s * k) * M ^ (s * k)) * (M + 1) ^ (d / 2 - s * k) :=
          Nat.mul_le_mul_left _ hle
      _ = (M + 1) ^ (s * k) * (M + 1) ^ (d / 2 - s * k) * M ^ (s * k) := by ring
  have hmul : (M ^ (s * k) * M ^ (d / 2)) * 2 ^ k ≤ (M ^ (s * k) * M ^ (d / 2)) * n := by
    calc
      (M ^ (s * k) * M ^ (d / 2)) * 2 ^ k
          = (2 ^ k * M ^ (s * k)) * M ^ (d / 2) := by ring
      _ ≤ (M + 1) ^ (s * k) * M ^ (d / 2) := Nat.mul_le_mul_right _ hpow
      _ ≤ (M + 1) ^ (d / 2) * M ^ (s * k) := hmono
      _ ≤ (M ^ (d / 2) * n) * M ^ (s * k) := Nat.mul_le_mul_right _ hshrink
      _ = (M ^ (s * k) * M ^ (d / 2)) * n := by ring
  have hpos : 0 < M ^ (s * k) * M ^ (d / 2) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h2k : 2 ^ k ≤ n := Nat.le_of_mul_le_mul_left hmul hpos
  have hlt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  omega

/-- Sharp `M = 7` doubling constant: `2 * 7 ^ 6 ≤ 8 ^ 6`. -/
theorem two_mul_seven_pow_six : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide

/-- Helper: drop `(d + 1) / 2` to `d / 2` in geometric shrinkage bounds. -/
theorem geom_shrink_half_of_succ_half {M d n : Nat} (hM : 1 ≤ M)
    (h : (M + 1) ^ ((d + 1) / 2) ≤ M ^ ((d + 1) / 2) * n) :
    (M + 1) ^ (d / 2) ≤ M ^ (d / 2) * n := by
  have hsp : (d + 1) / 2 = d / 2 + ((d + 1) / 2 - d / 2) := by omega
  have hpm : (M + 1) ^ (d / 2) * M ^ ((d + 1) / 2) ≤
      (M + 1) ^ ((d + 1) / 2) * M ^ (d / 2) := by
    rw [hsp, Nat.pow_add, Nat.pow_add]
    have hle : M ^ ((d + 1) / 2 - d / 2) ≤ (M + 1) ^ ((d + 1) / 2 - d / 2) :=
      Nat.pow_le_pow_left (by omega) _
    calc
      (M + 1) ^ (d / 2) * (M ^ (d / 2) * M ^ ((d + 1) / 2 - d / 2))
          = ((M + 1) ^ (d / 2) * M ^ (d / 2)) * M ^ ((d + 1) / 2 - d / 2) := by ring
      _ ≤ ((M + 1) ^ (d / 2) * M ^ (d / 2)) * (M + 1) ^ ((d + 1) / 2 - d / 2) :=
          Nat.mul_le_mul_left _ hle
      _ = (M + 1) ^ (d / 2) * (M + 1) ^ ((d + 1) / 2 - d / 2) * M ^ (d / 2) := by ring
  have hm : M ^ ((d + 1) / 2) * (M + 1) ^ (d / 2) ≤
      M ^ ((d + 1) / 2) * (M ^ (d / 2) * n) := by
    calc
      M ^ ((d + 1) / 2) * (M + 1) ^ (d / 2)
          = (M + 1) ^ (d / 2) * M ^ ((d + 1) / 2) := by ring
      _ ≤ (M + 1) ^ ((d + 1) / 2) * M ^ (d / 2) := hpm
      _ ≤ (M ^ ((d + 1) / 2) * n) * M ^ (d / 2) := Nat.mul_le_mul_right _ h
      _ = M ^ ((d + 1) / 2) * (M ^ (d / 2) * n) := by ring
  exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos (by omega))

/-- **GHJL15 Corollary 14** (`theorem:nlogN`): on any parameter-free ranked binary tree `t`
(`maxArity ≤ 2`, `n = |t| ≥ 1`, `σ = |t.labels|`), `TreeBiSection` produces a `CNFTSLP` `G` with:
- exact semantics `G.eval = t` and `G.SlotValid`,
- every nonterminal of rank `≤ 3`,
- logarithmic depth `G.depth ≤ 12 * (Nat.log 2 n + 1) + 1`, and
- sublinear size `G.rules.length * Nat.log 2 n ≤ 258 * (2 * Nat.log 2 (σ + 3) + 6) * n`
  (and `G.tslpSize ≤ 2 * G.rules.length`). -/
theorem ghjl15_corollary14_binary_treebisection {α : Type} [DecidableEq α]
    (arity : α → Nat) (t : RTree α)
    (hp0 : t.paramList = []) (hpos : 1 ≤ t.size) (hma : t.maxArity ≤ 2) (hran : t.IsRanked arity) :
    ∃ G : CNFTSLP α,
      G.eval = t ∧
      G.SlotValid ∧
      (∀ i < G.rules.length, G.ruleRank i ≤ 3) ∧
      G.depth ≤ 12 * (Nat.log 2 t.size + 1) + 1 ∧
      G.tslpSize ≤ 2 * G.rules.length ∧
      G.rules.length * Nat.log 2 t.size ≤
        258 * (2 * Nat.log 2 (t.labels.card + 3) + 6) * t.size := by
  have hv : t.IsValid := by simp [RTree.IsValid, RTree.rank, hp0]
  have hrk : t.rank ≤ 2 + 1 := by simp [RTree.rank, hp0]
  rcases treeBiSectionDeriv_spec 2 (by omega) arity t hv hpos hma hrk hran with
    ⟨hval, hev, hlc, hwb, _, hsub_rk, hlab, hdep⟩
  set D := treeBiSectionDeriv 2 t
  let G := compactDerivToCNFTSLP D hval
  rcases compactDerivToCNFTSLP_spec D hval with ⟨hGev, hGlen, _, hGdep, hGslot, hGrk⟩
  refine ⟨G, by rw [hGev, hev], hGslot, ?_, ?_, G.tslpSize_le_two_mul_rules, ?_⟩
  · intro i hi
    rcases hGrk i hi with ⟨s, hs, hrks, _⟩
    rw [hrks]; exact hsub_rk s hs
  · have hle2 : t.rank ≤ 2 := by simp [RTree.rank, hp0]
    simp only [hle2, ↓reduceIte] at hdep
    rw [hGdep]
    exact depth_le_of_geom_shrink (M := 7) (s := 6) (by omega) hpos two_mul_seven_pow_six
      (geom_shrink_half_of_succ_half (M := 7) (by omega) hdep)
  · set alph := t.labels.image (fun f => DerivLabel.term f (arity f)) ∪
        (Finset.range 3).image DerivLabel.slot
    have hcard_alph : alph.card ≤ t.labels.card + 3 := by
      calc
        alph.card ≤ (t.labels.image (fun f => DerivLabel.term f (arity f))).card +
            ((Finset.range 3).image DerivLabel.slot).card := Finset.card_union_le _ _
        _ ≤ t.labels.card + (Finset.range 3).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = t.labels.card + 3 := by simp
    have hthm10 := (ghjl15_theorem10_beta_one_seventh alph D hlab hwb).2
    rw [hlc] at hthm10
    rw [hGlen]
    have hlog_mono : Nat.log 2 alph.card ≤ Nat.log 2 (t.labels.card + 3) :=
      Nat.log_mono_right hcard_alph
    exact le_trans hthm10 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 258 (by omega)))

/-- **GHJL15 Theorem 15** (`thm-treebisection-non-constant-rank`): on any parameter-free ranked
tree `t` of max arity `≤ r` (`r ≥ 1`, `n = |t| ≥ 1`, `σ = |t.labels|`), `TreeBiSection` produces
a `CNFTSLP` `G` with:
- exact semantics `G.eval = t` and `G.SlotValid`,
- every nonterminal of rank `≤ r + 1`,
- depth `G.depth ≤ 2 * (2 * r + 3) * (Nat.log 2 n + 1) + 1` (`O(r * log n)`), and
- size `G.rules.length * Nat.log 2 n ≤ 2 * (4 * c + 1) * (2 * Nat.log 2 (σ + r + 1) + 6) * n`,
  where `c = 2 * (2 * r + 3) * (Nat.log 2 (2 * r + 3) + 1) + 2 = O(r * log r)`. -/
theorem ghjl15_theorem15_general_rank_treebisection {α : Type} [DecidableEq α]
    {r : Nat} (hr : 1 ≤ r) (arity : α → Nat) (t : RTree α)
    (hp0 : t.paramList = []) (hpos : 1 ≤ t.size) (hma : t.maxArity ≤ r) (hran : t.IsRanked arity) :
    let c := 2 * balanceChainStep (2 * r + 3) + 2
    ∃ G : CNFTSLP α,
      G.eval = t ∧
      G.SlotValid ∧
      (∀ i < G.rules.length, G.ruleRank i ≤ r + 1) ∧
      G.depth ≤ 2 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 1 ∧
      G.tslpSize ≤ 2 * G.rules.length ∧
      G.rules.length * Nat.log 2 t.size ≤
        2 * (4 * c + 1) * (2 * Nat.log 2 (t.labels.card + r + 1) + 6) * t.size := by
  intro c
  have hv : t.IsValid := by simp [RTree.IsValid, RTree.rank, hp0]
  have hrk : t.rank ≤ r + 1 := by simp [RTree.rank, hp0]
  rcases treeBiSectionDeriv_spec r hr arity t hv hpos hma hrk hran with
    ⟨hval, hev, hlc, hwb, _, hsub_rk, hlab, hdep⟩
  set D := treeBiSectionDeriv r t
  let G := compactDerivToCNFTSLP D hval
  rcases compactDerivToCNFTSLP_spec D hval with ⟨hGev, hGlen, _, hGdep, hGslot, hGrk⟩
  refine ⟨G, by rw [hGev, hev], hGslot, ?_, ?_, G.tslpSize_le_two_mul_rules, ?_⟩
  · intro i hi
    rcases hGrk i hi with ⟨s, hs, hrks, _⟩
    rw [hrks]; exact hsub_rk s hs
  · have hle_r : t.rank ≤ r := by simp [RTree.rank, hp0]
    simp only [hle_r, ↓reduceIte] at hdep
    rw [hGdep]
    exact depth_le_of_geom_shrink (M := 2 * r + 3) (s := 2 * r + 3) (by omega) hpos
      (two_mul_pow_le_succ_pow (by omega))
      (geom_shrink_half_of_succ_half (M := 2 * r + 3) (by omega) hdep)
  · set alph := t.labels.image (fun f => DerivLabel.term f (arity f)) ∪
        (Finset.range (r + 1)).image DerivLabel.slot
    have hcard_alph : alph.card ≤ t.labels.card + r + 1 := by
      calc
        alph.card ≤ (t.labels.image (fun f => DerivLabel.term f (arity f))).card +
            ((Finset.range (r + 1)).image DerivLabel.slot).card := Finset.card_union_le _ _
        _ ≤ t.labels.card + (Finset.range (r + 1)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = t.labels.card + r + 1 := by simp; omega
    have hthm10 := (ghjl15_theorem10_small_dag (q := 2 * r + 3)
      (ℓ := balanceChainStep (2 * r + 3)) (by omega)
      (pow_le_succ_pow_balanceChainStep (by omega)) alph D hlab hwb).2
    rw [hlc] at hthm10
    rw [hGlen]
    have hlog_mono : Nat.log 2 alph.card ≤ Nat.log 2 (t.labels.card + r + 1) :=
      Nat.log_mono_right hcard_alph
    exact le_trans hthm10
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * (4 * c + 1)) (by omega)))

/-- Concrete witness on GHJL15 Example 7 (`b(b(a, a), b(a, a))`): `treeBiSectionDeriv 2`
evaluates back to `b(b(a, a), b(a, a))`, has `7` leaves and `13` derivation-tree nodes, and
compacts to a minimal `CNFTSLP` of strictly fewer rules (`6 < 13`, sharing `b(a, a)`). -/
theorem ghjl15_example7_treebisection_witness :
    let a : RTree Bool := .node false []
    let b : RTree Bool → RTree Bool → RTree Bool := fun l r => .node true [l, r]
    let t := b (b a a) (b a a)
    let D := treeBiSectionDeriv 2 t
    evalDeriv D = t ∧ D.leafCount = 7 ∧ D.size = 13 ∧
      (compileDerivGo D ([], [])).2.length = 6 ∧ D.dagSize = 6 := by
  intro a b t D
  let leafA : FullBinTree (DerivLabel Bool) := .leaf (.term false 0)
  let leafB : FullBinTree (DerivLabel Bool) := .leaf (.term true 2)
  let subBA : FullBinTree (DerivLabel Bool) := .branch (.slot 1) leafB leafA
  let subBAA : FullBinTree (DerivLabel Bool) := .branch (.slot 0) subBA leafA
  let topB : FullBinTree (DerivLabel Bool) := .branch (.slot 1) leafB subBAA
  let D_exp : FullBinTree (DerivLabel Bool) := .branch (.slot 0) topB subBAA
  have hspec_tb := treeBiSectionDeriv_spec 2 (by omega) (fun x => if x then 2 else 0) t
    (by simp [RTree.IsValid, RTree.rank, RTree.paramList, RTree.paramList.paramListList, t, b, a])
    (by simp [RTree.size, RTree.size.sizeList, t, b, a])
    (by simp [RTree.maxArity, RTree.maxArity.maxArityList, t, b, a])
    (by simp [RTree.rank, RTree.paramList, RTree.paramList.paramListList, t, b, a])
    (by simp [RTree.IsRanked, RTree.IsRanked.IsRankedList, t, b, a])
  have hs1 : findBalancedSplitGo 7 t = (.node true [] .hole [b a a], b a a) := by
    rw [show t = RTree.node true [b a a, b a a] from rfl, findBalancedSplitGo]
    simp [b, a, listSplitMaxSize, RTree.size, RTree.size.sizeList]
  have hs2 : findBalancedSplitGo 4 (b (.param 0) (b a a)) =
      (.node true [.param 0] .hole [], b a a) := by
    rw [show b (.param 0) (b a a) = RTree.node true [.param 0, b a a] from rfl, findBalancedSplitGo]
    simp [b, a, listSplitMaxSize, RTree.size, RTree.size.sizeList]
  have hs3 : findBalancedSplitGo 3 (b a a) = (.node true [] .hole [a], a) := by
    rw [show b a a = RTree.node true [a, a] from rfl, findBalancedSplitGo]
    simp [a, listSplitMaxSize, RTree.size, RTree.size.sizeList]
  have hs4 : findBalancedSplitGo 2 (b (.param 0) a) = (.node true [.param 0] .hole [], a) := by
    rw [show b (.param 0) a = RTree.node true [.param 0, a] from rfl, findBalancedSplitGo]
    simp [a, listSplitMaxSize, RTree.size, RTree.size.sizeList]
  have hD_eq : D = D_exp := by
    have hsz_t : t.size = 7 := by simp [t, b, a, RTree.size, RTree.size.sizeList]
    have hD4 : ∀ k, treeBiSectionDerivFuel (k + 1) 2 a = leafA := by
      intro k; simp [treeBiSectionDerivFuel, a, RTree.size, RTree.size.sizeList, leafA]
    have hD5 : ∀ k, treeBiSectionDerivFuel (k + 1) 2 (b (.param 0) (.param 1)) = leafB := by
      intro k; simp [treeBiSectionDerivFuel, b, RTree.size, RTree.size.sizeList, leafB]
    have hD3 : ∀ k, treeBiSectionDerivFuel (k + 2) 2 (b (.param 0) a) = subBA := by
      intro k
      have hsz : (b (.param 0) a).size = 2 := by simp [b, a, RTree.size, RTree.size.sizeList]
      have hrk : (b (.param 0) a).rank = 1 := by
        simp [b, a, RTree.rank, RTree.paramList, RTree.paramList.paramListList]
      rw [show b (.param 0) a = RTree.node true [.param 0, a] from rfl, treeBiSectionDerivFuel]
      simp only [show RTree.node true [.param 0, a] = b (.param 0) a from rfl, hsz, hrk, hs4,
        Nat.reduceLeDiff, ↓reduceIte]
      have htop : (PatCtx.node true [.param 0] .hole []).toTop = b (.param 0) (.param 1) := by
        simp [PatCtx.toTop, PatCtx.fill, RTree.renumberParams, RTree.renumberFrom,
          RTree.renumberFrom.renumberFromList, b]
      have hsub : a.renumberParams = a := by
        simp [RTree.renumberParams, RTree.renumberFrom, RTree.renumberFrom.renumberFromList, a]
      have hslot : (PatCtx.node true [.param 0] .hole []).slot = 1 := by
        simp [PatCtx.slot, RTree.paramList, RTree.paramList.paramListList]
      rw [hslot, htop, hsub, hD5 k, hD4 k]
    have hD2 : ∀ k, treeBiSectionDerivFuel (k + 3) 2 (b a a) = subBAA := by
      intro k
      have hsz : (b a a).size = 3 := by simp [b, a, RTree.size, RTree.size.sizeList]
      have hrk : (b a a).rank = 0 := by
        simp [b, a, RTree.rank, RTree.paramList, RTree.paramList.paramListList]
      rw [show b a a = RTree.node true [a, a] from rfl, treeBiSectionDerivFuel]
      simp only [show RTree.node true [a, a] = b a a from rfl, hsz, hrk, hs3,
        Nat.reduceLeDiff, ↓reduceIte]
      have htop : (PatCtx.node true [] .hole [a]).toTop = b (.param 0) a := by
        simp [PatCtx.toTop, PatCtx.fill, RTree.renumberParams, RTree.renumberFrom,
          RTree.renumberFrom.renumberFromList, b, a]
      have hsub : a.renumberParams = a := by
        simp [RTree.renumberParams, RTree.renumberFrom, RTree.renumberFrom.renumberFromList, a]
      have hslot : (PatCtx.node true [] .hole [a]).slot = 0 := by
        simp [PatCtx.slot, RTree.paramList.paramListList]
      rw [hslot, htop, hsub, hD3 k, hD4 (k + 1)]
    have hD1 : ∀ k, treeBiSectionDerivFuel (k + 4) 2 (b (.param 0) (b a a)) = topB := by
      intro k
      have hsz : (b (.param 0) (b a a)).size = 4 := by simp [b, a, RTree.size, RTree.size.sizeList]
      have hrk : (b (.param 0) (b a a)).rank = 1 := by
        simp [b, a, RTree.rank, RTree.paramList, RTree.paramList.paramListList]
      rw [show b (.param 0) (b a a) = RTree.node true [.param 0, b a a] from rfl,
        treeBiSectionDerivFuel]
      simp only [show RTree.node true [.param 0, b a a] = b (.param 0) (b a a) from rfl,
        hsz, hrk, hs2, Nat.reduceLeDiff, ↓reduceIte]
      have htop : (PatCtx.node true [.param 0] .hole []).toTop = b (.param 0) (.param 1) := by
        simp [PatCtx.toTop, PatCtx.fill, RTree.renumberParams, RTree.renumberFrom,
          RTree.renumberFrom.renumberFromList, b]
      have hsub : (b a a).renumberParams = b a a := by
        simp [RTree.renumberParams, RTree.renumberFrom, RTree.renumberFrom.renumberFromList, b, a]
      have hslot : (PatCtx.node true [.param 0] .hole []).slot = 1 := by
        simp [PatCtx.slot, RTree.paramList, RTree.paramList.paramListList]
      rw [hslot, htop, hsub, hD5 (k + 2), hD2 k]
    have hrk_t : t.rank = 0 := by
      simp [t, b, a, RTree.rank, RTree.paramList, RTree.paramList.paramListList]
    simp only [D, treeBiSectionDeriv, hsz_t]
    rw [show t = RTree.node true [b a a, b a a] from rfl, treeBiSectionDerivFuel]
    simp only [show RTree.node true [b a a, b a a] = t from rfl, hsz_t, hrk_t, hs1,
      Nat.reduceLeDiff, ↓reduceIte]
    have htop : (PatCtx.node true [] .hole [b a a]).toTop = b (.param 0) (b a a) := by
      simp [PatCtx.toTop, PatCtx.fill, RTree.renumberParams, RTree.renumberFrom,
        RTree.renumberFrom.renumberFromList, b, a]
    have hsub : (b a a).renumberParams = b a a := by
      simp [RTree.renumberParams, RTree.renumberFrom, RTree.renumberFrom.renumberFromList, b, a]
    have hslot : (PatCtx.node true [] .hole [b a a]).slot = 0 := by
      simp [PatCtx.slot, RTree.paramList.paramListList]
    rw [hslot, htop, hsub, hD1 2, hD2 3]
  have hlen_exp : (compileDerivGo D_exp ([], [])).2.length = 6 := by decide
  have hspec := compactDerivToCNFTSLP_spec D hspec_tb.1
  have hlen : (compileDerivGo D ([], [])).2.length = 6 := by rw [hD_eq]; exact hlen_exp
  refine ⟨hspec_tb.2.1, ?_, ?_, hlen, ?_⟩
  · rw [hD_eq]; rfl
  · rw [hD_eq]; rfl
  · rw [← hspec.2.1]; exact hlen

/-! ## Section 2: Sharp DAG Separation Families (`Theorems 11 and 13`) -/

/-- Three-symbol ranked alphabet `{a, b, c}` for GHJL15 Theorems 11 and 13 (`a ∈ F_0`, `b ∈ F_1`,
`c ∈ F_2`). -/
inductive TriSym where
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Ranked arity function for `TriSym`: `a ↦ 0`, `b ↦ 1`, `c ↦ 2`. -/
def triArity : TriSym → Nat
  | .a => 0
  | .b => 1
  | .c => 2

/-- Finite set of all subtrees of an `RTree α` (isomorphism classes = nodes of the minimal DAG). -/
def rtreeSubtrees {α : Type} [DecidableEq α] : RTree α → Finset (RTree α)
  | .param i => {.param i}
  | .node f cs => insert (.node f cs) (subtreesList cs)
where
  -- Union of `subtrees` across a list of sibling trees.
  subtreesList : List (RTree α) → Finset (RTree α)
    | [] => ∅
    | t :: ts => rtreeSubtrees t ∪ subtreesList ts

/-- Minimal DAG size of an arbitrary ranked tree `t : RTree α`. -/
def rtreeDagSize {α : Type} [DecidableEq α] (t : RTree α) : Nat :=
  (rtreeSubtrees t).card

/-- Helper: `subtreesList` distributes over list append. -/
theorem rtreeSubtreesList_append {α : Type} [DecidableEq α] (xs ys : List (RTree α)) :
    rtreeSubtrees.subtreesList (xs ++ ys) =
      rtreeSubtrees.subtreesList xs ∪ rtreeSubtrees.subtreesList ys := by
  induction xs with
  | nil => simp [rtreeSubtrees.subtreesList]
  | cons x xs ih => simp [rtreeSubtrees.subtreesList, ih, Finset.union_assoc]

/-- Every tree belongs to its own `subtrees` set. -/
theorem self_mem_rtreeSubtrees {α : Type} [DecidableEq α] (t : RTree α) : t ∈ rtreeSubtrees t := by
  cases t <;> simp [rtreeSubtrees]

/-- Every element `x ∈ cs` has `rtreeSubtrees x ⊆ subtreesList cs`. -/
theorem rtreeSubtrees_subset_list {α : Type} [DecidableEq α] {x : RTree α}
    {cs : List (RTree α)} (hx : x ∈ cs) :
    rtreeSubtrees x ⊆ rtreeSubtrees.subtreesList cs := by
  induction cs with
  | nil => cases hx
  | cons c cs ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [rtreeSubtrees.subtreesList]; exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hmem) (by simp only [rtreeSubtrees.subtreesList]; exact Finset.subset_union_right)

/-- Build a balanced binary `c`-tree whose leaves are the trees in `xs` (returns `a` if empty). -/
def mkBalancedBin : List (RTree TriSym) → RTree TriSym
  | [] => .node .a []
  | [x] => x
  | x :: y :: rest =>
    let xs := x :: y :: rest
    let mid := xs.length / 2
    .node .c [mkBalancedBin (xs.take mid), mkBalancedBin (xs.drop mid)]
termination_by xs => xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop, List.length_cons]; omega)

/-- Prepend a unary chain of `h` copies of `b` above `t`. -/
def unaryBChain : Nat → RTree TriSym → RTree TriSym
  | 0, t => t
  | h + 1, t => .node .b [unaryBChain h t]

/-- Count leading unary `b` nodes down to the first non-`b` root. -/
def countLeadingB : RTree TriSym → Nat
  | .node .b [t] => 1 + countLeadingB t
  | _ => 0

/-- Strip all leading unary `b` nodes down to the first non-`b` root. -/
def stripLeadingB : RTree TriSym → RTree TriSym
  | .node .b [t] => stripLeadingB t
  | t => t

/-- Recover the bit-vector encoded at the leaves of a `c`-tree whose leaves are `a` (`false`) or
`b(a)` (`true`). -/
def readLeafBits : RTree TriSym → List Bool
  | .node .a [] => [false]
  | .node .b [.node .a []] => [true]
  | .node .c [l, r] => readLeafBits l ++ readLeafBits r
  | _ => []

/-- Encode the `L`-bit binary expansion of `i` into a balanced binary `c`-tree of `L` leaves
where bit `j` is `b(a)` if `(i / 2^j) % 2 = 1` and `a` otherwise. -/
def leafCodeTree (L i : Nat) : RTree TriSym :=
  mkBalancedBin ((List.range L).map fun j =>
    if (i / 2 ^ j) % 2 = 1 then .node .b [.node .a []] else .node .a [])

/-- When `xs.length ≥ 2`, the root of `mkBalancedBin xs` is `.c`. -/
theorem mkBalancedBin_root_c {xs : List (RTree TriSym)} (h : 2 ≤ xs.length) :
    ∃ l r, mkBalancedBin xs = .node .c [l, r] := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y rest =>
      rw [mkBalancedBin]
      exact ⟨_, _, rfl⟩

/-- `readLeafBits` distributes over `mkBalancedBin`. -/
theorem readLeafBits_mkBalancedBin :
    ∀ xs : List (RTree TriSym), xs ≠ [] →
      readLeafBits (mkBalancedBin xs) = xs.flatMap readLeafBits := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
    intro hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs =>
      cases xs with
      | nil => simp [mkBalancedBin, List.flatMap]
      | cons y rest =>
        set full := x :: y :: rest
        set mid := full.length / 2
        have hmid_pos : 1 ≤ mid := by simp [mid, full]; omega
        have hmid_lt : mid < full.length := by simp [mid, full]; omega
        have htake_ne : full.take mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
        have hdrop_ne : full.drop mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        have htake_lt : (full.take mid).length < m := by
          rw [List.length_take]; omega
        have hdrop_lt : (full.drop mid).length < m := by
          rw [List.length_drop]; omega
        have h1 := ih _ htake_lt (full.take mid) rfl htake_ne
        have h2 := ih _ hdrop_lt (full.drop mid) rfl hdrop_ne
        have hmk : mkBalancedBin full =
            .node .c [mkBalancedBin (full.take mid), mkBalancedBin (full.drop mid)] := by
          rw [mkBalancedBin]
        rw [hmk]
        simp only [readLeafBits, h1, h2, ← List.flatMap_append, List.take_append_drop]

/-- Injectivity of `leafCodeTree L` on `i < 2 ^ L`. -/
theorem leafCodeTree_injective {L i₁ i₂ : Nat} (hL : 1 ≤ L) (h₁ : i₁ < 2 ^ L) (h₂ : i₂ < 2 ^ L)
    (heq : leafCodeTree L i₁ = leafCodeTree L i₂) : i₁ = i₂ := by
  have hbits : ∀ i : Nat, readLeafBits (leafCodeTree L i) =
      (List.range L).map (fun j => decide ((i / 2 ^ j) % 2 = 1)) := by
    intro i
    unfold leafCodeTree
    have hne : ((List.range L).map fun j =>
        if (i / 2 ^ j) % 2 = 1 then RTree.node TriSym.b [RTree.node TriSym.a []]
        else RTree.node TriSym.a []).length = L := by simp
    rw [readLeafBits_mkBalancedBin _ (by intro h; rw [h] at hne; simp at hne; omega)]
    rw [List.flatMap_map]
    clear hne hL h₁ h₂ heq
    induction L with
    | zero => rfl
    | succ k ihk =>
      simp only [List.range_succ, List.flatMap_append, List.map_append]
      rw [ihk]
      congr 1
      by_cases hbit : (i / 2 ^ k) % 2 = 1 <;> simp [readLeafBits, hbit]
  have hbe : (List.range L).map (fun j => decide ((i₁ / 2 ^ j) % 2 = 1)) =
      (List.range L).map (fun j => decide ((i₂ / 2 ^ j) % 2 = 1)) := by
    rw [← hbits i₁, ← hbits i₂, heq]
  have hbit_eq : ∀ j < L, (i₁ / 2 ^ j) % 2 = (i₂ / 2 ^ j) % 2 := by
    intro j hj
    have hget := congrArg (fun l => l[j]?) hbe
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq,
      decide_eq_decide] at hget
    omega
  clear hbits hbe heq hL
  induction L generalizing i₁ i₂ with
  | zero => simp at h₁ h₂; omega
  | succ k ihk =>
    have h0 := hbit_eq 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : i₁ / 2 = i₂ / 2 := by
      apply ihk (by rw [pow_succ'] at h₁; omega) (by rw [pow_succ'] at h₂; omega)
      intro j hj
      have hj' := hbit_eq (j + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj'
      exact hj'
    omega

/-- `countLeadingB` and `stripLeadingB` invert `unaryBChain` when the base tree has root `.c`. -/
theorem unaryBChain_inv {l r : RTree TriSym} :
    ∀ h : Nat,
      countLeadingB (unaryBChain h (.node .c [l, r])) = h ∧
      stripLeadingB (unaryBChain h (.node .c [l, r])) = .node .c [l, r]
  | 0 => ⟨rfl, rfl⟩
  | h + 1 => by
    rcases unaryBChain_inv (l := l) (r := r) h with ⟨h1, h2⟩
    exact ⟨by simp [unaryBChain, countLeadingB, h1]; omega,
      by simp [unaryBChain, stripLeadingB, h2]⟩

/-- Lower and upper bounds on `sizeList xs` from elementwise bounds. -/
theorem sizeList_bounds {α : Type} (lo hi : Nat) :
    ∀ xs : List (RTree α), (∀ x ∈ xs, lo ≤ x.size ∧ x.size ≤ hi) →
      xs.length * lo ≤ RTree.size.sizeList xs ∧ RTree.size.sizeList xs ≤ xs.length * hi
  | [], _ => by simp [RTree.size.sizeList]
  | x :: xs, h => by
    rcases h x (by simp) with ⟨hlo, hhi⟩
    rcases sizeList_bounds lo hi xs (fun z hz => h z (by simp [hz])) with ⟨hl, hh⟩
    simp only [List.length_cons, RTree.size.sizeList]
    have h1 : (xs.length + 1) * lo = xs.length * lo + lo := by ring
    have h2 : (xs.length + 1) * hi = xs.length * hi + hi := by ring
    omega

/-- Basic invariants of `mkBalancedBin`: parameter-free, `IsRanked triArity`, exact `size`,
and depth bound `≤ ceilLog2 xs.length + Dmax`. -/
theorem mkBalancedBin_invariants (Dmax : Nat) :
    ∀ xs : List (RTree TriSym), xs ≠ [] →
      (∀ x ∈ xs, x.paramList = [] ∧ x.IsRanked triArity ∧ x.depth ≤ Dmax) →
      (mkBalancedBin xs).paramList = [] ∧
      (mkBalancedBin xs).IsRanked triArity ∧
      (mkBalancedBin xs).size = (xs.length - 1) + RTree.size.sizeList xs ∧
      (mkBalancedBin xs).depth ≤ ceilLog2 xs.length + Dmax ∧
      (∀ x ∈ xs, rtreeSubtrees x ⊆ rtreeSubtrees (mkBalancedBin xs)) := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
    intro hne hall
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs =>
      cases xs with
      | nil =>
        rcases hall x (by simp) with ⟨hp, hr, hd⟩
        simp only [mkBalancedBin, ← hlen]
        refine ⟨hp, hr, by simp [RTree.size.sizeList],
          by simp [ceilLog2]; omega, ?_⟩
        intro z hz; simp at hz; subst hz; exact Finset.Subset.rfl
      | cons y rest =>
        set full := x :: y :: rest
        set mid := full.length / 2
        have hm2 : 2 ≤ full.length := by simp [full]
        have htake_ne : full.take mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
        have hdrop_ne : full.drop mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        have htake_lt : (full.take mid).length < m := by rw [List.length_take]; omega
        have hdrop_lt : (full.drop mid).length < m := by rw [List.length_drop]; omega
        rcases ih _ htake_lt (full.take mid) rfl htake_ne
          (fun z hz => hall z (List.mem_of_mem_take hz)) with ⟨hp1, hr1, hs1, hd1, hsub1⟩
        rcases ih _ hdrop_lt (full.drop mid) rfl hdrop_ne
          (fun z hz => hall z (List.mem_of_mem_drop hz)) with ⟨hp2, hr2, hs2, hd2, hsub2⟩
        have hmk : mkBalancedBin full =
            .node .c [mkBalancedBin (full.take mid), mkBalancedBin (full.drop mid)] := by
          rw [mkBalancedBin]
        rw [hmk]
        have hlen_take : (full.take mid).length = mid := by rw [List.length_take]; omega
        have hlen_drop : (full.drop mid).length = full.length - mid := List.length_drop
        have hsz_split : RTree.size.sizeList full =
            RTree.size.sizeList (full.take mid) + RTree.size.sizeList (full.drop mid) := by
          rw [← RTree.sizeList_append, List.take_append_drop]
        have hceil_l : ceilLog2 (full.take mid).length + 1 ≤ ceilLog2 full.length := by
          have h1 : (full.take mid).length ≤ (full.length + 1) / 2 := by omega
          exact le_trans (Nat.add_le_add_right (ceilLog2_mono h1) 1)
            (ceilLog2_half_add_one_le hm2)
        have hceil_r : ceilLog2 (full.drop mid).length + 1 ≤ ceilLog2 full.length := by
          have h1 : (full.drop mid).length ≤ (full.length + 1) / 2 := by omega
          exact le_trans (Nat.add_le_add_right (ceilLog2_mono h1) 1)
            (ceilLog2_half_add_one_le hm2)
        refine ⟨by simp [RTree.paramList, RTree.paramList.paramListList, hp1, hp2],
          ⟨rfl, hr1, hr2, trivial⟩, ?_, ?_, ?_⟩
        · simp only [RTree.size, RTree.size.sizeList, hs1, hs2, hlen_take, hlen_drop]
          omega
        · simp only [RTree.depth, RTree.depth.depthList, Nat.max_zero, ← hlen]
          omega
        · intro z hz
          have hmem_sp : z ∈ full.take mid ++ full.drop mid := by
            rw [List.take_append_drop]; exact hz
          rcases List.mem_append.mp hmem_sp with hzt | hzd
          · exact Finset.Subset.trans (hsub1 z hzt) (by
              intro w hw; simp [rtreeSubtrees, rtreeSubtrees.subtreesList, hw])
          · exact Finset.Subset.trans (hsub2 z hzd) (by
              intro w hw; simp [rtreeSubtrees, rtreeSubtrees.subtreesList, hw])

/-- Helper: each element's size is at most the list's `sizeList`. -/
theorem size_le_sizeList_of_mem {α : Type} {z : RTree α} {xs : List (RTree α)} (hz : z ∈ xs) :
    z.size ≤ RTree.size.sizeList xs := by
  induction xs with
  | nil => cases hz
  | cons a as ih =>
    rcases List.mem_cons.mp hz with rfl | has
    · simp [RTree.size.sizeList]
    · have := ih has; simp [RTree.size.sizeList]; omega

/-- Hereditary depth characterization for every subtree `w ∈ rtreeSubtrees (mkBalancedBin xs)`. -/
theorem mkBalancedBin_hereditary_depth (minSize Dmax : Nat) :
    ∀ xs : List (RTree TriSym), xs ≠ [] →
      (∀ x ∈ xs, x.paramList = [] ∧ x.IsRanked triArity ∧ minSize ≤ x.size ∧ x.depth ≤ Dmax ∧
        ∀ w ∈ rtreeSubtrees x, w.depth ≤ 2 * Nat.log 2 w.size + 3) →
      (∀ w ∈ rtreeSubtrees (mkBalancedBin xs),
        (w.depth ≤ 2 * Nat.log 2 w.size + 3) ∨
        (∃ k ≥ 2, k * minSize ≤ w.size ∧ w.depth ≤ ceilLog2 k + Dmax)) := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
    intro hne hall w hw
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [mkBalancedBin] at hw
        exact Or.inl ((hall x (by simp)).2.2.2.2 w hw)
      | cons y rest =>
        set full := x :: y :: rest
        set mid := full.length / 2
        have hm2 : 2 ≤ full.length := by simp [full]
        have htake_ne : full.take mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
        have hdrop_ne : full.drop mid ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        have htake_lt : (full.take mid).length < m := by rw [List.length_take]; omega
        have hdrop_lt : (full.drop mid).length < m := by rw [List.length_drop]; omega
        have hinv := mkBalancedBin_invariants Dmax full hne
          (fun z hz => let h := hall z hz; ⟨h.1, h.2.1, h.2.2.2.1⟩)
        have hlb : full.length * minSize ≤ RTree.size.sizeList full :=
          (sizeList_bounds minSize (RTree.size.sizeList full) full (fun z hz =>
            ⟨(hall z hz).2.2.1, size_le_sizeList_of_mem hz⟩)).1
        have hmk : mkBalancedBin full =
            .node .c [mkBalancedBin (full.take mid), mkBalancedBin (full.drop mid)] := by
          rw [mkBalancedBin]
        rw [hmk] at hw
        simp only [rtreeSubtrees, rtreeSubtrees.subtreesList, Finset.mem_insert,
          Finset.mem_union, Finset.notMem_empty, or_false] at hw
        rcases hw with rfl | hwl | hwr
        · refine Or.inr ⟨full.length, hm2, ?_, ?_⟩
          · rw [← hmk]; omega
          · rw [← hmk]; exact hinv.2.2.2.1
        · exact ih _ htake_lt (full.take mid) rfl htake_ne
            (fun z hz => hall z (List.mem_of_mem_take hz)) w hwl
        · exact ih _ hdrop_lt (full.drop mid) rfl hdrop_ne
            (fun z hz => hall z (List.mem_of_mem_drop hz)) w hwr

/-- Invariants of `unaryBChain h base`: parameter-free, `IsRanked triArity`, exact `size`,
exact `depth`, and every intermediate `unaryBChain j base` (`j ≤ h`) is a subtree. -/
theorem unaryBChain_spec (base : RTree TriSym) (hp : base.paramList = [])
    (hr : base.IsRanked triArity) :
    ∀ h : Nat,
      (unaryBChain h base).paramList = [] ∧
      (unaryBChain h base).IsRanked triArity ∧
      (unaryBChain h base).size = h + base.size ∧
      (unaryBChain h base).depth = h + base.depth ∧
      (∀ j ≤ h, unaryBChain j base ∈ rtreeSubtrees (unaryBChain h base)) ∧
      (∀ w ∈ rtreeSubtrees (unaryBChain h base),
        w ∈ rtreeSubtrees base ∨ ∃ j, 1 ≤ j ∧ j ≤ h ∧ w = unaryBChain j base)
  | 0 => by
    refine ⟨hp, hr, by simp [unaryBChain], by simp [unaryBChain], ?_, ?_⟩
    · intro j hj; have : j = 0 := by omega
      subst this; exact self_mem_rtreeSubtrees _
    · intro w hw; exact Or.inl hw
  | h + 1 => by
    rcases unaryBChain_spec base hp hr h with ⟨hp1, hr1, hs1, hd1, hmem, hsub⟩
    refine ⟨by simp [unaryBChain, RTree.paramList, RTree.paramList.paramListList, hp1],
      ⟨rfl, hr1, trivial⟩,
      by simp [unaryBChain, RTree.size, RTree.size.sizeList, hs1]; omega,
      by simp [unaryBChain, RTree.depth, RTree.depth.depthList, hd1]; omega, ?_, ?_⟩
    · intro j hj
      by_cases hjeq : j = h + 1
      · subst hjeq; exact self_mem_rtreeSubtrees _
      · have hjm := hmem j (by omega)
        simp [unaryBChain, rtreeSubtrees, rtreeSubtrees.subtreesList, hjm]
    · intro w hw
      simp only [unaryBChain, rtreeSubtrees, rtreeSubtrees.subtreesList, Finset.mem_insert,
        Finset.mem_union, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | hrest
      · exact Or.inr ⟨h + 1, by omega, Nat.le_refl _, rfl⟩
      · rcases hsub w hrest with hb | ⟨j, hj1, hj2, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨j, hj1, by omega, rfl⟩

/-- Superadditivity of `Nat.log 2`: `Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a * b)` for
`a ≥ 1, b ≥ 1`. -/
theorem log2_add_le_log2_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a * b) := by
  apply Nat.le_log_of_pow_le (by omega)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_log_le_self 2 (by omega))

/-- Invariants of `leafCodeTree L i` for `L ≥ 2`: root is `.c`, parameter-free, `IsRanked`,
`2 * L - 1 ≤ size ≤ 3 * L - 1`, `depth ≤ Nat.log 2 L + 2`, and every subtree has
`w.depth ≤ 2 * Nat.log 2 w.size + 3`. -/
theorem leafCodeTree_spec {L : Nat} (hL : 2 ≤ L) (i : Nat) :
    (∃ l r, leafCodeTree L i = .node .c [l, r]) ∧
    (leafCodeTree L i).paramList = [] ∧
    (leafCodeTree L i).IsRanked triArity ∧
    2 * L - 1 ≤ (leafCodeTree L i).size ∧
    (leafCodeTree L i).size ≤ 3 * L - 1 ∧
    (leafCodeTree L i).depth ≤ Nat.log 2 L + 2 ∧
    (∀ w ∈ rtreeSubtrees (leafCodeTree L i), w.depth ≤ 2 * Nat.log 2 w.size + 3) := by
  set leaves := (List.range L).map (fun j =>
    if (i / 2 ^ j) % 2 = 1 then RTree.node TriSym.b [RTree.node TriSym.a []]
    else RTree.node TriSym.a [])
  have hlen : leaves.length = L := by simp [leaves]
  have hne : leaves ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hleaf_props : ∀ x ∈ leaves,
      x.paramList = [] ∧ x.IsRanked triArity ∧ 1 ≤ x.size ∧ x.size ≤ 2 ∧ x.depth ≤ 1 ∧
      (∀ w ∈ rtreeSubtrees x, w.depth ≤ 2 * Nat.log 2 w.size + 3) := by
    intro x hx
    simp only [leaves, List.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    split_ifs
    · refine ⟨by simp [RTree.paramList, RTree.paramList.paramListList],
        ⟨rfl, ⟨rfl, trivial⟩, trivial⟩,
        by simp [RTree.size, RTree.size.sizeList],
        by simp [RTree.size, RTree.size.sizeList],
        by simp [RTree.depth, RTree.depth.depthList], ?_⟩
      intro w hw
      simp only [rtreeSubtrees, rtreeSubtrees.subtreesList, Finset.mem_insert,
        Finset.mem_union, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl <;> simp [RTree.depth, RTree.depth.depthList]
    · refine ⟨by simp [RTree.paramList, RTree.paramList.paramListList],
        ⟨rfl, trivial⟩,
        by simp [RTree.size, RTree.size.sizeList],
        by simp [RTree.size, RTree.size.sizeList],
        by simp [RTree.depth], ?_⟩
      intro w hw
      simp only [rtreeSubtrees, rtreeSubtrees.subtreesList, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hw
      subst hw; simp [RTree.depth]
  have hinv := mkBalancedBin_invariants 1 leaves hne
    (fun z hz => let h := hleaf_props z hz; ⟨h.1, h.2.1, h.2.2.2.2.1⟩)
  have hsb := sizeList_bounds 1 2 leaves
    (fun z hz => let h := hleaf_props z hz; ⟨h.2.2.1, h.2.2.2.1⟩)
  rw [hlen] at hsb
  have hher := mkBalancedBin_hereditary_depth 1 1 leaves hne
    (fun z hz => let h := hleaf_props z hz; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
  have hdef : leafCodeTree L i = mkBalancedBin leaves := rfl
  rw [hdef]
  refine ⟨mkBalancedBin_root_c (by rw [hlen]; omega), hinv.1, hinv.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hinv.2.2.1, hlen]; omega
  · rw [hinv.2.2.1, hlen]; omega
  · have hc := ceilLog2_le_log2_succ L
    rw [hlen] at hinv; omega
  · intro w hw
    rcases hher w hw with hok | ⟨k, hk2, hksz, hkd⟩
    · exact hok
    · have hlog : Nat.log 2 k ≤ Nat.log 2 w.size := Nat.log_mono_right (by omega)
      have hc := ceilLog2_le_log2_succ k
      omega

/-- Common minimal-DAG lower bound for `mkBalancedBin` of `k` trees `unaryBChain H (leafCodeTree L i)`:
when `L ≥ 2` and `k ≤ 2 ^ L`, all `H * k` unary-chain nodes are pairwise distinct subtrees. -/
theorem chainFamily_dagSize_ge {L H k : Nat} (hL : 2 ≤ L) (hk_pos : 1 ≤ k) (hk_le : k ≤ 2 ^ L) :
    let xs := (List.range k).map (fun i => unaryBChain H (leafCodeTree L i))
    H * k ≤ rtreeDagSize (mkBalancedBin xs) := by
  intro xs
  have hlen : xs.length = k := by simp [xs]
  have hne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hinv := mkBalancedBin_invariants (H + Nat.log 2 L + 2) xs hne (by
    intro x hx
    simp only [xs, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hl := leafCodeTree_spec hL i
    have hu := unaryBChain_spec (leafCodeTree L i) hl.2.1 hl.2.2.1 H
    exact ⟨hu.1, hu.2.1, by omega⟩)
  let dom := Finset.range H ×ˢ Finset.range k
  let enc : Nat × Nat → RTree TriSym := fun p => unaryBChain (p.1 + 1) (leafCodeTree L p.2)
  have himg_sub : dom.image enc ⊆ rtreeSubtrees (mkBalancedBin xs) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨h, i⟩, hdom, rfl⟩
    simp only [dom, Finset.mem_product, Finset.mem_range] at hdom
    have hl := leafCodeTree_spec hL i
    have hu := unaryBChain_spec (leafCodeTree L i) hl.2.1 hl.2.2.1 H
    have hmem_xs : unaryBChain H (leafCodeTree L i) ∈ xs := by
      simp only [xs, List.mem_map, List.mem_range]
      exact ⟨i, hdom.2, rfl⟩
    exact hinv.2.2.2.2 _ hmem_xs (hu.2.2.2.2.1 (h + 1) (by omega))
  have hinj : Set.InjOn enc dom := by
    intro ⟨h₁, i₁⟩ hp₁ ⟨h₂, i₂⟩ hp₂ heq
    simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    rcases (leafCodeTree_spec hL i₁).1 with ⟨l₁, r₁, hrt₁⟩
    rcases (leafCodeTree_spec hL i₂).1 with ⟨l₂, r₂, hrt₂⟩
    have hcnt := congrArg countLeadingB heq
    have hstr := congrArg stripLeadingB heq
    simp only [enc, hrt₁, hrt₂, (unaryBChain_inv (h₁ + 1)).1, (unaryBChain_inv (h₂ + 1)).1] at hcnt
    simp only [enc, hrt₁, hrt₂, (unaryBChain_inv (h₁ + 1)).2, (unaryBChain_inv (h₂ + 1)).2] at hstr
    have hh : h₁ = h₂ := by omega
    have hi : i₁ = i₂ := leafCodeTree_injective (L := L) (by omega) (by omega) (by omega)
      (by rw [hrt₁, hrt₂, hstr])
    exact Prod.ext hh hi
  have hcard : H * k = (dom.image enc).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]
  rw [hcard]
  exact Finset.card_le_card himg_sub

/-- **GHJL15 Theorem 11** (`thm-large-dag`): for every `n ≥ 2`, there exists an explicit ranked
tree `t_n ∈ T({a, b, c})` of size `n ≤ |t_n| ≤ 10 * n + 2`, logarithmic depth
`t_n.depth ≤ 4 * Nat.log 2 n + 6`, and minimal DAG size `rtreeDagSize t_n ≥ n`. -/
theorem ghjl15_theorem11_large_dag_log_depth {n : Nat} (hn : 2 ≤ n) :
    ∃ t : RTree TriSym,
      t.paramList = [] ∧
      t.IsRanked triArity ∧
      n ≤ t.size ∧
      t.size ≤ 10 * n + 2 ∧
      t.depth ≤ 4 * Nat.log 2 n + 6 ∧
      n ≤ rtreeDagSize t := by
  set L := Nat.log 2 n + 1
  have hL : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    omega
  set k := (n + L - 1) / L
  have hk_pos : 1 ≤ k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hLk_ge : n ≤ L * k := by
    have hdiv : L * k + (n + L - 1) % L = n + L - 1 := Nat.div_add_mod (n + L - 1) L
    have hmod := Nat.mod_lt (n + L - 1) (by omega : 0 < L)
    omega
  have hLk_le : L * k ≤ 2 * n := by
    have h1 : k * L ≤ n + L - 1 := Nat.div_mul_le_self _ _
    have hLn : L ≤ n := by
      have : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      omega
    have hmul : L * k = k * L := Nat.mul_comm L k
    omega
  have hk_le_pow : k ≤ 2 ^ L := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hk_le_n : k ≤ n := by
      have : L * k ≤ 2 * n := hLk_le
      nlinarith
    omega
  set xs := (List.range k).map (fun i => unaryBChain L (leafCodeTree L i))
  have hlen : xs.length = k := by simp [xs]
  have hne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hall : ∀ x ∈ xs, x.paramList = [] ∧ x.IsRanked triArity ∧
      3 * L - 1 ≤ x.size ∧ x.size ≤ 4 * L - 1 ∧ x.depth ≤ 2 * L + 2 := by
    intro x hx
    simp only [xs, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hl := leafCodeTree_spec hL i
    have hu := unaryBChain_spec (leafCodeTree L i) hl.2.1 hl.2.2.1 L
    have hlogL : Nat.log 2 L ≤ L := le_of_lt (Nat.log_lt_self 2 (by omega))
    exact ⟨hu.1, hu.2.1, by omega, by omega, by omega⟩
  have hinv := mkBalancedBin_invariants (2 * L + 2) xs hne
    (fun z hz => let h := hall z hz; ⟨h.1, h.2.1, h.2.2.2.2⟩)
  have hsb := sizeList_bounds (3 * L - 1) (4 * L - 1) xs
    (fun z hz => let h := hall z hz; ⟨h.2.2.1, h.2.2.2.1⟩)
  rw [hlen] at hsb
  refine ⟨mkBalancedBin xs, hinv.1, hinv.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hinv.2.2.1, hlen]
    have h1 : L * k ≤ k * (3 * L - 1) := by
      rw [Nat.mul_comm L k]; exact Nat.mul_le_mul_left k (by omega)
    omega
  · rw [hinv.2.2.1, hlen]
    have h1 : k * (4 * L - 1) ≤ k * (4 * L) := Nat.mul_le_mul_left k (by omega)
    have h1' : k * (4 * L) = 4 * (L * k) := by ring
    have h2 : k ≤ L * k := by nlinarith
    omega
  · have hck : ceilLog2 k ≤ L := by
      have h1 : ceilLog2 k ≤ ceilLog2 (2 ^ L) := ceilLog2_mono hk_le_pow
      have h2 : ceilLog2 (2 ^ L) ≤ L := ceilLog2_le_of_le_pow (Nat.le_refl _)
      omega
    rw [hlen] at hinv
    omega
  · exact le_trans hLk_ge (chainFamily_dagSize_ge hL hk_pos hk_le_pow)

/-- **GHJL15 Theorem 13** (`thm-large-dag-2`): for every `n ≥ 4`, there exists an explicit ranked
tree `t_n ∈ T({a, b, c})` of size `n / 2 ≤ |t_n| ≤ 5 * n` such that **every** subtree `w` of
`t_n` has logarithmic depth `w.depth ≤ 2 * Nat.log 2 w.size + 3`, yet the minimal DAG size is
`Ω(n * log log n / log n)`:
`(n / (Nat.log 2 n + 1)) * Nat.log 2 (Nat.log 2 n + 1) ≤ rtreeDagSize t_n`. -/
theorem ghjl15_theorem13_hereditary_log_depth_dag_lb {n : Nat} (hn : 4 ≤ n) :
    ∃ t : RTree TriSym,
      t.paramList = [] ∧
      t.IsRanked triArity ∧
      n / 2 ≤ t.size ∧
      t.size ≤ 5 * n ∧
      (∀ w ∈ rtreeSubtrees t, w.depth ≤ 2 * Nat.log 2 w.size + 3) ∧
      (n / (Nat.log 2 n + 1)) * Nat.log 2 (Nat.log 2 n + 1) ≤ rtreeDagSize t := by
  set L := Nat.log 2 n + 1
  have hL3 : 3 ≤ L := by
    have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    omega
  have hL2 : 2 ≤ L := by omega
  set H := Nat.log 2 L
  have hH1 : 1 ≤ H := Nat.le_log_of_pow_le (by omega) (by omega)
  have hHL : H ≤ L := le_of_lt (Nat.log_lt_self 2 (by omega))
  have hLn : L ≤ n := by
    have : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega
  set k := n / L
  have hk_pos : 1 ≤ k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hLk_le : k * L ≤ n := Nat.div_mul_le_self n L
  have hLk_ge : n / 2 ≤ k * L := by
    have hdiv : L * k + n % L = n := Nat.div_add_mod n L
    have hmod := Nat.mod_lt n (by omega : 0 < L)
    have h1 : L ≤ k * L := by nlinarith
    have hcomm : L * k = k * L := Nat.mul_comm L k
    omega
  have hk_le_pow : k ≤ 2 ^ L := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hkn : k ≤ n := Nat.div_le_self n L
    omega
  set xs := (List.range k).map (fun i => unaryBChain H (leafCodeTree L i))
  have hlen : xs.length = k := by simp [xs]
  have hne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hall : ∀ x ∈ xs, x.paramList = [] ∧ x.IsRanked triArity ∧
      L ≤ x.size ∧ x.size ≤ 4 * L ∧ x.depth ≤ 2 * H + 2 ∧
      (∀ w ∈ rtreeSubtrees x, w.depth ≤ 2 * Nat.log 2 w.size + 3) := by
    intro x hx
    simp only [xs, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hl := leafCodeTree_spec hL2 i
    have hu := unaryBChain_spec (leafCodeTree L i) hl.2.1 hl.2.2.1 H
    refine ⟨hu.1, hu.2.1, by omega, by omega, by omega, ?_⟩
    intro w hw
    rcases hu.2.2.2.2.2 w hw with hb | ⟨j, hj1, hj2, rfl⟩
    · exact hl.2.2.2.2.2.2 w hb
    · have huj := unaryBChain_spec (leafCodeTree L i) hl.2.1 hl.2.2.1 j
      have hwsz : L ≤ (unaryBChain j (leafCodeTree L i)).size := by omega
      have hwlog : H ≤ Nat.log 2 (unaryBChain j (leafCodeTree L i)).size :=
        Nat.log_mono_right hwsz
      omega
  have hinv := mkBalancedBin_invariants (2 * H + 2) xs hne
    (fun z hz => let h := hall z hz; ⟨h.1, h.2.1, h.2.2.2.2.1⟩)
  have hsb := sizeList_bounds L (4 * L) xs
    (fun z hz => let h := hall z hz; ⟨h.2.2.1, h.2.2.2.1⟩)
  rw [hlen] at hsb
  have hher := mkBalancedBin_hereditary_depth L (2 * H + 2) xs hne
    (fun z hz => let h := hall z hz; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
  refine ⟨mkBalancedBin xs, hinv.1, hinv.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hinv.2.2.1, hlen]; omega
  · rw [hinv.2.2.1, hlen]
    have hkn : k ≤ k * L := by nlinarith
    have h4 : k * (4 * L) = 4 * (k * L) := by ring
    omega
  · intro w hw
    rcases hher w hw with hok | ⟨m, hm2, hmsz, hmd⟩
    · exact hok
    · have hlog_prod : Nat.log 2 m + H ≤ Nat.log 2 w.size :=
        le_trans (log2_add_le_log2_mul (by omega) (by omega)) (Nat.log_mono_right hmsz)
      have hcm := ceilLog2_le_log2_succ m
      omega
  · have hdag := chainFamily_dagSize_ge (H := H) hL2 hk_pos hk_le_pow
    simpa [Nat.mul_comm] using hdag

/-! ## Section 3: Bottom-Up Shrinking (`Lemma 18`, `Theorem 19`, and `Theorem 20`) -/

/-- Helper: `composeAt` preserves `labels ⊆` (`(p.composeAt q slot).labels ⊆ p.labels ∪ q.labels`). -/
theorem RTree.labels_composeAt_subset {α : Type} [DecidableEq α] (p q : RTree α) (slot : Nat) :
    (p.composeAt q slot).labels ⊆ p.labels ∪ q.labels := by
  have hsh : (q.shiftParams slot).labels = q.labels := by
    refine RTree.ind
      (P := fun q => (q.shiftParams slot).labels = q.labels)
      (Q := fun cs =>
        RTree.labels.labelsList (RTree.shiftParams.shiftParamsList slot cs) =
          RTree.labels.labelsList cs)
      ?_ ?_ ?_ ?_ q
    · intro _; rfl
    · intro f cs ih; simp [RTree.shiftParams, RTree.labels, ih]
    · rfl
    · intro t ts iht ihts; simp [RTree.shiftParams.shiftParamsList, RTree.labels.labelsList, iht, ihts]
  have hgo : ∀ t : RTree α,
      (RTree.composeAt.composeAtGo q q.rank slot t).labels ⊆ t.labels ∪ q.labels := by
    intro t
    refine RTree.ind
      (P := fun t => (RTree.composeAt.composeAtGo q q.rank slot t).labels ⊆ t.labels ∪ q.labels)
      (Q := fun cs =>
        RTree.labels.labelsList (RTree.composeAt.composeAtGoList q q.rank slot cs) ⊆
          RTree.labels.labelsList cs ∪ q.labels)
      ?_ ?_ ?_ ?_ t
    · intro j
      simp only [RTree.composeAt.composeAtGo]
      split_ifs
      · simp [RTree.labels]
      · rw [hsh]; exact Finset.subset_union_right
      · simp [RTree.labels]
    · intro f cs ih
      simp only [RTree.composeAt.composeAtGo, RTree.labels]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_union] at ha ⊢
      rcases ha with rfl | hcs
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_union.mp (ih hcs) with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    · simp [RTree.composeAt.composeAtGoList, RTree.labels.labelsList]
    · intro t ts iht ihts
      simp only [RTree.composeAt.composeAtGoList, RTree.labels.labelsList]
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with h1 | h2
      · rcases Finset.mem_union.mp (iht h1) with ha1 | ha2
        · exact Or.inl (Or.inl ha1)
        · exact Or.inr ha2
      · rcases Finset.mem_union.mp (ihts h2) with ha1 | ha2
        · exact Or.inl (Or.inr ha1)
        · exact Or.inr ha2
  exact hgo p

/-- Helper: `composeAt` preserves `IsRanked arity`. -/
theorem RTree.isRanked_composeAt {α : Type} (arity : α → Nat) {p q : RTree α} {slot : Nat}
    (hp : p.IsRanked arity) (hq : q.IsRanked arity) :
    (p.composeAt q slot).IsRanked arity := by
  have hsh : (q.shiftParams slot).IsRanked arity := by
    refine RTree.ind
      (P := fun q => q.IsRanked arity → (q.shiftParams slot).IsRanked arity)
      (Q := fun cs => RTree.IsRanked.IsRankedList arity cs →
        RTree.IsRanked.IsRankedList arity (RTree.shiftParams.shiftParamsList slot cs) ∧
        (RTree.shiftParams.shiftParamsList slot cs).length = cs.length)
      ?_ ?_ ?_ ?_ q hq
    · intro _ _; trivial
    · intro f cs ih ⟨hlen, hcs⟩
      rcases ih hcs with ⟨h1, h2⟩
      exact ⟨by simp [h2, hlen], h1⟩
    · intro _; exact ⟨trivial, rfl⟩
    · intro t ts iht ihts ⟨ht, hts⟩
      rcases ihts hts with ⟨h1, h2⟩
      exact ⟨⟨iht ht, h1⟩, by simp [RTree.shiftParams.shiftParamsList, h2]⟩
  have hgo : ∀ t : RTree α, t.IsRanked arity →
      (RTree.composeAt.composeAtGo q q.rank slot t).IsRanked arity := by
    intro t
    refine RTree.ind
      (P := fun t => t.IsRanked arity →
        (RTree.composeAt.composeAtGo q q.rank slot t).IsRanked arity)
      (Q := fun cs => RTree.IsRanked.IsRankedList arity cs →
        RTree.IsRanked.IsRankedList arity (RTree.composeAt.composeAtGoList q q.rank slot cs) ∧
        (RTree.composeAt.composeAtGoList q q.rank slot cs).length = cs.length)
      ?_ ?_ ?_ ?_ t
    · intro j _
      simp only [RTree.composeAt.composeAtGo]
      split_ifs
      · trivial
      · exact hsh
      · trivial
    · intro f cs ih ⟨hlen, hcs⟩
      rcases ih hcs with ⟨h1, h2⟩
      exact ⟨by simp [h2, hlen], h1⟩
    · intro _; exact ⟨trivial, rfl⟩
    · intro t ts iht ihts ⟨ht, hts⟩
      rcases ihts hts with ⟨h1, h2⟩
      exact ⟨⟨iht ht, h1⟩, by simp [RTree.composeAt.composeAtGoList, h2]⟩
  exact hgo p hp

/-- Helper: substituting the identity parameter list `(List.range k).map .param` into any tree
whose parameter indices are `< k` is the identity. -/
theorem RTree.subst_range_params {α : Type} (k : Nat) (t : RTree α) :
    (∀ j ∈ t.paramList, j < k) → t.subst ((List.range k).map RTree.param) = t := by
  refine RTree.ind
    (P := fun t => (∀ j ∈ t.paramList, j < k) → t.subst ((List.range k).map RTree.param) = t)
    (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j < k) →
      RTree.subst.substList ((List.range k).map RTree.param) cs = cs)
    ?_ ?_ ?_ ?_ t
  · intro j hj
    have hlt : j < k := hj j (by simp [RTree.paramList])
    simp [RTree.subst, List.getElem?_map, List.getElem?_range hlt]
  · intro f cs ih h; simp [RTree.subst, ih h]
  · intro _; rfl
  · intro t ts iht ihts h
    simp only [RTree.paramList.paramListList, List.mem_append] at h
    simp [RTree.subst.substList, iht (fun j hj => h j (Or.inl hj)),
      ihts (fun j hj => h j (Or.inr hj))]

/-- Helper: `totalNodes` of `composeAt` satisfies `(p.composeAt q slot).totalNodes =
p.totalNodes + q.totalNodes - 1`. -/
theorem RTree.totalNodes_composeAt {α : Type} {p q : RTree α} {slot : Nat}
    (hp : p.IsValid) (hq : q.IsValid) (hslot : slot < p.rank) :
    (p.composeAt q slot).totalNodes = p.totalNodes + q.totalNodes - 1 := by
  rcases RTree.composeAt_spec hp hq hslot with ⟨_, hrk, hsz⟩
  rw [RTree.totalNodes_eq_size_add_rank, RTree.totalNodes_eq_size_add_rank,
    RTree.totalNodes_eq_size_add_rank, hrk, hsz]
  omega

/-- Pattern tree `t_p` for `BU-Shrink` (GHJL15 Section 6): each node stores a valid pattern
`pat : RTree α` whose parameter count matches `children.length`. -/
inductive PatTree (α : Type) where
  | pnode (pat : RTree α) (children : List (PatTree α))

/-- Custom induction principle for nested inductive `PatTree α`. -/
theorem PatTree.ind {α : Type}
    {P : PatTree α → Prop} {Q : List (PatTree α) → Prop}
    (hp : ∀ pat cs, Q cs → P (.pnode pat cs))
    (hnil : Q [])
    (hcons : ∀ c cs, P c → Q cs → Q (c :: cs)) :
    ∀ tp : PatTree α, P tp
  | .pnode pat cs => hp pat cs (indList cs)
where
  -- List companion for `PatTree.ind`.
  indList : ∀ cs : List (PatTree α), Q cs
    | [] => hnil
    | c :: cs => hcons c cs (PatTree.ind hp hnil hcons c) (indList cs)

/-- Root pattern stored at a `PatTree` node. -/
def PatTree.rootPat {α : Type} : PatTree α → RTree α
  | .pnode pat _ => pat

/-- Direct child list of a `PatTree` node. -/
def PatTree.children {α : Type} : PatTree α → List (PatTree α)
  | .pnode _ cs => cs

/-- Number of nodes `|t_p|` in a pattern tree. -/
def PatTree.size {α : Type} : PatTree α → Nat
  | .pnode _ cs => 1 + sizeList cs
where
  -- Sum of `PatTree.size` across a sibling list.
  sizeList : List (PatTree α) → Nat
    | [] => 0
    | c :: cs => c.size + sizeList cs

/-- Evaluate a pattern tree back to its represented `RTree α`. -/
def PatTree.eval {α : Type} : PatTree α → RTree α
  | .pnode pat cs => pat.subst (evalList cs)
where
  -- Evaluate each sibling pattern tree.
  evalList : List (PatTree α) → List (RTree α)
    | [] => []
    | c :: cs => c.eval :: evalList cs

/-- Sum of `pat.size` over all nodes of `tp`. -/
def PatTree.totalSize {α : Type} : PatTree α → Nat
  | .pnode pat cs => pat.size + totalSizeList cs
where
  -- Sum of `totalSize` across a sibling list.
  totalSizeList : List (PatTree α) → Nat
    | [] => 0
    | c :: cs => c.totalSize + totalSizeList cs

/-- Sum of weights `w(v) = pat.totalNodes` over all nodes of `tp`. -/
def PatTree.totalWeight {α : Type} : PatTree α → Nat
  | .pnode pat cs => pat.totalNodes + totalWeightList cs
where
  -- Sum of `totalWeight` across a sibling list.
  totalWeightList : List (PatTree α) → Nat
    | [] => 0
    | c :: cs => c.totalWeight + totalWeightList cs

/-- Convert a parameter-free `RTree α` into its initial single-symbol `PatTree α`. -/
def PatTree.ofRTree {α : Type} : RTree α → PatTree α
  | .param _ => .pnode (.param 0) []
  | .node f cs => .pnode (.node f ((List.range cs.length).map RTree.param)) (ofRTreeList cs)
where
  -- Convert a list of child trees into initial pattern trees.
  ofRTreeList : List (RTree α) → List (PatTree α)
    | [] => []
    | c :: cs => ofRTree c :: ofRTreeList cs

/-- Structural validity of a pattern tree `tp` with maximal arity `r`, ranked by `arity`,
and terminal labels in `alph`. -/
def PatTree.Valid {α : Type} [DecidableEq α] (r : Nat) (arity : α → Nat) (alph : Finset α) :
    PatTree α → Prop
  | .pnode pat cs =>
    pat.IsValid ∧ 1 ≤ pat.size ∧ pat.rank = cs.length ∧ cs.length ≤ r ∧
    pat.maxArity ≤ r ∧ pat.IsRanked arity ∧ pat.labels ⊆ alph ∧ ValidList cs
where
  -- Validity across a list of child pattern trees.
  ValidList : List (PatTree α) → Prop
    | [] => True
    | c :: cs => c.Valid r arity alph ∧ ValidList cs

/-- Every pattern in `tp` has weight `pat.totalNodes ≤ M`. -/
def PatTree.WeightLe {α : Type} (M : Nat) : PatTree α → Prop
  | .pnode pat cs => pat.totalNodes ≤ M ∧ WeightLeList cs
where
  -- Weight cap across a list of child pattern trees.
  WeightLeList : List (PatTree α) → Prop
    | [] => True
    | c :: cs => c.WeightLe M ∧ WeightLeList cs

/-- `BU-Shrink` stopping condition: no non-root node `v` of arity `≤ 1` has both `w(v) ≤ k`
and `w(parent v) ≤ k`. -/
def PatTree.BUStopped {α : Type} (k : Nat) : PatTree α → Prop
  | .pnode pat cs => StoppedChildren pat cs ∧ StoppedList cs
where
  -- Every child `c ∈ cs` of arity `≤ 1` cannot be merged into `pat`.
  StoppedChildren (pat : RTree α) : List (PatTree α) → Prop
    | [] => True
    | c :: cs => (c.children.length ≤ 1 → k < pat.totalNodes ∨ k < c.rootPat.totalNodes) ∧
        StoppedChildren pat cs
  -- Recursive stopping invariant on every child subtree.
  StoppedList : List (PatTree α) → Prop
    | [] => True
    | c :: cs => c.BUStopped k ∧ StoppedList cs

/-- Finite set of all distinct patterns stored at nodes of `tp`. -/
def PatTree.patterns {α : Type} [DecidableEq α] : PatTree α → Finset (RTree α)
  | .pnode pat cs => insert pat (patternsList cs)
where
  -- Union of `patterns` across a sibling list.
  patternsList : List (PatTree α) → Finset (RTree α)
    | [] => ∅
    | c :: cs => c.patterns ∪ patternsList cs

/-- Collapse a `PatTree α` into a pattern-labeled `RTree (RTree α)` (each node labeled by its
pattern `pat`). -/
def PatTree.toPatternRTree {α : Type} : PatTree α → RTree (RTree α)
  | .pnode pat cs => .node pat (toPatternRTreeList cs)
where
  -- Convert each child pattern tree.
  toPatternRTreeList : List (PatTree α) → List (RTree (RTree α))
    | [] => []
    | c :: cs => c.toPatternRTree :: toPatternRTreeList cs

/-- Expand a pattern-labeled `RTree (RTree α)` back to an `RTree α`. -/
def expandPatTree {α : Type} : RTree (RTree α) → RTree α
  | .param j => .param j
  | .node pat cs => pat.subst (expandList cs)
where
  -- Expand each child tree.
  expandList : List (RTree (RTree α)) → List (RTree α)
    | [] => []
    | c :: cs => expandPatTree c :: expandList cs

/-- Exact weight-sum identity for valid pattern trees: `totalWeight = totalSize + (size - 1)`
and `size ≤ totalSize` (hence `totalWeight ≤ 2 * totalSize`). -/
theorem PatTree.totalWeight_spec {α : Type} [DecidableEq α]
    {r : Nat} {arity : α → Nat} {alph : Finset α} (tp : PatTree α) :
    tp.Valid r arity alph →
    tp.totalWeight + 1 = tp.totalSize + tp.size ∧ tp.size ≤ tp.totalSize := by
  refine PatTree.ind
    (P := fun tp => tp.Valid r arity alph →
      tp.totalWeight + 1 = tp.totalSize + tp.size ∧ tp.size ≤ tp.totalSize)
    (Q := fun cs => PatTree.Valid.ValidList r arity alph cs →
      PatTree.totalWeight.totalWeightList cs + cs.length =
        PatTree.totalSize.totalSizeList cs + PatTree.size.sizeList cs ∧
      PatTree.size.sizeList cs ≤ PatTree.totalSize.totalSizeList cs)
    ?_ ?_ ?_ tp
  · intro pat cs ih ⟨_, hsz1, hrk, _, _, _, _, hcs⟩
    rcases ih hcs with ⟨hw, hle⟩
    have htn := pat.totalNodes_eq_size_add_rank
    simp only [PatTree.totalWeight, PatTree.totalSize, PatTree.size]
    omega
  · intro _; simp [PatTree.totalWeight.totalWeightList, PatTree.totalSize.totalSizeList,
      PatTree.size.sizeList]
  · intro c cs ihc ihcs ⟨hc, hcs⟩
    rcases ihc hc with ⟨h1, h2⟩
    rcases ihcs hcs with ⟨h3, h4⟩
    simp only [PatTree.totalWeight.totalWeightList, PatTree.totalSize.totalSizeList,
      PatTree.size.sizeList, List.length_cons]
    omega

/-- Initial pattern tree `PatTree.ofRTree t` preserves `eval`, `totalSize`, `Valid`, and
has weight `≤ r + 1` everywhere. -/
theorem PatTree.ofRTree_spec {α : Type} [DecidableEq α]
    {r : Nat} {arity : α → Nat} (t : RTree α) :
    t.paramList = [] → t.maxArity ≤ r → t.IsRanked arity →
    (PatTree.ofRTree t).eval = t ∧
    (PatTree.ofRTree t).totalSize = t.size ∧
    (PatTree.ofRTree t).Valid r arity t.labels ∧
    (PatTree.ofRTree t).WeightLe (r + 1) := by
  have hvalid_mono : ∀ (alph₁ alph₂ : Finset α), alph₁ ⊆ alph₂ →
      ∀ tp : PatTree α, tp.Valid r arity alph₁ → tp.Valid r arity alph₂ := by
    intro a1 a2 hsub
    refine PatTree.ind
      (P := fun tp => tp.Valid r arity a1 → tp.Valid r arity a2)
      (Q := fun cs => PatTree.Valid.ValidList r arity a1 cs →
        PatTree.Valid.ValidList r arity a2 cs)
      ?_ ?_ ?_
    · intro pat cs ih ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, Finset.Subset.trans h7 hsub, ih h8⟩
    · intro _; trivial
    · intro c cs ihc ihcs ⟨h1, h2⟩; exact ⟨ihc h1, ihcs h2⟩
  have hlift : ∀ (l : List (PatTree α)) (a₁ a₂ : Finset α), a₁ ⊆ a₂ →
      PatTree.Valid.ValidList r arity a₁ l → PatTree.Valid.ValidList r arity a₂ l := by
    intro l a1 a2 hs
    induction l with
    | nil => intro _; trivial
    | cons x xs ihx => intro ⟨h1, h2⟩; exact ⟨hvalid_mono a1 a2 hs x h1, ihx h2⟩
  have hrange_props : ∀ a : Nat,
      RTree.size.sizeList ((List.range a).map RTree.param : List (RTree α)) = 0 ∧
      RTree.paramList.paramListList ((List.range a).map RTree.param : List (RTree α)) =
        List.range a ∧
      RTree.maxArity.maxArityList ((List.range a).map RTree.param : List (RTree α)) = 0 ∧
      RTree.IsRanked.IsRankedList arity ((List.range a).map RTree.param : List (RTree α)) ∧
      RTree.labels.labelsList ((List.range a).map RTree.param : List (RTree α)) = ∅ := by
    intro a
    induction a with
    | zero =>
      simp [RTree.size.sizeList, RTree.paramList.paramListList, RTree.maxArity.maxArityList,
        RTree.IsRanked.IsRankedList, RTree.labels.labelsList]
    | succ k ih =>
      have hsz_app : ∀ xs ys : List (RTree α),
          RTree.size.sizeList (xs ++ ys) = RTree.size.sizeList xs + RTree.size.sizeList ys :=
        RTree.sizeList_append
      have hpl_app : ∀ xs ys : List (RTree α),
          RTree.paramList.paramListList (xs ++ ys) =
            RTree.paramList.paramListList xs ++ RTree.paramList.paramListList ys :=
        RTree.paramListList_append
      have hma_app : ∀ xs ys : List (RTree α),
          RTree.maxArity.maxArityList (xs ++ ys) =
            max (RTree.maxArity.maxArityList xs) (RTree.maxArity.maxArityList ys) :=
        RTree.maxArityList_append
      have hran_app : ∀ xs ys : List (RTree α),
          RTree.IsRanked.IsRankedList arity (xs ++ ys) ↔
            RTree.IsRanked.IsRankedList arity xs ∧ RTree.IsRanked.IsRankedList arity ys := by
        intro xs ys; induction xs with
        | nil => simp [RTree.IsRanked.IsRankedList]
        | cons x xs ihx => simp [RTree.IsRanked.IsRankedList, ihx, and_assoc]
      have hlab_app : ∀ xs ys : List (RTree α),
          RTree.labels.labelsList (xs ++ ys) =
            RTree.labels.labelsList xs ∪ RTree.labels.labelsList ys := by
        intro xs ys; induction xs with
        | nil => simp [RTree.labels.labelsList]
        | cons x xs ihx => simp [RTree.labels.labelsList, ihx, Finset.union_assoc]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        hsz_app, hpl_app, hma_app, hran_app, hlab_app,
        RTree.size.sizeList, RTree.size, RTree.paramList.paramListList, RTree.paramList,
        RTree.maxArity.maxArityList, RTree.maxArity, RTree.IsRanked.IsRankedList,
        RTree.IsRanked, RTree.labels.labelsList, RTree.labels]
      refine ⟨by omega, by simp [ih.2.1], by simp [ih.2.2.1], ⟨ih.2.2.2.1, trivial, trivial⟩,
        by simp [ih.2.2.2.2]⟩
  have hsubst_range : ∀ (xs : List (RTree α)),
      RTree.subst.substList xs ((List.range xs.length).map RTree.param) = xs := by
    have hgo : ∀ (args : List (RTree α)) (k : Nat), k ≤ args.length →
        RTree.subst.substList args ((List.range k).map RTree.param) = args.take k := by
      intro args k
      induction k with
      | zero => intro _; simp [RTree.subst.substList]
      | succ j ihj =>
        intro hle
        have hsub_app : ∀ xs ys : List (RTree α),
            RTree.subst.substList args (xs ++ ys) =
              RTree.subst.substList args xs ++ RTree.subst.substList args ys := by
          intro xs ys; induction xs with
          | nil => rfl
          | cons x xs ihx => simp [RTree.subst.substList, ihx]
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hsub_app,
          ihj (by omega), RTree.subst.substList, RTree.subst, List.getElem?_eq_getElem (by omega : j < args.length),
          Option.getD_some]
        rw [List.take_succ_eq_append_getElem (by omega)]
    intro xs; simpa using hgo xs xs.length (Nat.le_refl _)
  refine RTree.ind
    (P := fun t => t.paramList = [] → t.maxArity ≤ r → t.IsRanked arity →
      (PatTree.ofRTree t).eval = t ∧
      (PatTree.ofRTree t).totalSize = t.size ∧
      (PatTree.ofRTree t).Valid r arity t.labels ∧
      (PatTree.ofRTree t).WeightLe (r + 1))
    (Q := fun cs => RTree.paramList.paramListList cs = [] →
      RTree.maxArity.maxArityList cs ≤ r → RTree.IsRanked.IsRankedList arity cs →
      PatTree.eval.evalList (PatTree.ofRTree.ofRTreeList cs) = cs ∧
      (PatTree.ofRTree.ofRTreeList cs).length = cs.length ∧
      PatTree.totalSize.totalSizeList (PatTree.ofRTree.ofRTreeList cs) = RTree.size.sizeList cs ∧
      PatTree.Valid.ValidList r arity (RTree.labels.labelsList cs) (PatTree.ofRTree.ofRTreeList cs) ∧
      PatTree.WeightLe.WeightLeList (r + 1) (PatTree.ofRTree.ofRTreeList cs))
    ?_ ?_ ?_ ?_ t
  · intro _ hp; simp [RTree.paramList] at hp
  · intro f cs ih hp hma ⟨har, hrcs⟩
    simp only [RTree.paramList] at hp
    simp only [RTree.maxArity, Nat.max_le] at hma
    rcases ih hp hma.2 hrcs with ⟨hev, hlen, htsz, hval, hwt⟩
    rcases hrange_props cs.length with ⟨hrsz, hrpl, hrma, hrran, hrlab⟩
    have hpat_sz : (RTree.node f ((List.range cs.length).map RTree.param)).size = 1 := by
      simp [RTree.size, hrsz]
    have hpat_rk : (RTree.node f ((List.range cs.length).map RTree.param)).rank = cs.length := by
      simp [RTree.rank, RTree.paramList, hrpl]
    have hpat_val : (RTree.node f ((List.range cs.length).map RTree.param)).IsValid := by
      simp [RTree.IsValid, RTree.paramList, hpat_rk, hrpl]
    have hpat_tn : (RTree.node f ((List.range cs.length).map RTree.param)).totalNodes =
        1 + cs.length := by
      rw [RTree.totalNodes_eq_size_add_rank, hpat_sz, hpat_rk]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [PatTree.ofRTree, PatTree.eval, RTree.subst, hev, hsubst_range]
    · simp only [PatTree.ofRTree, PatTree.totalSize, RTree.size, hrsz, htsz]
    · refine ⟨hpat_val, by omega, by rw [hpat_rk, hlen], by rw [hlen]; exact hma.1,
        by simp [RTree.maxArity, hrma, hma.1], ⟨by simp [har], hrran⟩,
        by simp [RTree.labels, hrlab],
        hlift _ _ _ (by intro a ha; simp [RTree.labels, ha]) hval⟩
    · exact ⟨by omega, hwt⟩
  · intro _ _ _
    exact ⟨rfl, rfl, rfl, trivial, trivial⟩
  · intro c cs ihc ihcs hp hma ⟨hc, hcs⟩
    simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at hp
    simp only [RTree.maxArity.maxArityList, Nat.max_le] at hma
    rcases ihc hp.1 hma.1 hc with ⟨hev1, hsz1, hval1, hwt1⟩
    rcases ihcs hp.2 hma.2 hcs with ⟨hev2, hlen2, hsz2, hval2, hwt2⟩
    exact ⟨by simp [PatTree.ofRTree.ofRTreeList, PatTree.eval.evalList, hev1, hev2],
      by simp [PatTree.ofRTree.ofRTreeList, hlen2],
      by simp [PatTree.ofRTree.ofRTreeList, PatTree.totalSize.totalSizeList, RTree.size.sizeList,
        hsz1, hsz2],
      ⟨hvalid_mono _ _ (by simp [RTree.labels.labelsList]) _ hval1,
        hlift _ _ _ (by simp [RTree.labels.labelsList]) hval2⟩,
      ⟨hwt1, hwt2⟩⟩

/-- Helper: greedily merge a single child chain of arity `≤ 1` into parent pattern `pat` at
parameter slot `slot` whenever both weights are `≤ k`. -/
def mergeChain {α : Type} (k slot : Nat) : RTree α → PatTree α → RTree α × Option (PatTree α)
  | pat, .pnode vpat [] =>
    if pat.totalNodes ≤ k ∧ vpat.totalNodes ≤ k then
      (pat.composeAt vpat slot, none)
    else
      (pat, some (.pnode vpat []))
  | pat, .pnode vpat [v'] =>
    if pat.totalNodes ≤ k ∧ vpat.totalNodes ≤ k then
      mergeChain k slot (pat.composeAt vpat slot) v'
    else
      (pat, some (.pnode vpat [v']))
  | pat, .pnode vpat (v1 :: v2 :: rest) =>
    (pat, some (.pnode vpat (v1 :: v2 :: rest)))

/-- Helper: scan a list of already-shrunk children from left to right, merging every mergeable
child chain into `pat`. -/
def mergeChildren {α : Type} (k : Nat) :
    RTree α → List (PatTree α) → List (PatTree α) → RTree α × List (PatTree α)
  | pat, acc, [] => (pat, acc.reverse)
  | pat, acc, v :: vs =>
    match mergeChain k acc.length pat v with
    | (pat', none) => mergeChildren k pat' acc vs
    | (pat', some c') => mergeChildren k pat' (c' :: acc) vs

/-- Executable single-pass bottom-up `BU-Shrink` (GHJL15 Algorithm 1): shrinks children
recursively and merges every child chain of arity `≤ 1` while both weights stay `≤ k`. -/
def buShrinkPass {α : Type} (k : Nat) : PatTree α → PatTree α
  | .pnode pat cs =>
    let cs' := shrinkList cs
    let (pat', cs'') := mergeChildren k pat [] cs'
    .pnode pat' cs''
where
  -- Recursively shrink each child pattern tree.
  shrinkList : List (PatTree α) → List (PatTree α)
    | [] => []
    | c :: cs => buShrinkPass k c :: shrinkList cs

/-- Helper: optional child list conversion (`none ↦ []`, `some c ↦ [c]`). -/
def optToList {β : Type} : Option β → List β
  | none => []
  | some x => [x]

/-- Specification of `mergeChain`: preserves validity, semantics, totalSize, weight cap `M`,
`BUStopped`, increases `pat.totalNodes` monotonically, and leaves any surviving child unmergeable. -/
theorem mergeChain_spec {α : Type} [DecidableEq α]
    {r k M : Nat} {arity : α → Nat} {alph : Finset α} (hM : 2 * k ≤ M) :
    ∀ (v : PatTree α) (pat : RTree α) (ls rs : List (RTree α)),
      pat.IsValid → 1 ≤ pat.size → pat.rank = ls.length + 1 + rs.length →
      pat.maxArity ≤ r → pat.IsRanked arity → pat.labels ⊆ alph → pat.totalNodes ≤ M →
      v.Valid r arity alph → v.WeightLe M → v.BUStopped k →
      let res := mergeChain k ls.length pat v
      res.1.IsValid ∧
      1 ≤ res.1.size ∧
      res.1.rank = ls.length + (optToList res.2).length + rs.length ∧
      res.1.maxArity ≤ r ∧
      res.1.IsRanked arity ∧
      res.1.labels ⊆ alph ∧
      pat.totalNodes ≤ res.1.totalNodes ∧
      res.1.totalNodes ≤ M ∧
      res.1.size + (match res.2 with | none => 0 | some c => c.totalSize) =
        pat.size + v.totalSize ∧
      res.1.subst (ls ++ (optToList res.2).map PatTree.eval ++ rs) =
        pat.subst (ls ++ [v.eval] ++ rs) ∧
      (∀ c, res.2 = some c →
        c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k ∧
        (c.children.length ≤ 1 → k < res.1.totalNodes ∨ k < c.rootPat.totalNodes)) := by
  intro v
  refine PatTree.ind
    (P := fun v => ∀ (pat : RTree α) (ls rs : List (RTree α)),
      pat.IsValid → 1 ≤ pat.size → pat.rank = ls.length + 1 + rs.length →
      pat.maxArity ≤ r → pat.IsRanked arity → pat.labels ⊆ alph → pat.totalNodes ≤ M →
      v.Valid r arity alph → v.WeightLe M → v.BUStopped k →
      let res := mergeChain k ls.length pat v
      res.1.IsValid ∧ 1 ≤ res.1.size ∧
      res.1.rank = ls.length + (optToList res.2).length + rs.length ∧
      res.1.maxArity ≤ r ∧ res.1.IsRanked arity ∧ res.1.labels ⊆ alph ∧
      pat.totalNodes ≤ res.1.totalNodes ∧ res.1.totalNodes ≤ M ∧
      res.1.size + (match res.2 with | none => 0 | some c => c.totalSize) =
        pat.size + v.totalSize ∧
      res.1.subst (ls ++ (optToList res.2).map PatTree.eval ++ rs) =
        pat.subst (ls ++ [v.eval] ++ rs) ∧
      (∀ c, res.2 = some c →
        c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k ∧
        (c.children.length ≤ 1 → k < res.1.totalNodes ∨ k < c.rootPat.totalNodes)))
    (Q := fun cs => ∀ c ∈ cs, ∀ (pat : RTree α) (ls rs : List (RTree α)),
      pat.IsValid → 1 ≤ pat.size → pat.rank = ls.length + 1 + rs.length →
      pat.maxArity ≤ r → pat.IsRanked arity → pat.labels ⊆ alph → pat.totalNodes ≤ M →
      c.Valid r arity alph → c.WeightLe M → c.BUStopped k →
      let res := mergeChain k ls.length pat c
      res.1.IsValid ∧ 1 ≤ res.1.size ∧
      res.1.rank = ls.length + (optToList res.2).length + rs.length ∧
      res.1.maxArity ≤ r ∧ res.1.IsRanked arity ∧ res.1.labels ⊆ alph ∧
      pat.totalNodes ≤ res.1.totalNodes ∧ res.1.totalNodes ≤ M ∧
      res.1.size + (match res.2 with | none => 0 | some c' => c'.totalSize) =
        pat.size + c.totalSize ∧
      res.1.subst (ls ++ (optToList res.2).map PatTree.eval ++ rs) =
        pat.subst (ls ++ [c.eval] ++ rs) ∧
      (∀ c', res.2 = some c' →
        c'.Valid r arity alph ∧ c'.WeightLe M ∧ c'.BUStopped k ∧
        (c'.children.length ≤ 1 → k < res.1.totalNodes ∨ k < c'.rootPat.totalNodes)))
    ?_ ?_ ?_ v
  · intro vpat vcs ih pat ls rs hvp hszp hrkp hmap hranp hlabp htnp hv hwt hst
    rcases hv with ⟨hvv, hszv, hrkv, hlenv, hmav, hranv, hlabv, hvcs⟩
    cases vcs with
    | nil =>
      simp only [mergeChain]
      split_ifs with hcond
      · have hslot : ls.length < pat.rank := by omega
        rcases RTree.composeAt_spec hvp hvv hslot with ⟨hcv, hcrk, hcsz⟩
        have hctn := RTree.totalNodes_composeAt hvp hvv hslot
        have hvtn1 : 1 ≤ vpat.totalNodes := by
          rw [RTree.totalNodes_eq_size_add_rank]; omega
        have hsub_eq : (pat.composeAt vpat ls.length).subst (ls ++ rs) =
            pat.subst (ls ++ [vpat.subst []] ++ rs) := by
          have hlen_args : (ls ++ rs).length = pat.rank + vpat.rank - 1 := by
            simp only [List.length_append] at *; simp at hrkv; omega
          rw [RTree.subst_composeAt hvp hvv hslot hlen_args]
          simp only [hrkv, List.length_nil, List.take_zero, Nat.add_zero]
          rw [List.take_left, List.drop_left]
        have hrkv0 : vpat.rank = 0 := by simpa using hrkv
        dsimp only
        refine ⟨hcv, by omega, by simp [optToList, hcrk, hrkv0]; omega,
          RTree.maxArity_composeAt_le hmap hmav, RTree.isRanked_composeAt arity hranp hranv,
          Finset.Subset.trans (RTree.labels_composeAt_subset pat vpat ls.length)
            (Finset.union_subset hlabp hlabv),
          by omega, by omega,
          by simp [PatTree.totalSize, PatTree.totalSize.totalSizeList, hcsz],
          by simpa [optToList, PatTree.eval, PatTree.eval.evalList] using hsub_eq,
          fun _ hc => by cases hc⟩
      · refine ⟨hvp, hszp, by simp [optToList, hrkp], hmap, hranp, hlabp, Nat.le_refl _, htnp,
          rfl, by simp [optToList], fun c hc => ?_⟩
        injection hc with hc; subst hc
        refine ⟨⟨hvv, hszv, hrkv, hlenv, hmav, hranv, hlabv, hvcs⟩, hwt, hst, fun _ => ?_⟩
        simp only [PatTree.rootPat]; omega
    | cons v' rest =>
      cases rest with
      | nil =>
        simp only [mergeChain]
        split_ifs with hcond
        · have hslot : ls.length < pat.rank := by omega
          rcases RTree.composeAt_spec hvp hvv hslot with ⟨hcv, hcrk, hcsz⟩
          have hctn := RTree.totalNodes_composeAt hvp hvv hslot
          have hvtn1 : 1 ≤ vpat.totalNodes := by
            rw [RTree.totalNodes_eq_size_add_rank]; omega
          have hrec := ih v' (by simp) (pat.composeAt vpat ls.length) ls rs
            hcv (by omega) (by simp at hrkv; omega)
            (RTree.maxArity_composeAt_le hmap hmav) (RTree.isRanked_composeAt arity hranp hranv)
            (Finset.Subset.trans (RTree.labels_composeAt_subset pat vpat ls.length)
              (Finset.union_subset hlabp hlabv))
            (by omega) hvcs.1 hwt.2.1 hst.2.1
          have hsub_step : (pat.composeAt vpat ls.length).subst (ls ++ [v'.eval] ++ rs) =
              pat.subst (ls ++ [vpat.subst [v'.eval]] ++ rs) := by
            have hlen_args : (ls ++ [v'.eval] ++ rs).length = pat.rank + vpat.rank - 1 := by
              simp at hrkv ⊢; omega
            rw [RTree.subst_composeAt hvp hvv hslot hlen_args]
            have htk : (ls ++ [v'.eval] ++ rs).take ls.length = ls := by
              rw [List.append_assoc, List.take_left]
            have hmid : ((ls ++ [v'.eval] ++ rs).drop ls.length).take vpat.rank = [v'.eval] := by
              rw [List.append_assoc, List.drop_left, show vpat.rank = 1 by simp at hrkv; omega]
              simp
            have hdr : (ls ++ [v'.eval] ++ rs).drop (ls.length + vpat.rank) = rs := by
              rw [show vpat.rank = 1 by simp at hrkv; omega, List.append_assoc,
                show ls ++ ([v'.eval] ++ rs) = (ls ++ [v'.eval]) ++ rs by rw [List.append_assoc],
                show ls.length + 1 = (ls ++ [v'.eval]).length by simp, List.drop_left]
            rw [htk, hmid, hdr]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            le_trans (by omega) hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1,
            ?_, ?_, hrec.2.2.2.2.2.2.2.2.2.2⟩
          · simp only [PatTree.totalSize, PatTree.totalSize.totalSizeList]
            have := hrec.2.2.2.2.2.2.2.2.1; omega
          · rw [hrec.2.2.2.2.2.2.2.2.2.1, hsub_step]
            rfl
        · refine ⟨hvp, hszp, by simp [optToList, hrkp], hmap, hranp, hlabp, Nat.le_refl _, htnp,
            rfl, by simp [optToList], fun c hc => ?_⟩
          injection hc with hc; subst hc
          refine ⟨⟨hvv, hszv, hrkv, hlenv, hmav, hranv, hlabv, hvcs⟩, hwt, hst, fun _ => ?_⟩
          simp only [PatTree.rootPat]; omega
      | cons v2 rest2 =>
        simp only [mergeChain]
        refine ⟨hvp, hszp, by simp [optToList, hrkp], hmap, hranp, hlabp, Nat.le_refl _, htnp,
          trivial, by simp [optToList], fun c hc => ?_⟩
        injection hc with hc; subst hc
        refine ⟨⟨hvv, hszv, hrkv, hlenv, hmav, hranv, hlabv, hvcs⟩, hwt, hst, fun hlen1 => ?_⟩
        simp [PatTree.children] at hlen1
  · intro _ hc; cases hc
  · intro c cs ihc ihcs x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ihc
    · exact ihcs x hmem

/-- Helper: `ValidList`, `WeightLeList`, `StoppedList`, `StoppedChildren`, `totalSizeList`,
`evalList` over list append and reverse. -/
theorem patList_evalList_append {α : Type} (xs ys : List (PatTree α)) :
    PatTree.eval.evalList (xs ++ ys) = PatTree.eval.evalList xs ++ PatTree.eval.evalList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [PatTree.eval.evalList, ih]

/-- Helper: `totalSizeList` distributes over append. -/
theorem patList_totalSizeList_append {α : Type} (xs ys : List (PatTree α)) :
    PatTree.totalSize.totalSizeList (xs ++ ys) =
      PatTree.totalSize.totalSizeList xs + PatTree.totalSize.totalSizeList ys := by
  induction xs with
  | nil => simp [PatTree.totalSize.totalSizeList]
  | cons x xs ih => simp [PatTree.totalSize.totalSizeList, ih]; omega

/-- Helper: `ValidList` is equivalent to universal membership. -/
theorem patList_validList_iff {α : Type} [DecidableEq α] {r : Nat} {arity : α → Nat}
    {alph : Finset α} (xs : List (PatTree α)) :
    PatTree.Valid.ValidList r arity alph xs ↔ ∀ c ∈ xs, c.Valid r arity alph := by
  induction xs with
  | nil => simp [PatTree.Valid.ValidList]
  | cons x xs ih => simp [PatTree.Valid.ValidList, ih]

/-- Helper: `WeightLeList` is equivalent to universal membership. -/
theorem patList_weightLeList_iff {α : Type} {M : Nat} (xs : List (PatTree α)) :
    PatTree.WeightLe.WeightLeList M xs ↔ ∀ c ∈ xs, c.WeightLe M := by
  induction xs with
  | nil => simp [PatTree.WeightLe.WeightLeList]
  | cons x xs ih => simp [PatTree.WeightLe.WeightLeList, ih]

/-- Helper: `StoppedList` is equivalent to universal membership. -/
theorem patList_stoppedList_iff {α : Type} {k : Nat} (xs : List (PatTree α)) :
    PatTree.BUStopped.StoppedList k xs ↔ ∀ c ∈ xs, c.BUStopped k := by
  induction xs with
  | nil => simp [PatTree.BUStopped.StoppedList]
  | cons x xs ih => simp [PatTree.BUStopped.StoppedList, ih]

/-- Helper: `StoppedChildren` is equivalent to universal membership. -/
theorem patList_stoppedChildren_iff {α : Type} {k : Nat} (pat : RTree α) (xs : List (PatTree α)) :
    PatTree.BUStopped.StoppedChildren k pat xs ↔
      ∀ c ∈ xs, c.children.length ≤ 1 → k < pat.totalNodes ∨ k < c.rootPat.totalNodes := by
  induction xs with
  | nil => simp [PatTree.BUStopped.StoppedChildren]
  | cons x xs ih => simp [PatTree.BUStopped.StoppedChildren, ih]

/-- Helper: `evalList (xs.reverse)` equals `(evalList xs).reverse`. -/
theorem patList_evalList_reverse {α : Type} (xs : List (PatTree α)) :
    PatTree.eval.evalList xs.reverse = (PatTree.eval.evalList xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [PatTree.eval.evalList, patList_evalList_append, ih]

/-- Helper: `totalSizeList (xs.reverse) = totalSizeList xs`. -/
theorem patList_totalSizeList_reverse {α : Type} (xs : List (PatTree α)) :
    PatTree.totalSize.totalSizeList xs.reverse = PatTree.totalSize.totalSizeList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [PatTree.totalSize.totalSizeList, patList_totalSizeList_append, ih]; omega

/-- Specification of `mergeChildren`: preserves all `PatTree` invariants and produces a
`BUStopped` parent-children boundary. -/
theorem mergeChildren_spec {α : Type} [DecidableEq α]
    {r k M : Nat} {arity : α → Nat} {alph : Finset α} (hM : 2 * k ≤ M) :
    ∀ (vs acc : List (PatTree α)) (pat : RTree α),
      pat.IsValid → 1 ≤ pat.size → pat.rank = acc.length + vs.length →
      acc.length + vs.length ≤ r →
      pat.maxArity ≤ r → pat.IsRanked arity → pat.labels ⊆ alph → pat.totalNodes ≤ M →
      (∀ c ∈ acc, c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k ∧
        (c.children.length ≤ 1 → k < pat.totalNodes ∨ k < c.rootPat.totalNodes)) →
      (∀ c ∈ vs, c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k) →
      let res := mergeChildren k pat acc vs
      res.1.IsValid ∧
      1 ≤ res.1.size ∧
      res.1.rank = res.2.length ∧
      res.2.length ≤ r ∧
      res.1.maxArity ≤ r ∧
      res.1.IsRanked arity ∧
      res.1.labels ⊆ alph ∧
      res.1.totalNodes ≤ M ∧
      res.1.size + PatTree.totalSize.totalSizeList res.2 =
        pat.size + PatTree.totalSize.totalSizeList acc + PatTree.totalSize.totalSizeList vs ∧
      res.1.subst (PatTree.eval.evalList res.2) =
        pat.subst (PatTree.eval.evalList (acc.reverse ++ vs)) ∧
      (∀ c ∈ res.2, c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k ∧
        (c.children.length ≤ 1 → k < res.1.totalNodes ∨ k < c.rootPat.totalNodes)) := by
  intro vs
  induction vs with
  | nil =>
    intro acc pat hvp hszp hrkp hlenr hmap hranp hlabp htnp hacc _
    simp only [mergeChildren, List.length_nil, Nat.add_zero] at hrkp hlenr ⊢
    refine ⟨hvp, hszp, by simp [hrkp], by simp [hlenr], hmap, hranp, hlabp, htnp,
      by simp [PatTree.totalSize.totalSizeList, patList_totalSizeList_reverse],
      by simp, fun c hc => hacc c (List.mem_reverse.mp hc)⟩
  | cons v vs ih =>
    intro acc pat hvp hszp hrkp hlenr hmap hranp hlabp htnp hacc hvs
    rcases hvs v (by simp) with ⟨hv_val, hv_wt, hv_st⟩
    have hlen_eval : ∀ l : List (PatTree α), (PatTree.eval.evalList l).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ihx => simp [PatTree.eval.evalList, ihx]
    have hlen_ls : (PatTree.eval.evalList acc.reverse).length = acc.length := by
      rw [hlen_eval, List.length_reverse]
    have hlen_rs : (PatTree.eval.evalList vs).length = vs.length := hlen_eval vs
    have hmc := mergeChain_spec (r := r) (k := k) (M := M) (arity := arity) (alph := alph) hM
      v pat (PatTree.eval.evalList acc.reverse) (PatTree.eval.evalList vs)
      hvp hszp (by simp at hrkp; omega) hmap hranp hlabp htnp hv_val hv_wt hv_st
    simp only [hlen_ls] at hmc
    simp only [mergeChildren]
    cases hres : mergeChain k acc.length pat v with
    | mk pat' oc =>
      rw [hres] at hmc
      cases oc with
      | none =>
        dsimp only [optToList] at hmc ⊢
        have hrec := ih acc pat' hmc.1 hmc.2.1 (by simp at hmc; omega)
          (by simp at hlenr; omega) hmc.2.2.2.1 hmc.2.2.2.2.1 hmc.2.2.2.2.2.1
          hmc.2.2.2.2.2.2.2.1
          (fun c hc => by
            rcases hacc c hc with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, fun hl => by
              rcases h4 hl with hlt | hlt
              · exact Or.inl (lt_of_lt_of_le hlt hmc.2.2.2.2.2.2.1)
              · exact Or.inr hlt⟩)
          (fun c hc => hvs c (by simp [hc]))
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, hrec.2.2.2.2.2.2.2.2.2.2⟩
        · simp only [PatTree.totalSize.totalSizeList]
          have := hrec.2.2.2.2.2.2.2.2.1
          have := hmc.2.2.2.2.2.2.2.2.1
          omega
        · rw [hrec.2.2.2.2.2.2.2.2.2.1, patList_evalList_append]
          have hsub := hmc.2.2.2.2.2.2.2.2.2.1
          simp only [List.map_nil, List.append_nil] at hsub
          rw [hsub, patList_evalList_append, PatTree.eval.evalList]
          simp [List.append_assoc]
      | some c' =>
        dsimp only [optToList] at hmc ⊢
        rcases hmc.2.2.2.2.2.2.2.2.2.2 c' rfl with ⟨hc_val, hc_wt, hc_st, hc_stop⟩
        have hrec := ih (c' :: acc) pat' hmc.1 hmc.2.1 (by simp at hmc ⊢; omega)
          (by simp at hlenr ⊢; omega) hmc.2.2.2.1 hmc.2.2.2.2.1 hmc.2.2.2.2.2.1
          hmc.2.2.2.2.2.2.2.1
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact ⟨hc_val, hc_wt, hc_st, hc_stop⟩
            · rcases hacc c hmem with ⟨h1, h2, h3, h4⟩
              exact ⟨h1, h2, h3, fun hl => by
                rcases h4 hl with hlt | hlt
                · exact Or.inl (lt_of_lt_of_le hlt hmc.2.2.2.2.2.2.1)
                · exact Or.inr hlt⟩)
          (fun c hc => hvs c (by simp [hc]))
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, hrec.2.2.2.2.2.2.2.2.2.2⟩
        · simp only [PatTree.totalSize.totalSizeList] at hrec ⊢
          have := hrec.2.2.2.2.2.2.2.2.1
          have := hmc.2.2.2.2.2.2.2.2.1
          omega
        · rw [hrec.2.2.2.2.2.2.2.2.2.1, List.reverse_cons, List.append_assoc,
            patList_evalList_append, patList_evalList_append, PatTree.eval.evalList]
          have hsub := hmc.2.2.2.2.2.2.2.2.2.1
          simp only [List.map_cons, List.map_nil, List.append_assoc] at hsub
          rw [show PatTree.eval.evalList acc.reverse ++ ([c'.eval] ++ PatTree.eval.evalList vs) =
              PatTree.eval.evalList acc.reverse ++ c'.eval :: PatTree.eval.evalList vs by simp] at hsub
          simpa [patList_evalList_append, PatTree.eval.evalList, List.append_assoc] using hsub

/-- Specification of `buShrinkPass`: preserves exact `eval`, `totalSize`, `Valid`, caps all
weights by `M` (whenever `2 * k ≤ M` and input weights are `≤ M`), and produces `BUStopped k`. -/
theorem buShrinkPass_spec {α : Type} [DecidableEq α]
    {r k M : Nat} {arity : α → Nat} {alph : Finset α} (hM : 2 * k ≤ M) (tp : PatTree α) :
    tp.Valid r arity alph → tp.WeightLe M →
    (buShrinkPass k tp).eval = tp.eval ∧
    (buShrinkPass k tp).totalSize = tp.totalSize ∧
    (buShrinkPass k tp).Valid r arity alph ∧
    (buShrinkPass k tp).WeightLe M ∧
    (buShrinkPass k tp).BUStopped k := by
  refine PatTree.ind
    (P := fun tp => tp.Valid r arity alph → tp.WeightLe M →
      (buShrinkPass k tp).eval = tp.eval ∧
      (buShrinkPass k tp).totalSize = tp.totalSize ∧
      (buShrinkPass k tp).Valid r arity alph ∧
      (buShrinkPass k tp).WeightLe M ∧
      (buShrinkPass k tp).BUStopped k)
    (Q := fun cs => PatTree.Valid.ValidList r arity alph cs →
      PatTree.WeightLe.WeightLeList M cs →
      PatTree.eval.evalList (buShrinkPass.shrinkList k cs) = PatTree.eval.evalList cs ∧
      (buShrinkPass.shrinkList k cs).length = cs.length ∧
      PatTree.totalSize.totalSizeList (buShrinkPass.shrinkList k cs) =
        PatTree.totalSize.totalSizeList cs ∧
      ∀ c ∈ buShrinkPass.shrinkList k cs, c.Valid r arity alph ∧ c.WeightLe M ∧ c.BUStopped k)
    ?_ ?_ ?_ tp
  · intro pat cs ih ⟨hvp, hszp, hrkp, hlenr, hmap, hranp, hlabp, hvcs⟩ ⟨htnp, hwtcs⟩
    rcases ih hvcs hwtcs with ⟨hevcs, hlencs, htszcs, hallcs⟩
    have hmc := mergeChildren_spec (r := r) (k := k) (M := M) (arity := arity) (alph := alph) hM
      (buShrinkPass.shrinkList k cs) [] pat hvp hszp (by simp [hrkp, hlencs])
      (by simp [hlenr, hlencs]) hmap hranp hlabp htnp (fun _ hc => by cases hc) hallcs
    simp only [buShrinkPass]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [PatTree.eval]
      rw [hmc.2.2.2.2.2.2.2.2.2.1]
      simp [hevcs]
    · simp only [PatTree.totalSize]
      have := hmc.2.2.2.2.2.2.2.2.1
      simp only [PatTree.totalSize.totalSizeList, Nat.add_zero] at this
      omega
    · refine ⟨hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2.1, hmc.2.2.2.2.2.1,
        hmc.2.2.2.2.2.2.1, (patList_validList_iff _).mpr (fun c hc => (hmc.2.2.2.2.2.2.2.2.2.2 c hc).1)⟩
    · exact ⟨hmc.2.2.2.2.2.2.2.1,
        (patList_weightLeList_iff _).mpr (fun c hc => (hmc.2.2.2.2.2.2.2.2.2.2 c hc).2.1)⟩
    · exact ⟨(patList_stoppedChildren_iff _ _).mpr (fun c hc => (hmc.2.2.2.2.2.2.2.2.2.2 c hc).2.2.2),
        (patList_stoppedList_iff _).mpr (fun c hc => (hmc.2.2.2.2.2.2.2.2.2.2 c hc).2.2.1)⟩
  · intro _ _; exact ⟨rfl, rfl, rfl, fun _ hc => by cases hc⟩
  · intro c cs ihc ihcs ⟨hvc, hvcs⟩ ⟨hwtc, hwtcs⟩
    rcases ihc hvc hwtc with ⟨hev1, hsz1, hval1, hwt1, hst1⟩
    rcases ihcs hvcs hwtcs with ⟨hev2, hlen2, hsz2, hall2⟩
    refine ⟨by simp [buShrinkPass.shrinkList, PatTree.eval.evalList, hev1, hev2],
      by simp [buShrinkPass.shrinkList, hlen2],
      by simp [buShrinkPass.shrinkList, PatTree.totalSize.totalSizeList, hsz1, hsz2],
      fun x hx => by
        simp only [buShrinkPass.shrinkList, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨hval1, hwt1, hst1⟩
        · exact hall2 x hmem⟩

/-- Number of nodes in `tp` with arity `≤ 1` (including the root). -/
def PatTree.smallArityAll {α : Type} : PatTree α → Nat
  | .pnode _ cs => (if cs.length ≤ 1 then 1 else 0) + smallArityAllList cs
where
  -- Sum of `smallArityAll` over sibling trees.
  smallArityAllList : List (PatTree α) → Nat
    | [] => 0
    | c :: cs => c.smallArityAll + smallArityAllList cs

/-- Number of non-root nodes in `tp` with arity `≤ 1`. -/
def PatTree.smallArityNonRoot {α : Type} : PatTree α → Nat
  | .pnode _ cs => PatTree.smallArityAll.smallArityAllList cs

/-- Number of heavy nodes in `tp` (`k < pat.totalNodes`). -/
def PatTree.heavyCount {α : Type} (k : Nat) : PatTree α → Nat
  | .pnode pat cs => (if k < pat.totalNodes then 1 else 0) + heavyCountList cs
where
  -- Sum of `heavyCount` over sibling trees.
  heavyCountList : List (PatTree α) → Nat
    | [] => 0
    | c :: cs => c.heavyCount k + heavyCountList cs

/-- In any rooted tree, `size + 1 ≤ 2 * smallArityAll`. -/
theorem PatTree.size_add_one_le_two_mul_smallArityAll {α : Type} (tp : PatTree α) :
    tp.size + 1 ≤ 2 * tp.smallArityAll := by
  refine PatTree.ind
    (P := fun tp => tp.size + 1 ≤ 2 * tp.smallArityAll)
    (Q := fun cs => PatTree.size.sizeList cs + cs.length ≤
      2 * PatTree.smallArityAll.smallArityAllList cs)
    ?_ ?_ ?_ tp
  · intro _ cs ih
    simp only [PatTree.size, PatTree.smallArityAll]
    split_ifs with h1 <;> omega
  · simp [PatTree.size.sizeList, PatTree.smallArityAll.smallArityAllList]
  · intro c cs ihc ihcs
    simp only [PatTree.size.sizeList, PatTree.smallArityAll.smallArityAllList, List.length_cons]
    omega

/-- Heavy-node weight lower bound: `k * heavyCount k tp ≤ tp.totalWeight`. -/
theorem PatTree.mul_heavyCount_le_totalWeight {α : Type} (k : Nat) (tp : PatTree α) :
    k * tp.heavyCount k ≤ tp.totalWeight := by
  refine PatTree.ind
    (P := fun tp => k * tp.heavyCount k ≤ tp.totalWeight)
    (Q := fun cs => k * PatTree.heavyCount.heavyCountList k cs ≤
      PatTree.totalWeight.totalWeightList cs)
    ?_ ?_ ?_ tp
  · intro pat cs ih
    simp only [PatTree.heavyCount, PatTree.totalWeight, Nat.mul_add]
    split_ifs with hlt <;> omega
  · simp [PatTree.heavyCount.heavyCountList, PatTree.totalWeight.totalWeightList]
  · intro c cs ihc ihcs
    simp only [PatTree.heavyCount.heavyCountList, PatTree.totalWeight.totalWeightList, Nat.mul_add]
    omega

/-- Local charging inequality for `BUStopped k` pattern trees:
`smallArityNonRoot tp + (if tp.children.length ≤ 1 ∧ k < tp.rootPat.totalNodes then 1 else 0) ≤
  max 2 r * heavyCount k tp`. -/
theorem PatTree.smallArityNonRoot_le_heavy {α : Type} [DecidableEq α]
    {r k : Nat} {arity : α → Nat} {alph : Finset α} (tp : PatTree α) :
    tp.Valid r arity alph → tp.BUStopped k →
    tp.smallArityNonRoot +
      (if tp.children.length ≤ 1 ∧ k < tp.rootPat.totalNodes then 1 else 0) ≤
        max 2 r * tp.heavyCount k := by
  set M := max 2 r
  have hM2 : 2 ≤ M := le_max_left 2 r
  have hMr : r ≤ M := le_max_right 2 r
  refine PatTree.ind
    (P := fun tp => tp.Valid r arity alph → tp.BUStopped k →
      tp.smallArityNonRoot +
        (if tp.children.length ≤ 1 ∧ k < tp.rootPat.totalNodes then 1 else 0) ≤
          M * tp.heavyCount k)
    (Q := fun cs => PatTree.Valid.ValidList r arity alph cs →
      PatTree.BUStopped.StoppedList k cs →
      PatTree.smallArityAll.smallArityAllList cs ≤
        M * PatTree.heavyCount.heavyCountList k cs + cs.length ∧
      (∀ pat : RTree α, PatTree.BUStopped.StoppedChildren k pat cs → pat.totalNodes ≤ k →
        PatTree.smallArityAll.smallArityAllList cs ≤
          M * PatTree.heavyCount.heavyCountList k cs))
    ?_ ?_ ?_ tp
  · intro pat cs ih ⟨_, _, _, hlenr, _, _, _, hvcs⟩ ⟨hstc, hstl⟩
    rcases ih hvcs hstl with ⟨hgen, hlight⟩
    simp only [PatTree.smallArityNonRoot, PatTree.children, PatTree.rootPat, PatTree.heavyCount]
    by_cases hheavy : k < pat.totalNodes
    · simp only [hheavy, and_true, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      split_ifs with hlen1
      · omega
      · omega
    · have hle : pat.totalNodes ≤ k := by omega
      have hl := hlight pat hstc hle
      simp only [hheavy, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      exact hl
  · intro _ _
    exact ⟨by simp [PatTree.smallArityAll.smallArityAllList, PatTree.heavyCount.heavyCountList],
      fun _ _ _ => by simp [PatTree.smallArityAll.smallArityAllList,
        PatTree.heavyCount.heavyCountList]⟩
  · intro c cs ihc ihcs ⟨hvc, hvcs⟩ ⟨hstc, hstcs⟩
    have hc := ihc hvc hstc
    rcases ihcs hvcs hstcs with ⟨hgen, hlight⟩
    have hsplit : c.smallArityAll =
        (if c.children.length ≤ 1 then 1 else 0) + c.smallArityNonRoot := by
      cases c; rfl
    refine ⟨?_, ?_⟩
    · simp only [PatTree.smallArityAll.smallArityAllList, PatTree.heavyCount.heavyCountList,
        List.length_cons, Nat.mul_add, hsplit]
      split_ifs at hc ⊢ <;> omega
    · intro pat ⟨hstop1, hstop2⟩ hle
      have h2 := hlight pat hstop2 hle
      simp only [PatTree.smallArityAll.smallArityAllList, PatTree.heavyCount.heavyCountList,
        Nat.mul_add, hsplit]
      by_cases hc1 : c.children.length ≤ 1
      · have hch : k < c.rootPat.totalNodes := by
          rcases hstop1 hc1 with h | h
          · omega
          · exact h
        simp only [hc1, hch, and_self, ↓reduceIte] at hc ⊢
        omega
      · simp only [hc1, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hc ⊢
        omega

/-- **GHJL15 Lemma 18** (`lemma:size_pattern_tree`): any valid `BUStopped k` pattern tree `tp`
of max arity `≤ r` (`r ≥ 1`) representing a tree of size `n = tp.totalSize` satisfies
`k * (tp.size - 1) ≤ 4 * r * n` (and hence `k * (tp.size - 2) ≤ 4 * r * n`). -/
theorem ghjl15_lemma18_bushrink_pattern_tree_size {α : Type} [DecidableEq α]
    {r k : Nat} {arity : α → Nat} {alph : Finset α} (hr : 1 ≤ r)
    (tp : PatTree α) (hv : tp.Valid r arity alph) (hst : tp.BUStopped k) :
    tp.size - 1 ≤ 2 * r * tp.heavyCount k ∧
    k * (tp.size - 1) ≤ 4 * r * tp.totalSize ∧
    k * (tp.size - 2) ≤ 4 * r * tp.totalSize := by
  have htw := tp.totalWeight_spec hv
  have hhw := tp.mul_heavyCount_le_totalWeight k
  have hcharge := tp.smallArityNonRoot_le_heavy hv hst
  have hsz_le : tp.size - 1 ≤ 2 * r * tp.heavyCount k := by
    by_cases hr1 : r = 1
    · subst hr1
      -- When `r = 1`, every non-root node has arity `≤ 1`, so `smallArityNonRoot = size - 1`.
      have hsr_eq : ∀ u : PatTree α, u.Valid 1 arity alph → u.smallArityAll = u.size := by
        refine PatTree.ind
          (P := fun u => u.Valid 1 arity alph → u.smallArityAll = u.size)
          (Q := fun cs => PatTree.Valid.ValidList 1 arity alph cs →
            PatTree.smallArityAll.smallArityAllList cs = PatTree.size.sizeList cs)
          ?_ ?_ ?_
        · intro pat cs ih ⟨_, _, _, hlen1, _, _, _, hvcs⟩
          simp [PatTree.smallArityAll, PatTree.size, hlen1, ih hvcs]
        · intro _; rfl
        · intro c cs ihc ihcs ⟨h1, h2⟩
          simp [PatTree.smallArityAll.smallArityAllList, PatTree.size.sizeList, ihc h1, ihcs h2]
      have hnr : tp.smallArityNonRoot = tp.size - 1 := by
        cases tp with
        | pnode pat cs =>
          have h1 : (PatTree.pnode pat cs).smallArityAll = (PatTree.pnode pat cs).size := hsr_eq _ hv
          have hlen1 : cs.length ≤ 1 := hv.2.2.2.1
          simp only [PatTree.smallArityNonRoot, PatTree.smallArityAll, PatTree.size, hlen1,
            ↓reduceIte] at h1 ⊢
          omega
      have hm : max 2 1 = 2 := by decide
      rw [hm] at hcharge
      omega
    · have hr2 : 2 ≤ r := by omega
      have hm : max 2 r = r := Nat.max_eq_right hr2
      rw [hm] at hcharge
      have hsa := tp.size_add_one_le_two_mul_smallArityAll
      have hrel : tp.smallArityAll ≤ 1 + tp.smallArityNonRoot := by
        cases tp with
        | pnode pat cs =>
          simp only [PatTree.smallArityAll, PatTree.smallArityNonRoot]
          split_ifs <;> omega
      have h2r : 2 * (r * tp.heavyCount k) = 2 * r * tp.heavyCount k := by ring
      omega
  have hk_mul : k * (tp.size - 1) ≤ 4 * r * tp.totalSize := by
    calc
      k * (tp.size - 1) ≤ k * (2 * r * tp.heavyCount k) := Nat.mul_le_mul_left k hsz_le
      _ = 2 * r * (k * tp.heavyCount k) := by ring
      _ ≤ 2 * r * tp.totalWeight := Nat.mul_le_mul_left (2 * r) hhw
      _ ≤ 2 * r * (2 * tp.totalSize) := Nat.mul_le_mul_left (2 * r) (by omega)
      _ = 4 * r * tp.totalSize := by ring
  exact ⟨hsz_le, hk_mul, le_trans (Nat.mul_le_mul_left k (by omega)) hk_mul⟩

/-- Encode any pattern `p : RTree α` as a parameter-free `RTree (Sum α Nat)` by turning each
parameter leaf `.param j` into a constant `.node (.inr j) []`. -/
def encodePat {α : Type} : RTree α → RTree (Sum α Nat)
  | .param j => .node (.inr j) []
  | .node f cs => .node (.inl f) (encodeList cs)
where
  -- Encode each child tree.
  encodeList : List (RTree α) → List (RTree (Sum α Nat))
    | [] => []
    | c :: cs => encodePat c :: encodeList cs

/-- `encodePat` is injective. -/
theorem encodePat_injective {α : Type} : Function.Injective (@encodePat α) := by
  intro t₁
  refine RTree.ind
    (P := fun t₁ => ∀ t₂, encodePat t₁ = encodePat t₂ → t₁ = t₂)
    (Q := fun cs₁ => ∀ cs₂, encodePat.encodeList cs₁ = encodePat.encodeList cs₂ → cs₁ = cs₂)
    ?_ ?_ ?_ ?_ t₁
  · intro j t₂ heq
    cases t₂ with
    | param j' => simp [encodePat] at heq; subst heq; rfl
    | node _ _ => simp [encodePat] at heq
  · intro f cs ih t₂ heq
    cases t₂ with
    | param _ => simp [encodePat] at heq
    | node f' cs' =>
      simp [encodePat] at heq
      rcases heq with ⟨rfl, hcs⟩
      rw [ih cs' hcs]
  · intro cs₂ heq
    cases cs₂ with
    | nil => rfl
    | cons _ _ => simp [encodePat.encodeList] at heq
  · intro c cs ihc ihcs cs₂ heq
    cases cs₂ with
    | nil => simp [encodePat.encodeList] at heq
    | cons c' cs' =>
      simp [encodePat.encodeList] at heq
      rw [ihc c' heq.1, ihcs cs' heq.2]

/-- Properties of `encodePat p`: parameter-free, `size = p.totalNodes`, and labels inside
`p.labels.image Sum.inl ∪ (Finset.range r).image Sum.inr` when `p` has params `< r`. -/
theorem encodePat_spec {α : Type} [DecidableEq α] (r : Nat) (p : RTree α) :
    (∀ j ∈ p.paramList, j < r) →
    (encodePat p).paramList = [] ∧
    (encodePat p).size = p.totalNodes ∧
    (encodePat p).labels ⊆ p.labels.image Sum.inl ∪ (Finset.range r).image Sum.inr := by
  refine RTree.ind
    (P := fun p => (∀ j ∈ p.paramList, j < r) →
      (encodePat p).paramList = [] ∧
      (encodePat p).size = p.totalNodes ∧
      (encodePat p).labels ⊆ p.labels.image Sum.inl ∪ (Finset.range r).image Sum.inr)
    (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j < r) →
      RTree.paramList.paramListList (encodePat.encodeList cs) = [] ∧
      RTree.size.sizeList (encodePat.encodeList cs) = RTree.totalNodes.totalNodesList cs ∧
      RTree.labels.labelsList (encodePat.encodeList cs) ⊆
        (RTree.labels.labelsList cs).image Sum.inl ∪ (Finset.range r).image Sum.inr)
    ?_ ?_ ?_ ?_ p
  · intro j hj
    have hlt : j < r := hj j (by simp [RTree.paramList])
    refine ⟨by simp [encodePat, RTree.paramList, RTree.paramList.paramListList],
      by simp [encodePat, RTree.size, RTree.size.sizeList, RTree.totalNodes], ?_⟩
    intro x hx
    simp only [encodePat, RTree.labels, RTree.labels.labelsList, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hx
    subst hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt, rfl⟩)
  · intro f cs ih h
    rcases ih h with ⟨hp, hsz, hlab⟩
    refine ⟨by simp [encodePat, RTree.paramList, hp],
      by simp [encodePat, RTree.size, RTree.totalNodes, hsz], ?_⟩
    intro x hx
    simp only [encodePat, RTree.labels, Finset.mem_insert] at hx
    rcases hx with rfl | hcs
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, by simp [RTree.labels], rfl⟩)
    · rcases Finset.mem_union.mp (hlab hcs) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, by simp [RTree.labels, ha], rfl⟩)
      · exact Finset.mem_union_right _ h2
  · intro _; exact ⟨rfl, rfl, by simp [encodePat.encodeList, RTree.labels.labelsList]⟩
  · intro c cs ihc ihcs h
    simp only [RTree.paramList.paramListList, List.mem_append] at h
    rcases ihc (fun j hj => h j (Or.inl hj)) with ⟨hp1, hsz1, hlab1⟩
    rcases ihcs (fun j hj => h j (Or.inr hj)) with ⟨hp2, hsz2, hlab2⟩
    refine ⟨by simp [encodePat.encodeList, RTree.paramList.paramListList, hp1, hp2],
      by simp [encodePat.encodeList, RTree.size.sizeList, RTree.totalNodes.totalNodesList, hsz1, hsz2],
      ?_⟩
    intro x hx
    simp only [encodePat.encodeList, RTree.labels.labelsList, Finset.mem_union] at hx
    rcases hx with h1 | h2
    · rcases Finset.mem_union.mp (hlab1 h1) with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, by simp [RTree.labels.labelsList, ha], rfl⟩)
      · exact Finset.mem_union_right _ hr
    · rcases Finset.mem_union.mp (hlab2 h2) with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, by simp [RTree.labels.labelsList, ha], rfl⟩)
      · exact Finset.mem_union_right _ hr

/-- Minimal DAG of the pattern forest of `tp`: union of `rtreeSubtrees (encodePat p)` over all
patterns `p` in `tp`. -/
def PatTree.forestDAG {α : Type} [DecidableEq α] (tp : PatTree α) : Finset (RTree (Sum α Nat)) :=
  tp.patterns.biUnion (fun p => rtreeSubtrees (encodePat p))

/-- Subtree invariants for `rtreeSubtrees`: every subtree `w ∈ rtreeSubtrees t` of a
parameter-free tree `t` is parameter-free with `1 ≤ w.size ≤ t.size` and `w.labels ⊆ t.labels`. -/
theorem rtreeSubtrees_props {β : Type} [DecidableEq β] (t : RTree β) :
    t.paramList = [] →
    ∀ w ∈ rtreeSubtrees t, w.paramList = [] ∧ 1 ≤ w.size ∧ w.size ≤ t.size ∧ w.labels ⊆ t.labels := by
  refine RTree.ind
    (P := fun t => t.paramList = [] →
      ∀ w ∈ rtreeSubtrees t, w.paramList = [] ∧ 1 ≤ w.size ∧ w.size ≤ t.size ∧ w.labels ⊆ t.labels)
    (Q := fun cs => RTree.paramList.paramListList cs = [] →
      ∀ w ∈ rtreeSubtrees.subtreesList cs,
        w.paramList = [] ∧ 1 ≤ w.size ∧ w.size ≤ RTree.size.sizeList cs ∧
        w.labels ⊆ RTree.labels.labelsList cs)
    ?_ ?_ ?_ ?_ t
  · intro _ hp; simp [RTree.paramList] at hp
  · intro f cs ih hp w hw
    simp only [RTree.paramList] at hp
    simp only [rtreeSubtrees, Finset.mem_insert] at hw
    rcases hw with rfl | hcs
    · exact ⟨hp, by simp [RTree.size], Nat.le_refl _, Finset.Subset.rfl⟩
    · rcases ih hp w hcs with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simp [RTree.size]; omega,
        Finset.Subset.trans h4 (by intro a ha; simp [RTree.labels, ha])⟩
  · intro _ w hw; simp [rtreeSubtrees.subtreesList] at hw
  · intro c cs ihc ihcs hp w hw
    simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at hp
    simp only [rtreeSubtrees.subtreesList, Finset.mem_union] at hw
    rcases hw with hc | hcs
    · rcases ihc hp.1 w hc with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simp [RTree.size.sizeList]; omega,
        Finset.Subset.trans h4 (by simp [RTree.labels.labelsList])⟩
    · rcases ihcs hp.2 w hcs with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simp [RTree.size.sizeList]; omega,
        Finset.Subset.trans h4 (by simp [RTree.labels.labelsList])⟩

/-- Counting bound on `tp.forestDAG` via **GHJL15 Lemma 2**: if `tp` is valid with labels in
`alph` (`|alph| = σ`), max rank `≤ r`, and every pattern weight `≤ 2 * k` (`k ≥ 1`), then
`tp.patterns.card ≤ tp.forestDAG.card ≤ (6 * (σ + r)) ^ (2 * k) = (36 * (σ + r) ^ 2) ^ k`. -/
theorem PatTree.forestDAG_card_le {α : Type} [DecidableEq α]
    {r k : Nat} {arity : α → Nat} {alph : Finset α} (hk : 1 ≤ k)
    (tp : PatTree α) (hv : tp.Valid r arity alph) (hwt : tp.WeightLe (2 * k)) :
    tp.patterns.card ≤ tp.forestDAG.card ∧
    tp.forestDAG.card ≤ (36 * (alph.card + r) ^ 2) ^ k := by
  have hpat_props : ∀ p ∈ tp.patterns,
      p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.labels ⊆ alph ∧ p.totalNodes ≤ 2 * k := by
    refine PatTree.ind
      (P := fun u => u.Valid r arity alph → u.WeightLe (2 * k) →
        ∀ p ∈ u.patterns,
          p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.labels ⊆ alph ∧ p.totalNodes ≤ 2 * k)
      (Q := fun cs => PatTree.Valid.ValidList r arity alph cs →
        PatTree.WeightLe.WeightLeList (2 * k) cs →
        ∀ p ∈ PatTree.patterns.patternsList cs,
          p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.labels ⊆ alph ∧ p.totalNodes ≤ 2 * k)
      ?_ ?_ ?_ tp hv hwt
    · intro pat cs ih ⟨h1, h2, h3, h4, _, _, h7, h8⟩ ⟨hw1, hw2⟩ p hp
      simp only [PatTree.patterns, Finset.mem_insert] at hp
      rcases hp with rfl | hcs
      · exact ⟨h1, h2, by omega, h7, hw1⟩
      · exact ih h8 hw2 p hcs
    · intro _ _ _ hp; simp [PatTree.patterns.patternsList] at hp
    · intro c cs ihc ihcs ⟨h1, h2⟩ ⟨w1, w2⟩ p hp
      simp only [PatTree.patterns.patternsList, Finset.mem_union] at hp
      rcases hp with h | h
      · exact ihc h1 w1 p h
      · exact ihcs h2 w2 p h
  have hpat_le : tp.patterns.card ≤ tp.forestDAG.card := by
    have hsub : tp.patterns.image encodePat ⊆ tp.forestDAG := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, self_mem_rtreeSubtrees _⟩
    rw [← Finset.card_image_of_injective tp.patterns encodePat_injective]
    exact Finset.card_le_card hsub
  set alphSum : Finset (Sum α Nat) := alph.image Sum.inl ∪ (Finset.range r).image Sum.inr
  have hcard_sum : alphSum.card ≤ alph.card + r := by
    calc
      alphSum.card ≤ (alph.image Sum.inl).card + ((Finset.range r).image Sum.inr).card :=
        Finset.card_union_le _ _
      _ ≤ alph.card + (Finset.range r).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = alph.card + r := by simp
  have hlem2 := ghjl15_lemma2_tree_counting alphSum (2 * k) tp.forestDAG (by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨p, hp, hsubw⟩
    rcases hpat_props p hp with ⟨hpv, _, hprk, hplab, hptn⟩
    have hparams : ∀ j ∈ p.paramList, j < r := by
      intro j hj; rw [hpv] at hj; simp at hj; omega
    rcases encodePat_spec r p hparams with ⟨henc_p, henc_sz, henc_lab⟩
    rcases rtreeSubtrees_props (encodePat p) henc_p w hsubw with ⟨hw1, hw2, hw3, hw4⟩
    refine ⟨hw1, hw2, by omega, Finset.Subset.trans hw4 (Finset.Subset.trans henc_lab ?_)⟩
    intro x hx
    simp only [alphSum, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨a, ha, rfl⟩ | h2
    · exact Or.inl ⟨a, hplab ha, rfl⟩
    · exact Or.inr h2)
  have h4_le : 4 * (4 * alphSum.card) ^ (2 * k) ≤ 3 * (36 * (alph.card + r) ^ 2) ^ k := by
    have h1 : (4 * alphSum.card) ^ (2 * k) ≤ (4 * (alph.card + r)) ^ (2 * k) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hcard_sum) _
    have h2 : (4 * (alph.card + r)) ^ (2 * k) = 16 ^ k * ((alph.card + r) ^ 2) ^ k := by
      rw [Nat.pow_mul, Nat.mul_pow, Nat.mul_pow]
    have h3 : (36 * (alph.card + r) ^ 2) ^ k = 36 ^ k * ((alph.card + r) ^ 2) ^ k := by
      rw [Nat.mul_pow]
    have h16_36 : 4 * 16 ^ k ≤ 3 * 36 ^ k := by
      have hgo : ∀ m : Nat, 4 * 16 ^ (m + 1) ≤ 3 * 36 ^ (m + 1) := by
        intro m
        induction m with
        | zero => decide
        | succ j ih =>
          calc
            4 * 16 ^ (j + 2) = 16 * (4 * 16 ^ (j + 1)) := by rw [pow_succ' 16]; ring
            _ ≤ 36 * (3 * 36 ^ (j + 1)) := Nat.mul_le_mul (by omega) ih
            _ = 3 * 36 ^ (j + 2) := by rw [pow_succ' 36]; ring
      have hkm : k = (k - 1) + 1 := by omega
      rw [hkm]; exact hgo (k - 1)
    calc
      4 * (4 * alphSum.card) ^ (2 * k)
          ≤ 4 * (4 * (alph.card + r)) ^ (2 * k) := Nat.mul_le_mul_left 4 h1
      _ = (4 * 16 ^ k) * ((alph.card + r) ^ 2) ^ k := by rw [h2]; ring
      _ ≤ (3 * 36 ^ k) * ((alph.card + r) ^ 2) ^ k := Nat.mul_le_mul_right _ h16_36
      _ = 3 * (36 * (alph.card + r) ^ 2) ^ k := by rw [h3]; ring
  exact ⟨hpat_le, by omega⟩

/-- Auxiliary arithmetic bound for `BU-Shrink + TreeBiSection`: for all `L ≥ 2`, `L ^ 2 ≤ 36 ^ (L / 2)`. -/
theorem sq_le_36_pow_half : ∀ L : Nat, 2 ≤ L → L ^ 2 ≤ 36 ^ (L / 2) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL
    by_cases h4 : L < 4
    · have h23 : L = 2 ∨ L = 3 := by omega
      rcases h23 with rfl | rfl <;> decide
    · have hih := ih (L - 2) (by omega) (by omega)
      have hdiv : L / 2 = (L - 2) / 2 + 1 := by omega
      have hle2 : L ≤ 2 * (L - 2) := by omega
      have hsq : L ^ 2 ≤ 4 * (L - 2) ^ 2 := by
        calc
          L ^ 2 ≤ (2 * (L - 2)) ^ 2 := Nat.pow_le_pow_left hle2 2
          _ = 4 * (L - 2) ^ 2 := by ring
      rw [hdiv, pow_succ' 36]
      nlinarith

/-- Auxiliary base-change bound: `36 * m ^ 2 ≤ 2 ^ (2 * Nat.log 2 m + 8)` for `m ≥ 1`. -/
theorem thirty_six_mul_sq_le_pow {m : Nat} (_hm : 1 ≤ m) :
    36 * m ^ 2 ≤ 2 ^ (2 * Nat.log 2 m + 8) := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hsq : m ^ 2 ≤ 2 ^ (2 * Nat.log 2 m + 2) := by
    calc
      m ^ 2 ≤ (2 ^ (Nat.log 2 m + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlt) 2
      _ = 2 ^ ((Nat.log 2 m + 1) * 2) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 * Nat.log 2 m + 2) := by congr 1; omega
  have h36 : 36 ≤ 2 ^ 6 := by decide
  calc
    36 * m ^ 2 ≤ 2 ^ 6 * 2 ^ (2 * Nat.log 2 m + 2) := Nat.mul_le_mul h36 hsq
    _ = 2 ^ (6 + (2 * Nat.log 2 m + 2)) := by rw [← Nat.pow_add]
    _ = 2 ^ (2 * Nat.log 2 m + 8) := by congr 1; omega

/-- **GHJL15 Theorem 19** (`BU-Shrink` TSLP size theorem): for every parameter-free ranked tree `t`
of size `n ≥ 1`, max arity `≤ r` (`r ≥ 1`), and `σ = |t.labels|` distinct node labels, there is a
valid pattern-tree TSLP decomposition `tp` (`tp.eval = t`, every nonterminal of rank `≤ r`) whose
total size `S_bu = tp.forestDAG.card + tp.size` (pattern-forest minimal DAG plus start rule)
satisfies, with `d = 36 * (σ + r) ^ 2`:
1. `S_bu * max 1 (Nat.log d n) ≤ (12 * r + 3) * n`, and
2. `S_bu * Nat.log 2 n ≤ 2 * (12 * r + 3) * (2 * Nat.log 2 (σ + r) + 8) * n`. -/
theorem ghjl15_theorem19_bushrink_size {α : Type} [DecidableEq α]
    {r : Nat} (hr : 1 ≤ r) (arity : α → Nat) (t : RTree α)
    (hp0 : t.paramList = []) (hpos : 1 ≤ t.size) (hma : t.maxArity ≤ r) (hran : t.IsRanked arity) :
    let d := 36 * (t.labels.card + r) ^ 2
    ∃ tp : PatTree α,
      tp.eval = t ∧
      tp.Valid r arity t.labels ∧
      (tp.forestDAG.card + tp.size) * max 1 (Nat.log d t.size) ≤ (12 * r + 3) * t.size ∧
      (tp.forestDAG.card + tp.size) * Nat.log 2 t.size ≤
        2 * (12 * r + 3) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by
  intro d
  have hσr : 1 ≤ t.labels.card + r := by omega
  have hd36 : 36 ≤ d := by
    have : 1 ≤ (t.labels.card + r) ^ 2 := by nlinarith
    dsimp only [d]; nlinarith
  have hbase : Nat.log 2 t.size ≤ 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) *
      max 1 (Nat.log d t.size) :=
    log2_le_change_base (by omega) (thirty_six_mul_sq_le_pow hσr) t.size
  set L := Nat.log d t.size
  set k := max 1 (L / 2)
  rcases PatTree.ofRTree_spec (r := r) (arity := arity) t hp0 hma hran with
    ⟨hof_ev, hof_sz, hof_val, hof_wt⟩
  by_cases hmain : 2 ≤ L ∧ r + 1 ≤ 2 * k
  · rcases hmain with ⟨hL2, hr2k⟩
    have hk_eq : k = L / 2 := by dsimp only [k]; omega
    have hk1 : 1 ≤ k := by omega
    have hmaxL : max 1 L = L := by omega
    have hof_wt2k : (PatTree.ofRTree t).WeightLe (2 * k) := by
      have hmono : ∀ (M₁ M₂ : Nat) (u : PatTree α), M₁ ≤ M₂ → u.WeightLe M₁ → u.WeightLe M₂ := by
        intro m1 m2 u hm
        refine PatTree.ind
          (P := fun u => u.WeightLe m1 → u.WeightLe m2)
          (Q := fun cs => PatTree.WeightLe.WeightLeList m1 cs → PatTree.WeightLe.WeightLeList m2 cs)
          ?_ ?_ ?_ u
        · intro _ _ ih ⟨h1, h2⟩; exact ⟨by omega, ih h2⟩
        · intro _; trivial
        · intro c cs ihc ihcs ⟨h1, h2⟩; exact ⟨ihc h1, ihcs h2⟩
      exact hmono (r + 1) (2 * k) _ hr2k hof_wt
    set tp := buShrinkPass k (PatTree.ofRTree t)
    rcases buShrinkPass_spec (r := r) (k := k) (M := 2 * k) (arity := arity) (alph := t.labels)
      (Nat.le_refl _) (PatTree.ofRTree t) hof_val hof_wt2k with
      ⟨htp_ev, htp_sz, htp_val, htp_wt, htp_st⟩
    have hlem18 := ghjl15_lemma18_bushrink_pattern_tree_size hr tp htp_val htp_st
    have hdag := (tp.forestDAG_card_le hk1 htp_val htp_wt).2
    have hdk_sqrt : d ^ k ≤ Nat.sqrt t.size := by
      rw [Nat.le_sqrt]
      have h2k : 2 * k ≤ L := by omega
      calc
        d ^ k * d ^ k = d ^ (2 * k) := by rw [← Nat.pow_add, show k + k = 2 * k by omega]
        _ ≤ d ^ L := Nat.pow_le_pow_right (by omega) h2k
        _ ≤ t.size := Nat.pow_log_le_self d (by omega)
    have hdagL : tp.forestDAG.card * L ≤ t.size :=
      le_trans (Nat.mul_le_mul_right L (le_trans hdag hdk_sqrt))
        (sqrt_mul_log_le (by omega) t.size)
    have htpL : tp.size * L ≤ (12 * r + 1) * t.size := by
      have hL3k : L ≤ 3 * k := by omega
      have h1 : (tp.size - 1) * L ≤ 12 * r * t.size := by
        calc
          (tp.size - 1) * L ≤ (tp.size - 1) * (3 * k) := Nat.mul_le_mul_left _ hL3k
          _ = 3 * (k * (tp.size - 1)) := by ring
          _ ≤ 3 * (4 * r * tp.totalSize) := Nat.mul_le_mul_left 3 hlem18.2.1
          _ = 12 * r * t.size := by rw [htp_sz, hof_sz]; ring
      have hL_le_n : L ≤ t.size := le_of_lt (Nat.log_lt_self d (by omega))
      have hpos_tp : 1 ≤ tp.size := by cases tp; simp [PatTree.size]
      have hsplit : tp.size * L = (tp.size - 1) * L + L := by
        have : tp.size = (tp.size - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
      have h12 : (12 * r + 1) * t.size = 12 * r * t.size + t.size := by ring
      omega
    have hprod : (tp.forestDAG.card + tp.size) * max 1 L ≤ (12 * r + 3) * t.size := by
      rw [hmaxL, Nat.add_mul]
      have h13 : (12 * r + 3) * t.size = t.size + (12 * r + 1) * t.size + t.size := by ring
      omega
    refine ⟨tp, by rw [htp_ev, hof_ev], htp_val, hprod, ?_⟩
    calc
      (tp.forestDAG.card + tp.size) * Nat.log 2 t.size
          ≤ (tp.forestDAG.card + tp.size) *
              (2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * max 1 L) :=
            Nat.mul_le_mul_left _ hbase
      _ = 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) *
            ((tp.forestDAG.card + tp.size) * max 1 L) := by ring
      _ ≤ 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * ((12 * r + 3) * t.size) :=
            Nat.mul_le_mul_left _ hprod
      _ = 2 * (12 * r + 3) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by ring
  · -- Small-`n` or large-`r` fallback: `max 1 L ≤ r + 1`, so the single-node pattern tree
    -- `.pnode t []` has `forestDAG.card ≤ t.size`, `size = 1`, and `(forestDAG.card + 1) * max 1 L ≤ (2 * r + 2) * n`.
    have hL_le : max 1 L ≤ r + 1 := by omega
    set tp : PatTree α := .pnode t []
    have hcard_sub : ∀ (u : RTree (Sum α Nat)), u.paramList = [] → (rtreeSubtrees u).card ≤ u.size := by
      refine RTree.ind
        (P := fun u => u.paramList = [] → (rtreeSubtrees u).card ≤ u.size)
        (Q := fun cs => RTree.paramList.paramListList cs = [] →
          (rtreeSubtrees.subtreesList cs).card ≤ RTree.size.sizeList cs)
        ?_ ?_ ?_ ?_
      · intro _ hp; simp [RTree.paramList] at hp
      · intro f cs ih hp
        simp only [RTree.paramList] at hp
        simp only [rtreeSubtrees, RTree.size]
        have := Finset.card_insert_le (RTree.node f cs) (rtreeSubtrees.subtreesList cs)
        have := ih hp
        omega
      · intro _; simp [rtreeSubtrees.subtreesList, RTree.size.sizeList]
      · intro c cs ihc ihcs hp
        simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at hp
        simp only [rtreeSubtrees.subtreesList, RTree.size.sizeList]
        have := Finset.card_union_le (rtreeSubtrees c) (rtreeSubtrees.subtreesList cs)
        have := ihc hp.1
        have := ihcs hp.2
        omega
    have hev_tp : tp.eval = t := by
      simp only [tp, PatTree.eval, PatTree.eval.evalList]
      have hsub := RTree.subst_range_params 0 t (by intro j hj; rw [hp0] at hj; cases hj)
      simpa using hsub
    have hval_tp : tp.Valid r arity t.labels := by
      refine ⟨by simp [RTree.IsValid, RTree.rank, hp0], hpos,
        by simp [RTree.rank, hp0], by simp, hma, hran, Finset.Subset.rfl, trivial⟩
    have henc_t := encodePat_spec r t (by intro j hj; rw [hp0] at hj; cases hj)
    have htn_t : t.totalNodes = t.size := by
      rw [RTree.totalNodes_eq_size_add_rank]; simp [RTree.rank, hp0]
    have hdag_le : tp.forestDAG.card ≤ t.size := by
      have hfd : tp.forestDAG = rtreeSubtrees (encodePat t) := by
        simp [tp, PatTree.forestDAG, PatTree.patterns, PatTree.patterns.patternsList]
      rw [hfd]
      exact le_trans (hcard_sub _ henc_t.1) (by rw [henc_t.2.1, htn_t])
    have hsz_tp : tp.size = 1 := by simp [tp, PatTree.size, PatTree.size.sizeList]
    have hprod : (tp.forestDAG.card + tp.size) * max 1 L ≤ (12 * r + 3) * t.size := by
      calc
        (tp.forestDAG.card + tp.size) * max 1 L
            ≤ (2 * t.size) * (r + 1) := Nat.mul_le_mul (by omega) hL_le
        _ = (2 * r + 2) * t.size := by ring
        _ ≤ (12 * r + 3) * t.size := Nat.mul_le_mul_right _ (by omega)
    refine ⟨tp, hev_tp, hval_tp, hprod, ?_⟩
    calc
      (tp.forestDAG.card + tp.size) * Nat.log 2 t.size
          ≤ (tp.forestDAG.card + tp.size) *
              (2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * max 1 L) :=
            Nat.mul_le_mul_left _ hbase
      _ = 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) *
            ((tp.forestDAG.card + tp.size) * max 1 L) := by ring
      _ ≤ 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * ((12 * r + 3) * t.size) :=
            Nat.mul_le_mul_left _ hprod
      _ = 2 * (12 * r + 3) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by ring

/-- Helper: `paramList` of `p.subst args` when `p.IsValid` and `p.rank = args.length`. -/
theorem RTree.paramList_subst_of_valid {α : Type} {p : RTree α} {args : List (RTree α)}
    (hp : p.IsValid) (hlen : p.rank = args.length) :
    (p.subst args).paramList = args.flatMap RTree.paramList := by
  have hgo : ∀ (t : RTree α),
      (t.subst args).paramList = t.paramList.flatMap (fun j => (args.getD j (.param j)).paramList) := by
    refine RTree.ind
      (P := fun t => (t.subst args).paramList =
        t.paramList.flatMap (fun j => (args.getD j (.param j)).paramList))
      (Q := fun cs => RTree.paramList.paramListList (RTree.subst.substList args cs) =
        (RTree.paramList.paramListList cs).flatMap (fun j => (args.getD j (.param j)).paramList))
      ?_ ?_ ?_ ?_
    · intro j; simp [RTree.subst, RTree.paramList, List.getD_eq_getElem?_getD]
    · intro f cs ih; simp [RTree.subst, RTree.paramList, ih]
    · rfl
    · intro c cs ihc ihcs
      simp [RTree.subst.substList, RTree.paramList.paramListList, List.flatMap_append, ihc, ihcs]
  rw [hgo p, hp, hlen]
  clear hgo hp hlen p
  have hrange : ∀ (k : Nat), k ≤ args.length →
      (List.range k).flatMap (fun j => (args.getD j (.param j)).paramList) =
        (args.take k).flatMap RTree.paramList := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hle
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.flatMap_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < args.length)]
  simpa using hrange args.length (Nat.le_refl _)

/-- Helper: `composeAtGo` commutes with `subst` when all parameter indices of `p` are `< args.length`. -/
theorem RTree.composeAtGo_subst {α : Type} (q : RTree α) (qRank slot : Nat)
    (args : List (RTree α)) (p : RTree α) :
    (∀ j ∈ p.paramList, j < args.length) →
    RTree.composeAt.composeAtGo q qRank slot (p.subst args) =
      p.subst (args.map (RTree.composeAt.composeAtGo q qRank slot)) := by
  refine RTree.ind
    (P := fun p => (∀ j ∈ p.paramList, j < args.length) →
      RTree.composeAt.composeAtGo q qRank slot (p.subst args) =
        p.subst (args.map (RTree.composeAt.composeAtGo q qRank slot)))
    (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j < args.length) →
      RTree.composeAt.composeAtGoList q qRank slot (RTree.subst.substList args cs) =
        RTree.subst.substList (args.map (RTree.composeAt.composeAtGo q qRank slot)) cs)
    ?_ ?_ ?_ ?_ p
  · intro j hj
    have hlt : j < args.length := hj j (by simp [RTree.paramList])
    simp [RTree.subst, List.getElem?_map, List.getElem?_eq_getElem hlt]
  · intro f cs ih h; simp [RTree.subst, RTree.composeAt.composeAtGo, ih h]
  · intro _; rfl
  · intro c cs ihc ihcs h
    simp only [RTree.paramList.paramListList, List.mem_append] at h
    simp [RTree.subst.substList, RTree.composeAt.composeAtGoList,
      ihc (fun j hj => h j (Or.inl hj)), ihcs (fun j hj => h j (Or.inr hj))]

/-- Properties of `PatTree.toPatternRTree`: parameter-free, exact `size`, `maxArity ≤ r`,
`IsRanked RTree.rank`, `labels = tp.patterns`, and `expandPatTree = tp.eval`. -/
theorem PatTree.toPatternRTree_spec {α : Type} [DecidableEq α]
    {r : Nat} {arity : α → Nat} {alph : Finset α} (tp : PatTree α) :
    tp.Valid r arity alph →
    tp.toPatternRTree.paramList = [] ∧
    tp.toPatternRTree.size = tp.size ∧
    tp.toPatternRTree.maxArity ≤ r ∧
    tp.toPatternRTree.IsRanked RTree.rank ∧
    tp.toPatternRTree.labels = tp.patterns ∧
    expandPatTree tp.toPatternRTree = tp.eval := by
  refine PatTree.ind
    (P := fun tp => tp.Valid r arity alph →
      tp.toPatternRTree.paramList = [] ∧
      tp.toPatternRTree.size = tp.size ∧
      tp.toPatternRTree.maxArity ≤ r ∧
      tp.toPatternRTree.IsRanked RTree.rank ∧
      tp.toPatternRTree.labels = tp.patterns ∧
      expandPatTree tp.toPatternRTree = tp.eval)
    (Q := fun cs => PatTree.Valid.ValidList r arity alph cs →
      RTree.paramList.paramListList (PatTree.toPatternRTree.toPatternRTreeList cs) = [] ∧
      RTree.size.sizeList (PatTree.toPatternRTree.toPatternRTreeList cs) = PatTree.size.sizeList cs ∧
      (PatTree.toPatternRTree.toPatternRTreeList cs).length = cs.length ∧
      RTree.maxArity.maxArityList (PatTree.toPatternRTree.toPatternRTreeList cs) ≤ r ∧
      RTree.IsRanked.IsRankedList RTree.rank (PatTree.toPatternRTree.toPatternRTreeList cs) ∧
      RTree.labels.labelsList (PatTree.toPatternRTree.toPatternRTreeList cs) =
        PatTree.patterns.patternsList cs ∧
      expandPatTree.expandList (PatTree.toPatternRTree.toPatternRTreeList cs) =
        PatTree.eval.evalList cs)
    ?_ ?_ ?_ tp
  · intro pat cs ih ⟨_, _, hrk, hlenr, _, _, _, hvcs⟩
    rcases ih hvcs with ⟨hp, hsz, hlen, hma, hran, hlab, hexp⟩
    refine ⟨by simp [PatTree.toPatternRTree, RTree.paramList, hp],
      by simp [PatTree.toPatternRTree, RTree.size, PatTree.size, hsz],
      by simp [PatTree.toPatternRTree, RTree.maxArity, hlen, hlenr, hma],
      ⟨by rw [hlen, hrk], hran⟩,
      by simp [PatTree.toPatternRTree, RTree.labels, PatTree.patterns, hlab],
      by simp [PatTree.toPatternRTree, expandPatTree, PatTree.eval, hexp]⟩
  · intro _
    exact ⟨rfl, rfl, rfl, Nat.zero_le _, trivial, rfl, rfl⟩
  · intro c cs ihc ihcs ⟨hvc, hvcs⟩
    rcases ihc hvc with ⟨hp1, hsz1, hma1, hran1, hlab1, hexp1⟩
    rcases ihcs hvcs with ⟨hp2, hsz2, hlen2, hma2, hran2, hlab2, hexp2⟩
    exact ⟨by simp [PatTree.toPatternRTree.toPatternRTreeList, RTree.paramList.paramListList, hp1, hp2],
      by simp [PatTree.toPatternRTree.toPatternRTreeList, RTree.size.sizeList, PatTree.size.sizeList, hsz1, hsz2],
      by simp [PatTree.toPatternRTree.toPatternRTreeList, hlen2],
      by simp [PatTree.toPatternRTree.toPatternRTreeList, RTree.maxArity.maxArityList, hma1, hma2],
      ⟨hran1, hran2⟩,
      by simp [PatTree.toPatternRTree.toPatternRTreeList, RTree.labels.labelsList,
        PatTree.patterns.patternsList, hlab1, hlab2],
      by simp [PatTree.toPatternRTree.toPatternRTreeList, expandPatTree.expandList,
        PatTree.eval.evalList, hexp1, hexp2]⟩

/-- `expandPatTree` preserves `paramList` (hence `rank`) when every node pattern is valid and
matches its child count. -/
theorem expandPatTree_paramList {α : Type} [DecidableEq α] (t : RTree (RTree α)) :
    t.IsRanked RTree.rank → (∀ p ∈ t.labels, p.IsValid) →
    (expandPatTree t).paramList = t.paramList := by
  refine RTree.ind
    (P := fun t => t.IsRanked RTree.rank → (∀ p ∈ t.labels, p.IsValid) →
      (expandPatTree t).paramList = t.paramList)
    (Q := fun cs => RTree.IsRanked.IsRankedList RTree.rank cs →
      (∀ p ∈ RTree.labels.labelsList cs, p.IsValid) →
      (expandPatTree.expandList cs).length = cs.length ∧
      (expandPatTree.expandList cs).flatMap RTree.paramList = RTree.paramList.paramListList cs)
    ?_ ?_ ?_ ?_ t
  · intro _ _ _; rfl
  · intro p cs ih ⟨hlen, hrcs⟩ hlab
    have hpv : p.IsValid := hlab p (by simp [RTree.labels])
    rcases ih hrcs (fun q hq => hlab q (by simp [RTree.labels, hq])) with ⟨helen, hflat⟩
    simp only [expandPatTree, RTree.paramList]
    rw [RTree.paramList_subst_of_valid hpv (by omega), hflat]
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro c cs ihc ihcs ⟨hc, hcs⟩ hlab
    have hc' := ihc hc (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq]))
    rcases ihcs hcs (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq])) with ⟨h1, h2⟩
    exact ⟨by simp [expandPatTree.expandList, h1],
      by simp [expandPatTree.expandList, RTree.paramList.paramListList, hc', h2]⟩

/-- `expandPatTree` commutes with `composeAt` on valid pattern-labeled trees. -/
theorem expandPatTree_composeAt {α : Type} [DecidableEq α]
    {t₁ t₂ : RTree (RTree α)} (slot : Nat)
    (hr₁ : t₁.IsRanked RTree.rank) (hl₁ : ∀ p ∈ t₁.labels, p.IsValid)
    (hr₂ : t₂.IsRanked RTree.rank) (hl₂ : ∀ p ∈ t₂.labels, p.IsValid) :
    expandPatTree (t₁.composeAt t₂ slot) = (expandPatTree t₁).composeAt (expandPatTree t₂) slot := by
  have hrk2 : (expandPatTree t₂).rank = t₂.rank := by
    simp [RTree.rank, expandPatTree_paramList t₂ hr₂ hl₂]
  have hsh : ∀ (δ : Nat) (u : RTree (RTree α)), u.IsRanked RTree.rank →
      (∀ p ∈ u.labels, p.IsValid) →
      expandPatTree (u.shiftParams δ) = (expandPatTree u).shiftParams δ := by
    intro δ u
    refine RTree.ind
      (P := fun u => u.IsRanked RTree.rank → (∀ p ∈ u.labels, p.IsValid) →
        expandPatTree (u.shiftParams δ) = (expandPatTree u).shiftParams δ)
      (Q := fun cs => RTree.IsRanked.IsRankedList RTree.rank cs →
        (∀ p ∈ RTree.labels.labelsList cs, p.IsValid) →
        expandPatTree.expandList (RTree.shiftParams.shiftParamsList δ cs) =
          (expandPatTree.expandList cs).map (RTree.shiftParams δ) ∧
        (expandPatTree.expandList cs).length = cs.length)
      ?_ ?_ ?_ ?_ u
    · intro _ _ _; rfl
    · intro p cs ih ⟨hlen, hrcs⟩ hlab
      have hpv : p.IsValid := hlab p (by simp [RTree.labels])
      rcases ih hrcs (fun q hq => hlab q (by simp [RTree.labels, hq])) with ⟨hmap, helen⟩
      have hss : ∀ (args : List (RTree α)) (q : RTree α), (∀ j ∈ q.paramList, j < args.length) →
          (q.subst args).shiftParams δ = q.subst (args.map (RTree.shiftParams δ)) := by
        intro args q
        refine RTree.ind
          (P := fun q => (∀ j ∈ q.paramList, j < args.length) →
            (q.subst args).shiftParams δ = q.subst (args.map (RTree.shiftParams δ)))
          (Q := fun ds => (∀ j ∈ RTree.paramList.paramListList ds, j < args.length) →
            RTree.shiftParams.shiftParamsList δ (RTree.subst.substList args ds) =
              RTree.subst.substList (args.map (RTree.shiftParams δ)) ds)
          ?_ ?_ ?_ ?_ q
        · intro j hj
          have hlt : j < args.length := hj j (by simp [RTree.paramList])
          simp [RTree.subst, List.getElem?_map, List.getElem?_eq_getElem hlt]
        · intro f ds ihd h; simp [RTree.subst, RTree.shiftParams, ihd h]
        · intro _; rfl
        · intro d ds ihd ihds h
          simp only [RTree.paramList.paramListList, List.mem_append] at h
          simp [RTree.subst.substList, RTree.shiftParams.shiftParamsList,
            ihd (fun j hj => h j (Or.inl hj)), ihds (fun j hj => h j (Or.inr hj))]
      simp only [RTree.shiftParams, expandPatTree, hmap]
      rw [hss _ p (fun j hj => by rw [hpv] at hj; simp at hj; omega)]
    · intro _ _; exact ⟨rfl, rfl⟩
    · intro c cs ihc ihcs ⟨hc, hcs⟩ hlab
      have hc' := ihc hc (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq]))
      rcases ihcs hcs (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq])) with ⟨h1, h2⟩
      exact ⟨by simp [RTree.shiftParams.shiftParamsList, expandPatTree.expandList, hc', h1],
        by simp [expandPatTree.expandList, h2]⟩
  have hgo : ∀ u : RTree (RTree α), u.IsRanked RTree.rank → (∀ p ∈ u.labels, p.IsValid) →
      expandPatTree (RTree.composeAt.composeAtGo t₂ t₂.rank slot u) =
        RTree.composeAt.composeAtGo (expandPatTree t₂) (expandPatTree t₂).rank slot (expandPatTree u) := by
    intro u
    refine RTree.ind
      (P := fun u => u.IsRanked RTree.rank → (∀ p ∈ u.labels, p.IsValid) →
        expandPatTree (RTree.composeAt.composeAtGo t₂ t₂.rank slot u) =
          RTree.composeAt.composeAtGo (expandPatTree t₂) (expandPatTree t₂).rank slot (expandPatTree u))
      (Q := fun cs => RTree.IsRanked.IsRankedList RTree.rank cs →
        (∀ p ∈ RTree.labels.labelsList cs, p.IsValid) →
        expandPatTree.expandList (RTree.composeAt.composeAtGoList t₂ t₂.rank slot cs) =
          (expandPatTree.expandList cs).map
            (RTree.composeAt.composeAtGo (expandPatTree t₂) (expandPatTree t₂).rank slot) ∧
        (expandPatTree.expandList cs).length = cs.length)
      ?_ ?_ ?_ ?_ u
    · intro j _ _
      simp only [RTree.composeAt.composeAtGo, expandPatTree, hrk2]
      split_ifs
      · rfl
      · exact hsh slot t₂ hr₂ hl₂
      · rfl
    · intro p cs ih ⟨hlen, hrcs⟩ hlab
      have hpv : p.IsValid := hlab p (by simp [RTree.labels])
      rcases ih hrcs (fun q hq => hlab q (by simp [RTree.labels, hq])) with ⟨hmap, helen⟩
      simp only [RTree.composeAt.composeAtGo, expandPatTree, hmap]
      rw [RTree.composeAtGo_subst (expandPatTree t₂) (expandPatTree t₂).rank slot _ p
        (fun j hj => by rw [hpv] at hj; simp at hj; omega)]
    · intro _ _; exact ⟨rfl, rfl⟩
    · intro c cs ihc ihcs ⟨hc, hcs⟩ hlab
      have hc' := ihc hc (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq]))
      rcases ihcs hcs (fun q hq => hlab q (by simp [RTree.labels.labelsList, hq])) with ⟨h1, h2⟩
      exact ⟨by simp [RTree.composeAt.composeAtGoList, expandPatTree.expandList, hc', h1],
        by simp [expandPatTree.expandList, h2]⟩
  exact hgo t₁ hr₁ hl₁

/-- Splice each compiled pattern derivation `treeBiSectionDeriv r p` into every terminal leaf
`.leaf (.term p a)` of a top-level pattern-tree derivation `Dtop`. -/
def spliceDeriv {α : Type} (r : Nat) :
    FullBinTree (DerivLabel (RTree α)) → FullBinTree (DerivLabel α)
  | .leaf (.term p _) => treeBiSectionDeriv r p
  | .leaf (.slot s) => .leaf (.slot s)
  | .branch (.slot s) l r' => .branch (.slot s) (spliceDeriv r l) (spliceDeriv r r')
  | .branch (.term _ _) l r' => .branch (.slot 0) (spliceDeriv r l) (spliceDeriv r r')

/-- Master specification of `spliceDeriv`: preserves `IsValidDeriv`, exact expanded semantics,
rank bound `≤ r + 1`, additive depth `u.depth + Dmax`, and subtree containment inside
`u.subtrees.image (spliceDeriv r) ∪ pats.biUnion (fun p => (treeBiSectionDeriv r p).subtrees)`. -/
theorem spliceDeriv_spec {α : Type} [DecidableEq α]
    {r Dmax : Nat} (hr : 1 ≤ r) (arity : α → Nat) (pats : Finset (RTree α))
    (hpats : ∀ p ∈ pats, p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.maxArity ≤ r ∧
      p.IsRanked arity ∧ (treeBiSectionDeriv r p).depth ≤ Dmax) :
    ∀ u : FullBinTree (DerivLabel (RTree α)),
      IsValidDeriv u →
      u.labels ⊆ pats.image (fun p => DerivLabel.term p p.rank) ∪
        (Finset.range (r + 1)).image DerivLabel.slot →
      (∀ v ∈ u.subtrees, (evalDeriv v).rank ≤ r + 1) →
      let D := spliceDeriv r u
      IsValidDeriv D ∧
      evalDeriv D = expandPatTree (evalDeriv u) ∧
      (evalDeriv u).IsRanked RTree.rank ∧
      (∀ p ∈ (evalDeriv u).labels, p ∈ pats) ∧
      D.depth ≤ u.depth + Dmax ∧
      (∀ s ∈ D.subtrees, (evalDeriv s).rank ≤ r + 1) ∧
      D.subtrees ⊆ u.subtrees.image (spliceDeriv r) ∪
        pats.biUnion (fun p => (treeBiSectionDeriv r p).subtrees) := by
  intro u
  induction u with
  | leaf lbl =>
    intro hval hlab _
    cases lbl with
    | slot _ => exact hval.elim
    | term p a =>
      have hm := hlab (show DerivLabel.term p a ∈ (FullBinTree.leaf (.term p a)).labels by
        simp [FullBinTree.labels])
      simp only [Finset.mem_union, Finset.mem_image] at hm
      rcases hm with ⟨p', hp', heq⟩ | ⟨_, _, heq⟩
      · injection heq with h1 h2; subst h1; subst h2
        rcases hpats p' hp' with ⟨hpv, hpsz1, hprk, hpma, hpran, hpdep⟩
        rcases treeBiSectionDeriv_spec r hr arity p' hpv hpsz1 hpma (by omega) hpran with
          ⟨hvDp, hevDp, _, _, _, hsubDp, _, _⟩
        have hexp_term : expandPatTree (.node p' ((List.range p'.rank).map RTree.param)) = p' := by
          have hgo : ∀ m : Nat,
              expandPatTree.expandList ((List.range m).map RTree.param : List (RTree (RTree α))) =
                ((List.range m).map RTree.param : List (RTree α)) := by
            intro m; induction m with
            | zero => rfl
            | succ j ihj =>
              have happ : ∀ xs ys : List (RTree (RTree α)),
                  expandPatTree.expandList (xs ++ ys) =
                    expandPatTree.expandList xs ++ expandPatTree.expandList ys := by
                intro xs ys; induction xs with
                | nil => rfl
                | cons x xs ihx => simp [expandPatTree.expandList, ihx]
              simp [List.range_succ, happ, ihj, expandPatTree.expandList, expandPatTree]
          simp only [expandPatTree, hgo]
          exact RTree.subst_range_params p'.rank p' (fun j hj => by rw [hpv] at hj; simp at hj; exact hj)
        have hrr : RTree.IsRanked.IsRankedList RTree.rank
            ((List.range p'.rank).map RTree.param : List (RTree (RTree α))) := by
          have hgo : ∀ m : Nat, RTree.IsRanked.IsRankedList RTree.rank
              ((List.range m).map RTree.param : List (RTree (RTree α))) := by
            intro m; induction m with
            | zero => trivial
            | succ j ihj =>
              have happ : ∀ xs ys : List (RTree (RTree α)),
                  RTree.IsRanked.IsRankedList RTree.rank (xs ++ ys) ↔
                    RTree.IsRanked.IsRankedList RTree.rank xs ∧
                    RTree.IsRanked.IsRankedList RTree.rank ys := by
                intro xs ys; induction xs with
                | nil => simp [RTree.IsRanked.IsRankedList]
                | cons x xs ihx => simp [RTree.IsRanked.IsRankedList, ihx, and_assoc]
              simp [List.range_succ, happ, ihj, RTree.IsRanked.IsRankedList, RTree.IsRanked]
          exact hgo p'.rank
        have hrlab : RTree.labels.labelsList ((List.range p'.rank).map RTree.param : List (RTree (RTree α))) = ∅ := by
          have hgo : ∀ m : Nat, RTree.labels.labelsList
              ((List.range m).map RTree.param : List (RTree (RTree α))) = ∅ := by
            intro m; induction m with
            | zero => rfl
            | succ j ihj =>
              have happ : ∀ xs ys : List (RTree (RTree α)),
                  RTree.labels.labelsList (xs ++ ys) =
                    RTree.labels.labelsList xs ∪ RTree.labels.labelsList ys := by
                intro xs ys; induction xs with
                | nil => simp [RTree.labels.labelsList]
                | cons x xs ihx => simp [RTree.labels.labelsList, ihx, Finset.union_assoc]
              simp [List.range_succ, happ, ihj, RTree.labels.labelsList, RTree.labels]
          exact hgo p'.rank
        refine ⟨hvDp, by simp [spliceDeriv, evalDeriv, hevDp, hexp_term],
          ⟨by simp, hrr⟩,
          fun q hq => by simp [evalDeriv, RTree.labels, hrlab] at hq; subst hq; exact hp',
          by simp [spliceDeriv, FullBinTree.depth]; exact hpdep,
          hsubDp,
          fun s hs => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p', hp', hs⟩)⟩
      · cases heq
  | branch lbl l r' ihl ihr =>
    intro hval hlab hsubrk
    cases lbl with
    | term _ _ => exact hval.elim
    | slot slot =>
      rcases hval with ⟨hvl, hvr, hslot⟩
      have hl_sub : l.labels ⊆ pats.image (fun p => DerivLabel.term p p.rank) ∪
          (Finset.range (r + 1)).image DerivLabel.slot :=
        Finset.Subset.trans (by intro x hx; simp [FullBinTree.labels, hx]) hlab
      have hr_sub : r'.labels ⊆ pats.image (fun p => DerivLabel.term p p.rank) ∪
          (Finset.range (r + 1)).image DerivLabel.slot :=
        Finset.Subset.trans (by intro x hx; simp [FullBinTree.labels, hx]) hlab
      rcases ihl hvl hl_sub (fun v hv => hsubrk v (by simp [FullBinTree.subtrees, hv])) with
        ⟨hDvl, hDevl, hrl, hlabl, hdepl, hrkl, hsubl⟩
      rcases ihr hvr hr_sub (fun v hv => hsubrk v (by simp [FullBinTree.subtrees, hv])) with
        ⟨hDvr, hDevr, hrr, hlabr, hdepr, hrkr, hsubr⟩
      have hlv : ∀ p ∈ (evalDeriv l).labels, p.IsValid := fun p hp => (hpats p (hlabl p hp)).1
      have hrv : ∀ p ∈ (evalDeriv r').labels, p.IsValid := fun p hp => (hpats p (hlabr p hp)).1
      have hrkl_eq : (evalDeriv (spliceDeriv r l)).rank = (evalDeriv l).rank := by
        rw [hDevl]; simp [RTree.rank, expandPatTree_paramList _ hrl hlv]
      have hev_br : evalDeriv (spliceDeriv r (.branch (.slot slot) l r')) =
          expandPatTree (evalDeriv (.branch (.slot slot) l r')) := by
        simp only [spliceDeriv, evalDeriv, hDevl, hDevr]
        exact (expandPatTree_composeAt slot hrl hlv hrr hrv).symm
      have hran_br : (evalDeriv (.branch (.slot slot) l r')).IsRanked RTree.rank :=
        RTree.isRanked_composeAt RTree.rank hrl hrr
      have hlab_br : ∀ p ∈ (evalDeriv (.branch (.slot slot) l r')).labels, p ∈ pats := by
        intro p hp
        rcases Finset.mem_union.mp (RTree.labels_composeAt_subset _ _ _ hp) with h1 | h2
        · exact hlabl p h1
        · exact hlabr p h2
      refine ⟨⟨hDvl, hDvr, by rw [hrkl_eq]; exact hslot⟩, hev_br, hran_br, hlab_br,
        by simp [spliceDeriv, FullBinTree.depth]; omega, ?_, ?_⟩
      · intro s hs
        simp only [spliceDeriv, FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
        rcases hs with rfl | hsl | hsr
        · change (evalDeriv (spliceDeriv r (.branch (.slot slot) l r'))).rank ≤ r + 1
          rw [hev_br, RTree.rank, expandPatTree_paramList _ hran_br
            (fun p hp => (hpats p (hlab_br p hp)).1)]
          exact hsubrk _ (by simp [FullBinTree.subtrees])
        · exact hrkl s hsl
        · exact hrkr s hsr
      · intro s hs
        simp only [spliceDeriv, FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
        rcases hs with rfl | hsl | hsr
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨.branch (.slot slot) l r', by simp [FullBinTree.subtrees], rfl⟩)
        · rcases Finset.mem_union.mp (hsubl hsl) with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨v, by simp [FullBinTree.subtrees, hv], rfl⟩)
          · exact Finset.mem_union_right _ h2
        · rcases Finset.mem_union.mp (hsubr hsr) with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨v, by simp [FullBinTree.subtrees, hv], rfl⟩)
          · exact Finset.mem_union_right _ h2

/-- **GHJL15 Theorem 20** (combinatorial `BU-Shrink + TreeBiSection`): for every parameter-free
ranked tree `t` of size `n ≥ 1`, max arity `≤ r` (`r ≥ 1`), and `σ = |t.labels|` distinct node
labels, there exists a Chomsky-normal-form TSLP `G : CNFTSLP α` with:
- exact semantics `G.eval = t` and `G.SlotValid`,
- every nonterminal of rank `≤ r + 1` (inheriting `TreeBiSection`'s `r + 1` rank bound),
- depth `G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 n + 1) + 2` (`O(r * log n)`), and
- size removing `Theorem 15`'s `log r` factor (`d = 36 * (σ + r) ^ 2`):
  `G.rules.length * max 1 (Nat.log d n) ≤ (24 * r + 6) * n` and
  `G.rules.length * Nat.log 2 n ≤ 2 * (24 * r + 6) * (2 * Nat.log 2 (σ + r) + 8) * n`. -/
theorem ghjl15_theorem20_bushrink_treebisection_combinatorial {α : Type} [DecidableEq α]
    {r : Nat} (hr : 1 ≤ r) (arity : α → Nat) (t : RTree α)
    (hp0 : t.paramList = []) (hpos : 1 ≤ t.size) (hma : t.maxArity ≤ r) (hran : t.IsRanked arity) :
    let d := 36 * (t.labels.card + r) ^ 2
    ∃ G : CNFTSLP α,
      G.eval = t ∧
      G.SlotValid ∧
      (∀ i < G.rules.length, G.ruleRank i ≤ r + 1) ∧
      G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 ∧
      G.tslpSize ≤ 2 * G.rules.length ∧
      G.rules.length * max 1 (Nat.log d t.size) ≤ (24 * r + 6) * t.size ∧
      G.rules.length * Nat.log 2 t.size ≤
        2 * (24 * r + 6) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by
  intro d
  have hσr : 1 ≤ t.labels.card + r := by omega
  have hd36 : 36 ≤ d := by
    have : 1 ≤ (t.labels.card + r) ^ 2 := by nlinarith
    dsimp only [d]; nlinarith
  have hbase : Nat.log 2 t.size ≤ 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) *
      max 1 (Nat.log d t.size) :=
    log2_le_change_base (by omega) (thirty_six_mul_sq_le_pow hσr) t.size
  set L := Nat.log d t.size
  set k := max 1 (L / 2)
  have hwrap : ∀ G : CNFTSLP α,
      G.eval = t → G.SlotValid → (∀ i < G.rules.length, G.ruleRank i ≤ r + 1) →
      G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 →
      G.rules.length * max 1 L ≤ (24 * r + 6) * t.size →
      ∃ G' : CNFTSLP α,
        G'.eval = t ∧ G'.SlotValid ∧ (∀ i < G'.rules.length, G'.ruleRank i ≤ r + 1) ∧
        G'.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 ∧
        G'.tslpSize ≤ 2 * G'.rules.length ∧
        G'.rules.length * max 1 L ≤ (24 * r + 6) * t.size ∧
        G'.rules.length * Nat.log 2 t.size ≤
          2 * (24 * r + 6) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by
    intro G hev hsv hrk hdep hprod
    refine ⟨G, hev, hsv, hrk, hdep, G.tslpSize_le_two_mul_rules, hprod, ?_⟩
    calc
      G.rules.length * Nat.log 2 t.size
          ≤ G.rules.length * (2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * max 1 L) :=
            Nat.mul_le_mul_left _ hbase
      _ = 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * (G.rules.length * max 1 L) := by ring
      _ ≤ 2 * (2 * Nat.log 2 (t.labels.card + r) + 8) * ((24 * r + 6) * t.size) :=
            Nat.mul_le_mul_left _ hprod
      _ = 2 * (24 * r + 6) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size := by ring
  by_cases hmain : 2 ≤ L ∧ r + 1 ≤ 2 * k
  · rcases hmain with ⟨hL2, hr2k⟩
    have hk_eq : k = L / 2 := by dsimp only [k]; omega
    have hk1 : 1 ≤ k := by omega
    have hmaxL : max 1 L = L := by omega
    rcases PatTree.ofRTree_spec (r := r) (arity := arity) t hp0 hma hran with
      ⟨hof_ev, hof_sz, hof_val, hof_wt⟩
    have hof_wt2k : (PatTree.ofRTree t).WeightLe (2 * k) := by
      have hmono : ∀ (M₁ M₂ : Nat) (u : PatTree α), M₁ ≤ M₂ → u.WeightLe M₁ → u.WeightLe M₂ := by
        intro m1 m2 u hm
        refine PatTree.ind
          (P := fun u => u.WeightLe m1 → u.WeightLe m2)
          (Q := fun cs => PatTree.WeightLe.WeightLeList m1 cs → PatTree.WeightLe.WeightLeList m2 cs)
          ?_ ?_ ?_ u
        · intro _ _ ih ⟨h1, h2⟩; exact ⟨by omega, ih h2⟩
        · intro _; trivial
        · intro c cs ihc ihcs ⟨h1, h2⟩; exact ⟨ihc h1, ihcs h2⟩
      exact hmono (r + 1) (2 * k) _ hr2k hof_wt
    set tp := buShrinkPass k (PatTree.ofRTree t)
    rcases buShrinkPass_spec (r := r) (k := k) (M := 2 * k) (arity := arity) (alph := t.labels)
      (Nat.le_refl _) (PatTree.ofRTree t) hof_val hof_wt2k with
      ⟨htp_ev, htp_sz, htp_val, htp_wt, htp_st⟩
    have hlem18 := ghjl15_lemma18_bushrink_pattern_tree_size hr tp htp_val htp_st
    have hpat_card_le : tp.patterns.card ≤ d ^ k :=
      le_trans (tp.forestDAG_card_le hk1 htp_val htp_wt).1 (tp.forestDAG_card_le hk1 htp_val htp_wt).2
    set Dmax := 2 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 1
    have hL_le_n : L ≤ t.size := le_of_lt (Nat.log_lt_self d (by omega))
    have hpat_props : ∀ p ∈ tp.patterns,
        p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.maxArity ≤ r ∧ p.IsRanked arity ∧
        p.size ≤ 2 * k ∧ (treeBiSectionDeriv r p).depth ≤ Dmax ∧
        (treeBiSectionDeriv r p).size ≤ 4 * k := by
      have hbase_p : ∀ p ∈ tp.patterns,
          p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.maxArity ≤ r ∧ p.IsRanked arity ∧ p.size ≤ 2 * k := by
        refine PatTree.ind
          (P := fun u => u.Valid r arity t.labels → u.WeightLe (2 * k) →
            ∀ p ∈ u.patterns,
              p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.maxArity ≤ r ∧ p.IsRanked arity ∧ p.size ≤ 2 * k)
          (Q := fun cs => PatTree.Valid.ValidList r arity t.labels cs →
            PatTree.WeightLe.WeightLeList (2 * k) cs →
            ∀ p ∈ PatTree.patterns.patternsList cs,
              p.IsValid ∧ 1 ≤ p.size ∧ p.rank ≤ r ∧ p.maxArity ≤ r ∧ p.IsRanked arity ∧ p.size ≤ 2 * k)
          ?_ ?_ ?_ tp htp_val htp_wt
        · intro pat cs ih ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ ⟨hw1, hw2⟩ p hp
          simp only [PatTree.patterns, Finset.mem_insert] at hp
          rcases hp with rfl | hcs
          · have htn := RTree.totalNodes_eq_size_add_rank p
            exact ⟨h1, h2, by omega, h5, h6, by omega⟩
          · exact ih h8 hw2 p hcs
        · intro _ _ _ hp; simp [PatTree.patterns.patternsList] at hp
        · intro c cs ihc ihcs ⟨h1, h2⟩ ⟨w1, w2⟩ p hp
          simp only [PatTree.patterns.patternsList, Finset.mem_union] at hp
          rcases hp with h | h
          · exact ihc h1 w1 p h
          · exact ihcs h2 w2 p h
      intro p hp
      rcases hbase_p p hp with ⟨hpv, hpsz1, hprk, hpma, hpran, hpsz2k⟩
      rcases treeBiSectionDeriv_spec r hr arity p hpv hpsz1 hpma (by omega) hpran with
        ⟨_, _, hlc, _, _, _, _, hdep⟩
      simp only [hprk, ↓reduceIte] at hdep
      have hd1 := depth_le_of_geom_shrink (M := 2 * r + 3) (s := 2 * r + 3) (by omega) hpsz1
        (two_mul_pow_le_succ_pow (by omega))
        (geom_shrink_half_of_succ_half (M := 2 * r + 3) (by omega) hdep)
      have hlogp : Nat.log 2 p.size ≤ Nat.log 2 t.size := Nat.log_mono_right (by omega)
      have hmul_le : 2 * (2 * r + 3) * (Nat.log 2 p.size + 1) ≤
          2 * (2 * r + 3) * (Nat.log 2 t.size + 1) := Nat.mul_le_mul_left _ (by omega)
      have hszDp := (treeBiSectionDeriv r p).size_eq_two_mul_leafCount_sub_one
      exact ⟨hpv, hpsz1, hprk, hpma, hpran, hpsz2k, by dsimp only [Dmax]; omega, by omega⟩
    rcases tp.toPatternRTree_spec htp_val with ⟨htop_p0, htop_sz, htop_ma, htop_ran, htop_lab, htop_exp⟩
    set top := tp.toPatternRTree
    have htop_pos : 1 ≤ top.size := by rw [htop_sz]; cases tp; simp [PatTree.size]
    have htop_le_n : top.size ≤ t.size := by
      have htw := (tp.totalWeight_spec htp_val).2
      rw [htp_sz, hof_sz] at htw
      omega
    have htop_val : top.IsValid := by simp [RTree.IsValid, RTree.rank, htop_p0]
    have htop_rk : top.rank ≤ r + 1 := by simp [RTree.rank, htop_p0]
    rcases treeBiSectionDeriv_spec r hr RTree.rank top htop_val htop_pos htop_ma htop_rk htop_ran with
      ⟨hD_val, hD_ev, hD_lc, _, _, hD_subrk, hD_lab, hD_dep⟩
    set Dtop := treeBiSectionDeriv r top
    rw [htop_lab] at hD_lab
    rcases spliceDeriv_spec hr arity tp.patterns
      (fun p hp => let h := hpat_props p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
      Dtop hD_val hD_lab hD_subrk with ⟨hDc_val, hDc_ev, _, _, hDc_dep, hDc_rk, hDc_sub⟩
    set Dcomb := spliceDeriv r Dtop
    set G := compactDerivToCNFTSLP Dcomb hDc_val
    rcases compactDerivToCNFTSLP_spec Dcomb hDc_val with ⟨hGev, hGlen, _, hGdep, hGslot, hGrk⟩
    have hDcomb_dag : Dcomb.dagSize ≤ 4 * k * d ^ k + 2 * tp.size := by
      have hbi_le : (tp.patterns.biUnion (fun p => (treeBiSectionDeriv r p).subtrees)).card ≤
          4 * k * d ^ k := by
        have h1 := Finset.card_biUnion_le (s := tp.patterns)
          (t := fun p => (treeBiSectionDeriv r p).subtrees)
        have h2 : ∑ p ∈ tp.patterns, (treeBiSectionDeriv r p).subtrees.card ≤
            tp.patterns.card * (4 * k) := by
          have hbound : ∀ (s : Finset (RTree α)),
              (∀ p ∈ s, (treeBiSectionDeriv r p).subtrees.card ≤ 4 * k) →
              ∑ p ∈ s, (treeBiSectionDeriv r p).subtrees.card ≤ s.card * (4 * k) := by
            intro s
            refine Finset.induction_on s (by intro _; simp) ?_
            intro a s' ha ih hall
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
            have h1 := hall a (Finset.mem_insert_self a s')
            have h2 := ih (fun x hx => hall x (Finset.mem_insert_of_mem hx))
            omega
          exact hbound tp.patterns (fun p hp =>
            le_trans (treeBiSectionDeriv r p).dagSize_le_size (hpat_props p hp).2.2.2.2.2.2.2)
        calc
          (tp.patterns.biUnion (fun p => (treeBiSectionDeriv r p).subtrees)).card
              ≤ tp.patterns.card * (4 * k) := le_trans h1 h2
          _ = 4 * k * tp.patterns.card := by ring
          _ ≤ 4 * k * d ^ k := Nat.mul_le_mul_left _ hpat_card_le
      have htop_img : (Dtop.subtrees.image (spliceDeriv r)).card ≤ 2 * tp.size := by
        have h1 : (Dtop.subtrees.image (spliceDeriv r)).card ≤ Dtop.dagSize := Finset.card_image_le
        have h2 : Dtop.dagSize ≤ Dtop.size := Dtop.dagSize_le_size
        have h3 := Dtop.size_eq_two_mul_leafCount_sub_one
        omega
      have hun := le_trans (Finset.card_le_card hDc_sub) (Finset.card_union_le _ _)
      change Dcomb.subtrees.card ≤ _
      omega
    have hG_prod : G.rules.length * max 1 L ≤ (24 * r + 6) * t.size := by
      rw [hmaxL, hGlen]
      have hterm_prod : (4 * k * d ^ k) * L ≤ 2 * t.size := by
        have hsq := sq_le_36_pow_half L hL2
        have h36d : 36 ^ k ≤ d ^ k := Nat.pow_le_pow_left hd36 k
        have h4kl : 4 * k * L ≤ 2 * L ^ 2 := by
          have h2kL : 2 * k ≤ L := by omega
          nlinarith
        have h2k_le : d ^ k * d ^ k ≤ t.size := by
          rw [← Nat.pow_add, show k + k = 2 * k by omega]
          exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 * k ≤ L))
            (Nat.pow_log_le_self d (by omega))
        calc
          (4 * k * d ^ k) * L = (4 * k * L) * d ^ k := by ring
          _ ≤ (2 * L ^ 2) * d ^ k := Nat.mul_le_mul_right _ h4kl
          _ ≤ (2 * 36 ^ k) * d ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by rw [hk_eq]; exact hsq))
          _ ≤ (2 * d ^ k) * d ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h36d)
          _ = 2 * (d ^ k * d ^ k) := by ring
          _ ≤ 2 * t.size := Nat.mul_le_mul_left 2 h2k_le
      have htp_prod : (2 * tp.size) * L ≤ (24 * r + 2) * t.size := by
        have hL3k : L ≤ 3 * k := by omega
        have h1 : (tp.size - 1) * L ≤ 12 * r * t.size := by
          calc
            (tp.size - 1) * L ≤ (tp.size - 1) * (3 * k) := Nat.mul_le_mul_left _ hL3k
            _ = 3 * (k * (tp.size - 1)) := by ring
            _ ≤ 3 * (4 * r * tp.totalSize) := Nat.mul_le_mul_left 3 hlem18.2.1
            _ = 12 * r * t.size := by rw [htp_sz, hof_sz]; ring
        have hpos_tp : 1 ≤ tp.size := by cases tp; simp [PatTree.size]
        have hsplit : tp.size * L = (tp.size - 1) * L + L := by
          have : tp.size = (tp.size - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
        have h24 : (24 * r + 2) * t.size = 2 * (12 * r * t.size + t.size) := by ring
        have hmul2 : (2 * tp.size) * L = 2 * (tp.size * L) := by ring
        omega
      have h246 : (24 * r + 6) * t.size = 2 * t.size + (24 * r + 2) * t.size + 2 * t.size := by ring
      have hle_mul := Nat.mul_le_mul_right L hDcomb_dag
      rw [Nat.add_mul] at hle_mul
      omega
    have hG_dep : G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 := by
      have hle_r : top.rank ≤ r := by simp [RTree.rank, htop_p0]
      simp only [hle_r, ↓reduceIte] at hD_dep
      have hd1 := depth_le_of_geom_shrink (M := 2 * r + 3) (s := 2 * r + 3) (by omega) htop_pos
        (two_mul_pow_le_succ_pow (by omega))
        (geom_shrink_half_of_succ_half (M := 2 * r + 3) (by omega) hD_dep)
      have hlogt : Nat.log 2 top.size ≤ Nat.log 2 t.size := Nat.log_mono_right htop_le_n
      have hmul_le : 2 * (2 * r + 3) * (Nat.log 2 top.size + 1) ≤
          2 * (2 * r + 3) * (Nat.log 2 t.size + 1) := Nat.mul_le_mul_left _ (by omega)
      have hdbl : 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 =
          2 * (2 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 1) := by ring
      rw [hGdep]; dsimp only [Dmax] at hDc_dep; omega
    exact hwrap G (by rw [hGev, hDc_ev, hD_ev, htop_exp, htp_ev, hof_ev]) hGslot
      (fun i hi => by rcases hGrk i hi with ⟨s, hs, hrks, _⟩; rw [hrks]; exact hDc_rk s hs)
      hG_dep hG_prod
  · -- Small-`n` or large-`r` fallback: `max 1 L ≤ r + 1`, so `TreeBiSection` directly on `t`
    -- already has `G.rules.length ≤ 2 * n` and `G.rules.length * max 1 L ≤ (2 * r + 2) * n`.
    have hL_le : max 1 L ≤ r + 1 := by omega
    have hv : t.IsValid := by simp [RTree.IsValid, RTree.rank, hp0]
    have hrk : t.rank ≤ r + 1 := by simp [RTree.rank, hp0]
    rcases treeBiSectionDeriv_spec r hr arity t hv hpos hma hrk hran with
      ⟨hval, hev, hlc, _, _, hsub_rk, _, hdep⟩
    set D := treeBiSectionDeriv r t
    set G := compactDerivToCNFTSLP D hval
    rcases compactDerivToCNFTSLP_spec D hval with ⟨hGev, hGlen, _, hGdep, hGslot, hGrk⟩
    have hG_len : G.rules.length ≤ 2 * t.size := by
      have h1 : D.dagSize ≤ D.size := D.dagSize_le_size
      have h2 := D.size_eq_two_mul_leafCount_sub_one
      rw [hGlen]; omega
    have hG_dep : G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 := by
      have hle_r : t.rank ≤ r := by simp [RTree.rank, hp0]
      simp only [hle_r, ↓reduceIte] at hdep
      rw [hGdep]
      have hd1 := depth_le_of_geom_shrink (M := 2 * r + 3) (s := 2 * r + 3) (by omega) hpos
        (two_mul_pow_le_succ_pow (by omega))
        (geom_shrink_half_of_succ_half (M := 2 * r + 3) (by omega) hdep)
      have hdbl : 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 =
          2 * (2 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 1) := by ring
      omega
    have hG_prod : G.rules.length * max 1 L ≤ (24 * r + 6) * t.size := by
      calc
        G.rules.length * max 1 L ≤ (2 * t.size) * (r + 1) := Nat.mul_le_mul hG_len hL_le
        _ = (2 * r + 2) * t.size := by ring
        _ ≤ (24 * r + 6) * t.size := Nat.mul_le_mul_right _ (by omega)
    exact hwrap G (by rw [hGev, hev]) hGslot
      (fun i hi => by rcases hGrk i hi with ⟨s, hs, hrks, _⟩; rw [hrks]; exact hsub_rk s hs)
      hG_dep hG_prod

end PNP.GHJL15BUShrinkAndMonadicCore
