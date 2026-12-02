/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWGeneratorTautologyCore
import PNP.BSWWidthSizeAndExpanderRes

/-!
# ABSRW Resolution Width & Exponential Size Lower Bounds for `NW` Generator Tautologies

Proves the Resolution (`DAGRes` and `TreeRes`) width and exponential size lower bounds of
Alekhnovich, Ben-Sasson, Razborov, and Wigderson (*FOCS* 2000; *SIAM J. Comput.* 2004) for
Nisan–Wigderson pseudorandom generator tautologies `tauCNF G f b`:

1. **BSW Complexity Measure & `k`-Immune Boundary-Expander Width Bound (`Section 1`):**
   - Defines semantic row-subset implication `nwImpliesRows G f b I c` and the Ben-Sasson–Wigderson
     complexity measure `nwMu G f b c = min { |I| : I ⊨ c }`.
   - Proves the sharp boundary-expansion width jump `nwMinimalImplicant_width_lb`: for every
     minimal implicating row subset `I` of clause `c` under `k`-immune predicates (`k ≤ d`),
     `(uniqueBoundary G I).length ≤ I.length * (d - k) + clauseWidth c`.
   - Proves `absrw_nw_kImmune_res_width_lb`: under `(r, cExp)`-boundary expansion with `2 ≤ r` and
     `d < cExp + k`, every `DAGResProof (tauCNF G f b)` has width `≥ (cExp + k - d) * (r / 2 + 1)`.
   - Specializes to full-sensitive predicates (`absrw_nw_res_width_lb`, `cExp * (r / 2 + 1) ≤ π.width`
     and `cExp * r / 2 ≤ π.width`) and wires directly into `ValidRowBlockSystem`
     (`tauCNF_validRowBlockSystem`) from `PNP.BSWWidthSizeAndExpanderRes`.

2. **Size–Width Tradeoff Lifts (`Section 2`):**
   - Combines the width lower bounds with `bsw_dag_width_to_size` and `bsw_tree_width_to_size` to
     obtain parametric exponential `DAGRes` and `TreeRes` size lower bounds
     (`absrw_nw_kImmune_res_width_size_lb`, `absrw_nw_res_width_size_lb`).

3. **Unconditional Explicit-Expander Lower Bounds: Linear `XOR` & Non-Linear Resilient `xorAnd`
   (`Section 3`):**
   - Instantiates on the explicit `(n / 604, 2)`-boundary expander `explicitNWGenGraph n hn`
     (`m = 2 * n > n`, `d = 8`) to prove unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes` and
     `TreeRes` size lower bounds for **every** non-output `b ∉ range(NW_{G, f})`:
     - Linear parity base predicate `xorPred 8` (`absrw_explicit_nw_xor_dagRes_exp_lb`).
     - Non-linear `7`-immune resilient predicate `xorAndPred 8 _` breaking `𝔽₂`-linearity
       (`absrw_explicit_nw_nonlinear_dagRes_exp_lb`).
   - Also proves the canonical `3`-ary non-linear `x₀ ⊕ (x₁ ∧ x₂)` (`xorAnd3Pred`) width and size
     lower bound on any `(r, 2)`-boundary expander (`absrw_nw_xorAnd3_res_width_size_lb`).

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `doi:10.1137/s0097539701389944` (preliminary version in *FOCS* 2000, pp. 43–53,
  `doi:10.1109/sfcs.2000.892064`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2):149–169 (*STOC* 1999).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWNWResolutionWidthSizeLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ABSRWGenerator hiding Word
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ABSRWGeneratorTautologyCore

/-! ## Section 1: BSW Complexity Measure & Boundary-Expander Width Lower Bounds -/

/-- Semantic implication of clause `c` by a subset `I` of output constraints of `(G, f, b)`. -/
def nwImpliesRows {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (I : List (Fin m)) (c : Clause n) : Prop :=
  ∀ x : Assignment n, (∀ i ∈ I, nwRowEval G f x i = b i) → Clause.eval c x = true

private def dedupRows {m : Nat} : List (Fin m) → List (Fin m)
  | [] => []
  | i :: is => if i ∈ is then dedupRows is else i :: dedupRows is

private theorem mem_dedupRows_iff {m : Nat} (I : List (Fin m)) (j : Fin m) :
    j ∈ dedupRows I ↔ j ∈ I := by
  induction I with
  | nil => simp [dedupRows]
  | cons i is ih =>
      dsimp only [dedupRows]
      split_ifs with h
      · rw [ih, List.mem_cons]
        exact ⟨fun hj => Or.inr hj, fun hj => hj.elim (fun hji => hji ▸ h) id⟩
      · simp [ih]

private theorem dedupRows_nodup {m : Nat} (I : List (Fin m)) : (dedupRows I).Nodup := by
  induction I with
  | nil => exact List.nodup_nil
  | cons i is ih =>
      dsimp only [dedupRows]
      split_ifs with h
      · exact ih
      · exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedupRows_iff is i).mp hm), ih⟩

private theorem dedupRows_length_le {m : Nat} (I : List (Fin m)) :
    (dedupRows I).length ≤ I.length := by
  induction I with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
      dsimp only [dedupRows]
      split_ifs <;> simp <;> omega

private theorem nwImpliesRows_subset {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool}
    {I J : List (Fin m)} {c : Clause n}
    (hsub : ∀ i ∈ I, i ∈ J) (hI : nwImpliesRows G f b I c) :
    nwImpliesRows G f b J c :=
  fun x hx => hI x fun i hi => hx i (hsub i hi)

private theorem nwImpliesRows_weaken {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool}
    {I : List (Fin m)} {c₀ c : Clause n}
    (hsub : ∀ l ∈ c₀, l ∈ c) (hI : nwImpliesRows G f b I c₀) :
    nwImpliesRows G f b I c := by
  intro x hx
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c₀ x).mp (hI x hx)
  exact (Clause.eval_eq_true_iff c x).mpr ⟨l, hsub l hl, hle⟩

private theorem nwImpliesRows_resolve {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool}
    {I₁ I₂ : List (Fin m)} {v : Fin n} {cL cR c : Clause n}
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hL : nwImpliesRows G f b I₁ cL) (hR : nwImpliesRows G f b I₂ cR) :
    nwImpliesRows G f b (I₁ ++ I₂) c := by
  intro x hx
  have hxL := hL x fun i hi => hx i (List.mem_append_left I₂ hi)
  have hxR := hR x fun i hi => hx i (List.mem_append_right I₁ hi)
  cases hxv : x v with
  | false =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cL x).mp hxL
      rcases hsubL l hl with rfl | hinc
      · simp only [Lit.eval, hxv] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c x).mpr ⟨l, hinc, hle⟩
  | true =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cR x).mp hxR
      rcases hsubR l hl with rfl | hinc
      · simp only [Lit.eval, hxv] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c x).mpr ⟨l, hinc, hle⟩

/-- **BSW Complexity Measure (`nwMu G f b c`):**
minimum duplicate-free row-subset cardinality `|I|` semantically implying clause `c` (`m + 1` if
no subset implies `c`). -/
noncomputable def nwMu {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (c : Clause n) : Nat := by
  classical
  exact if h : ∃ k : Nat, ∃ I : List (Fin m),
      I.Nodup ∧ I.length = k ∧ nwImpliesRows G f b I c
    then Nat.find h else m + 1

private theorem nwMu_le_of_implies {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool}
    {I : List (Fin m)} {c : Clause n} (hI : nwImpliesRows G f b I c) :
    nwMu G f b c ≤ I.length := by
  classical
  let I' := dedupRows I
  have hnd : I'.Nodup := dedupRows_nodup I
  have hlen : I'.length ≤ I.length := dedupRows_length_le I
  have hI' : nwImpliesRows G f b I' c :=
    nwImpliesRows_subset (fun i hi => (mem_dedupRows_iff I i).mpr hi) hI
  have hex : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ nwImpliesRows G f b J c :=
    ⟨I'.length, I', hnd, rfl, hI'⟩
  dsimp only [nwMu]
  simp only [hex, ↓reduceDIte]
  exact Nat.le_trans (Nat.find_min' hex ⟨I', hnd, rfl, hI'⟩) hlen

private theorem nwMu_spec {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {c : Clause n}
    (hex : ∃ I : List (Fin m), nwImpliesRows G f b I c) :
    ∃ I : List (Fin m), I.Nodup ∧ I.length = nwMu G f b c ∧
      nwImpliesRows G f b I c ∧
      ∀ i₀ ∈ I, ¬ nwImpliesRows G f b (I.filter fun i => decide (i ≠ i₀)) c := by
  classical
  obtain ⟨I₀, hI₀⟩ := hex
  let I₁ := dedupRows I₀
  have hnd₁ : I₁.Nodup := dedupRows_nodup I₀
  have hI₁ : nwImpliesRows G f b I₁ c :=
    nwImpliesRows_subset (fun i hi => (mem_dedupRows_iff I₀ i).mpr hi) hI₀
  have hexk : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ nwImpliesRows G f b J c :=
    ⟨I₁.length, I₁, hnd₁, rfl, hI₁⟩
  have hmu : nwMu G f b c = Nat.find hexk := by
    dsimp only [nwMu]; simp only [hexk, ↓reduceDIte]
  obtain ⟨I, hnd, hlen, himp⟩ := Nat.find_spec hexk
  refine ⟨I, hnd, by rw [hlen, hmu], himp, fun i₀ hi₀ hfilt => ?_⟩
  let I' := I.filter fun i => decide (i ≠ i₀)
  have hnd' : I'.Nodup := hnd.filter _
  have hlt : I'.length < I.length := by
    have hsub : I'.Sublist I := List.filter_sublist
    have hle := hsub.length_le
    have hne : I'.length ≠ I.length := by
      intro heq
      have hIeq : I' = I := hsub.eq_of_length heq
      have hm : i₀ ∈ I' := hIeq ▸ hi₀
      have hne0 := (List.mem_filter.mp hm).2
      simp at hne0
    omega
  have hmin := Nat.find_min hexk (by rw [← hlen]; exact hlt)
  exact hmin ⟨I', hnd', rfl, hfilt⟩

/-- **Boundary-Expansion Width Jump for Minimal Implicants (`nwMinimalImplicant_width_lb`):**
if `I` is a duplicate-free minimal implicating row subset for clause `c` and every `f i` is
`k`-immune (`k ≤ d`), then every row `i ∈ I` can have at most `d - k` unique neighbors outside
`vars(c)`, forcing `(uniqueBoundary G I).length ≤ I.length * (d - k) + clauseWidth c`. -/
theorem nwMinimalImplicant_width_lb {m n d k : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hkd : k ≤ d) (himm : ∀ i : Fin m, IsKImmunePred (f i) k)
    {I : List (Fin m)} (hnd : I.Nodup) {c : Clause n}
    (himp : nwImpliesRows G f b I c)
    (hmin : ∀ i₀ ∈ I, ¬ nwImpliesRows G f b (I.filter fun i => decide (i ≠ i₀)) c) :
    (uniqueBoundary G I).length ≤ I.length * (d - k) + clauseWidth c := by
  let cvars : List (Fin n) := (dedupLits c).map Lit.var
  let U_in := (uniqueBoundary G I).filter fun j => decide (j ∈ cvars)
  let U_out := (uniqueBoundary G I).filter fun j => decide (j ∉ cvars)
  have hU_split : (uniqueBoundary G I).length = U_in.length + U_out.length := by
    have hgen : ∀ l : List (Fin n),
        l.length = (l.filter fun j => decide (j ∈ cvars)).length +
                   (l.filter fun j => decide (j ∉ cvars)).length := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
          rw [List.filter_cons, List.filter_cons]
          by_cases hm : j ∈ cvars
          · simp [hm, ih]; omega
          · simp [hm, ih]; omega
    exact hgen (uniqueBoundary G I)
  have hU_in_le : U_in.length ≤ clauseWidth c := by
    have hnd_in : U_in.Nodup := (uniqueNeighbors_nodup G.toF2Matrix I).filter _
    have hsub : ∀ j ∈ U_in, j ∈ cvars := fun j hj =>
      of_decide_eq_true (List.mem_filter.mp hj).2
    have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset U_in cvars hnd_in hsub
    simpa [cvars, clauseWidth] using h1
  -- For each row `i₀ ∈ I`, the number of unique neighbors of `i₀` outside `cvars` is `≤ d - k`.
  have hrow_out_le : ∀ i₀ ∈ I,
      (U_out.filter fun j => G.toF2Matrix i₀ j).length ≤ d - k := by
    intro i₀ hi₀
    by_contra hgt
    have hfree_gt : d - k < (U_out.filter fun j => G.toF2Matrix i₀ j).length := by omega
    -- Minimality gives an assignment `x` satisfying `I \ {i₀}` and falsifying `c`.
    have hex_bad : ∃ x : Assignment n,
        (∀ i ∈ I.filter (fun i => decide (i ≠ i₀)), nwRowEval G f x i = b i) ∧
        Clause.eval c x = false := by
      by_contra hno
      apply hmin i₀ hi₀
      intro x hx
      cases hc : Clause.eval c x with
      | true => rfl
      | false => exact False.elim (hno ⟨x, hx, hc⟩)
    obtain ⟨x, hx_sat, hx_false⟩ := hex_bad
    let F0 := U_out.filter fun j => G.toF2Matrix i₀ j
    let S : Finset (Fin d) := Finset.univ.filter fun pos => G.nbr i₀ pos ∉ F0
    let Fpos : Finset (Fin d) := Finset.univ.filter fun pos => G.nbr i₀ pos ∈ F0
    have hdisj : Disjoint S Fpos := by
      rw [Finset.disjoint_left]
      intro p hpS hpF
      exact (Finset.mem_filter.mp hpS).2 (Finset.mem_filter.mp hpF).2
    have hunion : S ∪ Fpos = Finset.univ := by
      ext p
      simp only [S, Fpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em _).symm
    have hcard_sum : S.card + Fpos.card = d := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hF0_le : F0.length ≤ Fpos.card := by
      have hF0_nd : F0.Nodup :=
        ((uniqueNeighbors_nodup G.toF2Matrix I).filter _).filter _
      have hsub : ∀ j ∈ F0, j ∈ (Fpos.toList.map (G.nbr i₀)) := by
        intro j hj
        have hj_mat : G.toF2Matrix i₀ j = true := (List.mem_filter.mp hj).2
        obtain ⟨pos, hpos_eq⟩ := (G.toF2Matrix_eq_true_iff i₀ j).mp hj_mat
        refine List.mem_map.mpr ⟨pos, ?_, hpos_eq⟩
        rw [Finset.mem_toList]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ pos, hpos_eq ▸ hj⟩
      have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hF0_nd hsub
      simpa [List.length_map, Finset.length_toList] using h1
    have hScard : S.card < k := by
      change d - k < F0.length at hfree_gt
      omega
    let ρ : Fin d → Bool := fun pos => x (G.nbr i₀ pos)
    obtain ⟨v, hvS, hfv⟩ := himm i₀ S hScard ρ (b i₀)
    let x' : Assignment n := fun j =>
      if h : ∃ pos : Fin d, G.nbr i₀ pos = j then v (Classical.choose h) else x j
    have hx'_nbr : ∀ pos : Fin d, x' (G.nbr i₀ pos) = v pos := by
      intro pos
      have hex : ∃ p : Fin d, G.nbr i₀ p = G.nbr i₀ pos := ⟨pos, rfl⟩
      dsimp only [x']
      simp only [hex, ↓reduceDIte]
      have hch : Classical.choose hex = pos := G.nbr_inj i₀ (Classical.choose_spec hex)
      rw [hch]
    have hx'_diff : ∀ j : Fin n, x j ≠ x' j → j ∈ F0 := by
      intro j hne
      by_cases hex : ∃ pos : Fin d, G.nbr i₀ pos = j
      · obtain ⟨pos, hpos⟩ := hex
        have hx'j : x' j = v pos := by rw [← hpos]; exact hx'_nbr pos
        by_contra hnm
        have hpS : pos ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ pos, hpos ▸ hnm⟩
        have heq := hvS pos hpS
        dsimp only [ρ] at heq
        rw [hpos] at heq
        exact hne (by rw [hx'j, heq])
      · exfalso
        apply hne
        dsimp only [x']
        simp only [hex, ↓reduceDIte]
    -- `x'` satisfies all rows of `I`.
    have hx'_sat_I : ∀ i ∈ I, nwRowEval G f x' i = b i := by
      intro i hi
      by_cases hieq : i = i₀
      · subst hieq
        dsimp only [nwRowEval]
        have hfun : (fun pos => x' (G.nbr i pos)) = v := funext hx'_nbr
        rw [hfun]
        exact hfv
      · have hsame : (fun pos => x' (G.nbr i pos)) = (fun pos => x (G.nbr i pos)) := by
          funext pos
          by_contra hdiff
          have hjF0 : G.nbr i pos ∈ F0 := hx'_diff (G.nbr i pos) (Ne.symm hdiff)
          have hj_out : G.nbr i pos ∈ U_out := (List.mem_filter.mp hjF0).1
          have hj_uniq : G.nbr i pos ∈ uniqueBoundary G I := (List.mem_filter.mp hj_out).1
          have hj_i0 : G.toF2Matrix i₀ (G.nbr i pos) = true := (List.mem_filter.mp hjF0).2
          have hj_i : G.toF2Matrix i (G.nbr i pos) = true :=
            (G.toF2Matrix_eq_true_iff i _).mpr ⟨pos, rfl⟩
          obtain ⟨i₁, _, _, huniq, _⟩ := uniqueNeighbor_unique_row G.toF2Matrix hj_uniq
          have h1 : i = i₁ := by
            by_contra hne1
            have hf := huniq i hi hne1
            rw [hj_i] at hf; cases hf
          have h2 : i₀ = i₁ := by
            by_contra hne2
            have hf := huniq i₀ hi₀ hne2
            rw [hj_i0] at hf; cases hf
          exact hieq (h1.trans h2.symm)
        dsimp only [nwRowEval]
        rw [hsame]
        exact hx_sat i (List.mem_filter.mpr ⟨hi, decide_eq_true hieq⟩)
    -- Therefore `Clause.eval c x' = true`, so some literal in `dedupLits c` changed value,
    -- contradicting that `x'` only differs from `x` on `F0 ⊆ U_out` (disjoint from `cvars`).
    have hx'_c_true : Clause.eval c x' = true := himp x' hx'_sat_I
    obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c x').mp hx'_c_true
    have hlv_diff : x l.var ≠ x' l.var := by
      intro heq
      have hla : l.eval x = true := by
        dsimp only [Lit.eval] at hlt ⊢; rw [heq]; exact hlt
      have hct : Clause.eval c x = true := (Clause.eval_eq_true_iff c x).mpr ⟨l, hl, hla⟩
      rw [hct] at hx_false; cases hx_false
    have hlv_F0 : l.var ∈ F0 := hx'_diff l.var hlv_diff
    have hlv_out : l.var ∈ U_out := (List.mem_filter.mp hlv_F0).1
    have hlv_not_cvars : l.var ∉ cvars := of_decide_eq_true (List.mem_filter.mp hlv_out).2
    have hlv_in_cvars : l.var ∈ cvars :=
      List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
    exact hlv_not_cvars hlv_in_cvars
  -- Double-count `U_out` across rows of `I`.
  have hU_out_sum : (I.map fun i => (U_out.filter fun j => G.toF2Matrix i j).length).sum =
      U_out.length := by
    have hgen : ∀ U : List (Fin n),
        (∀ j ∈ U, ∃ i₀ ∈ I, G.toF2Matrix i₀ j = true ∧
          ∀ i ∈ I, i ≠ i₀ → G.toF2Matrix i j = false) →
        (I.map fun i => (U.filter fun j => G.toF2Matrix i j).length).sum = U.length := by
      intro U
      induction U with
      | nil =>
          intro _
          have hz : ∀ l : List (Fin m), (l.map fun _ => (0 : Nat)).sum = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons _ ls ih => simp [ih]
          simp [hz]
      | cons j js ih =>
          intro hU
          obtain ⟨i₀, hi₀, hA0, huniq⟩ := hU j (List.mem_cons_self ..)
          have hjs := ih (fun k hk => hU k (List.mem_cons_of_mem j hk))
          have hstep : ∀ l : List (Fin m), l.Nodup → (∀ i ∈ l, i ∈ I) →
              (l.map fun i => ((j :: js).filter fun k => G.toF2Matrix i k).length).sum =
              (l.map fun i => (js.filter fun k => G.toF2Matrix i k).length).sum +
                if i₀ ∈ l then 1 else 0 := by
            intro l
            induction l with
            | nil => intro _ _; simp
            | cons i ls ih_l =>
                intro hnd_l hsub
                obtain ⟨hnm, hnd_ls⟩ := List.nodup_cons.mp hnd_l
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                  ih_l hnd_ls (fun k hk => hsub k (List.mem_cons_of_mem i hk))]
                rw [List.filter_cons]
                by_cases hieq : i = i₀
                · subst hieq
                  simp [hA0, hnm]
                  omega
                · have hne := huniq i (hsub i (List.mem_cons_self ..)) hieq
                  have hne_sym : i₀ ≠ i := fun h => hieq h.symm
                  simp [hne, hne_sym]
                  omega
          rw [hstep I hnd (fun _ h => h), hjs]
          simp [hi₀]
    exact hgen U_out fun j hj => by
      have hju : j ∈ uniqueBoundary G I := (List.mem_filter.mp hj).1
      obtain ⟨i₀, hi₀, hA0, huniq, _⟩ := uniqueNeighbor_unique_row G.toF2Matrix hju
      exact ⟨i₀, hi₀, hA0, huniq⟩
  have hsum_bound : ∀ l : List (Fin m), (∀ i ∈ l, i ∈ I) →
      (l.map fun i => (U_out.filter fun j => G.toF2Matrix i j).length).sum ≤
        l.length * (d - k) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i ls ih =>
        intro hsub
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hi := hrow_out_le i (hsub i (List.mem_cons_self ..))
        have hls := ih (fun k hk => hsub k (List.mem_cons_of_mem i hk))
        omega
  have hU_out_le : U_out.length ≤ I.length * (d - k) := by
    rw [← hU_out_sum]
    exact hsum_bound I (fun _ h => h)
  omega

/-- **ABSRW General `k`-Immune Resolution Width Lower Bound (`absrw_nw_kImmune_res_width_lb`):**
for any `(r, cExp)`-boundary-expanding `G : BipartiteGenGraph m n d` (`2 ≤ r`), any `k`-immune
predicate family `f` with `k ≤ d` and `d < cExp + k`, and any target string `b : Fin m → Bool`,
every `DAGResProof (tauCNF G f b)` has width at least `(cExp + k - d) * (r / 2 + 1)`. -/
theorem absrw_nw_kImmune_res_width_lb {m n d r cExp k : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r cExp) (hr : 2 ≤ r)
    (hkd : k ≤ d) (hgap : d < cExp + k)
    (himm : ∀ i : Fin m, IsKImmunePred (f i) k)
    (π : DAGResProof (tauCNF G f b)) :
    (cExp + k - d) * (r / 2 + 1) ≤ π.width := by
  have hunsat : (tauCNF G f b).Unsatisfiable := dagRes_sound π
  have hnil_imp : nwImpliesRows G f b (List.finRange m) ([] : Clause n) := by
    intro x hx
    exfalso
    have hsat : CNF.eval (tauCNF G f b) x = true := by
      rw [tauCNF_eval_iff]
      funext i
      exact hx i (List.mem_finRange i)
    have hf := hunsat x
    rw [hsat] at hf; cases hf
  have hnil_gt : r < nwMu G f b ([] : Clause n) := by
    by_contra hle
    have hle' : nwMu G f b ([] : Clause n) ≤ r := by omega
    obtain ⟨I, hnd, hlen, himp, _⟩ := nwMu_spec ⟨List.finRange m, hnil_imp⟩
    obtain ⟨x, hx, _⟩ :=
      tauCNF_locally_sat_of_kImmune_expansion G f b hexp himm hgap I hnd (by rw [hlen]; exact hle')
    have hfalse := himp x hx
    cases hfalse
  have hstep_sub : ∀ (prev : List (Clause n)) (s : DAGResStep n),
      s.isValid (tauCNF G f b) prev = true →
      (∀ c ∈ prev, ∃ I, nwImpliesRows G f b I c) →
      (∃ I, nwImpliesRows G f b I s.clause) ∧
      (nwMu G f b s.clause ≤ 1 ∨
        ∃ c₀ ∈ prev, nwMu G f b s.clause ≤ nwMu G f b c₀ ∨
        ∃ c₁ ∈ prev, ∃ c₂ ∈ prev,
          nwMu G f b s.clause ≤ nwMu G f b c₁ + nwMu G f b c₂) := by
    intro prev s hv hprev
    cases s with
    | axiomClause c =>
        have hc : c ∈ tauCNF G f b := of_decide_eq_true hv
        obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
        have himp : nwImpliesRows G f b [i] c := by
          intro x hx
          have hrow : CNF.eval (tauRowClauses G f b i) x = true :=
            (tauRowClauses_eval_iff G f b i x).mpr (hx i (List.mem_cons_self ..))
          exact (CNF.eval_eq_true_iff _ x).mp hrow c hci
        exact ⟨⟨[i], himp⟩, Or.inl (nwMu_le_of_implies himp)⟩
    | weaken idx c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hget : prev[idx]? with _ | c₀
        · rw [hget] at hv; cases hv
        · rw [hget] at hv
          have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
          have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp hv l hl)
          obtain ⟨I₀, _, hlen₀, himp₀, _⟩ := nwMu_spec (hprev c₀ hc₀_mem)
          have himp := nwImpliesRows_weaken hsub himp₀
          have hle : nwMu G f b c ≤ nwMu G f b c₀ := by
            rw [← hlen₀]; exact nwMu_le_of_implies himp
          exact ⟨⟨I₀, himp⟩, Or.inr ⟨c₀, hc₀_mem, Or.inl hle⟩⟩
    | resolve v iL iR c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hL : prev[iL]? with _ | cL
        · rw [hL] at hv; cases hv
        · rcases hR : prev[iR]? with _ | cR
          · rw [hL, hR] at hv; cases hv
          · rw [hL, hR] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
            obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
            have hcL_mem : cL ∈ prev := List.mem_of_getElem? hL
            have hcR_mem : cR ∈ prev := List.mem_of_getElem? hR
            obtain ⟨IL, _, hlenL, himpL, _⟩ := nwMu_spec (hprev cL hcL_mem)
            obtain ⟨IR, _, hlenR, himpR, _⟩ := nwMu_spec (hprev cR hcR_mem)
            have himp := nwImpliesRows_resolve hsubL hsubR himpL himpR
            have hle : nwMu G f b c ≤ nwMu G f b cL + nwMu G f b cR := by
              have h1 := nwMu_le_of_implies himp
              rw [List.length_append, hlenL, hlenR] at h1
              exact h1
            exact ⟨⟨IL ++ IR, himp⟩,
              Or.inr ⟨cL, hcL_mem, Or.inr ⟨cL, hcL_mem, cR, hcR_mem, hle⟩⟩⟩
  have hwalk : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid (tauCNF G f b) prev ss = true →
      (∀ c ∈ prev, (∃ I, nwImpliesRows G f b I c) ∧ nwMu G f b c ≤ r / 2) →
      (∃ s ∈ ss, r / 2 < nwMu G f b s.clause) →
      ∃ s ∈ ss, (∃ I, nwImpliesRows G f b I s.clause) ∧
        r / 2 < nwMu G f b s.clause ∧ nwMu G f b s.clause ≤ r := by
    intro ss
    induction ss with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons s rest ih =>
        intro prev hv hprev hbig
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hex_s, hsub_s⟩ := hstep_sub prev s hv.1 (fun c hc => (hprev c hc).1)
        by_cases hgt : r / 2 < nwMu G f b s.clause
        · refine ⟨s, List.mem_cons_self, hex_s, hgt, ?_⟩
          rcases hsub_s with h1 | ⟨c₀, hc₀, hle0 | ⟨c₁, hc₁, c₂, hc₂, hle12⟩⟩
          · omega
          · have := (hprev c₀ hc₀).2; omega
          · have h1 := (hprev c₁ hc₁).2
            have h2 := (hprev c₂ hc₂).2
            omega
        · have hle_s : nwMu G f b s.clause ≤ r / 2 := by omega
          have hbig_rest : ∃ s' ∈ rest, r / 2 < nwMu G f b s'.clause := by
            obtain ⟨s', hs', hgt'⟩ := hbig
            rcases List.mem_cons.mp hs' with rfl | hrest
            · exact False.elim (hgt hgt')
            · exact ⟨s', hrest, hgt'⟩
          have hprev' : ∀ c ∈ prev ++ [s.clause],
              (∃ I, nwImpliesRows G f b I c) ∧ nwMu G f b c ≤ r / 2 := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev c h1
            · obtain rfl := List.mem_singleton.mp h2
              exact ⟨hex_s, hle_s⟩
          obtain ⟨s', hs', h1, h2, h3⟩ := ih (prev ++ [s.clause]) hv.2 hprev' hbig_rest
          exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
  have hbig0 : ∃ s ∈ π.steps, r / 2 < nwMu G f b s.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; omega
  obtain ⟨sMid, hsMid_mem, hex_mid, hgt_mid, hle_mid⟩ :=
    hwalk π.steps [] π.valid (fun _ h => by cases h) hbig0
  obtain ⟨I, hnd, hlen, himp, hmin⟩ := nwMu_spec hex_mid
  have hI_le_r : I.length ≤ r := by rw [hlen]; exact hle_mid
  have hI_ge : r / 2 + 1 ≤ I.length := by rw [hlen]; omega
  have hexp_I : cExp * I.length ≤ (uniqueBoundary G I).length := hexp I hnd hI_le_r
  have hjump := nwMinimalImplicant_width_lb G f b hkd himm hnd himp hmin
  have hcw_le_w : clauseWidth sMid.clause ≤ π.width := clauseWidth_le_dagStepsWidth hsMid_mem
  have hmul_sub : (cExp + k - d) * I.length + I.length * (d - k) = cExp * I.length := by
    have hsum : (cExp + k - d) + (d - k) = cExp := by omega
    calc (cExp + k - d) * I.length + I.length * (d - k)
        = ((cExp + k - d) + (d - k)) * I.length := by ring
      _ = cExp * I.length := by rw [hsum]
  have hcw_ge_I : (cExp + k - d) * I.length ≤ clauseWidth sMid.clause := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left (cExp + k - d) hI_ge) (Nat.le_trans hcw_ge_I hcw_le_w)

/-- Direct `ValidRowBlockSystem` witness packaging `tauCNF G f b` for full-sensitive predicates
`f` on an `(r, cExp)`-boundary expander `G` (`1 ≤ cExp`), bridging directly into
`BSWWidthSizeAndExpanderRes.bsw_expander_width_lb`. -/
def tauCNF_validRowBlockSystem {m n d r cExp : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r cExp) (hc : 1 ≤ cExp)
    (hsens : ∀ i : Fin m, IsFullSensitive (f i)) :
    ValidRowBlockSystem n m n (tauCNF G f b) where
  Valid := fun _ => True
  RowSat := fun i x => nwRowEval G f x i = b i
  mat := G.toF2Matrix
  r := r
  cExp := cExp
  blameDeg := 1
  blameCols := fun v => [v]
  blameDeg_le := fun _ => Nat.le_refl 1
  boundary_exp := hexp
  axiom_covered := fun c hc_mem => by
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc_mem
    refine Or.inr ⟨i, fun x _ hx => ?_⟩
    have hrow : CNF.eval (tauRowClauses G f b i) x = true :=
      (tauRowClauses_eval_iff G f b i x).mpr (hx i (List.mem_cons_self ..))
    exact (CNF.eval_eq_true_iff _ x).mp hrow c hci
  local_sat := fun I hnd hle => by
    have hexp1 : HasBoundaryExpansion G r 1 := fun J hJnd hJle =>
      Nat.le_trans (Nat.mul_le_mul_right J.length hc) (hexp J hJnd hJle)
    obtain ⟨x, hx, _⟩ := tauCNF_locally_sat_of_expansion G f b hexp1 hsens I hnd hle
    exact ⟨x, trivial, hx⟩
  unique_flip_repair := fun I j i₀ hi₀ hA0 huniq x _ hx_other => by
    by_cases hsat0 : nwRowEval G f x i₀ = b i₀
    · refine ⟨x, trivial, fun i hi => ?_, fun v hne => False.elim (hne rfl)⟩
      by_cases hieq : i = i₀
      · exact hieq ▸ hsat0
      · exact hx_other i hi hieq
    · obtain ⟨pos₀, hpos₀⟩ := (G.toF2Matrix_eq_true_iff i₀ j).mp hA0
      let x' : Assignment n := Function.update x j (!x j)
      refine ⟨x', trivial, fun i hi => ?_, fun v hne => ?_⟩
      · by_cases hieq : i = i₀
        · subst hieq
          have hupd : (fun pos => x' (G.nbr i pos)) =
              Function.update (fun pos => x (G.nbr i pos)) pos₀ (!(x (G.nbr i pos₀))) := by
            funext pos
            by_cases hp : pos = pos₀
            · subst hp; simp [x', hpos₀]
            · have hne : G.nbr i pos ≠ j := by rw [← hpos₀]; exact fun h => hp (G.nbr_inj i h)
              simp [x', hp, hne]
          dsimp only [nwRowEval] at hsat0 ⊢
          rw [hupd, hsens i pos₀]
          cases hfe : f i (fun pos => x (G.nbr i pos)) <;> cases hbi : b i <;> simp_all
        · have hsame : (fun pos => x' (G.nbr i pos)) = (fun pos => x (G.nbr i pos)) := by
            funext pos
            have hne : G.nbr i pos ≠ j := by
              intro heq
              have hA : G.toF2Matrix i j = true :=
                (G.toF2Matrix_eq_true_iff i j).mpr ⟨pos, heq⟩
              have hf := huniq i hi hieq
              rw [hA] at hf; cases hf
            simp [x', hne]
          dsimp only [nwRowEval]
          rw [hsame]
          exact hx_other i hi hieq
      · by_cases hvj : v = j
        · exact hvj ▸ List.mem_cons_self
        · exfalso; apply hne; simp [x', hvj]

/-- **ABSRW Resolution Width Lower Bound (`absrw_nw_res_width_lb`):**
for every `(r, cExp)`-boundary-expanding bipartite graph `G` (`2 ≤ r`, `1 ≤ cExp`), every
full-sensitive base predicate family `f`, and every `b : Fin m → Bool`, every
`DAGResProof (tauCNF G f b)` has width at least `cExp * (r / 2 + 1)` (in particular `≥ cExp * r / 2`). -/
theorem absrw_nw_res_width_lb {m n d r cExp : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r cExp) (hr : 2 ≤ r) (hc : 1 ≤ cExp)
    (hsens : ∀ i : Fin m, IsFullSensitive (f i))
    (π : DAGResProof (tauCNF G f b)) :
    cExp * (r / 2 + 1) ≤ π.width ∧ cExp * r / 2 ≤ π.width := by
  have h1 := bsw_expander_width_lb (tauCNF_validRowBlockSystem G f b hexp hc hsens) hr π
  dsimp only [tauCNF_validRowBlockSystem] at h1
  have h2 : cExp * (r / 2 + 1) ≤ π.width := by simpa using h1
  have h3 : cExp * r / 2 ≤ cExp * (r / 2 + 1) := by
    have hmul : cExp * r ≤ 2 * (cExp * (r / 2 + 1)) := by
      have : r ≤ 2 * (r / 2 + 1) := by omega
      calc cExp * r ≤ cExp * (2 * (r / 2 + 1)) := Nat.mul_le_mul_left cExp this
        _ = 2 * (cExp * (r / 2 + 1)) := by ring
    exact (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)).mpr (by omega)
  exact ⟨h2, Nat.le_trans h3 h2⟩

/-! ## Section 2: Ben-Sasson–Wigderson Size–Width Tradeoff Lifts -/

/-- **Parametric `k`-Immune `DAGRes` & `TreeRes` Width + Size Lower Bounds
(`absrw_nw_kImmune_res_width_size_lb`):**
combines `absrw_nw_kImmune_res_width_lb` with `bsw_dag_width_to_size` and `bsw_tree_width_to_size`. -/
theorem absrw_nw_kImmune_res_width_size_lb {m n d r cExp k : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r cExp) (hr : 2 ≤ r)
    (hkd : k ≤ d) (hgap : d < cExp + k)
    (himm : ∀ i : Fin m, IsKImmunePred (f i) k) :
    let W := (cExp + k - d) * (r / 2 + 1)
    (∀ π : DAGResProof (tauCNF G f b),
      W ≤ π.width ∧ 2 ^ ((W - d) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof (tauCNF G f b),
      W ≤ treeResWidth t.tree ∧ 2 ^ (W - d) ≤ t.tree.size) := by
  intro W
  have hcw : cnfWidth (tauCNF G f b) ≤ d := tauCNF_cnfWidth_le G f b
  have hdag_w : ∀ π : DAGResProof (tauCNF G f b), W ≤ π.width :=
    absrw_nw_kImmune_res_width_lb G f b hexp hr hkd hgap himm
  have htree_w : ∀ t : TreeResProof (tauCNF G f b), W ≤ treeResWidth t.tree := by
    intro t
    obtain ⟨π, _, hπw⟩ := treeRes_embeds_in_dagRes t
    rw [← hπw]
    exact hdag_w π
  refine ⟨fun π => ⟨hdag_w π, ?_⟩, fun t => ⟨htree_w t, ?_⟩⟩
  · have hbsw := bsw_dag_width_to_size hdag_w π
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) hbsw
    have hsub : W - d ≤ W - cnfWidth (tauCNF G f b) := by omega
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  · have hbsw := (bsw_tree_width_to_size htree_w t).2.1
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) hbsw
    omega

/-- **Parametric Full-Sensitive `DAGRes` & `TreeRes` Width + Size Lower Bounds
(`absrw_nw_res_width_size_lb`):**
specializes `absrw_nw_kImmune_res_width_size_lb` to `k = d` (`cExp * (r / 2 + 1)` width). -/
theorem absrw_nw_res_width_size_lb {m n d r cExp : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r cExp) (hr : 2 ≤ r) (hc : 1 ≤ cExp)
    (hsens : ∀ i : Fin m, IsFullSensitive (f i)) :
    let W := cExp * (r / 2 + 1)
    (∀ π : DAGResProof (tauCNF G f b),
      W ≤ π.width ∧ 2 ^ ((W - d) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof (tauCNF G f b),
      W ≤ treeResWidth t.tree ∧ 2 ^ (W - d) ≤ t.tree.size) := by
  have h := absrw_nw_kImmune_res_width_size_lb G f b hexp hr (Nat.le_refl d) (by omega)
    (fun i => (hsens i).toKImmunePred)
  simpa [Nat.add_sub_cancel] using h

/-! ## Section 3: Unconditional Explicit-Expander `Ω(n)` Width & `2^{Ω(n)}` Size Bounds -/

private theorem exp_div_lb_for_width {n : Nat} (hn : 60000000 ≤ n) :
    n / 60000000 ≤ ((n / 604) / 2 + 1 - 8) ^ 2 / (8 * n) := by
  let q := n / 1250
  have hq_lb : 48000 ≤ q := by dsimp only [q]; omega
  have hw_sub : q ≤ (n / 604) / 2 + 1 - 8 := by dsimp only [q]; omega
  have hn_ub : 8 * n ≤ 48000 * q := by
    have hdm := Nat.div_add_mod n 1250
    have hmod := Nat.mod_lt n (by decide : 0 < 1250)
    dsimp only [q] at hdm ⊢
    omega
  have hdiv_eq : n / 60000000 = q / 48000 := by
    dsimp only [q]
    rw [Nat.div_div_eq_div_mul]
  have hmul : (n / 60000000) * (8 * n) ≤ ((n / 604) / 2 + 1 - 8) ^ 2 := by
    calc (n / 60000000) * (8 * n)
        ≤ (q / 48000) * (48000 * q) := by
          rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub
      _ = ((q / 48000) * 48000) * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 48000)
      _ ≤ ((n / 604) / 2 + 1 - 8) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul hw_sub hw_sub
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

/-- **Unconditional Linear `NW_{XOR}` `DAGRes` & `TreeRes` Lower Bounds
(`absrw_explicit_nw_xor_dagRes_exp_lb`):**
on the explicit `(n / 604, 2)`-boundary expander `explicitNWGenGraph n hn` (`m = 2 * n`, `d = 8`)
with `f = xorPred 8`, there exists a constant `C ≥ 1` such that for every `n ≥ C`:
1. non-outputs `b ∉ range(NW_{G, xor})` unconditionally exist, and
2. for **every** non-output `b ∉ range(NW_{G, xor})`, `tauCNF G xor b` is unsatisfiable and every
   `DAGResProof` and `TreeResProof` requires width `> n / C` and size `≥ 2 ^ (n / C)`. -/
theorem absrw_explicit_nw_xor_dagRes_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (n : Nat) (hn : C ≤ n),
      let G := explicitNWGenGraph n (by omega)
      let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorPred 8
      (∃ b : Fin (2 * n) → Bool, ¬ InNWRange G f b) ∧
      ∀ b : Fin (2 * n) → Bool, ¬ InNWRange G f b →
        (tauCNF G f b).Unsatisfiable ∧
        (∀ π : DAGResProof (tauCNF G f b),
          n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ t : TreeResProof (tauCNF G f b),
          n / C < treeResWidth t.tree ∧ 2 ^ (n / C) ≤ t.tree.size) := by
  refine ⟨60000000, by decide, fun n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorPred 8
  refine ⟨exists_nonOutput_of_lt (by omega) G f, fun b hnot => ?_⟩
  have hunsat : (tauCNF G f b).Unsatisfiable := (tauCNF_unsat_iff G f b).mpr hnot
  have hexp : HasBoundaryExpansion G (n / 604) 2 :=
    explicitNWGenGraph_boundary_expansion n (by omega)
  obtain ⟨hdag, htree⟩ := absrw_nw_res_width_size_lb G f b hexp (by omega) (by decide)
    (fun _ => xorPred_fullSensitive 8)
  have hexp_pow := exp_div_lb_for_width hn
  have hmono_exp : ((n / 604) / 2 + 1 - 8) ^ 2 / (8 * n) ≤
      (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n) :=
    Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨hunsat, fun π => ?_, fun t => ?_⟩
  · obtain ⟨hw, hs⟩ := hdag π
    exact ⟨by omega,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hexp_pow hmono_exp)) hs⟩
  · obtain ⟨hw, hs⟩ := htree t
    exact ⟨by omega,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hs⟩

/-- **Unconditional Non-Linear Resilient `NW_{xorAnd}` `DAGRes` & `TreeRes` Lower Bounds
(`absrw_explicit_nw_nonlinear_dagRes_exp_lb`):**
using the non-`𝔽₂`-affine `7`-immune base predicate `xorAndPred 8 _` (`x₀ ⊕ (x₁ ∧ x₂) ⊕ x₃ ⊕ ... ⊕ x₇`)
on `explicitNWGenGraph n hn`, proves unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes` and
`TreeRes` size lower bounds for **every** non-output `b ∉ range(NW_{G, xorAnd})`. -/
theorem absrw_explicit_nw_nonlinear_dagRes_exp_lb :
    ¬ IsF2AffinePred (xorAndPred 8 (by decide)) ∧
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (n : Nat) (hn : C ≤ n),
      let G := explicitNWGenGraph n (by omega)
      let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorAndPred 8 (by decide)
      (∃ b : Fin (2 * n) → Bool, ¬ InNWRange G f b) ∧
      ∀ b : Fin (2 * n) → Bool, ¬ InNWRange G f b →
        (tauCNF G f b).Unsatisfiable ∧
        (∀ π : DAGResProof (tauCNF G f b),
          n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ t : TreeResProof (tauCNF G f b),
          n / C < treeResWidth t.tree ∧ 2 ^ (n / C) ≤ t.tree.size) := by
  refine ⟨xorAndPred_not_f2_affine 8 (by decide), 60000000, by decide, fun n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorAndPred 8 (by decide)
  refine ⟨exists_nonOutput_of_lt (by omega) G f, fun b hnot => ?_⟩
  have hunsat : (tauCNF G f b).Unsatisfiable := (tauCNF_unsat_iff G f b).mpr hnot
  have hexp : HasBoundaryExpansion G (n / 604) 2 :=
    explicitNWGenGraph_boundary_expansion n (by omega)
  obtain ⟨hdag, htree⟩ := absrw_nw_kImmune_res_width_size_lb G f b hexp (by omega)
    (by decide : 7 ≤ 8) (by decide : 8 < 2 + 7)
    (fun _ => xorAndPred_kImmune 8 (by decide))
  have hexp_pow := exp_div_lb_for_width hn
  refine ⟨hunsat, fun π => ?_, fun t => ?_⟩
  · obtain ⟨hw, hs⟩ := hdag π
    have h1 : 2 + 7 - 8 = 1 := by decide
    simp only [h1, Nat.one_mul] at hw hs
    exact ⟨by omega, Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_pow) hs⟩
  · obtain ⟨hw, hs⟩ := htree t
    have h1 : 2 + 7 - 8 = 1 := by decide
    simp only [h1, Nat.one_mul] at hw hs
    exact ⟨by omega, Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hs⟩

/-- **Canonical `3`-Ary Non-Linear `x₀ ⊕ (x₁ ∧ x₂)` (`xorAnd3Pred`) Width & Size Lower Bound
(`absrw_nw_xorAnd3_res_width_size_lb`):**
for any `(r, 2)`-boundary-expanding `3`-regular generator graph `G : BipartiteGenGraph m n 3`
(`2 ≤ r`) and any `b : Fin m → Bool`, every `DAGResProof` of `tauCNF G (fun _ => xorAnd3Pred) b`
has width `≥ r / 2 + 1` and size `≥ 2 ^ ((r / 2 + 1 - 3) ^ 2 / (8 * n))`, and every `TreeResProof`
has size `≥ 2 ^ (r / 2 + 1 - 3)`. -/
theorem absrw_nw_xorAnd3_res_width_size_lb {m n r : Nat}
    (G : BipartiteGenGraph m n 3) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r 2) (hr : 2 ≤ r) :
    ¬ IsF2AffinePred xorAnd3Pred ∧
    (∀ π : DAGResProof (tauCNF G (fun _ => xorAnd3Pred) b),
      r / 2 + 1 ≤ π.width ∧ 2 ^ ((r / 2 + 1 - 3) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof (tauCNF G (fun _ => xorAnd3Pred) b),
      r / 2 + 1 ≤ treeResWidth t.tree ∧ 2 ^ (r / 2 + 1 - 3) ≤ t.tree.size) := by
  have himm : IsKImmunePred xorAnd3Pred 2 := xorAndPred_kImmune 3 (by decide)
  obtain ⟨hdag, htree⟩ := absrw_nw_kImmune_res_width_size_lb G (fun _ => xorAnd3Pred) b
    hexp hr (by decide : 2 ≤ 3) (by decide : 3 < 2 + 2) (fun _ => himm)
  exact ⟨xorAnd3Pred_not_f2_affine, by simpa using hdag, by simpa using htree⟩

end PNP.ABSRWNWResolutionWidthSizeLB
