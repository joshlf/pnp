/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import PNP.IPSSymmetricPolynomialReductionCore
import PNP.ExpanderSoSLowerBounds
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Berkholz–Grohe `PC` Symmetry Breakdown, `k`-WL = `mon-PC_k`, & Modular Maschke Dichotomy

This module formalizes the core algebraic proof-complexity results of Christoph Berkholz and
Martin Grohe (*ICALP 2015*, `doi:10.1007/978-3-662-47672-7_13`, `arXiv:1502.05912`) alongside the
exact modular Maschke breakdown dichotomy and its separation from Impagliazzo–Pudlák–Sgall (1999)
trivial-irrep blindness:

1. **Graph Isomorphism Polynomial System & `k`-WL ↔ Monotone Degree-`k` `PC` (`Section 1`):**
   - Defines the polynomial system `graphIsoPolySys R G H` over `Fin (n * n)` variables `X_{u, v}`
     for any commutative ring `R`, proving faithfulness (`GraphIso G H` ↔ common `{0, 1}` root over
     any field) and unconditional `PC` / `AlgNS` soundness (`graphIsoPolySys_unsat_of_pc`,
     `graphIsoPolySys_unsat_of_algNS`).
   - Formalizes monotone degree-`k` Polynomial Calculus (`MonPCProof G H`, `mon-PC_k`) permitting
     nonnegative monomial-cone elimination over `{0, 1}` partial-isomorphism monomials, and proves
     the exact equivalence `kwl_iff_not_monPC`: `KWLIndistinguishable G H k ↔ ¬ ∃ π : MonPCProof
     G H, π.deg ≤ k`, together with `kwl_blocks_algNS_rat`.

2. **Degree-`2` `NS_{𝔽₂}` Collapse on Base-Colored CFI vs. Colored `k`-WL (`Section 2`):**
   - Defines base-gadget coloring `cfiColor B` and `cfiColoredIsoPolySys R B hreg f₀ f₁`.
   - Constructs a closed-form degree-`≤ 2` `AlgNSRefutation (ZMod 2)` (and `PCProof (ZMod 2)`) for
     every 3-regular simple graph `B` and parity-separated charge vectors `xorList f₀ ≠ xorList f₁`
     (`cfi_colored_deg2_ns_f2_refutation`), instantiated on `explicitCubicExpander n` and verified
     by choice-free `decide` on `CFI(K₄)` (`cfi_k4_deg2_ns_f2_witness`).
   - Proves that Duplicator simultaneously preserves `cfiColor B` for `k = n / 256 = Ω(N)` pebbles
     (`explicitCubicExpander_colored_bijPebble_win`).

3. **Explicit `p ∣ |G|` Maschke Dichotomy vs. `IPS '99` `e_k` Trivial-Irrep Blindness (`Section 3`):**
   - Proves `maschke_group_reg_breakdown_iff`: the trivial 1D submodule of `𝔽_p[G]` admits a
     `G`-invariant linear complement iff `¬ (p ∣ Fintype.card G)`.
   - Proves `maschke_sm_perm_complement_iff`: the trivial 1D line of `𝔽_p^m` admits an
     `S_m`-invariant complement (and splits with the augmentation hyperplane) iff `¬ (p ∣ m)`, with
     choice-free `decide` witnesses (`maschke_breakdown_and_split_witness`).
   - Proves `ipsSymEval_rename_perm_invariant`: `IPSSymmetricPolynomialReductionCore.ipsSymEval`
     is `S_n`-invariant even in characteristic `0`, separating modular Maschke breakdown (`p ∣ |G|`)
     from `IPS '99` elementary-symmetric (`e_k`) trivial-irrep blindness.

(Unordered CFI `Ω(n)` `PC_F` (`(2 : F) ≠ 0`) and `SoS`/`Psatz` lower bounds reside in
`PNP.EquivariantSoSAndProofSymmetryAtlas`.)

## Prior-Art Context

This module complements `https://github.com/cslib-community/cslib-frontier` (`PseudoBoolean/Symmetry.lean`)
with algebraic `PC`/`NS` symmetry-breaking and modular representation barriers, while remaining
cleanly partitioned from Resolution width saturation in `PNP.BerkholzResolutionWidthHardness`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BerkholzGroheSymmetryPCAndMaschkeCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.AlgebraicProofCore
open PNP.IPSSymmetricPolynomialReductionCore

/-! ## General Algebraic, Degree-Preserving `NS`-to-`PC`, & Sum Helpers -/

section Helpers

private theorem list_sum_finRange {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using ha), ih hrest]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext i
  simp [List.mem_finRange]

private theorem list_zipWith_mul_sum_eq {R : Type} [CommRing R] {n : Nat} :
    ∀ (ps xs : List (MvPolynomial (Fin n) R)) (h : ps.length = xs.length),
      (∑ j : Fin xs.length,
        (ps[j.val]'(by rw [h]; exact j.isLt)) * xs[j.val]) =
      (List.zipWith (· * ·) ps xs).sum
  | [], [], _ => by simp
  | p :: ps, x :: xs, h => by
      have h' : ps.length = xs.length := by simpa using h
      rw [List.zipWith_cons_cons, List.sum_cons]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [list_zipWith_mul_sum_eq ps xs h']

private theorem list_zipWith_mul_append {R : Type} [CommRing R] {n : Nat}
    {ps₁ ps₂ xs₁ xs₂ : List (MvPolynomial (Fin n) R)} (h : ps₁.length = xs₁.length) :
    List.zipWith (· * ·) (ps₁ ++ ps₂) (xs₁ ++ xs₂) =
      List.zipWith (· * ·) ps₁ xs₁ ++ List.zipWith (· * ·) ps₂ xs₂ := by
  induction ps₁ generalizing xs₁ with
  | nil =>
      cases xs₁ with
      | nil => rfl
      | cons => cases h
  | cons p ps ih =>
      cases xs₁ with
      | nil => cases h
      | cons x xs =>
          simp only [List.cons_append, List.zipWith_cons_cons, ih (by simpa using h)]

private theorem list_zipWith_mul_map {α R : Type} [CommRing R] {n : Nat}
    (l : List α) (f g : α → MvPolynomial (Fin n) R) :
    List.zipWith (· * ·) (l.map f) (l.map g) = l.map (fun a => f a * g a) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

private theorem list_sum_map_flatMap {α β R : Type} [AddCommMonoid R]
    (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem totalDegree_neg_eq_local {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by ext m; simp [MvPolynomial.mem_support_iff]
  dsimp only [MvPolynomial.totalDegree]
  rw [hsupp]

private theorem totalDegree_sub_le_local {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact le_trans (MvPolynomial.totalDegree_add p (-q)) (by rw [totalDegree_neg_eq_local])

private theorem finsupp_sum_add_nat {N : Nat} (a b : Fin N →₀ Nat) :
    (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem finsupp_sum_single_nat {N : Nat} (i : Fin N) (k : Nat) :
    (Finsupp.single i k).sum (fun _ e => e) = k := by
  rw [Finsupp.sum_single_index]; rfl

private theorem totalDegree_smul_le_local {R : Type} [CommRing R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) : (c • p).totalDegree ≤ p.totalDegree := by
  rw [Algebra.smul_def]
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)

private theorem totalDegree_X_le_local {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X v : MvPolynomial (Fin n) R) 0]; simp
  · simp

private theorem totalDegree_list_sum_le {R : Type} [CommRing R] {n : Nat} :
    ∀ (l : List (MvPolynomial (Fin n) R)) (B : Nat),
      (∀ p ∈ l, p.totalDegree ≤ B) → l.sum.totalDegree ≤ B
  | [], _, _ => by simp
  | p :: ps, B, h => by
      rw [List.sum_cons]
      have hp := h p List.mem_cons_self
      have hps := totalDegree_list_sum_le ps B (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have ha := MvPolynomial.totalDegree_add p ps.sum
      omega

private theorem totalDegree_sum_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) (B : Nat)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := h a (Finset.mem_insert_self _ _)
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hadd := MvPolynomial.totalDegree_add (f a) (∑ i ∈ t, f i)
      omega

private theorem sum_exp_le_totalDegree {R : Type} [CommRing R] {n : Nat}
    {p : MvPolynomial (Fin n) R} {μ : Fin n →₀ Nat} (hμ : μ ∈ p.support) :
    μ.sum (fun _ e => e) ≤ p.totalDegree :=
  Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ

private theorem totalDegree_fin_sup_bound {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) {μ : Fin n →₀ Nat} (hμ : μ ∈ p.support) :
    (algCore_monoVars μ).length ≤ p.totalDegree := by
  rw [algCore_monoVars_length]
  exact sum_exp_le_totalDegree hμ

private theorem foldl_max_le_iff {l : List Nat} {init B : Nat} :
    l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ d ∈ l, d ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons d rest ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      constructor
      · intro ⟨hm, hr⟩
        exact ⟨le_trans (le_max_left _ _) hm, fun x hx => by
          rcases hx with rfl | hx
          · exact le_trans (le_max_right _ _) hm
          · exact hr x hx⟩
      · intro ⟨hi, hall⟩
        exact ⟨max_le hi (hall d (Or.inl rfl)), fun x hx => hall x (Or.inr hx)⟩

private theorem pcLinesAux_append_local {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) =
      pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => simp [pcLinesAux, ih]

private theorem pcLinesAux_getD_lt_local {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (acc : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) (idx : Nat),
      idx < acc.length →
      (pcLinesAux axioms acc steps).getD idx 0 = acc.getD idx 0 := by
  intro acc steps
  induction steps generalizing acc with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro idx hidx
      dsimp only [pcLinesAux]
      rw [ih (acc ++ [pcEvalStep axioms acc s]) idx (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]

private theorem algCore_pcEmitMulVars_deg_le {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (vs : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (idx : Nat),
      idx < acc.length →
      ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs),
        q ∈ acc ∨ polyDeg q ≤ vs.length + polyDeg (acc.getD idx 0)
  | [], acc, _, _, q, hq => Or.inl hq
  | v :: vs, acc, idx, hidx, q, hq => by
      let p1 := MvPolynomial.X v * acc.getD idx 0
      let acc' := acc ++ [p1]
      have hlen' : acc'.length = acc.length + 1 := by simp [acc']
      have hidx' : acc.length < acc'.length := by omega
      have hp1_eq : acc'.getD acc.length 0 = p1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hp1_deg : polyDeg p1 ≤ 1 + polyDeg (acc.getD idx 0) := by
        dsimp only [polyDeg, p1]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
          have := totalDegree_X_le_local (R := R) v; omega)
      dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep] at hq
      change q ∈ pcLinesAux axioms acc'
        (algCore_pcEmitMulVars acc.length (acc.length + 1) vs) at hq
      rw [← hlen'] at hq
      rcases algCore_pcEmitMulVars_deg_le axioms vs acc' acc.length hidx' q hq with hq' | hq_deg
      · rcases List.mem_append.mp hq' with h0 | h1
        · exact Or.inl h0
        · rw [List.mem_singleton] at h1; rw [h1, List.length_cons]; exact Or.inr (by omega)
      · rw [hp1_eq] at hq_deg
        rw [List.length_cons]
        exact Or.inr (by omega)

private theorem algCore_pcEmitScaledMul_deg_le {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (c : R) (baseIdx : Nat) (vs : List (Fin n)) :
    ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs),
      q ∈ acc ∨ polyDeg q ≤ vs.length + polyDeg (acc.getD baseIdx 0) := by
  let p0 := c • acc.getD baseIdx 0
  let acc1 := acc ++ [p0]
  have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
  have hp0_eq : acc1.getD acc.length 0 = p0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hp0_deg : polyDeg p0 ≤ polyDeg (acc.getD baseIdx 0) := totalDegree_smul_le_local c _
  intro q hq
  dsimp only [algCore_pcEmitScaledMul, pcLinesAux, pcEvalStep] at hq
  have h0_eq : c • acc.getD baseIdx 0 + (0 : R) • acc.getD 0 0 = p0 := by simp [p0]
  rw [h0_eq] at hq
  change q ∈ pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length (acc.length + 1) vs) at hq
  rw [← hlen1] at hq
  rcases algCore_pcEmitMulVars_deg_le axioms vs acc1 acc.length (by omega) q hq with h1 | hd
  · rcases List.mem_append.mp h1 with h0 | hm
    · exact Or.inl h0
    · rw [List.mem_singleton] at hm; rw [hm]; exact Or.inr (by omega)
  · rw [hp0_eq] at hd
    exact Or.inr (by omega)

private theorem algCore_pcEmitTermList_deg_le {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (p f : MvPolynomial (Fin n) R) (axIdx D : Nat)
    (hp_deg : polyDeg p ≤ D) :
    ∀ (μs : List (Fin n →₀ Nat)),
      (∀ μ ∈ μs, μ ∈ p.support) →
      ∀ (acc : List (MvPolynomial (Fin n) R)) (sumIdx : Nat) (baseSum : MvPolynomial (Fin n) R),
      axIdx < acc.length →
      sumIdx < acc.length →
      acc.getD axIdx 0 = f →
      acc.getD sumIdx 0 = baseSum →
      ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitTermList p axIdx μs sumIdx acc.length).1,
        q ∈ acc ∨ polyDeg q ≤ max (polyDeg baseSum) (D + polyDeg f) := by
  intro μs
  induction μs with
  | nil =>
      intro _ _ _ _ _ _ _ _ q hq
      exact Or.inl hq
  | cons μ μs ih =>
      intro hsub acc sumIdx baseSum hax hsum hax_eq hsum_eq q hq
      let vs := algCore_monoVars μ
      have hμ_mem : μ ∈ p.support := hsub μ List.mem_cons_self
      have hvs_len : vs.length ≤ D :=
        le_trans (totalDegree_fin_sup_bound p hμ_mem) hp_deg
      have hmul := algCore_pcEmitScaledMul_spec axioms acc (p.coeff μ) axIdx vs
      have hmul_deg := algCore_pcEmitScaledMul_deg_le axioms acc (p.coeff μ) axIdx vs
      let acc1 := pcLinesAux axioms acc (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs)
      let mulIdx := acc.length + vs.length
      have hmul_val : acc1.getD mulIdx 0 = MvPolynomial.monomial μ (p.coeff μ) * f := by
        rw [hmul.2.2, hax_eq, ← algCore_mono_eq_vars_prod μ, ← smul_mul_assoc,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsum_pres : acc1.getD sumIdx 0 = baseSum := by
        rw [pcLinesAux_getD_lt_local axioms acc _ sumIdx hsum, hsum_eq]
      have hax_pres : acc1.getD axIdx 0 = f := by
        rw [pcLinesAux_getD_lt_local axioms acc _ axIdx hax, hax_eq]
      let nextSum := baseSum + MvPolynomial.monomial μ (p.coeff μ) * f
      let acc2 := acc1 ++ [nextSum]
      have hnextSum_eq : acc1.getD sumIdx 0 + acc1.getD mulIdx 0 = nextSum := by
        rw [hsum_pres, hmul_val]
      have hmono_deg : polyDeg (MvPolynomial.monomial μ (p.coeff μ) * f) ≤ D + polyDeg f := by
        dsimp only [polyDeg]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hm_le : (MvPolynomial.monomial μ (p.coeff μ)).totalDegree ≤ D := by
          refine le_trans (Finset.sup_le fun ν hν => ?_) hvs_len
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
          exact (algCore_monoVars_length μ).symm ▸ le_rfl
        omega
      have hnext_deg : polyDeg nextSum ≤ max (polyDeg baseSum) (D + polyDeg f) := by
        dsimp only [polyDeg, nextSum]
        have hadd := MvPolynomial.totalDegree_add baseSum (MvPolynomial.monomial μ (p.coeff μ) * f)
        dsimp only [polyDeg] at hmono_deg
        omega
      let newSumIdx := mulIdx + 1
      have hacc2_eq : acc2.length = acc.length + vs.length + 1 + 1 := by
        dsimp only [acc2]; rw [List.length_append, List.length_singleton, hmul.1]; omega
      have hax2 : axIdx < acc2.length := by omega
      have hsum2 : newSumIdx < acc2.length := by dsimp only [newSumIdx, mulIdx]; omega
      have hax2_eq : acc2.getD axIdx 0 = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hmul.1]; omega),
          ← List.getD_eq_getElem?_getD, hax_pres]
      have hsum2_eq : acc2.getD newSumIdx 0 = nextSum := by
        have heq : acc1.length = newSumIdx := by
          dsimp only [newSumIdx, mulIdx]; rw [hmul.1]; omega
        rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only [algCore_pcEmitTermList] at hq
      rw [pcLinesAux_append_local, pcLinesAux_append_local] at hq
      have hstep12 :
          pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 mulIdx] = acc2 := by
        simp only [pcLinesAux, pcEvalStep, one_smul, hnextSum_eq, acc2]
      change q ∈ pcLinesAux axioms (pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 mulIdx])
        (algCore_pcEmitTermList p axIdx μs (mulIdx + 1)
          (acc.length + vs.length + 1 + 1)).1 at hq
      rw [hstep12, show (acc.length + vs.length + 1 + 1 : Nat) = acc2.length from hacc2_eq.symm]
        at hq
      rcases ih (fun ν hν => hsub ν (List.mem_cons_of_mem _ hν)) acc2 newSumIdx nextSum
          hax2 hsum2 hax2_eq hsum2_eq q hq with hq2 | hq_ih
      · rcases List.mem_append.mp hq2 with hq1 | hns
        · rcases hmul_deg q hq1 with hq0 | hd
          · exact Or.inl hq0
          · rw [hax_eq] at hd
            exact Or.inr (le_trans hd (le_trans (Nat.add_le_add_right hvs_len _) (le_max_right _ _)))
        · rw [List.mem_singleton] at hns
          rw [hns]
          exact Or.inr hnext_deg
      · exact Or.inr (le_trans hq_ih (max_le hnext_deg (le_max_right _ _)))

private noncomputable def pcEmitSumTerms {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (degBound : Nat)
    (ts : List (MvPolynomial (Fin n) R × PCStep R n × MvPolynomial (Fin n) R))
    (sumIdx accLen : Nat) : List (PCStep R n) × Nat :=
  match ts with
  | [] => ([], sumIdx)
  | (p, s, f) :: rest =>
      if p = 0 ∨ f = 0 then
        pcEmitSumTerms axioms degBound rest sumIdx accLen
      else
        let axIdx := accLen
        let μs := p.support.toList
        let res := algCore_pcEmitTermList p axIdx μs sumIdx (accLen + 1)
        let recRes := pcEmitSumTerms axioms degBound rest res.2 (accLen + 1 + res.1.length)
        (s :: res.1 ++ recRes.1, recRes.2)

private theorem pcEmitSumTerms_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (degBound : Nat) :
    ∀ (ts : List (MvPolynomial (Fin n) R × PCStep R n × MvPolynomial (Fin n) R))
      (acc : List (MvPolynomial (Fin n) R)) (sumIdx : Nat) (cur : MvPolynomial (Fin n) R),
      (∀ t ∈ ts, t.1 = 0 ∨ t.2.2 = 0 ∨ polyDeg t.1 + polyDeg t.2.2 ≤ degBound) →
      (∀ t ∈ ts, ∀ a : List (MvPolynomial (Fin n) R), pcEvalStep axioms a t.2.1 = t.2.2) →
      sumIdx < acc.length →
      acc.getD sumIdx 0 = cur →
      (∀ q ∈ acc, polyDeg q ≤ degBound) →
      let res := pcEmitSumTerms axioms degBound ts sumIdx acc.length
      let out := pcLinesAux axioms acc res.1
      (∀ q ∈ out, polyDeg q ≤ degBound) ∧
      res.2 < out.length ∧
      out.getD res.2 0 = cur + (ts.map fun t => t.1 * t.2.2).sum := by
  intro ts
  induction ts with
  | nil =>
      intro acc sumIdx cur _ _ hsum hcur hacc
      simp only [pcEmitSumTerms, pcLinesAux, List.map_nil, List.sum_nil, add_zero]
      exact ⟨hacc, hsum, hcur⟩
  | cons t rest ih =>
      intro acc sumIdx cur hdeg heval hsum hcur hacc
      rcases t with ⟨p, s, f⟩
      dsimp only [pcEmitSumTerms]
      by_cases hz : p = 0 ∨ f = 0
      · simp only [hz, ↓reduceIte]
        have hih := ih acc sumIdx cur
          (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
          (fun x hx => heval x (List.mem_cons_of_mem _ hx))
          hsum hcur hacc
        have hpf0 : p * f = 0 := by rcases hz with h | h <;> simp [h]
        simpa [List.map_cons, List.sum_cons, hpf0] using hih
      · simp only [hz, ↓reduceIte]
        have hpf_deg : polyDeg p + polyDeg f ≤ degBound := by
          rcases hdeg (p, s, f) List.mem_cons_self with h | h | h
          · exact False.elim (hz (Or.inl h))
          · exact False.elim (hz (Or.inr h))
          · exact h
        let acc1 := acc ++ [f]
        have hax1_eq : acc1.getD acc.length 0 = f := by
          simp only [acc1, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        have hsum1_eq : acc1.getD sumIdx 0 = cur := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsum,
            ← List.getD_eq_getElem?_getD, hcur]
        have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
        have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ degBound := by
          intro q hq
          rcases List.mem_append.mp hq with h0 | h1
          · exact hacc q h0
          · rw [List.mem_singleton] at h1; rw [h1]; omega
        let μs := p.support.toList
        have ht := algCore_pcEmitTermList_spec axioms p f acc.length (polyDeg p) le_rfl
          μs (fun μ hμ => Finset.mem_toList.mp hμ) acc1 sumIdx cur
          (by simp [acc1]) (by simp [acc1]; omega) hax1_eq hsum1_eq
        have ht_deg := algCore_pcEmitTermList_deg_le axioms p f acc.length (polyDeg p) le_rfl
          μs (fun μ hμ => Finset.mem_toList.mp hμ) acc1 sumIdx cur
          (by simp [acc1]) (by simp [acc1]; omega) hax1_eq hsum1_eq
        let res := algCore_pcEmitTermList p acc.length μs sumIdx (acc.length + 1)
        let acc2 := pcLinesAux axioms acc1 res.1
        have hacc2_len : acc.length + 1 + res.1.length = acc2.length := by
          dsimp only [acc2, res]
          rw [← hacc1_len]
          have hlen_eq : ∀ (a : List (MvPolynomial (Fin n) R)) (st : List (PCStep R n)),
              (pcLinesAux axioms a st).length = a.length + st.length := by
            intro a st
            induction st generalizing a with
            | nil => simp [pcLinesAux]
            | cons _ _ ihs => simp [pcLinesAux, ihs]; omega
          exact (hlen_eq acc1 _).symm
        have hcur_deg : polyDeg cur ≤ degBound := by
          rw [← hcur, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsum, Option.getD_some]
          exact hacc _ (List.getElem_mem hsum)
        have hacc2_deg : ∀ q ∈ acc2, polyDeg q ≤ degBound := by
          intro q hq
          change q ∈ pcLinesAux axioms acc1
            (algCore_pcEmitTermList p acc.length μs sumIdx (acc.length + 1)).1 at hq
          rw [← hacc1_len] at hq
          rcases ht_deg q hq with hq1 | hqd
          · exact hacc1_deg q hq1
          · exact le_trans hqd (max_le hcur_deg hpf_deg)
        have hsum_p : (μs.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum = p * f := by
          have h1 : ∀ (l : List (Fin n →₀ Nat)),
              (l.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum =
              (l.map fun μ => MvPolynomial.monomial μ (p.coeff μ)).sum * f := by
            intro l; induction l with | nil => simp | cons a xs ihl => simp [ihl, add_mul]
          have h2 : (μs.map fun μ => MvPolynomial.monomial μ (p.coeff μ)).sum = p := by
            have hnd : μs.Nodup := Finset.nodup_toList _
            have hf : ∀ l : List (Fin n →₀ Nat), l.Nodup →
                (l.map fun μ => MvPolynomial.monomial μ (p.coeff μ)).sum =
                  ∑ μ ∈ l.toFinset, MvPolynomial.monomial μ (p.coeff μ) := by
              intro l hl
              induction l with
              | nil => simp
              | cons a xs ihl =>
                  obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hl
                  rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                    Finset.sum_insert (by simpa using ha), ihl hxs]
            rw [hf μs hnd]
            have hto : μs.toFinset = p.support := by ext m; simp [μs]
            rw [hto]; exact (MvPolynomial.as_sum p).symm
          rw [h1, h2]
        have hacc2_val : acc2.getD res.2 0 = cur + p * f := by
          have htmp := ht.2.2.2
          rw [hacc1_len] at htmp
          change (pcLinesAux axioms acc1 res.1).getD res.2 0 = _ at htmp
          rw [htmp, hsum_p]
        have hres2_lt : res.2 < acc2.length := by
          have htmp := ht.2.2.1
          rw [hacc1_len] at htmp
          exact htmp
        have hih := ih acc2 res.2 (cur + p * f)
          (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
          (fun x hx => heval x (List.mem_cons_of_mem _ hx))
          hres2_lt hacc2_val hacc2_deg
        have hs1 : pcLinesAux axioms acc [s] = acc1 := by
          simp only [pcLinesAux, heval (p, s, f) List.mem_cons_self, acc1]
        have hstep : pcLinesAux axioms acc (s :: res.1 ++ (pcEmitSumTerms axioms degBound rest res.2
            (acc.length + 1 + res.1.length)).1) =
            pcLinesAux axioms acc2 (pcEmitSumTerms axioms degBound rest res.2 acc2.length).1 := by
          rw [List.cons_append, ← List.singleton_append, pcLinesAux_append_local, hs1,
            pcLinesAux_append_local]
          change pcLinesAux axioms acc2 (pcEmitSumTerms axioms degBound rest res.2
            (acc.length + 1 + res.1.length)).1 = _
          rw [hacc2_len]
        have hrec_eq : (pcEmitSumTerms axioms degBound rest res.2 (acc.length + 1 + res.1.length)).2 =
            (pcEmitSumTerms axioms degBound rest res.2 acc2.length).2 := by
          rw [hacc2_len]
        refine ⟨fun q hq => hih.1 q (hstep ▸ hq), hrec_eq ▸ hstep ▸ hih.2.1, ?_⟩
        rw [hrec_eq, hstep, hih.2.2]
        simp only [List.map_cons, List.sum_cons, add_assoc]

private theorem algNS_ax_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms)
    (j : Fin axioms.length)
    (hp : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) ≠ 0)
    (hax : axioms[j.val] ≠ 0) :
    (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) * axioms[j.val]).totalDegree ≤ π.deg := by
  have hle : (if (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
      then 0 else polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) +
        polyDeg axioms[j.val]) ≤ π.deg := by
    have hsup := Finset.le_sup (f := fun k : Fin axioms.length =>
      have p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
      if p = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p + polyDeg axioms[k.val])
      (Finset.mem_univ j)
    exact le_trans hsup (le_max_left _ _)
  rw [ite_eq_right_iff.mpr (fun h => by rcases h with h1 | h2 <;> contradiction)] at hle
  exact le_trans (MvPolynomial.totalDegree_mul _ _) hle

private theorem algNS_bool_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) (i : Fin n)
    (hp : π.boolPolys i ≠ 0) :
    (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).totalDegree ≤ π.deg := by
  have hle : (if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2) ≤ π.deg := by
    have hsup := Finset.le_sup (f := fun k : Fin n =>
      if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i)
    exact le_trans hsup (le_max_right _ _)
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hp h))] at hle
  have hb : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 2 := by
    refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_pow _ 2) (by
        have := totalDegree_X_le_local (R := R) i; omega)
    · exact le_trans (totalDegree_X_le_local (R := R) i) (by decide)
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by dsimp only [polyDeg] at hle; omega)

/-- Degree-preserving compilation from any explicit Nullstellensatz refutation `AlgNSRefutation`
into a `PCProof` of degree at most `π.deg` over any commutative ring `R`. -/
noncomputable def algNS_to_pcProof_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    { π_pc : PCProof R axioms // π_pc.deg ≤ π.deg } := by
  let axTerms : List (MvPolynomial (Fin n) R × PCStep R n × MvPolynomial (Fin n) R) :=
    (List.finRange axioms.length).map fun j =>
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt), .axiomStep j.val, axioms[j.val])
  let boolTerms : List (MvPolynomial (Fin n) R × PCStep R n × MvPolynomial (Fin n) R) :=
    (List.finRange n).map fun i =>
      (π.boolPolys i, .boolStep i, MvPolynomial.X i ^ 2 - MvPolynomial.X i)
  let allTerms := axTerms ++ boolTerms
  let initSteps : List (PCStep R n) := [.lincomb 0 0 0 0]
  have hdeg : ∀ t ∈ allTerms, t.1 = 0 ∨ t.2.2 = 0 ∨ polyDeg t.1 + polyDeg t.2.2 ≤ π.deg := by
    intro t ht
    rcases List.mem_append.mp ht with ha | hb
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      dsimp only
      by_cases h0 : (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
      · rcases h0 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · right; right
        have hsup : (if (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
            then 0 else polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) +
              polyDeg axioms[j.val]) ≤ π.deg :=
          le_trans (Finset.le_sup (f := fun k : Fin axioms.length =>
            let pk := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
            if pk = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg pk + polyDeg axioms[k.val])
            (Finset.mem_univ j)) (le_max_left _ _)
        simpa only [h0, ↓reduceIte] using hsup
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      dsimp only
      by_cases h0 : π.boolPolys i = 0
      · exact Or.inl h0
      · right; right
        have hsup : (if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2) ≤ π.deg :=
          le_trans (Finset.le_sup (f := fun k : Fin n =>
            if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2)
            (Finset.mem_univ i)) (le_max_right _ _)
        simp only [h0, ↓reduceIte] at hsup
        have hbx : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
          dsimp only [polyDeg]
          refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_pow _ 2) (by
              have := totalDegree_X_le_local (R := R) i; omega)
          · exact le_trans (totalDegree_X_le_local (R := R) i) (by decide)
        omega
  have heval : ∀ t ∈ allTerms, ∀ a : List (MvPolynomial (Fin n) R),
      pcEvalStep axioms a t.2.1 = t.2.2 := by
    intro t ht a
    rcases List.mem_append.mp ht with ha | hb
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      dsimp only [pcEvalStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rfl
  let acc0 : List (MvPolynomial (Fin n) R) := [0]
  have hacc0_eq : pcLinesAux axioms [] initSteps = acc0 := by
    simp [initSteps, pcLinesAux, pcEvalStep, acc0]
  let res := pcEmitSumTerms axioms π.deg allTerms 0 1
  have hacc0_len : acc0.length = 1 := rfl
  have hspec := pcEmitSumTerms_spec axioms π.deg allTerms acc0 0 0 hdeg heval
    (by simp [acc0]) rfl (fun q hq => by rw [List.mem_singleton.mp hq]; simp [polyDeg])
  have hsum_all : (allTerms.map fun t => t.1 * t.2.2).sum = 1 := by
    dsimp only [allTerms, axTerms, boolTerms]
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, list_sum_finRange]
    exact π.sum_eq_one
  let stepsFinal := initSteps ++ res.1 ++ [.lincomb 1 res.2 0 0]
  have hval_res : (pcLinesAux axioms acc0 res.1).getD res.2 0 = 1 := by
    have h := hspec.2.2
    rw [hacc0_len] at h
    change (pcLinesAux axioms acc0 res.1).getD res.2 0 = _ at h
    rw [h, hsum_all, zero_add]
  have hlines_eq : pcLines axioms stepsFinal =
      pcLinesAux axioms acc0 res.1 ++ [1] := by
    dsimp only [pcLines, stepsFinal]
    rw [pcLinesAux_append_local, pcLinesAux_append_local, hacc0_eq]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, hval_res]
  have hlast : (pcLines axioms stepsFinal).getLast? = some 1 := by
    rw [hlines_eq, List.getLast?_concat]
  refine ⟨⟨stepsFinal, hlast⟩, ?_⟩
  dsimp only [PCProof.deg]
  rw [foldl_max_le_iff]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  rw [hlines_eq, List.mem_append] at hq
  rcases hq with hq1 | hq2
  · exact hspec.1 q hq1
  · rw [List.mem_singleton] at hq2
    rw [hq2]
    simp [polyDeg]

end Helpers

/-! ## Section 1: Graph Isomorphism Polynomial System & `k`-WL = `mon-PC_k` (`BG '15` Theorem 1) -/

section KWLMonPC

/-- Decode a variable `x : Fin (n * n)` back to its vertex pair `(u, v) : Fin n × Fin n`. -/
def pairOfVar (n : Nat) (x : Fin (n * n)) : Fin n × Fin n :=
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (Nat.not_lt_zero _ x.isLt)
    · exact hn
  (isoBlock n hn x, isoCol n hn x)

/-- Left-inverse property of `pairOfVar` after `isoVar`. -/
@[simp] theorem pairOfVar_isoVar {n : Nat} (u v : Fin n) :
    pairOfVar n (isoVar n u v) = (u, v) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  dsimp only [pairOfVar]
  rw [isoBlock_isoVar hn u v, isoCol_isoVar hn u v]

/-- Right-inverse property of `isoVar` after `pairOfVar`. -/
@[simp] theorem isoVar_pairOfVar {n : Nat} (x : Fin (n * n)) :
    isoVar n (pairOfVar n x).1 (pairOfVar n x).2 = x := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (Nat.not_lt_zero _ x.isLt)
    · exact hn
  dsimp only [pairOfVar]
  exact isoVar_block_col hn x

/-- Row-sum equations `(∑ v, X_{u, v}) - 1 = 0` for `u : Fin n`. -/
noncomputable def isoRowExPolys (R : Type) [CommRing R] (n : Nat) :
    List (MvPolynomial (Fin (n * n)) R) :=
  (List.finRange n).map fun u => (∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1

/-- Column-sum equations `(∑ u, X_{u, v}) - 1 = 0` for `v : Fin n`. -/
noncomputable def isoColExPolys (R : Type) [CommRing R] (n : Nat) :
    List (MvPolynomial (Fin (n * n)) R) :=
  (List.finRange n).map fun v => (∑ u : Fin n, MvPolynomial.X (isoVar n u v)) - 1

/-- Row-uniqueness equations `X_{u, v₁} * X_{u, v₂} = 0` (`v₁ ≠ v₂`). -/
noncomputable def isoRowUniqPolys (R : Type) [CommRing R] (n : Nat) :
    List (MvPolynomial (Fin (n * n)) R) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v₁ =>
      ((List.finRange n).filter (fun v₂ => decide (v₁ ≠ v₂))).map fun v₂ =>
        MvPolynomial.X (isoVar n u v₁) * MvPolynomial.X (isoVar n u v₂)

/-- Column-uniqueness equations `X_{u₁, v} * X_{u₂, v} = 0` (`u₁ ≠ u₂`). -/
noncomputable def isoColUniqPolys (R : Type) [CommRing R] (n : Nat) :
    List (MvPolynomial (Fin (n * n)) R) :=
  (List.finRange n).flatMap fun u₁ =>
    ((List.finRange n).filter (fun u₂ => decide (u₁ ≠ u₂))).flatMap fun u₂ =>
      (List.finRange n).map fun v =>
        MvPolynomial.X (isoVar n u₁ v) * MvPolynomial.X (isoVar n u₂ v)

/-- Adjacency-conflict equations `X_{u₁, v₁} * X_{u₂, v₂} = 0` (`G.adj u₁ u₂ ≠ H.adj v₁ v₂`). -/
noncomputable def isoAdjPolys (R : Type) [CommRing R] {n : Nat} (G H : SimpleGraphSpec n) :
    List (MvPolynomial (Fin (n * n)) R) :=
  (List.finRange n).flatMap fun u₁ =>
    (List.finRange n).flatMap fun u₂ =>
      (List.finRange n).flatMap fun v₁ =>
        ((List.finRange n).filter (fun v₂ => decide (G.adj u₁ u₂ ≠ H.adj v₁ v₂))).map fun v₂ =>
          MvPolynomial.X (isoVar n u₁ v₁) * MvPolynomial.X (isoVar n u₂ v₂)

/-- Complete Graph Isomorphism polynomial axiom system `graphIsoPolySys R G H` over commutative ring `R`. -/
noncomputable def graphIsoPolySys (R : Type) [CommRing R] {n : Nat} (G H : SimpleGraphSpec n) :
    List (MvPolynomial (Fin (n * n)) R) :=
  isoRowExPolys R n ++ isoColExPolys R n ++ isoRowUniqPolys R n ++
    isoColUniqPolys R n ++ isoAdjPolys R G H

private theorem graphIsoPolySys_sat_eval {R : Type} [CommRing R] {n : Nat}
    {G H : SimpleGraphSpec n} (e : GraphIso G H) :
    let x : Fin (n * n) → R := fun i =>
      if e.bij.toFun (pairOfVar n i).1 = (pairOfVar n i).2 then 1 else 0
    (∀ i : Fin (n * n), x i ^ 2 - x i = 0) ∧
    (∀ f ∈ graphIsoPolySys R G H, MvPolynomial.eval x f = 0) := by
  let x : Fin (n * n) → R := fun i =>
    if e.bij.toFun (pairOfVar n i).1 = (pairOfVar n i).2 then 1 else 0
  have hx_uv : ∀ u v : Fin n, x (isoVar n u v) = if e.bij.toFun u = v then 1 else 0 := by
    intro u v; dsimp only [x]; rw [pairOfVar_isoVar]
  refine ⟨fun i => by dsimp only [x]; split_ifs <;> ring, fun f hf => ?_⟩
  dsimp only [graphIsoPolySys] at hf
  rcases List.mem_append.mp hf with h1234 | h5
  · rcases List.mem_append.mp h1234 with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
          simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, hx_uv]
          rw [Finset.sum_eq_single (e.bij.toFun u)]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
          simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, hx_uv]
          rw [Finset.sum_eq_single (e.bij.invFun v)]
          · simp [e.bij.right_inv v]
          · intro u _ hne
            have hnv : e.bij.toFun u ≠ v := fun he =>
              hne (by rw [← he, e.bij.left_inv u])
            simp [hnv]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h3
        obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm2
        have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
        simp only [map_mul, MvPolynomial.eval_X, hx_uv]
        by_cases h1 : e.bij.toFun u = v₁
        · have h2 : e.bij.toFun u ≠ v₂ := fun he => hne (h1.symm.trans he)
          simp [h1, hne]
        · simp [h1]
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
      obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
      have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
      simp only [map_mul, MvPolynomial.eval_X, hx_uv]
      by_cases h1 : e.bij.toFun u₁ = v
      · have h2 : e.bij.toFun u₂ ≠ v := fun he =>
          hne (e.bij.injective (h1.trans he.symm))
        simp [h1, h2]
      · simp [h1]
  · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h5
    obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm3
    have hne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
    simp only [map_mul, MvPolynomial.eval_X, hx_uv]
    by_cases h1 : e.bij.toFun u₁ = v₁
    · have h2 : e.bij.toFun u₂ ≠ v₂ := fun he =>
        hne (by rw [← h1, ← he]; exact e.map_adj u₁ u₂)
      simp [h1, h2]
    · simp [h1]

/-- A graph isomorphism `e : GraphIso G H` yields a `{0, 1}` common root of `graphIsoPolySys R G H`
over any commutative ring `R`. -/
theorem graphIsoPolySys_sat_of_iso {R : Type} [CommRing R] {n : Nat} {G H : SimpleGraphSpec n}
    (e : GraphIso G H) :
    ∃ x : Fin (n * n) → R,
      (∀ i : Fin (n * n), x i ^ 2 - x i = 0) ∧
      (∀ f ∈ graphIsoPolySys R G H, MvPolynomial.eval x f = 0) :=
  ⟨_, graphIsoPolySys_sat_eval e⟩

/-- Any `PCProof` of `graphIsoPolySys R G H` over a nontrivial commutative ring `R` proves `G ≇ H`. -/
theorem graphIsoPolySys_unsat_of_pc {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {G H : SimpleGraphSpec n} (π : PCProof R (graphIsoPolySys R G H)) :
    IsEmpty (GraphIso G H) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hbool, hax⟩ := graphIsoPolySys_sat_of_iso e (R := R)
  exact pc_sound π x hax hbool

/-- Any `AlgNSRefutation` of `graphIsoPolySys R G H` over a nontrivial commutative ring `R` proves `G ≇ H`. -/
theorem graphIsoPolySys_unsat_of_algNS {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {G H : SimpleGraphSpec n} (π : AlgNSRefutation R (graphIsoPolySys R G H)) :
    IsEmpty (GraphIso G H) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hbool, hax⟩ := graphIsoPolySys_sat_of_iso e (R := R)
  exact algNS_sound π x hax hbool

/-- Over any field `F`, `graphIsoPolySys F G H` has a common `{0, 1}` root iff `G ≃ H`. -/
theorem graphIsoPolySys_sat_iff_iso {F : Type} [Field F] {n : Nat} (G H : SimpleGraphSpec n) :
    (∃ x : Fin (n * n) → F,
      (∀ i : Fin (n * n), x i ^ 2 - x i = 0) ∧
      (∀ f ∈ graphIsoPolySys F G H, MvPolynomial.eval x f = 0)) ↔
    Nonempty (GraphIso G H) := by
  constructor
  · rintro ⟨x, hbool, hax⟩
    have hx01 : ∀ i, x i = 0 ∨ x i = 1 := fun i => by
      have h := hbool i
      have hfac : x i * (x i - 1) = 0 := by rw [mul_sub, mul_one, ← sq]; exact h
      rcases mul_eq_zero.mp hfac with hz | h1
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp h1)
    have hrow : ∀ u : Fin n, ∃ v : Fin n, x (isoVar n u v) = 1 := by
      intro u
      by_contra hnone
      simp only [not_exists] at hnone
      have hzero : ∀ v : Fin n, x (isoVar n u v) = 0 := fun v =>
        (hx01 (isoVar n u v)).resolve_right (hnone v)
      have hmem : (∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1 ∈ graphIsoPolySys F G H := by
        dsimp only [graphIsoPolySys, isoRowExPolys]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))))
      have hev := hax _ hmem
      simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, hzero, Finset.sum_const_zero,
        zero_sub, neg_eq_zero] at hev
      exact one_ne_zero hev
    let f : Fin n → Fin n := fun u => Classical.choose (hrow u)
    have hf : ∀ u : Fin n, x (isoVar n u (f u)) = 1 := fun u => Classical.choose_spec (hrow u)
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne
      have hmem : MvPolynomial.X (isoVar n u₁ (f u₁)) * MvPolynomial.X (isoVar n u₂ (f u₁)) ∈
          graphIsoPolySys F G H := by
        dsimp only [graphIsoPolySys, isoColUniqPolys]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩
        refine List.mem_flatMap.mpr ⟨u₂, List.mem_filter.mpr
          ⟨List.mem_finRange u₂, decide_eq_true hne⟩, ?_⟩
        exact List.mem_map.mpr ⟨f u₁, List.mem_finRange _, rfl⟩
      have hev := hax _ hmem
      simp only [map_mul, MvPolynomial.eval_X] at hev
      rw [hf u₁, heq, hf u₂, mul_one] at hev
      exact one_ne_zero hev
    refine ⟨⟨finBijOfInjective f hf_inj, fun u₁ u₂ => ?_⟩⟩
    by_contra hne
    have hmem : MvPolynomial.X (isoVar n u₁ (f u₁)) * MvPolynomial.X (isoVar n u₂ (f u₂)) ∈
        graphIsoPolySys F G H := by
      dsimp only [graphIsoPolySys, isoAdjPolys]
      refine List.mem_append_right _ ?_
      refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩
      refine List.mem_flatMap.mpr ⟨u₂, List.mem_finRange u₂, ?_⟩
      refine List.mem_flatMap.mpr ⟨f u₁, List.mem_finRange _, ?_⟩
      exact List.mem_map.mpr ⟨f u₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne⟩, rfl⟩
    have hev := hax _ hmem
    simp only [map_mul, MvPolynomial.eval_X, hf u₁, hf u₂, mul_one] at hev
    exact one_ne_zero hev
  · rintro ⟨e⟩
    exact graphIsoPolySys_sat_of_iso e

/-- Product monomial `∏ p ∈ I, X_{p.1, p.2}` for a set of vertex pairs `I`. -/
noncomputable def isoSetPoly {R : Type} [CommRing R] {n : Nat}
    (I : Finset (Fin n × Fin n)) : MvPolynomial (Fin (n * n)) R :=
  ∏ p ∈ I, MvPolynomial.X (isoVar n p.1 p.2)

private theorem isoVar_inj {n : Nat} {p₁ p₂ : Fin n × Fin n}
    (h : isoVar n p₁.1 p₁.2 = isoVar n p₂.1 p₂.2) : p₁ = p₂ := by
  have hp := congrArg (pairOfVar n) h
  rw [pairOfVar_isoVar, pairOfVar_isoVar] at hp
  exact hp

private theorem isoSetPoly_insert {R : Type} [CommRing R] {n : Nat}
    (I : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    ∃ (b : MvPolynomial (Fin (n * n)) R),
      b * (MvPolynomial.X (isoVar n p.1 p.2) ^ 2 - MvPolynomial.X (isoVar n p.1 p.2)) +
        isoSetPoly (insert p I) = isoSetPoly I * MvPolynomial.X (isoVar n p.1 p.2) ∧
      (b * (MvPolynomial.X (isoVar n p.1 p.2) ^ 2 - MvPolynomial.X (isoVar n p.1 p.2))).totalDegree ≤
        I.card + 1 := by
  by_cases hp : p ∈ I
  · have hins : insert p I = I := Finset.insert_eq_of_mem hp
    let b : MvPolynomial (Fin (n * n)) R := isoSetPoly (I.erase p)
    refine ⟨b, ?_, ?_⟩
    · have hprod : isoSetPoly (R := R) I = b * MvPolynomial.X (isoVar n p.1 p.2) := by
        dsimp only [isoSetPoly, b]
        rw [← Finset.prod_erase_mul I _ hp]
      rw [hins, hprod]
      ring
    · have hbd1 : b.totalDegree ≤ (I.erase p).card := by
        dsimp only [b, isoSetPoly]
        exact le_trans (MvPolynomial.totalDegree_finsetProd _ _) (by
          calc (∑ q ∈ I.erase p, (MvPolynomial.X (isoVar n q.1 q.2) :
                MvPolynomial (Fin (n * n)) R).totalDegree)
              ≤ ∑ _q ∈ I.erase p, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le_local _
            _ = (I.erase p).card := by simp)
      have hc : (I.erase p).card + 1 = I.card := Finset.card_erase_add_one hp
      have hbx : (MvPolynomial.X (isoVar n p.1 p.2) ^ 2 - MvPolynomial.X (isoVar n p.1 p.2) :
          MvPolynomial (Fin (n * n)) R).totalDegree ≤ 2 := by
        refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_pow _ 2) (by
            have := totalDegree_X_le_local (R := R) (isoVar n p.1 p.2); omega)
        · exact le_trans (totalDegree_X_le_local (R := R) (isoVar n p.1 p.2)) (by decide)
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  · refine ⟨0, ?_, by simp⟩
    dsimp only [isoSetPoly]
    rw [Finset.prod_insert hp]
    ring

private theorem isoSetPoly_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (I : Finset (Fin n × Fin n)) :
    (isoSetPoly (R := R) I).totalDegree ≤ I.card := by
  dsimp only [isoSetPoly]
  exact le_trans (MvPolynomial.totalDegree_finsetProd _ _) (by
    calc (∑ p ∈ I, (MvPolynomial.X (isoVar n p.1 p.2) : MvPolynomial (Fin (n * n)) R).totalDegree)
        ≤ ∑ _p ∈ I, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le_local _
      _ = I.card := by simp)

private def pairSetOfExp {n : Nat} (m : Fin (n * n) →₀ Nat) : Finset (Fin n × Fin n) :=
  m.support.image (pairOfVar n)

private theorem pairSetOfExp_card_le {n : Nat} (m : Fin (n * n) →₀ Nat) :
    (pairSetOfExp m).card ≤ m.sum (fun _ e => e) := by
  dsimp only [pairSetOfExp]
  calc (m.support.image (pairOfVar n)).card ≤ m.support.card := Finset.card_image_le
    _ = ∑ _v ∈ m.support, 1 := by simp
    _ ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum fun v hv =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    _ = m.sum (fun _ e => e) := rfl

private theorem pairSetOfExp_add {n : Nat} (m₁ m₂ : Fin (n * n) →₀ Nat) :
    pairSetOfExp (m₁ + m₂) = pairSetOfExp m₁ ∪ pairSetOfExp m₂ := by
  ext p
  simp only [pairSetOfExp, Finset.mem_image, Finsupp.mem_support_iff, Finset.mem_union]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h1 : m₁ x = 0
    · right; refine ⟨x, ?_, rfl⟩; intro h2; apply hx; simp [h1, h2]
    · left; exact ⟨x, h1, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact ⟨x, fun h => by
      have hm := Finsupp.add_apply m₁ m₂ x
      omega, rfl⟩

private theorem isoSetPoly_eq_monomial {R : Type} [CommRing R] {n : Nat}
    (I : Finset (Fin n × Fin n)) :
    isoSetPoly (R := R) I =
      MvPolynomial.monomial (∑ p ∈ I, Finsupp.single (isoVar n p.1 p.2) 1) (1 : R) := by
  dsimp only [isoSetPoly]
  induction I using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      have hX : (MvPolynomial.X (isoVar n a.1 a.2) : MvPolynomial (Fin (n * n)) R) =
          MvPolynomial.monomial (Finsupp.single (isoVar n a.1 a.2) 1) 1 := by
        rw [← pow_one (MvPolynomial.X _), MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one]

private noncomputable def graphIsoAx {n : Nat} (G H : SimpleGraphSpec n)
    (j : Fin (graphIsoPolySys ℚ G H).length) : MvPolynomial (Fin (n * n)) ℚ :=
  let sys := graphIsoPolySys ℚ G H
  sys[j.val]

/-- Monotone degree-`k` Polynomial Calculus derivation of `∏_{p ∈ I} X_p = 0` (`mon-PC_k`)
from `graphIsoPolySys ℚ G H`, combining degree-`≤ k` `PC` ideal reasoning with `{0, 1}`
nonnegative monomial-cone elimination. -/
inductive MonPCDeriv {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :
    Finset (Fin n × Fin n) → Prop where
  | conflict {I : Finset (Fin n × Fin n)} (hdeg : I.card ≤ k)
      (hne : ¬ IsFinsetPartialIso G H I) : MonPCDeriv G H k I
  | weaken {I J : Finset (Fin n × Fin n)} (hsub : I ⊆ J) (hdeg : J.card ≤ k) :
      MonPCDeriv G H k I → MonPCDeriv G H k J
  | posElim {F Z : Finset (Finset (Fin n × Fin n))} (I₀ : Finset (Fin n × Fin n))
      (c : Finset (Fin n × Fin n) → ℚ) (hI₀ : I₀ ∈ F)
      (hF : ∀ J ∈ F, J.card ≤ k ∧ 0 ≤ c J) (hc₀ : 0 < c I₀)
      (hZdeg : ∀ K ∈ Z, K.card ≤ k)
      (hZder : ∀ K ∈ Z, MonPCDeriv G H k K)
      (hcomb : ∃ (q : Fin (graphIsoPolySys ℚ G H).length → MvPolynomial (Fin (n * n)) ℚ)
        (b : Fin (n * n) → MvPolynomial (Fin (n * n)) ℚ)
        (r : Finset (Fin n × Fin n) → MvPolynomial (Fin (n * n)) ℚ),
        (∀ j, (q j * graphIsoAx G H j).totalDegree ≤ k) ∧
        (∀ i, (b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).totalDegree ≤ k) ∧
        (∀ K ∈ Z, (r K * isoSetPoly K).totalDegree ≤ k) ∧
        ∑ J ∈ F, c J • isoSetPoly J =
          (∑ j, q j * graphIsoAx G H j) +
          (∑ i, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) +
          ∑ K ∈ Z, r K * isoSetPoly K) :
      MonPCDeriv G H k I₀

/-- Monotone Polynomial Calculus (`mon-PC`) refutation of `ISO(G, H)` at degree bound `deg`. -/
structure MonPCProof {n : Nat} (G H : SimpleGraphSpec n) : Type where
  deg : Nat
  refutes : MonPCDeriv G H deg ∅

/-- Unconditional soundness of `MonPCProof`: any monotone `PC` refutation of `ISO(G, H)` implies
`IsEmpty (GraphIso G H)`. -/
theorem monPC_sound {n : Nat} {G H : SimpleGraphSpec n} (π : MonPCProof G H) :
    IsEmpty (GraphIso G H) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hbool, hax⟩ := graphIsoPolySys_sat_of_iso e (R := ℚ)
  have hx01 : ∀ i : Fin (n * n), x i = 0 ∨ x i = 1 := fun i => by
    have h := hbool i
    have hf : x i * (x i - 1) = 0 := by rw [mul_sub, mul_one, ← sq]; exact h
    rcases mul_eq_zero.mp hf with hz | h1
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp h1)
  have hnonneg : ∀ I : Finset (Fin n × Fin n), 0 ≤ MvPolynomial.eval x (isoSetPoly I) := by
    intro I
    dsimp only [isoSetPoly]
    rw [map_prod]
    refine Finset.prod_nonneg fun p _ => ?_
    rw [MvPolynomial.eval_X]
    rcases hx01 (isoVar n p.1 p.2) with h | h
    · rw [h]
    · rw [h]; norm_num
  have hvanish : ∀ I : Finset (Fin n × Fin n), MonPCDeriv G H π.deg I →
      MvPolynomial.eval x (isoSetPoly I) = 0 := by
    intro I hI
    induction hI with
    | @conflict I _ hnot =>
        by_contra hnz
        have hpos : ∀ p ∈ I, x (isoVar n p.1 p.2) = 1 := fun p hp => by
          rcases hx01 (isoVar n p.1 p.2) with h0 | h1
          · exfalso; apply hnz
            dsimp only [isoSetPoly]
            rw [map_prod]
            exact Finset.prod_eq_zero hp (by rw [MvPolynomial.eval_X, h0])
          · exact h1
        apply hnot
        intro p₁ hp₁ p₂ hp₂
        have h1 := hpos p₁ hp₁
        have h2 := hpos p₂ hp₂
        have hc1 : ∀ v₁ v₂, v₁ ≠ v₂ → x (isoVar n p₁.1 v₁) * x (isoVar n p₁.1 v₂) = 0 :=
          fun v₁ v₂ hv => by
            have hmem : MvPolynomial.X (isoVar n p₁.1 v₁) * MvPolynomial.X (isoVar n p₁.1 v₂) ∈
                graphIsoPolySys ℚ G H := by
              dsimp only [graphIsoPolySys, isoRowUniqPolys]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p₁.1, List.mem_finRange _, List.mem_flatMap.mpr
                  ⟨v₁, List.mem_finRange _, List.mem_map.mpr ⟨v₂, List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hv⟩, rfl⟩⟩⟩)))
            simpa only [map_mul, MvPolynomial.eval_X] using hax _ hmem
        have hc2 : ∀ u₁ u₂ v, u₁ ≠ u₂ → x (isoVar n u₁ v) * x (isoVar n u₂ v) = 0 :=
          fun u₁ u₂ v hu => by
            have hmem : MvPolynomial.X (isoVar n u₁ v) * MvPolynomial.X (isoVar n u₂ v) ∈
                graphIsoPolySys ℚ G H := by
              dsimp only [graphIsoPolySys, isoColUniqPolys]
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨u₁, List.mem_finRange _, List.mem_flatMap.mpr
                  ⟨u₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hu⟩,
                    List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩⟩⟩))
            simpa only [map_mul, MvPolynomial.eval_X] using hax _ hmem
        refine ⟨⟨fun hu => ?_, fun hv => ?_⟩, ?_⟩
        · by_contra hnv
          have h := hc1 p₁.2 p₂.2 hnv
          have h2' : x (isoVar n p₁.1 p₂.2) = 1 := hu ▸ h2
          rw [h1, h2', mul_one] at h
          exact one_ne_zero h
        · by_contra hnu
          have h := hc2 p₁.1 p₂.1 p₁.2 hnu
          have h2' : x (isoVar n p₂.1 p₁.2) = 1 := hv ▸ h2
          rw [h1, h2', mul_one] at h
          exact one_ne_zero h
        · by_contra hna
          have hmem : MvPolynomial.X (isoVar n p₁.1 p₁.2) * MvPolynomial.X (isoVar n p₂.1 p₂.2) ∈
              graphIsoPolySys ℚ G H := by
            dsimp only [graphIsoPolySys, isoAdjPolys]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p₁.1, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨p₂.1, List.mem_finRange _, List.mem_flatMap.mpr
                ⟨p₁.2, List.mem_finRange _, List.mem_map.mpr ⟨p₂.2, List.mem_filter.mpr
                  ⟨List.mem_finRange _, decide_eq_true hna⟩, rfl⟩⟩⟩⟩)
          have h := hax _ hmem
          simp only [map_mul, MvPolynomial.eval_X, h1, h2, mul_one] at h
          exact one_ne_zero h
    | @weaken I J hsub _ _ ih =>
        dsimp only [isoSetPoly]
        rw [← Finset.prod_sdiff hsub, map_mul]
        have hI0 : MvPolynomial.eval x (∏ p ∈ I, MvPolynomial.X (isoVar n p.1 p.2)) = 0 := by
          simpa [isoSetPoly] using ih
        rw [hI0, mul_zero]
    | @posElim F Z I₀ c hI₀ hF hc₀ _ _ hcomb ihZ =>
        obtain ⟨q, b, r, _, _, _, heq⟩ := hcomb
        have hev := congrArg (MvPolynomial.eval x) heq
        simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add,
          MvPolynomial.eval_C, map_sub, map_pow, MvPolynomial.eval_X] at hev
        have h1 : (∑ j : Fin (graphIsoPolySys ℚ G H).length,
            MvPolynomial.eval x (q j) * MvPolynomial.eval x (graphIsoAx G H j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            dsimp only [graphIsoAx]
            rw [hax _ (List.getElem_mem j.isLt), mul_zero]
        have h2 : (∑ i : Fin (n * n), MvPolynomial.eval x (b i) * (x i ^ 2 - x i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hbool i, mul_zero]
        have h3 : (∑ K ∈ Z, MvPolynomial.eval x (r K) * MvPolynomial.eval x (isoSetPoly K)) = 0 :=
          Finset.sum_eq_zero fun K hK => by rw [ihZ K hK, mul_zero]
        rw [h1, h2, h3, add_zero, add_zero] at hev
        have hsum_nn : ∀ J ∈ F, 0 ≤ c J * MvPolynomial.eval x (isoSetPoly J) := fun J hJ =>
          mul_nonneg (hF J hJ).2 (hnonneg J)
        have hterm0 := Finset.sum_eq_zero_iff_of_nonneg hsum_nn |>.mp hev I₀ hI₀
        rcases mul_eq_zero.mp hterm0 with hc0 | hv0
        · exact absurd hc0 (ne_of_gt hc₀)
        · exact hv0
  have h1 := hvanish ∅ π.refutes
  simp [isoSetPoly] at h1

private noncomputable def evalSAOnPoly {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (p : MvPolynomial (Fin (n * n)) ℚ) : ℚ :=
  ∑ m ∈ p.support, p.coeff m * S.y (pairSetOfExp m)

private theorem evalSAOnPoly_eq_sum {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (p : MvPolynomial (Fin (n * n)) ℚ) (T : Finset (Fin (n * n) →₀ Nat))
    (hT : p.support ⊆ T) :
    evalSAOnPoly S p = ∑ m ∈ T, p.coeff m * S.y (pairSetOfExp m) := by
  dsimp only [evalSAOnPoly]
  exact Finset.sum_subset hT (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])

private theorem evalSAOnPoly_add {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (p q : MvPolynomial (Fin (n * n)) ℚ) :
    evalSAOnPoly S (p + q) = evalSAOnPoly S p + evalSAOnPoly S q := by
  let T := p.support ∪ q.support
  rw [evalSAOnPoly_eq_sum S (p + q) T (Finset.Subset.trans MvPolynomial.support_add (by rfl)),
    evalSAOnPoly_eq_sum S p T Finset.subset_union_left,
    evalSAOnPoly_eq_sum S q T Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add]
  change (p.coeff m + q.coeff m) * S.y (pairSetOfExp m) = _
  rw [add_mul]

private theorem evalSAOnPoly_sum {ι : Type} {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (s : Finset ι) (f : ι → MvPolynomial (Fin (n * n)) ℚ) :
    evalSAOnPoly S (∑ i ∈ s, f i) = ∑ i ∈ s, evalSAOnPoly S (f i) := by
  induction s using Finset.induction with
  | empty => simp [evalSAOnPoly]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalSAOnPoly_add, ih]

private theorem evalSAOnPoly_smul {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (c : ℚ) (p : MvPolynomial (Fin (n * n)) ℚ) :
    evalSAOnPoly S (c • p) = c * evalSAOnPoly S p := by
  rw [evalSAOnPoly_eq_sum S (c • p) p.support MvPolynomial.support_smul]
  dsimp only [evalSAOnPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem evalSAOnPoly_monomial {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (m : Fin (n * n) →₀ Nat) (c : ℚ) :
    evalSAOnPoly S (MvPolynomial.monomial m c) = c * S.y (pairSetOfExp m) := by
  by_cases hc : c = 0
  · subst hc; simp [evalSAOnPoly]
  · dsimp only [evalSAOnPoly]
    rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => False.elim (hc h)),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]

private theorem evalSAOnPoly_isoSetPoly {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (I : Finset (Fin n × Fin n)) :
    evalSAOnPoly S (isoSetPoly I) = S.y I := by
  rw [isoSetPoly_eq_monomial, evalSAOnPoly_monomial, one_mul]
  congr 1
  ext p
  simp only [pairSetOfExp, Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hp
    apply hx
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun q hq => Finsupp.single_eq_of_ne
      (fun he : x = isoVar n q.1 q.2 => hp (by rw [he, pairOfVar_isoVar]; exact hq))
  · intro hp
    refine ⟨isoVar n p.1 p.2, ?_, pairOfVar_isoVar p.1 p.2⟩
    have hval : (∑ q ∈ I, Finsupp.single (isoVar n q.1 q.2) 1) (isoVar n p.1 p.2) = 1 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        exact Finsupp.single_eq_of_ne (fun he => hne (isoVar_inj he).symm)
      · intro habs; exact False.elim (habs hp)
    omega

private theorem saLevel_zero_upward {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) :
    ∀ (I J : Finset (Fin n × Fin n)), I ⊆ J → J.card ≤ k → S.y I = 0 → S.y J = 0 := by
  intro I J hsub hJk hI0
  have hstep : ∀ (m : Nat) (A B : Finset (Fin n × Fin n)),
      (B \ A).card = m → A ⊆ B → B.card ≤ k → S.y A = 0 → S.y B = 0 := by
    intro m
    induction m with
    | zero =>
        intro A B hm hAB _ hA0
        have heq : B = A := Finset.Subset.antisymm
          (fun p hp => by
            by_contra hpa
            have : 0 < (B \ A).card := Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpa⟩⟩
            omega) hAB
        rwa [heq]
    | succ m ih =>
        intro A B hm hAB hBk hA0
        have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨u, v⟩, huv⟩ := hne
        have hB : (u, v) ∈ B := (Finset.mem_sdiff.mp huv).1
        have hA : (u, v) ∉ A := (Finset.mem_sdiff.mp huv).2
        have hlt : A.card < k := by
          have hps : A ⊂ B := ⟨hAB, fun h => hA (h hB)⟩
          exact lt_of_lt_of_le (Finset.card_lt_card hps) hBk
        have hmarg := S.row_marginal A hlt u
        rw [hA0] at hmarg
        have hnn : ∀ v' ∈ (Finset.univ : Finset (Fin n)), 0 ≤ S.y (insert (u, v') A) := fun v' _ =>
          S.nonneg _ (by have := Finset.card_insert_le (u, v') A; omega)
        have hzero : S.y (insert (u, v) A) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hmarg v (Finset.mem_univ v)
        refine ih (insert (u, v) A) B ?_ (Finset.insert_subset_iff.mpr ⟨hB, hAB⟩) hBk hzero
        have hcard_eq : (B \ A).card = (B \ insert (u, v) A).card + 1 := by
          rw [show B \ insert (u, v) A = (B \ A).erase (u, v) from by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto]
          exact (Finset.card_erase_add_one huv).symm
        omega
  exact hstep (J \ I).card I J rfl hsub hJk hI0

private theorem X_eq_monomial_one_local {R : Type} [CommRing R] {N : Nat} (i : Fin N) :
    (MvPolynomial.X i : MvPolynomial (Fin N) R) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]

private theorem X_mul_X_eq_monomial_local {R : Type} [CommRing R] {N : Nat} (a b : Fin N) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) R) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X_eq_monomial_one_local a, X_eq_monomial_one_local b, MvPolynomial.monomial_mul_monomial, mul_one]

private theorem pairSetOfExp_single {n : Nat} (i : Fin (n * n)) {d : Nat} (hd : d ≠ 0) :
    pairSetOfExp (Finsupp.single i d) = {pairOfVar n i} := by
  ext q
  simp only [pairSetOfExp, Finset.mem_image, Finsupp.mem_support_iff, Finsupp.single_apply,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim (hj (ite_eq_right_iff.mpr fun h => False.elim (hij h)))
  · rintro rfl
    exact ⟨i, fun h => hd (by simpa using h), rfl⟩

private theorem evalSAOnPoly_mul_monomial_row {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (m : Fin (n * n) →₀ Nat)
    (hm_deg : m.sum (fun _ e => e) + 1 ≤ k) (u : Fin n) :
    evalSAOnPoly S (MvPolynomial.monomial m (1 : ℚ) *
      ((∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1)) = 0 := by
  have hp_eq : MvPolynomial.monomial m (1 : ℚ) * ((∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1) =
      (∑ v : Fin n, MvPolynomial.monomial (m + Finsupp.single (isoVar n u v) 1) (1 : ℚ)) +
        MvPolynomial.monomial m (-1) := by
    rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, show -MvPolynomial.monomial m (1 : ℚ) =
      MvPolynomial.monomial m (-1) from by simp]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by
      rw [X_eq_monomial_one_local, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hp_eq, evalSAOnPoly_add, evalSAOnPoly_sum, evalSAOnPoly_monomial]
  have hterm : ∀ v : Fin n,
      evalSAOnPoly S (MvPolynomial.monomial (m + Finsupp.single (isoVar n u v) 1) (1 : ℚ)) =
        S.y (insert (u, v) (pairSetOfExp m)) := by
    intro v
    rw [evalSAOnPoly_monomial, one_mul, pairSetOfExp_add,
      pairSetOfExp_single _ one_ne_zero, pairOfVar_isoVar, Finset.union_comm, Finset.insert_eq]
  simp_rw [hterm]
  have hcard : (pairSetOfExp m).card < k :=
    lt_of_le_of_lt (pairSetOfExp_card_le m) (by omega)
  rw [S.row_marginal _ hcard u, neg_one_mul, add_neg_cancel]

private theorem evalSAOnPoly_mul_monomial_col {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (m : Fin (n * n) →₀ Nat)
    (hm_deg : m.sum (fun _ e => e) + 1 ≤ k) (v : Fin n) :
    evalSAOnPoly S (MvPolynomial.monomial m (1 : ℚ) *
      ((∑ u : Fin n, MvPolynomial.X (isoVar n u v)) - 1)) = 0 := by
  have hp_eq : MvPolynomial.monomial m (1 : ℚ) * ((∑ u : Fin n, MvPolynomial.X (isoVar n u v)) - 1) =
      (∑ u : Fin n, MvPolynomial.monomial (m + Finsupp.single (isoVar n u v) 1) (1 : ℚ)) +
        MvPolynomial.monomial m (-1) := by
    rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, show -MvPolynomial.monomial m (1 : ℚ) =
      MvPolynomial.monomial m (-1) from by simp]
    congr 1
    refine Finset.sum_congr rfl fun u _ => by
      rw [X_eq_monomial_one_local, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hp_eq, evalSAOnPoly_add, evalSAOnPoly_sum, evalSAOnPoly_monomial]
  have hterm : ∀ u : Fin n,
      evalSAOnPoly S (MvPolynomial.monomial (m + Finsupp.single (isoVar n u v) 1) (1 : ℚ)) =
        S.y (insert (u, v) (pairSetOfExp m)) := by
    intro u
    rw [evalSAOnPoly_monomial, one_mul, pairSetOfExp_add,
      pairSetOfExp_single _ one_ne_zero, pairOfVar_isoVar, Finset.union_comm, Finset.insert_eq]
  simp_rw [hterm]
  have hcard : (pairSetOfExp m).card < k :=
    lt_of_le_of_lt (pairSetOfExp_card_le m) (by omega)
  rw [S.col_marginal _ hcard v, neg_one_mul, add_neg_cancel]

private theorem evalSAOnPoly_zero_of_all_nonIso {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (p : MvPolynomial (Fin (n * n)) ℚ)
    (hp : p.totalDegree ≤ k)
    (hnot : ∀ m ∈ p.support, ¬ IsFinsetPartialIso G H (pairSetOfExp m)) :
    evalSAOnPoly S p = 0 := by
  dsimp only [evalSAOnPoly]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hcard : (pairSetOfExp m).card ≤ k :=
    le_trans (pairSetOfExp_card_le m) (le_trans (sum_exp_le_totalDegree hm) hp)
  have hnn := S.nonneg (pairSetOfExp m) hcard
  have hsy0 : S.y (pairSetOfExp m) = 0 := by
    rcases lt_or_eq_of_le hnn with hpos | heq
    · exact False.elim (hnot m hm (S.partial_iso_support _ hcard hpos))
    · exact heq.symm
  rw [hsy0, mul_zero]

private theorem evalSAOnPoly_mul_pair_conflict {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (q : MvPolynomial (Fin (n * n)) ℚ) (a b : Fin (n * n))
    (hdeg : (q * (MvPolynomial.X a * MvPolynomial.X b)).totalDegree ≤ k)
    (hbad : ∀ m₁ : Fin (n * n) →₀ Nat,
      ¬ IsFinsetPartialIso G H (pairSetOfExp (m₁ + (Finsupp.single a 1 + Finsupp.single b 1)))) :
    evalSAOnPoly S (q * (MvPolynomial.X a * MvPolynomial.X b)) = 0 := by
  refine evalSAOnPoly_zero_of_all_nonIso S _ hdeg fun m hm => ?_
  rw [X_mul_X_eq_monomial_local] at hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, _, m₂, hm₂, rfl⟩
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
  exact hbad m₁

private theorem mul_boolAx_deg_le {n k : Nat} (q : MvPolynomial (Fin n) ℚ) (i : Fin n)
    (hq0 : q ≠ 0) (hq : (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).totalDegree ≤ k) :
    q.totalDegree + 2 ≤ k := by
  obtain ⟨m₀, hm₀, htop⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hq0)
    (fun m : Fin n →₀ Nat => m.sum fun _ e => e)
  let target := m₀ + Finsupp.single i 2
  have hc2 : (q * MvPolynomial.monomial (Finsupp.single i 2) (1 : ℚ)).coeff target = q.coeff m₀ := by
    dsimp only [target]
    rw [MvPolynomial.coeff_mul_monomial, mul_one]
  have hc1 : (q * MvPolynomial.monomial (Finsupp.single i 1) (1 : ℚ)).coeff target = 0 := by
    by_contra hnz
    have hmem : target ∈ (q * MvPolynomial.monomial (Finsupp.single i 1) (1 : ℚ)).support :=
      MvPolynomial.mem_support_iff.mpr hnz
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨m₁, hm₁, m₂, hm₂, heq⟩
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
    have hs := congrArg (fun m : Fin n →₀ Nat => m.sum fun _ e => e) heq
    rw [finsupp_sum_add_nat, finsupp_sum_add_nat, finsupp_sum_single_nat,
      finsupp_sum_single_nat] at hs
    have h1 := sum_exp_le_totalDegree hm₁
    have h0 : q.totalDegree = m₀.sum (fun _ e => e) := htop
    omega
  have hsplit : q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
      q * MvPolynomial.monomial (Finsupp.single i 2) (1 : ℚ) -
        q * MvPolynomial.monomial (Finsupp.single i 1) (1 : ℚ) := by
    rw [mul_sub, MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one_local]
  have hct : (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).coeff target ≠ 0 := by
    rw [hsplit, MvPolynomial.coeff_sub, hc2, hc1, sub_zero]
    exact MvPolynomial.mem_support_iff.mp hm₀
  have htsupp : target ∈ (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).support :=
    MvPolynomial.mem_support_iff.mpr hct
  have hsum_t : target.sum (fun _ e => e) = q.totalDegree + 2 := by
    rw [finsupp_sum_add_nat, finsupp_sum_single_nat]
    have h0 : q.totalDegree = m₀.sum (fun _ e => e) := htop
    omega
  exact hsum_t ▸ le_trans (sum_exp_le_totalDegree htsupp) hq

private theorem mul_unitSum_deg_le {n m k : Nat} (q : MvPolynomial (Fin m) ℚ)
    (f : Fin n → Fin m) (hf : Function.Injective f) (t₀ : Fin n) (hq0 : q ≠ 0)
    (hq : (q * ((∑ t : Fin n, MvPolynomial.X (f t)) - 1)).totalDegree ≤ k) :
    q.totalDegree + 1 ≤ k := by
  let Mtop := q.support.filter (fun μ => μ.sum (fun _ e => e) = q.totalDegree)
  obtain ⟨m_top, hm_top, hdeg_top⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hq0) (fun μ : Fin m →₀ Nat => μ.sum fun _ e => e)
  have hMtop_ne : Mtop.Nonempty := ⟨m_top, Finset.mem_filter.mpr
    ⟨hm_top, by simp [MvPolynomial.totalDegree, hdeg_top.symm]⟩⟩
  obtain ⟨m₀, hm₀F, hm₀_max⟩ := Finset.exists_mem_eq_sup Mtop hMtop_ne (fun μ => μ (f t₀))
  obtain ⟨hm₀, hm₀_deg⟩ := Finset.mem_filter.mp hm₀F
  let target := m₀ + Finsupp.single (f t₀) 1
  have hsplit : q * ((∑ t : Fin n, MvPolynomial.X (f t)) - 1) =
      (∑ t : Fin n, q * MvPolynomial.monomial (Finsupp.single (f t) 1) 1) - q := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    refine congrArg (· - q) (Finset.sum_congr rfl fun t _ => ?_)
    rw [X_eq_monomial_one_local]
  have hct0 : (q * MvPolynomial.monomial (Finsupp.single (f t₀) 1) (1 : ℚ)).coeff target =
      q.coeff m₀ := by
    rw [MvPolynomial.coeff_mul_monomial, mul_one]
  have hctt : ∀ t : Fin n, t ≠ t₀ →
      (q * MvPolynomial.monomial (Finsupp.single (f t) 1) (1 : ℚ)).coeff target = 0 := by
    intro t hne
    by_contra hnz
    have hmem : target ∈ (q * MvPolynomial.monomial (Finsupp.single (f t) 1) (1 : ℚ)).support :=
      MvPolynomial.mem_support_iff.mpr hnz
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨m₁, hm₁, m₂, hm₂, heq⟩
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
    have hsum := congrArg (fun μ : Fin m →₀ Nat => μ.sum fun _ e => e) heq
    rw [finsupp_sum_add_nat, finsupp_sum_add_nat, finsupp_sum_single_nat,
      finsupp_sum_single_nat] at hsum
    have hm₁_top : m₁ ∈ Mtop := Finset.mem_filter.mpr ⟨hm₁, by omega⟩
    have hm₁_le : m₁ (f t₀) ≤ m₀ (f t₀) :=
      hm₀_max ▸ Finset.le_sup (f := fun μ : Fin m →₀ Nat => μ (f t₀)) hm₁_top
    have hev := congrArg (fun μ : Fin m →₀ Nat => μ (f t₀)) heq
    have hft : f t ≠ f t₀ := hf.ne hne
    dsimp only [target] at hev
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hev
    split_ifs at hev <;> omega
  have hcq : q.coeff target = 0 := by
    rw [← MvPolynomial.notMem_support_iff]
    intro hm
    have hle := sum_exp_le_totalDegree hm
    rw [finsupp_sum_add_nat, finsupp_sum_single_nat] at hle
    omega
  have hct : (q * ((∑ t : Fin n, MvPolynomial.X (f t)) - 1)).coeff target ≠ 0 := by
    rw [hsplit, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, Finset.sum_eq_single t₀]
    · rw [hct0, hcq, sub_zero]; exact MvPolynomial.mem_support_iff.mp hm₀
    · intro t _ hne; exact hctt t hne
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have htsupp : target ∈ (q * ((∑ t : Fin n, MvPolynomial.X (f t)) - 1)).support :=
    MvPolynomial.mem_support_iff.mpr hct
  have hsum_t : target.sum (fun _ e => e) = q.totalDegree + 1 := by
    rw [finsupp_sum_add_nat, finsupp_sum_single_nat]
    omega
  exact hsum_t ▸ le_trans (sum_exp_le_totalDegree htsupp) hq

private theorem evalSAOnPoly_mul_boolAx {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (q : MvPolynomial (Fin (n * n)) ℚ) (i : Fin (n * n))
    (hq : (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).totalDegree ≤ k) :
    evalSAOnPoly S (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, evalSAOnPoly]
  · have hqk := mul_boolAx_deg_le q i hq0 hq
    rw [MvPolynomial.as_sum q, Finset.sum_mul, evalSAOnPoly_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_deg : m.sum (fun _ e => e) + 2 ≤ k :=
      le_trans (Nat.add_le_add_right (sum_exp_le_totalDegree hm) 2) hqk
    have hmon : MvPolynomial.monomial m (q.coeff m) =
        q.coeff m • MvPolynomial.monomial m (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, smul_mul_assoc, evalSAOnPoly_smul]
    have hsplit : MvPolynomial.monomial m (1 : ℚ) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        MvPolynomial.monomial (m + Finsupp.single i 2) 1 +
          MvPolynomial.monomial (m + Finsupp.single i 1) (-1) := by
      rw [mul_sub, MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one_local,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        sub_eq_add_neg, show -MvPolynomial.monomial (m + Finsupp.single i 1) (1 : ℚ) =
          MvPolynomial.monomial (m + Finsupp.single i 1) (-1) from by simp]
    have hzero : evalSAOnPoly S (MvPolynomial.monomial m (1 : ℚ) *
        (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
      rw [hsplit, evalSAOnPoly_add, evalSAOnPoly_monomial, evalSAOnPoly_monomial,
        pairSetOfExp_add, pairSetOfExp_add, pairSetOfExp_single _ (by decide : 2 ≠ 0),
        pairSetOfExp_single _ one_ne_zero]
      ring
    rw [hzero, mul_zero]

private theorem mem_pairSetOfExp_add_pair {n : Nat} (m₁ : Fin (n * n) →₀ Nat)
    (u₁ v₁ u₂ v₂ : Fin n) :
    (u₁, v₁) ∈ pairSetOfExp (m₁ + (Finsupp.single (isoVar n u₁ v₁) 1 +
      Finsupp.single (isoVar n u₂ v₂) 1)) ∧
    (u₂, v₂) ∈ pairSetOfExp (m₁ + (Finsupp.single (isoVar n u₁ v₁) 1 +
      Finsupp.single (isoVar n u₂ v₂) 1)) := by
  constructor
  · rw [show (u₁, v₁) = pairOfVar n (isoVar n u₁ v₁) from (pairOfVar_isoVar u₁ v₁).symm]
    exact Finset.mem_image_of_mem (pairOfVar n) (Finsupp.mem_support_iff.mpr (by simp))
  · rw [show (u₂, v₂) = pairOfVar n (isoVar n u₂ v₂) from (pairOfVar_isoVar u₂ v₂).symm]
    exact Finset.mem_image_of_mem (pairOfVar n) (Finsupp.mem_support_iff.mpr (by simp))

private theorem evalSAOnPoly_mul_graphIsoAx {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (q ax : MvPolynomial (Fin (n * n)) ℚ)
    (hax : ax ∈ graphIsoPolySys ℚ G H) (hdeg : (q * ax).totalDegree ≤ k) :
    evalSAOnPoly S (q * ax) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, evalSAOnPoly]
  · dsimp only [graphIsoPolySys] at hax
    rcases List.mem_append.mp hax with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
            have hqk := mul_unitSum_deg_le q (fun v : Fin n => isoVar n u v)
              (fun v₁ v₂ h => (Prod.mk.inj (isoVar_inj h)).2) u hq0 hdeg
            rw [MvPolynomial.as_sum q, Finset.sum_mul, evalSAOnPoly_sum]
            exact Finset.sum_eq_zero fun m hm => by
              have hmon : MvPolynomial.monomial m (q.coeff m) =
                  q.coeff m • MvPolynomial.monomial m (1 : ℚ) := by
                rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
              rw [hmon, smul_mul_assoc, evalSAOnPoly_smul, evalSAOnPoly_mul_monomial_row S m
                (le_trans (Nat.add_le_add_right (sum_exp_le_totalDegree hm) 1) hqk) u, mul_zero]
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
            have hqk := mul_unitSum_deg_le q (fun u : Fin n => isoVar n u v)
              (fun u₁ u₂ h => (Prod.mk.inj (isoVar_inj h)).1) v hq0 hdeg
            rw [MvPolynomial.as_sum q, Finset.sum_mul, evalSAOnPoly_sum]
            exact Finset.sum_eq_zero fun m hm => by
              have hmon : MvPolynomial.monomial m (q.coeff m) =
                  q.coeff m • MvPolynomial.monomial m (1 : ℚ) := by
                rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
              rw [hmon, smul_mul_assoc, evalSAOnPoly_smul, evalSAOnPoly_mul_monomial_col S m
                (le_trans (Nat.add_le_add_right (sum_exp_le_totalDegree hm) 1) hqk) v, mul_zero]
        · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h3
          obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm2
          have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
          refine evalSAOnPoly_mul_pair_conflict S q _ _ hdeg fun m₁ hiso => hne ?_
          have hp := mem_pairSetOfExp_add_pair m₁ u v₁ u v₂
          exact (hiso (u, v₁) hp.1 (u, v₂) hp.2).1.mp rfl
      · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
        obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
        have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
        refine evalSAOnPoly_mul_pair_conflict S q _ _ hdeg fun m₁ hiso => hne ?_
        have hp := mem_pairSetOfExp_add_pair m₁ u₁ v u₂ v
        exact (hiso (u₁, v) hp.1 (u₂, v) hp.2).1.mpr rfl
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h5
      obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm3
      have hne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
      refine evalSAOnPoly_mul_pair_conflict S q _ _ hdeg fun m₁ hiso => hne ?_
      have hp := mem_pairSetOfExp_add_pair m₁ u₁ v₁ u₂ v₂
      exact (hiso (u₁, v₁) hp.1 (u₂, v₂) hp.2).2

private theorem evalSAOnPoly_mul_zeroSet {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) (r : MvPolynomial (Fin (n * n)) ℚ) (K : Finset (Fin n × Fin n))
    (hK0 : S.y K = 0) (hdeg : (r * isoSetPoly K).totalDegree ≤ k) :
    evalSAOnPoly S (r * isoSetPoly K) = 0 := by
  dsimp only [evalSAOnPoly]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_deg : (pairSetOfExp m).card ≤ k :=
    le_trans (pairSetOfExp_card_le m) (le_trans (sum_exp_le_totalDegree hm) hdeg)
  rw [isoSetPoly_eq_monomial] at hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, _, m₂, hm₂, rfl⟩
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
  have hsub : K ⊆ pairSetOfExp (m₁ + ∑ p ∈ K, Finsupp.single (isoVar n p.1 p.2) 1) := by
    intro p hp
    rw [show p = pairOfVar n (isoVar n p.1 p.2) from (pairOfVar_isoVar p.1 p.2).symm]
    refine Finset.mem_image_of_mem (pairOfVar n) (Finsupp.mem_support_iff.mpr ?_)
    have hval : (∑ q ∈ K, Finsupp.single (isoVar n q.1 q.2) 1) (isoVar n p.1 p.2) = 1 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        exact Finsupp.single_eq_of_ne (fun he => hne (isoVar_inj he).symm)
      · intro habs; exact False.elim (habs hp)
    have hadd := Finsupp.add_apply m₁ (∑ q ∈ K, Finsupp.single (isoVar n q.1 q.2) 1)
      (isoVar n p.1 p.2)
    omega
  rw [saLevel_zero_upward S K _ hsub hm_deg hK0, mul_zero]

private theorem monPCDeriv_of_le {n : Nat} {G H : SimpleGraphSpec n} {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) {I : Finset (Fin n × Fin n)} (h : MonPCDeriv G H k₁ I) :
    MonPCDeriv G H k₂ I := by
  induction h with
  | conflict hd hne => exact MonPCDeriv.conflict (le_trans hd hle) hne
  | weaken hs hd _ ih => exact MonPCDeriv.weaken hs (le_trans hd hle) ih
  | posElim I₀ c hI₀ hF hc₀ hZdeg _ hcomb ihZ =>
      exact MonPCDeriv.posElim I₀ c hI₀ (fun J hJ => ⟨le_trans (hF J hJ).1 hle, (hF J hJ).2⟩)
        hc₀ (fun K hK => le_trans (hZdeg K hK) hle) ihZ (by
          obtain ⟨q, b, r, h1, h2, h3, h4⟩ := hcomb
          exact ⟨q, b, r, fun j => le_trans (h1 j) hle, fun i => le_trans (h2 i) hle,
            fun K hK => le_trans (h3 K hK) hle, h4⟩)

private theorem setOfCfg_card_le {n k : Nat} (cfg : PebbleConfig n k) :
    (setOfCfg cfg).card ≤ k := by
  dsimp only [setOfCfg]
  let g : Fin k → Nat := fun i => (match cfg i with | none => (∅ : Finset _) | some p => {p}).card
  calc (Finset.univ.biUnion fun i : Fin k =>
          match cfg i with | none => ∅ | some p => {p}).card
      ≤ ∑ i : Fin k, g i := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by dsimp only [g]; cases cfg i <;> simp
    _ = k := by simp

private theorem setOfCfg_erase_card_lt {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k) :
    (setOfCfg (setPebble cfg i none)).card ≤ k - 1 := by
  have hsub : setOfCfg (setPebble cfg i none) ⊆ (Finset.univ.erase i).biUnion fun j : Fin k =>
      match cfg j with | none => ∅ | some p => {p} := by
    intro p hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte] at hj; cases Finset.notMem_empty _ hj
    · simp only [hji, ↓reduceIte] at hj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hj⟩
  let g : Fin k → Nat := fun j => (match cfg j with | none => (∅ : Finset _) | some p => {p}).card
  calc (setOfCfg (setPebble cfg i none)).card
      ≤ ((Finset.univ.erase i).biUnion fun j : Fin k =>
          match cfg j with | none => ∅ | some p => {p}).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.univ.erase i, g j := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
        dsimp only [g]; cases cfg j <;> simp
    _ = k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

private theorem setOfCfg_setPebble_eq {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k)
    (u v : Fin n) :
    setOfCfg (setPebble cfg i (some (u, v))) =
      insert (u, v) (setOfCfg (setPebble cfg i none)) := by
  ext p
  simp only [setOfCfg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte] at hj
      exact Or.inl (Finset.mem_singleton.mp hj)
    · simp only [hji, ↓reduceIte] at hj
      exact Or.inr ⟨j, by dsimp only [setPebble]; simp [hji, hj]⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by dsimp only [setPebble]; simp⟩
    · by_cases hji : j = i
      · simp only [setPebble, hji, ↓reduceIte] at hj; cases Finset.notMem_empty _ hj
      · simp only [setPebble, hji, ↓reduceIte] at hj
        exact ⟨j, by
          dsimp only [setPebble]
          rw [ite_eq_right_iff.mpr fun h => False.elim (hji h)]
          exact hj⟩

private theorem setOfCfg_erase_subset {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k) :
    setOfCfg (setPebble cfg i none) ⊆ setOfCfg cfg := by
  intro p hp
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
  dsimp only [setPebble] at hj
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte] at hj; cases Finset.notMem_empty _ hj
  · simp only [hji, ↓reduceIte] at hj
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩

private theorem isPartialIso_false_to_nonFinset {n k : Nat} {G H : SimpleGraphSpec n}
    {cfg : PebbleConfig n k} (h : isPartialIso G H cfg = false) :
    ¬ IsFinsetPartialIso G H (setOfCfg cfg) := by
  intro hIso
  have heq : isPartialIso G H cfg = true := (isPartialIso_eq_true_iff G H cfg).mpr fun
      i j u₁ v₁ u₂ v₂ hi hj => by
    have hp1 : (u₁, v₁) ∈ setOfCfg cfg :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by rw [hi]; simp⟩
    have hp2 : (u₂, v₂) ∈ setOfCfg cfg :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩
    exact hIso (u₁, v₁) hp1 (u₂, v₂) hp2
  rw [h] at heq; cases heq

/-- **Berkholz–Grohe Theorem 1 (`kwl_iff_not_monPC`):**
Two simple graphs `G` and `H` are `k-OWL`-indistinguishable if and only if NO monotone degree-`k`
Polynomial Calculus (`mon-PC_k`) refutation of `ISO(G, H)` exists. -/
theorem kwl_iff_not_monPC {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :
    KWLIndistinguishable G H k ↔ ¬ ∃ π : MonPCProof G H, π.deg ≤ k := by
  constructor
  · rintro hkwl ⟨⟨d, hmon⟩, hdk⟩
    obtain ⟨S⟩ := (atserias_maneva_sandwich_theorem G H k).2.2.1.mpr hkwl
    have hmon' : MonPCDeriv G H k ∅ := monPCDeriv_of_le hdk hmon
    have hkill : ∀ I : Finset (Fin n × Fin n), MonPCDeriv G H k I → S.y I = 0 := by
      intro I hI
      induction hI with
      | @conflict I hIk hnot =>
          have hnn := S.nonneg I hIk
          rcases lt_or_eq_of_le hnn with hpos | heq
          · exact False.elim (hnot (S.partial_iso_support I hIk hpos))
          · exact heq.symm
      | @weaken I J hsub hJk _ ih =>
          exact saLevel_zero_upward S I J hsub hJk ih
      | @posElim F Z I₀ c hI₀ hF hc₀ _ _ hcomb ihZ =>
          obtain ⟨q, b, r, hqd, hbd, hrd, heq⟩ := hcomb
          have hev := congrArg (evalSAOnPoly S) heq
          rw [evalSAOnPoly_sum, evalSAOnPoly_add, evalSAOnPoly_add,
            evalSAOnPoly_sum, evalSAOnPoly_sum, evalSAOnPoly_sum] at hev
          have hq0 : (∑ j : Fin (graphIsoPolySys ℚ G H).length,
              evalSAOnPoly S (q j * graphIsoAx G H j)) = 0 :=
            Finset.sum_eq_zero fun j _ =>
              evalSAOnPoly_mul_graphIsoAx S (q j) _ (List.getElem_mem j.isLt) (hqd j)
          have hb0 : (∑ i : Fin (n * n),
              evalSAOnPoly S (b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 :=
            Finset.sum_eq_zero fun i _ => evalSAOnPoly_mul_boolAx S (b i) i (hbd i)
          have hr0 : (∑ K ∈ Z, evalSAOnPoly S (r K * isoSetPoly K)) = 0 :=
            Finset.sum_eq_zero fun K hK =>
              evalSAOnPoly_mul_zeroSet S (r K) K (ihZ K hK) (hrd K hK)
          rw [hq0, hb0, hr0, add_zero, add_zero] at hev
          have hsum_eq : (∑ J ∈ F, evalSAOnPoly S (c J • isoSetPoly J)) =
              ∑ J ∈ F, c J * S.y J :=
            Finset.sum_congr rfl fun J _ => by
              rw [evalSAOnPoly_smul, evalSAOnPoly_isoSetPoly]
          rw [hsum_eq] at hev
          have hnn : ∀ J ∈ F, 0 ≤ c J * S.y J := fun J hJ =>
            mul_nonneg (hF J hJ).2 (S.nonneg J (hF J hJ).1)
          have h0 := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hev I₀ hI₀
          rcases mul_eq_zero.mp h0 with hc | hy
          · exact False.elim (ne_of_gt hc₀ hc)
          · exact hy
    have h1 := hkill ∅ hmon'
    rw [S.norm_empty] at h1
    exact one_ne_zero h1
  · intro hno
    by_contra hnkwl
    have hnbij : ¬ DuplicatorWinsBijPebble G H k :=
      fun h => hnkwl ((duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k).mp h)
    have hnall : ¬ DuplicatorWinsAllRounds G H k (emptyConfig n k) := fun h =>
      hnbij ((duplicatorWinsAllRounds_iff_strategyFrom G H (emptyConfig n k)).mp h)
    rw [DuplicatorWinsAllRounds] at hnall
    push Not at hnall
    obtain ⟨r, hr⟩ := hnall
    have hderive : ∀ (r : Nat) (cfg : PebbleConfig n k),
        ¬ DuplicatorWinsRounds G H k r cfg → MonPCDeriv G H k (setOfCfg cfg) := by
      intro r
      induction r with
      | zero =>
          intro cfg hnw
          have hf : isPartialIso G H cfg = false := Bool.eq_false_iff.mpr hnw
          exact MonPCDeriv.conflict (setOfCfg_card_le cfg) (isPartialIso_false_to_nonFinset hf)
      | succ r ih =>
          intro cfg hnw
          by_cases hpi : isPartialIso G H cfg = true
          · dsimp only [DuplicatorWinsRounds] at hnw
            rw [not_and] at hnw
            have hstep := hnw hpi
            push Not at hstep
            obtain ⟨i, hi⟩ := hstep
            let cfg' := setPebble cfg i none
            let I' := setOfCfg cfg'
            have hI'_lt : I'.card ≤ k - 1 := setOfCfg_erase_card_lt cfg i
            have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
            let rel : Fin n → Finset (Fin n) := fun u =>
              Finset.univ.filter fun v => DuplicatorWinsRounds G H k r (setPebble cfg i (some (u, v)))
            have hno_inj : ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧
                ∀ u : Fin n, f u ∈ rel u := by
              rintro ⟨f, hinj, hf⟩
              obtain ⟨u, hu⟩ := hi (finBijOfInjective f hinj)
              exact hu (Finset.mem_filter.mp (hf u)).2
            have hhall_not : ¬ ∀ U : Finset (Fin n), U.card ≤ (U.biUnion rel).card := by
              intro hhall
              exact hno_inj ((Finset.all_card_le_biUnion_card_iff_existsInjective' (t := rel)).mp hhall)
            push Not at hhall_not
            obtain ⟨U, hU⟩ := hhall_not
            let V := U.biUnion rel
            have hVU : V.card < U.card := hU
            let Z : Finset (Finset (Fin n × Fin n)) :=
              U.biUnion fun u => (Finset.univ \ V).image fun v => insert (u, v) I'
            have hZdeg : ∀ K ∈ Z, K.card ≤ k := by
              intro K hK
              obtain ⟨u, _, hKu⟩ := Finset.mem_biUnion.mp hK
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hKu
              have := Finset.card_insert_le (u, v) I'; omega
            have hZder : ∀ K ∈ Z, MonPCDeriv G H k K := by
              intro K hK
              obtain ⟨u, hu, hKu⟩ := Finset.mem_biUnion.mp hK
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hKu
              have hv_nin : v ∉ rel u := fun hmem =>
                (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩)
              have hnw' : ¬ DuplicatorWinsRounds G H k r (setPebble cfg i (some (u, v))) :=
                fun hw => hv_nin (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw⟩)
              have hder := ih (setPebble cfg i (some (u, v))) hnw'
              rw [setOfCfg_setPebble_eq] at hder
              exact hder
            let coeffF : Finset (Fin n × Fin n) → ℚ := fun J =>
              (if J = I' then ((U.card - V.card : Nat) : ℚ) else 0) +
              ∑ v ∈ V, ∑ u ∈ Finset.univ \ U, if insert (u, v) I' = J then (1 : ℚ) else 0
            let F : Finset (Finset (Fin n × Fin n)) :=
              insert I' (V.biUnion fun v => (Finset.univ \ U).image fun u => insert (u, v) I')
            have hI'_der : MonPCDeriv G H k I' := by
              let rowPoly : Fin n → MvPolynomial (Fin (n * n)) ℚ := fun u =>
                (∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1
              let colPoly : Fin n → MvPolynomial (Fin (n * n)) ℚ := fun v =>
                (∑ u : Fin n, MvPolynomial.X (isoVar n u v)) - 1
              have hrow_idx : ∀ u : Fin n, ∃ j : Fin (graphIsoPolySys ℚ G H).length,
                  graphIsoAx G H j = rowPoly u := fun u => by
                have hmem : rowPoly u ∈ graphIsoPolySys ℚ G H := by
                  dsimp only [graphIsoPolySys, isoRowExPolys]
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))))
                obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
                exact ⟨⟨j, hj⟩, heq⟩
              have hcol_idx : ∀ v : Fin n, ∃ j : Fin (graphIsoPolySys ℚ G H).length,
                  graphIsoAx G H j = colPoly v := fun v => by
                have hmem : colPoly v ∈ graphIsoPolySys ℚ G H := by
                  dsimp only [graphIsoPolySys, isoColExPolys]
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))))
                obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
                exact ⟨⟨j, hj⟩, heq⟩
              let rIdx : Fin n → Fin (graphIsoPolySys ℚ G H).length := fun u => Classical.choose (hrow_idx u)
              let cIdx : Fin n → Fin (graphIsoPolySys ℚ G H).length := fun v => Classical.choose (hcol_idx v)
              let bUV : Fin n → Fin n → MvPolynomial (Fin (n * n)) ℚ := fun u v =>
                Classical.choose (isoSetPoly_insert (R := ℚ) I' (u, v))
              have hbUV_spec : ∀ u v : Fin n,
                  bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 - MvPolynomial.X (isoVar n u v)) +
                    isoSetPoly (insert (u, v) I') =
                    isoSetPoly I' * MvPolynomial.X (isoVar n u v) ∧
                  (bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 - MvPolynomial.X (isoVar n u v))).totalDegree ≤
                    I'.card + 1 := fun u v =>
                Classical.choose_spec (isoSetPoly_insert (R := ℚ) I' (u, v))
              let q : Fin (graphIsoPolySys ℚ G H).length → MvPolynomial (Fin (n * n)) ℚ := fun j =>
                (∑ u ∈ U, if rIdx u = j then -isoSetPoly I' else 0) +
                (∑ v ∈ V, if cIdx v = j then isoSetPoly I' else 0)
              let b : Fin (n * n) → MvPolynomial (Fin (n * n)) ℚ := fun x =>
                let uv := pairOfVar n x
                (if uv.1 ∈ U then bUV uv.1 uv.2 else 0) -
                (if uv.2 ∈ V then bUV uv.1 uv.2 else 0)
              let rPoly : Finset (Fin n × Fin n) → MvPolynomial (Fin (n * n)) ℚ := fun K =>
                if K ∈ Z then
                  ((Finset.filter (fun uv : Fin n × Fin n =>
                    uv.1 ∈ U ∧ uv.2 ∉ V ∧ insert uv I' = K) Finset.univ).card : ℚ) •
                    (1 : MvPolynomial (Fin (n * n)) ℚ)
                else 0
              have hax_sum : (∑ j, q j * graphIsoAx G H j) =
                  (∑ u ∈ U, -isoSetPoly I' * rowPoly u) + (∑ v ∈ V, isoSetPoly I' * colPoly v) := by
                simp_rw [q, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
                congr 1
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_eq_single (rIdx u)]
                  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
                      Classical.choose_spec (hrow_idx u)]
                  · intro j _ hne; exact ite_eq_right_iff.mpr fun h => False.elim (hne h.symm)
                  · intro habs; exact False.elim (habs (Finset.mem_univ _))
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.sum_eq_single (cIdx v)]
                  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
                      Classical.choose_spec (hcol_idx v)]
                  · intro j _ hne; exact ite_eq_right_iff.mpr fun h => False.elim (hne h.symm)
                  · intro habs; exact False.elim (habs (Finset.mem_univ _))
              have hb_sum : (∑ x : Fin (n * n), b x * (MvPolynomial.X x ^ 2 - MvPolynomial.X x)) =
                  (∑ u ∈ U, ∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                    MvPolynomial.X (isoVar n u v))) -
                  (∑ v ∈ V, ∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                    MvPolynomial.X (isoVar n u v))) := by
                let hpeq : (Fin n × Fin n) ≃ Fin (n * n) :=
                  { toFun := fun p => isoVar n p.1 p.2
                    invFun := pairOfVar n
                    left_inv := fun ⟨u, v⟩ => pairOfVar_isoVar u v
                    right_inv := isoVar_pairOfVar }
                rw [← Equiv.sum_comp hpeq (fun x => b x * (MvPolynomial.X x ^ 2 - MvPolynomial.X x))]
                dsimp only [hpeq, Equiv.coe_fn_mk]
                simp_rw [b, pairOfVar_isoVar, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
                rw [Fintype.sum_prod_type]
                congr 1
                · rw [← Finset.sum_subset (Finset.subset_univ U) fun u _ hu =>
                      Finset.sum_eq_zero fun v _ => by simp [hu]]
                  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => by simp [hu]
                · rw [Fintype.sum_prod_type, Finset.sum_comm]
                  rw [← Finset.sum_subset (Finset.subset_univ V) fun v _ hv =>
                      Finset.sum_eq_zero fun u _ => by simp [hv]]
                  exact Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u _ => by simp [hv]
              have hr_sum : (∑ K ∈ Z, rPoly K * isoSetPoly K) =
                  ∑ u ∈ U, ∑ v ∈ Finset.univ \ V, isoSetPoly (insert (u, v) I') := by
                have hleft : (∑ K ∈ Z, rPoly K * isoSetPoly K) =
                    ∑ uv ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∉ V),
                      isoSetPoly (insert uv I') := by
                  have hgrp : ∀ K ∈ Z, rPoly K * isoSetPoly K =
                      ∑ uv ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∉ V),
                        if insert uv I' = K then isoSetPoly (insert uv I') else 0 := by
                    intro K hK
                    dsimp only [rPoly]
                    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hK)), Algebra.smul_def,
                      mul_one, MvPolynomial.algebraMap_eq, Finset.card_filter, Nat.cast_sum,
                      map_sum, Finset.sum_mul, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun uv _ => ?_
                    by_cases hA : uv.1 ∈ U ∧ uv.2 ∉ V <;> by_cases hB : insert uv I' = K
                    · rw [hB]; simp [hA]
                    · simp [hA, hB]
                    · simp [hA, hB]
                    · simp [hA, hB]
                  rw [Finset.sum_congr rfl hgrp, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun uv huv => ?_
                  obtain ⟨huU, hvV⟩ := (Finset.mem_filter.mp huv).2
                  have hmemZ : insert uv I' ∈ Z :=
                    Finset.mem_biUnion.mpr ⟨uv.1, huU, Finset.mem_image.mpr
                      ⟨uv.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvV⟩, rfl⟩⟩
                  rw [Finset.sum_eq_single (insert uv I')]
                  · simp
                  · intro K _ hne; exact ite_eq_right_iff.mpr fun h => False.elim (hne h.symm)
                  · intro habs; exact False.elim (habs hmemZ)
                rw [hleft]
                have heqF : Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∉ V) =
                    U.biUnion (fun u => (Finset.univ \ V).image fun v => (u, v)) := by
                  ext ⟨u, v⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                    Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq]
                  constructor
                  · rintro ⟨hu, hv⟩; exact ⟨u, hu, v, hv, rfl, rfl⟩
                  · rintro ⟨u', hu', v', hv', rfl, rfl⟩; exact ⟨hu', hv'⟩
                rw [heqF, Finset.sum_biUnion (fun _ _ _ _ h => Finset.disjoint_left.mpr fun x h1 h2 => by
                  obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp h2
                  exact h (Prod.mk.inj heq).1.symm)]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_image (fun v₁ _ v₂ _ he => (Prod.mk.inj he).2)]
              have hlhs_eq : (∑ J ∈ F, coeffF J • isoSetPoly (R := ℚ) J) =
                  (((U.card - V.card : Nat) : ℚ) • isoSetPoly (R := ℚ) I') +
                  ∑ v ∈ V, ∑ u ∈ Finset.univ \ U, isoSetPoly (R := ℚ) (insert (u, v) I') := by
                simp_rw [coeffF, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
                congr 1
                · rw [Finset.sum_eq_single I']
                  · simp
                  · intro J _ hne; simp [hne]
                  · intro habs; exact False.elim (habs (Finset.mem_insert_self _ _))
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v hv => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u hu => ?_
                  have hmemF : insert (u, v) I' ∈ F :=
                    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                      ⟨v, hv, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)
                  rw [Finset.sum_eq_single (insert (u, v) I')]
                  · simp
                  · intro J _ hne; simp [hne.symm]
                  · intro habs; exact False.elim (habs hmemF)
              refine MonPCDeriv.posElim (F := F) (Z := Z) I' coeffF
                (Finset.mem_insert_self _ _) ?_ ?_ hZdeg hZder ?_
              · intro J hJ
                refine ⟨?_, ?_⟩
                · rcases Finset.mem_insert.mp hJ with rfl | hJu
                  · omega
                  · obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hJu
                    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
                    have := Finset.card_insert_le (u, v) I'; omega
                · dsimp only [coeffF]
                  refine add_nonneg (by split_ifs <;> positivity) ?_
                  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_
                  split_ifs <;> norm_num
              · dsimp only [coeffF]
                have hpos1 : (0 : ℚ) < ((U.card - V.card : Nat) : ℚ) := by
                  exact_mod_cast Nat.sub_pos_of_lt hVU
                have hnn2 : (0 : ℚ) ≤ ∑ v ∈ V, ∑ u ∈ Finset.univ \ U,
                    if insert (u, v) I' = I' then (1 : ℚ) else 0 :=
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                simp only [↓reduceIte]
                linarith
              · refine ⟨q, b, rPoly, ?_, ?_, ?_, ?_⟩
                · intro j
                  dsimp only [q]
                  rw [add_mul]
                  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
                  · rw [Finset.sum_mul]
                    refine totalDegree_sum_le U _ k fun u _ => ?_
                    split_ifs with hr
                    · rw [← hr, Classical.choose_spec (hrow_idx u), neg_mul, totalDegree_neg_eq_local]
                      have hr1 : (rowPoly u).totalDegree ≤ 1 := by
                        refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ (by simp))
                        exact totalDegree_sum_le _ _ 1 fun _ _ => totalDegree_X_le_local _
                      have hi1 := isoSetPoly_totalDegree_le (R := ℚ) I'
                      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
                    · simp
                  · rw [Finset.sum_mul]
                    refine totalDegree_sum_le V _ k fun v _ => ?_
                    split_ifs with hc
                    · rw [← hc, Classical.choose_spec (hcol_idx v)]
                      have hc1 : (colPoly v).totalDegree ≤ 1 := by
                        refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ (by simp))
                        exact totalDegree_sum_le _ _ 1 fun _ _ => totalDegree_X_le_local _
                      have hi1 := isoSetPoly_totalDegree_le (R := ℚ) I'
                      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
                    · simp
                · intro x
                  dsimp only [b]
                  rw [sub_mul]
                  refine le_trans (totalDegree_sub_le_local _ _) (max_le ?_ ?_)
                  · split_ifs
                    · have hb2 := (hbUV_spec (pairOfVar n x).1 (pairOfVar n x).2).2
                      rw [isoVar_pairOfVar] at hb2
                      omega
                    · simp
                  · split_ifs
                    · have hb2 := (hbUV_spec (pairOfVar n x).1 (pairOfVar n x).2).2
                      rw [isoVar_pairOfVar] at hb2
                      omega
                    · simp
                · intro K hK
                  dsimp only [rPoly]
                  rw [ite_eq_left_iff.mpr (fun h => False.elim (h hK)), Algebra.smul_def, mul_one,
                    MvPolynomial.algebraMap_eq]
                  have hK_card : K.card ≤ k := hZdeg K hK
                  have h1 := isoSetPoly_totalDegree_le (R := ℚ) K
                  exact le_trans (MvPolynomial.totalDegree_mul _ _)
                    (by rw [MvPolynomial.totalDegree_C]; omega)
                · rw [hlhs_eq, hax_sum, hb_sum, hr_sum]
                  have hrow_exp : (∑ u ∈ U, (-isoSetPoly I' * rowPoly u +
                      ∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                        MvPolynomial.X (isoVar n u v)))) =
                      (U.card : ℚ) • isoSetPoly I' -
                        ∑ u ∈ U, ∑ v : Fin n, isoSetPoly (insert (u, v) I') := by
                    have hterm : ∀ u : Fin n, (-isoSetPoly I' * rowPoly u +
                        ∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                          MvPolynomial.X (isoVar n u v))) =
                        isoSetPoly I' - ∑ v : Fin n, isoSetPoly (insert (u, v) I') := by
                      intro u
                      dsimp only [rowPoly]
                      have hrw : -isoSetPoly (R := ℚ) I' *
                            ((∑ v : Fin n, MvPolynomial.X (isoVar n u v)) - 1) =
                          isoSetPoly (R := ℚ) I' -
                            ∑ v : Fin n, isoSetPoly (R := ℚ) I' * MvPolynomial.X (isoVar n u v) := by
                        rw [mul_sub, neg_mul, neg_mul, mul_one, Finset.mul_sum, sub_neg_eq_add]
                        ring
                      rw [hrw]
                      have hsum_ins : (∑ v : Fin n, isoSetPoly (R := ℚ) I' *
                            MvPolynomial.X (isoVar n u v)) =
                          (∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                            MvPolynomial.X (isoVar n u v))) +
                          (∑ v : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) := by
                        rw [← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun v _ => (hbUV_spec u v).1.symm
                      rw [hsum_ins]
                      ring
                    rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_sub_distrib,
                      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
                  have hcol_exp : (∑ v ∈ V, (isoSetPoly I' * colPoly v -
                      ∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                        MvPolynomial.X (isoVar n u v)))) =
                      -(V.card : ℚ) • isoSetPoly I' +
                        ∑ v ∈ V, ∑ u : Fin n, isoSetPoly (insert (u, v) I') := by
                    have hterm : ∀ v : Fin n, (isoSetPoly I' * colPoly v -
                        ∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                          MvPolynomial.X (isoVar n u v))) =
                        -isoSetPoly I' + ∑ u : Fin n, isoSetPoly (insert (u, v) I') := by
                      intro v
                      dsimp only [colPoly]
                      have hsum_ins : (∑ u : Fin n, isoSetPoly (R := ℚ) I' *
                            MvPolynomial.X (isoVar n u v)) =
                          (∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                            MvPolynomial.X (isoVar n u v))) +
                          (∑ u : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) := by
                        rw [← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun u _ => (hbUV_spec u v).1.symm
                      rw [mul_sub, mul_one, Finset.mul_sum, hsum_ins]
                      ring
                    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib,
                      Finset.sum_const, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, ← neg_smul]
                  have hUV_split : ((U.card - V.card : Nat) : ℚ) • isoSetPoly (R := ℚ) I' =
                      (U.card : ℚ) • isoSetPoly (R := ℚ) I' + -(V.card : ℚ) • isoSetPoly (R := ℚ) I' := by
                    rw [Nat.cast_sub (le_of_lt hVU), sub_smul, sub_eq_add_neg, neg_smul]
                  have hgrid :
                      (∑ u ∈ U, ∑ v ∈ Finset.univ \ V, isoSetPoly (R := ℚ) (insert (u, v) I')) -
                      (∑ u ∈ U, ∑ v : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) +
                      (∑ v ∈ V, ∑ u : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) =
                      ∑ v ∈ V, ∑ u ∈ Finset.univ \ U, isoSetPoly (R := ℚ) (insert (u, v) I') := by
                    have h1 : ∀ u : Fin n, (∑ v : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) =
                        (∑ v ∈ V, isoSetPoly (R := ℚ) (insert (u, v) I')) +
                        (∑ v ∈ Finset.univ \ V, isoSetPoly (R := ℚ) (insert (u, v) I')) := fun u =>
                      (Finset.sum_sdiff (Finset.subset_univ V)).symm.trans (add_comm _ _)
                    have h2 : ∀ v : Fin n, (∑ u : Fin n, isoSetPoly (R := ℚ) (insert (u, v) I')) =
                        (∑ u ∈ U, isoSetPoly (R := ℚ) (insert (u, v) I')) +
                        (∑ u ∈ Finset.univ \ U, isoSetPoly (R := ℚ) (insert (u, v) I')) := fun v =>
                      (Finset.sum_sdiff (Finset.subset_univ U)).symm.trans (add_comm _ _)
                    simp_rw [h1, h2, Finset.sum_add_distrib]
                    rw [Finset.sum_comm (s := U) (t := V)]
                    abel
                  calc
                    ((U.card - V.card : Nat) : ℚ) • isoSetPoly I' +
                        ∑ v ∈ V, ∑ u ∈ Finset.univ \ U, isoSetPoly (insert (u, v) I')
                        = ((U.card : ℚ) • isoSetPoly I' + -(V.card : ℚ) • isoSetPoly I') +
                            ((∑ u ∈ U, ∑ v ∈ Finset.univ \ V, isoSetPoly (insert (u, v) I')) -
                             (∑ u ∈ U, ∑ v : Fin n, isoSetPoly (insert (u, v) I')) +
                             (∑ v ∈ V, ∑ u : Fin n, isoSetPoly (insert (u, v) I'))) := by
                          rw [hUV_split, hgrid]
                    _ = ((∑ u ∈ U, (-isoSetPoly I' * rowPoly u +
                            ∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                              MvPolynomial.X (isoVar n u v)))) +
                          (∑ v ∈ V, (isoSetPoly I' * colPoly v -
                            ∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                              MvPolynomial.X (isoVar n u v))))) +
                          (∑ u ∈ U, ∑ v ∈ Finset.univ \ V, isoSetPoly (insert (u, v) I')) := by
                          rw [hrow_exp, hcol_exp]; abel
                    _ = ((∑ u ∈ U, -isoSetPoly I' * rowPoly u) +
                            (∑ v ∈ V, isoSetPoly I' * colPoly v)) +
                          ((∑ u ∈ U, ∑ v : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                              MvPolynomial.X (isoVar n u v))) -
                            (∑ v ∈ V, ∑ u : Fin n, bUV u v * (MvPolynomial.X (isoVar n u v) ^ 2 -
                              MvPolynomial.X (isoVar n u v)))) +
                          (∑ u ∈ U, ∑ v ∈ Finset.univ \ V, isoSetPoly (insert (u, v) I')) := by
                          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
            exact MonPCDeriv.weaken (setOfCfg_erase_subset cfg i) (setOfCfg_card_le cfg) hI'_der
          · have hf : isPartialIso G H cfg = false := Bool.eq_false_iff.mpr hpi
            exact MonPCDeriv.conflict (setOfCfg_card_le cfg) (isPartialIso_false_to_nonFinset hf)
    have h0 := hderive r (emptyConfig n k) hr
    have hemp : setOfCfg (emptyConfig n k) = ∅ := by
      ext p; simp [setOfCfg, emptyConfig]
    rw [hemp] at h0
    exact hno ⟨⟨k, h0⟩, le_rfl⟩

/-- `KWLIndistinguishable G H k` also blocks every explicit rational Nullstellensatz refutation
`AlgNSRefutation ℚ (graphIsoPolySys ℚ G H)` of degree `≤ k`. -/
theorem kwl_blocks_algNS_rat {n : Nat} {G H : SimpleGraphSpec n} {k : Nat}
    (hkwl : KWLIndistinguishable G H k)
    (π : AlgNSRefutation ℚ (graphIsoPolySys ℚ G H)) : k < π.deg := by
  by_contra hle
  have hk : π.deg ≤ k := Nat.le_of_not_lt hle
  obtain ⟨S⟩ := (atserias_maneva_sandwich_theorem G H k).2.2.1.mpr hkwl
  have hev := congrArg (evalSAOnPoly S) π.sum_eq_one
  rw [evalSAOnPoly_add, evalSAOnPoly_sum, evalSAOnPoly_sum] at hev
  let sys := graphIsoPolySys ℚ G H
  change (∑ j : Fin sys.length,
      evalSAOnPoly S ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) +
    (∑ i : Fin (n * n),
      evalSAOnPoly S (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) =
    evalSAOnPoly S 1 at hev
  have h1 : (∑ j : Fin sys.length,
      evalSAOnPoly S ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hp0 : (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0
    · rw [hp0, zero_mul]; rfl
    · by_cases hax0 : sys[j.val] = 0
      · rw [hax0, mul_zero]; rfl
      · exact evalSAOnPoly_mul_graphIsoAx S _ _ (List.getElem_mem j.isLt)
          (le_trans (algNS_ax_deg_le π j hp0 hax0) hk)
  have h2 : (∑ i : Fin (n * n),
      evalSAOnPoly S (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : π.boolPolys i = 0
    · rw [h0, zero_mul]; rfl
    · exact evalSAOnPoly_mul_boolAx S (π.boolPolys i) i
        (le_trans (algNS_bool_deg_le π i h0) hk)
  have h1_val : evalSAOnPoly S (1 : MvPolynomial (Fin (n * n)) ℚ) = 1 := by
    rw [show (1 : MvPolynomial (Fin (n * n)) ℚ) = isoSetPoly ∅ from by simp [isoSetPoly],
      evalSAOnPoly_isoSetPoly, S.norm_empty]
  rw [h1, h2, add_zero, h1_val] at hev
  exact zero_ne_one hev

end KWLMonPC

/-! ## Section 2: Degree-`2` `NS_{𝔽₂}` Collapse on Base-Colored CFI vs. Colored `k`-WL (`BG '15` Theorem 2) -/

section BaseColoredCFICollapse

/-- Base-gadget color `cfiColor B x`: vertex-gadget vertices `(v, c)` receive color `v.val`,
while edge-gadget vertices `(e, b)` receive color `M + e.val`. -/
def cfiColor {M : Nat} (B : SimpleGraphSpec M) (x : Fin (cfiNumV B)) : Nat :=
  if x.val < 4 * M then x.val / 4 else M + (x.val - 4 * M) / 2

/-- Color of a vertex-gadget vertex `cfiVtx B v c`. -/
@[simp] theorem cfiColor_vtx {M : Nat} (B : SimpleGraphSpec M) (v : Fin M) (c : Fin 4) :
    cfiColor B (cfiVtx B v c) = v.val := by
  dsimp only [cfiColor, cfiVtx]
  have h : 4 * v.val + c.val < 4 * M := by omega
  simp only [h, ↓reduceIte]
  omega

/-- Color of an edge-gadget vertex `cfiEdge B e b`. -/
@[simp] theorem cfiColor_edge {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B)) (b : Bool) :
    cfiColor B (cfiEdge B e b) = M + e.val := by
  dsimp only [cfiColor, cfiEdge]
  have h : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
  simp only [h, ↓reduceIte]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Characterization of vertices with color `v.val`. -/
theorem cfiColor_eq_vtx_iff {M : Nat} (B : SimpleGraphSpec M) (v : Fin M) (y : Fin (cfiNumV B)) :
    cfiColor B y = v.val ↔ ∃ c : Fin 4, y = cfiVtx B v c := by
  constructor
  · intro hc
    by_cases hy : y.val < 4 * M
    · have hdiv : y.val / 4 = v.val := by
        dsimp only [cfiColor] at hc; simp only [hy, ↓reduceIte] at hc; exact hc
      refine ⟨⟨y.val % 4, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
      dsimp only [cfiVtx]; omega
    · dsimp only [cfiColor] at hc; simp only [hy, ↓reduceIte] at hc
      have := v.isLt; omega
  · rintro ⟨c, rfl⟩; exact cfiColor_vtx B v c

/-- Characterization of vertices with color `M + e.val`. -/
theorem cfiColor_eq_edge_iff {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B))
    (y : Fin (cfiNumV B)) :
    cfiColor B y = M + e.val ↔ ∃ b : Bool, y = cfiEdge B e b := by
  constructor
  · intro hc
    by_cases hy : y.val < 4 * M
    · dsimp only [cfiColor] at hc; simp only [hy, ↓reduceIte] at hc; omega
    · have hdiv : (y.val - 4 * M) / 2 = e.val := by
        dsimp only [cfiColor] at hc; simp only [hy, ↓reduceIte] at hc; omega
      refine ⟨decide ((y.val - 4 * M) % 2 = 1), Fin.ext ?_⟩
      dsimp only [cfiEdge]
      by_cases hm : (y.val - 4 * M) % 2 = 1 <;> simp [hm] <;> omega
  · rintro ⟨b, rfl⟩; exact cfiColor_edge B e b

/-- Color-compatibility linear axioms `X_{x, y} = 0` for all `x, y` with `c₀ x ≠ c₁ y`. -/
noncomputable def isoColorPolys (R : Type) [CommRing R] {N : Nat} (c₀ c₁ : Fin N → Nat) :
    List (MvPolynomial (Fin (N * N)) R) :=
  (List.finRange N).flatMap fun x =>
    ((List.finRange N).filter (fun y => decide (c₀ x ≠ c₁ y))).map fun y =>
      MvPolynomial.X (isoVar N x y)

/-- Complete base-colored CFI isomorphism polynomial system `graphIsoPolySys ++ isoColorPolys`. -/
noncomputable def cfiColoredIsoPolySys (R : Type) [CommRing R] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool) :
    List (MvPolynomial (Fin (cfiNumV B * cfiNumV B)) R) :=
  graphIsoPolySys R (cfiGraph B hreg f₀) (cfiGraph B hreg f₁) ++
    isoColorPolys R (cfiColor B) (cfiColor B)

/-- Color-preserving graph isomorphism between `(G, cG)` and `(H, cH)`. -/
structure ColoredGraphIso {N : Nat} (G H : SimpleGraphSpec N) (cG cH : Fin N → Nat) where
  -- Underlying vertex bijection.
  bij : FinBij N
  -- Preservation of graph adjacency.
  map_adj : ∀ u v : Fin N, G.adj u v = H.adj (bij.toFun u) (bij.toFun v)
  -- Preservation of vertex colors.
  map_color : ∀ x : Fin N, cG x = cH (bij.toFun x)

/-- Forget colors to obtain an uncolored `GraphIso`. -/
def ColoredGraphIso.toGraphIso {N : Nat} {G H : SimpleGraphSpec N} {cG cH : Fin N → Nat}
    (e : ColoredGraphIso G H cG cH) : GraphIso G H where
  bij := e.bij
  map_adj := e.map_adj

/-- Any color-preserving isomorphism induces a `{0, 1}` common root of `cfiColoredIsoPolySys`. -/
theorem cfiColoredIsoPolySys_sat_of_coloredIso {R : Type} [CommRing R] {M : Nat}
    {B : SimpleGraphSpec M} {hreg : ∀ v : Fin M, (nbrs B v).length = 3} {f₀ f₁ : Fin M → Bool}
    (e : ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁) (cfiColor B) (cfiColor B)) :
    ∃ x : Fin (cfiNumV B * cfiNumV B) → R,
      (∀ i : Fin (cfiNumV B * cfiNumV B), x i ^ 2 - x i = 0) ∧
      (∀ p ∈ cfiColoredIsoPolySys R B hreg f₀ f₁, MvPolynomial.eval x p = 0) := by
  let x : Fin (cfiNumV B * cfiNumV B) → R := fun i =>
    if e.bij.toFun (pairOfVar (cfiNumV B) i).1 = (pairOfVar (cfiNumV B) i).2 then 1 else 0
  have hx_uv : ∀ u v : Fin (cfiNumV B),
      x (isoVar (cfiNumV B) u v) = if e.bij.toFun u = v then 1 else 0 := by
    intro u v; dsimp only [x]; rw [pairOfVar_isoVar]
  have ⟨hbool, hax⟩ := graphIsoPolySys_sat_eval e.toGraphIso (R := R)
  refine ⟨x, hbool, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hg | hc
  · exact hax p hg
  · obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hne : cfiColor B u ≠ cfiColor B v := of_decide_eq_true (List.mem_filter.mp hv).2
    have huv : e.bij.toFun u ≠ v := fun he => hne (by rw [← he, e.map_color u])
    simp only [MvPolynomial.eval_X, hx_uv, huv, ↓reduceIte]

/-- Any `PCProof` of `cfiColoredIsoPolySys` proves `IsEmpty (ColoredGraphIso ...)`. -/
theorem cfiColoredIsoPolySys_unsat_of_pc {R : Type} [CommRing R] [Nontrivial R] {M : Nat}
    {B : SimpleGraphSpec M} {hreg : ∀ v : Fin M, (nbrs B v).length = 3} {f₀ f₁ : Fin M → Bool}
    (π : PCProof R (cfiColoredIsoPolySys R B hreg f₀ f₁)) :
    IsEmpty (ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
      (cfiColor B) (cfiColor B)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hbool, hax⟩ := cfiColoredIsoPolySys_sat_of_coloredIso e (R := R)
  exact pc_sound π x hax hbool

/-- Any `AlgNSRefutation` of `cfiColoredIsoPolySys` proves `IsEmpty (ColoredGraphIso ...)`. -/
theorem cfiColoredIsoPolySys_unsat_of_algNS {R : Type} [CommRing R] [Nontrivial R] {M : Nat}
    {B : SimpleGraphSpec M} {hreg : ∀ v : Fin M, (nbrs B v).length = 3} {f₀ f₁ : Fin M → Bool}
    (π : AlgNSRefutation R (cfiColoredIsoPolySys R B hreg f₀ f₁)) :
    IsEmpty (ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
      (cfiColor B) (cfiColor B)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hbool, hax⟩ := cfiColoredIsoPolySys_sat_of_coloredIso e (R := R)
  exact algNS_sound π x hax hbool

/-- Whenever `f₀` and `f₁` have opposite total `𝔽₂` parity, no color-preserving isomorphism exists. -/
theorem cfiGraph_not_coloredIso_of_parity_ne {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (hpar : xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁) :
    IsEmpty (ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
      (cfiColor B) (cfiColor B)) :=
  ⟨fun e => (cfiGraph_not_iso_of_parity_ne B hreg f₀ f₁ hpar).false e.toGraphIso⟩

private noncomputable def algNS_of_comb_list {R : Type} [CommRing R] {N : Nat}
    (sys : List (MvPolynomial (Fin N) R)) (d : Nat)
    (terms : List (MvPolynomial (Fin N) R × MvPolynomial (Fin N) R))
    (ht_mem : ∀ t ∈ terms, t.2 ∈ sys)
    (ht_deg : ∀ t ∈ terms, t.1 = 0 ∨ t.2 = 0 ∨ polyDeg t.1 + polyDeg t.2 ≤ d)
    (hsum : (terms.map fun t => t.1 * t.2).sum = 1) :
    { π : AlgNSRefutation R sys // π.deg ≤ d } := by
  let axIdx : MvPolynomial (Fin N) R → Nat := fun a =>
    if h : a ∈ sys then Classical.choose (List.mem_iff_getElem.mp h) else 0
  let qFn : Fin sys.length → MvPolynomial (Fin N) R := fun j =>
    (terms.map fun t => if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0).sum
  let axPolys : List (MvPolynomial (Fin N) R) := (List.finRange sys.length).map qFn
  have haxLen : axPolys.length = sys.length := by simp [axPolys]
  have hcomb : (∑ j : Fin sys.length,
        (axPolys[j.val]'(by rw [haxLen]; exact j.isLt)) * sys[j.val]) +
      (∑ i : Fin N, (0 : MvPolynomial (Fin N) R) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have heval_sum : ∀ ts : List (MvPolynomial (Fin N) R × MvPolynomial (Fin N) R),
        (∀ t ∈ ts, t.2 ∈ sys) →
        (∑ j : Fin sys.length,
          (ts.map fun t => if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0).sum * sys[j.val]) =
        (ts.map fun t => t.1 * t.2).sum := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
          have ht0 : t.2 ∈ sys := hts t List.mem_cons_self
          let j0Val : Nat := Classical.choose (List.mem_iff_getElem.mp ht0)
          have hj0_spec := Classical.choose_spec (List.mem_iff_getElem.mp ht0)
          let j0 : Fin sys.length := ⟨j0Val, hj0_spec.1⟩
          have hax_eq0 : axIdx t.2 = j0.val := by
            dsimp only [axIdx, j0, j0Val]; split_ifs; rfl
          have hsplit : (∑ j : Fin sys.length,
              ((if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0) +
                (rest.map fun u => if u.2 ∈ sys ∧ axIdx u.2 = j.val then u.1 else 0).sum) *
                sys[j.val]) =
              (∑ j : Fin sys.length,
                (if j = j0 then t.1 * sys[j.val] else 0)) +
              (∑ j : Fin sys.length,
                (rest.map fun u => if u.2 ∈ sys ∧ axIdx u.2 = j.val then u.1 else 0).sum *
                  sys[j.val]) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [add_mul]; congr 1
            by_cases hj : j = j0
            · have heq : axIdx t.2 = j.val := by rw [hax_eq0, hj]
              simp [hj, ht0, heq]
            · have hne : axIdx t.2 ≠ j.val := by rw [hax_eq0]; exact fun he => hj (Fin.ext he.symm)
              simp [hj, hne]
          simp only [List.map_cons, List.sum_cons]
          rw [hsplit, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _))),
            ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))]
          congr 1; exact congrArg (t.1 * ·) hj0_spec.2
    have hq_eq : ∀ j : Fin sys.length, axPolys[j.val]'(by rw [haxLen]; exact j.isLt) = qFn j := by
      intro j; dsimp only [axPolys]; simp
    simp_rw [hq_eq]
    rw [heval_sum terms ht_mem, hsum]
  refine ⟨{ axPolys := axPolys, boolPolys := fun _ => 0, axLen := haxLen, sum_eq_one := hcomb }, ?_⟩
  dsimp only [AlgNSRefutation.deg]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun _ _ => by simp)
  have hqj : axPolys[j.val]'(by rw [haxLen]; exact j.isLt) = qFn j := by dsimp only [axPolys]; simp
  rw [hqj]
  have hj_eq_of : ∀ (a : MvPolynomial (Fin N) R) (hc : a ∈ sys),
      axIdx a = j.val → sys[j.val] = a := fun a ha haxj => by
    have hspec := Classical.choose_spec (List.mem_iff_getElem.mp ha)
    have hid : Classical.choose (List.mem_iff_getElem.mp ha) = j.val := by
      dsimp only [axIdx] at haxj; split_ifs at haxj; exact haxj
    calc sys[j.val] = sys[Classical.choose (List.mem_iff_getElem.mp ha)]'hspec.1 := by
            congr 1; exact hid.symm
      _ = a := hspec.2
  split_ifs with h0
  · exact Nat.zero_le _
  · push Not at h0
    have hq_deg : polyDeg (qFn j) ≤ d - polyDeg sys[j.val] := by
      refine totalDegree_list_sum_le _ _ fun p hp => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      split_ifs with hc
      · have heq : sys[j.val] = t.2 := hj_eq_of t.2 hc.1 hc.2
        rcases ht_deg t ht with ht1 | ht2 | htd
        · rw [ht1]; simp [polyDeg]
        · exact False.elim (h0.2 (heq.trans ht2))
        · rw [heq]; dsimp only [polyDeg] at htd ⊢; omega
      · simp
    have hle_j : polyDeg sys[j.val] ≤ d := by
      have hne_list : (terms.map fun t => if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0).sum ≠ 0 :=
        h0.1
      by_contra hlt
      have hall0 : ∀ p ∈ terms.map (fun t => if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0),
          p = 0 := by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        split_ifs with hc
        · have heq : sys[j.val] = t.2 := hj_eq_of t.2 hc.1 hc.2
          rcases ht_deg t ht with ht1 | ht2 | htd
          · exact ht1
          · exact False.elim (h0.2 (heq.trans ht2))
          · exact False.elim (hlt (by rw [heq]; omega))
        · rfl
      have hsum0 : (terms.map fun t => if t.2 ∈ sys ∧ axIdx t.2 = j.val then t.1 else 0).sum = 0 :=
        List.sum_eq_zero hall0
      exact hne_list hsum0
    omega

private theorem cfiZ2_add_self {N : Nat} (p : MvPolynomial (Fin N) (ZMod 2)) : p + p = 0 := by
  have h : p + p = (2 : ZMod 2) • p := (two_smul (ZMod 2) p).symm
  rw [h, show (2 : ZMod 2) = 0 from rfl, zero_smul]

private theorem cfiZ2_neg_eq {N : Nat} (p : MvPolynomial (Fin N) (ZMod 2)) : -p = p :=
  (eq_neg_of_add_eq_zero_left (cfiZ2_add_self p)).symm

private theorem cfiZ2_sum_filter_compl {N : Nat}
    (g : Fin N → MvPolynomial (Fin (N * N)) (ZMod 2)) (p : Fin N → Bool) :
    ((∑ i : Fin N, g i) - 1) + (((List.finRange N).filter p).map g).sum =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => !p i), g i) + 1 := by
  have hfilt : (((List.finRange N).filter p).map g).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => p i = true), g i := by
    have hmap : ∀ l : List (Fin N), ((l.filter p).map g).sum =
        (l.map fun i => if p i then g i else 0).sum := fun l => by
      induction l with | nil => simp | cons a r ih => cases hpa : p a <;> simp [hpa, ih]
    rw [hmap, list_sum_finRange, Finset.sum_filter]
  have hpart : (∑ i : Fin N, g i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => !p i), g i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => p i = true), g i) := by
    rw [show (Finset.univ.filter (fun i : Fin N => (!p i) = true)) =
        Finset.univ.filter (fun i : Fin N => ¬ (p i = true)) by ext i; cases p i <;> simp]
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hfilt, hpart, sub_eq_add_neg, cfiZ2_neg_eq 1]
  have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin N => p i = true), g i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => p i = true), g i) = 0 := cfiZ2_add_self _
  calc
    ((∑ i ∈ Finset.univ.filter (fun i => !p i), g i) +
        (∑ i ∈ Finset.univ.filter (fun i => p i = true), g i) + 1) +
        (∑ i ∈ Finset.univ.filter (fun i => p i = true), g i)
        = (∑ i ∈ Finset.univ.filter (fun i => !p i), g i) + 1 +
            ((∑ i ∈ Finset.univ.filter (fun i => p i = true), g i) +
             (∑ i ∈ Finset.univ.filter (fun i => p i = true), g i)) := by ring
    _ = _ := by rw [hz, add_zero]

private theorem polyDeg_add_le {R : Type} [CommRing R] {N : Nat}
    (p q : MvPolynomial (Fin N) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_mul_le {R : Type} [CommRing R] {N : Nat}
    (p q : MvPolynomial (Fin N) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_X_le {R : Type} [CommRing R] {N : Nat} (i : Fin N) :
    polyDeg (MvPolynomial.X i : MvPolynomial (Fin N) R) ≤ 1 :=
  totalDegree_X_le_local i

/-- **Berkholz–Grohe (`BG '15` Theorem 2) Degree-`2` `NS_{𝔽₂}` Collapse on Base-Colored CFI:**
for every 3-regular base graph `B : SimpleGraphSpec M` and any charge functions `f₀ f₁` of
opposite global `𝔽₂` parity (`xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁`),
`cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁` admits an explicit algebraic Nullstellensatz
refutation of degree at most `2`. -/
noncomputable def cfi_colored_deg2_ns_f2_refutation {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (hpar : xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁) :
    { π : AlgNSRefutation (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) // π.deg ≤ 2 } := by
  let N := cfiNumV B
  let G₀ := cfiGraph B hreg f₀
  let G₁ := cfiGraph B hreg f₁
  let sys := cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁
  let P := MvPolynomial (Fin (N * N)) (ZMod 2)
  let rowAx (x : Fin N) : P := (∑ y : Fin N, MvPolynomial.X (isoVar N x y)) - 1
  let colAx (y : Fin N) : P := (∑ x : Fin N, MvPolynomial.X (isoVar N x y)) - 1
  let colEx (x y : Fin N) : P := MvPolynomial.X (isoVar N x y)
  let adjAx (x₁ x₂ y₁ y₂ : Fin N) : P :=
    MvPolynomial.X (isoVar N x₁ y₁) * MvPolynomial.X (isoVar N x₂ y₂)
  have hrow_mem : ∀ x, rowAx x ∈ sys := fun x =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)))))
  have hcol_mem : ∀ y, colAx y ∈ sys := fun y =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩)))))
  have hcolor_mem : ∀ x y, cfiColor B x ≠ cfiColor B y → colEx x y ∈ sys := fun x y hne =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, decide_eq_true hne⟩, rfl⟩⟩)
  have hadj_mem : ∀ x₁ x₂ y₁ y₂, G₀.adj x₁ x₂ ≠ G₁.adj y₁ y₂ → adjAx x₁ x₂ y₁ y₂ ∈ sys :=
    fun x₁ x₂ y₁ y₂ hne =>
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨x₁, List.mem_finRange x₁, List.mem_flatMap.mpr ⟨x₂, List.mem_finRange x₂,
          List.mem_flatMap.mpr ⟨y₁, List.mem_finRange y₁, List.mem_map.mpr
            ⟨y₂, List.mem_filter.mpr ⟨List.mem_finRange y₂, decide_eq_true hne⟩, rfl⟩⟩⟩⟩))
  have hrow_deg : ∀ x, polyDeg (rowAx x) ≤ 1 := fun x =>
    le_trans (totalDegree_sub_le_local _ _)
      (max_le (totalDegree_sum_le _ _ 1 fun _ _ => polyDeg_X_le _) (by simp))
  have hcol_deg : ∀ y, polyDeg (colAx y) ≤ 1 := fun y =>
    le_trans (totalDegree_sub_le_local _ _)
      (max_le (totalDegree_sum_le _ _ 1 fun _ _ => polyDeg_X_le _) (by simp))
  have hcolEx_deg : ∀ x y, polyDeg (colEx x y) ≤ 1 := fun x y => polyDeg_X_le _
  have hadj_deg : ∀ x₁ x₂ y₁ y₂, polyDeg (adjAx x₁ x₂ y₁ y₂) ≤ 2 := fun x₁ x₂ y₁ y₂ =>
    le_trans (polyDeg_mul_le _ _) (Nat.add_le_add (polyDeg_X_le _) (polyDeg_X_le _))
  let edgeVar (e : Fin (baseNumE B)) : P :=
    MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e true))
  let edgeGadgetTerms (e : Fin (baseNumE B)) (b₀ b₁ : Bool) (m : P) : List (P × P) :=
    match b₀, b₁ with
    | false, true => []
    | false, false =>
        (m, rowAx (cfiEdge B e false)) ::
          ((List.finRange N).filter (fun y => decide (cfiColor B y ≠ M + e.val))).map fun y =>
            (m, colEx (cfiEdge B e false) y)
    | true, true =>
        (m, colAx (cfiEdge B e true)) ::
          ((List.finRange N).filter (fun x => decide (cfiColor B x ≠ M + e.val))).map fun x =>
            (m, colEx x (cfiEdge B e true))
    | true, false =>
        ((m, rowAx (cfiEdge B e true)) ::
          ((List.finRange N).filter (fun y => decide (cfiColor B y ≠ M + e.val))).map fun y =>
            (m, colEx (cfiEdge B e true) y)) ++
        ((m, colAx (cfiEdge B e true)) ::
          ((List.finRange N).filter (fun x => decide (cfiColor B x ≠ M + e.val))).map fun x =>
            (m, colEx x (cfiEdge B e true)))
  have hedgeGadget_spec : ∀ (e : Fin (baseNumE B)) (b₀ b₁ : Bool) (m : P), polyDeg m ≤ 1 →
      (∀ t ∈ edgeGadgetTerms e b₀ b₁ m, t.2 ∈ sys) ∧
      (∀ t ∈ edgeGadgetTerms e b₀ b₁ m, t.1 = 0 ∨ t.2 = 0 ∨ polyDeg t.1 + polyDeg t.2 ≤ 2) ∧
      ((edgeGadgetTerms e b₀ b₁ m).map fun t => t.1 * t.2).sum =
        m * (MvPolynomial.X (isoVar N (cfiEdge B e b₀) (cfiEdge B e b₁)) + edgeVar e +
          (if b₀ = b₁ then 1 else 0)) := by
    intro e b₀ b₁ m hm
    have hrow_filt : ∀ b : Bool,
        rowAx (cfiEdge B e b) +
          (((List.finRange N).filter (fun y => decide (cfiColor B y ≠ M + e.val))).map
            (colEx (cfiEdge B e b))).sum =
        MvPolynomial.X (isoVar N (cfiEdge B e b) (cfiEdge B e false)) +
          MvPolynomial.X (isoVar N (cfiEdge B e b) (cfiEdge B e true)) + 1 := by
      intro b
      dsimp only [rowAx, colEx]
      rw [cfiZ2_sum_filter_compl]
      have hpair : Finset.univ.filter (fun y : Fin N => !decide (cfiColor B y ≠ M + e.val)) =
          {cfiEdge B e false, cfiEdge B e true} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, ne_eq, not_not, cfiColor_eq_edge_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨bb, h⟩ => by cases bb <;> simp [h], fun h => by
          rcases h with rfl | rfl; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩⟩
      have hne_ft : cfiEdge B e false ≠ cfiEdge B e true := fun h => by
        have := congrArg Fin.val h; dsimp only [cfiEdge] at this
        simp only [↓reduceIte, Bool.false_eq_true] at this; omega
      rw [hpair, Finset.sum_pair hne_ft]
    have hcol_filt : ∀ b : Bool,
        colAx (cfiEdge B e b) +
          (((List.finRange N).filter (fun x => decide (cfiColor B x ≠ M + e.val))).map
            (fun x => colEx x (cfiEdge B e b))).sum =
        MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e b)) +
          MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e b)) + 1 := by
      intro b
      dsimp only [colAx, colEx]
      rw [cfiZ2_sum_filter_compl]
      have hpair : Finset.univ.filter (fun x : Fin N => !decide (cfiColor B x ≠ M + e.val)) =
          {cfiEdge B e false, cfiEdge B e true} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, ne_eq, not_not, cfiColor_eq_edge_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨bb, h⟩ => by cases bb <;> simp [h], fun h => by
          rcases h with rfl | rfl; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩⟩
      have hne_ft : cfiEdge B e false ≠ cfiEdge B e true := fun h => by
        have := congrArg Fin.val h; dsimp only [cfiEdge] at this
        simp only [↓reduceIte, Bool.false_eq_true] at this; omega
      rw [hpair, Finset.sum_pair hne_ft]
    have hmul_row : ∀ b : Bool,
        (((m, rowAx (cfiEdge B e b)) ::
          ((List.finRange N).filter (fun y => decide (cfiColor B y ≠ M + e.val))).map fun y =>
            (m, colEx (cfiEdge B e b) y)).map fun t => t.1 * t.2).sum =
        m * (MvPolynomial.X (isoVar N (cfiEdge B e b) (cfiEdge B e false)) +
          MvPolynomial.X (isoVar N (cfiEdge B e b) (cfiEdge B e true)) + 1) := by
      intro b
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hfac : ∀ l : List (Fin N),
          (l.map fun y => m * colEx (cfiEdge B e b) y).sum =
            m * (l.map (colEx (cfiEdge B e b))).sum := fun l => by
        induction l with | nil => simp | cons a rest ih => simp [ih, mul_add]
      rw [hfac, ← mul_add, hrow_filt b]
    have hmul_col : ∀ b : Bool,
        (((m, colAx (cfiEdge B e b)) ::
          ((List.finRange N).filter (fun x => decide (cfiColor B x ≠ M + e.val))).map fun x =>
            (m, colEx x (cfiEdge B e b))).map fun t => t.1 * t.2).sum =
        m * (MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e b)) +
          MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e b)) + 1) := by
      intro b
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hfac : ∀ l : List (Fin N),
          (l.map fun x => m * colEx x (cfiEdge B e b)).sum =
            m * (l.map fun x => colEx x (cfiEdge B e b)).sum := fun l => by
        induction l with | nil => simp | cons a rest ih => simp [ih, mul_add]
      rw [hfac, ← mul_add, hcol_filt b]
    cases b₀ with
    | false =>
      cases b₁ with
      | false =>
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hrow_mem _
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht'
            exact hcolor_mem _ _ (by rw [cfiColor_edge]; exact (of_decide_eq_true (List.mem_filter.mp hy).2).symm)
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · right; right; exact Nat.add_le_add hm (hrow_deg _)
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht'
            right; right; exact Nat.add_le_add hm (hcolEx_deg _ _)
        · dsimp only [edgeGadgetTerms, edgeVar]
          rw [hmul_row false]
          simp only [↓reduceIte]
      | true =>
        refine ⟨fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h), ?_⟩
        dsimp only [edgeGadgetTerms, edgeVar]
        simp only [List.map_nil, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [cfiZ2_add_self, mul_zero]
    | true =>
      cases b₁ with
      | false =>
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_append.mp ht with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact hrow_mem _
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1'
              exact hcolor_mem _ _ (by rw [cfiColor_edge]; exact (of_decide_eq_true (List.mem_filter.mp hy).2).symm)
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hcol_mem _
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2'
              exact hcolor_mem _ _ (by rw [cfiColor_edge]; exact of_decide_eq_true (List.mem_filter.mp hx).2)
        · intro t ht
          rcases List.mem_append.mp ht with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · right; right; exact Nat.add_le_add hm (hrow_deg _)
            · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1'
              right; right; exact Nat.add_le_add hm (hcolEx_deg _ _)
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · right; right; exact Nat.add_le_add hm (hcol_deg _)
            · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h2'
              right; right; exact Nat.add_le_add hm (hcolEx_deg _ _)
        · dsimp only [edgeGadgetTerms, edgeVar]
          rw [List.map_append, List.sum_append, hmul_row true, hmul_col true]
          simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
          have h11 : MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true)) +
              MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true)) = (0 : P) := cfiZ2_add_self _
          have h12 : (1 : P) + 1 = 0 := cfiZ2_add_self 1
          calc
            m * (MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e false)) +
                MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true)) + 1) +
              m * (MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e true)) +
                MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true)) + 1)
                = m * (MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e false)) +
                    MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e true)) +
                    ((MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true)) +
                      MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e true))) + (1 + 1))) := by ring
            _ = m * (MvPolynomial.X (isoVar N (cfiEdge B e true) (cfiEdge B e false)) +
                    MvPolynomial.X (isoVar N (cfiEdge B e false) (cfiEdge B e true))) := by
                  rw [h11, h12, add_zero, add_zero]
      | true =>
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hcol_mem _
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
            exact hcolor_mem _ _ (by rw [cfiColor_edge]; exact of_decide_eq_true (List.mem_filter.mp hx).2)
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · right; right; exact Nat.add_le_add hm (hcol_deg _)
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht'
            right; right; exact Nat.add_le_add hm (hcolEx_deg _ _)
        · dsimp only [edgeGadgetTerms, edgeVar]
          rw [hmul_col true]
          simp only [↓reduceIte]
          ring
  let stepTerms (v : Fin M) (c' : Fin 4) (t : Fin 3) : List (P × P) :=
    let e := incEdge3 B hreg v t
    let b₀ := cfiBit f₀ v ⟨0, by decide⟩ t
    let b₁ := cfiBit f₁ v c' t
    let xv : P := MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c'))
    (1, adjAx (cfiVtx B v ⟨0, by decide⟩) (cfiEdge B e b₀) (cfiVtx B v c') (cfiEdge B e (!b₁))) ::
      edgeGadgetTerms e b₀ (!b₁) xv
  have hstep_spec : ∀ v c' t,
      (∀ p ∈ stepTerms v c' t, p.2 ∈ sys) ∧
      (∀ p ∈ stepTerms v c' t, p.1 = 0 ∨ p.2 = 0 ∨ polyDeg p.1 + polyDeg p.2 ≤ 2) ∧
      ((stepTerms v c' t).map fun p => p.1 * p.2).sum =
        MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
          (edgeVar (incEdge3 B hreg v t) +
            (if cfiBit f₀ v ⟨0, by decide⟩ t ≠ cfiBit f₁ v c' t then 1 else 0)) := by
    intro v c' t
    let e := incEdge3 B hreg v t
    let b₀ := cfiBit f₀ v ⟨0, by decide⟩ t
    let b₁ := cfiBit f₁ v c' t
    let xv : P := MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c'))
    have hdeg_xv : polyDeg xv ≤ 1 := polyDeg_X_le _
    have hs := hedgeGadget_spec e b₀ (!b₁) xv hdeg_xv
    have hadj_ne : G₀.adj (cfiVtx B v ⟨0, by decide⟩) (cfiEdge B e b₀) ≠
        G₁.adj (cfiVtx B v c') (cfiEdge B e (!b₁)) := by
      dsimp only [G₀, G₁, b₀, b₁]
      rw [cfiGraph_adj_vtx_edge, cfiGraph_adj_vtx_edge]
      dsimp only [cfiVtxEdgeAdj]
      rw [incEdgeIdx_incEdge3 B hreg v t]
      dsimp only
      cases cfiBit f₀ v ⟨0, by decide⟩ t <;> cases cfiBit f₁ v c' t <;> simp
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hadj_mem _ _ _ _ hadj_ne
      · exact hs.1 p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · right; right; exact le_trans (by simp [polyDeg]; exact hadj_deg _ _ _ _) le_rfl
      · exact hs.2.1 p hp'
    · dsimp only [stepTerms]
      rw [List.map_cons, List.sum_cons, one_mul, hs.2.2]
      have heq_if : (if b₀ = !b₁ then (1 : P) else 0) = if b₀ ≠ b₁ then 1 else 0 := by
        cases b₀ <;> cases b₁ <;> simp
      dsimp only [adjAx, xv]
      rw [heq_if]
      have hxx : MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
          MvPolynomial.X (isoVar N (cfiEdge B e b₀) (cfiEdge B e (!b₁))) +
          MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
            (MvPolynomial.X (isoVar N (cfiEdge B e b₀) (cfiEdge B e (!b₁))) + edgeVar e +
              (if b₀ ≠ b₁ then 1 else 0)) =
          MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
            (edgeVar e + (if b₀ ≠ b₁ then 1 else 0)) +
            (MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
              MvPolynomial.X (isoVar N (cfiEdge B e b₀) (cfiEdge B e (!b₁))) +
             MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
              MvPolynomial.X (isoVar N (cfiEdge B e b₀) (cfiEdge B e (!b₁)))) := by ring
      rw [hxx, cfiZ2_add_self, add_zero]
  let vtxSumVar (v : Fin M) : P :=
    ∑ c' : Fin 4, MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c'))
  let vtxRowTerms (v : Fin M) (m : P) : List (P × P) :=
    (m, rowAx (cfiVtx B v ⟨0, by decide⟩)) ::
      ((List.finRange N).filter (fun y => decide (cfiColor B y ≠ v.val))).map fun y =>
        (m, colEx (cfiVtx B v ⟨0, by decide⟩) y)
  have hvtxRow_spec : ∀ (v : Fin M) (m : P), polyDeg m ≤ 1 →
      (∀ t ∈ vtxRowTerms v m, t.2 ∈ sys) ∧
      (∀ t ∈ vtxRowTerms v m, t.1 = 0 ∨ t.2 = 0 ∨ polyDeg t.1 + polyDeg t.2 ≤ 2) ∧
      ((vtxRowTerms v m).map fun t => t.1 * t.2).sum = m * (vtxSumVar v + 1) := by
    intro v m hm
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hrow_mem _
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht'
        exact hcolor_mem _ _ (by rw [cfiColor_vtx]; exact (of_decide_eq_true (List.mem_filter.mp hy).2).symm)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · right; right; exact Nat.add_le_add hm (hrow_deg _)
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht'
        right; right; exact Nat.add_le_add hm (hcolEx_deg _ _)
    · dsimp only [vtxRowTerms]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hfac : ∀ (x0 : Fin N) (l : List (Fin N)), (l.map fun y => m * colEx x0 y).sum =
          m * (l.map fun y => colEx x0 y).sum := fun x0 l => by
        induction l with | nil => simp | cons a rest ih => simp [ih, mul_add]
      rw [hfac, ← mul_add]
      congr 1
      dsimp only [rowAx, colEx, vtxSumVar]
      rw [cfiZ2_sum_filter_compl]
      congr 1
      refine Finset.sum_bij (fun y _ => ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ he
        have hcy1 : cfiColor B y₁ = v.val := by simpa using (Finset.mem_filter.mp hy₁).2
        have hcy2 : cfiColor B y₂ = v.val := by simpa using (Finset.mem_filter.mp hy₂).2
        obtain ⟨c₁, hc₁⟩ := (cfiColor_eq_vtx_iff B v y₁).mp hcy1
        obtain ⟨c₂, hc₂⟩ := (cfiColor_eq_vtx_iff B v y₂).mp hcy2
        have hcv : c₁.val = c₂.val := by
          have := congrArg Fin.val he; subst hc₁; subst hc₂; dsimp only [cfiVtx] at this; omega
        rw [hc₁, hc₂, Fin.ext hcv]
      · intro c' _
        refine ⟨cfiVtx B v c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [cfiColor_vtx]⟩, Fin.ext (by dsimp only [cfiVtx]; omega)⟩
      · intro y hy
        have hcy : cfiColor B y = v.val := by simpa using (Finset.mem_filter.mp hy).2
        obtain ⟨c', rfl⟩ := (cfiColor_eq_vtx_iff B v y).mp hcy
        congr 2; exact Fin.ext (by dsimp only [cfiVtx]; omega)
  let vtxTerms (v : Fin M) : List (P × P) :=
    vtxRowTerms v (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) ++
      ((List.finRange 4).flatMap fun c' => (List.finRange 3).flatMap fun t => stepTerms v c' t) ++
      (if f₀ v ≠ f₁ v then vtxRowTerms v 1 else [])
  have hvtx_spec : ∀ v : Fin M,
      (∀ t ∈ vtxTerms v, t.2 ∈ sys) ∧
      (∀ t ∈ vtxTerms v, t.1 = 0 ∨ t.2 = 0 ∨ polyDeg t.1 + polyDeg t.2 ≤ 2) ∧
      ((vtxTerms v).map fun t => t.1 * t.2).sum =
        (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) + (if f₀ v ≠ f₁ v then 1 else 0) := by
    intro v
    have hm_edge : polyDeg (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) ≤ 1 :=
      totalDegree_sum_le _ _ 1 fun _ _ => polyDeg_X_le _
    have hm_one : polyDeg (1 : P) ≤ 1 := by simp [polyDeg]
    have hvr := hvtxRow_spec v _ hm_edge
    have hvr1 := hvtxRow_spec v 1 hm_one
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hvr.1 p h1
        · obtain ⟨c', _, hm1⟩ := List.mem_flatMap.mp h2
          obtain ⟨t, _, hp'⟩ := List.mem_flatMap.mp hm1
          exact (hstep_spec v c' t).1 p hp'
      · split_ifs at h3
        · exact hvr1.1 p h3
        · cases h3
    · intro p hp
      rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hvr.2.1 p h1
        · obtain ⟨c', _, hm1⟩ := List.mem_flatMap.mp h2
          obtain ⟨t, _, hp'⟩ := List.mem_flatMap.mp hm1
          exact (hstep_spec v c' t).2.1 p hp'
      · split_ifs at h3
        · exact hvr1.2.1 p h3
        · cases h3
    · dsimp only [vtxTerms]
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hvr.2.2]
      have hflat : ((((List.finRange 4).flatMap fun c' =>
            (List.finRange 3).flatMap fun t => stepTerms v c' t).map fun p => p.1 * p.2).sum) =
          vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
            vtxSumVar v * (if f₀ v ≠ f₁ v then 1 else 0) := by
        rw [list_sum_map_flatMap, list_sum_finRange]
        have hc_eq : ∀ c' : Fin 4,
            ((((List.finRange 3).flatMap fun t => stepTerms v c' t).map fun p => p.1 * p.2).sum) =
            MvPolynomial.X (isoVar N (cfiVtx B v ⟨0, by decide⟩) (cfiVtx B v c')) *
              ((∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
                (if f₀ v ≠ f₁ v then 1 else 0)) := by
          intro c'
          rw [list_sum_map_flatMap, list_sum_finRange]
          simp_rw [(hstep_spec v c' _).2.2]
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 2
          have hraw : ∀ (fv0 fv1 : Bool) (cc : Fin 4),
              (∑ t : Fin 3,
                (if cfiBit (fun _ : Fin 1 => fv0) ⟨0, by decide⟩ ⟨0, by decide⟩ t ≠
                    cfiBit (fun _ : Fin 1 => fv1) ⟨0, by decide⟩ cc t then (1 : ZMod 2) else 0)) =
                if fv0 ≠ fv1 then 1 else 0 := by
            intro fv0 fv1 cc; cases fv0 <;> cases fv1 <;> fin_cases cc <;> decide
          have hbit_eq : ∀ (g : Fin M → Bool) (cc : Fin 4) (t : Fin 3),
              cfiBit g v cc t = cfiBit (fun _ : Fin 1 => g v) ⟨0, by decide⟩ cc t := fun _ _ _ => rfl
          have h01 : (∑ t : Fin 3,
              (if cfiBit f₀ v ⟨0, by decide⟩ t ≠ cfiBit f₁ v c' t then (1 : ZMod 2) else 0)) =
              if f₀ v ≠ f₁ v then 1 else 0 := by
            simp_rw [hbit_eq]; exact hraw (f₀ v) (f₁ v) c'
          have hsumC : (∑ t : Fin 3,
              (if cfiBit f₀ v ⟨0, by decide⟩ t ≠ cfiBit f₁ v c' t then (1 : P) else 0)) =
              MvPolynomial.C (∑ t : Fin 3,
                (if cfiBit f₀ v ⟨0, by decide⟩ t ≠ cfiBit f₁ v c' t then (1 : ZMod 2) else 0)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
          rw [hsumC, h01]; split_ifs <;> simp
        simp_rw [hc_eq, ← Finset.sum_mul]
        dsimp only [vtxSumVar]
        ring
      rw [hflat]
      split_ifs
      · rw [hvr1.2.2, one_mul]
        have hv2 : vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
            vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) = 0 := cfiZ2_add_self _
        have hv1 : vtxSumVar v * 1 + vtxSumVar v = 0 := by rw [mul_one]; exact cfiZ2_add_self _
        calc
          (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) * (vtxSumVar v + 1) +
              (vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) + vtxSumVar v * 1) +
              (vtxSumVar v + 1)
              = (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) + 1 +
                  ((vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
                    vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t))) +
                   (vtxSumVar v * 1 + vtxSumVar v)) := by ring
          _ = _ := by rw [hv2, hv1, add_zero, add_zero]
      · simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
        have hv2 : vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
            vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) = 0 := cfiZ2_add_self _
        calc
          (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) * (vtxSumVar v + 1) +
              vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t))
              = (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
                  (vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) +
                    vtxSumVar v * (∑ t : Fin 3, edgeVar (incEdge3 B hreg v t))) := by ring
          _ = _ := by rw [hv2, add_zero]
  let allTerms := (List.finRange M).flatMap vtxTerms
  refine algNS_of_comb_list sys 2 allTerms ?_ ?_ ?_
  · intro t ht
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ht
    exact (hvtx_spec v).1 t hv
  · intro t ht
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ht
    exact (hvtx_spec v).2.1 t hv
  · dsimp only [allTerms]
    rw [list_sum_map_flatMap, list_sum_finRange,
      Finset.sum_congr rfl (fun v _ => (hvtx_spec v).2.2), Finset.sum_add_distrib]
    have hedges0 : (∑ v : Fin M, ∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) = 0 := by
      have hexp : ∀ v t, edgeVar (incEdge3 B hreg v t) =
          ∑ e : Fin (baseNumE B), if incEdge3 B hreg v t = e then edgeVar e else 0 := by
        intro v t
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_univ]
      have hcomm : (∑ v : Fin M, ∑ t : Fin 3, edgeVar (incEdge3 B hreg v t)) =
          ∑ e : Fin (baseNumE B), ∑ v : Fin M, ∑ t : Fin 3,
            if incEdge3 B hreg v t = e then edgeVar e else 0 := by
        calc
          (∑ v : Fin M, ∑ t : Fin 3, edgeVar (incEdge3 B hreg v t))
              = ∑ v : Fin M, ∑ t : Fin 3,
                  ∑ e : Fin (baseNumE B), if incEdge3 B hreg v t = e then edgeVar e else 0 := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => hexp v t
          _ = ∑ v : Fin M, ∑ e : Fin (baseNumE B), ∑ t : Fin 3,
                if incEdge3 B hreg v t = e then edgeVar e else 0 := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_eq_zero fun e _ => ?_
      let ep := edgeEndpoints B e
      have hep_ne : ep.1 ≠ ep.2 := fun h => by
        have hlt := (edgeEndpoints_valid B e).1
        dsimp only [ep] at h; rw [h] at hlt; omega
      have hterm_v : ∀ v : Fin M,
          (∑ t : Fin 3, if incEdge3 B hreg v t = e then edgeVar e else 0) =
          if v = ep.1 ∨ v = ep.2 then edgeVar e else 0 := by
        intro v
        by_cases hv : v = ep.1 ∨ v = ep.2
        · simp only [hv, ↓reduceIte]
          have his : (incEdgeIdx B hreg v e).isSome = true :=
            (incEdgeIdx_isSome_iff B hreg v e).mpr (hv.imp Eq.symm Eq.symm)
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
          have heq0 : incEdge3 B hreg v t₀ = e := incEdge3_of_incEdgeIdx B hreg ht₀
          rw [Finset.sum_eq_single t₀]
          · simp [heq0]
          · intro t _ hne
            have hne' : incEdge3 B hreg v t ≠ e := fun h => by
              have h1 := incEdgeIdx_incEdge3 B hreg v t
              rw [h, ht₀] at h1
              exact hne (Option.some.inj h1).symm
            simp [hne']
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hne' : incEdge3 B hreg v t ≠ e := fun h => by
            have h1 := incEdgeIdx_incEdge3 B hreg v t
            rw [h] at h1
            have his : (incEdgeIdx B hreg v e).isSome = true := by rw [h1]; rfl
            exact hv (((incEdgeIdx_isSome_iff B hreg v e).mp his).imp Eq.symm Eq.symm)
          simp [hne']
      simp_rw [hterm_v]
      have hsplit : (∑ v : Fin M, if v = ep.1 ∨ v = ep.2 then edgeVar e else 0) =
          (∑ v : Fin M, if v = ep.1 then edgeVar e else 0) +
          (∑ v : Fin M, if v = ep.2 then edgeVar e else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : v = ep.1 <;> by_cases h2 : v = ep.2
        · exact False.elim (hep_ne (h1.symm.trans h2))
        · simp [h1, h2, hep_ne]
        · simp [h1, h2, hep_ne.symm]
        · simp [h1, h2]
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _))),
        ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _))), cfiZ2_add_self]
    have hpar_sum : (∑ v : Fin M, (if f₀ v ≠ f₁ v then (1 : P) else 0)) = 1 := by
      have h11 : (1 : P) + 1 = 0 := cfiZ2_add_self 1
      have hnil : ∀ f : Fin M → Bool,
          AtseriasManevaCFISheraliAdamsLowerBound.xorList ([] : List (Fin M)) f = false :=
        fun _ => rfl
      have hcons : ∀ (v : Fin M) (rest : List (Fin M)) (f : Fin M → Bool),
          AtseriasManevaCFISheraliAdamsLowerBound.xorList (v :: rest) f =
            xor (f v) (AtseriasManevaCFISheraliAdamsLowerBound.xorList rest f) :=
        fun _ _ _ => rfl
      have hxor : ∀ (l : List (Fin M)), l.Nodup →
          (∑ v ∈ l.toFinset, (if f₀ v ≠ f₁ v then (1 : P) else 0)) =
          if AtseriasManevaCFISheraliAdamsLowerBound.xorList l f₀ ≠
              AtseriasManevaCFISheraliAdamsLowerBound.xorList l f₁ then 1 else 0 := by
        intro l hnd
        induction l with
        | nil => simp [hnil]
        | cons v rest ih =>
            obtain ⟨hv, hrest⟩ := List.nodup_cons.mp hnd
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using hv), ih hrest, hcons, hcons]
            cases f₀ v <;> cases f₁ v <;>
              cases AtseriasManevaCFISheraliAdamsLowerBound.xorList rest f₀ <;>
              cases AtseriasManevaCFISheraliAdamsLowerBound.xorList rest f₁ <;>
              simp [h11]
      have h := hxor (List.finRange M) (List.nodup_finRange M)
      rw [show (List.finRange M).toFinset = Finset.univ by ext v; simp [List.mem_finRange]] at h
      rw [h, ite_eq_left_iff.mpr (fun hne => False.elim (hne hpar))]
    rw [hedges0, zero_add, hpar_sum]

/-- Degree-`2` `PCProof` over `ZMod 2` compiled from `cfi_colored_deg2_ns_f2_refutation`. -/
noncomputable def cfi_colored_deg2_pc_f2_refutation {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (hpar : xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁) :
    { π : PCProof (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) // π.deg ≤ 2 } :=
  let πns := cfi_colored_deg2_ns_f2_refutation B hreg f₀ f₁ hpar
  let πpc := algNS_to_pcProof_deg_le πns.1
  ⟨πpc.1, le_trans πpc.2 πns.2⟩

/-- Explicit color-preserving bijective `k`-pebble winning strategy for Duplicator on `(G, cG)` and
`(H, cH)`: every reachable pebble configuration is a partial isomorphism and maps each vertex `x`
to a vertex `y` of equal color `cG x = cH y`. -/
structure ColoredBijPebbleStrategy {N : Nat} (G H : SimpleGraphSpec N)
    (cG cH : Fin N → Nat) (k : Nat) where
  -- Reachable winning pebble configurations.
  Win : PebbleConfig N k → Prop
  -- The empty configuration is winning.
  start_win : Win (emptyConfig N k)
  -- Every winning configuration is a partial isomorphism.
  win_partialIso : ∀ cfg, Win cfg → isPartialIso G H cfg = true
  -- Every winning configuration preserves colors.
  win_color : ∀ cfg, Win cfg → ∀ j : Fin k, ∀ x y : Fin N, cfg j = some (x, y) → cG x = cH y
  -- Duplicator bijection response at every round and pebble slot.
  win_step : ∀ cfg, Win cfg → ∀ i : Fin k, ∃ f : FinBij N,
    ∀ u : Fin N, Win (setPebble cfg i (some (u, f.toFun u)))

/-- Existence of a color-preserving bijective `k`-pebble winning strategy for Duplicator. -/
def ColoredDuplicatorWinsBijPebble {N : Nat} (G H : SimpleGraphSpec N)
    (cG cH : Fin N → Nat) (k : Nat) : Prop :=
  Nonempty (ColoredBijPebbleStrategy G H cG cH k)

/-- Any `ColoredDuplicatorWinsBijPebble` strategy induces an uncolored `DuplicatorWinsBijPebble`. -/
theorem ColoredDuplicatorWinsBijPebble.toUncolored {N : Nat} {G H : SimpleGraphSpec N}
    {cG cH : Fin N → Nat} {k : Nat}
    (h : ColoredDuplicatorWinsBijPebble G H cG cH k) :
    DuplicatorWinsBijPebble G H k := by
  obtain ⟨S⟩ := h
  exact ⟨⟨S.Win, S.start_win, S.win_partialIso, S.win_step⟩⟩

/-- **Robber-Escape Colored Bijective `k`-Pebble Strategy on CFI Graphs:**
whenever `B` is 3-regular and satisfies `HasGiantEscape B v₀ k`, Duplicator wins the
**base-colored** bijective `k`-pebble game on `(cfiGraph B hreg allFalse, cfiGraph B hreg (delta v₀))`. -/
theorem cfiGraph_colored_bijPebble_win_of_giantEscape {M k : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v₀ : Fin M)
    (hes : HasGiantEscape B v₀ k) :
    ColoredDuplicatorWinsBijPebble (cfiGraph B hreg (allFalseCharge M))
      (cfiGraph B hreg (deltaCharge v₀)) (cfiColor B) (cfiColor B) k := by
  have hflip_color : ∀ (F : Fin (baseNumE B) → Bool) (x : Fin (cfiNumV B)),
      cfiColor B x = cfiColor B (edgeFlipFun B hreg F x) := fun F x => by
    by_cases hx : x.val < 4 * M
    · rw [cfiVtx_decode B x hx, edgeFlipFun_vtx, cfiColor_vtx, cfiColor_vtx]
    · rw [cfiEdge_decode B x hx, edgeFlipFun_edge, cfiColor_edge, cfiColor_edge]
  refine ⟨{
    Win := fun cfg =>
      ∃ (r : Fin M) (F : Fin (baseNumE B) → Bool),
        hes.InGiant (cfiOcc B cfg) r ∧
        (∀ v : Fin M, edgeBoundary B hreg F v = xor (deltaCharge v₀ v) (deltaCharge r v)) ∧
        (∀ j : Fin k, ∀ x y : Fin (cfiNumV B), cfg j = some (x, y) → y = edgeFlipFun B hreg F x)
    start_win := by
      refine ⟨v₀, fun _ => false, ?_, ?_, fun _ _ _ h => by cases h⟩
      · have hemp : cfiOcc B (emptyConfig (cfiNumV B) k) = ∅ := by
          ext v; simp [cfiOcc, emptyConfig]
        rw [hemp]; exact hes.start_giant
      · intro v; dsimp only [edgeBoundary, deltaCharge]; cases decide (v = v₀) <;> decide
    win_partialIso := fun cfg ⟨r, F, hr_g, hbd, hmap⟩ => by
      rw [isPartialIso_eq_true_iff]
      intro i j u₁ v₁ u₂ v₂ hi hj
      have hv1 := hmap i u₁ v₁ hi; have hv2 := hmap j u₂ v₂ hj
      subst hv1; subst hv2
      have hr_nin : r ∉ cfiOcc B cfg := hes.not_mem_forbidden _ _ hr_g
      have hr1 : r ∉ cfiProj B u₁ := fun hm =>
        hr_nin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hi]; exact hm⟩)
      have hr2 : r ∉ cfiProj B u₂ := fun hm =>
        hr_nin (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [hj]; exact hm⟩)
      refine ⟨⟨fun h => congrArg (edgeFlipFun B hreg F) h, fun h => ?_⟩,
        edgeFlipFun_preserves_adj B hreg v₀ r F hbd hr1 hr2⟩
      have := congrArg (edgeFlipFun B hreg F) h
      rwa [edgeFlipFun_invol, edgeFlipFun_invol] at this
    win_color := fun cfg ⟨_, F, _, _, hmap⟩ j x y hj => by
      rw [hmap j x y hj]; exact hflip_color F x
    win_step := fun cfg ⟨r, F, hr_g, hbd, hmap⟩ i => by
      let cfg' := setPebble cfg i none
      let S' := cfiOcc B cfg'
      have hS'_sub : S' ⊆ cfiOcc B cfg := fun v hv => by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
        dsimp only [cfg', setPebble] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
        · simp only [hji, ↓reduceIte] at hj; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hS'_card : S'.card ≤ 2 * (k - 1) := by
        have hsub : S' ⊆ (Finset.univ.erase i).biUnion fun j : Fin k =>
            match cfg j with | none => ∅ | some p => cfiProj B p.1 := fun v hv => by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
          dsimp only [cfg', setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
          · simp only [hji, ↓reduceIte] at hj
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩
        have h3 : (∑ j ∈ Finset.univ.erase i,
            (match cfg j with | none => ∅ | some p => cfiProj B p.1).card) ≤
            ∑ _j ∈ Finset.univ.erase i, 2 := Finset.sum_le_sum fun j _ => by
          cases cfg j with | none => simp | some p => exact cfiProj_card_le_two B p.1
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at h3
        have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        omega
      have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      have hr_S' : hes.InGiant S' r := hes.antitone S' (cfiOcc B cfg) r hS'_sub hr_g
      have hflip_agree : ∀ (P : Fin (baseNumE B) → Bool) (x : Fin (cfiNumV B)),
          (∀ e, P e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') →
          cfiProj B x ⊆ S' →
          edgeFlipFun B hreg (fun e => xor (F e) (P e)) x = edgeFlipFun B hreg F x := by
        intro P x hPsupp hxS
        by_cases hxl : x.val < 4 * M
        · let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          have hxd : x = cfiVtx B v ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩ := cfiVtx_decode B x hxl
          rw [hxd, cfiProj_vtx] at hxS; rw [hxd, edgeFlipFun_vtx, edgeFlipFun_vtx]
          have hvS : v ∈ S' := hxS (Finset.mem_singleton_self _)
          have hP_false : ∀ t : Fin 3, P (incEdge3 B hreg v t) = false := fun t => by
            cases hp : P (incEdge3 B hreg v t) with
            | false => rfl
            | true =>
                obtain ⟨h1, h2⟩ := hPsupp _ hp
                rcases (incEdgeIdx_isSome_iff B hreg v (incEdge3 B hreg v t)).mp
                    (by rw [incEdgeIdx_incEdge3]; rfl) with h1' | h2'
                · exact False.elim (h1 (h1'.symm ▸ hvS))
                · exact False.elim (h2 (h2'.symm ▸ hvS))
          dsimp only [flipCode]
          rw [hP_false ⟨0, by decide⟩, hP_false ⟨1, by decide⟩, Bool.xor_false, Bool.xor_false]
        · let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
            have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
          have hxd : x = cfiEdge B e (decide ((x.val - 4 * M) % 2 = 1)) := cfiEdge_decode B x hxl
          rw [hxd, cfiProj_edge] at hxS; rw [hxd, edgeFlipFun_edge, edgeFlipFun_edge]
          have h1S : (edgeEndpoints B e).1 ∈ S' := hxS (Finset.mem_insert_self _ _)
          have hP_false : P e = false := by
            cases hp : P e with | false => rfl | true => exact False.elim ((hPsupp _ hp).1 h1S)
          rw [hP_false, Bool.xor_false]
      have hbd_xor : ∀ (P : Fin (baseNumE B) → Bool) (r' : Fin M),
          (∀ v : Fin M, edgeBoundary B hreg P v = xor (decide (v = r)) (decide (v = r'))) →
          ∀ v : Fin M, edgeBoundary B hreg (fun e => xor (F e) (P e)) v =
            xor (deltaCharge v₀ v) (deltaCharge r' v) := fun P r' hPbd v => by
        have hsplit : edgeBoundary B hreg (fun e => xor (F e) (P e)) v =
            xor (edgeBoundary B hreg F v) (edgeBoundary B hreg P v) := by
          dsimp only [edgeBoundary]
          cases F (incEdge3 B hreg v ⟨0, by decide⟩) <;>
          cases F (incEdge3 B hreg v ⟨1, by decide⟩) <;>
          cases F (incEdge3 B hreg v ⟨2, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨0, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨1, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨2, by decide⟩) <;> rfl
        rw [hsplit, hbd v, hPbd v]; dsimp only [deltaCharge]
        cases decide (v = v₀) <;> cases decide (v = r) <;> cases decide (v = r') <;> rfl
      have hstep_ex : ∀ T : Finset (Fin M), T.card ≤ 2 → ∃ r' : Fin M, ∃ P : Fin (baseNumE B) → Bool,
          hes.InGiant (S' ∪ T) r' ∧
          (∀ e, P e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg P w = xor (decide (w = r)) (decide (w = r'))) := fun T hT => by
        have hcard : (S' ∪ T).card ≤ 2 * k := by
          have := Finset.card_union_le S' T; omega
        obtain ⟨r', hr', hreach⟩ := hes.escape S' (S' ∪ T) r Finset.subset_union_left hcard hr_S'
        obtain ⟨P, hPs, hPbd⟩ := path_edge_indicator B hreg S' hreach
        exact ⟨r', P, hr', hPs, hPbd⟩
      let rV : Fin M → Fin M := fun v => Classical.choose (hstep_ex {v} (by simp))
      let pV : Fin M → (Fin (baseNumE B) → Bool) := fun v =>
        Classical.choose (Classical.choose_spec (hstep_ex {v} (by simp)))
      have hpV_spec : ∀ v, hes.InGiant (S' ∪ {v}) (rV v) ∧
          (∀ e, pV v e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg (pV v) w = xor (decide (w = r)) (decide (w = rV v))) :=
        fun v => Classical.choose_spec (Classical.choose_spec (hstep_ex {v} (by simp)))
      let rE : Fin (baseNumE B) → Fin M := fun e =>
        Classical.choose (hstep_ex {(edgeEndpoints B e).1, (edgeEndpoints B e).2} Finset.card_le_two)
      let pE : Fin (baseNumE B) → (Fin (baseNumE B) → Bool) := fun e =>
        Classical.choose (Classical.choose_spec
          (hstep_ex {(edgeEndpoints B e).1, (edgeEndpoints B e).2} Finset.card_le_two))
      have hpE_spec : ∀ e, hes.InGiant (S' ∪ {(edgeEndpoints B e).1, (edgeEndpoints B e).2}) (rE e) ∧
          (∀ e', pE e e' = true → (edgeEndpoints B e').1 ∉ S' ∧ (edgeEndpoints B e').2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg (pE e) w = xor (decide (w = r)) (decide (w = rE e))) :=
        fun e => Classical.choose_spec (Classical.choose_spec
          (hstep_ex {(edgeEndpoints B e).1, (edgeEndpoints B e).2} Finset.card_le_two))
      let fFun : Fin (cfiNumV B) → Fin (cfiNumV B) := fun x =>
        if hx : x.val < 4 * M then
          let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
          cfiVtx B v (flipCode B hreg (fun e => xor (F e) (pV v e)) v c)
        else
          let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
            have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
          cfiEdge B e (xor (decide ((x.val - 4 * M) % 2 = 1)) (xor (F e) (pE e e)))
      have hfFun_vtx : ∀ v c, fFun (cfiVtx B v c) =
          edgeFlipFun B hreg (fun e => xor (F e) (pV v e)) (cfiVtx B v c) := fun v c => by
        rw [edgeFlipFun_vtx]; apply Fin.ext; dsimp only [fFun, cfiVtx]
        have h : 4 * v.val + c.val < 4 * M := by omega
        simp only [h, ↓reduceDIte]
        have hv : (⟨(4 * v.val + c.val) / 4,
            (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v := Fin.ext (by dsimp only; omega)
        have hc : (⟨(4 * v.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c := Fin.ext (by dsimp only; omega)
        rw [hv, hc, show (4 * v.val + c.val) / 4 = v.val by omega]
      have hfFun_edge : ∀ e b, fFun (cfiEdge B e b) =
          edgeFlipFun B hreg (fun e' => xor (F e') (pE e e')) (cfiEdge B e b) := fun e b => by
        rw [edgeFlipFun_edge]; apply Fin.ext; dsimp only [fFun, cfiEdge]
        have h : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
        simp only [h, ↓reduceDIte]
        have hm : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) % 2 = if b then 1 else 0 := by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hdiv : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) / 2 = e.val := by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        simp only [hdiv, Fin.eta, hm]; cases b <;> rfl
      have hfFun_invol : ∀ x : Fin (cfiNumV B), fFun (fFun x) = x := fun x => by
        by_cases hx : x.val < 4 * M
        · rw [cfiVtx_decode B x hx, hfFun_vtx, edgeFlipFun_vtx, hfFun_vtx, edgeFlipFun_vtx, flipCode_invol]
        · rw [cfiEdge_decode B x hx, hfFun_edge, edgeFlipFun_edge, hfFun_edge, edgeFlipFun_edge]
          congr 1; cases decide ((x.val - 4 * M) % 2 = 1) <;> cases xor (F _) (pE _ _) <;> decide
      let fBij : FinBij (cfiNumV B) := ⟨fFun, fFun, hfFun_invol, hfFun_invol⟩
      refine ⟨fBij, fun x => ?_⟩
      have hocc_eq : cfiOcc B (setPebble cfg i (some (x, fBij.toFun x))) = S' ∪ cfiProj B x := by
        ext w; simp only [cfiOcc, S', cfg', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩; dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte] at hj; exact Or.inr hj
          · simp only [hji, ↓reduceIte] at hj
            exact Or.inl ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩
        · rintro (⟨j, hj⟩ | hx_w)
          · dsimp only [setPebble] at hj
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
            · simp only [hji, ↓reduceIte] at hj
              exact ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩
          · exact ⟨i, by dsimp only [setPebble]; simp only [↓reduceIte]; exact hx_w⟩
      have hupd : ∀ (r' : Fin M) (P : Fin (baseNumE B) → Bool),
          hes.InGiant (S' ∪ cfiProj B x) r' →
          (∀ e, P e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') →
          (∀ w, edgeBoundary B hreg P w = xor (decide (w = r)) (decide (w = r'))) →
          fBij.toFun x = edgeFlipFun B hreg (fun e => xor (F e) (P e)) x →
          ∃ r'' F', hes.InGiant (cfiOcc B (setPebble cfg i (some (x, fBij.toFun x)))) r'' ∧
            (∀ v, edgeBoundary B hreg F' v = xor (deltaCharge v₀ v) (deltaCharge r'' v)) ∧
            (∀ j u' y', setPebble cfg i (some (x, fBij.toFun x)) j = some (u', y') →
              y' = edgeFlipFun B hreg F' u') := fun r' P hr' hPs hPbd hfx => by
        refine ⟨r', fun e => xor (F e) (P e), hocc_eq ▸ hr', hbd_xor P r' hPbd, fun j u' y' hj => ?_⟩
        dsimp only [setPebble] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact hfx
        · simp only [hji, ↓reduceIte] at hj
          have hproj_sub : cfiProj B u' ⊆ S' := fun w hw => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            by dsimp only [cfg', setPebble]; simp only [hji, ↓reduceIte, hj]; exact hw⟩
          rw [hflip_agree P u' hPs hproj_sub]; exact hmap j u' y' hj
      by_cases hx : x.val < 4 * M
      · let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
        let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
        have hxd : x = cfiVtx B v c := cfiVtx_decode B x hx
        exact hupd (rV v) (pV v) (by rw [hxd, cfiProj_vtx]; exact (hpV_spec v).1)
          (hpV_spec v).2.1 (hpV_spec v).2.2 (by dsimp only [fBij]; rw [hxd, hfFun_vtx])
      · let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
          have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
        have hxd : x = cfiEdge B e (decide ((x.val - 4 * M) % 2 = 1)) := cfiEdge_decode B x hx
        exact hupd (rE e) (pE e) (by rw [hxd, cfiProj_edge]; exact (hpE_spec e).1)
          (hpE_spec e).2.1 (hpE_spec e).2.2 (by dsimp only [fBij]; rw [hxd, hfFun_edge])
  }⟩

/-- Explicit base-colored CFI lower/upper dichotomy on `explicitCubicExpander n` (`n ≥ 256`):
while **colored** `k`-WL / Bijective `k`-Pebble (`k = n / 256 = Ω(N)`) fails to distinguish the pair,
base-colored `AlgNSRefutation (ZMod 2)` (and `PCProof (ZMod 2)`) collapses to constant degree `≤ 2`. -/
theorem explicitCubicExpander_colored_ns_collapse_vs_colored_kwl (n : Nat) (hn : 256 ≤ n) :
    let B := explicitCubicExpander n
    let hreg := cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega))
    let f₀ := allFalseCharge (cubicNumV (explicitMGTGraph n))
    let f₁ := deltaCharge (explicitCubicOrigin n (by omega))
    IsEmpty (ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁) (cfiColor B) (cfiColor B)) ∧
    ColoredDuplicatorWinsBijPebble (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
      (cfiColor B) (cfiColor B) (n / 256) ∧
    Nonempty { π : AlgNSRefutation (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) //
      π.deg ≤ 2 } ∧
    Nonempty { π : PCProof (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) //
      π.deg ≤ 2 } := by
  intro B hreg f₀ f₁
  have hpar : xorList (List.finRange (cubicNumV (explicitMGTGraph n))) f₀ ≠
      xorList (List.finRange (cubicNumV (explicitMGTGraph n))) f₁ := by
    rw [xorList_allFalseCharge, xorList_deltaCharge]; decide
  exact ⟨cfiGraph_not_coloredIso_of_parity_ne B hreg f₀ f₁ hpar,
    cfiGraph_colored_bijPebble_win_of_giantEscape B hreg (explicitCubicOrigin n (by omega))
      (explicitCubicExpander_hasGiantEscape n hn),
    ⟨cfi_colored_deg2_ns_f2_refutation B hreg f₀ f₁ hpar⟩,
    ⟨cfi_colored_deg2_pc_f2_refutation B hreg f₀ f₁ hpar⟩⟩

/-- Concrete 3-regular complete base graph `K₄` (`4` vertices, `6` edges). -/
def k4Graph : SimpleGraphSpec 4 where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl u := by simp

/-- Choice-free `decide` witness verifying the `CFI(K₄)` combinatorial ingredients behind the
degree-`2` `NS_{𝔽₂}` collapse: exact 3-regularity, `baseNumE k4Graph = 6`, global `𝔽₂` parity
separation `xorList ≠`, even-incidence edge double-counting (`mod 2 = 0`), and `Fin 4 × Bool` CFI
bit-cancellation. -/
theorem cfi_k4_deg2_ns_f2_witness :
    (List.finRange 4).all (fun v => decide ((nbrs k4Graph v).length = 3)) = true ∧
    baseNumE k4Graph = 6 ∧
    xorList (List.finRange 4) (allFalseCharge 4) ≠ xorList (List.finRange 4) (deltaCharge ⟨0, by decide⟩) ∧
    (baseEdges k4Graph).all (fun ep =>
      let cnt := (List.finRange 4).foldl (fun acc v =>
        acc + if decide (ep.1 = v ∨ ep.2 = v) then 1 else 0) 0
      decide (cnt % 2 = 0 ∧ cnt = 2)) = true ∧
    (List.finRange 4).all (fun c' =>
      [false, true].all (fun fv0 =>
        [false, true].all (fun fv1 =>
          let s := ((List.finRange 3).map fun t =>
            let b0 := match t.val with | 0 => false | 1 => false | _ => fv0
            let b1 := match t.val with
              | 0 => decide (c'.val % 2 = 1)
              | 1 => decide (c'.val / 2 = 1)
              | _ => xor (xor (decide (c'.val % 2 = 1)) (decide (c'.val / 2 = 1))) fv1
            if b0 ≠ b1 then 1 else 0).sum
          decide (s % 2 = if fv0 ≠ fv1 then 1 else 0)))) = true := by
  decide

end BaseColoredCFICollapse

/-! ## Section 3: Explicit `p ∣ |G|` Maschke Breakdown vs. `IPS '99` Trivial-Irrep Blindness -/

section MaschkeBreakdownAndIPS

open PNP.IPSSymmetricPolynomialReductionCore

private def constSubmodule (α : Type*) (p : Nat) : Submodule (ZMod p) (α → ZMod p) where
  carrier := { f | ∀ i j : α, f i = f j }
  zero_mem' _ _ := rfl
  add_mem' ha hb i j := by simp only [Pi.add_apply]; rw [ha i j, hb i j]
  smul_mem' c a ha i j := by simp only [Pi.smul_apply, smul_eq_mul]; rw [ha i j]

private def zeroSumSubmodule (α : Type*) [Fintype α] (p : Nat) :
    Submodule (ZMod p) (α → ZMod p) where
  carrier := { f | ∑ i : α, f i = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : α, (a i + b i) = 0
    change ∑ i : α, a i = 0 at ha; change ∑ i : α, b i = 0 at hb
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : α, c * a i = 0
    change ∑ i : α, a i = 0 at ha
    rw [← Finset.mul_sum, ha, mul_zero]

private theorem const_isCompl_zeroSum (α : Type*) [Fintype α] (p : Nat) [Fact p.Prime]
    (i₀ : α) (hndvd : ¬ (p ∣ Fintype.card α)) :
    IsCompl (constSubmodule α p) (zeroSumSubmodule α p) := by
  have hnz : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hcard_ne : (Fintype.card α : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hndvd
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (le_antisymm le_top fun f _ => ?_)⟩
  · rw [Submodule.eq_bot_iff]
    rintro f ⟨hfT, hfZ⟩
    have hsum0 : ∑ i : α, f i = 0 := hfZ
    have hconst : ∑ i : α, f i = (Fintype.card α : ZMod p) * f i₀ := by
      calc ∑ i : α, f i = ∑ _i : α, f i₀ := Finset.sum_congr rfl fun i _ => hfT i i₀
        _ = (Fintype.card α : ZMod p) * f i₀ := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, mul_eq_zero] at hsum0
    rcases hsum0 with hc0 | hf0
    · exact False.elim (hcard_ne hc0)
    · funext i; exact (hfT i i₀).trans hf0
  · let c : ZMod p := (Fintype.card α : ZMod p)⁻¹ * ∑ i : α, f i
    refine Submodule.mem_sup.mpr ⟨fun _ => c, fun _ _ => rfl, fun i => f i - c, ?_, ?_⟩
    · change (∑ i : α, (f i - c)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [c]
      rw [mul_inv_cancel_left₀ hcard_ne, sub_self]
    · funext i; dsimp only [Pi.add_apply]; ring

private theorem maschke_perm_avg_no_compl {α : Type*} [Fintype α] [DecidableEq α]
    (p : Nat) [Fact p.Prime] (hdvd : p ∣ Fintype.card α) (i₀ : α)
    (W : Submodule (ZMod p) (α → ZMod p)) (hcomp : IsCompl (constSubmodule α p) W)
    (fam : α → Equiv.Perm α) (hfam_inv : ∀ j w, w ∈ W → (fun i => w ((fam j)⁻¹ i)) ∈ W)
    (hfam_hit : ∀ i j : α, (fam j)⁻¹ i = i₀ ↔ j = i) : False := by
  have hnz : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hcard0 : (Fintype.card α : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  let e₀ : α → ZMod p := fun i => if i = i₀ then 1 else 0
  have he₀ : e₀ ∈ constSubmodule α p ⊔ W := by
    rw [codisjoint_iff.mp hcomp.codisjoint]; exact Submodule.mem_top
  obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.mp he₀
  let c : ZMod p := t i₀
  have hw_eq : ∀ i : α, w i = e₀ i - c := fun i => by
    have h1 := congrArg (fun f => f i) htw
    dsimp only [Pi.add_apply] at h1; rw [ht i i₀] at h1; exact eq_sub_of_add_eq' h1
  let wAvg : α → ZMod p := ∑ j : α, (fun i => w ((fam j)⁻¹ i))
  have hwAvg : wAvg ∈ W := W.sum_mem fun j _ => hfam_inv j w hw
  have hwAvg_const : wAvg = fun _ : α => (1 : ZMod p) := by
    funext i; dsimp only [wAvg]; rw [Finset.sum_apply]
    have hsub : (∑ j : α, w ((fam j)⁻¹ i)) =
        (∑ j : α, (if j = i then (1 : ZMod p) else 0)) - (∑ _j : α, c) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq ((fam j)⁻¹ i)]; dsimp only [e₀]; simp only [hfam_hit i j]
    rw [hsub, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ i))),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard0, zero_mul, sub_zero]
  have hbot : (fun _ : α => (1 : ZMod p)) ∈ constSubmodule α p ⊓ W :=
    ⟨fun _ _ => rfl, hwAvg_const ▸ hwAvg⟩
  rw [disjoint_iff.mp hcomp.disjoint, Submodule.mem_bot] at hbot
  exact one_ne_zero (congrArg (fun f => f i₀) hbot)

/-- Left regular group action of `G` on `G → ZMod p`: `(regAct G p g f) h = f (g⁻¹ * h)`. -/
def regAct (G : Type*) [Group G] (p : Nat) (g : G) (f : G → ZMod p) : G → ZMod p :=
  fun h => f (g⁻¹ * h)

/-- Trivial 1D `G`-invariant submodule of constant functions `G → ZMod p`. -/
def finGroupTrivSubmodule (G : Type*) [Group G] (p : Nat) :
    Submodule (ZMod p) (G → ZMod p) :=
  constSubmodule G p

/-- Exact modular Maschke breakdown on the finite-group regular representation `𝔽_p[G]`:
the trivial 1D constant submodule admits a `G`-invariant linear complement in `G → ZMod p`
if and only if `¬ (p ∣ Fintype.card G)`. -/
theorem maschke_group_reg_breakdown_iff (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (p : Nat) [Fact p.Prime] :
    (∃ W : Submodule (ZMod p) (G → ZMod p),
      (∀ g f, f ∈ W → regAct G p g f ∈ W) ∧ IsCompl (finGroupTrivSubmodule G p) W) ↔
    ¬ (p ∣ Fintype.card G) := by
  constructor
  · rintro ⟨W, hW_inv, hcomp⟩ hdvd
    exact maschke_perm_avg_no_compl p hdvd 1 W hcomp (fun g => Equiv.mulLeft g) hW_inv
      fun h g => by change g⁻¹ * h = 1 ↔ g = h; rw [inv_mul_eq_one, eq_comm]
  · intro hndvd
    refine ⟨zeroSumSubmodule G p, ?_, const_isCompl_zeroSum G p 1 hndvd⟩
    intro g f hf
    change (∑ h : G, f (g⁻¹ * h)) = 0
    change (∑ h : G, f h) = 0 at hf
    exact (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) (fun h => f (g⁻¹ * h)) f fun _ => rfl).trans hf

/-- Permutation action of `S_m` on `Fin m → ZMod p`: `(permAct p σ f) i = f (σ⁻¹ i)`. -/
def permAct {m : Nat} (p : Nat) (σ : Equiv.Perm (Fin m)) (f : Fin m → ZMod p) :
    Fin m → ZMod p :=
  fun i => f (σ⁻¹ i)

/-- Trivial 1D line of constant vectors in `Fin m → ZMod p`. -/
def smTrivSubmodule (m p : Nat) : Submodule (ZMod p) (Fin m → ZMod p) :=
  constSubmodule (Fin m) p

/-- Augmentation hyperplane `{ f | ∑ i : Fin m, f i = 0 }` in `Fin m → ZMod p`. -/
def smAugSubmodule (m p : Nat) : Submodule (ZMod p) (Fin m → ZMod p) :=
  zeroSumSubmodule (Fin m) p

/-- The trivial line `smTrivSubmodule m p` sits inside `smAugSubmodule m p` iff `p ∣ m`. -/
theorem maschke_sm_triv_le_aug_iff (m p : Nat) (hm : 0 < m) [Fact p.Prime] :
    smTrivSubmodule m p ≤ smAugSubmodule m p ↔ p ∣ m := by
  have hnz : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  constructor
  · intro hle
    have h1 : (fun _ : Fin m => (1 : ZMod p)) ∈ smAugSubmodule m p := hle (fun _ _ => rfl)
    have hsum : (m : ZMod p) = 0 := by simpa [smAugSubmodule, zeroSumSubmodule] using h1
    exact (ZMod.natCast_eq_zero_iff m p).mp hsum
  · intro hdvd f hfT
    have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hdvd
    change (∑ i : Fin m, f i) = 0
    calc ∑ i : Fin m, f i = ∑ _i : Fin m, f ⟨0, hm⟩ :=
          Finset.sum_congr rfl fun i _ => hfT i ⟨0, hm⟩
      _ = (m : ZMod p) * f ⟨0, hm⟩ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by rw [hm0, zero_mul]

/-- Exact `S_m` permutation-module Maschke dichotomy: `smTrivSubmodule m p` admits an
`S_m`-invariant complement in `Fin m → ZMod p` if and only if `¬ (p ∣ m)`. -/
theorem maschke_sm_perm_complement_iff (m p : Nat) (hm : 0 < m) [Fact p.Prime] :
    (∃ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ σ f, f ∈ W → permAct p σ f ∈ W) ∧ IsCompl (smTrivSubmodule m p) W) ↔
    ¬ (p ∣ m) := by
  constructor
  · rintro ⟨W, hW_inv, hcomp⟩ hdvd
    have hdvd' : p ∣ Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hdvd
    exact maschke_perm_avg_no_compl p hdvd' ⟨0, hm⟩ W hcomp (fun j => Equiv.swap ⟨0, hm⟩ j)
      (fun j w hw => hW_inv (Equiv.swap ⟨0, hm⟩ j) w hw) fun i j => by
        rw [Equiv.swap_inv]
        by_cases hij : j = i
        · subst hij; simp [Equiv.swap_apply_right]
        · have hne : Equiv.swap ⟨0, hm⟩ j i ≠ ⟨0, hm⟩ := by
            by_cases hi0 : i = ⟨0, hm⟩
            · rw [hi0, Equiv.swap_apply_left]; exact fun h => hij (h.trans hi0.symm)
            · rwa [Equiv.swap_apply_of_ne_of_ne hi0 (Ne.symm hij)]
          simp [hij, hne]
  · intro hndvd
    have hndvd' : ¬ (p ∣ Fintype.card (Fin m)) := by simpa only [Fintype.card_fin] using hndvd
    refine ⟨smAugSubmodule m p, ?_, const_isCompl_zeroSum (Fin m) p ⟨0, hm⟩ hndvd'⟩
    intro σ f hf
    change (∑ i : Fin m, f (σ⁻¹ i)) = 0
    change (∑ i : Fin m, f i) = 0 at hf
    exact (Fintype.sum_equiv σ⁻¹ (fun i => f (σ⁻¹ i)) f fun _ => rfl).trans hf

/-- Choice-free `decide` witness verifying the `p = 2` (`m = 2` vs `m = 3`) and `p = 3` (`m = 3`)
Maschke trivial-line containment in the augmentation hyperplane (`triv ≤ aug`) and complement
obstruction/existence. -/
theorem maschke_breakdown_and_split_witness :
    ([(0 : ZMod 2), 1].all fun a => decide (a + a = 0)) = true ∧
    ([(0 : ZMod 2), 1].all fun a0 => [(0 : ZMod 2), 1].all fun a1 =>
      decide (a0 ≠ a1 → (a0 + a1 = 1 ∧ a1 + a0 = 1))) = true ∧
    (1 : ZMod 2) + 1 + 1 = 1 ∧
    ([(0 : ZMod 2), 1].all fun a0 => [(0 : ZMod 2), 1].all fun a1 =>
      [(0 : ZMod 2), 1].all fun a2 =>
        let c := a0 + a1 + a2
        decide ((a0 - c) + (a1 - c) + (a2 - c) = 0)) = true ∧
    ([(0 : ZMod 3), 1, 2].all fun a => decide (a + a + a = 0)) = true := by
  decide

/-- Variable permutation `MvPolynomial.rename σ` commutes with `mlProj F`. -/
theorem mlProj_rename (F : Type) [CommRing F] {n : Nat} (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) F) (T : Finset (Fin n)) :
    mlProj F (MvPolynomial.rename σ p) (T.image σ) = mlProj F p T := by
  revert T
  refine MvPolynomial.induction_on (motive := fun q => ∀ T : Finset (Fin n),
      mlProj F (MvPolynomial.rename σ q) (T.image σ) = mlProj F q T) p ?_ ?_ ?_
  · intro a T
    rw [MvPolynomial.rename_C, mlProj_C]
    simp only [Pi.smul_apply, smul_eq_mul, mlBasis]
    have h0 : T.image σ = ∅ ↔ T = ∅ := by simp
    by_cases hT : T = ∅
    · subst hT; simp
    · have hne : T.image σ ≠ ∅ := mt h0.mp hT; simp [hT, hne]
  · intro p q ihp ihq T; simp only [map_add, Pi.add_apply, ihp T, ihq T]
  · intro p i ih T
    rw [map_mul, MvPolynomial.rename_X, mul_comm _ (MvPolynomial.X (σ i)),
      mul_comm p (MvPolynomial.X i), mlProj_mul_X, mlProj_mul_X]
    dsimp only [mlMulVarF, LinearMap.coe_mk, AddHom.coe_mk]
    have hmem : σ i ∈ T.image σ ↔ i ∈ T := by simp [Finset.mem_image]
    have her : (T.image σ).erase (σ i) = (T.erase i).image σ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image]
      exact ⟨fun ⟨hne, a, ha, heq⟩ => ⟨a, ⟨fun h => hne (by rw [h] at heq; exact heq.symm), ha⟩, heq⟩,
        fun ⟨a, ⟨hne, ha⟩, heq⟩ => ⟨fun h => hne (σ.injective (heq.trans h)), a, ha, heq⟩⟩
    by_cases hi : i ∈ T
    · have hsi : σ i ∈ T.image σ := hmem.mpr hi
      simp only [hi, hsi, ↓reduceIte, her, ih T, ih (T.erase i)]
    · have hnsi : σ i ∉ T.image σ := mt hmem.mp hi; simp only [hi, hnsi, ↓reduceIte]

/-- Every `MvPolynomial.rename σ` (`σ : Equiv.Perm (Fin n)`) preserves the Impagliazzo–Pudlák–Sgall
functional `ipsSymEval F n k`, independent of `char F` (`0` or prime `p > n`). -/
theorem ipsSymEval_rename_perm_invariant (F : Type) [Field F] (n : Nat) (k : F)
    (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) F) :
    ipsSymEval F n k (MvPolynomial.rename σ p) = ipsSymEval F n k p := by
  dsimp only [ipsSymEval, LinearMap.comp_apply, ipsSymVecEval, LinearMap.coe_mk, AddHom.coe_mk]
  let eFinset : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun T => T.image σ, invFun := fun S => S.image σ.symm
      left_inv := fun T => by ext i; simp [Finset.mem_image]
      right_inv := fun S => by ext j; simp [Finset.mem_image] }
  refine (Fintype.sum_equiv eFinset (fun T =>
      mlProj F p T * (fallingFactF F k T.card * (fallingFactF F (n : F) T.card)⁻¹))
    (fun S => mlProj F (MvPolynomial.rename σ p) S *
      (fallingFactF F k S.card * (fallingFactF F (n : F) S.card)⁻¹)) ?_).symm
  intro T; dsimp only [eFinset, Equiv.coe_fn_mk]
  rw [mlProj_rename, Finset.card_image_of_injective T σ.injective]

/-- Explicit dichotomy contrasting modular Maschke representation breakdown (`p ∣ |G|` / `p ∣ m`)
against `IPS '99` trivial-irrep blindness (`ipsSymEval` `S_n`-invariance even in `char F = 0`). -/
theorem maschke_vs_ips_trivial_irrep_dichotomy (m p : Nat) (hm : 0 < m) [Fact p.Prime] :
    ((∃ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ σ f, f ∈ W → permAct p σ f ∈ W) ∧ IsCompl (smTrivSubmodule m p) W) ↔ ¬ (p ∣ m)) ∧
    (smTrivSubmodule m p ≤ smAugSubmodule m p ↔ p ∣ m) ∧
    (∀ (F : Type) [Field F] (n : Nat) (k : F), KnapsackCharCondition F n →
      ∀ (σ : Equiv.Perm (Fin n)) (pPoly q : MvPolynomial (Fin n) F) (i : Fin n),
      ipsSymEval F n k (MvPolynomial.rename σ pPoly) = ipsSymEval F n k pPoly ∧
      ipsSymEval F n k 1 = 1 ∧
      ipsSymEval F n k (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 ∧
      (pPoly.totalDegree < n →
        ipsSymEval F n k (pPoly * knapsackLinPoly F n k) = 0)) := by
  refine ⟨maschke_sm_perm_complement_iff m p hm, maschke_sm_triv_le_aug_iff m p hm, ?_⟩
  intro F _ n k hchar σ pPoly q i
  exact ⟨ipsSymEval_rename_perm_invariant F n k σ pPoly, ipsSymEval_one F n k,
    ipsSymEval_mul_boolAx F k q i, fun hp => ipsSymEval_mul_knapsackLinPoly k hchar hp⟩

end MaschkeBreakdownAndIPS

end PNP.BerkholzGroheSymmetryPCAndMaschkeCore
