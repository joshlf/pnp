/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSpanProgramAndKWCore
import PNP.PudlakSgallSpanProgramCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-!
# Exact Matrix-Rank Characterization of Span Program Size, LSSS, and Symmetric Branching Programs

This module formalizes the foundational structural characterizations of span programs from Anna Gál
(2001) and Karchmer–Wigderson (1993) over an arbitrary field `F`:

1. **Exact Matrix-Rank-Sum Characterization (Section 1, Gál 2001 Theorem 2.1):**
   For any Boolean function `f : Assignment n → Bool` with `1`-inputs `OneInput f` and `0`-inputs
   `ZeroInput f`, we prove both directions (`≤` and `≥`) of the exact characterization of monotone
   span program size (`gal01_msp_size_char`):
   `∃ P : MonotoneSpanProgram F n, MSPComputes P f ∧ P.rows ≤ m` holds if and only if there exist
   matrices `M : Fin n → Matrix (OneInput f) (ZeroInput f) F` such that `M i u v = 0` whenever
   `u.1 i = false ∨ v.1 i = true`, `∑ i, M i u v = 1` for all `u, v`, and `∑ i, (M i).rank ≤ m`.
   We prove the analogous bidirectional exact characterization for general (non-monotone) span
   programs (`gal01_sp_size_char`) by instantiating a unified labeled-span-program lemma over
   `Lit n`, and establish the well-defined minimum size functions `minMSPSize F f` and
   `minSPSize F f`.

2. **Linear Secret-Sharing Schemes (`LSSS`) Equivalence (Section 2):**
   We formalize valid monotone access structures (`IsValidAccessStructure`), linear secret-sharing
   schemes (`LSSS F n`) with linear reconstruction on authorized sets and perfect privacy on
   unauthorized sets (including the exact cardinality-invariance theorem
   `lsss_perfect_privacy_card_eq` over finite fields), and prove exact share-size equivalence
   `minLSSSSize F f = minMSPSize F f` (`minLSSSSize_eq_minMSPSize`).

3. **Monotone Symmetric Branching Program (`mSBP`) Simulation (Section 3):**
   We formalize undirected monotone contact schemes / switching networks (`MonoSymmetricBP n`) and
   construct an explicit incidence-vector simulation `msbpToMSP F B : MonotoneSpanProgram F n` over
   every field `F` with `(msbpToMSP F B).size ≤ B.size` (`msbpToMSP_accepts_iff`,
   `msbp_lb_of_msp_lb`).

## References

- Anna Gál, *A characterization of span program size and improved lower bounds for monotone span
  programs*, Computational Complexity 10(4):277–296, 2001, `doi:10.1007/s000370100001`
  (preliminary version in STOC 1998, `doi:10.1145/276698.276855`).
- Mauricio Karchmer and Avi Wigderson, *On span programs*, Proceedings of the 8th Annual Structure
  in Complexity Theory Conference (1993), 102–111, `doi:10.1109/SCT.1993.336536`.
- Amos Beimel, *Secure schemes for secret sharing and key distribution*, PhD thesis, Technion, 1996.
-/

namespace PNP.Gal01SpanSizeCharCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit)
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspRejects_of_dual
  mspAccepts_monotone)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn MSPComputes MSPSizeLE
  exists_dual_of_not_mspAccepts matrix_rank_sum_le constTrueMSP constFalseMSP)
open PNP.PudlakSgallSpanProgramCore (SpanProgram spAccepts spRejects_of_dual sp_rejects_iff_dual
  vecDot)

/-! ## Section 1: Exact Matrix-Rank-Sum Characterization (Gál 2001, Theorem 2.1) -/

section MatrixChar

/-- The subtype of accepting (`1`-)inputs of a Boolean function `f : Assignment n → Bool`. -/
abbrev OneInput {n : Nat} (f : Assignment n → Bool) : Type :=
  {u : Assignment n // f u = true}

/-- The subtype of rejecting (`0`-)inputs of a Boolean function `f : Assignment n → Bool`. -/
abbrev ZeroInput {n : Nat} (f : Assignment n → Bool) : Type :=
  {v : Assignment n // f v = false}

/-- Explicit equivalence identifying `Lit n` with `Fin n × Bool`. -/
def litEquivFinProdBool (n : Nat) : Lit n ≃ Fin n × Bool where
  toFun := fun l => (l.var, l.sign)
  invFun := fun p => ⟨p.1, p.2⟩
  left_inv := fun l => by cases l; rfl
  right_inv := fun p => by cases p; rfl

/-- Finite type instance on propositional literals `Lit n`. -/
instance fintypeLit (n : Nat) : Fintype (Lit n) :=
  Fintype.ofEquiv (Fin n × Bool) (litEquivFinProdBool n).symm

/-- A general span program `S` computes `f` when it accepts exactly the `1`-inputs of `f`. -/
def SPComputes {F : Type} [Field F] {n : Nat} (S : SpanProgram F n)
    (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, spAccepts S x ↔ f x = true

/-- `f` has a general span program over `F` with at most `s` rows. -/
def SPSizeLE (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) (s : Nat) : Prop :=
  ∃ S : SpanProgram F n, SPComputes S f ∧ S.size ≤ s

/-- Minimum monotone span program size over `F` for `f`. -/
noncomputable def minMSPSize (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) : Nat :=
  sInf {m : Nat | MSPSizeLE F f m}

/-- Minimum general span program size over `F` for `f`. -/
noncomputable def minSPSize (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) : Nat :=
  sInf {m : Nat | SPSizeLE F f m}

/-- Every outer-product matrix `(u, v) ↦ a u * b v` has rank at most `1`. -/
theorem rank_outer_le_one {F : Type} [Field F] {U V : Type} [Fintype U] [Fintype V]
    (a : U → F) (b : V → F) :
    (Matrix.of fun u v => a u * b v).rank ≤ 1 := by
  classical
  let M : Matrix U V F := Matrix.of fun u v => a u * b v
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span F ({a} : Set (U → F)) := by
    rintro y ⟨w, rfl⟩
    have heq : M.mulVecLin w = (∑ v : V, b v * w v) • a := by
      funext u
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  calc M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank F (Submodule.span F ({a} : Set (U → F))) := Submodule.finrank_mono hle
    _ ≤ 1 := by simpa using finrank_span_le_card ({a} : Set (U → F))

/-- A unified labeled span program parameterized by a finite label type `L` and activation
predicate `act : L → Assignment n → Bool`. Instantiating `L = Fin n` recovers monotone span
programs and instantiating `L = Lit n` recovers general span programs. -/
private structure LabeledSP (F : Type) [Field F] (n : Nat) (L : Type) where
  rows : Nat
  cols : Nat
  label : Fin rows → L
  mat : Fin rows → Fin cols → F
  target : Fin cols → F

private def LabeledSP.Accepts {F : Type} [Field F] {n : Nat} {L : Type}
    (act : L → Assignment n → Bool) (P : LabeledSP F n L) (x : Assignment n) : Prop :=
  ∃ c : Fin P.rows → F,
    (∀ r : Fin P.rows, act (P.label r) x = false → c r = 0) ∧
    ∀ k : Fin P.cols, (∑ r : Fin P.rows, c r * P.mat r k) = P.target k

private theorem labeledSP_rejects_of_dual {F : Type} [Field F] {n : Nat} {L : Type}
    (act : L → Assignment n → Bool) (P : LabeledSP F n L) (x : Assignment n)
    (ψ : Fin P.cols → F) (htgt : (∑ k : Fin P.cols, P.target k * ψ k) ≠ 0)
    (horth : ∀ r : Fin P.rows, act (P.label r) x = true → (∑ k : Fin P.cols, P.mat r k * ψ k) = 0) :
    ¬ P.Accepts act x := by
  rintro ⟨c, hsupp, hspan⟩
  apply htgt
  have h1 : (∑ k : Fin P.cols, P.target k * ψ k) =
      ∑ k : Fin P.cols, (∑ r : Fin P.rows, c r * P.mat r k) * ψ k :=
    Finset.sum_congr rfl fun k _ => by rw [hspan k]
  rw [h1]
  have h2 : (∑ k : Fin P.cols, (∑ r : Fin P.rows, c r * P.mat r k) * ψ k) =
      ∑ r : Fin P.rows, c r * (∑ k : Fin P.cols, P.mat r k * ψ k) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_eq_zero fun r _ => ?_
  cases hact : act (P.label r) x with
  | false => rw [hsupp r hact, zero_mul]
  | true => rw [horth r hact, mul_zero]

private theorem labeledSP_exists_dual {F : Type} [Field F] {n : Nat} {L : Type}
    (act : L → Assignment n → Bool) (P : LabeledSP F n L) (x : Assignment n)
    (hrej : ¬ P.Accepts act x) :
    ∃ ψ : Fin P.cols → F,
      (∑ k : Fin P.cols, P.target k * ψ k) = 1 ∧
      ∀ r : Fin P.rows, act (P.label r) x = true → (∑ k : Fin P.cols, P.mat r k * ψ k) = 0 := by
  classical
  let U : Submodule F (Fin P.cols → F) :=
    Submodule.span F (Set.range fun r : {r : Fin P.rows // act (P.label r) x = true} => P.mat r.1)
  have hnot : P.target ∉ U := by
    intro hmem
    apply hrej
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun r => if h : act (P.label r) x = true then c ⟨r, h⟩ else 0, ?_, ?_⟩
    · intro r hf; simp [hf]
    · intro k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [← hk]
      let sAct : Finset (Fin P.rows) := Finset.univ.filter fun r => act (P.label r) x = true
      have hmemAct : ∀ r, r ∈ sAct ↔ act (P.label r) x = true := fun r => by simp [sAct]
      calc (∑ r : Fin P.rows, (if h : act (P.label r) x = true then c ⟨r, h⟩ else 0) * P.mat r k)
          = ∑ r ∈ sAct, (if h : act (P.label r) x = true then c ⟨r, h⟩ else 0) * P.mat r k := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
              have hnt : act (P.label r) x ≠ true := fun ht => hr ((hmemAct r).mpr ht)
              simp [hnt]
        _ = ∑ a : {r : Fin P.rows // act (P.label r) x = true},
              (if h : act (P.label a.1) x = true then c ⟨a.1, h⟩ else 0) * P.mat a.1 k :=
              Finset.sum_subtype sAct hmemAct
                (fun r => (if h : act (P.label r) x = true then c ⟨r, h⟩ else 0) * P.mat r k)
        _ = ∑ a : {r : Fin P.rows // act (P.label r) x = true}, c a * P.mat a.1 k :=
              Finset.sum_congr rfl fun a _ => by simp [a.2]
  obtain ⟨w, h1, hU⟩ := PNP.PudlakSgallSpanProgramCore.exists_dual_vec_separating U P.target hnot
  exact ⟨w, h1, fun r hr => hU (P.mat r) (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)⟩

/-- Forward direction of the unified matrix-rank-sum characterization. -/
private theorem labeledSP_to_rank_decomp {F : Type} [Field F] {n : Nat} {L : Type}
    [Fintype L] [DecidableEq L] (act : L → Assignment n → Bool)
    (f : Assignment n → Bool) (P : LabeledSP F n L)
    (hP : ∀ x, P.Accepts act x ↔ f x = true) :
    ∃ M : L → Matrix (OneInput f) (ZeroInput f) F,
      (∀ ℓ u v, (act ℓ u.1 = false ∨ act ℓ v.1 = true) → M ℓ u v = 0) ∧
      (∀ u v, (∑ ℓ : L, M ℓ u v) = 1) ∧
      (∑ ℓ : L, (M ℓ).rank) ≤ P.rows := by
  classical
  have huAcc : ∀ u : OneInput f, P.Accepts act u.1 := fun u => (hP u.1).mpr u.2
  have hvRej : ∀ v : ZeroInput f, ¬ P.Accepts act v.1 := fun v h => by
    have ht := (hP v.1).mp h
    rw [v.2] at ht
    exact Bool.false_ne_true ht
  choose c hc_supp hc_span using huAcc
  choose ψ hψ1 hψ0 using fun v => labeledSP_exists_dual act P v.1 (hvRej v)
  let b : Fin P.rows → ZeroInput f → F := fun r v => ∑ k : Fin P.cols, P.mat r k * ψ v k
  let R : Fin P.rows → Matrix (OneInput f) (ZeroInput f) F :=
    fun r => Matrix.of fun u v => c u r * b r v
  let M : L → Matrix (OneInput f) (ZeroInput f) F :=
    fun ℓ => ∑ r ∈ Finset.univ.filter (fun r => P.label r = ℓ), R r
  refine ⟨M, ?_, ?_, ?_⟩
  · intro ℓ u v hcond
    change (∑ r ∈ Finset.univ.filter (fun r => P.label r = ℓ), R r) u v = 0
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hlab : P.label r = ℓ := (Finset.mem_filter.mp hr).2
    simp only [R, Matrix.of_apply]
    rcases hcond with hfalse | htrue
    · rw [hc_supp u r (by rw [hlab]; exact hfalse), zero_mul]
    · have hb0 : b r v = 0 := hψ0 v r (by rw [hlab]; exact htrue)
      rw [hb0, mul_zero]
  · intro u v
    calc (∑ ℓ : L, M ℓ u v)
        = ∑ ℓ : L, ∑ r ∈ Finset.univ.filter (fun r => P.label r = ℓ), R r u v := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            simp only [M, Matrix.sum_apply]
      _ = ∑ r : Fin P.rows, R r u v := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := P.label) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ r : Fin P.rows, c u r * (∑ k : Fin P.cols, P.mat r k * ψ v k) := rfl
      _ = ∑ k : Fin P.cols, (∑ r : Fin P.rows, c u r * P.mat r k) * ψ v k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ k : Fin P.cols, P.target k * ψ v k :=
            Finset.sum_congr rfl fun k _ => by rw [hc_span u k]
      _ = 1 := hψ1 v
  · calc (∑ ℓ : L, (M ℓ).rank)
        ≤ ∑ ℓ : L, ∑ r ∈ Finset.univ.filter (fun r => P.label r = ℓ), (R r).rank :=
            Finset.sum_le_sum fun ℓ _ => matrix_rank_sum_le _ _
      _ ≤ ∑ ℓ : L, ∑ _r ∈ Finset.univ.filter (fun r => P.label r = ℓ), (1 : Nat) :=
            Finset.sum_le_sum fun ℓ _ =>
              Finset.sum_le_sum fun r _ => rank_outer_le_one (fun u => c u r) (b r)
      _ = ∑ r : Fin P.rows, (1 : Nat) := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := P.label) (fun _ _ => Finset.mem_univ _)]
      _ = P.rows := by simp

/-- Converse direction of the unified matrix-rank-sum characterization: any matrix decomposition
with rank sum `m` yields a labeled span program with `∑ ℓ, (M ℓ).rank` rows computing `f`. -/
private theorem rank_decomp_to_labeledSP {F : Type} [Field F] {n : Nat} {L : Type}
    [Fintype L] [DecidableEq L] (act : L → Assignment n → Bool)
    (f : Assignment n → Bool) (M : L → Matrix (OneInput f) (ZeroInput f) F)
    (hsupp : ∀ ℓ u v, (act ℓ u.1 = false ∨ act ℓ v.1 = true) → M ℓ u v = 0)
    (hsum : ∀ u v, (∑ ℓ : L, M ℓ u v) = 1) :
    ∃ P : LabeledSP F n L, (∀ x, P.Accepts act x ↔ f x = true) ∧
      P.rows = ∑ ℓ : L, (M ℓ).rank := by
  classical
  -- Row space of `M ℓ` as `LinearMap.range (M ℓ).transpose.mulVecLin ⊆ (ZeroInput f → F)`.
  let rowSpace : L → Submodule F (ZeroInput f → F) :=
    fun ℓ => LinearMap.range (M ℓ).transpose.mulVecLin
  have hfinrank : ∀ ℓ : L, Module.finrank F (rowSpace ℓ) = (M ℓ).rank := fun ℓ => by
    change (M ℓ).transpose.rank = (M ℓ).rank
    exact Matrix.rank_transpose (M ℓ)
  let basisRow : (ℓ : L) → Module.Basis (Fin (M ℓ).rank) F (rowSpace ℓ) :=
    fun ℓ => Module.finBasisOfFinrankEq F (rowSpace ℓ) (hfinrank ℓ)
  let RowIdx : Type := Σ ℓ : L, Fin (M ℓ).rank
  let eRow : RowIdx ≃ Fin (Fintype.card RowIdx) := Fintype.equivFin RowIdx
  let eCol : ZeroInput f ≃ Fin (Fintype.card (ZeroInput f)) := Fintype.equivFin (ZeroInput f)
  let P : LabeledSP F n L := {
    rows := Fintype.card RowIdx
    cols := Fintype.card (ZeroInput f)
    label := fun r => (eRow.symm r).1
    mat := fun r k => ((basisRow (eRow.symm r).1 (eRow.symm r).2 : ZeroInput f → F)) (eCol.symm k)
    target := fun _ => 1
  }
  refine ⟨P, fun x => ⟨?_, ?_⟩, ?_⟩
  · -- Soundness: if `P` accepts `x`, then `f x = true`.
    intro hacc
    by_contra hne
    have hfx : f x = false := Bool.eq_false_iff.mpr hne
    let v : ZeroInput f := ⟨x, hfx⟩
    let ψ : Fin P.cols → F := Pi.single (eCol v) (1 : F)
    apply labeledSP_rejects_of_dual act P x ψ
    · have h1 : (∑ k : Fin P.cols, P.target k * ψ k) = 1 := by
        simp [P, ψ, Pi.single_apply]
      rw [h1]
      exact one_ne_zero
    · intro r hr
      have hact : act (eRow.symm r).1 v.1 = true := hr
      have hmem : ((basisRow (eRow.symm r).1 (eRow.symm r).2 : ZeroInput f → F)) ∈
          rowSpace (eRow.symm r).1 := (basisRow (eRow.symm r).1 (eRow.symm r).2).2
      obtain ⟨w, hw⟩ := hmem
      have hval : ((basisRow (eRow.symm r).1 (eRow.symm r).2 : ZeroInput f → F)) v = 0 := by
        rw [← hw]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [hsupp (eRow.symm r).1 u v (Or.inr hact), zero_mul]
      have hdot : (∑ k : Fin P.cols, P.mat r k * ψ k) =
          ((basisRow (eRow.symm r).1 (eRow.symm r).2 : ZeroInput f → F)) v := by
        simp only [P, ψ, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
      rw [hdot, hval]
    exact hacc
  · -- Completeness: if `f x = true`, then `P` accepts `x`.
    intro hfx
    let u : OneInput f := ⟨x, hfx⟩
    have hrow_mem : ∀ ℓ : L, (fun v : ZeroInput f => M ℓ u v) ∈ rowSpace ℓ := by
      intro ℓ
      refine ⟨Pi.single u (1 : F), ?_⟩
      funext v
      simp
    let coeffIdx : RowIdx → F := fun idx =>
      if act idx.1 x = true then
        (basisRow idx.1).repr ⟨fun v => M idx.1 u v, hrow_mem idx.1⟩ idx.2
      else 0
    refine ⟨fun r => coeffIdx (eRow.symm r), ?_, ?_⟩
    · intro r hf
      dsimp only [P] at hf
      simp [coeffIdx, hf]
    · intro k
      let v : ZeroInput f := eCol.symm k
      have hsum_idx : (∑ r : Fin P.rows, coeffIdx (eRow.symm r) * P.mat r k) =
          ∑ idx : RowIdx, coeffIdx idx *
            ((basisRow idx.1 idx.2 : ZeroInput f → F)) v := by
        change (∑ r : Fin (Fintype.card RowIdx), coeffIdx (eRow.symm r) * P.mat r k) = _
        rw [← Equiv.sum_comp eRow]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have he : eRow.symm (eRow idx) = idx := Equiv.symm_apply_apply eRow idx
        dsimp only [P, v]
        rw [he]
      rw [hsum_idx, Fintype.sum_sigma]
      have hinner : ∀ ℓ : L,
          (∑ j : Fin (M ℓ).rank,
            coeffIdx ⟨ℓ, j⟩ * ((basisRow ℓ j : ZeroInput f → F)) v) = M ℓ u v := by
        intro ℓ
        cases hact : act ℓ x with
        | false =>
            have h0 : M ℓ u v = 0 := hsupp ℓ u v (Or.inl hact)
            rw [h0]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [coeffIdx, hact]
        | true =>
            have hlin := (basisRow ℓ).sum_repr ⟨fun v' => M ℓ u v', hrow_mem ℓ⟩
            have hval := congrFun (congrArg Subtype.val hlin) v
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hval
            simpa [coeffIdx, hact] using hval
      simp_rw [hinner]
      exact hsum u v
  · simp [P, RowIdx, Fintype.card_sigma]

/-- **Gál (2001) Theorem 2.1 — Exact Matrix-Rank-Sum Characterization of Monotone Span Program
Size (`gal01_msp_size_char`):**
Over any field `F`, a Boolean function `f : Assignment n → Bool` has a monotone span program with
at most `m` rows if and only if the all-ones matrix on `OneInput f × ZeroInput f` can be written as
`∑ i, M i` where each `M i` vanishes whenever `u.1 i = false ∨ v.1 i = true` and
`∑ i, (M i).rank ≤ m`. -/
theorem gal01_msp_size_char {F : Type} [Field F] {n : Nat}
    (f : Assignment n → Bool) (m : Nat) :
    (∃ P : MonotoneSpanProgram F n, MSPComputes P f ∧ P.rows ≤ m) ↔
      ∃ M : Fin n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ i u v, (u.1 i = false ∨ v.1 i = true) → M i u v = 0) ∧
        (∀ u v, (∑ i : Fin n, M i u v) = 1) ∧
        (∑ i : Fin n, (M i).rank) ≤ m := by
  let act : Fin n → Assignment n → Bool := fun i x => x i
  constructor
  · rintro ⟨P, hP, hrows⟩
    let Q : LabeledSP F n (Fin n) := ⟨P.rows, P.cols, P.label, P.mat, P.target⟩
    have hQ : ∀ x, Q.Accepts act x ↔ f x = true := fun x => hP x
    obtain ⟨M, hsupp, hsum, hrk⟩ := labeledSP_to_rank_decomp act f Q hQ
    exact ⟨M, hsupp, hsum, hrk.trans hrows⟩
  · rintro ⟨M, hsupp, hsum, hrk⟩
    obtain ⟨Q, hQ, hrows⟩ := rank_decomp_to_labeledSP act f M hsupp hsum
    let P : MonotoneSpanProgram F n := ⟨Q.rows, Q.cols, Q.label, Q.mat, Q.target⟩
    exact ⟨P, fun x => hQ x, by simpa [P, hrows] using hrk⟩

/-- **Gál (2001) Theorem 2.1 — Exact Matrix-Rank-Sum Characterization of General Span Program
Size (`gal01_sp_size_char`):**
Over any field `F`, a Boolean function `f : Assignment n → Bool` has a general (non-monotone) span
program with at most `m` rows if and only if the all-ones matrix on `OneInput f × ZeroInput f`
decomposes as `∑ ℓ : Lit n, M ℓ` where each `M ℓ` vanishes whenever
`ℓ.eval u.1 = false ∨ ℓ.eval v.1 = true` and `∑ ℓ, (M ℓ).rank ≤ m`. -/
theorem gal01_sp_size_char {F : Type} [Field F] {n : Nat}
    (f : Assignment n → Bool) (m : Nat) :
    (∃ S : SpanProgram F n, SPComputes S f ∧ S.rows ≤ m) ↔
      ∃ M : Lit n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ ℓ u v, (ℓ.eval u.1 = false ∨ ℓ.eval v.1 = true) → M ℓ u v = 0) ∧
        (∀ u v, (∑ ℓ : Lit n, M ℓ u v) = 1) ∧
        (∑ ℓ : Lit n, (M ℓ).rank) ≤ m := by
  let act : Lit n → Assignment n → Bool := fun ℓ x => ℓ.eval x
  constructor
  · rintro ⟨S, hS, hrows⟩
    let Q : LabeledSP F n (Lit n) := ⟨S.rows, S.cols, S.label, S.mat, S.target⟩
    have hQ : ∀ x, Q.Accepts act x ↔ f x = true := fun x => hS x
    obtain ⟨M, hsupp, hsum, hrk⟩ := labeledSP_to_rank_decomp act f Q hQ
    exact ⟨M, hsupp, hsum, hrk.trans hrows⟩
  · rintro ⟨M, hsupp, hsum, hrk⟩
    obtain ⟨Q, hQ, hrows⟩ := rank_decomp_to_labeledSP act f M hsupp hsum
    let S : SpanProgram F n := ⟨Q.rows, Q.cols, Q.label, Q.mat, Q.target⟩
    exact ⟨S, fun x => hQ x, by simpa [S, hrows] using hrk⟩

/-- Every monotone Boolean function `f : Assignment n → Bool` is computed by a monotone span
program over any field `F`. -/
theorem exists_msp_of_isMonotone {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} (hf : IsMonotoneFn f) :
    ∃ P : MonotoneSpanProgram F n, MSPComputes P f := by
  classical
  have hwit : ∀ (u : OneInput f) (v : ZeroInput f), ∃ i : Fin n, u.1 i = true ∧ v.1 i = false := by
    intro u v
    obtain ⟨i, -, -, hu, hv⟩ := PNP.MonotoneSpanProgramAndKWCore.kwRel_total hf u.2 v.2
    exact ⟨i, hu, hv⟩
  choose wit hwit_u hwit_v using hwit
  let M : Fin n → Matrix (OneInput f) (ZeroInput f) F :=
    fun i => Matrix.of fun u v => if wit u v = i then 1 else 0
  have hdec :
      ∃ M' : Fin n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ i u v, (u.1 i = false ∨ v.1 i = true) → M' i u v = 0) ∧
        (∀ u v, (∑ i : Fin n, M' i u v) = 1) ∧
        (∑ i : Fin n, (M' i).rank) ≤ ∑ i : Fin n, (M i).rank := by
    refine ⟨M, ?_, ?_, le_rfl⟩
    · intro i u v hcond
      simp only [M, Matrix.of_apply]
      split_ifs with heq
      · subst heq
        rcases hcond with hf1 | ht1
        · rw [hwit_u u v] at hf1; cases hf1
        · rw [hwit_v u v] at ht1; cases ht1
      · rfl
    · intro u v
      simp [M]
  obtain ⟨P, hP, -⟩ := (gal01_msp_size_char (F := F) f (∑ i : Fin n, (M i).rank)).mpr hdec
  exact ⟨P, hP⟩

/-- Every Boolean function `f : Assignment n → Bool` is computed by a general span program over any
field `F`. -/
theorem exists_sp_of_fn {F : Type} [Field F] {n : Nat} (f : Assignment n → Bool) :
    ∃ S : SpanProgram F n, SPComputes S f := by
  classical
  have hwit : ∀ (u : OneInput f) (v : ZeroInput f),
      ∃ ℓ : Lit n, ℓ.eval u.1 = true ∧ ℓ.eval v.1 = false := by
    intro u v
    have hne : u.1 ≠ v.1 := by
      intro heq
      have := u.2
      rw [heq, v.2] at this
      exact Bool.false_ne_true this
    have hex : ∃ i : Fin n, u.1 i ≠ v.1 i := by
      by_contra hall
      apply hne
      funext i
      exact Classical.not_not.mp fun h => hall ⟨i, h⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨⟨i, u.1 i⟩, by simp [Lit.eval], ?_⟩
    simp only [Lit.eval, beq_eq_false_iff_ne]
    exact Ne.symm hi
  choose wit hwit_u hwit_v using hwit
  let M : Lit n → Matrix (OneInput f) (ZeroInput f) F :=
    fun ℓ => Matrix.of fun u v => if wit u v = ℓ then 1 else 0
  have hdec :
      ∃ M' : Lit n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ ℓ u v, (ℓ.eval u.1 = false ∨ ℓ.eval v.1 = true) → M' ℓ u v = 0) ∧
        (∀ u v, (∑ ℓ : Lit n, M' ℓ u v) = 1) ∧
        (∑ ℓ : Lit n, (M' ℓ).rank) ≤ ∑ ℓ : Lit n, (M ℓ).rank := by
    refine ⟨M, ?_, ?_, le_rfl⟩
    · intro ℓ u v hcond
      simp only [M, Matrix.of_apply]
      split_ifs with heq
      · subst heq
        rcases hcond with hf1 | ht1
        · rw [hwit_u u v] at hf1; cases hf1
        · rw [hwit_v u v] at ht1; cases ht1
      · rfl
    · intro u v
      simp [M]
  obtain ⟨S, hS, -⟩ := (gal01_sp_size_char (F := F) f (∑ ℓ : Lit n, (M ℓ).rank)).mpr hdec
  exact ⟨S, hS⟩

/-- If `P` computes `f`, then `minMSPSize F f ≤ P.size`. -/
theorem minMSPSize_le_of_computes {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} {P : MonotoneSpanProgram F n} (hP : MSPComputes P f) :
    minMSPSize F f ≤ P.size :=
  Nat.sInf_le ⟨P, hP, le_rfl⟩

/-- `minMSPSize F f ≤ m` whenever `MSPSizeLE F f m`. -/
theorem minMSPSize_le_of_sizeLE {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} {m : Nat} (hm : MSPSizeLE F f m) :
    minMSPSize F f ≤ m :=
  Nat.sInf_le hm

/-- For every monotone `f`, `minMSPSize F f` is attained by some monotone span program computing
`f`. -/
theorem exists_min_msp {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} (hf : IsMonotoneFn f) :
    ∃ P : MonotoneSpanProgram F n, MSPComputes P f ∧ P.size = minMSPSize F f := by
  obtain ⟨P₀, hP₀⟩ := exists_msp_of_isMonotone (F := F) hf
  have hne : {m : Nat | MSPSizeLE F f m}.Nonempty := ⟨P₀.size, P₀, hP₀, le_rfl⟩
  obtain ⟨P, hP, hle⟩ := Nat.sInf_mem hne
  exact ⟨P, hP, le_antisymm hle (minMSPSize_le_of_computes hP)⟩

/-- Lower-bound transfer for `minMSPSize`: if every `P` computing `f` has `s ≤ P.size`, and `f` is
monotone, then `s ≤ minMSPSize F f`. -/
theorem le_minMSPSize_of_lb {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} (hf : IsMonotoneFn f) {s : Nat}
    (hlb : ∀ P : MonotoneSpanProgram F n, MSPComputes P f → s ≤ P.size) :
    s ≤ minMSPSize F f := by
  obtain ⟨P, hP, heq⟩ := exists_min_msp (F := F) hf
  rw [← heq]
  exact hlb P hP

/-- Exact equality `minMSPSize F f = sInf {m | ∃ M, ...}` expressing `minMSPSize` directly as the
minimum rank sum over Gál's Theorem 2.1 decompositions. -/
theorem minMSPSize_eq_sInf_rank_sum {F : Type} [Field F] {n : Nat}
    (f : Assignment n → Bool) :
    minMSPSize F f =
      sInf {m : Nat | ∃ M : Fin n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ i u v, (u.1 i = false ∨ v.1 i = true) → M i u v = 0) ∧
        (∀ u v, (∑ i : Fin n, M i u v) = 1) ∧
        (∑ i : Fin n, (M i).rank) ≤ m} := by
  unfold minMSPSize
  congr 1
  ext m
  exact gal01_msp_size_char f m

/-- Exact equality expressing `minSPSize` as the minimum rank sum over literal-indexed
decompositions. -/
theorem minSPSize_eq_sInf_rank_sum {F : Type} [Field F] {n : Nat}
    (f : Assignment n → Bool) :
    minSPSize F f =
      sInf {m : Nat | ∃ M : Lit n → Matrix (OneInput f) (ZeroInput f) F,
        (∀ ℓ u v, (ℓ.eval u.1 = false ∨ ℓ.eval v.1 = true) → M ℓ u v = 0) ∧
        (∀ u v, (∑ ℓ : Lit n, M ℓ u v) = 1) ∧
        (∑ ℓ : Lit n, (M ℓ).rank) ≤ m} := by
  unfold minSPSize
  congr 1
  ext m
  exact gal01_sp_size_char f m

end MatrixChar

/-! ## Section 2: Linear Secret-Sharing Schemes (`LSSS`) and Exact Size Equivalence -/

section LSSS

/-- A **valid monotone access structure** on `n` parties is a monotone Boolean function for which
the empty coalition is unauthorized (`f (fun _ => false) = false`). -/
def IsValidAccessStructure {n : Nat} (f : Assignment n → Bool) : Prop :=
  IsMonotoneFn f ∧ f (fun _ => false) = false

/-- A **Linear Secret-Sharing Scheme (`LSSS F n`)** over a field `F` for `n` parties:
the dealer holds a secret `s : F` and randomness `ρ : Fin randDim → F`, and computes `shares`
field-element shares distributed to parties via `owner : Fin shares → Fin n` using linear
functionals `s ↦ secretCoeff j * s + ∑ k, randCoeff j k * ρ k`. -/
structure LSSS (F : Type) [Field F] (n : Nat) where
  -- Total number of field-element shares distributed across all parties.
  shares : Nat
  -- Number of random field elements sampled by the dealer.
  randDim : Nat
  -- Party receiving each share.
  owner : Fin shares → Fin n
  -- Coefficient of the secret in each share.
  secretCoeff : Fin shares → F
  -- Coefficients of the randomness vector in each share.
  randCoeff : Fin shares → Fin randDim → F

/-- Total share size of a linear secret-sharing scheme. -/
def LSSS.size {F : Type} [Field F] {n : Nat} (L : LSSS F n) : Nat :=
  L.shares

/-- The share-generation (dealing) map: given secret `s` and randomness `ρ`, outputs the `j`-th
share. -/
def LSSS.deal {F : Type} [Field F] {n : Nat} (L : LSSS F n)
    (s : F) (ρ : Fin L.randDim → F) (j : Fin L.shares) : F :=
  L.secretCoeff j * s + ∑ k : Fin L.randDim, L.randCoeff j k * ρ k

/-- Linear reconstruction on coalition `u`: there exist reconstruction weights supported on shares
held by parties in `u` that recover every secret `s` identically across all randomness `ρ`. -/
def LSSS.Reconstructs {F : Type} [Field F] {n : Nat} (L : LSSS F n) (u : Assignment n) : Prop :=
  ∃ lam : Fin L.shares → F,
    (∀ j : Fin L.shares, u (L.owner j) = false → lam j = 0) ∧
    ∀ (s : F) (ρ : Fin L.randDim → F), (∑ j : Fin L.shares, lam j * L.deal s ρ j) = s

/-- Perfect privacy on unauthorized coalition `u`: for any two secrets `s₁, s₂` and any randomness
`ρ₁`, there exists randomness `ρ₂` producing the exact same share view for every party in `u`. -/
def LSSS.PerfectlyPrivate {F : Type} [Field F] {n : Nat} (L : LSSS F n) (u : Assignment n) : Prop :=
  ∀ (s₁ s₂ : F) (ρ₁ : Fin L.randDim → F),
    ∃ ρ₂ : Fin L.randDim → F,
      ∀ j : Fin L.shares, u (L.owner j) = true → L.deal s₁ ρ₁ j = L.deal s₂ ρ₂ j

/-- `L` **realizes** the access structure `f` when every authorized coalition linearly reconstructs
the secret and every unauthorized coalition enjoys perfect privacy. -/
def LSSS.Realizes {F : Type} [Field F] {n : Nat} (L : LSSS F n)
    (f : Assignment n → Bool) : Prop :=
  ∀ u : Assignment n, (f u = true → L.Reconstructs u) ∧ (f u = false → L.PerfectlyPrivate u)

/-- `f` admits a linear secret-sharing scheme over `F` with at most `m` total shares. -/
def LSSSSizeLE (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) (m : Nat) : Prop :=
  ∃ L : LSSS F n, L.Realizes f ∧ L.size ≤ m

/-- Minimum total share size of a linear secret-sharing scheme over `F` realizing `f`. -/
noncomputable def minLSSSSize (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) : Nat :=
  sInf {m : Nat | LSSSSizeLE F f m}

/-- **Dual characterization of perfect privacy:** an unauthorized coalition `u` has perfect privacy
if and only if there exists a randomness shift `w : Fin L.randDim → F` cancelling the secret
coefficient on every share owned by `u`. -/
theorem lsss_perfectlyPrivate_iff_dual {F : Type} [Field F] {n : Nat}
    (L : LSSS F n) (u : Assignment n) :
    L.PerfectlyPrivate u ↔
      ∃ w : Fin L.randDim → F,
        ∀ j : Fin L.shares, u (L.owner j) = true →
          L.secretCoeff j + (∑ k : Fin L.randDim, L.randCoeff j k * w k) = 0 := by
  constructor
  · intro hpriv
    obtain ⟨ρ₂, hρ₂⟩ := hpriv 1 0 (fun _ => 0)
    refine ⟨fun k => -ρ₂ k, fun j hj => ?_⟩
    have h := hρ₂ j hj
    simp only [LSSS.deal, mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    calc L.secretCoeff j + ∑ k, L.randCoeff j k * (-ρ₂ k)
        = (∑ k, L.randCoeff j k * ρ₂ k) + ∑ k, -(L.randCoeff j k * ρ₂ k) := by
            rw [h]; simp only [mul_neg]
      _ = 0 := by simp [Finset.sum_neg_distrib]
  · rintro ⟨w, hw⟩ s₁ s₂ ρ₁
    refine ⟨fun k => ρ₁ k + (s₂ - s₁) * w k, fun j hj => ?_⟩
    simp only [LSSS.deal]
    have hcancel := hw j hj
    have hsum : (∑ k : Fin L.randDim, L.randCoeff j k * (ρ₁ k + (s₂ - s₁) * w k)) =
        (∑ k : Fin L.randDim, L.randCoeff j k * ρ₁ k) +
          (s₂ - s₁) * (∑ k : Fin L.randDim, L.randCoeff j k * w k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hneg : (∑ k : Fin L.randDim, L.randCoeff j k * w k) = -L.secretCoeff j :=
      eq_neg_of_add_eq_zero_right hcancel
    rw [hneg]
    ring

/-- **Information-theoretic counting perfect secrecy over finite fields:**
If `L` is perfectly private on `u`, then for every pair of secrets `s₁, s₂ : F` and every observed
share vector `y`, the number of randomness vectors `ρ` consistent with `y` on `u` is identical
under `s₁` and `s₂`. -/
theorem lsss_perfect_privacy_card_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat}
    (L : LSSS F n) (u : Assignment n) (hpriv : L.PerfectlyPrivate u)
    (s₁ s₂ : F) (y : Fin L.shares → F) :
    (Finset.univ.filter fun ρ : Fin L.randDim → F =>
        ∀ j : Fin L.shares, u (L.owner j) = true → L.deal s₁ ρ j = y j).card =
    (Finset.univ.filter fun ρ : Fin L.randDim → F =>
        ∀ j : Fin L.shares, u (L.owner j) = true → L.deal s₂ ρ j = y j).card := by
  obtain ⟨w, hw⟩ := (lsss_perfectlyPrivate_iff_dual L u).mp hpriv
  refine Finset.card_bij (fun ρ _ => fun k => ρ k + (s₂ - s₁) * w k) ?_ ?_ ?_
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro j hj
    have hcancel := hw j hj
    have hneg : (∑ k : Fin L.randDim, L.randCoeff j k * w k) = -L.secretCoeff j :=
      eq_neg_of_add_eq_zero_right hcancel
    have hdeal : L.deal s₂ (fun k => ρ k + (s₂ - s₁) * w k) j = L.deal s₁ ρ j := by
      simp only [LSSS.deal]
      have hsum : (∑ k : Fin L.randDim, L.randCoeff j k * (ρ k + (s₂ - s₁) * w k)) =
          (∑ k : Fin L.randDim, L.randCoeff j k * ρ k) +
            (s₂ - s₁) * (∑ k : Fin L.randDim, L.randCoeff j k * w k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum, hneg]
      ring
    rw [hdeal, hρ j hj]
  · intro ρ₁ _ ρ₂ _ heq
    funext k
    have hk := congrFun heq k
    exact add_right_cancel hk
  · intro ρ₂ hρ₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ₂
    refine ⟨fun k => ρ₂ k - (s₂ - s₁) * w k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hcancel := hw j hj
      have hneg : (∑ k : Fin L.randDim, L.randCoeff j k * w k) = -L.secretCoeff j :=
        eq_neg_of_add_eq_zero_right hcancel
      have hdeal : L.deal s₁ (fun k => ρ₂ k - (s₂ - s₁) * w k) j = L.deal s₂ ρ₂ j := by
        simp only [LSSS.deal]
        have hsum : (∑ k : Fin L.randDim, L.randCoeff j k * (ρ₂ k - (s₂ - s₁) * w k)) =
            (∑ k : Fin L.randDim, L.randCoeff j k * ρ₂ k) -
              (s₂ - s₁) * (∑ k : Fin L.randDim, L.randCoeff j k * w k) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum, hneg]
        ring
      rw [hdeal, hρ₂ j hj]
    · funext k; ring

/-- Convert a linear secret-sharing scheme `L : LSSS F n` into a monotone span program of exact
same size `L.shares` whose target vector is the standard unit vector `e₀`. -/
def lsssToMSP {F : Type} [Field F] {n : Nat} (L : LSSS F n) : MonotoneSpanProgram F n where
  rows := L.shares
  cols := L.randDim + 1
  label := L.owner
  mat := fun j k => Fin.cases (L.secretCoeff j) (fun k' => L.randCoeff j k') k
  target := fun k => Fin.cases 1 (fun _ => 0) k

/-- `L.Reconstructs u` holds if and only if `lsssToMSP L` accepts `u`. -/
theorem lsss_reconstructs_iff_mspAccepts {F : Type} [Field F] {n : Nat}
    (L : LSSS F n) (u : Assignment n) :
    L.Reconstructs u ↔ mspAccepts (lsssToMSP L) u := by
  constructor
  · rintro ⟨lam, hsupp, hrec⟩
    refine ⟨lam, hsupp, fun k => ?_⟩
    refine Fin.cases ?_ (fun k' => ?_) k
    · change (∑ j : Fin L.shares, lam j * L.secretCoeff j) = 1
      have h1 := hrec 1 (fun _ => 0)
      simpa [LSSS.deal] using h1
    · change (∑ j : Fin L.shares, lam j * L.randCoeff j k') = 0
      have h0 := hrec 0 (Pi.single k' (1 : F))
      have hsimp : (∑ j : Fin L.shares, lam j * L.deal 0 (Pi.single k' 1) j) =
          ∑ j : Fin L.shares, lam j * L.randCoeff j k' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [LSSS.deal, Pi.single_apply]
      rw [hsimp] at h0
      exact h0
  · rintro ⟨lam, hsupp, hspan⟩
    have hspan' : ∀ k : Fin (L.randDim + 1),
        (∑ j : Fin L.shares, lam j * (lsssToMSP L).mat j k) = (lsssToMSP L).target k := hspan
    refine ⟨lam, hsupp, fun s ρ => ?_⟩
    have hsec : (∑ j : Fin L.shares, lam j * L.secretCoeff j) = 1 := by
      simpa [lsssToMSP] using hspan' 0
    have hrand : ∀ k' : Fin L.randDim, (∑ j : Fin L.shares, lam j * L.randCoeff j k') = 0 :=
      fun k' => by simpa [lsssToMSP] using hspan' k'.succ
    calc (∑ j : Fin L.shares, lam j * L.deal s ρ j)
        = (∑ j : Fin L.shares, lam j * L.secretCoeff j) * s +
            ∑ k' : Fin L.randDim, (∑ j : Fin L.shares, lam j * L.randCoeff j k') * ρ k' := by
            simp only [LSSS.deal, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
              mul_assoc]
            congr 1
            rw [Finset.sum_comm]
      _ = 1 * s + ∑ _k' : Fin L.randDim, 0 * ρ _k' := by
            rw [hsec]
            congr 1
            refine Finset.sum_congr rfl fun k' _ => by rw [hrand k']
      _ = s := by simp

/-- `L.PerfectlyPrivate u` holds if and only if `lsssToMSP L` rejects `u`. -/
theorem lsss_perfectlyPrivate_iff_not_mspAccepts {F : Type} [Field F] {n : Nat}
    (L : LSSS F n) (u : Assignment n) :
    L.PerfectlyPrivate u ↔ ¬ mspAccepts (lsssToMSP L) u := by
  rw [lsss_perfectlyPrivate_iff_dual, PNP.MonotoneSpanProgramAndKWCore.not_mspAccepts_iff_dual]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Fin.cases 1 w, ?_, fun j hj => ?_⟩
    · change (∑ k : Fin (L.randDim + 1), (lsssToMSP L).target k * Fin.cases 1 w k) = 1
      rw [Fin.sum_univ_succ]
      simp [lsssToMSP]
    · change (∑ k : Fin (L.randDim + 1), (lsssToMSP L).mat j k * Fin.cases 1 w k) = 0
      rw [Fin.sum_univ_succ]
      simpa [lsssToMSP] using hw j hj
  · rintro ⟨ψ, h1, horth⟩
    let ψ' : Fin (L.randDim + 1) → F := ψ
    have h1' : (∑ k : Fin (L.randDim + 1), (lsssToMSP L).target k * ψ' k) = 1 := h1
    have hψ0 : ψ' 0 = 1 := by
      rw [Fin.sum_univ_succ] at h1'
      simpa [lsssToMSP] using h1'
    refine ⟨fun k => ψ' k.succ, fun j hj => ?_⟩
    have h0 : (∑ k : Fin (L.randDim + 1), (lsssToMSP L).mat j k * ψ' k) = 0 := horth j hj
    rw [Fin.sum_univ_succ] at h0
    simpa [lsssToMSP, hψ0] using h0

/-- A linear secret-sharing scheme `L` realizes `f` if and only if `lsssToMSP L` computes `f`. -/
theorem lsss_realizes_iff_mspComputes {F : Type} [Field F] {n : Nat}
    (L : LSSS F n) (f : Assignment n → Bool) :
    L.Realizes f ↔ MSPComputes (lsssToMSP L) f := by
  constructor
  · intro hreal u
    constructor
    · intro hacc
      by_contra hne
      have hf : f u = false := Bool.eq_false_iff.mpr hne
      exact (lsss_perfectlyPrivate_iff_not_mspAccepts L u).mp ((hreal u).2 hf) hacc
    · intro ht
      exact (lsss_reconstructs_iff_mspAccepts L u).mp ((hreal u).1 ht)
  · intro hcomp u
    refine ⟨fun ht => (lsss_reconstructs_iff_mspAccepts L u).mpr ((hcomp u).mpr ht), fun hf => ?_⟩
    rw [lsss_perfectlyPrivate_iff_not_mspAccepts]
    intro hacc
    have ht := (hcomp u).mp hacc
    rw [hf] at ht
    exact Bool.false_ne_true ht

/-- Convert any monotone span program `P` with a nonzero target coordinate `P.target k₀ ≠ 0` into
a linear secret-sharing scheme of exact same size `P.rows` via an invertible column-space change of
basis normalizing `P.target` to the unit vector `e₀`. -/
def mspToLSSS {F : Type} [Field F] {n : Nat} (P : MonotoneSpanProgram F n)
    {c' : Nat} (hcols : P.cols = c' + 1) (k₀ : Fin P.cols) : LSSS F n :=
  let e : Fin (c' + 1) ≃ Fin P.cols := finCongr hcols.symm
  let k₀' : Fin (c' + 1) := e.symm k₀
  let t₀ : F := P.target k₀
  { shares := P.rows
    randDim := c'
    owner := P.label
    secretCoeff := fun r => t₀⁻¹ * P.mat r k₀
    randCoeff := fun r k =>
      P.mat r (e (k₀'.succAbove k)) - (P.target (e (k₀'.succAbove k)) * t₀⁻¹) * P.mat r k₀ }

/-- When `P.target k₀ ≠ 0`, `mspToLSSS P hcols k₀` has size `P.size` and its associated span
program accepts the exact same inputs as `P`. -/
theorem mspToLSSS_accepts_iff {F : Type} [Field F] {n : Nat}
    (P : MonotoneSpanProgram F n) {c' : Nat} (hcols : P.cols = c' + 1)
    (k₀ : Fin P.cols) (ht₀ : P.target k₀ ≠ 0) (u : Assignment n) :
    mspAccepts (lsssToMSP (mspToLSSS P hcols k₀)) u ↔ mspAccepts P u := by
  let e : Fin (c' + 1) ≃ Fin P.cols := finCongr hcols.symm
  let k₀' : Fin (c' + 1) := e.symm k₀
  let t₀ : F := P.target k₀
  have hek₀ : e k₀' = k₀ := Equiv.apply_symm_apply e k₀
  constructor
  · rintro ⟨coeff, hsupp, hspan⟩
    refine ⟨coeff, hsupp, fun k => ?_⟩
    have hspan' : ∀ col : Fin (c' + 1),
        (∑ r : Fin P.rows, coeff r * (lsssToMSP (mspToLSSS P hcols k₀)).mat r col) =
          (lsssToMSP (mspToLSSS P hcols k₀)).target col := hspan
    have h0 : (∑ r : Fin P.rows, coeff r * (t₀⁻¹ * P.mat r k₀)) = 1 := by
      simpa [lsssToMSP, mspToLSSS, t₀] using hspan' 0
    have hsum_k₀ : (∑ r : Fin P.rows, coeff r * P.mat r k₀) = t₀ := by
      have h1 : t₀⁻¹ * (∑ r : Fin P.rows, coeff r * P.mat r k₀) = 1 := by
        rw [Finset.mul_sum]
        simpa [mul_left_comm, mul_assoc] using h0
      calc (∑ r : Fin P.rows, coeff r * P.mat r k₀)
          = t₀ * (t₀⁻¹ * (∑ r : Fin P.rows, coeff r * P.mat r k₀)) := by
              rw [← mul_assoc, mul_inv_cancel₀ ht₀, one_mul]
        _ = t₀ * 1 := by rw [h1]
        _ = t₀ := mul_one t₀
    by_cases hk : k = k₀
    · subst hk; exact hsum_k₀
    · have hne' : e.symm k ≠ k₀' := fun h => hk (by rw [← hek₀, ← h, Equiv.apply_symm_apply])
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
      have hej : e (k₀'.succAbove j) = k := by rw [hj, Equiv.apply_symm_apply]
      have hsucc : (∑ r : Fin P.rows,
          coeff r * (P.mat r (e (k₀'.succAbove j)) -
            P.target (e (k₀'.succAbove j)) * t₀⁻¹ * P.mat r k₀)) = 0 := by
        simpa [lsssToMSP, mspToLSSS, e, k₀', t₀] using hspan' j.succ
      rw [hej] at hsucc
      have hrew : (∑ r : Fin P.rows,
            coeff r * (P.mat r k - P.target k * t₀⁻¹ * P.mat r k₀)) =
          (∑ r : Fin P.rows, coeff r * P.mat r k) -
            (P.target k * t₀⁻¹) * (∑ r : Fin P.rows, coeff r * P.mat r k₀) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hsum_k₀] at hsucc
      have hcancel : P.target k * t₀⁻¹ * t₀ = P.target k := by
        rw [mul_assoc, inv_mul_cancel₀ ht₀, mul_one]
      rw [hcancel] at hsucc
      exact sub_eq_zero.mp hsucc
  · rintro ⟨coeff, hsupp, hspan⟩
    refine ⟨coeff, hsupp, fun k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) k
    · change (∑ r : Fin P.rows, coeff r * (t₀⁻¹ * P.mat r k₀)) = 1
      calc (∑ r : Fin P.rows, coeff r * (t₀⁻¹ * P.mat r k₀))
          = t₀⁻¹ * (∑ r : Fin P.rows, coeff r * P.mat r k₀) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = t₀⁻¹ * t₀ := by rw [hspan k₀]
        _ = 1 := inv_mul_cancel₀ ht₀
    · change (∑ r : Fin P.rows,
          coeff r * (P.mat r (e (k₀'.succAbove j)) -
            P.target (e (k₀'.succAbove j)) * t₀⁻¹ * P.mat r k₀)) = 0
      have hrew : (∑ r : Fin P.rows,
            coeff r * (P.mat r (e (k₀'.succAbove j)) -
              P.target (e (k₀'.succAbove j)) * t₀⁻¹ * P.mat r k₀)) =
          (∑ r : Fin P.rows, coeff r * P.mat r (e (k₀'.succAbove j))) -
            P.target (e (k₀'.succAbove j)) * t₀⁻¹ *
              (∑ r : Fin P.rows, coeff r * P.mat r k₀) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hspan (e (k₀'.succAbove j)), hspan k₀, mul_assoc, inv_mul_cancel₀ ht₀,
        mul_one, sub_self]

/-- For every valid monotone access structure `f`, `LSSSSizeLE F f m` is equivalent to
`MSPSizeLE F f m`. -/
theorem lsssSizeLE_iff_mspSizeLE {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} (hf : IsValidAccessStructure f) (m : Nat) :
    LSSSSizeLE F f m ↔ MSPSizeLE F f m := by
  constructor
  · rintro ⟨L, hreal, hle⟩
    exact ⟨lsssToMSP L, (lsss_realizes_iff_mspComputes L f).mp hreal, hle⟩
  · rintro ⟨P, hP, hle⟩
    have hnot : ¬ mspAccepts P (fun _ => false) := by
      intro hacc
      have ht := (hP (fun _ => false)).mp hacc
      rw [hf.2] at ht
      exact Bool.false_ne_true ht
    have hne_target : ∃ k₀ : Fin P.cols, P.target k₀ ≠ 0 := by
      by_contra hall
      apply hnot
      refine ⟨fun _ => 0, fun _ _ => rfl, fun k => ?_⟩
      have hk0 : P.target k = 0 := Classical.not_not.mp fun h => hall ⟨k, h⟩
      simp [hk0]
    obtain ⟨k₀, ht₀⟩ := hne_target
    have hcols_pos : 0 < P.cols := Fin.pos k₀
    let c' : Nat := P.cols - 1
    have hcols : P.cols = c' + 1 := (Nat.sub_add_cancel hcols_pos).symm
    let L : LSSS F n := mspToLSSS P hcols k₀
    refine ⟨L, ?_, hle⟩
    rw [lsss_realizes_iff_mspComputes]
    intro u
    exact (mspToLSSS_accepts_iff P hcols k₀ ht₀ u).trans (hP u)

/-- **Exact Share-Size Equivalence (`minLSSSSize_eq_minMSPSize`):**
For every valid monotone access structure `f` and every field `F`, the minimum total share size of
a linear secret-sharing scheme over `F` realizing `f` equals the minimum monotone span program size
over `F` computing `f`. -/
theorem minLSSSSize_eq_minMSPSize {F : Type} [Field F] {n : Nat}
    {f : Assignment n → Bool} (hf : IsValidAccessStructure f) :
    minLSSSSize F f = minMSPSize F f := by
  unfold minLSSSSize minMSPSize
  congr 1
  ext m
  exact lsssSizeLE_iff_mspSizeLE hf m

end LSSS

/-! ## Section 3: Monotone Symmetric Branching Program (`mSBP`) Simulation -/

section MSBP

/-- A **monotone symmetric branching program** (undirected monotone contact scheme / switching
network) on `n` Boolean inputs: an undirected multigraph with `verts` vertices, distinguished
terminals `source` and `target`, and `edges` contacts each labelled by a positive input variable.
Its size is the number of contacts `edges`. -/
structure MonoSymmetricBP (n : Nat) where
  -- Number of vertices.
  verts : Nat
  -- Number of undirected contacts (edges), which is the program size.
  edges : Nat
  -- Distinguished source vertex.
  source : Fin verts
  -- Distinguished target vertex.
  target : Fin verts
  -- First endpoint of each contact.
  u : Fin edges → Fin verts
  -- Second endpoint of each contact.
  v : Fin edges → Fin verts
  -- Positive variable labelling each contact.
  label : Fin edges → Fin n

/-- Size of a monotone symmetric branching program (number of contacts). -/
def MonoSymmetricBP.size {n : Nat} (B : MonoSymmetricBP n) : Nat :=
  B.edges

/-- One undirected active-contact step between vertices `a` and `b` under assignment `x`. -/
def MonoSymmetricBP.ActiveStep {n : Nat} (B : MonoSymmetricBP n) (x : Assignment n)
    (a b : Fin B.verts) : Prop :=
  ∃ e : Fin B.edges, x (B.label e) = true ∧ ((B.u e = a ∧ B.v e = b) ∨ (B.v e = a ∧ B.u e = b))

/-- Active reachability between vertices `a` and `b` in `B` under assignment `x`. -/
def MonoSymmetricBP.Reachable {n : Nat} (B : MonoSymmetricBP n) (x : Assignment n)
    (a b : Fin B.verts) : Prop :=
  Relation.ReflTransGen (B.ActiveStep x) a b

/-- `B` accepts `x` when `B.target` is reachable from `B.source` via active contacts. -/
def MonoSymmetricBP.Accepts {n : Nat} (B : MonoSymmetricBP n) (x : Assignment n) : Prop :=
  B.Reachable x B.source B.target

/-- `B` computes `f` when it accepts exactly the `1`-inputs of `f`. -/
def MonoSymmetricBP.Computes {n : Nat} (B : MonoSymmetricBP n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, B.Accepts x ↔ f x = true

/-- Signed edge-incidence monotone span program simulating a monotone symmetric branching program
`B` over any field `F`: when `B.source = B.target` it uses `0` rows (`constTrueMSP`), and
otherwise it assigns each contact `e` the signed incidence vector
`Pi.single (B.v e) 1 - Pi.single (B.u e) 1` with target
`Pi.single B.target 1 - Pi.single B.source 1`. -/
def msbpToMSP (F : Type) [Field F] {n : Nat} (B : MonoSymmetricBP n) : MonotoneSpanProgram F n :=
  if _h : B.source = B.target then constTrueMSP
  else
    { rows := B.edges
      cols := B.verts
      label := B.label
      mat := fun e => Pi.single (B.v e) (1 : F) - Pi.single (B.u e) (1 : F)
      target := Pi.single B.target (1 : F) - Pi.single B.source (1 : F) }

/-- The incidence-vector simulation has size at most `B.size` (constant factor `1`). -/
theorem msbpToMSP_size_le (F : Type) [Field F] {n : Nat} (B : MonoSymmetricBP n) :
    (msbpToMSP F B).size ≤ B.size := by
  unfold msbpToMSP
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- **Exact simulation of monotone symmetric branching programs by monotone span programs over
every field `F`:** `msbpToMSP F B` accepts `x` if and only if `B` accepts `x`. -/
theorem msbpToMSP_accepts_iff (F : Type) [Field F] {n : Nat}
    (B : MonoSymmetricBP n) (x : Assignment n) :
    mspAccepts (msbpToMSP F B) x ↔ B.Accepts x := by
  classical
  unfold msbpToMSP
  split_ifs with hst
  · constructor
    · intro _
      rw [MonoSymmetricBP.Accepts, MonoSymmetricBP.Reachable, hst]
    · intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun k => k.elim0⟩
  · let P : MonotoneSpanProgram F n :=
      { rows := B.edges
        cols := B.verts
        label := B.label
        mat := fun e => Pi.single (B.v e) (1 : F) - Pi.single (B.u e) (1 : F)
        target := Pi.single B.target (1 : F) - Pi.single B.source (1 : F) }
    change mspAccepts P x ↔ B.Accepts x
    constructor
    · -- Soundness via cut potential dual vector `ψ w = 0` on source component, `1` outside.
      intro hacc
      by_contra hnot
      have hnot' : ¬ B.Reachable x B.source B.target := hnot
      let ψ : Fin B.verts → F := fun w => if B.Reachable x B.source w then 0 else 1
      refine mspRejects_of_dual P x ψ ?_ ?_ hacc
      · have hsrc : B.Reachable x B.source B.source := Relation.ReflTransGen.refl
        have hdot : (∑ k : Fin B.verts, P.target k * ψ k) = ψ B.target - ψ B.source := by
          simp only [P, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hdot]
        simp only [ψ, hsrc, hnot', ↓reduceIte, sub_zero]
        exact one_ne_zero
      · intro e he
        have hdot : (∑ k : Fin B.verts, P.mat e k * ψ k) = ψ (B.v e) - ψ (B.u e) := by
          simp only [P, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hdot]
        have hiff : B.Reachable x B.source (B.v e) ↔ B.Reachable x B.source (B.u e) := by
          constructor
          · intro hv
            exact Relation.ReflTransGen.tail hv ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
          · intro hu
            exact Relation.ReflTransGen.tail hu ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        simp [ψ, hiff]
    · -- Completeness: telescope along any active `source`-to-`target` path.
      intro hreach
      rw [PNP.MonotoneSpanProgramAndKWCore.mspAccepts_iff_mem_span]
      have hgen : ∀ w : Fin B.verts, B.Reachable x B.source w →
          (Pi.single w (1 : F) - Pi.single B.source (1 : F)) ∈
            Submodule.span F (PNP.MonotoneSpanProgramAndKWCore.activeRows P x) := by
        intro w hw
        induction hw with
        | refl =>
            rw [sub_self]
            exact Submodule.zero_mem _
        | tail _ hstep ih =>
            rename_i b c
            rcases hstep with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have hmem : P.mat e ∈
                  Submodule.span F (PNP.MonotoneSpanProgramAndKWCore.activeRows P x) :=
                Submodule.subset_span ⟨e, he, rfl⟩
              have hadd : Pi.single (B.v e) (1 : F) - Pi.single B.source (1 : F) =
                  (Pi.single (B.u e) (1 : F) - Pi.single B.source (1 : F)) + P.mat e := by
                funext k; simp [P]
              rw [hadd]
              exact Submodule.add_mem _ ih hmem
            · have hmem : P.mat e ∈
                  Submodule.span F (PNP.MonotoneSpanProgramAndKWCore.activeRows P x) :=
                Submodule.subset_span ⟨e, he, rfl⟩
              have hsub : Pi.single (B.u e) (1 : F) - Pi.single B.source (1 : F) =
                  (Pi.single (B.v e) (1 : F) - Pi.single B.source (1 : F)) - P.mat e := by
                funext k; simp [P]
              rw [hsub]
              exact Submodule.sub_mem _ ih hmem
      exact hgen B.target hreach

/-- Every monotone symmetric branching program computing `f` yields a monotone span program over
every field `F` computing `f` of size at most `B.size`. -/
theorem msbp_to_msp_sizeLE (F : Type) [Field F] {n : Nat}
    {f : Assignment n → Bool} (B : MonoSymmetricBP n) (hB : B.Computes f) :
    MSPSizeLE F f B.size :=
  ⟨msbpToMSP F B, fun x => (msbpToMSP_accepts_iff F B x).trans (hB x), msbpToMSP_size_le F B⟩

/-- Monotone span program lower bounds over any field `F` transfer directly to monotone symmetric
branching programs. -/
theorem msbp_lb_of_msp_lb (F : Type) [Field F] {n : Nat}
    {f : Assignment n → Bool} (B : MonoSymmetricBP n) (hB : B.Computes f) :
    minMSPSize F f ≤ B.size :=
  minMSPSize_le_of_sizeLE (msbp_to_msp_sizeLE F B hB)

end MSBP

end PNP.Gal01SpanSizeCharCore
