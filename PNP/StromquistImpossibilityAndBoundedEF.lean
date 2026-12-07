/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CakeCuttingQueryLBsCore
/-!
# Stromquist ('08) Contiguous Impossibility vs. Bounded Non-Contiguous Envy-Free Protocols

Topological-vs-discrete separation in Robertson–Webb envy-free cake cutting:
1. **Section 1 (Contiguous Cuts):** `IsEpsEnvyFree`, `contiguousN_complete_eq_cuts`, `contiguous3_complete_eq_cuts`.
2. **Section 2 (`n = 3` Rigid Adversary):** 5-region family (`stromquistBaseline_envyFree`, `stromquist_rigid_envy_lb`),
   `refineWindow`, `stromquist_quantitative_envy_lb`, and `stromquist_impossibility_n3` (Stromquist, *Electron. J.
   Combin.* 2008, `doi:10.37236/735`).
3. **Section 3 (`n ≥ 3` Rigid `n`-Cycles):** `StromquistBoxN`, `SqStateGen`, `nCycle_rigid_no_ef`, and
   `stromquist_impossibility_ge3` for every `n ≥ 3`.
4. **Section 4 (Bounded Non-Contiguous EF):** `≤ 14`-query `selfridgeConwayRWProtocol` (`selfridgeConway_depthLe`,
   `selfridgeConway_complete_and_envyFree`, `contiguous_vs_noncontiguous_separation_n3`) and Aziz–Mackenzie (*FOCS '16*,
   `doi:10.1109/FOCS.2016.52`) domination (`PartialEFAllocation`, `Dominates`, `domination_group_reduction`,
   `domination_preserves_ef_under_residue_split`, `azizMackenzieBound_gt_sq`), with Procaccia
   (`doi:10.1145/2483852.2483870`, `doi:10.1017/CBO9781107446984.014`), Brams–Taylor
   (`doi:10.1080/00029890.1995.11990526`), and Robertson–Webb (`doi:10.1201/9781439863855`).
External prior-art attribution: complements `https://github.com/cslib-community/cslib-frontier` (`FairDivision/*`,
`SpernerHardness`), `https://github.com/facebookresearch/atlas-lean` (`RobertsonWebb`, `RentalHarmony`),
`https://github.com/nikhgarg/EconCSLib` (`LMMS04FairDivision`), `https://github.com/Shreyas4991/Algolean`
(`Algolean/Models/RobertsonWebb.lean`, model definitions only, no query lower bounds), and
`https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop` (non-contiguous multi-agent Robertson–Webb `Ω(n³)`
deterministic lower bound and `O(n³)` / `O(n³ log n)` upper bounds).
-/
set_option autoImplicit false
namespace PNP.StromquistImpossibilityAndBoundedEF
open scoped BigOperators
open PNP.CakeCuttingQueryLBsCore
/-! ## Section 1: Approximate Envy-Freeness & Complete Contiguous Allocations -/
/-- Additive `ε`-envy-freeness: no agent values another agent's bundle by more than `ε` above their own bundle. -/
def IsEpsEnvyFree {n : Nat} (ε : ℚ) (v : Fin n → CakeVal) (A : Allocation n) : Prop :=
  ∀ i j : Fin n, (v i).allocVal (A.pieces j) ≤ (v i).allocVal (A.pieces i) + ε
/-- At `ε = 0`, `IsEpsEnvyFree 0` coincides exactly with `IsEnvyFree`. -/
theorem isEpsEnvyFree_zero_iff_isEnvyFree {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) :
    IsEpsEnvyFree 0 v A ↔ IsEnvyFree v A := by simp [IsEpsEnvyFree, IsEnvyFree]
/-- Monotonicity of `IsEpsEnvyFree` in the tolerance `ε`. -/
theorem IsEpsEnvyFree.mono {n : Nat} {ε₁ ε₂ : ℚ} (h : ε₁ ≤ ε₂) {v : Fin n → CakeVal}
    {A : Allocation n} (hef : IsEpsEnvyFree ε₁ v A) : IsEpsEnvyFree ε₂ v A :=
  fun i j => le_trans (hef i j) (by linarith)
/-- Lexicographic order on cake intervals used to sort disjoint intervals left-to-right. -/
def pieceLe (I J : CakeInterval) : Bool := decide (I.1 < J.1 ∨ (I.1 = J.1 ∧ I.2 ≤ J.2))
/-- For any two valid interior-disjoint intervals, `pieceLe I J = true` forces `I.2 ≤ J.1`. -/
theorem pieceLe_disjoint_le {I J : CakeInterval} (_hI : I.Valid) (hJ : J.Valid)
    (hd : I.Disjoint J) (hle : pieceLe I J = true) : I.2 ≤ J.1 := by
  have h : I.1 < J.1 ∨ (I.1 = J.1 ∧ I.2 ≤ J.2) := of_decide_eq_true hle; rcases hd with h1 | h2
  (· exact h1); (· rcases h with hlt | ⟨heq, hle2⟩; (· linarith [hJ.2.1]); (· linarith [_hI.2.1, hJ.2.1]))
/-- `pieceLe` is total. -/
theorem pieceLe_total (I J : CakeInterval) : pieceLe I J = true ∨ pieceLe J I = true := by
  unfold pieceLe; rcases lt_trichotomy I.1 J.1 with h | h | h
  · exact Or.inl (decide_eq_true (Or.inl h))
  · rcases le_total I.2 J.2 with h2 | h2
    (· exact Or.inl (decide_eq_true (Or.inr ⟨h, h2⟩))); (· exact Or.inr (decide_eq_true (Or.inr ⟨h.symm, h2⟩)))
  · exact Or.inr (decide_eq_true (Or.inl h))
/-- `pieceLe` is transitive. -/
theorem pieceLe_trans {I J K : CakeInterval} (h1 : pieceLe I J = true) (h2 : pieceLe J K = true) :
    pieceLe I K = true := by
  have a : I.1 < J.1 ∨ (I.1 = J.1 ∧ I.2 ≤ J.2) := of_decide_eq_true h1
  have b : J.1 < K.1 ∨ (J.1 = K.1 ∧ J.2 ≤ K.2) := of_decide_eq_true h2; refine decide_eq_true ?_
  rcases a with ha | ⟨ha1, ha2⟩ <;> rcases b with hb | ⟨hb1, hb2⟩
  (· exact Or.inl (lt_trans ha hb)); (· exact Or.inl (hb1 ▸ ha)); (· exact Or.inl (ha1.symm ▸ hb))
  · exact Or.inr ⟨ha1.trans hb1, le_trans ha2 hb2⟩
/-- Insertion sort on `Fin n` ordered by `pieceLe` of `A.piece`. -/
def insertByPiece {n : Nat} (A : ContiguousAllocation n) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x] | y :: ys => if pieceLe (A.piece x) (A.piece y) then x :: y :: ys else y :: insertByPiece A x ys
/-- Sort a list of agent indices left-to-right by their assigned intervals in `A`. -/
def sortByPiece {n : Nat} (A : ContiguousAllocation n) : List (Fin n) → List (Fin n)
  | [] => [] | x :: xs => insertByPiece A x (sortByPiece A xs)
/-- `insertByPiece` produces a permutation of `x :: L`. -/
theorem insertByPiece_perm {n : Nat} (A : ContiguousAllocation n) (x : Fin n) (L : List (Fin n)) :
    (insertByPiece A x L).Perm (x :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertByPiece
    split_ifs; (· exact List.Perm.refl _); (· exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys))
/-- `insertByPiece` preserves `Pairwise` monotonicity under `pieceLe`. -/
theorem insertByPiece_pairwise {n : Nat} (A : ContiguousAllocation n) (x : Fin n)
    {L : List (Fin n)} (hL : L.Pairwise (fun i j => pieceLe (A.piece i) (A.piece j) = true)) :
    (insertByPiece A x L).Pairwise (fun i j => pieceLe (A.piece i) (A.piece j) = true) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hL with ⟨hy, hys⟩
    unfold insertByPiece; by_cases hxy : pieceLe (A.piece x) (A.piece y) = true
    · simp only [hxy, ↓reduceIte]; refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩; intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'; (· exact hxy); (· exact pieceLe_trans hxy (hy z hz'))
    · simp only [hxy]
      have hyx : pieceLe (A.piece y) (A.piece x) = true := (pieceLe_total (A.piece x) (A.piece y)).resolve_left hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩; intro z hz
      have hmem : z ∈ x :: ys := (insertByPiece_perm A x ys).subset hz; rcases List.mem_cons.mp hmem with rfl | hz'
      (· exact hyx); (· exact hy z hz')
/-- `sortByPiece` produces a permutation of its input list and is sorted by `pieceLe`. -/
theorem sortByPiece_spec {n : Nat} (A : ContiguousAllocation n) (L : List (Fin n)) : (sortByPiece A L).Perm L ∧
    (sortByPiece A L).Pairwise (fun i j => pieceLe (A.piece i) (A.piece j) = true) := by
  induction L with
  | nil => exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
  | cons x xs ih => exact ⟨(insertByPiece_perm A x _).trans (List.Perm.cons x ih.1), insertByPiece_pairwise A x ih.2⟩
/-- **Contiguous Cut Representation:** complete `ContiguousAllocation n` forms `([c k, c (k+1)])` via bijection `σ`. -/
theorem contiguousN_complete_eq_cuts {n : Nat} (hn : 1 ≤ n) (A : ContiguousAllocation n) (hcomp :
    A.toAllocation.IsComplete) : ∃ (c : Fin (n + 1) → ℚ) (σ : Fin n → Fin n), Function.Bijective σ ∧ c 0 = 0 ∧ c ⟨n,
    Nat.lt_succ_self n⟩ = 1 ∧ (∀ k : Fin n, c k.castSucc ≤ c k.succ) ∧ (∀ k : Fin n, A.piece (σ k) = (c k.castSucc, c
    k.succ)) := by
  obtain ⟨hperm, hpw⟩ := sortByPiece_spec A (List.finRange n); set S := sortByPiece A (List.finRange n)
  have hlen : S.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnd : S.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let σ : Fin n → Fin n := fun k => S.get ⟨k.val, hlen.symm ▸ k.isLt⟩; have hσ_inj : Function.Injective σ := by
    intro a b hab; exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) hab))
  have hσ_bij : Function.Bijective σ := ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n), (A.piece (σ ⟨k, by omega⟩)).2 ≤ (A.piece (σ ⟨k + 1, hk⟩)).1 := by
    intro k hk; have hle := List.pairwise_iff_get.mp hpw ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp)
    have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩ := fun h => by have := congrArg Fin.val (hσ_inj h); simp at this
    exact pieceLe_disjoint_le (A.valid _) (A.valid _) (A.disjoint _ _ hne) hle
  have hsum_eq : (∑ k : Fin n, (A.piece (σ k)).len) = 1 := by
    have h1 : (∑ i : Fin n, (A.piece i).len) = 1 := by
      simpa [Allocation.IsComplete, ContiguousAllocation.toAllocation, intervalsLen] using hcomp
    rw [← h1]; exact Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)
  have hident : (∑ k : Fin n, (A.piece (σ k)).len) + (A.piece (σ ⟨0, by omega⟩)).1 + (1 - (A.piece (σ ⟨n - 1, by
    omega⟩)).2) + (∑ k : Fin (n - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by omega⟩)).2)) = 1
    := by
    have haux : ∀ (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n), (∑ k : Fin m, (A.piece (σ ⟨k.val, by omega⟩)).len) + (A.piece
      (σ ⟨0, by omega⟩)).1 + (∑ k : Fin (m - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
      omega⟩)).2)) = (A.piece (σ ⟨m - 1, by omega⟩)).2 := by
      intro m hm hmn; induction m with
      | zero => omega
      | succ m' ih =>
        by_cases h0 : m' = 0
        · subst h0; have hnil : (∑ k : Fin (0 + 1 - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
            omega⟩)).2)) = 0 := Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)
          rw [hnil, add_zero, Fin.sum_univ_one]; simp only [Fin.val_zero, Nat.add_sub_cancel, CakeInterval.len]; ring
        · have hrec := ih (by omega) (by omega); rw [Fin.sum_univ_castSucc]
          have hsum2 : (∑ k : Fin (m' + 1 - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
            omega⟩)).2)) = (∑ k : Fin (m' - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
            omega⟩)).2)) + ((A.piece (σ ⟨m', by omega⟩)).1 - (A.piece (σ ⟨m' - 1, by omega⟩)).2) := by
            have heq : (∑ k : Fin (m' + 1 - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
              omega⟩)).2)) = (∑ k : Fin ((m' - 1) + 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by
              omega⟩)).2)) := by
              refine Finset.sum_equiv (finCongr (by omega : m' + 1 - 1 = (m' - 1) + 1))
                (fun _ => by simp) (fun _ _ => by simp [finCongr])
            rw [heq, Fin.sum_univ_castSucc]; congr 1; simp only [Fin.val_last, show m' - 1 + 1 = m' by omega]
          rw [hsum2]; simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at *
          unfold CakeInterval.len at *; linarith
    have := haux n hn (le_refl n)
    have hfin : (∑ k : Fin n, (A.piece (σ ⟨k.val, k.isLt⟩)).len) = ∑ k : Fin n, (A.piece (σ k)).len := rfl; linarith
  have h0_nn : 0 ≤ (A.piece (σ ⟨0, by omega⟩)).1 := (A.valid _).1
  have h1_nn : 0 ≤ 1 - (A.piece (σ ⟨n - 1, by omega⟩)).2 := by linarith [(A.valid (σ ⟨n - 1, by omega⟩)).2.2]
  have hgap_nn : ∀ k : Fin (n - 1),
      0 ≤ (A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by omega⟩)).2 := fun k => by
    linarith [hstep k.val (by omega)]
  have hsum_gap_nn : 0 ≤ ∑ k : Fin (n - 1), ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by omega⟩)).2)
    := Finset.sum_nonneg (fun k _ => hgap_nn k); have h0_eq : (A.piece (σ ⟨0, by omega⟩)).1 = 0 := (by linarith)
  have h1_eq : (A.piece (σ ⟨n - 1, by omega⟩)).2 = 1 := (by linarith); have hsum_gap_eq : (∑ k : Fin (n - 1),
      ((A.piece (σ ⟨k.val + 1, by omega⟩)).1 - (A.piece (σ ⟨k.val, by omega⟩)).2)) = 0 := by linarith
  have hgap_eq : ∀ (k : ℕ) (hk : k + 1 < n), (A.piece (σ ⟨k, by omega⟩)).2 = (A.piece (σ ⟨k + 1, hk⟩)).1 := by
    intro k hk; have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgap_nn j)).mp hsum_gap_eq
      ⟨k, by omega⟩ (Finset.mem_univ _); linarith
  let c : Fin (n + 1) → ℚ := fun k =>
    if hk : k.val < n then (A.piece (σ ⟨k.val, hk⟩)).1 else 1; refine ⟨c, σ, hσ_bij, ?_, ?_, ?_, ?_⟩
  · show (if hk : (0 : ℕ) < n then (A.piece (σ ⟨0, hk⟩)).1 else 1) = 0
    simp only [show (0 : ℕ) < n by omega, ↓reduceDIte]; exact h0_eq
  · show (if hk : n < n then _ else 1) = 1; simp only [lt_irrefl, ↓reduceDIte]
  · intro k; show c k.castSucc ≤ c k.succ; have hklt := k.isLt; dsimp only [c]; rw [Fin.val_castSucc, Fin.val_succ]
    simp only [hklt, ↓reduceDIte]; by_cases hk1 : k.val + 1 < n
    · simp only [hk1, ↓reduceDIte]; rw [← hgap_eq k.val hk1]; exact (A.valid _).2.1
    · simp only [hk1, ↓reduceDIte]; have hfin : (⟨k.val, hklt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, ← h1_eq]; exact (A.valid _).2.1
  · intro k; have hklt := k.isLt; apply Prod.ext
    · dsimp only [c]; rw [Fin.val_castSucc]; simp only [hklt, ↓reduceDIte]
    · dsimp only [c]; rw [Fin.val_succ]; by_cases hk1 : k.val + 1 < n
      · simp only [hk1, ↓reduceDIte]; exact hgap_eq k.val hk1
      · simp only [hk1, ↓reduceDIte]; have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [hkeq, h1_eq]
/-- Specialization of `contiguousN_complete_eq_cuts` to `n = 3`. -/
theorem contiguous3_complete_eq_cuts (A : ContiguousAllocation 3) (hcomp : A.toAllocation.IsComplete) : ∃ (x y : ℚ) (σ
    : Fin 3 → Fin 3), Function.Bijective σ ∧ 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧ A.piece (σ 0) = (0, x) ∧ A.piece (σ 1) = (x, y) ∧
    A.piece (σ 2) = (y, 1) := by
  obtain ⟨c, σ, hσ, hc0, hc1, hm, hp⟩ := contiguousN_complete_eq_cuts (by decide) A hcomp
  have hc0' : c ((0 : Fin 3).castSucc) = 0 := hc0; have hc3' : c ((2 : Fin 3).succ) = 1 := hc1
  exact ⟨c 1, c 2, σ, hσ, hc0 ▸ hm 0, hm 1, hc1 ▸ hm 2,
    by rw [hp 0, hc0']; rfl,
    hp 1,
    by rw [hp 2, hc3']; rfl⟩
/-! ## Section 2: Stromquist ('08) Quantitative 5-Region Rigid Adversary (`n = 3`) -/
/-- Region-`R₁` (`[0, 1/5]`) masses for the 3-agent centered Stromquist rigid system. -/
def sqR1Mass : Fin 3 → ℚ | 0 => 42/100 | 1 => 7/100 | 2 => 42/100
/-- Mass of `R₂ = [2/5, 3/5]` for each of the 3 Stromquist agents. -/
def sqR2Mass : Fin 3 → ℚ | 0 => 36/100 | 1 => 36/100 | 2 => 1/100
/-- Mass of `R₃ = [4/5, 1]` for each of the 3 Stromquist agents. -/
def sqR3Mass : Fin 3 → ℚ | 0 => 4/100 | 1 => 39/100 | 2 => 39/100
/-- Complete 5-region piecewise-linear cell list on `[0, 1]` given `W_x = [1/5, 2/5]` cells of mass `6/100`. -/
def sqFullCells (i : Fin 3) (wxCells : List PLCell) : List PLCell :=
  ⟨0, 1/5, sqR1Mass i⟩ :: (wxCells ++ [⟨2/5, 3/5, sqR2Mass i⟩, ⟨3/5, 4/5, 12/100⟩, ⟨4/5, 1, sqR3Mass i⟩])
/-- `sqFullCells i wxCells` partitions `[0, 1]` whenever `wxCells` partitions `[1/5, 2/5]`. -/
theorem sqFullCells_part (i : Fin 3) {wxCells : List PLCell} (hp : PLCellsPartition (1/5) (2/5) wxCells) :
    PLCellsPartition 0 1 (sqFullCells i wxCells) := by
  refine ⟨rfl, by norm_num, ?_⟩
  exact plCellsPartition_append hp ⟨rfl, by norm_num, rfl, by norm_num, rfl, by norm_num, rfl⟩
/-- `sqFullCells i wxCells` has non-negative weights whenever `wxCells` does. -/
theorem sqFullCells_nonneg (i : Fin 3) {wxCells : List PLCell}
    (hw : ∀ c ∈ wxCells, 0 ≤ c.w) : ∀ c ∈ sqFullCells i wxCells, 0 ≤ c.w := by
  intro c hc; rcases List.mem_cons.mp hc with rfl | hr
  · fin_cases i <;> norm_num [sqR1Mass]
  · rcases List.mem_append.mp hr with h1 | h2
    · exact hw c h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl | rfl
      (· fin_cases i <;> norm_num [sqR2Mass]); (· norm_num); (· fin_cases i <;> norm_num [sqR3Mass])
/-- `sqFullCells i wxCells` has total mass `1` whenever `plCellsMass wxCells = 6 / 100`. -/
theorem sqFullCells_mass (i : Fin 3) {wxCells : List PLCell}
    (hm : plCellsMass wxCells = 6/100) : plCellsMass (sqFullCells i wxCells) = 1 := by
  have h1 : plCellsMass (sqFullCells i wxCells) =
      sqR1Mass i + plCellsMass wxCells + sqR2Mass i + 12/100 + sqR3Mass i := by
    simp only [sqFullCells, plCellsMass, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero]; ring
  rw [h1, hm]; fin_cases i <;> norm_num [sqR1Mass, sqR2Mass, sqR3Mass]
/-- Exact CDF formula for `sqFullCells i wxCells` outside `W_x` and inside `W_x`. -/
theorem sqFullCells_cdf_spec (i : Fin 3) {wxCells : List PLCell} (hp : PLCellsPartition (1/5) (2/5) wxCells) (hm :
  plCellsMass wxCells = 6/100) : (∀ x, 0 ≤ x → x ≤ 1/5 → plCdfAux x (sqFullCells i wxCells) = sqR1Mass i * (5 * x)) ∧ (∀
  x, 1/5 ≤ x → x ≤ 2/5 → plCdfAux x (sqFullCells i wxCells) = sqR1Mass i + plCdfAux x wxCells) ∧ (∀ x, 2/5 ≤ x → x ≤ 3/5
  → plCdfAux x (sqFullCells i wxCells) = sqR1Mass i + 6/100 + sqR2Mass i * (5 * x - 2)) ∧ (∀ x, 3/5 ≤ x → x ≤ 4/5 →
  plCdfAux x (sqFullCells i wxCells) = sqR1Mass i + 6/100 + sqR2Mass i + (12/100) * (5 * x - 3)) ∧ (∀ x, 4/5 ≤ x → x ≤ 1
  → plCdfAux x (sqFullCells i wxCells) = sqR1Mass i + 6/100 + sqR2Mass i + 12/100 + sqR3Mass i * (5 * x - 4)) := by
  have htail : PLCellsPartition (2/5) 1 [⟨2/5, 3/5, sqR2Mass i⟩, ⟨3/5, 4/5, 12/100⟩, ⟨4/5, 1, sqR3Mass i⟩] := ⟨rfl, by
    norm_num, rfl, by norm_num, rfl, by norm_num, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx0 hx1; unfold sqFullCells plCdfAux; by_cases h0 : x ≤ 0
    (· have hxeq : x = 0 := le_antisymm h0 hx0; subst hxeq; simp); (· simp only [h0, hx1, ↓reduceIte]; ring)
  · intro x hx1 hx2; have hnot0 : ¬ x ≤ 0 := (by linarith); by_cases heq : x = 1/5
    · subst heq; have hz : plCdfAux (1/5) wxCells = 0 := plCdfAux_eq_zero_of_le hp (le_refl _); rw [hz, add_zero]
      unfold sqFullCells; rw [plCdfAux]; simp only [hnot0, le_refl, ↓reduceIte]; ring
    · have hnot1 : ¬ x ≤ 1/5 := fun hle => heq (le_antisymm hle hx1); unfold sqFullCells; rw [plCdfAux]
      simp only [hnot0, hnot1, ↓reduceIte]; rw [plCdfAux_append hp htail]; simp only [hx2, ↓reduceIte]
  · intro x hx2 hx3; unfold sqFullCells plCdfAux; have hnot0 : ¬ x ≤ 0 := (by linarith)
    have hnot1 : ¬ x ≤ 1/5 := (by linarith); simp only [hnot0, hnot1, ↓reduceIte]; rw [plCdfAux_append hp htail]
    by_cases heq : x = 2/5
    · subst heq; simp only [le_refl, ↓reduceIte, plCdfAux_eq_mass_of_ge hp (le_refl _), hm]; ring
    · have hnot2 : ¬ x ≤ 2/5 := fun hle => heq (le_antisymm hle hx2); simp only [hnot2, ↓reduceIte, hm, plCdfAux, hx3]
      ring
  · intro x hx3 hx4; unfold sqFullCells plCdfAux; have hnot0 : ¬ x ≤ 0 := (by linarith)
    have hnot1 : ¬ x ≤ 1/5 := (by linarith); have hnot2 : ¬ x ≤ 2/5 := (by linarith)
    simp only [hnot0, hnot1, ↓reduceIte]; rw [plCdfAux_append hp htail]; simp only [hnot2, ↓reduceIte, hm]
    by_cases heq : x = 3/5
    · subst heq; simp only [plCdfAux, hnot2, le_refl, ↓reduceIte]; ring
    · have hnot3 : ¬ x ≤ 3/5 := fun hle => heq (le_antisymm hle hx3)
      simp only [plCdfAux, hnot2, hnot3, hx4, ↓reduceIte]; ring
  · intro x hx4 hx5; unfold sqFullCells plCdfAux; have hnot0 : ¬ x ≤ 0 := (by linarith)
    have hnot1 : ¬ x ≤ 1/5 := (by linarith); have hnot2 : ¬ x ≤ 2/5 := (by linarith)
    have hnot3 : ¬ x ≤ 3/5 := (by linarith); simp only [hnot0, hnot1, ↓reduceIte]; rw [plCdfAux_append hp htail]
    simp only [hnot2, ↓reduceIte, hm]; by_cases heq : x = 4/5
    · subst heq; simp only [plCdfAux, hnot2, hnot3, le_refl, ↓reduceIte]; ring
    · have hnot4 : ¬ x ≤ 4/5 := fun hle => heq (le_antisymm hle hx4)
      simp only [plCdfAux, hnot2, hnot3, hnot4, hx5, ↓reduceIte]; ring
/-- Rigid 3-agent Stromquist profile: matches the fixed 5-region densities outside `W_x = [1/5, 2/5]`. -/
def IsStromquistRigid (v : Fin 3 → CakeVal) : Prop :=
  ∀ i : Fin 3, (∀ x, 0 ≤ x → x ≤ 1/5 → (v i).cdf x = sqR1Mass i * (5 * x)) ∧
    (∀ x, 2/5 ≤ x → x ≤ 3/5 → (v i).cdf x = sqR1Mass i + 6/100 + sqR2Mass i * (5 * x - 2)) ∧
    (∀ x, 3/5 ≤ x → x ≤ 4/5 → (v i).cdf x = sqR1Mass i + 6/100 + sqR2Mass i + (12/100) * (5 * x - 3)) ∧
    (∀ x, 4/5 ≤ x → x ≤ 1 → (v i).cdf x = sqR1Mass i + 6/100 + sqR2Mass i + 12/100 + sqR3Mass i * (5 * x - 4))
/-- The baseline uniform-on-`W_x` Stromquist rigid valuation profile. -/
def stromquistBaselineProfile : Fin 3 → CakeVal := fun i =>
  plCellsToCakeVal (sqFullCells i [⟨1/5, 2/5, 6/100⟩])
    (sqFullCells_part i ⟨rfl, by norm_num, rfl⟩)
    (sqFullCells_nonneg i (fun c hc => by simp only [List.mem_singleton] at hc; rw [hc]; norm_num))
    (sqFullCells_mass i (by simp [plCellsMass]))
/-- **Non-Vacuity Witness:** baseline rigid profile admits exact contiguous EF cuts `(3/10, 7/10)`. -/
theorem stromquistBaseline_envyFree : IsStromquistRigid stromquistBaselineProfile ∧ ∃ A : ContiguousAllocation 3,
    A.toAllocation.IsComplete ∧ IsEnvyFree stromquistBaselineProfile A.toAllocation := by
  have hrig : IsStromquistRigid stromquistBaselineProfile := fun i => by
    have hs := sqFullCells_cdf_spec i (wxCells := [⟨1/5, 2/5, 6/100⟩]) ⟨rfl, by norm_num, rfl⟩ (by simp [plCellsMass])
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  let A : ContiguousAllocation 3 := {
    piece := fun i => match i with | 0 => (0, 3/10) | 1 => (3/10, 7/10) | 2 => (7/10, 1)
    valid := fun i => by fin_cases i <;> norm_num [CakeInterval.Valid]
    disjoint := fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (unfold CakeInterval.Disjoint; norm_num)
  }
  refine ⟨hrig, A, ?_, ?_⟩
  · simp [Allocation.IsComplete, ContiguousAllocation.toAllocation, intervalsLen, A,
      CakeInterval.len, Fin.sum_univ_three]
  · have hc3 : ∀ i : Fin 3, (stromquistBaselineProfile i).cdf (3/10) = sqR1Mass i + 3/100 := by
      intro i; have hs := (sqFullCells_cdf_spec i (wxCells := [⟨1/5, 2/5, 6/100⟩])
        ⟨rfl, by norm_num, rfl⟩ (by simp [plCellsMass])).2.1 (3/10) (by norm_num) (by norm_num)
      change plCdfAux (3/10) (sqFullCells i [⟨1/5, 2/5, 6/100⟩]) = sqR1Mass i + 3/100
      rw [hs]; unfold plCdfAux; norm_num
    have hc7 : ∀ i : Fin 3, (stromquistBaselineProfile i).cdf (7/10) = sqR1Mass i + 6/100 + sqR2Mass i + 6/100 := by
      intro i; have hs := (hrig i).2.2.1 (7/10) (by norm_num) (by norm_num); rw [hs]; ring
    intro i j; simp only [ContiguousAllocation.toAllocation, CakeVal.allocVal, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, A]
    have h0 := (stromquistBaselineProfile i).cdf_zero; have h1 := (stromquistBaselineProfile i).cdf_one
    have h3 := hc3 i; have h7 := hc7 i; fin_cases i <;> fin_cases j <;>
      simp only [CakeVal.pieceVal, sqR1Mass, sqR2Mass, h0, h1, h3, h7] at * <;> norm_num
/-- First Stromquist linear form `ψ₁(v, x) = 4 v₀(x) - v₁(x) - 170/100`. -/
def sqPsi1 (v : Fin 3 → CakeVal) (x : ℚ) : ℚ := 4 * (v 0).cdf x - (v 1).cdf x - 170/100
/-- Second Stromquist linear form `ψ₂(v, x) = v₁(x) + 2 v₂(x) - 1`. -/
def sqPsi2 (v : Fin 3 → CakeVal) (x : ℚ) : ℚ := (v 1).cdf x + 2 * (v 2).cdf x - 1
/-- **Stromquist Rigid Obstruction:** same-sign `(ψ₁, ψ₂)` margin `g ∈ (0, 2/100]` at `x` forces envy `≥ g / 3`. -/
theorem stromquist_rigid_envy_lb {v : Fin 3 → CakeVal} (hrig : IsStromquistRigid v) {x y : ℚ} (hx0 : 0 ≤ x) (hxy : x ≤
    y) (hy1 : y ≤ 1) {σ : Fin 3 → Fin 3} (hbij : Function.Bijective σ) {A : ContiguousAllocation 3} (hA0 : A.piece (σ
    0) = (0, x)) (hA1 : A.piece (σ 1) = (x, y)) (hA2 : A.piece (σ 2) = (y, 1)) {g : ℚ} (hg0 : 0 < g) (hg_le : g ≤
    2/100) (hsep : (sqPsi1 v x ≤ -g ∧ sqPsi2 v x ≤ -g) ∨ (g ≤ sqPsi1 v x ∧ g ≤ sqPsi2 v x)) : ∃ i j : Fin 3, (v
    i).allocVal (A.toAllocation.pieces i) + g / 3 ≤ (v i).allocVal (A.toAllocation.pieces j) := by
  by_contra hno; push Not at hno; have hlt : ∀ i j : Fin 3,
      (v i).pieceVal (A.piece j).1 (A.piece j).2 < (v i).pieceVal (A.piece i).1 (A.piece i).2 + g / 3 := by
    intro i j; simpa [ContiguousAllocation.toAllocation, CakeVal.allocVal] using hno i j
  have hU0 : ∀ i : Fin 3, (v i).pieceVal (A.piece (σ 0)).1 (A.piece (σ 0)).2 = (v i).cdf x := fun i => by
    rw [hA0]; simp [CakeVal.pieceVal, hx0, (v i).cdf_zero]
  have hU1 : ∀ i : Fin 3, (v i).pieceVal (A.piece (σ 1)).1 (A.piece (σ 1)).2 = (v i).cdf y - (v i).cdf x := fun i => by
    rw [hA1]; simp [CakeVal.pieceVal, hxy]
  have hU2 : ∀ i : Fin 3, (v i).pieceVal (A.piece (σ 2)).1 (A.piece (σ 2)).2 = 1 - (v i).cdf y := fun i => by
    rw [hA2]; simp [CakeVal.pieceVal, hy1, (v i).cdf_one]
  obtain ⟨τ, hστ, hτσ⟩ := Function.bijective_iff_has_inverse.mp hbij
  have hown : ∀ i j : Fin 3, (v i).pieceVal (A.piece (σ j)).1 (A.piece (σ j)).2 <
      (v i).pieceVal (A.piece (σ (τ i))).1 (A.piece (σ (τ i))).2 + g / 3 := fun i j => by rw [hτσ i]; exact hlt i (σ j)
  have hτ_inj : Function.Injective τ := fun a b hab => by have := congrArg σ hab; rwa [hτσ a, hτσ b] at this
  have hc0_15 : (v 0).cdf (1/5) = 42/100 := by rw [(hrig 0).1 (1/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass]
  have hc1_15 : (v 1).cdf (1/5) = 7/100 := by rw [(hrig 1).1 (1/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass]
  have hc2_15 : (v 2).cdf (1/5) = 42/100 := by rw [(hrig 2).1 (1/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass]
  have hc0_25 : (v 0).cdf (2/5) = 48/100 := by
    rw [(hrig 0).2.1 (2/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc1_25 : (v 1).cdf (2/5) = 13/100 := by
    rw [(hrig 1).2.1 (2/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc2_25 : (v 2).cdf (2/5) = 48/100 := by
    rw [(hrig 2).2.1 (2/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc0_35 : (v 0).cdf (3/5) = 84/100 := by
    rw [(hrig 0).2.1 (3/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc1_35 : (v 1).cdf (3/5) = 49/100 := by
    rw [(hrig 1).2.1 (3/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc2_35 : (v 2).cdf (3/5) = 49/100 := by
    rw [(hrig 2).2.1 (3/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc0_45 : (v 0).cdf (4/5) = 96/100 := by
    rw [(hrig 0).2.2.1 (4/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc1_45 : (v 1).cdf (4/5) = 61/100 := by
    rw [(hrig 1).2.2.1 (4/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hc2_45 : (v 2).cdf (4/5) = 61/100 := by
    rw [(hrig 2).2.2.1 (4/5) (by norm_num) (by norm_num)]; norm_num [sqR1Mass, sqR2Mass]
  have hcdf_0 : ∀ i : Fin 3, 0 ≤ (v i).cdf x := fun i => by
    have := (v i).mono 0 x (le_refl 0) hx0 (le_trans hxy hy1); rwa [(v i).cdf_zero] at this
  have hcdf_xy : ∀ i : Fin 3, (v i).cdf x ≤ (v i).cdf y := fun i => (v i).mono x y hx0 hxy hy1
  have hcdf_y1 : ∀ i : Fin 3, (v i).cdf y ≤ 1 := fun i => (by
    have := (v i).mono y 1 (le_trans hx0 hxy) hy1 (le_refl 1); rwa [(v i).cdf_one] at this); by_cases hy35 : y ≤ 3/5
  · have h1y : (v 1).cdf y ≤ 49/100 := by rw [← hc1_35]; exact (v 1).mono y (3/5) (le_trans hx0 hxy) hy35 (by norm_num)
    have h2y : (v 2).cdf y ≤ 49/100 := by rw [← hc2_35]; exact (v 2).mono y (3/5) (le_trans hx0 hxy) hy35 (by norm_num)
    have hτ_eq2 : ∀ i : Fin 3, (v i).cdf y ≤ 49/100 → τ i = 2 := fun i hiy => by
      have ha := hown i 2; rw [hU2 i] at ha; rcases Fin.eq_zero_or_eq_succ (τ i) with h0 | ⟨k, hk⟩
      · rw [h0, hU0 i] at ha; linarith [hcdf_xy i]
      · rcases Fin.eq_zero_or_eq_succ k with h1 | ⟨k', hk'⟩
        · rw [hk, h1] at ha; change 1 - (v i).cdf y < (v i).pieceVal (A.piece (σ 1)).1 (A.piece (σ 1)).2 + g / 3 at ha
          rw [hU1 i] at ha; linarith [hcdf_0 i]
        · rw [hk, hk', Fin.eq_zero k']; rfl
    exact absurd (hτ_inj ((hτ_eq2 1 h1y).trans (hτ_eq2 2 h2y).symm)) (by decide)
  · by_cases hy45 : 4/5 ≤ y
    · have h0y : 96/100 ≤ (v 0).cdf y := by rw [← hc0_45]; exact (v 0).mono (4/5) y (by norm_num) hy45 hy1
      have h1y_eq : (v 1).cdf y = 61/100 + (39/100) * (5 * y - 4) := by
        rw [(hrig 1).2.2.2 y hy45 hy1]; norm_num [sqR1Mass, sqR2Mass, sqR3Mass]
      have h2y_eq : (v 2).cdf y = 61/100 + (39/100) * (5 * y - 4) := by
        rw [(hrig 2).2.2.2 y hy45 hy1]; norm_num [sqR1Mass, sqR2Mass, sqR3Mass]
      set r := (39/100) * (5 * y - 4); have hr0 : 0 ≤ r := (by dsimp only [r]; nlinarith)
      have hr1 : r ≤ 39/100 := (by dsimp only [r]; nlinarith); have hτ0_ne2 : τ 0 ≠ 2 := (by
        intro h; have ha := hown 0 0; have hb := hown 0 1
        rw [h, hU2 0, hU0 0] at ha; rw [h, hU2 0, hU1 0] at hb; linarith); by_cases hx15 : x ≤ 1/5
      · have h0x : (v 0).cdf x ≤ 42/100 := by rw [← hc0_15]; exact (v 0).mono x (1/5) hx0 hx15 (by norm_num)
        have h1x : (v 1).cdf x ≤ 7/100 := by rw [← hc1_15]; exact (v 1).mono x (1/5) hx0 hx15 (by norm_num)
        have hτ0 : τ 0 = 1 := by
          have ha := hown 0 1; rw [hU1 0] at ha; match h : τ 0 with
          | 0 => rw [h, hU0 0] at ha; linarith | 1 => rfl | 2 => exact absurd h hτ0_ne2
        have hτ1 : τ 1 = 1 := by
          have ha := hown 1 1; rw [hU1 1] at ha; match h : τ 1 with
          | 0 => rw [h, hU0 1] at ha; linarith [h1y_eq] | 1 => rfl | 2 => rw [h, hU2 1] at ha; linarith [h1y_eq]
        exact absurd (hτ_inj (hτ0.trans hτ1.symm)) (by decide)
      · have h2x : 42/100 ≤ (v 2).cdf x := by
          rw [← hc2_15]; exact (v 2).mono (1/5) x (by norm_num) (le_of_lt (lt_of_not_ge hx15)) (le_trans hxy hy1)
        have hτ2_ne2 : τ 2 ≠ 2 := by intro h; have ha := hown 2 0; rw [h, hU2 2, hU0 2] at ha; linarith [h2y_eq]
        have hτ1 : τ 1 = 2 := by
          have hτi : τ (σ 2) = 2 := hστ 2; rcases Fin.eq_zero_or_eq_succ (σ 2) with hs0 | ⟨s1, hs1⟩
          · rw [hs0] at hτi; exact absurd hτi hτ0_ne2
          · rcases Fin.eq_zero_or_eq_succ s1 with hs10 | ⟨s2, hs2⟩
            (· rw [hs1, hs10] at hτi; exact hτi); (· rw [hs1, hs2, Fin.eq_zero s2] at hτi; exact absurd hτi hτ2_ne2)
        have h1_u1 := hown 1 1; rw [hτ1, hU2 1, hU1 1, h1y_eq] at h1_u1
        have h1_u0 := hown 1 0; rw [hτ1, hU2 1, hU0 1, h1y_eq] at h1_u0; have hx25 : 2/5 < x := (by
          by_contra hle; push Not at hle
          have h1x : (v 1).cdf x ≤ 13/100 := by rw [← hc1_25]; exact (v 1).mono x (2/5) hx0 hle (by norm_num)
          linarith); have h2x48 : 48/100 ≤ (v 2).cdf x := by
          rw [← hc2_25]; exact (v 2).mono (2/5) x (by norm_num) (le_of_lt hx25) (le_trans hxy hy1)
        have h0x56 : 56/100 ≤ (v 0).cdf x := (by
          by_cases hx35 : x ≤ 3/5
          · have h0x := (hrig 0).2.1 x (le_of_lt hx25) hx35; have h1x := (hrig 1).2.1 x (le_of_lt hx25) hx35
            norm_num [sqR1Mass, sqR2Mass] at h0x h1x; linarith
          · have h0_84 : 84/100 ≤ (v 0).cdf x := by
              rw [← hc0_35]; exact (v 0).mono (3/5) x (by norm_num) (le_of_lt (lt_of_not_ge hx35)) (le_trans hxy hy1)
            linarith); have hτ0 : τ 0 = 0 := by
          have ha := hown 0 0; rw [hU0 0] at ha; match h : τ 0 with
          | 0 => rfl | 1 => rw [h, hU1 0] at ha; linarith [hcdf_y1 0] | 2 => exact absurd h hτ0_ne2
        have hτ2 : τ 2 = 1 := by
          match h : τ 2 with
          | 0 => exact absurd (hτ_inj (h.trans hτ0.symm)) (by decide) | 1 => rfl | 2 => exact absurd h hτ2_ne2
        have h2_u0 := hown 2 0; rw [hτ2, hU1 2, hU0 2, h2y_eq] at h2_u0; linarith
    · have hy_lo : 3/5 ≤ y := le_of_lt (lt_of_not_ge hy35); have hy_hi : y ≤ 4/5 := le_of_lt (lt_of_not_ge hy45)
      set b := (12/100) * (5 * y - 3); have hb0 : 0 ≤ b := (by dsimp only [b]; nlinarith)
      have hb1 : b ≤ 12/100 := by dsimp only [b]; nlinarith
      have h0y : (v 0).cdf y = 84/100 + b := by rw [(hrig 0).2.2.1 y hy_lo hy_hi]; norm_num [sqR1Mass, sqR2Mass, b]
      have h1y : (v 1).cdf y = 49/100 + b := by rw [(hrig 1).2.2.1 y hy_lo hy_hi]; norm_num [sqR1Mass, sqR2Mass, b]
      have h2y : (v 2).cdf y = 49/100 + b := by rw [(hrig 2).2.2.1 y hy_lo hy_hi]; norm_num [sqR1Mass, sqR2Mass, b]
      have hτ0_ne2 : τ 0 ≠ 2 := by
        intro h; have ha := hown 0 0; have hb := hown 0 1
        rw [h, hU2 0, hU0 0, h0y] at ha; rw [h, hU2 0, hU1 0, h0y] at hb; linarith
      have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases hfin3 (τ 0) with h0 | h0 | h0
      · rcases hfin3 (τ 1) with h1 | h1 | h1
        · exact absurd (hτ_inj (h0.trans h1.symm)) (by decide)
        · rcases hfin3 (τ 2) with h2 | h2 | h2
          · exact absurd (hτ_inj (h0.trans h2.symm)) (by decide)
          · exact absurd (hτ_inj (h1.trans h2.symm)) (by decide)
          · have e0 := hown 0 1; rw [h0, hU0 0, hU1 0, h0y] at e0; have e1 := hown 1 2; rw [h1, hU1 1, hU2 1, h1y] at e1
            have e2 := hown 2 0; rw [h2, hU2 2, hU0 2, h2y] at e2
            rcases hsep with ⟨hp1, _⟩ | ⟨_, hp2⟩ <;> (unfold sqPsi1 sqPsi2 at *; linarith)
        · rcases hfin3 (τ 2) with h2 | h2 | h2
          · exact absurd (hτ_inj (h0.trans h2.symm)) (by decide)
          · have e0 := hown 0 1; rw [h0, hU0 0, hU1 0, h0y] at e0
            have e2a := hown 2 0; rw [h2, hU1 2, hU0 2, h2y] at e2a
            have e2b := hown 2 2; rw [h2, hU1 2, hU2 2, h2y] at e2b; by_cases hx15 : x ≤ 1/5
            · have h0x := (hrig 0).1 x hx0 hx15; have h2x := (hrig 2).1 x hx0 hx15
              norm_num [sqR1Mass] at h0x h2x; linarith
            · have h2x : 42/100 ≤ (v 2).cdf x := by
                rw [← hc2_15]; exact (v 2).mono (1/5) x (by norm_num) (le_of_lt (lt_of_not_ge hx15)) (le_trans hxy hy1)
              linarith
          · exact absurd (hτ_inj (h1.trans h2.symm)) (by decide)
      · rcases hfin3 (τ 1) with h1 | h1 | h1
        · rcases hfin3 (τ 2) with h2 | h2 | h2
          · exact absurd (hτ_inj (h1.trans h2.symm)) (by decide)
          · exact absurd (hτ_inj (h0.trans h2.symm)) (by decide)
          · have e0 := hown 0 0; rw [h0, hU1 0, hU0 0, h0y] at e0
            have e1a := hown 1 1; rw [h1, hU0 1, hU1 1, h1y] at e1a
            have e1b := hown 1 2; rw [h1, hU0 1, hU2 1, h1y] at e1b; by_cases hx25 : x ≤ 2/5
            · have h1x : (v 1).cdf x ≤ 13/100 := by rw [← hc1_25]; exact (v 1).mono x (2/5) hx0 hx25 (by norm_num)
              linarith
            · by_cases hx35 : x ≤ 3/5
              · have h0x := (hrig 0).2.1 x (le_of_lt (lt_of_not_ge hx25)) hx35
                have h1x := (hrig 1).2.1 x (le_of_lt (lt_of_not_ge hx25)) hx35
                norm_num [sqR1Mass, sqR2Mass] at h0x h1x; linarith
              · have h0x : 84/100 ≤ (v 0).cdf x := by
                  rw [← hc0_35]
                  exact (v 0).mono (3/5) x (by norm_num) (le_of_lt (lt_of_not_ge hx35)) (le_trans hxy hy1)
                linarith
        · exact absurd (hτ_inj (h0.trans h1.symm)) (by decide)
        · rcases hfin3 (τ 2) with h2 | h2 | h2
          · have e0 := hown 0 0; rw [h0, hU1 0, hU0 0, h0y] at e0; have e1 := hown 1 1; rw [h1, hU2 1, hU1 1, h1y] at e1
            have e2 := hown 2 2; rw [h2, hU0 2, hU2 2, h2y] at e2
            rcases hsep with ⟨_, hp2⟩ | ⟨hp1, _⟩ <;> (unfold sqPsi1 sqPsi2 at *; linarith)
          · exact absurd (hτ_inj (h0.trans h2.symm)) (by decide)
          · exact absurd (hτ_inj (h1.trans h2.symm)) (by decide)
      · exact absurd h0 hτ0_ne2
/-! ### Window Refinement of a Cake Valuation -/
/-- Piecewise-affine re-interpolation of cumulative function `f` on `[l, r]` through interior node `(p, m)`. -/
def refineCdf (f : ℚ → ℚ) (l p r m : ℚ) (z : ℚ) : ℚ :=
  if z ≤ l then f z
  else if z ≤ p then f l + (m - f l) * ((z - l) / (p - l))
  else if z < r then m + (f r - m) * ((z - p) / (r - p))
  else f z
/-- `refineCdf` agrees with `f` to the left of the window. -/
theorem refineCdf_of_le {f : ℚ → ℚ} {l p r m z : ℚ} (hz : z ≤ l) : refineCdf f l p r m z = f z := by
  unfold refineCdf; simp only [hz, ↓reduceIte]
/-- `refineCdf` agrees with `f` to the right of the window. -/
theorem refineCdf_of_ge {f : ℚ → ℚ} {l p r m z : ℚ} (hlp : l < p) (hpr : p < r) (hz : r ≤ z) :
    refineCdf f l p r m z = f z := by
  unfold refineCdf; have h1 : ¬ z ≤ l := (by linarith); have h2 : ¬ z ≤ p := (by linarith)
  have h3 : ¬ z < r := (by linarith); simp only [h1, h2, h3, ↓reduceIte]
/-- Closed-form value of `refineCdf` on the left half `[l, p]` of the window. -/
theorem refineCdf_left {f : ℚ → ℚ} {l p r m z : ℚ} (_hlp : l < p) (h1 : l ≤ z) (h2 : z ≤ p) :
    refineCdf f l p r m z = f l + (m - f l) * ((z - l) / (p - l)) := by
  unfold refineCdf; by_cases hz : z ≤ l
  · have hzl : z = l := le_antisymm hz h1
    rw [hzl]; simp only [le_refl, ↓reduceIte, sub_self, zero_div, mul_zero, add_zero]
  · simp only [hz, h2, ↓reduceIte]
/-- Closed-form value of `refineCdf` on the right half `[p, r]` of the window. -/
theorem refineCdf_right {f : ℚ → ℚ} {l p r m z : ℚ} (hlp : l < p) (hpr : p < r) (h1 : p ≤ z) (h2 : z ≤ r) : refineCdf f
    l p r m z = m + (f r - m) * ((z - p) / (r - p)) := by
  unfold refineCdf; have hzl : ¬ z ≤ l := (by linarith); simp only [hzl, ↓reduceIte]; by_cases hzp : z ≤ p
  · have hzp' : z = p := le_antisymm hzp h1; have hne : p - l ≠ 0 := (sub_pos.mpr hlp).ne'
    rw [hzp']; simp only [le_refl, ↓reduceIte, div_self hne, sub_self, zero_div]; ring
  · simp only [hzp, ↓reduceIte]; by_cases hzr : z < r
    · simp only [hzr, ↓reduceIte]
    · have hzr' : z = r := le_antisymm h2 (not_lt.mp hzr); have hne : r - p ≠ 0 := (sub_pos.mpr hpr).ne'
      rw [hzr']; simp only [lt_irrefl, ↓reduceIte, div_self hne]; ring
/-- Affine interpolation `a + (b - a) * ((z - l) / (p - l))` (`a ≤ b`) stays in `[a, b]` on `[l, p]`. -/
theorem affine_interp_bounds {l p a b z : ℚ} (hlp : l < p) (hab : a ≤ b) (h1 : l ≤ z) (h2 : z ≤ p) : a ≤ a + (b - a) *
    ((z - l) / (p - l)) ∧ a + (b - a) * ((z - l) / (p - l)) ≤ b := by
  have hs0 : 0 ≤ (z - l) / (p - l) := div_nonneg (by linarith) (by linarith)
  have hs1 : (z - l) / (p - l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs1)]
/-- An affine interpolation `a + (b - a) * ((z - l) / (p - l))` with `a ≤ b` is monotone in `z`. -/
theorem affine_interp_mono {l p a b x y : ℚ} (hlp : l < p) (hab : a ≤ b) (hxy : x ≤ y) :
    a + (b - a) * ((x - l) / (p - l)) ≤ a + (b - a) * ((y - l) / (p - l)) := by
  have h : (x - l) / (p - l) ≤ (y - l) / (p - l) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]
/-- `refineCdf` through a strictly interior node `(p, m)` preserves monotonicity on `[0, 1]`. -/
theorem refineCdf_mono (v : CakeVal) {l p r m : ℚ} (hl0 : 0 ≤ l) (hlp : l < p) (hpr : p < r)
    (hr1 : r ≤ 1) (hlm : v.cdf l < m) (hmr : m < v.cdf r) (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : refineCdf v.cdf l p r m x ≤ refineCdf v.cdf l p r m y := by
  have hA : ∀ z, 0 ≤ z → z ≤ l → refineCdf v.cdf l p r m z = v.cdf z ∧ v.cdf z ≤ v.cdf l := fun z hz0 hzl =>
    ⟨refineCdf_of_le hzl, v.mono z l hz0 hzl (by linarith)⟩; have hB : ∀ z, l ≤ z → z ≤ p →
      v.cdf l ≤ refineCdf v.cdf l p r m z ∧ refineCdf v.cdf l p r m z ≤ m := fun z h1 h2 => by
    rw [refineCdf_left hlp h1 h2]; exact affine_interp_bounds hlp hlm.le h1 h2
  have hC : ∀ z, p ≤ z → z ≤ r →
      m ≤ refineCdf v.cdf l p r m z ∧ refineCdf v.cdf l p r m z ≤ v.cdf r := fun z h1 h2 => by
    rw [refineCdf_right hlp hpr h1 h2]; exact affine_interp_bounds hpr hmr.le h1 h2
  have hD : ∀ z, r ≤ z → z ≤ 1 → refineCdf v.cdf l p r m z = v.cdf z ∧ v.cdf r ≤ v.cdf z := fun z h1 h2 =>
    ⟨refineCdf_of_ge hlp hpr h1, v.mono r z (by linarith) h1 h2⟩; by_cases hxl : x ≤ l
  · by_cases hyl : y ≤ l
    · rw [(hA x hx hxl).1, (hA y (le_trans hx hxy) hyl).1]; exact v.mono x y hx hxy hy
    · have hyl' : l ≤ y := le_of_lt (lt_of_not_ge hyl); by_cases hyp : y ≤ p
      · linarith [(hA x hx hxl).1, (hA x hx hxl).2, (hB y hyl' hyp).1]
      · have hyp' : p ≤ y := le_of_lt (lt_of_not_ge hyp); by_cases hyr : y ≤ r
        · linarith [(hA x hx hxl).1, (hA x hx hxl).2, (hC y hyp' hyr).1]
        · have hyr' : r ≤ y := le_of_lt (lt_of_not_ge hyr); rw [(hA x hx hxl).1, (hD y hyr' hy).1]
          exact v.mono x y hx hxy hy
  · have hxl' : l ≤ x := le_of_lt (lt_of_not_ge hxl); by_cases hxp : x ≤ p
    · by_cases hyp : y ≤ p
      · rw [refineCdf_left hlp hxl' hxp, refineCdf_left hlp (le_trans hxl' hxy) hyp]
        exact affine_interp_mono hlp hlm.le hxy
      · have hyp' : p ≤ y := le_of_lt (lt_of_not_ge hyp); by_cases hyr : y ≤ r
        · linarith [(hB x hxl' hxp).2, (hC y hyp' hyr).1]
        · have hyr' : r ≤ y := le_of_lt (lt_of_not_ge hyr)
          linarith [(hB x hxl' hxp).2, (hD y hyr' hy).1, (hD y hyr' hy).2]
    · have hxp' : p ≤ x := le_of_lt (lt_of_not_ge hxp); by_cases hxr : x ≤ r
      · by_cases hyr : y ≤ r
        · rw [refineCdf_right hlp hpr hxp' hxr, refineCdf_right hlp hpr (le_trans hxp' hxy) hyr]
          exact affine_interp_mono hpr hmr.le hxy
        · have hyr' : r ≤ y := le_of_lt (lt_of_not_ge hyr)
          linarith [(hC x hxp' hxr).2, (hD y hyr' hy).1, (hD y hyr' hy).2]
      · have hxr' : r ≤ x := le_of_lt (lt_of_not_ge hxr)
        rw [(hD x hxr' (le_trans hxy hy)).1, (hD y (le_trans hxr' hxy) hy).1]; exact v.mono x y hx hxy hy
/-- Exact Robertson–Webb `cut` oracle for `refineCdf v.cdf`, inverting the two affine window halves. -/
def refineCut (v : CakeVal) (l p r m : ℚ) (x α : ℚ) : ℚ :=
  if α ≤ 0 then x
  else if refineCdf v.cdf l p r m x + α ≤ v.cdf l then
    min (v.cutFn 0 (refineCdf v.cdf l p r m x + α)) l
  else if refineCdf v.cdf l p r m x + α ≤ m then
    l + (p - l) * ((refineCdf v.cdf l p r m x + α - v.cdf l) / (m - v.cdf l))
  else if refineCdf v.cdf l p r m x + α < v.cdf r then
    p + (r - p) * ((refineCdf v.cdf l p r m x + α - m) / (v.cdf r - m))
  else max (v.cutFn 0 (refineCdf v.cdf l p r m x + α)) r
/-- Correctness of `refineCut` as a Robertson–Webb `cut` oracle for `refineCdf v.cdf`. -/
theorem refineCut_spec (v : CakeVal) {l p r m : ℚ} (hl0 : 0 ≤ l) (hlp : l < p) (hpr : p < r) (hr1 : r ≤ 1) (hlm : v.cdf
    l < m) (hmr : m < v.cdf r) (x α : ℚ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hα : 0 ≤ α) (hsum : refineCdf v.cdf l p r m x + α
    ≤ 1) : x ≤ refineCut v l p r m x α ∧ refineCut v l p r m x α ≤ 1 ∧ refineCdf v.cdf l p r m (refineCut v l p r m x
    α) = refineCdf v.cdf l p r m x + α := by
  unfold refineCut; by_cases hα0 : α ≤ 0
  · have hαz : α = 0 := le_antisymm hα0 hα; simp only [hα0, ↓reduceIte]; rw [hαz, add_zero]; exact ⟨le_refl _, hx1, rfl⟩
  simp only [hα0, ↓reduceIte]; have hαpos : 0 < α := lt_of_not_ge hα0
  have hmono := refineCdf_mono v hl0 hlp hpr hr1 hlm hmr
  have hg0 : refineCdf v.cdf l p r m 0 = 0 := by rw [refineCdf_of_le hl0, v.cdf_zero]
  have hgx : 0 ≤ refineCdf v.cdf l p r m x := by have h := hmono 0 x (le_refl _) hx hx1; rwa [hg0] at h
  generalize ht : refineCdf v.cdf l p r m x + α = t at hsum ⊢; have ht0 : 0 ≤ t := (by linarith)
  have hkey : ∀ y, 0 ≤ y → y ≤ 1 → refineCdf v.cdf l p r m y = t → x ≤ y ∧ y ≤ 1 ∧ refineCdf v.cdf l p r m y = t := (by
    intro y hy0 hy1 hyt; refine ⟨?_, hy1, hyt⟩; by_contra hlt; have h := hmono y x hy0 (le_of_lt (lt_of_not_ge hlt)) hx1
    linarith); obtain ⟨hc0, hc1, hcc⟩ := v.cutFn_spec 0 t (le_refl _) zero_le_one ht0 (by rw [v.cdf_zero]; linarith)
  rw [v.cdf_zero, zero_add] at hcc; by_cases h1 : t ≤ v.cdf l
  · simp only [h1, ↓reduceIte]; by_cases hcl : v.cutFn 0 t ≤ l
    · rw [min_eq_left hcl]; exact hkey _ hc0 hc1 (by rw [refineCdf_of_le hcl, hcc])
    · have hcl' : l ≤ v.cutFn 0 t := le_of_lt (lt_of_not_ge hcl); rw [min_eq_right hcl']
      have h := v.mono l (v.cutFn 0 t) hl0 hcl' hc1
      exact hkey l hl0 (by linarith) (by rw [refineCdf_of_le (le_refl l)]; linarith)
  simp only [h1, ↓reduceIte]; by_cases h2 : t ≤ m
  · simp only [h2, ↓reduceIte]; have hd : 0 < m - v.cdf l := (by linarith)
    have hu0 : 0 ≤ (t - v.cdf l) / (m - v.cdf l) := div_nonneg (by linarith) hd.le
    have hu1 : (t - v.cdf l) / (m - v.cdf l) ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hu_mul : t - v.cdf l = (t - v.cdf l) / (m - v.cdf l) * (m - v.cdf l) := (div_eq_iff hd.ne').mp rfl
    generalize (t - v.cdf l) / (m - v.cdf l) = u at hu0 hu1 hu_mul ⊢
    have hyl : l ≤ l + (p - l) * u := by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ p - l) hu0]
    have hyp : l + (p - l) * u ≤ p := by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ p - l) (sub_nonneg.mpr hu1)]
    refine hkey _ (by linarith) (by linarith) ?_; rw [refineCdf_left hlp hyl hyp]
    have hne : p - l ≠ 0 := (sub_pos.mpr hlp).ne'
    have hq : (l + (p - l) * u - l) / (p - l) = u := (div_eq_iff hne).mpr (by ring); rw [hq]; linarith
  simp only [h2, ↓reduceIte]; by_cases h3 : t < v.cdf r
  · simp only [h3, ↓reduceIte]; have hd : 0 < v.cdf r - m := (by linarith)
    have hu0 : 0 ≤ (t - m) / (v.cdf r - m) := div_nonneg (by linarith) hd.le
    have hu1 : (t - m) / (v.cdf r - m) ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hu_mul : t - m = (t - m) / (v.cdf r - m) * (v.cdf r - m) := (div_eq_iff hd.ne').mp rfl
    generalize (t - m) / (v.cdf r - m) = u at hu0 hu1 hu_mul ⊢
    have hyp : p ≤ p + (r - p) * u := by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ r - p) hu0]
    have hyr : p + (r - p) * u ≤ r := by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ r - p) (sub_nonneg.mpr hu1)]
    refine hkey _ (by linarith) (by linarith) ?_; rw [refineCdf_right hlp hpr hyp hyr]
    have hne : r - p ≠ 0 := (sub_pos.mpr hpr).ne'
    have hq : (p + (r - p) * u - p) / (r - p) = u := (div_eq_iff hne).mpr (by ring); rw [hq]; linarith
  · simp only [h3, ↓reduceIte]; have h3' : v.cdf r ≤ t := not_lt.mp h3; by_cases hcr : r ≤ v.cutFn 0 t
    · rw [max_eq_left hcr]; exact hkey _ hc0 hc1 (by rw [refineCdf_of_ge hlp hpr hcr, hcc])
    · have hcr' : v.cutFn 0 t ≤ r := le_of_lt (lt_of_not_ge hcr); rw [max_eq_right hcr']
      have h := v.mono (v.cutFn 0 t) r hc0 hcr' hr1
      exact hkey r (by linarith) hr1 (by rw [refineCdf_of_ge hlp hpr (le_refl r)]; linarith)
/-- **Window refinement:** re-interpolate `v` on `[l, r]` through `(p, m)`, preserving `v` outside `(l, r)`. -/
def refineWindow (v : CakeVal) (l p r m : ℚ) (hl0 : 0 ≤ l) (hlp : l < p) (hpr : p < r)
    (hr1 : r ≤ 1) (hlm : v.cdf l < m) (hmr : m < v.cdf r) : CakeVal where
  cdf := refineCdf v.cdf l p r m
  cdf_zero := by rw [refineCdf_of_le hl0, v.cdf_zero]
  cdf_one := by rw [refineCdf_of_ge hlp hpr hr1, v.cdf_one]
  mono := refineCdf_mono v hl0 hlp hpr hr1 hlm hmr
  cutFn := refineCut v l p r m
  cutFn_spec := refineCut_spec v hl0 hlp hpr hr1 hlm hmr
/-! ### Adaptive Stromquist Adversary State -/
/-- Every rigid profile has `sqPsi1, sqPsi2 ≤ -9/100` on `[0, 1/5]` and `≥ 9/100` on `[2/5, 1]`. -/
theorem sqRigid_forms_outside {v : Fin 3 → CakeVal} (hrig : IsStromquistRigid v) : (∀ z : ℚ, 0 ≤ z → z ≤ 1/5 → sqPsi1 v
    z ≤ -(9/100) ∧ sqPsi2 v z ≤ -(9/100)) ∧ (∀ z : ℚ, 2/5 ≤ z → z ≤ 1 → 9/100 ≤ sqPsi1 v z ∧ 9/100 ≤ sqPsi2 v z) := by
  constructor
  · intro z hz0 hz1; have h0 := (hrig 0).1 z hz0 hz1; have h1 := (hrig 1).1 z hz0 hz1; have h2 := (hrig 2).1 z hz0 hz1
    norm_num [sqR1Mass] at h0 h1 h2; unfold sqPsi1 sqPsi2; constructor <;> linarith
  · intro z hz0 hz1; by_cases h35 : z ≤ 3/5
    · have h0 := (hrig 0).2.1 z hz0 h35; have h1 := (hrig 1).2.1 z hz0 h35; have h2 := (hrig 2).2.1 z hz0 h35
      norm_num [sqR1Mass, sqR2Mass] at h0 h1 h2; unfold sqPsi1 sqPsi2; constructor <;> linarith
    · have h35' : 3/5 ≤ z := le_of_lt (lt_of_not_ge h35); by_cases h45 : z ≤ 4/5
      · have h0 := (hrig 0).2.2.1 z h35' h45; have h1 := (hrig 1).2.2.1 z h35' h45; have h2 := (hrig 2).2.2.1 z h35' h45
        norm_num [sqR1Mass, sqR2Mass] at h0 h1 h2; unfold sqPsi1 sqPsi2; constructor <;> linarith
      · have h45' : 4/5 ≤ z := le_of_lt (lt_of_not_ge h45); have h0 := (hrig 0).2.2.2 z h45' hz1
        have h1 := (hrig 1).2.2.2 z h45' hz1; have h2 := (hrig 2).2.2.2 z h45' hz1
        norm_num [sqR1Mass, sqR2Mass, sqR3Mass] at h0 h1 h2; unfold sqPsi1 sqPsi2; constructor <;> linarith
/-- A recorded `lookupCutOverride` hit is a member of the override table. -/
theorem lookupCutOverride_mem {tbl : List (ℚ × ℚ × ℚ)} {x α y : ℚ}
    (h : lookupCutOverride tbl x α = some y) : (x, α, y) ∈ tbl := by
  induction tbl with
  | nil => cases h
  | cons t ts ih =>
    rcases t with ⟨x', α', y'⟩
    simp only [lookupCutOverride] at h; split_ifs at h with heq
    · injection h with hy
      rcases heq with ⟨rfl, rfl⟩
      rw [← hy]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
/-! ## Section 3: General `n ≥ 3` Contiguous Impossibility & Unified Adaptive Adversary -/
/-! ### Sparse `n`-Cycle Rigid Family (`n ≥ 4`) -/
/-- Window mass `w₂ = 1 / (10 n)` for windows `W₂, ..., W_{n-1}` in the `n`-cycle family. -/
def ncW2 (n : Nat) : ℚ := 1 / (10 * (n : ℚ))
/-- Adversary window mass `w₁ = 1 / (100 n²)` for window `W₁` in the `n`-cycle family. -/
def ncW1 (n : Nat) : ℚ := 1 / (100 * (n : ℚ) * (n : ℚ))
/-- Left endpoint `2 k / (2 n - 1)` of core region `R_k`. -/
def ncL (n k : Nat) : ℚ := (2 * (k : ℚ)) / (2 * (n : ℚ) - 1)
/-- Right endpoint `(2 k + 1) / (2 n - 1)` of core region `R_k`. -/
def ncR (n k : Nat) : ℚ := (2 * (k : ℚ) + 1) / (2 * (n : ℚ) - 1)
/-- Basic positivity and hierarchy bounds for `ncW1 n` and `ncW2 n` when `n ≥ 4`. -/
theorem ncW_bounds {n : Nat} (hn : 4 ≤ n) : 0 < ncW1 n ∧ 0 < ncW2 n ∧ (n : ℚ) * ncW1 n = ncW2 n / 10 ∧ ncW2 n ≤ 1/40 ∧
    ncW1 n ≤ ncW2 n / 40 := by
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have hnpos : (0 : ℚ) < (n : ℚ) := (by linarith)
  have hw1 : 0 < ncW1 n := (by unfold ncW1; positivity); have hw2 : 0 < ncW2 n := (by unfold ncW2; positivity)
  have hrel : (n : ℚ) * ncW1 n = ncW2 n / 10 := by unfold ncW1 ncW2; field_simp [hnpos.ne']; ring
  have hw2_le : ncW2 n ≤ 1/40 := by unfold ncW2; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hw1_le : ncW1 n ≤ ncW2 n / 40 := by have : 4 * ncW1 n ≤ (n : ℚ) * ncW1 n := (by nlinarith); linarith
  exact ⟨hw1, hw2, hrel, hw2_le, hw1_le⟩
/-- Monotonicity and boundary identities for `ncL n k` and `ncR n k` (`n ≥ 4`). -/
theorem ncLR_props {n : Nat} (hn : 4 ≤ n) : ncL n 0 = 0 ∧ ncR n (n - 1) = 1 ∧ (∀ k : Nat, ncL n k < ncR n k) ∧ (∀ k :
    Nat, ncR n k < ncL n (k + 1)) ∧ (∀ a b : Nat, a ≤ b → ncL n a ≤ ncL n b) ∧ (∀ a b : Nat, a ≤ b → ncR n a ≤ ncR n b)
    ∧ (∀ a b : Nat, a < b → ncR n a < ncL n b) := by
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have hD : (0 : ℚ) < 2 * (n : ℚ) - 1 := (by linarith)
  refine ⟨by simp [ncL], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ncR; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp [hD.ne']; ring
  · intro k; unfold ncL ncR; exact div_lt_div_of_pos_right (by linarith) hD
  · intro k; unfold ncL ncR; push_cast; exact div_lt_div_of_pos_right (by linarith) hD
  · intro a b hab; unfold ncL; have : (a : ℚ) ≤ (b : ℚ) := (by exact_mod_cast hab)
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  · intro a b hab; unfold ncR; have : (a : ℚ) ≤ (b : ℚ) := (by exact_mod_cast hab)
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  · intro a b hab; unfold ncL ncR; have : (a : ℚ) + 1 ≤ (b : ℚ) := (by exact_mod_cast hab)
    exact div_lt_div_of_pos_right (by linarith) hD
/-- Explicit 5- to 7-cell piecewise-linear partition defining `ncBaselineVal` for agent `i : Fin n` (`n ≥ 4`). -/
def ncCells (n : Nat) (i : Fin n) : List PLCell :=
  let w2 := ncW2 n
  let w1 := ncW1 n
  if i.val = 0 then
    [⟨0, ncR n 0, 1/2 - w2 / 4 - w1 / 2⟩, ⟨ncR n 0, ncL n 1, w1⟩,
     ⟨ncL n 1, ncR n 1, 1/2 - 3 * w2 / 4 - w1 / 2⟩, ⟨ncR n 1, ncL n 2, w2⟩, ⟨ncL n 2, 1, 0⟩]
  else if i.val = 1 then
    [⟨0, ncR n 0, 0⟩, ⟨ncR n 0, ncL n 1, w1⟩, ⟨ncL n 1, ncR n 1, 1/2 - 3 * w2 / 4 - 3 * w1 / 4⟩, ⟨ncR n 1, ncL n 2, w2⟩,
     ⟨ncL n 2, ncR n 2, 1/2 - 5 * w2 / 4 - w1 / 4⟩, ⟨ncR n 2, ncL n 3, w2⟩, ⟨ncL n 3, 1, 0⟩]
  else if i.val = n - 2 then
    [⟨0, ncR n (n - 3), 0⟩, ⟨ncR n (n - 3), ncL n (n - 2), w2⟩, ⟨ncL n (n - 2), ncR n (n - 2), 1/2 - 5 * w2 / 4⟩,
     ⟨ncR n (n - 2), ncL n (n - 1), w2⟩, ⟨ncL n (n - 1), 1, 1/2 - 3 * w2 / 4⟩]
  else if i.val = n - 1 then
    [⟨0, ncR n 0, 1/2 - w2 / 4 - 3 * w1 / 4⟩, ⟨ncR n 0, ncL n 1, w1⟩,
     ⟨ncL n 1, ncR n (n - 2), 0⟩, ⟨ncR n (n - 2), ncL n (n - 1), w2⟩,
     ⟨ncL n (n - 1), 1, 1/2 - 3 * w2 / 4 - w1 / 4⟩]
  else
    [⟨0, ncR n (i.val - 1), 0⟩, ⟨ncR n (i.val - 1), ncL n i.val, w2⟩,
     ⟨ncL n i.val, ncR n i.val, 1/2 - 3 * w2 / 2⟩, ⟨ncR n i.val, ncL n (i.val + 1), w2⟩,
     ⟨ncL n (i.val + 1), ncR n (i.val + 1), 1/2 - 3 * w2 / 2⟩,
     ⟨ncR n (i.val + 1), ncL n (i.val + 2), w2⟩, ⟨ncL n (i.val + 2), 1, 0⟩]
/-- `ncCells n i` is a valid partition of `[0, 1]` with non-negative weights summing to `1`. -/
theorem ncCells_valid {n : Nat} (hn : 4 ≤ n) (i : Fin n) : PLCellsPartition 0 1 (ncCells n i) ∧ (∀ c ∈ ncCells n i, 0 ≤
    c.w) ∧ plCellsMass (ncCells n i) = 1 := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, hw2_le, hw1_le⟩ := ncW_bounds hn
  have hlt1 : ∀ k : ℕ, k < n → ncL n k < 1 := fun k hk => by
    rw [← hRn1]; exact lt_of_lt_of_le (hLR k) (hRmo k (n - 1) (by omega))
  have hRpos : ∀ k : ℕ, 0 < ncR n k := fun k => by rw [← hL0]; exact lt_of_le_of_lt (hLmo 0 k (Nat.zero_le _)) (hLR k)
  unfold ncCells; dsimp only; split_ifs with h0 h1 h2 h3
  · refine ⟨⟨rfl, hRpos 0, rfl, hRL 0, rfl, hLR 1, rfl, hRL 1, rfl, hlt1 2 (by omega), rfl⟩, ?_, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> linarith
    · simp only [plCellsMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · refine ⟨⟨rfl, hRpos 0, rfl, hRL 0, rfl, hLR 1, rfl, hRL 1, rfl, hLR 2, rfl, hRL 2, rfl,
      hlt1 3 (by omega), rfl⟩, ?_, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    · simp only [plCellsMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · have hstep1 : ncR n (n - 3) < ncL n (n - 2) := by rw [← show n - 3 + 1 = n - 2 by omega]; exact hRL (n - 3)
    have hstep2 : ncR n (n - 2) < ncL n (n - 1) := by rw [← show n - 2 + 1 = n - 1 by omega]; exact hRL (n - 2)
    refine ⟨⟨rfl, hRpos _, rfl, hstep1, rfl, hLR _, rfl, hstep2, rfl, hlt1 _ (by omega), rfl⟩, ?_, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> linarith
    · simp only [plCellsMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · have hmid : ncL n 1 < ncR n (n - 2) := lt_of_le_of_lt (hLmo 1 (n - 2) (by omega)) (hLR (n - 2))
    have hstep2 : ncR n (n - 2) < ncL n (n - 1) := by rw [← show n - 2 + 1 = n - 1 by omega]; exact hRL (n - 2)
    refine ⟨⟨rfl, hRpos 0, rfl, hRL 0, rfl, hmid, rfl, hstep2, rfl, hlt1 _ (by omega), rfl⟩, ?_, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> linarith
    · simp only [plCellsMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · have hstep0 : ncR n (i.val - 1) < ncL n i.val := by
      rw [← show i.val - 1 + 1 = i.val by omega]; exact hRL (i.val - 1)
    refine ⟨⟨rfl, hRpos _, rfl, hstep0, rfl, hLR _, rfl, hRL _, rfl, hLR _, rfl, hRL _, rfl,
      hlt1 (i.val + 2) (by omega), rfl⟩, ?_, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    · simp only [plCellsMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
/-- Baseline `n`-cycle `CakeVal` for agent `i : Fin n` (`n ≥ 4`). -/
def ncBaselineVal (n : Nat) (hn : 4 ≤ n) (i : Fin n) : CakeVal :=
  plCellsToCakeVal (ncCells n i) (ncCells_valid hn i).1 (ncCells_valid hn i).2.1
    (ncCells_valid hn i).2.2
/-- `n`-cycle rigid profile (`n ≥ 4`): matches `ncBaselineVal` outside `(ncR n 0, ncL n 1)` and on non-active agents. -/
def IsNCycleRigid (n : Nat) (hn : 4 ≤ n) (v : Fin n → CakeVal) : Prop :=
  (∀ (i : Fin n) (z : ℚ), (z ≤ ncR n 0 ∨ ncL n 1 ≤ z) → (v i).cdf z = (ncBaselineVal n hn i).cdf z) ∧
  (∀ (i : Fin n), 2 ≤ i.val → i.val ≤ n - 2 → ∀ z : ℚ, (v i).cdf z = (ncBaselineVal n hn i).cdf z)
/-- Helper: `plCdfAux` at a point inside the head cell `[l, r]`. -/
theorem plCdfAux_cons_in {l r w : ℚ} {cs : List PLCell} {x : ℚ} (_hlt : l < r) (h1 : l ≤ x) (h2 : x ≤ r) : plCdfAux x
    (⟨l, r, w⟩ :: cs) = w * ((x - l) / (r - l)) := by
  rw [plCdfAux]; by_cases hx : x ≤ l
  · have heq : x = l := le_antisymm hx h1; rw [heq]; simp only [le_refl, ↓reduceIte, sub_self, zero_div, mul_zero]
  · simp only [hx, h2, ↓reduceIte]
/-- Helper: `plCdfAux` at a point `x ≥ r` past the head cell of a partition. -/
theorem plCdfAux_cons_ge {l r w : ℚ} {cs : List PLCell} {b x : ℚ} (hlt : l < r) (hpart : PLCellsPartition r b cs) (hx :
    r ≤ x) : plCdfAux x (⟨l, r, w⟩ :: cs) = w + plCdfAux x cs := by
  conv_lhs => rw [plCdfAux]
  have hnotl : ¬ x ≤ l := (by linarith); by_cases hxr : x ≤ r
  · have heq : x = r := le_antisymm hxr hx; rw [heq, plCdfAux_eq_zero_of_le hpart (le_refl _), add_zero]
    have hnotl' : ¬ r ≤ l := not_le.mpr hlt
    simp only [hnotl', le_refl, ↓reduceIte, div_self (sub_pos.mpr hlt).ne', mul_one]
  · simp only [hnotl, hxr, ↓reduceIte]
/-- Uniform window interpolation `b_m(x) = w₂ * (x - R(m-1)) / (L(m) - R(m-1))` on `W_m`. -/
def ncWinFrac (n m : Nat) (x : ℚ) : ℚ := ncW2 n * ((x - ncR n (m - 1)) / (ncL n m - ncR n (m - 1)))
/-- Window mass offset for the three active `W₁`-agents `0`, `1`, and `n - 1`. -/
def ncActiveBase (n : Nat) : Fin 3 → ℚ
  | 0 => 1/2 - ncW2 n / 4 - ncW1 n / 2 | 1 => 0 | 2 => 1/2 - ncW2 n / 4 - 3 * ncW1 n / 4
/-- Map `Fin 3` to the three active `W₁`-agents `{0, 1, n - 1}` in `Fin n` (`n ≥ 4`). -/
def ncActiveIdx {n : Nat} (hn : 4 ≤ n) : Fin 3 → Fin n
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨n - 1, by omega⟩
/-- First `n`-cycle telescoping linear form `Φ₁(v, x) - T` (`T = n w₁ / 2`). -/
def ncPsi1 (n : Nat) (hn : 4 ≤ n) (v : Fin n → CakeVal) (x : ℚ) : ℚ :=
  2 * ((n : ℚ) - 1) * ((v (ncActiveIdx hn 0)).cdf x - ncActiveBase n 0) -
    ((n : ℚ) - 2) * (v (ncActiveIdx hn 1)).cdf x - (n : ℚ) * ncW1 n / 2
/-- Second `n`-cycle telescoping linear form `Φ₂(v, x) - T` (`T = n w₁ / 2`). -/
def ncPsi2 (n : Nat) (hn : 4 ≤ n) (v : Fin n → CakeVal) (x : ℚ) : ℚ :=
  (v (ncActiveIdx hn 1)).cdf x +
    ((n : ℚ) - 1) * ((v (ncActiveIdx hn 2)).cdf x - ncActiveBase n 2) - (n : ℚ) * ncW1 n / 2
/-- Quantitative `n`-cycle Stromquist box (`n ≥ 4`) straddling `T = n w₁ / 2`. -/
structure StromquistBoxN (n : Nat) (w1 : ℚ) where
  aL : Fin 3 → ℚ
  aR : Fin 3 → ℚ
  gap : ℚ
  gap_pos : 0 < gap
  aL_nonneg : ∀ j, 0 ≤ aL j
  aR_le : ∀ j, aR j ≤ w1
  width_ge : ∀ j, gap ≤ aR j - aL j
  phi1_L : 2 * ((n : ℚ) - 1) * aL 0 - ((n : ℚ) - 2) * aL 1 ≤ (n : ℚ) * w1 / 2 - gap
  phi2_L : aL 1 + ((n : ℚ) - 1) * aL 2 ≤ (n : ℚ) * w1 / 2 - gap
  phi1_R : (n : ℚ) * w1 / 2 + gap ≤ 2 * ((n : ℚ) - 1) * aR 0 - ((n : ℚ) - 2) * aR 1
  phi2_R : (n : ℚ) * w1 / 2 + gap ≤ aR 1 + ((n : ℚ) - 1) * aR 2
/-- Initial `n`-cycle Stromquist box `[0, ncW1 n]^3` with gap `ncW1 n`. -/
def ncInitBox {n : Nat} (hn : 3 ≤ n) (w1 : ℚ) (hw1 : 0 < w1) : StromquistBoxN n w1 where
  aL := fun _ => 0
  aR := fun _ => w1
  gap := w1
  gap_pos := hw1
  aL_nonneg := fun _ => le_refl 0
  aR_le := fun _ => le_refl _
  width_ge := fun _ => by linarith
  phi1_L := by have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); nlinarith
  phi2_L := by have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); nlinarith
  phi1_R := by have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); nlinarith
  phi2_R := by have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); nlinarith
/-- Result of splitting a `StromquistBoxN n` along coordinate `j : Fin 3` at `α ∈ (aL j, aR j)`. -/
theorem sqSplitN_exists {n : Nat} (hn : 3 ≤ n) {w1 : ℚ} (B : StromquistBoxN n w1) (j : Fin 3) (α : ℚ) (hlo : B.aL j < α)
  (hhi : α < B.aR j) : ∃ (M : Fin 3 → ℚ) (nextB : StromquistBoxN n w1), M j = α ∧ (∀ k, B.aL k < M k ∧ M k < B.aR k) ∧
  nextB.gap = B.gap / (8 * ((n : ℚ) - 1)) ∧ ((nextB.aL = M ∧ nextB.aR = B.aR) ∨ (nextB.aL = B.aL ∧ nextB.aR = M)) := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have hnm1 : (2 : ℚ) ≤ (n : ℚ) - 1 := (by linarith)
  have hnm2 : (1 : ℚ) ≤ (n : ℚ) - 2 := (by linarith); have hnm1_pos : (0 : ℚ) < (n : ℚ) - 1 := (by linarith)
  have hnm2_pos : (0 : ℚ) < (n : ℚ) - 2 := (by linarith); have hg := B.gap_pos; have hw0 := B.width_ge 0
  have hw1 := B.width_ge 1; have hw2 := B.width_ge 2; set T : ℚ := (n : ℚ) * w1 / 2 with hT_def
  have hphi1L : 2 * ((n : ℚ) - 1) * B.aL 0 - ((n : ℚ) - 2) * B.aL 1 ≤ T - B.gap := B.phi1_L
  have hphi2L : B.aL 1 + ((n : ℚ) - 1) * B.aL 2 ≤ T - B.gap := B.phi2_L
  have hphi1R : T + B.gap ≤ 2 * ((n : ℚ) - 1) * B.aR 0 - ((n : ℚ) - 2) * B.aR 1 := B.phi1_R
  have hphi2R : T + B.gap ≤ B.aR 1 + ((n : ℚ) - 1) * B.aR 2 := B.phi2_R
  set g' : ℚ := B.gap / (8 * ((n : ℚ) - 1)) with hg'_def; have hg' : 0 < g' := (by rw [hg'_def]; positivity)
  have hg'_le16 : g' ≤ B.gap / 16 := by
    rw [hg'_def, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hnm1, hg]
  have hg'_le2n : g' ≤ B.gap / (2 * ((n : ℚ) - 1)) := by
    rw [hg'_def, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hnm1, hg]
  have hg'_le4n : g' ≤ B.gap / (4 * ((n : ℚ) - 1)) := by
    rw [hg'_def, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hnm1, hg]
  have hmul_2n : B.gap / (2 * ((n : ℚ) - 1)) * (2 * ((n : ℚ) - 1)) = B.gap := by field_simp [hnm1_pos.ne']
  have hmul_2n_half : B.gap / (2 * ((n : ℚ) - 1)) * ((n : ℚ) - 1) = B.gap / 2 := by field_simp [hnm1_pos.ne']
  have hmul_4n : B.gap / (4 * ((n : ℚ) - 1)) * ((n : ℚ) - 1) = B.gap / 4 := by field_simp [hnm1_pos.ne']
  have hmul_n : B.gap / ((n : ℚ) - 1) * ((n : ℚ) - 1) = B.gap := by field_simp [hnm1_pos.ne']
  have hd2_le : B.gap / (2 * ((n : ℚ) - 1)) ≤ B.gap := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hnm1, hg]
  have hd4_le : B.gap / (4 * ((n : ℚ) - 1)) ≤ B.gap := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hnm1, hg]
  have hd1_le : B.gap / ((n : ℚ) - 1) ≤ B.gap := by rw [div_le_iff₀ hnm1_pos]; nlinarith only [hnm1, hg]
  have hd2_pos : (0 : ℚ) < B.gap / (2 * ((n : ℚ) - 1)) := by positivity
  have hd4_pos : (0 : ℚ) < B.gap / (4 * ((n : ℚ) - 1)) := by positivity
  have mkL : ∀ (M : Fin 3 → ℚ), (∀ k, B.aL k < M k ∧ M k < B.aR k) → (∀ k, g' ≤ B.aR k - M k) →
      2 * ((n : ℚ) - 1) * M 0 - ((n : ℚ) - 2) * M 1 ≤ T - g' → M 1 + ((n : ℚ) - 1) * M 2 ≤ T - g' → M j = α →
      ∃ (M' : Fin 3 → ℚ) (nextB : StromquistBoxN n w1), M' j = α ∧ (∀ k, B.aL k < M' k ∧ M' k < B.aR k) ∧
        nextB.gap = g' ∧ ((nextB.aL = M' ∧ nextB.aR = B.aR) ∨ (nextB.aL = B.aL ∧ nextB.aR = M')) :=
    fun M hMb hw h1 h2 hMc => ⟨M, ⟨M, B.aR, g', hg', fun k => le_trans (B.aL_nonneg k) (hMb k).1.le, B.aR_le, hw,
      by linarith only [h1, hT_def], by linarith only [h2, hT_def], by linarith only [hphi1R, hT_def, hg'_le16, hg],
      by linarith only [hphi2R, hT_def, hg'_le16, hg]⟩, hMc, hMb, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have mkR : ∀ (M : Fin 3 → ℚ), (∀ k, B.aL k < M k ∧ M k < B.aR k) → (∀ k, g' ≤ M k - B.aL k) →
      T + g' ≤ 2 * ((n : ℚ) - 1) * M 0 - ((n : ℚ) - 2) * M 1 → T + g' ≤ M 1 + ((n : ℚ) - 1) * M 2 → M j = α →
      ∃ (M' : Fin 3 → ℚ) (nextB : StromquistBoxN n w1), M' j = α ∧ (∀ k, B.aL k < M' k ∧ M' k < B.aR k) ∧
        nextB.gap = g' ∧ ((nextB.aL = M' ∧ nextB.aR = B.aR) ∨ (nextB.aL = B.aL ∧ nextB.aR = M')) :=
    fun M hMb hw h1 h2 hMc => ⟨M, ⟨B.aL, M, g', hg', B.aL_nonneg, fun k => le_trans (hMb k).2.le (B.aR_le k), hw,
      by linarith only [hphi1L, hT_def, hg'_le16, hg], by linarith only [hphi2L, hT_def, hg'_le16, hg],
      by linarith only [h1, hT_def], by linarith only [h2, hT_def]⟩, hMc, hMb, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hO : B.gap ≤ min (B.aR 1) (T - ((n : ℚ) - 1) * B.aL 2) - max (B.aL 1) (T - ((n : ℚ) - 1) * B.aR 2) := by
    rw [le_sub_iff_add_le]; apply le_min
    · rw [add_comm, ← le_sub_iff_add_le]; exact max_le (by linarith only [hw1]) (by linarith only [hphi2R])
    · rw [add_comm, ← le_sub_iff_add_le]; exact max_le (by linarith only [hphi2L]) (by nlinarith only [hw2, hnm1, hg])
  fin_cases j
  · change B.aL 0 < α at hlo; change α < B.aR 0 at hhi; set loO := max (B.aL 1) (T - ((n : ℚ) - 1) * B.aR 2)
    set hiO := min (B.aR 1) (T - ((n : ℚ) - 1) * B.aL 2); have hO' : B.gap ≤ hiO - loO := hO
    have hhiO1 : hiO ≤ B.aR 1 := min_le_left _ _; have hloO1 : B.aL 1 ≤ loO := le_max_left _ _
    have hhiO2 : hiO ≤ T - ((n : ℚ) - 1) * B.aL 2 := min_le_right _ _
    have hloO2 : T - ((n : ℚ) - 1) * B.aR 2 ≤ loO := le_max_right _ _
    by_cases hside : (2 * ((n : ℚ) - 1) * α - T) / ((n : ℚ) - 2) ≤ (loO + hiO) / 2
    · set thr := (2 * ((n : ℚ) - 1) * α - T) / ((n : ℚ) - 2) with hthr_def; set lo1 := max (B.aL 1) thr
      set m1 := (lo1 + hiO) / 2 with hm1_def; set hi2 := min (B.aR 2) ((T - m1) / ((n : ℚ) - 1))
      set m2 := (B.aL 2 + hi2) / 2 with hm2_def; have hlo1_ge : B.aL 1 ≤ lo1 := le_max_left _ _
      have hlo1_hiO : B.gap / 2 ≤ hiO - lo1 := by
        have : lo1 ≤ (loO + hiO) / 2 := max_le (by linarith only [hloO1, hO', hg]) hside; linarith only [this, hO']
      have hm1_lt : m1 < B.aR 1 := by linarith only [hm1_def, hlo1_hiO, hhiO1, hg]
      have hm1_gt : B.aL 1 < m1 := by linarith only [hm1_def, hlo1_hiO, hlo1_ge, hg]
      have hhi2_ge : B.aL 2 + B.gap / (4 * ((n : ℚ) - 1)) ≤ hi2 := (by
        apply le_min (by linarith only [hw2, hd4_le]); rw [le_div_iff₀ hnm1_pos]
        have hm1_hiO : m1 ≤ hiO - B.gap / 4 := by linarith only [hm1_def, hlo1_hiO]
        nlinarith only [hhiO2, hm1_hiO, hmul_4n]); have hhi2_le : hi2 ≤ B.aR 2 := min_le_left _ _
      have hm2_gt : B.aL 2 < m2 := by linarith only [hm2_def, hhi2_ge, hd4_pos]
      have hm2_lt : m2 < B.aR 2 := by linarith only [hm2_def, hhi2_ge, hhi2_le, hd4_pos]
      have hR0_α : g' ≤ B.aR 0 - α := (by
        have h1 : 2 * ((n : ℚ) - 1) * α - T ≤ ((loO + hiO) / 2) * ((n : ℚ) - 2) := (div_le_iff₀ hnm2_pos).mp hside
        have h2 : B.gap ≤ 2 * ((n : ℚ) - 1) * (B.aR 0 - α) := by nlinarith only [h1, hphi1R, hhiO1, hO', hnm2_pos, hg]
        have h3 : g' * (2 * ((n : ℚ) - 1)) ≤ B.gap := by nlinarith only [hg'_le2n, hmul_2n, hnm1_pos]
        nlinarith only [h2, h3, hnm1_pos]); refine mkL (fun | 0 => α | 1 => m1 | 2 => m2)
        (fun | 0 => ⟨hlo, hhi⟩ | 1 => ⟨hm1_gt, hm1_lt⟩ | 2 => ⟨hm2_gt, hm2_lt⟩)
        (fun | 0 => hR0_α | 1 => by linarith only [hm1_def, hlo1_hiO, hhiO1, hg'_le16, hg]
             | 2 => by linarith only [hm2_def, hhi2_ge, hhi2_le, hg'_le16, hg, hw2]) ?_ ?_ rfl
      · have hthr_le : thr ≤ lo1 := le_max_right _ _
        have hmul : 2 * ((n : ℚ) - 1) * α - T = ((n : ℚ) - 2) * thr := by rw [hthr_def]; field_simp [hnm2_pos.ne']
        nlinarith only [hmul, hthr_le, hm1_def, hlo1_hiO, hnm2, hg'_le16, hg]
      · have hhi2_r : hi2 ≤ (T - m1) / ((n : ℚ) - 1) := min_le_right _ _
        have hmul : hi2 * ((n : ℚ) - 1) ≤ T - m1 := (le_div_iff₀ hnm1_pos).mp hhi2_r
        nlinarith only [hmul, hhi2_ge, hm2_def, hmul_4n, hg'_le16, hg, hnm1_pos]
    · have hside' : (loO + hiO) / 2 < (2 * ((n : ℚ) - 1) * α - T) / ((n : ℚ) - 2) := lt_of_not_ge hside
      set thr := (2 * ((n : ℚ) - 1) * α - T) / ((n : ℚ) - 2) with hthr_def; set hi1 := min (B.aR 1) thr
      set m1 := (loO + hi1) / 2 with hm1_def; set lo2 := max (B.aL 2) ((T - m1) / ((n : ℚ) - 1))
      set m2 := (lo2 + B.aR 2) / 2 with hm2_def; have hhi1_le : hi1 ≤ B.aR 1 := min_le_left _ _
      have hloO_hi1 : B.gap / 2 ≤ hi1 - loO := by
        have : (loO + hiO) / 2 ≤ hi1 := le_min (by linarith only [hhiO1, hO', hg]) hside'.le; linarith only [this, hO']
      have hm1_gt : B.aL 1 < m1 := by linarith only [hm1_def, hloO_hi1, hloO1, hg]
      have hm1_lt : m1 < B.aR 1 := by linarith only [hm1_def, hloO_hi1, hhi1_le, hg]
      have hlo2_le : lo2 ≤ B.aR 2 - B.gap / (4 * ((n : ℚ) - 1)) := (by
        apply max_le (by linarith only [hw2, hd4_le]); rw [div_le_iff₀ hnm1_pos]
        have hm1_loO : loO + B.gap / 4 ≤ m1 := by linarith only [hm1_def, hloO_hi1]
        nlinarith only [hloO2, hm1_loO, hmul_4n]); have hlo2_ge : B.aL 2 ≤ lo2 := le_max_left _ _
      have hm2_gt : B.aL 2 < m2 := by linarith only [hm2_def, hlo2_le, hlo2_ge, hd4_pos]
      have hm2_lt : m2 < B.aR 2 := (by linarith only [hm2_def, hlo2_le, hd4_pos]); have hα_L0 : g' ≤ α - B.aL 0 := (by
        have h1 : ((loO + hiO) / 2) * ((n : ℚ) - 2) < 2 * ((n : ℚ) - 1) * α - T := (lt_div_iff₀ hnm2_pos).mp hside'
        have h2 : B.gap ≤ 2 * ((n : ℚ) - 1) * (α - B.aL 0) := by nlinarith only [h1, hphi1L, hloO1, hO', hnm2_pos, hg]
        have h3 : g' * (2 * ((n : ℚ) - 1)) ≤ B.gap := by nlinarith only [hg'_le2n, hmul_2n, hnm1_pos]
        nlinarith only [h2, h3, hnm1_pos]); refine mkR (fun | 0 => α | 1 => m1 | 2 => m2)
        (fun | 0 => ⟨hlo, hhi⟩ | 1 => ⟨hm1_gt, hm1_lt⟩ | 2 => ⟨hm2_gt, hm2_lt⟩)
        (fun | 0 => hα_L0 | 1 => by linarith only [hm1_def, hloO_hi1, hloO1, hg'_le16, hg]
             | 2 => by linarith only [hm2_def, hlo2_le, hlo2_ge, hg'_le16, hg, hw2]) ?_ ?_ rfl
      · have hhi1_le' : hi1 ≤ thr := min_le_right _ _
        have hmul : 2 * ((n : ℚ) - 1) * α - T = ((n : ℚ) - 2) * thr := by rw [hthr_def]; field_simp [hnm2_pos.ne']
        nlinarith only [hmul, hhi1_le', hm1_def, hloO_hi1, hnm2, hg'_le16, hg]
      · have hlo2_r : (T - m1) / ((n : ℚ) - 1) ≤ lo2 := le_max_right _ _
        have hmul : T - m1 ≤ lo2 * ((n : ℚ) - 1) := (div_le_iff₀ hnm1_pos).mp hlo2_r
        nlinarith only [hmul, hlo2_le, hm2_def, hmul_4n, hg'_le16, hg, hnm1_pos]
  · change B.aL 1 < α at hlo; change α < B.aR 1 at hhi; set loO := max (B.aL 1) (T - ((n : ℚ) - 1) * B.aR 2)
    set hiO := min (B.aR 1) (T - ((n : ℚ) - 1) * B.aL 2); have hO' : B.gap ≤ hiO - loO := hO
    have hhiO1 : hiO ≤ B.aR 1 := min_le_left _ _; have hloO1 : B.aL 1 ≤ loO := le_max_left _ _
    have hhiO2 : hiO ≤ T - ((n : ℚ) - 1) * B.aL 2 := min_le_right _ _
    have hloO2 : T - ((n : ℚ) - 1) * B.aR 2 ≤ loO := le_max_right _ _; by_cases hside : α ≤ (loO + hiO) / 2
    · set hi0 := min (B.aR 0) ((T + ((n : ℚ) - 2) * α) / (2 * ((n : ℚ) - 1))); set m0 := (B.aL 0 + hi0) / 2 with hm0_def
      set hi2 := min (B.aR 2) ((T - α) / ((n : ℚ) - 1)); set m2 := (B.aL 2 + hi2) / 2 with hm2_def
      have hhi0_ge : B.aL 0 + B.gap / (2 * ((n : ℚ) - 1)) ≤ hi0 := by
        apply le_min (by linarith only [hw0, hd2_le]); rw [le_div_iff₀ (by positivity)]
        nlinarith only [hphi1L, hlo, hnm2_pos, hmul_2n]
      have hhi2_ge : B.aL 2 + B.gap / (2 * ((n : ℚ) - 1)) ≤ hi2 := by
        apply le_min (by linarith only [hw2, hd2_le]); rw [le_div_iff₀ hnm1_pos]
        nlinarith only [hhiO2, hside, hO', hmul_2n_half]
      have hhi0_le : hi0 ≤ B.aR 0 := min_le_left _ _; have hhi2_le : hi2 ≤ B.aR 2 := min_le_left _ _
      refine mkL (fun | 0 => m0 | 1 => α | 2 => m2)
        (fun | 0 => ⟨by linarith, by linarith⟩ | 1 => ⟨hlo, hhi⟩ | 2 => ⟨by linarith, by linarith⟩)
        (fun | 0 => by linarith only [hm0_def, hhi0_le, hw0, hg'_le16, hg]
             | 1 => by linarith only [hside, hO', hhiO1, hg'_le16, hg]
             | 2 => by linarith only [hm2_def, hhi2_le, hw2, hg'_le16, hg]) ?_ ?_ rfl
      · have hhi0_r : hi0 ≤ (T + ((n : ℚ) - 2) * α) / (2 * ((n : ℚ) - 1)) := min_le_right _ _
        have hmul : hi0 * (2 * ((n : ℚ) - 1)) ≤ T + ((n : ℚ) - 2) * α := (le_div_iff₀ (by positivity)).mp hhi0_r
        nlinarith only [hmul, hm0_def, hphi1L, hlo, hnm2_pos, hg'_le16, hg]
      · have hhi2_r : hi2 ≤ (T - α) / ((n : ℚ) - 1) := min_le_right _ _
        have hmul : hi2 * ((n : ℚ) - 1) ≤ T - α := (le_div_iff₀ hnm1_pos).mp hhi2_r
        nlinarith only [hmul, hm2_def, hhi2_ge, hmul_2n_half, hg'_le16, hg, hnm1_pos]
    · have hside' : (loO + hiO) / 2 < α := lt_of_not_ge hside
      set lo0 := max (B.aL 0) ((T + ((n : ℚ) - 2) * α) / (2 * ((n : ℚ) - 1))); set m0 := (lo0 + B.aR 0) / 2 with hm0_def
      set lo2 := max (B.aL 2) ((T - α) / ((n : ℚ) - 1)); set m2 := (lo2 + B.aR 2) / 2 with hm2_def
      have hlo0_le : lo0 ≤ B.aR 0 - B.gap / (2 * ((n : ℚ) - 1)) := by
        apply max_le (by linarith only [hw0, hd2_le]); rw [div_le_iff₀ (by positivity)]
        nlinarith only [hphi1R, hhi, hnm2_pos, hmul_2n]
      have hlo2_le : lo2 ≤ B.aR 2 - B.gap / (2 * ((n : ℚ) - 1)) := by
        apply max_le (by linarith only [hw2, hd2_le]); rw [div_le_iff₀ hnm1_pos]
        nlinarith only [hloO2, hside', hO', hmul_2n_half]
      have hlo0_ge : B.aL 0 ≤ lo0 := le_max_left _ _; have hlo2_ge : B.aL 2 ≤ lo2 := le_max_left _ _
      refine mkR (fun | 0 => m0 | 1 => α | 2 => m2)
        (fun | 0 => ⟨by linarith, by linarith⟩ | 1 => ⟨hlo, hhi⟩ | 2 => ⟨by linarith, by linarith⟩)
        (fun | 0 => by linarith only [hm0_def, hlo0_ge, hw0, hg'_le16, hg]
             | 1 => by linarith only [hside', hO', hloO1, hg'_le16, hg]
             | 2 => by linarith only [hm2_def, hlo2_ge, hw2, hg'_le16, hg]) ?_ ?_ rfl
      · have hlo0_r : (T + ((n : ℚ) - 2) * α) / (2 * ((n : ℚ) - 1)) ≤ lo0 := le_max_right _ _
        have hmul : T + ((n : ℚ) - 2) * α ≤ lo0 * (2 * ((n : ℚ) - 1)) := (div_le_iff₀ (by positivity)).mp hlo0_r
        nlinarith only [hmul, hm0_def, hphi1R, hhi, hnm2_pos, hg'_le16, hg]
      · have hlo2_r : (T - α) / ((n : ℚ) - 1) ≤ lo2 := le_max_right _ _
        have hmul : T - α ≤ lo2 * ((n : ℚ) - 1) := (div_le_iff₀ hnm1_pos).mp hlo2_r
        nlinarith only [hmul, hm2_def, hlo2_le, hmul_2n_half, hg'_le16, hg, hnm1_pos]
  · change B.aL 2 < α at hlo; change α < B.aR 2 at hhi; set loO := max (B.aL 2) ((T - B.aR 1) / ((n : ℚ) - 1))
    set hiO := min (B.aR 2) ((T - B.aL 1) / ((n : ℚ) - 1)); have hO2 : B.gap / ((n : ℚ) - 1) ≤ hiO - loO := by
      rw [le_sub_iff_add_le]; apply le_min
      · rw [add_comm, ← le_sub_iff_add_le]; exact max_le (by linarith only [hw2, hd1_le])
          (by rw [div_le_iff₀ hnm1_pos]; nlinarith only [hphi2R, hmul_n])
      · rw [add_comm, ← le_sub_iff_add_le]
        exact max_le (by rw [div_sub_div_same, le_div_iff₀ hnm1_pos]; nlinarith only [hphi2L])
          (by rw [div_sub_div_same, div_le_div_iff_of_pos_right hnm1_pos]; linarith only [hw1])
    have hhiO2 : hiO ≤ B.aR 2 := min_le_left _ _; have hloO2 : B.aL 2 ≤ loO := le_max_left _ _
    have hhiO1 : hiO ≤ (T - B.aL 1) / ((n : ℚ) - 1) := min_le_right _ _
    have hloO1 : (T - B.aR 1) / ((n : ℚ) - 1) ≤ loO := le_max_right _ _
    have hhalf_eq : B.gap / ((n : ℚ) - 1) / 2 = B.gap / (2 * ((n : ℚ) - 1)) := by field_simp [hnm1_pos.ne']
    by_cases hside : α ≤ (loO + hiO) / 2
    · set hi1 := min (B.aR 1) (T - ((n : ℚ) - 1) * α); set m1 := (B.aL 1 + hi1) / 2 with hm1_def
      set hi0 := min (B.aR 0) ((T + ((n : ℚ) - 2) * m1) / (2 * ((n : ℚ) - 1)))
      set m0 := (B.aL 0 + hi0) / 2 with hm0_def; have hhi1_ge : B.aL 1 + B.gap / 2 ≤ hi1 := (by
        apply le_min (by linarith only [hw1, hg])
        have hmul : hiO * ((n : ℚ) - 1) ≤ T - B.aL 1 := (le_div_iff₀ hnm1_pos).mp hhiO1
        nlinarith only [hmul, hside, hO2, hmul_n, hnm1_pos]); have hhi1_le : hi1 ≤ B.aR 1 := min_le_left _ _
      have hm1_gt : B.aL 1 < m1 := by linarith only [hm1_def, hhi1_ge, hg]
      have hm1_lt : m1 < B.aR 1 := by linarith only [hm1_def, hhi1_ge, hhi1_le, hg]
      have hhi0_ge : B.aL 0 + B.gap / (2 * ((n : ℚ) - 1)) ≤ hi0 := (by
        apply le_min (by linarith only [hw0, hd2_le]); rw [le_div_iff₀ (by positivity)]
        nlinarith only [hphi1L, hm1_gt, hnm2_pos, hmul_2n]); have hhi0_le : hi0 ≤ B.aR 0 := min_le_left _ _
      have hR2_α : g' ≤ B.aR 2 - α := by linarith only [hg'_le2n, hhalf_eq, hside, hO2, hhiO2]
      refine mkL (fun | 0 => m0 | 1 => m1 | 2 => α)
        (fun | 0 => ⟨by linarith, by linarith⟩ | 1 => ⟨hm1_gt, hm1_lt⟩ | 2 => ⟨hlo, hhi⟩)
        (fun | 0 => by linarith only [hm0_def, hhi0_le, hw0, hg'_le16, hg]
             | 1 => by linarith only [hm1_def, hhi1_le, hw1, hg'_le16, hg] | 2 => hR2_α) ?_ ?_ rfl
      · have hhi0_r : hi0 ≤ (T + ((n : ℚ) - 2) * m1) / (2 * ((n : ℚ) - 1)) := min_le_right _ _
        have hmul : hi0 * (2 * ((n : ℚ) - 1)) ≤ T + ((n : ℚ) - 2) * m1 := (le_div_iff₀ (by positivity)).mp hhi0_r
        nlinarith only [hmul, hm0_def, hphi1L, hm1_gt, hnm2_pos, hg'_le16, hg]
      · have hhi1_r : hi1 ≤ T - ((n : ℚ) - 1) * α := min_le_right _ _
        linarith only [hhi1_r, hhi1_ge, hm1_def, hg'_le16, hg]
    · have hside' : (loO + hiO) / 2 < α := lt_of_not_ge hside; set lo1 := max (B.aL 1) (T - ((n : ℚ) - 1) * α)
      set m1 := (lo1 + B.aR 1) / 2 with hm1_def
      set lo0 := max (B.aL 0) ((T + ((n : ℚ) - 2) * m1) / (2 * ((n : ℚ) - 1)))
      set m0 := (lo0 + B.aR 0) / 2 with hm0_def; have hlo1_le : lo1 ≤ B.aR 1 - B.gap / 2 := (by
        apply max_le (by linarith only [hw1, hg])
        have hmul : T - B.aR 1 ≤ loO * ((n : ℚ) - 1) := (div_le_iff₀ hnm1_pos).mp hloO1
        nlinarith only [hmul, hside', hO2, hmul_n, hnm1_pos]); have hlo1_ge : B.aL 1 ≤ lo1 := le_max_left _ _
      have hm1_gt : B.aL 1 < m1 := by linarith only [hm1_def, hlo1_le, hlo1_ge, hg]
      have hm1_lt : m1 < B.aR 1 := by linarith only [hm1_def, hlo1_le, hg]
      have hlo0_le : lo0 ≤ B.aR 0 - B.gap / (2 * ((n : ℚ) - 1)) := (by
        apply max_le (by linarith only [hw0, hd2_le]); rw [div_le_iff₀ (by positivity)]
        nlinarith only [hphi1R, hm1_lt, hnm2_pos, hmul_2n]); have hlo0_ge : B.aL 0 ≤ lo0 := le_max_left _ _
      have hα_L2 : g' ≤ α - B.aL 2 := by linarith only [hg'_le2n, hhalf_eq, hside', hO2, hloO2]
      refine mkR (fun | 0 => m0 | 1 => m1 | 2 => α)
        (fun | 0 => ⟨by linarith, by linarith⟩ | 1 => ⟨hm1_gt, hm1_lt⟩ | 2 => ⟨hlo, hhi⟩)
        (fun | 0 => by linarith only [hm0_def, hlo0_ge, hw0, hg'_le16, hg]
             | 1 => by linarith only [hm1_def, hlo1_ge, hw1, hg'_le16, hg] | 2 => hα_L2) ?_ ?_ rfl
      · have hlo0_r : (T + ((n : ℚ) - 2) * m1) / (2 * ((n : ℚ) - 1)) ≤ lo0 := le_max_right _ _
        have hmul : T + ((n : ℚ) - 2) * m1 ≤ lo0 * (2 * ((n : ℚ) - 1)) := (div_le_iff₀ (by positivity)).mp hlo0_r
        nlinarith only [hmul, hm0_def, hphi1R, hm1_lt, hnm2_pos, hg'_le16, hg]
      · have hlo1_r : T - ((n : ℚ) - 1) * α ≤ lo1 := le_max_right _ _
        linarith only [hlo1_r, hlo1_le, hm1_def, hg'_le16, hg]
/-- Exact CDF values of `ncBaselineVal n hn i` for Agent `0` (`n ≥ 4`). -/
theorem ncBaseline_cdf_0 {n : Nat} (hn : 4 ≤ n) (i : Fin n) (hi : i.val = 0) : (∀ x, 0 ≤ x → x ≤ ncR n 0 →
    (ncBaselineVal n hn i).cdf x = (1/2 - ncW2 n / 4 - ncW1 n / 2) * (x / ncR n 0)) ∧ (∀ x, x ≤ ncR n 0 →
    (ncBaselineVal n hn i).cdf x ≤ 1/2 - ncW2 n / 4 - ncW1 n / 2) ∧ (ncBaselineVal n hn i).cdf (ncR n 0) = 1/2 - ncW2 n
    / 4 - ncW1 n / 2 ∧ (ncBaselineVal n hn i).cdf (ncL n 1) = 1/2 - ncW2 n / 4 + ncW1 n / 2 ∧ (∀ x, ncR n 0 ≤ x → x ≤
    ncL n 1 → (ncBaselineVal n hn i).cdf x = ncActiveBase n 0 + ncW1 n * ((x - ncR n 0) / (ncL n 1 - ncR n 0))) ∧ (∀ x,
    ncL n 1 ≤ x → x ≤ ncR n 1 → (ncBaselineVal n hn i).cdf x = 1/2 - ncW2 n / 4 + ncW1 n / 2 + (1/2 - 3 * ncW2 n / 4 -
    ncW1 n / 2) * ((x - ncL n 1) / (ncR n 1 - ncL n 1))) ∧ (∀ x, ncR n 1 ≤ x → x ≤ ncL n 2 → (ncBaselineVal n hn i).cdf
    x = 1 - ncW2 n + ncWinFrac n 2 x) ∧ (∀ x, ncL n 2 ≤ x → (ncBaselineVal n hn i).cdf x = 1) := by
  obtain ⟨hL0, _, hLR, hRL, _, _, _⟩ := ncLR_props hn; have hR0 : 0 < ncR n 0 := (by rw [← hL0]; exact hLR 0)
  have hcs : ncCells n i = [⟨0, ncR n 0, 1/2 - ncW2 n / 4 - ncW1 n / 2⟩, ⟨ncR n 0, ncL n 1, ncW1 n⟩, ⟨ncL n 1, ncR n 1,
    1/2 - 3 * ncW2 n / 4 - ncW1 n / 2⟩, ⟨ncR n 1, ncL n 2, ncW2 n⟩, ⟨ncL n 2, 1, 0⟩] := (by
    unfold ncCells; simp only [hi, ↓reduceIte]); have hp0 := (ncCells_valid hn i).1; rw [hcs] at hp0
  have hp1 := hp0.2.2; have hp2 := hp1.2.2; have hp3 := hp2.2.2; have hp4 := hp3.2.2
  have hc_eq : ∀ z, (ncBaselineVal n hn i).cdf z = plCdfAux z (ncCells n i) := fun _ => rfl
  have hcR0 : (ncBaselineVal n hn i).cdf (ncR n 0) = 1/2 - ncW2 n / 4 - ncW1 n / 2 := by
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_refl _), plCdfAux_eq_zero_of_le hp1 (le_refl _), add_zero]
  refine ⟨?_, ?_, hcR0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_in hR0 h1 h2]; ring
  · intro x hx; rw [← hcR0]; exact plCdfAux_mono (ncCells_valid hn i).1 (ncCells_valid hn i).2.1 hx
  · rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (hRL 0).le,
      plCdfAux_cons_ge (hRL 0) hp2 (le_refl _), plCdfAux_eq_zero_of_le hp2 (le_refl _)]; ring
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 h1, plCdfAux_cons_in (hRL 0) h1 h2]; rfl
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le h1),
      plCdfAux_cons_ge (hRL 0) hp2 h1, plCdfAux_cons_in (hLR 1) h1 h2]; ring
  · intro x h1 h2
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le (le_trans (hLR 1).le h1)), plCdfAux_cons_ge (hRL 0)
      hp2 (le_trans (hLR 1).le h1), plCdfAux_cons_ge (hLR 1) hp3 h1, plCdfAux_cons_in (hRL 1) h1 h2]
    unfold ncWinFrac; simp only [Nat.reduceSub]; ring
  · intro x hx
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le (le_trans (hLR 1).le (le_trans (hRL 1).le hx))),
      plCdfAux_cons_ge (hRL 0) hp2 (le_trans (hLR 1).le (le_trans (hRL 1).le hx)), plCdfAux_cons_ge (hLR 1) hp3
      (le_trans (hRL 1).le hx), plCdfAux_cons_ge (hRL 1) hp4 hx]
    have hz : plCdfAux x [⟨ncL n 2, 1, 0⟩] = 0 := (by unfold plCdfAux; split_ifs <;> simp [plCdfAux]); rw [hz]; ring
/-- Exact CDF values of `ncBaselineVal n hn i` for Agent `1` (`n ≥ 4`). -/
theorem ncBaseline_cdf_1 {n : Nat} (hn : 4 ≤ n) (i : Fin n) (hi : i.val = 1) : (∀ x, x ≤ ncR n 0 → (ncBaselineVal n hn
    i).cdf x = 0) ∧ (∀ x, ncR n 0 ≤ x → x ≤ ncL n 1 → (ncBaselineVal n hn i).cdf x = ncW1 n * ((x - ncR n 0) / (ncL n 1
    - ncR n 0))) ∧ (∀ x, ncL n 1 ≤ x → x ≤ ncR n 1 → (ncBaselineVal n hn i).cdf x = ncW1 n + (1/2 - 3 * ncW2 n / 4 - 3
    * ncW1 n / 4) * ((x - ncL n 1) / (ncR n 1 - ncL n 1))) ∧ (∀ x, ncR n 1 ≤ x → x ≤ ncL n 2 → (ncBaselineVal n hn
    i).cdf x = 1/2 - 3 * ncW2 n / 4 + ncW1 n / 4 + ncWinFrac n 2 x) ∧ (∀ x, ncR n 2 ≤ x → x ≤ ncL n 3 → (ncBaselineVal
    n hn i).cdf x = 1 - ncW2 n + ncWinFrac n 3 x) ∧ (∀ x, ncL n 3 ≤ x → (ncBaselineVal n hn i).cdf x = 1) := by
  obtain ⟨hL0, _, hLR, hRL, _, _, _⟩ := ncLR_props hn; have hR0 : 0 < ncR n 0 := (by rw [← hL0]; exact hLR 0)
  have hcs : ncCells n i = [⟨0, ncR n 0, 0⟩, ⟨ncR n 0, ncL n 1, ncW1 n⟩, ⟨ncL n 1, ncR n 1, 1/2 - 3 * ncW2 n / 4 - 3 *
    ncW1 n / 4⟩, ⟨ncR n 1, ncL n 2, ncW2 n⟩, ⟨ncL n 2, ncR n 2, 1/2 - 5 * ncW2 n / 4 - ncW1 n / 4⟩, ⟨ncR n 2, ncL n 3,
    ncW2 n⟩, ⟨ncL n 3, 1, 0⟩] := by unfold ncCells; simp only [hi, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have hp0 := (ncCells_valid hn i).1; rw [hcs] at hp0; have hp1 := hp0.2.2; have hp2 := hp1.2.2; have hp3 := hp2.2.2
  have hp4 := hp3.2.2; have hp5 := hp4.2.2; have hp6 := hp5.2.2
  have hc_eq : ∀ z, (ncBaselineVal n hn i).cdf z = plCdfAux z (ncCells n i) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hc_eq, hcs]; unfold plCdfAux; split_ifs <;> simp
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 h1, plCdfAux_cons_in (hRL 0) h1 h2]; ring
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le h1),
      plCdfAux_cons_ge (hRL 0) hp2 h1, plCdfAux_cons_in (hLR 1) h1 h2]; ring
  · intro x h1 h2
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le (le_trans (hLR 1).le h1)), plCdfAux_cons_ge (hRL 0)
      hp2 (le_trans (hLR 1).le h1), plCdfAux_cons_ge (hLR 1) hp3 h1, plCdfAux_cons_in (hRL 1) h1 h2]
    unfold ncWinFrac; simp only [Nat.reduceSub]; ring
  · intro x h1 h2; have hge2 : ncL n 2 ≤ x := le_trans (hLR 2).le h1
    have hge1r : ncR n 1 ≤ x := le_trans (hRL 1).le hge2; have hge1 : ncL n 1 ≤ x := le_trans (hLR 1).le hge1r
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le hge1), plCdfAux_cons_ge (hRL 0) hp2 hge1,
      plCdfAux_cons_ge (hLR 1) hp3 hge1r, plCdfAux_cons_ge (hRL 1) hp4 hge2, plCdfAux_cons_ge (hLR 2) hp5 h1,
      plCdfAux_cons_in (hRL 2) h1 h2]; unfold ncWinFrac; simp only [Nat.reduceSub]; ring
  · intro x hx; have hge2r : ncR n 2 ≤ x := le_trans (hRL 2).le hx; have hge2 : ncL n 2 ≤ x := le_trans (hLR 2).le hge2r
    have hge1r : ncR n 1 ≤ x := le_trans (hRL 1).le hge2; have hge1 : ncL n 1 ≤ x := le_trans (hLR 1).le hge1r
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le hge1), plCdfAux_cons_ge (hRL 0) hp2 hge1,
      plCdfAux_cons_ge (hLR 1) hp3 hge1r, plCdfAux_cons_ge (hRL 1) hp4 hge2, plCdfAux_cons_ge (hLR 2) hp5 hge2r,
      plCdfAux_cons_ge (hRL 2) hp6 hx]
    have hz : plCdfAux x [⟨ncL n 3, 1, 0⟩] = 0 := (by unfold plCdfAux; split_ifs <;> simp [plCdfAux]); rw [hz]; ring
/-- Exact CDF values of `ncBaselineVal n hn i` for interior agents `2 ≤ i ≤ n - 3` (`n ≥ 4`). -/
theorem ncBaseline_cdf_mid {n : Nat} (hn : 4 ≤ n) (i : Fin n) (hlo : 2 ≤ i.val) (hhi : i.val ≤ n - 3) : (∀ x, x ≤ ncR n
    (i.val - 1) → (ncBaselineVal n hn i).cdf x = 0) ∧ (∀ x, ncR n (i.val - 1) ≤ x → x ≤ ncL n i.val → (ncBaselineVal n
    hn i).cdf x = ncWinFrac n i.val x) ∧ (∀ x, ncR n i.val ≤ x → x ≤ ncL n (i.val + 1) → (ncBaselineVal n hn i).cdf x =
    1/2 - ncW2 n / 2 + ncWinFrac n (i.val + 1) x) ∧ (∀ x, ncR n (i.val + 1) ≤ x → x ≤ ncL n (i.val + 2) →
    (ncBaselineVal n hn i).cdf x = 1 - ncW2 n + ncWinFrac n (i.val + 2) x) ∧ (∀ x, ncL n (i.val + 2) ≤ x →
    (ncBaselineVal n hn i).cdf x = 1) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn
  have hlt2 : ncL n (i.val + 2) < 1 := by rw [← hRn1]; exact lt_of_lt_of_le (hLR _) (hRmo _ (n - 1) (by omega))
  have hRpos : 0 < ncR n (i.val - 1) := by rw [← hL0]; exact lt_of_le_of_lt (hLmo 0 _ (Nat.zero_le _)) (hLR _)
  have hstep0 : ncR n (i.val - 1) < ncL n i.val := by rw [← show i.val - 1 + 1 = i.val by omega]; exact hRL (i.val - 1)
  have hcs : ncCells n i = [⟨0, ncR n (i.val - 1), 0⟩, ⟨ncR n (i.val - 1), ncL n i.val, ncW2 n⟩, ⟨ncL n i.val, ncR n
    i.val, 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR n i.val, ncL n (i.val + 1), ncW2 n⟩, ⟨ncL n (i.val + 1), ncR n (i.val + 1), 1/2
    - 3 * ncW2 n / 2⟩, ⟨ncR n (i.val + 1), ncL n (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val + 2), 1, 0⟩] := by
    unfold ncCells; simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val ≠ n - 2 by omega, show i.val ≠ n - 1 by omega, ↓reduceIte]
  have hp6 : PLCellsPartition (ncL n (i.val + 2)) 1 [⟨ncL n (i.val + 2), 1, 0⟩] := ⟨rfl, hlt2, rfl⟩
  have hp5 : PLCellsPartition (ncR n (i.val + 1)) 1 [⟨ncR n (i.val + 1), ncL n (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val +
    2), 1, 0⟩] := ⟨rfl, hRL _, hp6⟩
  have hp4 : PLCellsPartition (ncL n (i.val + 1)) 1 [⟨ncL n (i.val + 1), ncR n (i.val + 1), 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR
    n (i.val + 1), ncL n (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val + 2), 1, 0⟩] := ⟨rfl, hLR _, hp5⟩
  have hp3 : PLCellsPartition (ncR n i.val) 1 [⟨ncR n i.val, ncL n (i.val + 1), ncW2 n⟩, ⟨ncL n (i.val + 1), ncR n
    (i.val + 1), 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR n (i.val + 1), ncL n (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val + 2), 1, 0⟩] :=
    ⟨rfl, hRL _, hp4⟩
  have hp2 : PLCellsPartition (ncL n i.val) 1 [⟨ncL n i.val, ncR n i.val, 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR n i.val, ncL n
    (i.val + 1), ncW2 n⟩, ⟨ncL n (i.val + 1), ncR n (i.val + 1), 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR n (i.val + 1), ncL n
    (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val + 2), 1, 0⟩] := ⟨rfl, hLR _, hp3⟩
  have hp1 : PLCellsPartition (ncR n (i.val - 1)) 1 [⟨ncR n (i.val - 1), ncL n i.val, ncW2 n⟩, ⟨ncL n i.val, ncR n
    i.val, 1/2 - 3 * ncW2 n / 2⟩, ⟨ncR n i.val, ncL n (i.val + 1), ncW2 n⟩, ⟨ncL n (i.val + 1), ncR n (i.val + 1), 1/2
    - 3 * ncW2 n / 2⟩, ⟨ncR n (i.val + 1), ncL n (i.val + 2), ncW2 n⟩, ⟨ncL n (i.val + 2), 1, 0⟩] := ⟨rfl, hstep0, hp2⟩
  have hc_eq : ∀ z, (ncBaselineVal n hn i).cdf z = plCdfAux z (ncCells n i) := fun _ => rfl; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hc_eq, hcs]; unfold plCdfAux; split_ifs <;> simp
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 h1, plCdfAux_cons_in hstep0 h1 h2]; unfold ncWinFrac; ring
  · intro x h1 h2; have hgei : ncL n i.val ≤ x := le_trans (hLR _).le h1
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep0.le hgei), plCdfAux_cons_ge hstep0 hp2 hgei,
      plCdfAux_cons_ge (hLR _) hp3 h1, plCdfAux_cons_in (hRL _) h1 h2]
    unfold ncWinFrac; simp only [Nat.add_sub_cancel]; ring
  · intro x h1 h2; have hge1 : ncL n (i.val + 1) ≤ x := le_trans (hLR _).le h1
    have hger : ncR n i.val ≤ x := le_trans (hRL _).le hge1; have hgei : ncL n i.val ≤ x := le_trans (hLR _).le hger
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep0.le hgei), plCdfAux_cons_ge hstep0 hp2 hgei,
      plCdfAux_cons_ge (hLR _) hp3 hger, plCdfAux_cons_ge (hRL _) hp4 hge1, plCdfAux_cons_ge (hLR _) hp5 h1,
      plCdfAux_cons_in (hRL _) h1 h2]; unfold ncWinFrac; simp only [show i.val + 2 - 1 = i.val + 1 by omega]; ring
  · intro x hx; have hger1 : ncR n (i.val + 1) ≤ x := le_trans (hRL _).le hx
    have hge1 : ncL n (i.val + 1) ≤ x := le_trans (hLR _).le hger1
    have hger : ncR n i.val ≤ x := le_trans (hRL _).le hge1; have hgei : ncL n i.val ≤ x := le_trans (hLR _).le hger
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep0.le hgei), plCdfAux_cons_ge hstep0 hp2 hgei,
      plCdfAux_cons_ge (hLR _) hp3 hger, plCdfAux_cons_ge (hRL _) hp4 hge1, plCdfAux_cons_ge (hLR _) hp5 hger1,
      plCdfAux_cons_ge (hRL _) hp6 hx]
    have hz : plCdfAux x [⟨ncL n (i.val + 2), 1, 0⟩] = 0 := by unfold plCdfAux; split_ifs <;> simp [plCdfAux]
    rw [hz]; ring
/-- Exact CDF values of `ncBaselineVal n hn i` for Agent `n - 2` (`n ≥ 4`). -/
theorem ncBaseline_cdf_n2 {n : Nat} (hn : 4 ≤ n) (i : Fin n) (hi : i.val = n - 2) : (∀ x, x ≤ ncR n (n - 3) →
    (ncBaselineVal n hn i).cdf x = 0) ∧ (∀ x, ncR n (n - 3) ≤ x → x ≤ ncL n (n - 2) → (ncBaselineVal n hn i).cdf x =
    ncWinFrac n (n - 2) x) ∧ (∀ x, ncR n (n - 2) ≤ x → x ≤ ncL n (n - 1) → (ncBaselineVal n hn i).cdf x = 1/2 - ncW2 n
    / 4 + ncWinFrac n (n - 1) x) ∧ (ncBaselineVal n hn i).cdf (ncL n (n - 1)) = 1/2 + 3 * ncW2 n / 4 ∧ (∀ x, ncL n (n -
    1) ≤ x → x ≤ 1 → (ncBaselineVal n hn i).cdf x = 1/2 + 3 * ncW2 n / 4 + (1/2 - 3 * ncW2 n / 4) * ((x - ncL n (n -
    1)) / (1 - ncL n (n - 1)))) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, _, _⟩ := ncLR_props hn
  have hltn : ncL n (n - 1) < 1 := by rw [← hRn1]; exact hLR (n - 1)
  have hRpos : 0 < ncR n (n - 3) := by rw [← hL0]; exact lt_of_le_of_lt (hLmo 0 _ (Nat.zero_le _)) (hLR _)
  have hstep1 : ncR n (n - 3) < ncL n (n - 2) := by rw [← show n - 3 + 1 = n - 2 by omega]; exact hRL (n - 3)
  have hstep2 : ncR n (n - 2) < ncL n (n - 1) := by rw [← show n - 2 + 1 = n - 1 by omega]; exact hRL (n - 2)
  have hcs : ncCells n i = [⟨0, ncR n (n - 3), 0⟩, ⟨ncR n (n - 3), ncL n (n - 2), ncW2 n⟩, ⟨ncL n (n - 2), ncR n (n -
    2), 1/2 - 5 * ncW2 n / 4⟩, ⟨ncR n (n - 2), ncL n (n - 1), ncW2 n⟩, ⟨ncL n (n - 1), 1, 1/2 - 3 * ncW2 n / 4⟩] := by
    unfold ncCells; simp only [hi, show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = 1) by omega, ↓reduceIte]
  have hp0 := (ncCells_valid hn i).1; rw [hcs] at hp0
  have hp1 := hp0.2.2; have hp2 := hp1.2.2; have hp3 := hp2.2.2; have hp4 := hp3.2.2
  have hc_eq : ∀ z, (ncBaselineVal n hn i).cdf z = plCdfAux z (ncCells n i) := fun _ => rfl; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hc_eq, hcs]; unfold plCdfAux; split_ifs <;> simp
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 h1, plCdfAux_cons_in hstep1 h1 h2]
    unfold ncWinFrac; rw [show n - 2 - 1 = n - 3 by omega]; ring
  · intro x h1 h2; have hge : ncL n (n - 2) ≤ x := le_trans (hLR _).le h1
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep1.le hge), plCdfAux_cons_ge hstep1 hp2 hge,
      plCdfAux_cons_ge (hLR _) hp3 h1, plCdfAux_cons_in hstep2 h1 h2]
    unfold ncWinFrac; rw [show n - 1 - 1 = n - 2 by omega]; ring
  · have hge2 : ncR n (n - 2) ≤ ncL n (n - 1) := hstep2.le
    have hge1 : ncL n (n - 2) ≤ ncL n (n - 1) := le_trans (hLR _).le hge2
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep1.le hge1),
      plCdfAux_cons_ge hstep1 hp2 hge1, plCdfAux_cons_ge (hLR _) hp3 hge2,
      plCdfAux_cons_ge hstep2 hp4 (le_refl _), plCdfAux_eq_zero_of_le hp4 (le_refl _)]; ring
  · intro x h1 h2; have hge2 : ncR n (n - 2) ≤ x := le_trans hstep2.le h1
    have hge1 : ncL n (n - 2) ≤ x := le_trans (hLR _).le hge2
    rw [hc_eq, hcs, plCdfAux_cons_ge hRpos hp1 (le_trans hstep1.le hge1), plCdfAux_cons_ge hstep1 hp2 hge1,
      plCdfAux_cons_ge (hLR _) hp3 hge2, plCdfAux_cons_ge hstep2 hp4 h1, plCdfAux_cons_in hltn h1 h2]; ring
/-- Exact CDF values of `ncBaselineVal n hn i` for Agent `n - 1` (`n ≥ 4`). -/
theorem ncBaseline_cdf_n1 {n : Nat} (hn : 4 ≤ n) (i : Fin n) (hi : i.val = n - 1) : (∀ x, 0 ≤ x → x ≤ ncR n 0 →
    (ncBaselineVal n hn i).cdf x = (1/2 - ncW2 n / 4 - 3 * ncW1 n / 4) * (x / ncR n 0)) ∧ (∀ x, x ≤ ncR n 0 →
    (ncBaselineVal n hn i).cdf x ≤ 1/2 - ncW2 n / 4 - 3 * ncW1 n / 4) ∧ (ncBaselineVal n hn i).cdf (ncR n 0) = 1/2 -
    ncW2 n / 4 - 3 * ncW1 n / 4 ∧ (∀ x, ncR n 0 ≤ x → x ≤ ncL n 1 → (ncBaselineVal n hn i).cdf x = ncActiveBase n 2 +
    ncW1 n * ((x - ncR n 0) / (ncL n 1 - ncR n 0))) ∧ (∀ x, ncL n 1 ≤ x → x ≤ ncR n (n - 2) → (ncBaselineVal n hn
    i).cdf x = 1/2 - ncW2 n / 4 + ncW1 n / 4) ∧ (∀ x, ncR n (n - 2) ≤ x → x ≤ ncL n (n - 1) → (ncBaselineVal n hn
    i).cdf x = 1/2 - ncW2 n / 4 + ncW1 n / 4 + ncWinFrac n (n - 1) x) ∧ (ncBaselineVal n hn i).cdf (ncL n (n - 1)) =
    1/2 + 3 * ncW2 n / 4 + ncW1 n / 4 ∧ (∀ x, ncL n (n - 1) ≤ x → x ≤ 1 → (ncBaselineVal n hn i).cdf x = 1/2 + 3 * ncW2
    n / 4 + ncW1 n / 4 + (1/2 - 3 * ncW2 n / 4 - ncW1 n / 4) * ((x - ncL n (n - 1)) / (1 - ncL n (n - 1)))) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, _, _⟩ := ncLR_props hn
  have hltn : ncL n (n - 1) < 1 := by rw [← hRn1]; exact hLR (n - 1)
  have hR0 : 0 < ncR n 0 := by rw [← hL0]; exact hLR 0
  have hmid : ncL n 1 < ncR n (n - 2) := lt_of_le_of_lt (hLmo 1 (n - 2) (by omega)) (hLR (n - 2))
  have hstep2 : ncR n (n - 2) < ncL n (n - 1) := by rw [← show n - 2 + 1 = n - 1 by omega]; exact hRL (n - 2)
  have hcs : ncCells n i = [⟨0, ncR n 0, 1/2 - ncW2 n / 4 - 3 * ncW1 n / 4⟩, ⟨ncR n 0, ncL n 1, ncW1 n⟩, ⟨ncL n 1, ncR
    n (n - 2), 0⟩, ⟨ncR n (n - 2), ncL n (n - 1), ncW2 n⟩, ⟨ncL n (n - 1), 1, 1/2 - 3 * ncW2 n / 4 - ncW1 n / 4⟩] := by
    unfold ncCells; simp only [hi, show ¬ (n - 1 = 0) by omega, show ¬ (n - 1 = 1) by omega,
      show ¬ (n - 1 = n - 2) by omega, ↓reduceIte]
  have hp0 := (ncCells_valid hn i).1; rw [hcs] at hp0
  have hp1 := hp0.2.2; have hp2 := hp1.2.2; have hp3 := hp2.2.2; have hp4 := hp3.2.2
  have hc_eq : ∀ z, (ncBaselineVal n hn i).cdf z = plCdfAux z (ncCells n i) := fun _ => rfl
  have hcR0 : (ncBaselineVal n hn i).cdf (ncR n 0) = 1/2 - ncW2 n / 4 - 3 * ncW1 n / 4 := by
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_refl _), plCdfAux_eq_zero_of_le hp1 (le_refl _), add_zero]
  refine ⟨?_, ?_, hcR0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_in hR0 h1 h2]; ring
  · intro x hx; rw [← hcR0]; exact plCdfAux_mono (ncCells_valid hn i).1 (ncCells_valid hn i).2.1 hx
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 h1, plCdfAux_cons_in (hRL 0) h1 h2]; rfl
  · intro x h1 h2; rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le h1),
      plCdfAux_cons_ge (hRL 0) hp2 h1, plCdfAux_cons_in hmid h1 h2]; ring
  · intro x h1 h2; have hge1 : ncL n 1 ≤ x := le_trans hmid.le h1
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le hge1), plCdfAux_cons_ge (hRL 0) hp2 hge1,
      plCdfAux_cons_ge hmid hp3 h1, plCdfAux_cons_in hstep2 h1 h2]
    unfold ncWinFrac; rw [show n - 1 - 1 = n - 2 by omega]; ring
  · have hge2 : ncR n (n - 2) ≤ ncL n (n - 1) := hstep2.le; have hge1 : ncL n 1 ≤ ncL n (n - 1) := le_trans hmid.le hge2
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le hge1), plCdfAux_cons_ge (hRL 0) hp2 hge1,
      plCdfAux_cons_ge hmid hp3 hge2, plCdfAux_cons_ge hstep2 hp4 (le_refl _), plCdfAux_eq_zero_of_le hp4 (le_refl _)]
    ring
  · intro x h1 h2; have hge2 : ncR n (n - 2) ≤ x := le_trans hstep2.le h1
    have hge1 : ncL n 1 ≤ x := le_trans hmid.le hge2
    rw [hc_eq, hcs, plCdfAux_cons_ge hR0 hp1 (le_trans (hRL 0).le hge1), plCdfAux_cons_ge (hRL 0) hp2 hge1,
      plCdfAux_cons_ge hmid hp3 hge2, plCdfAux_cons_ge hstep2 hp4 h1, plCdfAux_cons_in hltn h1 h2]; ring
attribute [irreducible] ncBaselineVal ncL ncR ncW1
/-- Endpoint values of `ncWinFrac` and `[0, 1]` bounds on `ncL` / `ncR`. -/
theorem ncWinFrac_at_R (n m : Nat) : ncWinFrac n m (ncR n (m - 1)) = 0 := by
  unfold ncWinFrac; rw [sub_self, zero_div, mul_zero]
/-- Right-endpoint value of `ncWinFrac`. -/
theorem ncWinFrac_at_L {n m : Nat} (hn : 4 ≤ n) (hm1 : 1 ≤ m := by omega) : ncWinFrac n m (ncL n m) = ncW2 n := by
  have hlt : ncR n (m - 1) < ncL n m := by rw [← show m - 1 + 1 = m by omega]; exact (ncLR_props hn).2.2.2.1 (m - 1)
  unfold ncWinFrac; rw [div_self (sub_pos.mpr hlt).ne', mul_one]
private theorem ncL_nn {n : ℕ} (hn : 4 ≤ n) (k : ℕ) : 0 ≤ ncL n k := by
  obtain ⟨h0, _, _, _, hmo, _, _⟩ := ncLR_props hn; rw [← h0]; exact hmo 0 k (Nat.zero_le _)
private theorem ncR_nn {n : ℕ} (hn : 4 ≤ n) (k : ℕ) : 0 ≤ ncR n k :=
  le_trans (ncL_nn hn k) ((ncLR_props hn).2.2.1 k).le
/-- Bounds and endpoint values for the uniform window interpolation `ncWinFrac n m x`. -/
theorem ncWinFrac_bounds {n m : Nat} (hn : 4 ≤ n) {x : ℚ} (h1 : ncR n (m - 1) ≤ x) (h2 : x ≤ ncL n m) : 0 ≤ ncWinFrac n
    m x ∧ ncWinFrac n m x ≤ ncW2 n ∧ (ncR n (m - 1) < x → 0 < ncWinFrac n m x) ∧ (x < ncL n m → ncWinFrac n m x < ncW2
    n) ∧ ncWinFrac n m (ncR n (m - 1)) = 0 ∧ ncWinFrac n m (ncL n m) = ncW2 n := by
  obtain ⟨hL0, _, hLR, hRL, _, _, _⟩ := ncLR_props hn; obtain ⟨_, hw2, _, _, _⟩ := ncW_bounds hn; have hm1 : 1 ≤ m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; have := hLR 0; rw [hL0] at h2 this; dsimp at h1; linarith
  have hlt : ncR n (m - 1) < ncL n m := by rw [← show m - 1 + 1 = m by omega]; exact hRL (m - 1)
  have hd : 0 < ncL n m - ncR n (m - 1) := sub_pos.mpr hlt; unfold ncWinFrac
  refine ⟨mul_nonneg hw2.le (div_nonneg (sub_nonneg.mpr h1) hd.le), ?_, ?_, ?_, ?_, ?_⟩
  · have hle : (x - ncR n (m - 1)) / (ncL n m - ncR n (m - 1)) ≤ 1 := (div_le_one hd).mpr (by linarith); nlinarith
  · intro hlt1; exact mul_pos hw2 (div_pos (sub_pos.mpr hlt1) hd)
  · intro hlt2; have hlt1 : (x - ncR n (m - 1)) / (ncL n m - ncR n (m - 1)) < 1 := (div_lt_one hd).mpr (by linarith)
    nlinarith
  (· rw [sub_self, zero_div, mul_zero]); (· rw [div_self hd.ne', mul_one])
/-- Outside `(ncR n 0, ncL n 1)`, both `n`-cycle forms stay separated from `0` by at least `n * ncW1 n / 2`. -/
theorem ncRigid_forms_outside {n : Nat} (hn : 4 ≤ n) {v : Fin n → CakeVal} (hrig : IsNCycleRigid n hn v) : (∀ z : ℚ, 0
    ≤ z → z ≤ ncR n 0 → ncPsi1 n hn v z ≤ -((n : ℚ) * ncW1 n / 2) ∧ ncPsi2 n hn v z ≤ -((n : ℚ) * ncW1 n / 2)) ∧ (∀ z :
    ℚ, ncL n 1 ≤ z → z ≤ 1 → (n : ℚ) * ncW1 n / 2 ≤ ncPsi1 n hn v z ∧ (n : ℚ) * ncW1 n / 2 ≤ ncPsi2 n hn v z) := by
  obtain ⟨hL0, _, hLR, hRL, hLmo, _, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, hnw1, hw2_le, hw1_le⟩ := ncW_bounds hn
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have h0 := ncBaseline_cdf_0 hn (ncActiveIdx hn 0) rfl
  have h1 := ncBaseline_cdf_1 hn (ncActiveIdx hn 1) rfl; have h2 := ncBaseline_cdf_n1 hn (ncActiveIdx hn 2) rfl
  constructor
  · intro z _ hz; have e0 : (v (ncActiveIdx hn 0)).cdf z ≤ 1/2 - ncW2 n / 4 - ncW1 n / 2 := by
      rw [hrig.1 _ z (Or.inl hz)]; exact h0.2.1 z hz
    have e1 : (v (ncActiveIdx hn 1)).cdf z = 0 := by rw [hrig.1 _ z (Or.inl hz)]; exact h1.1 z hz
    have e2 : (v (ncActiveIdx hn 2)).cdf z ≤ 1/2 - ncW2 n / 4 - 3 * ncW1 n / 4 := (by
      rw [hrig.1 _ z (Or.inl hz)]; exact h2.2.1 z hz); unfold ncPsi1 ncPsi2 ncActiveBase; constructor <;> nlinarith
  · intro z hz1 hz2; have hL1_nn : 0 ≤ ncL n 1 := (by rw [← hL0]; exact hLmo 0 1 (by omega))
    have hpsi2 : (n : ℚ) * ncW1 n / 2 ≤ ncPsi2 n hn v z := by
      have hm1 := (v (ncActiveIdx hn 1)).mono _ _ hL1_nn hz1 hz2
      have hm2 := (v (ncActiveIdx hn 2)).mono _ _ hL1_nn hz1 hz2
      have hv1L : (v (ncActiveIdx hn 1)).cdf (ncL n 1) = ncW1 n := by
        rw [hrig.1 _ _ (Or.inr (le_refl _)), h1.2.1 (ncL n 1) (hRL 0).le (le_refl _),
          div_self (sub_pos.mpr (hRL 0)).ne', mul_one]
      have hv2L : (v (ncActiveIdx hn 2)).cdf (ncL n 1) = ncActiveBase n 2 + ncW1 n := by
        rw [hrig.1 _ _ (Or.inr (le_refl _)), h2.2.2.2.2.1 (ncL n 1) (le_refl _)
          (lt_of_le_of_lt (hLmo 1 (n - 2) (by omega)) (hLR (n - 2))).le]; unfold ncActiveBase; ring
      unfold ncPsi2; nlinarith
    refine ⟨?_, hpsi2⟩; unfold ncPsi1 ncActiveBase; rw [hrig.1 _ z (Or.inr hz1), hrig.1 _ z (Or.inr hz1)]
    by_cases hR1 : z ≤ ncR n 1
    · rw [h0.2.2.2.2.2.1 z hz1 hR1, h1.2.2.1 z hz1 hR1]
      have ht0 : 0 ≤ (z - ncL n 1) / (ncR n 1 - ncL n 1) := div_nonneg (sub_nonneg.mpr hz1) (sub_pos.mpr (hLR 1)).le
      generalize (z - ncL n 1) / (ncR n 1 - ncL n 1) = t at ht0 ⊢
      have hcoef : 0 ≤ (n : ℚ) * (1/2 - 3 * ncW2 n / 4) - ((n : ℚ) + 2) * ncW1 n / 4 := (by nlinarith); nlinarith
    · have hR1' : ncR n 1 ≤ z := le_of_lt (lt_of_not_ge hR1); by_cases hL2 : z ≤ ncL n 2
      · rw [h0.2.2.2.2.2.2.1 z hR1' hL2, h1.2.2.2.1 z hR1' hL2]
        have hb0 : 0 ≤ ncWinFrac n 2 z := (ncWinFrac_bounds hn hR1' hL2).1; nlinarith
      · have hL2' : ncL n 2 ≤ z := le_of_lt (lt_of_not_ge hL2); rw [h0.2.2.2.2.2.2.2 z hL2']
        have hv1_le : (ncBaselineVal n hn (ncActiveIdx hn 1)).cdf z ≤ 1 := (by
          rw [← (ncBaselineVal n hn (ncActiveIdx hn 1)).cdf_one]
          exact (ncBaselineVal n hn _).mono z 1 (le_trans hL1_nn hz1) hz2 (le_refl 1)); nlinarith
private theorem ncRigid_mid_cdf {n : ℕ} (hn : 4 ≤ n) {v : Fin n → CakeVal}
    (hrig : IsNCycleRigid n hn v) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 2) :
    let i : Fin n := ⟨k, by omega⟩
    (∀ x, x ≤ ncR n (k - 1) → (v i).cdf x = 0) ∧
    (∀ x, ncR n (k - 1) ≤ x → x ≤ ncL n k → (v i).cdf x = ncWinFrac n k x) ∧
    (v i).cdf (ncL n k) = ncW2 n ∧
    (v i).cdf (ncR n k) = (if k = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) ∧
    (∀ x, ncR n k ≤ x → x ≤ ncL n (k + 1) →
      (v i).cdf x = (if k = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) +
        ncWinFrac n (k + 1) x) ∧
    (v i).cdf (ncL n (k + 1)) = (if k = n - 2 then 1/2 + 3 * ncW2 n / 4 else 1/2 + ncW2 n / 2) ∧
    (k ≤ n - 3 → (v i).cdf (ncR n (k + 1)) = 1 - ncW2 n ∧
      (∀ x, ncR n (k + 1) ≤ x → x ≤ ncL n (k + 2) → (v i).cdf x = 1 - ncW2 n + ncWinFrac n (k + 2) x) ∧
      (∀ x, ncL n (k + 2) ≤ x → (v i).cdf x = 1)) := by
  obtain ⟨_, _, _, hRL, _, _, _⟩ := ncLR_props hn; let i : Fin n := ⟨k, by omega⟩
  have hvm : ∀ z, (v i).cdf z = (ncBaselineVal n hn i).cdf z := hrig.2 i hk1 hk2
  have hRLk1 : ncR n (k - 1) ≤ ncL n k := by rw [← show k - 1 + 1 = k by omega]; exact (hRL (k - 1)).le
  have hRLk : ncR n k ≤ ncL n (k + 1) := (hRL k).le
  have hwf0 : ncWinFrac n (k + 1) (ncR n k) = 0 := by simpa [Nat.add_sub_cancel] using ncWinFrac_at_R n (k + 1)
  have hwf1 : ncWinFrac n (k + 1) (ncL n (k + 1)) = ncW2 n := ncWinFrac_at_L hn
  have hwfL : ncWinFrac n k (ncL n k) = ncW2 n := ncWinFrac_at_L hn; by_cases hkn : k = n - 2
  · subst hkn; have hb := ncBaseline_cdf_n2 hn i rfl
    simp only [↓reduceIte, show n - 2 - 1 = n - 3 by omega, show n - 2 + 1 = n - 1 by omega] at hRLk1 hRLk hwf0 ⊢
    refine ⟨fun x hx => by rw [hvm]; exact hb.1 x hx,
      fun x h1 h2 => by rw [hvm]; exact hb.2.1 x h1 h2,
      by rw [hvm, hb.2.1 _ hRLk1 (le_refl _)]; exact hwfL,
      by rw [hvm, hb.2.2.1 _ (le_refl _) hRLk, hwf0, add_zero],
      fun x h1 h2 => by rw [hvm]; exact hb.2.2.1 x h1 h2,
      by rw [hvm]; exact hb.2.2.2.1,
      fun hle => by omega⟩
  · have hb := ncBaseline_cdf_mid hn i hk1 (by dsimp [i]; omega); simp only [hkn, ↓reduceIte]
    have hwf0' : ncWinFrac n (k + 2) (ncR n (k + 1)) = 0 := by
      simpa [show k + 2 - 1 = k + 1 by omega] using ncWinFrac_at_R n (k + 2)
    refine ⟨fun x hx => by rw [hvm]; exact hb.1 x hx,
      fun x h1 h2 => by rw [hvm]; exact hb.2.1 x h1 h2,
      by rw [hvm, hb.2.1 _ hRLk1 (le_refl _)]; exact hwfL,
      by have hik : i.val = k := rfl; rw [hvm, hb.2.2.1 _ (le_refl _) hRLk, hik, hwf0, add_zero],
      fun x h1 h2 => by rw [hvm]; exact hb.2.2.1 x h1 h2,
      by rw [hvm, hb.2.2.1 _ hRLk (le_refl _), hwf1]; ring,
      fun _ => ⟨by rw [hvm, hb.2.2.2.1 _ (le_refl _) (hRL (k + 1)).le]
                   have : ncWinFrac n (k + 2) (ncR n (k + 1)) = 0 := (by
                     simpa [show k + 2 - 1 = k + 1 by omega] using hwf0'); linarith,
        fun x h1 h2 => by rw [hvm]; exact hb.2.2.2.1 x h1 h2,
        fun x hx => by rw [hvm]; exact hb.2.2.2.2 x hx⟩⟩
private structure NCSetup (n : ℕ) (hn : 4 ≤ n) where
  v : Fin n → CakeVal
  c' : ℕ → ℚ
  τ : Fin n → Fin n
  hrig : IsNCycleRigid n hn v
  hτ_bij : Function.Bijective τ
  hc0 : c' 0 = 0
  hcn : c' n = 1
  hc_step : ∀ k : ℕ, k < n → c' k ≤ c' (k + 1)
  hef : ∀ i k : Fin n, (v i).cdf (c' (k.val + 1)) - (v i).cdf (c' k.val) ≤
    (v i).cdf (c' ((τ i).val + 1)) - (v i).cdf (c' (τ i).val)
private def NCSetup.U {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (i k : Fin n) : ℚ :=
  (S.v i).cdf (S.c' (k.val + 1)) - (S.v i).cdf (S.c' k.val)
private theorem NCSetup.c_mono {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) : S.c' a ≤ S.c' b := by
  have : ∀ d, a + d ≤ n → S.c' a ≤ S.c' (a + d) := by
    intro d; induction d with
    | zero => intro _; exact le_refl _
    | succ d ih => intro hd; exact le_trans (ih (by omega)) (S.hc_step (a + d) (by omega))
  simpa [Nat.add_sub_cancel' hab] using this (b - a) (by omega)
private theorem NCSetup.c_bounds {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {k : ℕ} (hk : k ≤ n) :
    0 ≤ S.c' k ∧ S.c' k ≤ 1 :=
  ⟨by rw [← S.hc0]; exact S.c_mono (Nat.zero_le _) hk,
   by rw [← S.hcn]; exact S.c_mono hk (le_refl n)⟩
private theorem NCSetup.lt_of_c_lt {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {a b : ℕ}
    (ha : a ≤ n) (_hb : b ≤ n) (hlt : S.c' a < S.c' b) : a < b := by
  by_contra hge; exact not_le.mpr hlt (S.c_mono (by omega) ha)
private theorem NCSetup.cdf_01 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (i : Fin n)
    {k : ℕ} (hk : k ≤ n) : 0 ≤ (S.v i).cdf (S.c' k) ∧ (S.v i).cdf (S.c' k) ≤ 1 :=
  let ⟨h0, h1⟩ := S.c_bounds hk
  ⟨by rw [← (S.v i).cdf_zero]; exact (S.v i).mono 0 _ (le_refl 0) h0 h1,
   by rw [← (S.v i).cdf_one]; exact (S.v i).mono _ 1 h0 h1 (le_refl 1)⟩
private theorem NCSetup.U_sum {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (i : Fin n) : (∑ k : Fin n, S.U i k) = 1 := by
  have htele : ∀ m, m ≤ n → (∑ k : Fin m, ((S.v i).cdf (S.c' (k.val + 1)) - (S.v i).cdf (S.c' k.val))) = (S.v i).cdf
    (S.c' m) - (S.v i).cdf (S.c' 0) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]; ring
  have h1 := htele n (le_refl n); rw [S.hcn, S.hc0, (S.v i).cdf_one, (S.v i).cdf_zero, sub_zero] at h1; exact h1
private theorem NCSetup.U_nn {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (i k : Fin n) : 0 ≤ S.U i k := by
  have hb1 := S.c_bounds (by omega : k.val ≤ n); have hb2 := S.c_bounds (by omega : k.val + 1 ≤ n)
  unfold NCSetup.U; linarith [(S.v i).mono _ _ hb1.1 (S.hc_step k.val k.isLt) hb2.2]
private theorem NCSetup.prop {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (i : Fin n) : 10 * ncW2 n ≤ S.U i (S.τ i) := by
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have h10 : (1 : ℚ) / (n : ℚ) = 10 * ncW2 n := (by
    unfold ncW2; have hn0 : (n : ℚ) ≠ 0 := by linarith
    field_simp [hn0]); have hle : (1 : ℚ) ≤ (n : ℚ) * S.U i (S.τ i) := by
    rw [← S.U_sum i]
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => S.U i k) (S.U i (S.τ i)) (fun k _ => S.hef i k)
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  rw [← h10, div_le_iff₀ (by linarith : (0 : ℚ) < (n : ℚ))]; linarith
private theorem NCSetup.no_small {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (k : Fin n)
    (hk : ∀ i : Fin n, S.U i k < 10 * ncW2 n) : False := by
  obtain ⟨i, hi⟩ := S.hτ_bij.2 k; linarith [S.prop i, hi ▸ hk i]
private theorem NCSetup.eq_of_gt_half {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn)
    {i k : Fin n} (hgt : 1/2 < S.U i k) : S.τ i = k := by
  by_contra hne; have h2 : S.U i k + S.U i (S.τ i) ≤ 1 := by
    rw [← S.U_sum i]; have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, S.τ i} : Finset _))
      (fun j _ _ => S.U_nn i j); rwa [Finset.sum_pair (Ne.symm hne)] at hle
  unfold NCSetup.U at hgt h2; linarith [S.hef i k]
private theorem NCSetup.support {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) : S.c' (S.τ ⟨0, by omega⟩).val < ncR n 1 ∧
    ncL n 1 < S.c' ((S.τ ⟨1, by omega⟩).val + 1) ∧ S.c' (S.τ ⟨1, by omega⟩).val < ncR n 2 ∧ (∀ (k : ℕ), 2 ≤ k → (hk :
    k ≤ n - 2) → ncL n k < S.c' ((S.τ ⟨k, by omega⟩).val + 1)) ∧ (∀ (k : ℕ), 2 ≤ k → (hk : k ≤ n - 3) → S.c' (S.τ ⟨k,
    by omega⟩).val < ncR n (k + 1)) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, _, hw1_le⟩ := ncW_bounds hn
  have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl; have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hge; push Not at hge; have hR1 : (S.v ⟨0, by omega⟩).cdf (ncR n 1) = 1 - ncW2 n := by
      rw [S.hrig.1 _ _ (Or.inr (hLR 1).le), h0b.2.2.2.2.2.2.1 _ (le_refl _) (hRL 1).le, ncWinFrac_at_R _ _, add_zero]
    have hlo := (S.v ⟨0, by omega⟩).mono _ _ (ncR_nn hn 1) hge (S.c_bounds (by omega)).2
    have hhi := (S.cdf_01 ⟨0, by omega⟩ (S.τ ⟨0, by omega⟩).isLt).2
    have hp := S.prop ⟨0, by omega⟩; unfold NCSetup.U at hp; linarith
  · by_contra hle; push Not at hle; have hL1 : (S.v ⟨1, by omega⟩).cdf (ncL n 1) = ncW1 n := by
      rw [S.hrig.1 _ _ (Or.inr (le_refl _)), h1b.2.1 _ (hRL 0).le (le_refl _),
        div_self (sub_pos.mpr (hRL 0)).ne', mul_one]
    have hhi := (S.v ⟨1, by omega⟩).mono _ _ (S.c_bounds (by omega)).1 hle
      (by rw [← hRn1]; exact le_trans (hLR 1).le (hRmo 1 (n - 1) (by omega)))
    have hlo := (S.cdf_01 ⟨1, by omega⟩ (S.τ ⟨1, by omega⟩).isLt.le).1
    have hp := S.prop ⟨1, by omega⟩; unfold NCSetup.U at hp; linarith
  · by_contra hge; push Not at hge; have hR2 : (S.v ⟨1, by omega⟩).cdf (ncR n 2) = 1 - ncW2 n := by
      rw [S.hrig.1 _ _ (Or.inr (le_trans (hLmo 1 2 (by omega)) (hLR 2).le)), h1b.2.2.2.2.1 _ (le_refl _) (hRL 2).le,
        ncWinFrac_at_R _ _, add_zero]
    have hlo := (S.v ⟨1, by omega⟩).mono _ _ (ncR_nn hn 2) hge (S.c_bounds (by omega)).2
    have hhi := (S.cdf_01 ⟨1, by omega⟩ (S.τ ⟨1, by omega⟩).isLt).2
    have hp := S.prop ⟨1, by omega⟩; unfold NCSetup.U at hp; linarith
  · intro k hk1 hk2; by_contra hle; push Not at hle; have hLk := (ncRigid_mid_cdf hn S.hrig k hk1 hk2).2.2.1
    have hhi := (S.v ⟨k, by omega⟩).mono _ _ (S.c_bounds (by omega)).1 hle
      (by rw [← hRn1]; exact le_trans (hLR k).le (hRmo k (n - 1) (by omega)))
    have hlo := (S.cdf_01 ⟨k, by omega⟩ (S.τ ⟨k, by omega⟩).isLt.le).1
    have hp := S.prop ⟨k, by omega⟩; unfold NCSetup.U at hp; linarith
  · intro k hk1 hk2; by_contra hge; push Not at hge
    have hRk1 := ((ncRigid_mid_cdf hn S.hrig k hk1 (by omega)).2.2.2.2.2.2 hk2).1
    have hlo := (S.v ⟨k, by omega⟩).mono _ _ (ncR_nn hn _) hge (S.c_bounds (by omega)).2
    have hhi := (S.cdf_01 ⟨k, by omega⟩ (S.τ ⟨k, by omega⟩).isLt).2
    have hp := S.prop ⟨k, by omega⟩; unfold NCSetup.U at hp; linarith
private theorem NCSetup.no_in_win {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (hm1 : 2 ≤ m) (hm2 : m ≤ n - 1)
    (k : Fin n) (h1 : ncR n (m - 1) ≤ S.c' k.val) (h2 : S.c' (k.val + 1) ≤ ncL n m) : False := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, _, hw1_le⟩ := ncW_bounds hn
  have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl; have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl
  have hL1_le : ncL n 1 ≤ ncR n (m - 1) := le_trans (hLmo 1 (m - 1) (by omega)) (hLR (m - 1)).le
  have hRLm : ncR n (m - 1) ≤ ncL n m := by rw [← show m - 1 + 1 = m by omega]; exact (hRL (m - 1)).le
  have hL0_le : 0 ≤ ncR n (m - 1) := by rw [← hL0]; exact le_trans (hLmo 0 (m - 1) (Nat.zero_le _)) (hLR (m - 1)).le
  have hRn1_le : ncL n m ≤ 1 := by rw [← hRn1]; exact le_trans (hLR m).le (hRmo m (n - 1) (by omega))
  refine S.no_small k (fun i => ?_); have hdiff : (S.v i).cdf (ncL n m) - (S.v i).cdf (ncR n (m - 1)) ≤ ncW2 n := by
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
      rw [S.hrig.1 _ _ (Or.inr hL1_le), S.hrig.1 _ _ (Or.inr (le_trans hL1_le hRLm))]; by_cases hm_eq : m = 2
      · subst hm_eq
        rw [h0b.2.2.2.2.2.2.1 _ (le_refl _) (hRL 1).le, h0b.2.2.2.2.2.2.2 _ (le_refl _), ncWinFrac_at_R _ _]; linarith
      · have hge2 : ncL n 2 ≤ ncR n (m - 1) := le_trans (hLmo 2 (m - 1) (by omega)) (hLR _).le
        rw [h0b.2.2.2.2.2.2.2 _ hge2, h0b.2.2.2.2.2.2.2 _ (le_trans hge2 hRLm)]; linarith
    · by_cases hi1 : i.val = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]
        rw [S.hrig.1 _ _ (Or.inr hL1_le), S.hrig.1 _ _ (Or.inr (le_trans hL1_le hRLm))]; by_cases hm_eq : m = 2
        · subst hm_eq
          rw [h1b.2.2.2.1 _ (le_refl _) (hRL 1).le, h1b.2.2.2.1 _ (hRL 1).le (le_refl _), ncWinFrac_at_R _ _,
            ncWinFrac_at_L hn]; linarith
        · by_cases hm3 : m = 3
          · subst hm3
            rw [h1b.2.2.2.2.1 _ (le_refl _) (hRL 2).le, h1b.2.2.2.2.2 _ (le_refl _), ncWinFrac_at_R _ _]; linarith
          · have hge3 : ncL n 3 ≤ ncR n (m - 1) := le_trans (hLmo 3 (m - 1) (by omega)) (hLR _).le
            rw [h1b.2.2.2.2.2 _ hge3, h1b.2.2.2.2.2 _ (le_trans hge3 hRLm)]; linarith
      · by_cases hin1 : i.val = n - 1
        · have : i = ⟨n - 1, by omega⟩ := Fin.ext hin1; rw [this]
          rw [S.hrig.1 _ _ (Or.inr hL1_le), S.hrig.1 _ _ (Or.inr (le_trans hL1_le hRLm))]; by_cases hmn : m = n - 1
          · subst hmn
            rw [hn1b.2.2.2.2.1 _ hL1_le (by rw [show n - 1 - 1 = n - 2 by omega]), hn1b.2.2.2.2.2.2.1]; linarith
          · have hleR : ncL n m ≤ ncR n (n - 2) := le_trans (hLmo m (n - 2) (by omega)) (hLR _).le
            rw [hn1b.2.2.2.2.1 _ hL1_le (le_trans hRLm hleR), hn1b.2.2.2.2.1 _ (le_trans hL1_le hRLm) hleR]; linarith
        · have hm_i := ncRigid_mid_cdf hn S.hrig i.val (by omega) (by omega)
          have hieq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl; rw [hieq] at hm_i; by_cases hlt : m < i.val
          · rw [hm_i.1 _ (hRmo (m - 1) (i.val - 1) (by omega)),
              hm_i.1 _ (le_trans (hLmo m (i.val - 1) (by omega)) (hLR _).le)]; linarith
          · by_cases heq1 : m = i.val
            · subst heq1; rw [hm_i.1 _ (le_refl _), hm_i.2.2.1]; linarith
            · by_cases heq2 : m = i.val + 1
              · subst heq2; rw [show i.val + 1 - 1 = i.val by omega, hm_i.2.2.2.1, hm_i.2.2.2.2.2.1]
                split_ifs <;> linarith
              · have hi_le : i.val ≤ n - 3 := (by omega); obtain ⟨hR1, _, h1g⟩ := hm_i.2.2.2.2.2.2 hi_le
                by_cases heq3 : m = i.val + 2
                · subst heq3; rw [show i.val + 2 - 1 = i.val + 1 by omega, hR1, h1g _ (le_refl _)]; linarith
                · have hge2 : ncL n (i.val + 2) ≤ ncR n (m - 1) :=
                    le_trans (hLmo (i.val + 2) (m - 1) (by omega)) (hLR _).le
                  rw [h1g _ hge2, h1g _ (le_trans hge2 hRLm)]; linarith
  have hle1 := (S.v i).mono _ _ hL0_le h1 (S.c_bounds (by omega)).2
  have hle2 := (S.v i).mono _ _ (S.c_bounds (by omega)).1 h2 hRn1_le; unfold NCSetup.U; linarith
private theorem NCSetup.step2 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 → ncL n (m - 1) < S.c' m := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, hnw1, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨hr0_ub, hr1_lb, hr1_ub, hrmid_lb, hrmid_ub⟩ := S.support
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl; let an1 : Fin n := ⟨n - 1, by omega⟩
  have hvn1_Rn2 : (S.v an1).cdf (ncR n (n - 2)) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
    have hge1 : ncL n 1 ≤ ncR n (n - 2) := le_trans (hLmo 1 (n - 2) (by omega)) (hLR _).le
    rw [S.hrig.1 _ _ (Or.inr hge1), hn1b.2.2.2.2.1 _ hge1 (le_refl _)]
  intro m hm1 hmn; by_contra hle; push Not at hle; by_cases hm_eq : m = 1
  · subst hm_eq; rw [hL0] at hle; have hc1_0 : S.c' 1 = 0 := le_antisymm hle (S.c_bounds (by omega)).1
    exact S.no_small ⟨0, by omega⟩ (fun i => by unfold NCSetup.U; rw [hc1_0, S.hc0, sub_self]; linarith)
  · have hmap : ∀ i : Fin n, m - 1 ≤ i.val → i.val ≤ n - 2 → m ≤ (S.τ i).val := by
      intro i hi1 hi2; have hlt : ncL n i.val < S.c' ((S.τ i).val + 1) := by
        by_cases h1 : i.val = 1
        (· have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [h1, this]; exact hr1_lb); (· exact hrmid_lb i.val (by omega) hi2)
      have := S.lt_of_c_lt (by omega) (by omega) (lt_of_le_of_lt (le_trans hle (hLmo (m - 1) i.val (by omega))) hlt)
      omega
    let Aset : Finset (Fin n) := Finset.univ.filter (fun i => m - 1 ≤ i.val ∧ i.val ≤ n - 2)
    let Bset : Finset (Fin n) := Finset.univ.filter (fun j => m ≤ j.val); have himg : Aset.image S.τ = Bset := (by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (le_of_eq ?_)
      · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap i h1 h2⟩
      · rw [Finset.card_image_of_injective Aset S.hτ_bij.1]
        symm; refine Finset.card_bij
          (fun i hi => ⟨i.val + 1, by have := (Finset.mem_filter.mp hi).2.2; omega⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩; dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
            Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)); have hτn1_lt : (S.τ an1).val < m := by
      by_contra hge; push Not at hge
      have hmem : S.τ an1 ∈ Aset.image S.τ := by rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := (Finset.mem_filter.mp hi).2.2; rw [S.hτ_bij.1 heq] at this; dsimp [an1] at this; omega
    have hvn1_lb : 1/2 + ncW2 n / 4 - ncW1 n / 4 ≤ (S.v an1).cdf (S.c' (n - 1)) := by
      have hhi := (S.v an1).mono _ _ (S.c_bounds (by omega)).1 (le_trans (S.c_mono (by omega : (S.τ an1).val + 1 ≤ m)
        (by omega)) (le_trans hle (le_trans (hLmo (m - 1) (n - 2) (by omega)) (hLR _).le))) (by
          rw [← hRn1]; exact hRmo _ _ (by omega))
      have hlo := (S.cdf_01 an1 (by omega : (S.τ an1).val ≤ n)).1; have hef := S.hef an1 an1
      dsimp [an1] at hef; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v an1).cdf_one] at hef; linarith
    have hdown : ∀ d : ℕ, m + d ≤ n - 1 →
        let k := n - 1 - d
        (∀ (j : ℕ), k < j → (hj : j ≤ n - 1) → (S.τ ⟨j - 1, by omega⟩).val = j) ∧
        (ncL n k ≤ S.c' k ∨ (ncR n (k - 1) < S.c' k ∧ S.c' k < ncL n k ∧
            ncW2 n / 2 - ((n - k : ℕ) : ℚ) * (ncW1 n / 2) ≤ ncWinFrac n k (S.c' k) ∧
            (k < n - 1 → ncR n k < S.c' (k + 1) ∧ S.c' (k + 1) < ncL n (k + 1) ∧
              ncWinFrac n (k + 1) (S.c' (k + 1)) - ncWinFrac n k (S.c' k) ≤ ncW1 n / 2))) := by
      intro d; induction d with
      | zero =>
        intro _
        refine ⟨fun j hj1 hj2 => by omega, ?_⟩; by_cases hLn : ncL n (n - 1) ≤ S.c' (n - 1)
        · exact Or.inl (by simpa using hLn)
        · push Not at hLn; have hRn : ncR n (n - 2) < S.c' (n - 1) := (by
            by_contra hle'; push Not at hle'
            have := (S.v an1).mono _ _ (S.c_bounds (by omega)).1 hle' (by rw [← hRn1]; exact hRmo _ _ (by omega))
            linarith); have hev : (S.v an1).cdf (S.c' (n - 1)) =
              1/2 - ncW2 n / 4 + ncW1 n / 4 + ncWinFrac n (n - 1) (S.c' (n - 1)) := by
            rw [S.hrig.1 _ _ (Or.inr (le_trans (hLmo 1 (n - 2) (by omega))
              (le_trans (hLR _).le hRn.le))), hn1b.2.2.2.2.2.1 _ hRn.le hLn.le]
          refine Or.inr ⟨by simpa [show n - 1 - 1 = n - 2 by omega] using hRn,
            by simpa using hLn, ?_, fun hlt => by omega⟩
          simp only [Nat.sub_zero, show n - (n - 1) = 1 by omega, Nat.cast_one, one_mul]; linarith
      | succ d ih =>
        intro hmd
        obtain ⟨hτ_gt, hQ⟩ := ih (by omega); set k := n - 1 - d; have hRk : ncR n (k - 1) < S.c' k := by
          rcases hQ with hL | ⟨hR, _⟩
          (· exact lt_of_lt_of_le (by rw [← show k - 1 + 1 = k by omega]; exact hRL (k - 1)) hL); (· exact hR)
        have hτk : (S.τ ⟨k - 1, by omega⟩).val = k := by
          obtain ⟨i, hi⟩ := S.hτ_bij.2 ⟨k, by omega⟩; have hival : i.val = k - 1 := by
            by_contra hne; by_cases hlt : i.val < k - 1
            · have hub : S.c' (S.τ i).val < ncR n (k - 1) := (by
                by_cases hi0 : i.val = 0
                · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
                  exact lt_of_lt_of_le hr0_ub (hRmo 1 (k - 1) (by omega))
                · by_cases hi1 : i.val = 1
                  · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]
                    exact lt_of_lt_of_le hr1_ub (hRmo 2 (k - 1) (by omega))
                  · exact lt_of_lt_of_le (hrmid_ub i.val (by omega) (by omega))
                      (hRmo (i.val + 1) (k - 1) (by omega))); rw [hi] at hub; dsimp at hub; linarith
            · by_cases hin : i.val = n - 1
              · have : i = an1 := Fin.ext hin; rw [this] at hi; have := congrArg Fin.val hi; dsimp at this; omega
              · have := hτ_gt (i.val + 1) (by omega) (by omega)
                have hieq : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by apply Fin.ext; dsimp
                rw [hieq, hi] at this; dsimp at this; omega
          have : i = ⟨k - 1, by omega⟩ := Fin.ext hival; rw [← this, hi]
        have hτ_gt' : ∀ (j : ℕ), k - 1 < j → (hj : j ≤ n - 1) → (S.τ ⟨j - 1, by omega⟩).val = j := by
          intro j hj1 hj2; by_cases hjk : j = k; · subst hjk; exact hτk
          · exact hτ_gt j (by omega) hj2
        rw [show n - 1 - (d + 1) = k - 1 by omega]; refine ⟨hτ_gt', ?_⟩; let ak : Fin n := ⟨k - 1, by omega⟩
        have hcm := ncRigid_mid_cdf hn S.hrig (k - 1) (by omega) (by omega); dsimp only at hcm
        have hef_k : 2 * (S.v ak).cdf (S.c' k) - (S.v ak).cdf (S.c' (k + 1)) ≤ (S.v ak).cdf (S.c' (k - 1)) := by
          have h := S.hef ak ⟨k - 1, by omega⟩; rw [show S.τ ak = ⟨k, by omega⟩ from Fin.ext hτk] at h
          dsimp [ak] at h; rw [show k - 1 + 1 = k by omega] at h; linarith
        rcases hQ with hLk | ⟨_, hLk_lt, hbk_lb, hnext⟩
        · left; by_contra hlt_k1; push Not at hlt_k1; have hvk_lb : 1/2 + ncW2 n / 2 ≤ (S.v ak).cdf (S.c' k) := by
            have hm := (S.v ak).mono _ _ (by rw [← hL0]; exact hLmo 0 k (Nat.zero_le _)) hLk (S.c_bounds (by omega)).2
            have hLval := hcm.2.2.2.2.2.1; rw [show k - 1 + 1 = k by omega] at hLval; split_ifs at hLval <;> linarith
          have hvk1_ub := (S.cdf_01 ak (by omega : k + 1 ≤ n)).2
          have hvk_1_lt : (S.v ak).cdf (S.c' (k - 1)) < ncW2 n := (by
            by_cases hR2 : S.c' (k - 1) ≤ ncR n (k - 2)
            · rw [hcm.1 _ (by simpa [show k - 1 - 1 = k - 2 by omega] using hR2)]; exact hw2
            · push Not at hR2; rw [hcm.2.1 _ (by simpa [show k - 1 - 1 = k - 2 by omega] using hR2.le) hlt_k1.le]
              exact (ncWinFrac_bounds hn hR2.le hlt_k1.le).2.2.2.1 hlt_k1); linarith
        · have hlb_k1 : ncWinFrac n k (S.c' k) - ncW1 n / 2 ≤ (S.v ak).cdf (S.c' (k - 1)) := by
            have hvk := hcm.2.2.2.2.1 (S.c' k) hRk.le (by simpa [show k - 1 + 1 = k by omega] using hLk_lt.le)
            rw [show k - 1 + 1 = k by omega] at hvk; by_cases hkn1 : k = n - 1
            · have hite : (if k - 1 = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) =
                  1/2 - ncW2 n / 4 := by simp [show k - 1 = n - 2 by omega]
              rw [hite] at hvk; have hc1 : S.c' (k + 1) = 1 := (by rw [show k + 1 = n by omega]; exact S.hcn)
              rw [hc1, (S.v ak).cdf_one] at hef_k; dsimp [ak] at hef_k ⊢
              simp only [show n - k = 1 by omega, Nat.cast_one, one_mul] at hbk_lb; linarith only [hvk, hef_k, hbk_lb]
            · have hite : (if k - 1 = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) =
                  1/2 - ncW2 n / 2 := by simp [show ¬ k - 1 = n - 2 by omega]
              rw [hite] at hvk; obtain ⟨hRk1, hLk1_lt, hdiff⟩ := hnext (by omega)
              have hvk1 := (hcm.2.2.2.2.2.2 (by omega)).2.1 (S.c' (k + 1)) (by
                simpa [show k - 1 + 1 = k by omega] using hRk1.le) (by
                simpa [show k - 1 + 2 = k + 1 by omega] using hLk1_lt.le)
              rw [show k - 1 + 2 = k + 1 by omega] at hvk1; dsimp [ak] at hef_k ⊢; linarith
          have hsub : ((n - (k - 1) : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by
            rw [show n - (k - 1) = (n - k) + 1 by omega]; push_cast; ring
          have hpos : 0 < ncW2 n / 2 - ((n - (k - 1) : ℕ) : ℚ) * (ncW1 n / 2) := by
            have : ((n - (k - 1) : ℕ) : ℚ) ≤ (n : ℚ) := (by exact_mod_cast Nat.sub_le n (k - 1)); nlinarith
          rw [hsub] at hpos; have hRk2 : ncR n (k - 2) < S.c' (k - 1) := by
            by_contra hle'; push Not at hle'
            have hz := hcm.1 (S.c' (k - 1)) (by simpa [show k - 1 - 1 = k - 2 by omega] using hle')
            dsimp [ak] at hlb_k1; nlinarith only [hlb_k1, hz, hbk_lb, hpos]
          by_cases hLk1 : ncL n (k - 1) ≤ S.c' (k - 1)
          · exact Or.inl hLk1
          · push Not at hLk1
            have hv1 := hcm.2.1 (S.c' (k - 1)) (by simpa [show k - 1 - 1 = k - 2 by omega] using hRk2.le) hLk1.le
            dsimp [ak] at hlb_k1; exact Or.inr ⟨by simpa [show k - 1 - 1 = k - 2 by omega] using hRk2, hLk1,
              by rw [hsub]; nlinarith only [hlb_k1, hv1, hbk_lb],
              fun _ => ⟨by simpa [show k - 1 + 1 = k by omega] using hRk,
                by simpa [show k - 1 + 1 = k by omega] using hLk_lt,
                by simpa [show k - 1 + 1 = k by omega] using (show
                  ncWinFrac n k (S.c' k) - ncWinFrac n (k - 1) (S.c' (k - 1)) ≤ ncW1 n / 2 by linarith)⟩⟩
    obtain ⟨_, hQm⟩ := hdown (n - 1 - m) (by omega); rw [show n - 1 - (n - 1 - m) = m by omega] at hQm
    have hRm : ncR n (m - 1) < S.c' m := by
      rcases hQm with hL | ⟨hR, _⟩
      (· exact lt_of_lt_of_le (by rw [← show m - 1 + 1 = m by omega]; exact hRL (m - 1)) hL); (· exact hR)
    linarith [hLR (m - 1)]
private theorem NCSetup.step3_up {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (hm_lo : 2 ≤ m) (hm_hi : m ≤ n -
    2) (hle : S.c' m ≤ ncR n (m - 1)) (hgt : ∀ k : ℕ, m < k → k ≤ n - 1 → ncR n (k - 1) < S.c' k) : ∀ (r : ℕ), (hr
    : m + r ≤ n - 2) → (S.τ ⟨m + r, by omega⟩).val = m + r + 1 ∧ ncR n (m + r) < S.c' (m + r + 1) ∧ S.c' (m + r + 1) <
    ncL n (m + r + 1) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨_, _, _, hrmid_lb, hrmid_ub⟩ := S.support; have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl
  have hτm1 : S.τ ⟨m - 1, by omega⟩ = ⟨m, by omega⟩ := by
    let am1 : Fin n := ⟨m - 1, by omega⟩
    have hRm : ncR n m < S.c' (m + 1) := by simpa [show m + 1 - 1 = m by omega] using hgt (m + 1) (by omega) (by omega)
    have hbd : (S.v am1).cdf (S.c' m) < (S.v am1).cdf (S.c' (m + 1)) - (S.v am1).cdf (S.c' m) ∧ 1 - (S.v am1).cdf (S.c'
      (m + 1)) < (S.v am1).cdf (S.c' (m + 1)) - (S.v am1).cdf (S.c' m) := by
      by_cases hm2' : m = 2
      · subst hm2'; have hle1 : S.c' 2 ≤ ncR n 1 := hle
        have hR1 : (S.v am1).cdf (ncR n 1) = 1/2 - 3 * ncW2 n / 4 + ncW1 n / 4 := by
          rw [S.hrig.1 _ _ (Or.inr (hLR 1).le), h1b.2.2.2.1 _ (le_refl _) (hRL 1).le, ncWinFrac_at_R _ _, add_zero]
        have hR2 : (S.v am1).cdf (ncR n 2) = 1 - ncW2 n := by
          rw [S.hrig.1 _ _ (Or.inr (le_trans (hLmo 1 2 (by omega)) (hLR 2).le)), h1b.2.2.2.2.1 _ (le_refl _) (hRL
            2).le, ncWinFrac_at_R _ _, add_zero]
        have hc2 := (S.v am1).mono _ _ (S.c_bounds (by omega)).1 hle1 (by rw [← hRn1]; exact hRmo _ _ (by omega))
        have hc3 := (S.v am1).mono _ _ (ncR_nn hn 2) hRm.le (S.c_bounds (by omega)).2
        constructor <;> linarith only [hR1, hR2, hc2, hc3, hw1, hw2, hw2_le, hw1_le]
      · have hcm := ncRigid_mid_cdf hn S.hrig (m - 1) (by omega) (by omega)
        have hRm1 := hcm.2.2.2.1; simp only [show ¬ m - 1 = n - 2 by omega, ↓reduceIte] at hRm1
        have hc_m := (S.v am1).mono _ _ (S.c_bounds (by omega)).1 hle (by rw [← hRn1]; exact hRmo _ _ (by omega))
        have hcm1_gt : 1 - ncW2 n < (S.v am1).cdf (S.c' (m + 1)) := by
          obtain ⟨_, hwin, h1g⟩ := hcm.2.2.2.2.2.2 (by omega); by_cases hL1 : ncL n (m + 1) ≤ S.c' (m + 1)
          · rw [h1g _ (by simpa [show m - 1 + 2 = m + 1 by omega] using hL1)]; linarith only [hw2]
          · push Not at hL1; rw [hwin _ (by simpa [show m - 1 + 1 = m by omega] using hRm.le)
              (by simpa [show m - 1 + 2 = m + 1 by omega] using hL1.le),
              show m - 1 + 2 = m + 1 by omega]
            have hwf := (ncWinFrac_bounds hn (by simpa [show m + 1 - 1 = m by omega] using hRm.le) hL1.le).2.2.1 (by
              simpa [show m + 1 - 1 = m by omega] using hRm); linarith only [hwf]
        constructor <;> linarith only [hRm1, hc_m, hcm1_gt, hw2, hw2_le]
    by_contra hne; have hef_m := S.hef am1 ⟨m, by omega⟩; dsimp [am1] at hef_m; by_cases hjlt : (S.τ am1).val < m
    · have h1 := (S.v am1).mono _ _ (S.c_bounds (by omega)).1
        (S.c_mono (by omega : (S.τ am1).val + 1 ≤ m) (by omega)) (S.c_bounds (by omega)).2
      have h0 := (S.cdf_01 am1 (by omega : (S.τ am1).val ≤ n)).1; linarith only [hbd.1, hef_m, h1, h0]
    · have hjgt : m + 1 ≤ (S.τ am1).val := by have : (S.τ am1).val ≠ m := fun h => hne (Fin.ext h); omega
      have h1 := (S.v am1).mono _ _ (S.c_bounds (by omega)).1 (S.c_mono hjgt (by omega)) (S.c_bounds (by omega)).2
      have h2 := (S.cdf_01 am1 (by omega : (S.τ am1).val + 1 ≤ n)).2; linarith only [hbd.2, hef_m, h1, h2]
  intro r; induction r with
  | zero =>
    intro _; simp only [Nat.add_zero]
    have hτm : (S.τ ⟨m, by omega⟩).val = m + 1 := by
      have hgt0 : m ≤ (S.τ ⟨m, by omega⟩).val := by
        have := S.lt_of_c_lt (by omega) (by omega) (lt_of_le_of_lt (le_trans hle (by
          rw [← show m - 1 + 1 = m by omega]; exact (hRL _).le)) (hrmid_lb m hm_lo hm_hi)); omega
      have hne : (S.τ ⟨m, by omega⟩).val ≠ m := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hτm1.symm)); dsimp at this; omega
      by_cases hmn2 : m = n - 2
      · have := (S.τ ⟨m, by omega⟩).isLt; omega
      · have hR2 : ncR n (m + 1) < S.c' (m + 2) := by
          simpa [show m + 2 - 1 = m + 1 by omega] using hgt (m + 2) (by omega) (by omega)
        have := S.lt_of_c_lt (by omega) (by omega) (lt_trans (hrmid_ub m hm_lo (by omega)) hR2); omega
    have hRm : ncR n m < S.c' (m + 1) := by simpa [show m + 1 - 1 = m by omega] using hgt (m + 1) (by omega) (by omega)
    have hLm1 : S.c' (m + 1) < ncL n (m + 1) := by
      have hcm := ncRigid_mid_cdf hn S.hrig m hm_lo hm_hi; have hef_m := S.hef ⟨m, by omega⟩ ⟨m, by omega⟩
      rw [show S.τ ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ from Fin.ext hτm] at hef_m; dsimp at hef_m
      have hv0 := hcm.1 (S.c' m) hle; have hv2 := (S.cdf_01 ⟨m, by omega⟩ (by omega : m + 2 ≤ n)).2
      by_contra hge; push Not at hge
      have hm := (S.v ⟨m, by omega⟩).mono _ _ (by rw [← hL0]; exact hLmo 0 _ (Nat.zero_le _))
        hge (S.c_bounds (by omega)).2
      have hLv := hcm.2.2.2.2.2.1; split_ifs at hLv <;> linarith only [hef_m, hv0, hv2, hm, hLv, hw2]
    exact ⟨hτm, hRm, hLm1⟩
  | succ r ihr =>
    intro hmr
    obtain ⟨hτp, hRp, hLp⟩ := ihr (by omega); set k := m + (r + 1); have hRk_lt : ncR n (k - 1) < S.c' k := by
      rw [show m + r + 1 = k by omega, show m + r = k - 1 by omega] at hRp; exact hRp
    have hLk_lt : S.c' k < ncL n k := by rw [show m + r + 1 = k by omega] at hLp; exact hLp
    have hτk : (S.τ ⟨k, by omega⟩).val = k + 1 := by
      have hgt0 : k ≤ (S.τ ⟨k, by omega⟩).val := by
        have := S.lt_of_c_lt (by omega) (by omega) (lt_trans hLk_lt (hrmid_lb k (by omega) (by omega))); omega
      have hne : (S.τ ⟨k, by omega⟩).val ≠ k := fun h => by
        have h1 : S.τ ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ :=
          Fin.ext (by simpa [show m + r = k - 1 by omega, show k - 1 + 1 = k by omega] using hτp)
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans h1.symm)); dsimp at this; omega
      by_cases hkn2 : k = n - 2
      · have := (S.τ ⟨k, by omega⟩).isLt; omega
      · have hR2 : ncR n (k + 1) < S.c' (k + 2) := by
          simpa [show k + 2 - 1 = k + 1 by omega] using hgt (k + 2) (by omega) (by omega)
        have := S.lt_of_c_lt (by omega) (by omega) (lt_trans (hrmid_ub k (by omega) (by omega)) hR2); omega
    have hRk1 : ncR n k < S.c' (k + 1) := by simpa [show k + 1 - 1 = k by omega] using hgt (k + 1) (by omega) (by omega)
    have hLk1 : S.c' (k + 1) < ncL n (k + 1) := by
      have hcm := ncRigid_mid_cdf hn S.hrig k (by omega) (by omega); have hef_k := S.hef ⟨k, by omega⟩ ⟨k, by omega⟩
      rw [show S.τ ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ from Fin.ext hτk] at hef_k; dsimp at hef_k
      have hv0 : (S.v ⟨k, by omega⟩).cdf (S.c' k) < ncW2 n := by
        rw [hcm.2.1 _ hRk_lt.le hLk_lt.le]; exact (ncWinFrac_bounds hn hRk_lt.le hLk_lt.le).2.2.2.1 hLk_lt
      have hv2 := (S.cdf_01 ⟨k, by omega⟩ (by omega : k + 2 ≤ n)).2; by_contra hge; push Not at hge
      have hm := (S.v ⟨k, by omega⟩).mono _ _ (by rw [← hL0]; exact hLmo 0 _ (Nat.zero_le _))
        hge (S.c_bounds (by omega)).2
      have hLv := hcm.2.2.2.2.2.1; split_ifs at hLv <;> linarith only [hef_k, hv0, hv2, hm, hLv, hw2]
    exact ⟨hτk, hRk1, hLk1⟩
private theorem NCSetup.step3_contra {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (hm_lo : 2 ≤ m) (hm_hi : m ≤ n
    - 2) (hle : S.c' m ≤ ncR n (m - 1)) (hgt : ∀ k : ℕ, m < k → k ≤ n - 1 → ncR n (k - 1) < S.c' k) : False := by
  obtain ⟨hL0, hRn1, hLR, _, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, hnw1, hw2_le, _⟩ := ncW_bounds hn
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl; let an1 : Fin n := ⟨n - 1, by omega⟩
  have hup := S.step3_up hm_lo hm_hi hle hgt
  have hvn1_Rn2 : (S.v an1).cdf (ncR n (n - 2)) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
    have hge1 : ncL n 1 ≤ ncR n (n - 2) := le_trans (hLmo 1 (n - 2) (by omega)) (hLR _).le
    rw [S.hrig.1 _ _ (Or.inr hge1), hn1b.2.2.2.2.1 _ hge1 (le_refl _)]
  have hvn1_Ln1 : (S.v an1).cdf (ncL n (n - 1)) = 1/2 + 3 * ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 (n - 1) (by omega)))]; exact hn1b.2.2.2.2.2.2.1
  let b : ℕ → ℚ := fun j => if j = m then 0 else ncWinFrac n j (S.c' j)
  have hconv : ∀ r : ℕ, m + r ≤ n - 3 → b (m + r + 1) - b (m + r) ≤ b (m + r + 2) - b (m + r + 1) := by
    intro r hr; set k := m + r; obtain ⟨hτk, hRk1, hLk1⟩ := hup r (by omega)
    obtain ⟨_, hRk2, hLk2⟩ := hup (r + 1) (by omega); have hcm := ncRigid_mid_cdf hn S.hrig k (by omega) (by omega)
    have hef_k := S.hef ⟨k, by omega⟩ ⟨k, by omega⟩
    rw [show S.τ ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ from Fin.ext hτk] at hef_k; dsimp at hef_k
    have hv0 : (S.v ⟨k, by omega⟩).cdf (S.c' k) = b k := by
      dsimp only [b]; by_cases hr0 : r = 0
      · have hkm : k = m := (by omega); rw [hcm.1 _ (by rw [hkm]; exact hle)]; simp [hkm]
      · simp only [show k ≠ m by omega, ↓reduceIte]; obtain ⟨_, hRk0, hLk0⟩ := hup (r - 1) (by omega)
        rw [show m + (r - 1) + 1 = k by omega, show m + (r - 1) = k - 1 by omega] at hRk0
        rw [show m + (r - 1) + 1 = k by omega] at hLk0; exact hcm.2.1 _ hRk0.le hLk0.le
    have hv1 : (S.v ⟨k, by omega⟩).cdf (S.c' (k + 1)) = 1/2 - ncW2 n / 2 + b (k + 1) := by
      dsimp only [b]; simp only [show k + 1 ≠ m by omega, ↓reduceIte]
      have := hcm.2.2.2.2.1 (S.c' (k + 1)) hRk1.le hLk1.le; simpa [show ¬ k = n - 2 by omega] using this
    have hv2 : (S.v ⟨k, by omega⟩).cdf (S.c' (k + 2)) = 1 - ncW2 n + b (k + 2) := by
      dsimp only [b]; simp only [show k + 2 ≠ m by omega, ↓reduceIte]
      rw [show m + (r + 1) + 1 = k + 2 by omega, show m + (r + 1) = k + 1 by omega] at hRk2
      rw [show m + (r + 1) + 1 = k + 2 by omega] at hLk2; exact (hcm.2.2.2.2.2.2 (by omega)).2.1 _ hRk2.le hLk2.le
    linarith only [hef_k, hv0, hv1, hv2]
  have hlin : ∀ r : ℕ, m + r ≤ n - 2 → b (m + r + 1) ≤ ((r + 1 : ℕ) : ℚ) * (b (m + r + 1) - b (m + r)) := by
    intro r; induction r with
    | zero => intro _; simp only [Nat.add_zero, zero_add, Nat.cast_one, one_mul, b, ↓reduceIte]; linarith
    | succ r ihr =>
      intro hr; have h1 := ihr (by omega); have h2 := hconv r (by omega)
      have hcast : ((r + 1 + 1 : ℕ) : ℚ) = ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hcast, show m + (r + 1) + 1 = m + r + 2 by omega,
        show m + (r + 1) = m + r + 1 by omega]
      have hnn := Nat.cast_nonneg (α := ℚ) (r + 1); nlinarith only [h1, h2, hnn]
  obtain ⟨hτn2, hRn1', hLn1'⟩ := hup (n - 2 - m) (by omega); have hkn : m + (n - 2 - m) = n - 2 := (by omega)
  have hRn1'' : ncR n (n - 2) < S.c' (n - 1) := by rw [hkn, show n - 2 + 1 = n - 1 by omega] at hRn1'; exact hRn1'
  have hLn1'' : S.c' (n - 1) < ncL n (n - 1) := by rw [hkn, show n - 2 + 1 = n - 1 by omega] at hLn1'; exact hLn1'
  have hτn2' : S.τ ⟨n - 2, by omega⟩ = an1 := by
    apply Fin.ext; dsimp [an1]; have : m + (n - 2 - m) + 1 = n - 1 := (by omega)
    rw [← this, ← hτn2]; exact congrArg Fin.val (congrArg S.τ (Fin.ext hkn.symm))
  have hbn1_lt : b (n - 1) < (ncW2 n - ncW1 n) / 2 := by
    have hcm := ncRigid_mid_cdf hn S.hrig (n - 2) (by omega) (le_refl _)
    have hef_n2 := S.hef ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩; rw [hτn2'] at hef_n2; dsimp [an1] at hef_n2
    rw [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega, S.hcn,
      (S.v _).cdf_one] at hef_n2
    have hv0 : (S.v ⟨n - 2, by omega⟩).cdf (S.c' (n - 2)) = b (n - 2) := by
      dsimp only [b]; by_cases hmn2 : m = n - 2
      · simp only [hmn2, ↓reduceIte]; exact hcm.1 _ (by simpa [hmn2] using hle)
      · simp only [show n - 2 ≠ m by omega, ↓reduceIte]; obtain ⟨_, hRn2, hLn2⟩ := hup (n - 3 - m) (by omega)
        rw [show m + (n - 3 - m) + 1 = n - 2 by omega,
          show m + (n - 3 - m) = n - 3 by omega] at hRn2; rw [show m + (n - 3 - m) + 1 = n - 2 by omega] at hLn2
        exact hcm.2.1 _ (by simpa [show n - 2 - 1 = n - 3 by omega] using hRn2.le) hLn2.le
    have hv1 : (S.v ⟨n - 2, by omega⟩).cdf (S.c' (n - 1)) = 1/2 - ncW2 n / 4 + b (n - 1) := by
      dsimp only [b]; simp only [show n - 1 ≠ m by omega, ↓reduceIte]
      have := hcm.2.2.2.2.1 (S.c' (n - 1)) hRn1''.le (by simpa [show n - 2 + 1 = n - 1 by omega] using hLn1''.le)
      simpa [show n - 2 + 1 = n - 1 by omega] using this
    have hlin_end := hlin (n - 2 - m) (by omega); rw [hkn, show n - 2 + 1 = n - 1 by omega] at hlin_end
    have hcoef : ((n - 2 - m + 1 : ℕ) : ℚ) ≤ (n : ℚ) - 1 := by
      have h1 : ((n - 2 - m + 1 : ℕ) : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : n - 2 - m + 1 ≤ n - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1; exact h1
    have hnn := Nat.cast_nonneg (α := ℚ) (n - 2 - m + 1)
    have hend : b (n - 1) - b (n - 2) ≤ ncW2 n / 2 - b (n - 1) := by linarith only [hef_n2, hv0, hv1]
    have hbn1_le : (((n - 2 - m + 1 : ℕ) : ℚ) + 1) * b (n - 1) ≤ ((n - 2 - m + 1 : ℕ) : ℚ) * (ncW2 n / 2) := (by
      nlinarith only [hlin_end, hend, hnn]); have hb_half : b (n - 1) ≤ ncW2 n / 2 := by
      have hb_nn : 0 ≤ b (n - 1) := by
        dsimp [b]; simp only [show n - 1 ≠ m by omega, ↓reduceIte]; exact (ncWinFrac_bounds hn hRn1''.le hLn1''.le).1
      nlinarith only [hbn1_le, hb_nn, hnn, hw2]
    have hmul_le : (n : ℚ) * b (n - 1) ≤ ((n : ℚ) - 1) * (ncW2 n / 2) := by
      nlinarith only [hbn1_le, hb_half, hcoef, hnn, hw2]
    have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); nlinarith only [hmul_le, hnw1, hw1, hw2, hnQ]
  have hbn1_lt' : ncWinFrac n (n - 1) (S.c' (n - 1)) < (ncW2 n - ncW1 n) / 2 := by
    dsimp only [b] at hbn1_lt; simpa only [show n - 1 ≠ m by omega, ↓reduceIte] using hbn1_lt
  have hUn1 : 1/2 - ncW2 n / 4 + ncW1 n / 4 < S.U an1 an1 := (by
    unfold NCSetup.U; dsimp [an1]; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v _).cdf_one]
    have hev : (S.v an1).cdf (S.c' (n - 1)) = 1/2 - ncW2 n / 4 + ncW1 n / 4 + ncWinFrac n (n - 1) (S.c' (n - 1)) := by
      rw [S.hrig.1 _ _ (Or.inr (le_trans (hLmo 1 (n - 2) (by omega))
        (le_trans (hLR _).le hRn1''.le))), hn1b.2.2.2.2.2.1 _ hRn1''.le hLn1''.le]
    linarith only [hev, hbn1_lt', hw1, hw2]); have hτn1 : S.τ an1 = an1 := by
    by_contra hne; have han1v : an1.val = n - 1 := rfl; have hef1 := S.hef an1 an1; unfold NCSetup.U at hUn1
    rw [han1v, show n - 1 + 1 = n by omega, S.hcn, (S.v an1).cdf_one] at hef1 hUn1; by_cases hj2 : (S.τ an1).val = n - 2
    · have hge1 : ncL n 1 ≤ S.c' (n - 2) := by
        by_cases hmn2 : m = n - 2
        · rw [← hmn2]; exact le_trans (hLmo 1 (m - 1) (by omega)) (S.step2 m (by omega) (by omega)).le
        · obtain ⟨_, hRn2, _⟩ := hup (n - 3 - m) (by omega); have hR_lt : ncR n (n - 3) < S.c' (n - 2) := by
            rw [show m + (n - 3 - m) + 1 = n - 2 by omega,
              show m + (n - 3 - m) = n - 3 by omega] at hRn2; exact hRn2
          exact le_trans (hLmo 1 (n - 3) (by omega)) (le_trans (hLR _).le hR_lt.le)
      rw [hj2, show n - 2 + 1 = n - 1 by omega] at hef1
      have hL1v : (S.v an1).cdf (ncL n 1) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
        rw [S.hrig.1 _ _ (Or.inr (le_refl _)), hn1b.2.2.2.2.1 _ (le_refl _)
          (le_trans (hLmo 1 (n - 2) (by omega)) (hLR _).le)]
      have hlo := (S.v an1).mono _ _ (by rw [← hL0]; exact hLmo 0 1 (by omega)) hge1 (S.c_bounds (by omega)).2
      have hhi := (S.v an1).mono _ _ (S.c_bounds (by omega)).1 hLn1''.le (by rw [← hRn1]; exact (hLR (n - 1)).le)
      linarith only [hef1, hUn1, hL1v, hvn1_Ln1, hlo, hhi, hw1, hw2, hw2_le]
    · have hj_le : (S.τ an1).val + 1 ≤ n - 2 := by
        have := (S.τ an1).isLt; have : (S.τ an1).val ≠ n - 1 := fun h => hne (Fin.ext h); omega
      have hcn2_le : S.c' (n - 2) ≤ ncR n (n - 2) := (by
        by_cases hmn2 : m = n - 2
        · rw [← hmn2]; exact le_trans hle (hRmo (m - 1) m (by omega))
        · obtain ⟨_, _, hLn2⟩ := hup (n - 3 - m) (by omega); rw [show m + (n - 3 - m) + 1 = n - 2 by omega] at hLn2
          exact le_trans hLn2.le (hLR (n - 2)).le); have hhi := (S.v an1).mono _ _ (S.c_bounds (by omega)).1
        (le_trans (S.c_mono hj_le (by omega)) hcn2_le) (by rw [← hRn1]; exact hRmo _ _ (by omega))
      have hlo := (S.cdf_01 an1 (S.τ an1).isLt.le).1; linarith only [hef1, hUn1, hvn1_Rn2, hhi, hlo]
  have := congrArg Fin.val (S.hτ_bij.1 (hτn2'.trans hτn1.symm)); dsimp [an1] at this; omega
private theorem NCSetup.step3 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) :
    ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → ncR n (m - 1) < S.c' m := by
  obtain ⟨_, hRn1, _, _, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, _, _⟩ := ncW_bounds hn
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl; let an1 : Fin n := ⟨n - 1, by omega⟩; have hstep2 := S.step2
  have hdown3 : ∀ d : ℕ, d ≤ n - 3 → ∀ m : ℕ, n - 1 - d ≤ m → m ≤ n - 1 → ncR n (m - 1) < S.c' m := by
    intro d; induction d with
    | zero =>
      intro _ m hm1 hm2
      have hmeq : m = n - 1 := (by omega); subst hmeq; by_contra hle; push Not at hle
      have hle' : S.c' (n - 1) ≤ ncR n (n - 2) := by simpa [show n - 1 - 1 = n - 2 by omega] using hle
      have hL_lt : ncL n (n - 2) < S.c' (n - 1) := by
        simpa [show n - 1 - 1 = n - 2 by omega] using hstep2 (n - 1) (by omega) (le_refl _)
      have hU_n2 : 1/2 < S.U ⟨n - 2, by omega⟩ an1 := by
        unfold NCSetup.U; dsimp [an1]; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v _).cdf_one]
        have hR := (ncRigid_mid_cdf hn S.hrig (n - 2) (by omega) (le_refl _)).2.2.2.1; simp only [↓reduceIte] at hR
        have hm := (S.v ⟨n - 2, by omega⟩).mono _ _ (S.c_bounds (by omega)).1 hle'
          (by rw [← hRn1]; exact hRmo _ _ (by omega)); linarith only [hR, hm, hw2]
      have hU_n1 : 1/2 < S.U an1 an1 := by
        unfold NCSetup.U; dsimp [an1]; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v _).cdf_one]
        have hge1 : ncL n 1 ≤ S.c' (n - 1) := le_trans (hLmo 1 (n - 2) (by omega)) hL_lt.le
        rw [S.hrig.1 _ _ (Or.inr hge1), hn1b.2.2.2.2.1 _ hge1 hle']; have hw1_le := (ncW_bounds hn).2.2.2.2
        linarith only [hw1, hw2, hw1_le]
      have := S.hτ_bij.1 ((S.eq_of_gt_half hU_n2).trans (S.eq_of_gt_half hU_n1).symm)
      have := congrArg Fin.val this; dsimp [an1] at this; omega
    | succ d ih =>
      intro hd m hm1 hm2
      by_cases hgt_m : n - 1 - d ≤ m
      · exact ih (by omega) m hgt_m hm2
      · by_contra hle; push Not at hle; exact S.step3_contra (by omega) (by omega) hle
          (fun k hk1 hk2 => ih (by omega) k (by omega) hk2)
  intro m hm1 hm2; exact hdown3 (n - 3) (le_refl _) m (by omega) hm2
private theorem NCSetup.tau1_ne0 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) (hc2 : S.c' 2 < ncL n 2) :
    S.τ ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨_, hr1_lb, _, _, _⟩ := S.support; have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl
  have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl; intro hEq
  have hL1_lt : ncL n 1 < S.c' 1 := by rw [hEq] at hr1_lb; exact hr1_lb
  have hc1_lt : S.c' 1 < ncL n 2 := lt_of_le_of_lt (S.c_mono (by omega : 1 ≤ 2) (by omega)) hc2
  have hR2_lt : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using S.step3 3 (by omega) (by omega)
  have hef1 := S.hef ⟨1, by omega⟩ ⟨2, by omega⟩
  rw [hEq] at hef1; dsimp at hef1; rw [S.hc0, (S.v _).cdf_zero, sub_zero] at hef1
  have hv1_L2 : (S.v ⟨1, by omega⟩).cdf (ncL n 2) = 1/2 + ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 2 (by omega))), h1b.2.2.2.1 _ (hRL 1).le (le_refl _), ncWinFrac_at_L hn]; ring
  have hv1_R2 : (S.v ⟨1, by omega⟩).cdf (ncR n 2) = 1 - ncW2 n := (by
    rw [S.hrig.1 _ _ (Or.inr (le_trans (hLmo 1 2 (by omega)) (hLR 2).le)), h1b.2.2.2.2.1 _ (le_refl _) (hRL 2).le,
      ncWinFrac_at_R _ _, add_zero]); have hc2_le := (S.v ⟨1, by omega⟩).mono _ _ (S.c_bounds (by omega)).1 hc2.le
    (by rw [← hRn1]; exact le_trans (hLR 2).le (hRmo 2 (n - 1) (by omega)))
  have hc3_ge := (S.v ⟨1, by omega⟩).mono _ _ (ncR_nn hn 2) hR2_lt.le (S.c_bounds (by omega)).2
  have hdiff : 1/2 - ncW2 n / 4 - ncW1 n / 2 ≤ (S.v ⟨0, by omega⟩).cdf (S.c' 1) -
      (S.v ⟨1, by omega⟩).cdf (S.c' 1) := by
    rw [S.hrig.1 _ _ (Or.inr hL1_lt.le), S.hrig.1 _ _ (Or.inr hL1_lt.le)]; by_cases hzR : S.c' 1 ≤ ncR n 1
    · rw [h0b.2.2.2.2.2.1 _ hL1_lt.le hzR, h1b.2.2.1 _ hL1_lt.le hzR]
      have ht0 : 0 ≤ (S.c' 1 - ncL n 1) / (ncR n 1 - ncL n 1) :=
        div_nonneg (sub_nonneg.mpr hL1_lt.le) (sub_pos.mpr (hLR 1)).le
      generalize (S.c' 1 - ncL n 1) / (ncR n 1 - ncL n 1) = t at ht0 ⊢; nlinarith
    · have hzR' : ncR n 1 ≤ S.c' 1 := le_of_lt (lt_of_not_ge hzR)
      rw [h0b.2.2.2.2.2.2.1 _ hzR' hc1_lt.le, h1b.2.2.2.1 _ hzR' hc1_lt.le]; linarith
  have hgt : 1/2 < S.U ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    unfold NCSetup.U; dsimp; rw [S.hc0, (S.v _).cdf_zero, sub_zero]; linarith
  have := congrArg Fin.val (S.hτ_bij.1 ((S.eq_of_gt_half hgt).trans hEq.symm)); dsimp at this; omega
private theorem NCSetup.back_id {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ}
    (hm3 : 3 ≤ m) (hmn : m ≤ n - 1) (hprev : ∀ k : ℕ, 2 ≤ k → k < m → S.c' k < ncL n k)
    (hLm : ncL n m ≤ S.c' m) : ∀ (k : ℕ), 2 ≤ k → (hk : k ≤ m - 1) → S.τ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
  obtain ⟨hL0, _, _, _, hLmo, _, _⟩ := ncLR_props hn; obtain ⟨_, hw2, _, _, _⟩ := ncW_bounds hn
  obtain ⟨_, _, _, hrmid_lb, hrmid_ub⟩ := S.support; have hstep3 := S.step3
  have hτm1 : S.τ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := (by
    let am1 : Fin n := ⟨m - 1, by omega⟩; have hcm := ncRigid_mid_cdf hn S.hrig (m - 1) (by omega) (by omega)
    have hRm2 : ncR n (m - 2) < S.c' (m - 1) := by
      simpa [show m - 1 - 1 = m - 2 by omega] using hstep3 (m - 1) (by omega) (by omega)
    have hLm1 : S.c' (m - 1) < ncL n (m - 1) := hprev (m - 1) (by omega) (by omega)
    have hv_prev : (S.v am1).cdf (S.c' (m - 1)) < ncW2 n := by
      rw [hcm.2.1 _ (by simpa [show m - 1 - 1 = m - 2 by omega] using hRm2.le) hLm1.le]
      exact (ncWinFrac_bounds hn (by simpa [show m - 1 - 1 = m - 2 by omega] using hRm2.le) hLm1.le).2.2.2.1 hLm1
    have hv_cur : 1/2 + ncW2 n / 2 ≤ (S.v am1).cdf (S.c' m) := by
      have hm := (S.v am1).mono _ _ (by rw [← hL0]; exact hLmo 0 m (Nat.zero_le _)) hLm (S.c_bounds (by omega)).2
      have hLv := hcm.2.2.2.2.2.1; rw [show m - 1 + 1 = m by omega] at hLv; split_ifs at hLv <;> linarith
    by_contra hne; have hef_m := S.hef am1 ⟨m - 1, by omega⟩; dsimp [am1] at hef_m
    rw [show m - 1 + 1 = m by omega] at hef_m; by_cases hjlt : (S.τ am1).val < m - 1
    · have h1 := (S.v am1).mono _ _ (S.c_bounds (by omega)).1
        (S.c_mono (by omega : (S.τ am1).val + 1 ≤ m - 1) (by omega)) (S.c_bounds (by omega)).2
      have h0 := (S.cdf_01 am1 (by omega : (S.τ am1).val ≤ n)).1; linarith
    · have hjgt : m ≤ (S.τ am1).val := by have : (S.τ am1).val ≠ m - 1 := fun h => hne (Fin.ext h); omega
      have h1 := (S.v am1).mono _ _ (S.c_bounds (by omega)).1 (S.c_mono hjgt (by omega)) (S.c_bounds (by omega)).2
      have h2 := (S.cdf_01 am1 (by omega : (S.τ am1).val + 1 ≤ n)).2; linarith); have hdown : ∀ d : ℕ, d ≤ m - 3 →
      ∀ (k : ℕ), m - 1 - d ≤ k → (hk : k ≤ m - 1) → S.τ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    intro d; induction d with
    | zero =>
      intro _ k hk1 hk2
      have hk_eq : k = m - 1 := (by omega); subst hk_eq; exact hτm1
    | succ d ih =>
      intro hd k hk1 hk2
      by_cases hgt : m - 1 - d ≤ k
      · exact ih (by omega) k hgt hk2
      · have hτnext := ih (by omega) (k + 1) (by omega) (by omega); have hge : k ≤ (S.τ ⟨k, by omega⟩).val := by
          have := S.lt_of_c_lt (by omega) (by omega)
            (lt_trans (hprev k (by omega) (by omega)) (hrmid_lb k (by omega) (by omega))); omega
        have hR2 : ncR n (k + 1) < S.c' (k + 2) := by
          simpa [show k + 2 - 1 = k + 1 by omega] using hstep3 (k + 2) (by omega) (by omega)
        have hlt := S.lt_of_c_lt (by omega) (by omega) (lt_trans (hrmid_ub k (by omega) (by omega)) hR2)
        have hne : (S.τ ⟨k, by omega⟩).val ≠ k + 1 := fun h => by
          have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hτnext.symm)); dsimp at this; omega
        exact Fin.ext (by dsimp; omega)
  intro k hk1 hk2; exact hdown (m - 3) (le_refl _) k (by omega) hk2
private theorem NCSetup.step4_sub1 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (hm_ge : 1 ≤ m) (hkn : m + 1 ≤ n
    - 1) (hprev : ∀ j : ℕ, 2 ≤ j → j < m + 1 → S.c' j < ncL n j) (hLm : ncL n (m + 1) ≤ S.c' (m + 1)) (hc1_lt : S.c'
    1 < ncL n 1) : False := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, hnw1, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨hr0_ub, _, hr1_ub, _, _⟩ := S.support; have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl
  have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl; have hstep3 := S.step3; let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩; have hv1_L1 : (S.v a1).cdf (ncL n 1) = ncW1 n := by
    rw [S.hrig.1 _ _ (Or.inr (le_refl _)), h1b.2.1 _ (hRL 0).le (le_refl _),
      div_self (sub_pos.mpr (hRL 0)).ne', mul_one]
  have hv1_L2 : (S.v a1).cdf (ncL n 2) = 1/2 + ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 2 (by omega))), h1b.2.2.2.1 _ (hRL 1).le (le_refl _), ncWinFrac_at_L hn]; ring
  have hv0_c1 : (S.v a0).cdf (S.c' 1) ≤ 1/2 - ncW2 n / 4 + ncW1 n / 2 := (by
    have hL1v : (S.v a0).cdf (ncL n 1) = 1/2 - ncW2 n / 4 + ncW1 n / 2 := by
      rw [S.hrig.1 _ _ (Or.inr (le_refl _))]; exact h0b.2.2.2.1
    rw [← hL1v]; exact (S.v a0).mono _ _ (S.c_bounds (by omega)).1 hc1_lt.le
      (by rw [← hRn1]; exact le_trans (hLR 1).le (hRmo 1 (n - 1) (by omega)))); by_cases hm1 : m + 1 = 2
  · have hL2 : ncL n 2 ≤ S.c' 2 := (by simpa [hm1] using hLm); have hτ1 : S.τ a1 = a1 := by
      by_contra hne; have hef1 := S.hef a1 a1; dsimp [a1] at hef1
      have hc1 := (S.v a1).mono _ _ (S.c_bounds (by omega)).1 hc1_lt.le
        (by rw [← hRn1]; exact le_trans (hLR 1).le (hRmo 1 (n - 1) (by omega)))
      have hc2 := (S.v a1).mono _ _ (by rw [← hL0]; exact hLmo 0 2 (by omega)) hL2 (S.c_bounds (by omega)).2
      by_cases hj0 : (S.τ a1).val = 0
      · rw [hj0, S.hc0, (S.v a1).cdf_zero] at hef1; linarith only [hef1, hc1, hc2, hv1_L1, hv1_L2, hw1, hw2, hw1_le]
      · have hj2 : 2 ≤ (S.τ a1).val := by have : (S.τ a1).val ≠ 1 := fun h => hne (Fin.ext h); omega
        have hge := (S.v a1).mono _ _ (S.c_bounds (by omega)).1 (S.c_mono hj2 (by omega)) (S.c_bounds (by omega)).2
        have hhi := (S.cdf_01 a1 (by omega : (S.τ a1).val + 1 ≤ n)).2
        linarith only [hef1, hc1, hc2, hv1_L1, hv1_L2, hge, hhi, hw1, hw2, hw1_le]
    have hτ0 : S.τ a0 = a1 := S.eq_of_gt_half (by
      unfold NCSetup.U; dsimp [a1]; rw [S.hrig.1 a0 _ (Or.inr (le_trans (hLmo 1 2 (by omega)) hL2)),
        h0b.2.2.2.2.2.2.2 _ hL2]; linarith only [hv0_c1, hw1, hw2, hw1_le])
    have := congrArg Fin.val (S.hτ_bij.1 (hτ0.trans hτ1.symm)); dsimp [a0, a1] at this; omega
  · have hid2 := S.back_id (by omega : 3 ≤ m + 1) hkn hprev hLm
    have hR1 : ncR n 1 < S.c' 2 := by simpa [show 2 - 1 = 1 by omega] using hstep3 2 (by omega) (by omega)
    have hL2 : S.c' 2 < ncL n 2 := hprev 2 (by omega) (by omega); have hτ1 : S.τ a1 = a1 := (by
      have hne0 := S.tau1_ne0 hL2; have hne2 : S.τ a1 ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 (h.trans (hid2 2 (by omega) (by omega)).symm)); dsimp [a1] at this; omega
      have hR2 : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using hstep3 3 (by omega) (by omega)
      have hlt3 := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr1_ub hR2); change (S.τ a1).val < 3 at hlt3
      have h1 : (S.τ a1).val ≠ 0 := fun h => hne0 (Fin.ext h); have h2 : (S.τ a1).val ≠ 2 := fun h => hne2 (Fin.ext h)
      have ha1v : a1.val = 1 := rfl; exact Fin.ext (by rw [ha1v]; omega)); have hτ0 : S.τ a0 = a0 := by
      have hlt2 := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr0_ub hR1); change (S.τ a0).val < 2 at hlt2
      have hne1 : (S.τ a0).val ≠ 1 := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hτ1.symm)); dsimp [a0, a1] at this; omega
      have ha0v : a0.val = 0 := rfl; exact Fin.ext (by rw [ha0v]; omega)
    have hb2_ub : ncWinFrac n 2 (S.c' 2) ≤ ncW2 n / 2 + ncW1 n := by
      have hef0 := S.hef a0 a1; rw [hτ0] at hef0; dsimp [a0, a1] at hef0
      rw [S.hc0, (S.v a0).cdf_zero, sub_zero, S.hrig.1 a0 _ (Or.inr (le_trans (hLR 1).le hR1.le)),
        h0b.2.2.2.2.2.2.1 _ hR1.le hL2.le] at hef0; linarith only [hef0, hv0_c1]
    have hv1_2 : (S.v a1).cdf (S.c' 2) = 1/2 - 3 * ncW2 n / 4 + ncW1 n / 4 + ncWinFrac n 2 (S.c' 2) := by
      rw [S.hrig.1 a1 _ (Or.inr (le_trans (hLR 1).le hR1.le)), h1b.2.2.2.1 _ hR1.le hL2.le]
    have hv1_1 := (S.cdf_01 a1 (by omega : 1 ≤ n)).1; by_cases hm3 : m + 1 = 3
    · have hL3 : ncL n 3 ≤ S.c' 3 := by simpa [hm3] using hLm
      have hef1 := S.hef a1 ⟨2, by omega⟩; rw [hτ1] at hef1; dsimp [a1] at hef1
      rw [S.hrig.1 a1 _ (Or.inr (le_trans (hLmo 1 3 (by omega)) hL3)), h1b.2.2.2.2.2 _ hL3] at hef1
      linarith only [hef1, hv1_2, hv1_1, hb2_ub, hw1, hw2, hw1_le]
    · have hR2 : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using hstep3 3 (by omega) (by omega)
      have hL3 : S.c' 3 < ncL n 3 := hprev 3 (by omega) (by omega)
      have hdiff23 : ncWinFrac n 3 (S.c' 3) - ncWinFrac n 2 (S.c' 2) ≤ 3 * ncW1 n / 2 := by
        have hef1 := S.hef a1 ⟨2, by omega⟩; rw [hτ1] at hef1; dsimp [a1] at hef1
        rw [S.hrig.1 a1 _ (Or.inr (le_trans (hLmo 1 2 (by omega)) (le_trans (hLR 2).le hR2.le))),
          h1b.2.2.2.2.1 _ hR2.le hL3.le] at hef1; linarith only [hef1, hv1_2, hv1_1, hb2_ub, hw1, hw2]
      have htele : ∀ r : ℕ, 3 + r ≤ m → ncWinFrac n (3 + r) (S.c' (3 + r)) - ncWinFrac n (2 + r) (S.c' (2 + r)) ≤ 3 *
        ncW1 n / 2 ∧ ncWinFrac n (3 + r) (S.c' (3 + r)) ≤ ncW2 n / 2 + ncW1 n + ((r + 1 : ℕ) : ℚ) * (3 * ncW1 n / 2)
        := by
        intro r; induction r with
        | zero =>
          intro _; simp only [Nat.add_zero, zero_add, Nat.cast_one, one_mul]
          exact ⟨hdiff23, by linarith only [hb2_ub, hdiff23]⟩
        | succ r ihr =>
          intro hr; obtain ⟨hd_p, hb_p⟩ := ihr (by omega); set j := 2 + r
          have hcm := ncRigid_mid_cdf hn S.hrig j (by omega) (by omega)
          have hef_j := S.hef ⟨j, by omega⟩ ⟨j + 1, by omega⟩
          rw [hid2 j (by omega) (by omega)] at hef_j; dsimp at hef_j
          have hRj := hstep3 j (by omega) (by omega); have hLj := hprev j (by omega) (by omega)
          have hRj1 : ncR n j < S.c' (j + 1) := by
            simpa [show j + 1 - 1 = j by omega] using hstep3 (j + 1) (by omega) (by omega)
          have hLj1 := hprev (j + 1) (by omega) (by omega); have hRj2 : ncR n (j + 1) < S.c' (j + 2) := by
            simpa [show j + 2 - 1 = j + 1 by omega] using hstep3 (j + 2) (by omega) (by omega)
          have hLj2 := hprev (j + 2) (by omega) (by omega); have hv0 := hcm.2.1 _ hRj.le hLj.le
          have hv1 := hcm.2.2.2.2.1 _ hRj1.le hLj1.le; simp only [show ¬ j = n - 2 by omega, ↓reduceIte] at hv1
          have hv2 := (hcm.2.2.2.2.2.2 (by omega)).2.1 _ hRj2.le hLj2.le
          have hcast : ((r + 1 + 1 : ℕ) : ℚ) = ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
          rw [show j + 1 + 1 = j + 2 by omega] at hef_j; rw [show 3 + r = j + 1 by omega] at hd_p
          have hd_n : ncWinFrac n (j + 2) (S.c' (j + 2)) - ncWinFrac n (j + 1) (S.c' (j + 1)) ≤
              3 * ncW1 n / 2 := by linarith only [hef_j, hv0, hv1, hv2, hd_p]
          refine ⟨by simpa [show 3 + (r + 1) = j + 2 by omega,
            show 2 + (r + 1) = j + 1 by omega] using hd_n, ?_⟩
          rw [show 3 + (r + 1) = j + 2 by omega, hcast]
          rw [show 3 + r = j + 1 by omega] at hb_p; linarith only [hb_p, hd_n]
      obtain ⟨hd_m, hb_m⟩ := htele (m - 3) (by omega)
      rw [show 3 + (m - 3) = m by omega, show 2 + (m - 3) = m - 1 by omega] at hd_m
      rw [show 3 + (m - 3) = m by omega] at hb_m; have hcm := ncRigid_mid_cdf hn S.hrig (m - 1) (by omega) (by omega)
      have hef_m1 := S.hef ⟨m - 1, by omega⟩ ⟨m, by omega⟩
      rw [hid2 (m - 1) (by omega) (by omega)] at hef_m1; dsimp at hef_m1; rw [show m - 1 + 1 = m by omega] at hef_m1
      have hRm2 : ncR n (m - 2) < S.c' (m - 1) := by
        simpa [show m - 1 - 1 = m - 2 by omega] using hstep3 (m - 1) (by omega) (by omega)
      have hv0 := hcm.2.1 _ (by simpa [show m - 1 - 1 = m - 2 by omega] using hRm2.le)
        (hprev (m - 1) (by omega) (by omega)).le; have hv1 := hcm.2.2.2.2.1 _ (hstep3 m (by omega) (by omega)).le
        (by simpa [show m - 1 + 1 = m by omega] using (hprev m (by omega) (by omega)).le)
      simp only [show ¬ m - 1 = n - 2 by omega, show m - 1 + 1 = m by omega, ↓reduceIte] at hv1
      have hv2 := (hcm.2.2.2.2.2.2 (by omega)).2.2 _ (by simpa [show m - 1 + 2 = m + 1 by omega] using hLm)
      have hbn : ((m - 3 + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : m - 3 + 1 ≤ n)
      nlinarith only [hd_m, hb_m, hef_m1, hv0, hv1, hv2, hbn, hnw1, hw1, hw2, hw1_le]
private theorem NCSetup.step4_sub2_tau {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (_hm_ge : 1 ≤ m) (hkn : m +
    1 ≤ n - 1) (hprev : ∀ j : ℕ, 2 ≤ j → j < m + 1 → S.c' j < ncL n j) (hLm : ncL n (m + 1) ≤ S.c' (m + 1)) (hc1_lt :
    ncL n 1 ≤ S.c' 1) : S.τ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧ S.U ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 1/2 - ncW2 n
    / 4 + ncW1 n / 4 := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨hr0_ub, _, hr1_ub, _, _⟩ := S.support; have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl
  have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl; have hn2b := ncBaseline_cdf_n2 hn ⟨n - 2, by omega⟩ rfl
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl; have hstep3 := S.step3; let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩; let an1 : Fin n := ⟨n - 1, by omega⟩; change S.c' (S.τ a0).val < ncR n 1 at hr0_ub
  change S.c' (S.τ a1).val < ncR n 2 at hr1_ub
  have hv1_L2 : (S.v a1).cdf (ncL n 2) = 1/2 + ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 2 (by omega))), h1b.2.2.2.1 _ (hRL 1).le (le_refl _), ncWinFrac_at_L hn]; ring
  have hvn1_Ln1 : (S.v an1).cdf (ncL n (n - 1)) = 1/2 + 3 * ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 (n - 1) (by omega)))]; exact hn1b.2.2.2.2.2.2.1
  have hc1_ltR2 : S.c' 1 < ncR n 2 := by
    by_cases h0 : 1 ≤ (S.τ a0).val
    · exact lt_of_le_of_lt (S.c_mono h0 (by omega)) (lt_of_lt_of_le hr0_ub (hRmo 1 2 (by omega)))
    · have h1 : 1 ≤ (S.τ a1).val := (by
        by_contra hlt; push Not at hlt
        have := congrArg Fin.val (S.hτ_bij.1 (Fin.ext (by omega : (S.τ a0).val = (S.τ a1).val)))
        dsimp [a0, a1] at this; omega); exact lt_of_le_of_lt (S.c_mono h1 (by omega)) hr1_ub
  have hUn1_0 : S.U an1 a0 = 1/2 - ncW2 n / 4 + ncW1 n / 4 := (by
    unfold NCSetup.U; dsimp [a0, an1]; rw [S.hc0, (S.v _).cdf_zero, sub_zero, S.hrig.1 an1 _ (Or.inr hc1_lt),
      hn1b.2.2.2.2.1 _ hc1_lt (le_trans hc1_ltR2.le (hRmo 2 (n - 2) (by omega)))]); have hτn1_ne0 : S.τ an1 ≠ a0 := by
    intro hEq0; have hR1 : ncR n 1 < S.c' 2 := (by simpa [show 2 - 1 = 1 by omega] using hstep3 2 (by omega) (by omega))
    have hR2 : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using hstep3 3 (by omega) (by omega)
    have hτ0 : S.τ a0 = a1 := (by
      have hlt2 := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr0_ub hR1); have hne0 : (S.τ a0).val ≠ 0 := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hEq0.symm)); dsimp [a0, an1] at this; omega
      have ha1v : a1.val = 1 := rfl; exact Fin.ext (by rw [ha1v]; omega)); have hτ1 : S.τ a1 = ⟨2, by omega⟩ := by
      have hlt3 := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr1_ub hR2); have hne0 : (S.τ a1).val ≠ 0 := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hEq0.symm)); dsimp [a1, an1] at this; omega
      have hne1 : (S.τ a1).val ≠ 1 := fun h => by
        have := congrArg Fin.val (S.hτ_bij.1 ((Fin.ext h).trans hτ0.symm)); dsimp [a0, a1] at this; omega
      exact Fin.ext (by dsimp; omega)
    by_cases hm2 : m + 1 = 2
    · have hL2 : ncL n 2 ≤ S.c' 2 := by simpa [hm2] using hLm
      have hc1_ltR1 : S.c' 1 < ncR n 1 := by rw [hτ0] at hr0_ub; exact hr0_ub
      have hv0_le : (S.v a0).cdf (S.c' 1) ≤ 1/2 := by
        have hef0 := S.hef a0 a0; rw [hτ0] at hef0; dsimp [a0, a1] at hef0
        rw [S.hc0, (S.v a0).cdf_zero, sub_zero] at hef0
        have hc01 := (S.cdf_01 a0 (by omega : 2 ≤ n)).2; linarith only [hef0, hc01]
      have hv1_le : (S.v a1).cdf (S.c' 1) ≤ ncW2 n / 4 + ncW1 n / 2 := by
        rw [S.hrig.1 a0 _ (Or.inr hc1_lt), h0b.2.2.2.2.2.1 _ hc1_lt hc1_ltR1.le] at hv0_le
        rw [S.hrig.1 a1 _ (Or.inr hc1_lt), h1b.2.2.1 _ hc1_lt hc1_ltR1.le]
        have ht0 : 0 ≤ (S.c' 1 - ncL n 1) / (ncR n 1 - ncL n 1) :=
          div_nonneg (sub_nonneg.mpr hc1_lt) (sub_pos.mpr (hLR 1)).le
        generalize (S.c' 1 - ncL n 1) / (ncR n 1 - ncL n 1) = t at hv0_le ht0 ⊢; nlinarith only [hv0_le, ht0, hw1, hw2]
      have hef1 := S.hef a1 a1; rw [hτ1] at hef1; dsimp [a1] at hef1
      have hc2 := (S.v a1).mono _ _ (by rw [← hL0]; exact hLmo 0 2 (by omega)) hL2 (S.c_bounds (by omega)).2
      have hc3 := (S.cdf_01 a1 (by omega : 3 ≤ n)).2; linarith only [hef1, hv1_le, hv1_L2, hc2, hc3, hw1, hw2, hw1_le]
    · have hτ2 := S.back_id (by omega : 3 ≤ m + 1) hkn hprev hLm 2 (by omega) (by omega)
      have := congrArg Fin.val (S.hτ_bij.1 (hτ1.trans hτ2.symm)); dsimp [a1] at this; omega
  have hτn1_ge1 : 1 ≤ (S.τ an1).val := by have : (S.τ an1).val ≠ 0 := fun h => hτn1_ne0 (Fin.ext h); omega
  have hL1_n1 : (S.v an1).cdf (ncL n 1) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 an1 _ (Or.inr (le_refl _)), hn1b.2.2.2.2.1 _ (le_refl _)
      (le_trans (hLmo 1 (n - 2) (by omega)) (hLR _).le)]
  have hvn1_p1 : 1 - ncW2 n / 2 + ncW1 n / 2 ≤ (S.v an1).cdf (S.c' ((S.τ an1).val + 1)) := by
    have hlo := (S.v an1).mono _ _ (by rw [← hL0]; exact hLmo 0 1 (by omega))
      (le_trans hc1_lt (S.c_mono hτn1_ge1 (by omega))) (S.c_bounds (by omega)).2
    have hef0 := S.hef an1 a0; unfold NCSetup.U at hUn1_0; linarith only [hlo, hL1_n1, hef0, hUn1_0]
  refine ⟨?_, hUn1_0⟩; by_contra hne; have hp_lt : (S.τ an1).val + 1 ≤ n - 1 := by
    have := (S.τ an1).isLt; have : (S.τ an1).val ≠ n - 1 := fun h => hne (Fin.ext h); omega
  have hLn1_lt : ncL n (n - 1) < S.c' ((S.τ an1).val + 1) := (by
    by_contra hle; push Not at hle
    have hm := (S.v an1).mono _ _ (S.c_bounds (by omega)).1 hle (by rw [← hRn1]; exact (hLR _).le)
    linarith only [hm, hvn1_Ln1, hvn1_p1, hw1, hw2, (ncW_bounds hn).2.2.2.1]); refine S.no_small an1 (fun i => ?_)
  unfold NCSetup.U; dsimp [an1]; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v i).cdf_one]
  have hm_c := (S.v i).mono _ _ (S.c_bounds (by omega)).1 (S.c_mono hp_lt (by omega)) (S.c_bounds (by omega)).2
  by_cases hin1 : i.val = n - 1
  · have : i = an1 := Fin.ext hin1; rw [this] at hm_c ⊢; linarith only [hm_c, hvn1_p1, hw1, hw2]
  · by_cases hin2 : i.val = n - 2
    · have : i = ⟨n - 2, by omega⟩ := Fin.ext hin2; rw [this] at hm_c ⊢
      rw [S.hrig.1 an1 _ (Or.inr (le_trans (hLmo 1 (n - 1) (by omega)) hLn1_lt.le)),
        hn1b.2.2.2.2.2.2.2 _ hLn1_lt.le (S.c_bounds (by omega)).2] at hvn1_p1
      rw [S.hrig.2 ⟨n - 2, by omega⟩ (by omega) (le_refl _),
        hn2b.2.2.2.2 _ hLn1_lt.le (S.c_bounds (by omega)).2] at hm_c
      have ht0 : 0 ≤ (S.c' ((S.τ an1).val + 1) - ncL n (n - 1)) / (1 - ncL n (n - 1)) :=
        div_nonneg (sub_nonneg.mpr hLn1_lt.le) (sub_pos.mpr (by rw [← hRn1]; exact hLR (n - 1))).le
      have ht1 : (S.c' ((S.τ an1).val + 1) - ncL n (n - 1)) / (1 - ncL n (n - 1)) ≤ 1 := (div_le_one (sub_pos.mpr (by
        rw [← hRn1]; exact hLR (n - 1)))).mpr (by linarith [(S.c_bounds (by omega : (S.τ an1).val + 1 ≤ n)).2])
      generalize (S.c' ((S.τ an1).val + 1) - ncL n (n - 1)) / (1 - ncL n (n - 1)) = t
        at hvn1_p1 hm_c ht0 ht1; nlinarith only [hvn1_p1, hm_c, ht0, ht1, hw1, hw2, hw2_le]
    · have hgeL : ncL n (i.val + 2) ≤ S.c' ((S.τ an1).val + 1) :=
        le_trans (hLmo (i.val + 2) (n - 1) (by omega)) hLn1_lt.le
      have h1eq : (S.v i).cdf (S.c' ((S.τ an1).val + 1)) = 1 := (by
        by_cases hi0 : i.val = 0
        · have : i = a0 := Fin.ext hi0
          rw [this, S.hrig.1 a0 _ (Or.inr (le_trans (hLmo 1 (n - 1) (by omega)) hLn1_lt.le))]
          exact h0b.2.2.2.2.2.2.2 _ (by simpa [hi0] using hgeL)
        · by_cases hi1 : i.val = 1
          · have : i = a1 := Fin.ext hi1
            rw [this, S.hrig.1 a1 _ (Or.inr (le_trans (hLmo 1 (n - 1) (by omega)) hLn1_lt.le))]
            exact h1b.2.2.2.2.2 _ (by simpa [hi1] using hgeL)
          · have hcm := ncRigid_mid_cdf hn S.hrig i.val (by omega) (by omega)
            have : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl; rw [this] at hcm
            exact (hcm.2.2.2.2.2.2 (by omega)).2.2 _ hgeL); linarith only [hm_c, h1eq, hw2]
private theorem NCSetup.step4_sub2 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) {m : ℕ} (hm_ge : 1 ≤ m) (hkn : m + 1 ≤ n
    - 1) (hprev : ∀ j : ℕ, 2 ≤ j → j < m + 1 → S.c' j < ncL n j) (hLm : ncL n (m + 1) ≤ S.c' (m + 1)) (hc1_lt : ncL n
    1 ≤ S.c' 1) : False := by
  obtain ⟨hL0, hRn1, hLR, _, hLmo, hRmo, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, hw2_le, hw1_le⟩ := ncW_bounds hn
  obtain ⟨_, _, _, hrmid_lb, _⟩ := S.support; have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl
  have hstep3 := S.step3; let a0 : Fin n := ⟨0, by omega⟩; let an1 : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨hτn1_eq, hUn1_0⟩ := S.step4_sub2_tau hm_ge hkn hprev hLm hc1_lt
  have hvn1_Ln1 : (S.v an1).cdf (ncL n (n - 1)) = 1/2 + 3 * ncW2 n / 4 + ncW1 n / 4 := by
    rw [S.hrig.1 _ _ (Or.inr (hLmo 1 (n - 1) (by omega)))]; exact hn1b.2.2.2.2.2.2.1
  have hcn1_lt : S.c' (n - 1) < ncL n (n - 1) := (by
    have hef0 := S.hef an1 a0; rw [hτn1_eq] at hef0; unfold NCSetup.U at hUn1_0
    dsimp [an1] at hef0; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v an1).cdf_one] at hef0
    by_contra hge; push Not at hge
    have hm := (S.v an1).mono _ _ (by rw [← hL0]; exact hLmo 0 (n - 1) (by omega)) hge (S.c_bounds (by omega)).2
    linarith only [hef0, hUn1_0, hm, hvn1_Ln1, hw1, hw2]); have hRn2_lt : ncR n (n - 2) < S.c' (n - 1) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using hstep3 (n - 1) (by omega) (le_refl _)
  have hbn1_ub : ncWinFrac n (n - 1) (S.c' (n - 1)) ≤ ncW2 n / 2 - ncW1 n / 2 := by
    have hef0 := S.hef an1 a0; rw [hτn1_eq] at hef0; unfold NCSetup.U at hUn1_0
    dsimp [an1] at hef0; rw [show n - 1 + 1 = n by omega, S.hcn, (S.v an1).cdf_one,
      S.hrig.1 an1 _ (Or.inr (le_trans (hLmo 1 (n - 2) (by omega)) (le_trans (hLR _).le hRn2_lt.le))),
      hn1b.2.2.2.2.2.1 _ hRn2_lt.le hcn1_lt.le] at hef0; linarith only [hef0, hUn1_0]
  have hdown4 : ∀ d : ℕ, d ≤ n - 3 → S.c' (n - 1 - d) < ncL n (n - 1 - d) ∧ (∀ (j : ℕ), n - 1 - d ≤ j → (hj : j ≤ n
    - 1) → S.τ ⟨j, by omega⟩ = ⟨j, by omega⟩) ∧ ncWinFrac n (n - 1 - d) (S.c' (n - 1 - d)) ≤ ncW2 n / 2 - ((n - (n - 1
    - d) : ℕ) : ℚ) * (ncW1 n / 2) ∧ (n - 1 - d < n - 1 → S.c' (n - 1 - d + 1) < ncL n (n - 1 - d + 1) ∧ ncW1 n / 2 ≤
    ncWinFrac n (n - 1 - d + 1) (S.c' (n - 1 - d + 1)) - ncWinFrac n (n - 1 - d) (S.c' (n - 1 - d))) := by
    intro d; induction d with
    | zero =>
      intro _
      refine ⟨(by simpa using hcn1_lt), (fun j hj1 hj2 => by
        have hjeq : j = n - 1 := (by omega); subst hjeq; exact hτn1_eq), ?_, (fun h => by omega)⟩
      simp only [Nat.sub_zero, show n - (n - 1) = 1 by omega, Nat.cast_one, one_mul]; exact hbn1_ub
    | succ d ih =>
      intro hd; obtain ⟨hLk_lt, hτ_ge, hbk_ub, hdiff_k⟩ := ih (by omega)
      set k := n - 1 - d with hk_def; have hRk_lt := hstep3 k (by omega) (by omega); let ak : Fin n := ⟨k - 1, by omega⟩
      have hcm := ncRigid_mid_cdf hn S.hrig (k - 1) (by omega) (by omega)
      have hvk : (S.v ak).cdf (S.c' k) = (if k - 1 = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) + ncWinFrac n k
        (S.c' k) := by
        have h := hcm.2.2.2.2.1 (S.c' k) hRk_lt.le (by simpa [show k - 1 + 1 = k by omega] using hLk_lt.le)
        simpa [show k - 1 + 1 = k by omega] using h
      have hak_v : ak.val = k - 1 := rfl; have hUk_lb : (if k - 1 = n - 2 then 1/2 - ncW2 n / 4 else 1/2 - ncW2 n / 2) +
          ncW1 n / 2 ≤ S.U ak ⟨k, by omega⟩ := (by
        unfold NCSetup.U; dsimp only; by_cases hkn1 : k = n - 1
        · simp only [show k - 1 = n - 2 by omega, ↓reduceIte] at hvk ⊢
          rw [show k + 1 = n by omega, S.hcn, (S.v ak).cdf_one]
          simp only [show n - k = 1 by omega, Nat.cast_one, one_mul] at hbk_ub; linarith only [hvk, hbk_ub]
        · simp only [show ¬ k - 1 = n - 2 by omega, ↓reduceIte] at hvk ⊢; obtain ⟨hLk1, hdk⟩ := hdiff_k (by omega)
          have hRk1 : ncR n k < S.c' (k + 1) := by
            simpa [show k + 1 - 1 = k by omega] using hstep3 (k + 1) (by omega) (by omega)
          have hvk1 := (hcm.2.2.2.2.2.2 (by omega)).2.1 (S.c' (k + 1)) (by simpa [show k - 1 + 1 = k by omega] using
            hRk1.le) (by simpa [show k - 1 + 2 = k + 1 by omega] using hLk1.le)
          change (S.v ak).cdf (S.c' (k + 1)) = _ at hvk1; rw [show k - 1 + 2 = k + 1 by omega] at hvk1
          linarith only [hvk, hvk1, hdk]); have hLk1_lt : S.c' (k - 1) < ncL n (k - 1) := by
        by_contra hge; push Not at hge; have hleR : S.c' (k - 1) ≤ ncR n (k - 1) := (by
          by_contra hgtR; push Not at hgtR; exact S.no_in_win (by omega : 2 ≤ k) (by omega) ⟨k - 1, by omega⟩ hgtR.le
            (by simpa [show k - 1 + 1 = k by omega] using hLk_lt.le)); have hτ_le : (S.τ ak).val ≤ k - 1 := by
          by_contra hgt; push Not at hgt
          have := congrArg Fin.val (S.hτ_bij.1 (hτ_ge (S.τ ak).val (by omega) (by omega)).symm)
          dsimp only at this; rw [hak_v] at this; omega
        have hef_k := S.hef ak ⟨k, by omega⟩; unfold NCSetup.U at hUk_lb; dsimp only at hef_k hUk_lb
        by_cases hτ_eq : (S.τ ak).val = k - 1
        · rw [hτ_eq, show k - 1 + 1 = k by omega] at hef_k
          have hvk1 := (S.v ak).mono _ _ (by rw [← hL0]; exact hLmo 0 _ (Nat.zero_le _)) hge (S.c_bounds (by omega)).2
          have hLv : (S.v ak).cdf (ncL n (k - 1)) = ncW2 n := hcm.2.2.1
          have hnn : (0 : ℚ) ≤ ((n - k : ℕ) : ℚ) * (ncW1 n / 2) := by positivity
          split_ifs at hvk hUk_lb <;> linarith only [hef_k, hUk_lb, hvk, hvk1, hLv, hbk_ub, hnn, hw1, hw2]
        · have hhi := (S.v ak).mono _ _ (S.c_bounds (by omega)).1 (le_trans (S.c_mono (by omega : (S.τ ak).val + 1 ≤ k
            - 1) (by omega)) hleR) (by rw [← hRn1]; exact hRmo _ _ (by omega))
          have hRval := hcm.2.2.2.1; change (S.v ak).cdf (ncR n (k - 1)) = _ at hRval
          have hlo := (S.cdf_01 ak (by omega : (S.τ ak).val ≤ n)).1
          split_ifs at hRval hUk_lb <;> linarith only [hef_k, hUk_lb, hhi, hRval, hlo, hw1]
      have hτak : S.τ ak = ak := (by
        have hge : k - 1 ≤ (S.τ ak).val := (by
          have := S.lt_of_c_lt (by omega) (by omega) (lt_trans hLk1_lt (hrmid_lb (k - 1) (by omega) (by omega)))
          dsimp only [ak]; omega); have hle : (S.τ ak).val ≤ k - 1 := by
          by_contra hgt; push Not at hgt
          have := congrArg Fin.val (S.hτ_bij.1 (hτ_ge (S.τ ak).val (by omega) (by omega)).symm)
          dsimp only at this; rw [hak_v] at this; omega
        exact Fin.ext (by rw [hak_v]; omega)); have hRk2 : ncR n (k - 2) < S.c' (k - 1) := by
        simpa [show k - 1 - 1 = k - 2 by omega] using hstep3 (k - 1) (by omega) (by omega)
      have hv_prev := hcm.2.1 (S.c' (k - 1)) (by simpa [show k - 1 - 1 = k - 2 by omega] using hRk2.le) hLk1_lt.le
      change (S.v ak).cdf (S.c' (k - 1)) = _ at hv_prev
      have hdiff_new : ncW1 n / 2 ≤ ncWinFrac n k (S.c' k) - ncWinFrac n (k - 1) (S.c' (k - 1)) := by
        have hef_k := S.hef ak ⟨k, by omega⟩; rw [hτak] at hef_k; have heq_ak : ak.val = k - 1 := rfl
        rw [heq_ak, show k - 1 + 1 = k by omega] at hef_k; unfold NCSetup.U at hUk_lb; dsimp only at hef_k hUk_lb
        split_ifs at hvk hUk_lb <;> linarith only [hef_k, hUk_lb, hvk, hv_prev]
      have hsub : ((n - (k - 1) : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by
        rw [show n - (k - 1) = (n - k) + 1 by omega]; push_cast; ring
      rw [show n - 1 - (d + 1) = k - 1 by omega]; refine ⟨hLk1_lt, (fun j hj1 hj2 => by
        by_cases hjeq : j = k - 1
        · subst hjeq; exact hτak
        · exact hτ_ge j (by omega) hj2), (by rw [hsub]; linarith only [hbk_ub, hdiff_new]),
        (fun _ => ⟨by simpa [show k - 1 + 1 = k by omega] using hLk_lt,
          by simpa [show k - 1 + 1 = k by omega] using hdiff_new⟩)⟩
  obtain ⟨hLm_lt, _, _, _⟩ := hdown4 (n - 1 - (m + 1)) (by omega)
  rw [show n - 1 - (n - 1 - (m + 1)) = m + 1 by omega] at hLm_lt; linarith only [hLm, hLm_lt]
private theorem NCSetup.step4 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) :
    ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → S.c' m < ncL n m := by
  have hup4 : ∀ m : ℕ, ∀ k : ℕ, 2 ≤ k → k ≤ m → k ≤ n - 1 → S.c' k < ncL n k := by
    intro m; induction m with
    | zero => intro k hk1 hk2 _; omega
    | succ m ih =>
      intro k hk1 hk2 hkn
      by_cases hle_m : k ≤ m
      · exact ih k hk1 hle_m hkn
      · have hkeq : k = m + 1 := (by omega); subst hkeq
        have hprev : ∀ j : ℕ, 2 ≤ j → j < m + 1 → S.c' j < ncL n j := fun j hj1 hj2 => ih j hj1 (by omega) (by omega)
        by_contra hLm; push Not at hLm; by_cases hc1_lt : S.c' 1 < ncL n 1
        · exact S.step4_sub1 (by omega) hkn hprev hLm hc1_lt
        · exact S.step4_sub2 (by omega) hkn hprev hLm (not_lt.mp hc1_lt)
  intro m hm1 hm2; exact hup4 (n - 1) m hm1 hm2 hm2
private theorem NCSetup.step5 {n : ℕ} {hn : 4 ≤ n} (S : NCSetup n hn) : (0 ≤ ncPsi1 n hn S.v (S.c' 1) ∧ ncPsi2 n hn
    S.v (S.c' 1) ≤ 0) ∨ (ncPsi1 n hn S.v (S.c' 1) ≤ 0 ∧ 0 ≤ ncPsi2 n hn S.v (S.c' 1)) := by
  obtain ⟨hL0, hRn1, hLR, hRL, hLmo, _, _⟩ := ncLR_props hn; obtain ⟨hw1, hw2, _, _, hw1_le⟩ := ncW_bounds hn
  obtain ⟨hr0_ub, _, hr1_ub, hrmid_lb, hrmid_ub⟩ := S.support; have hstep3 := S.step3; have hstep4 := S.step4
  have h0b := ncBaseline_cdf_0 hn ⟨0, by omega⟩ rfl; have h1b := ncBaseline_cdf_1 hn ⟨1, by omega⟩ rfl
  have hn1b := ncBaseline_cdf_n1 hn ⟨n - 1, by omega⟩ rfl
  let a0 : Fin n := ⟨0, by omega⟩; let a1 : Fin n := ⟨1, by omega⟩
  let an2 : Fin n := ⟨n - 2, by omega⟩; let an1 : Fin n := ⟨n - 1, by omega⟩
  have hR1 : ncR n 1 < S.c' 2 := by simpa [show 2 - 1 = 1 by omega] using hstep3 2 (by omega) (by omega)
  have hL2 : S.c' 2 < ncL n 2 := hstep4 2 (by omega) (by omega); have hτ1_ne0 := S.tau1_ne0 hL2
  have hτn1_ne1 : S.τ an1 ≠ a1 := by
    intro hEq1; have hc2_eq : (S.v an1).cdf (S.c' 2) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
      rw [S.hrig.1 an1 _ (Or.inr (le_trans (hLR 1).le hR1.le)), hn1b.2.2.2.2.1 _ (le_trans (hLR 1).le hR1.le) (le_trans
        hL2.le (le_trans (hLmo 2 (n - 2) (by omega)) (hLR _).le))]
    have hef_n1 := S.hef an1 a0; rw [hEq1] at hef_n1; dsimp [a0, a1] at hef_n1
    rw [S.hc0, (S.v an1).cdf_zero, sub_zero, hc2_eq] at hef_n1; have hc1_ltR0 : S.c' 1 < ncR n 0 := by
      by_contra hge; push Not at hge
      have := (S.v an1).mono _ _ (by rw [← hL0]; exact (hLR 0).le) hge (S.c_bounds (by omega)).2
      rw [S.hrig.1 an1 _ (Or.inl (le_refl _)), hn1b.2.2.1] at this; linarith
    have hv0_1 : (S.v a0).cdf (S.c' 1) ≤ 1/4 - ncW2 n / 8 + 3 * ncW1 n / 8 := (by
      rw [S.hrig.1 an1 _ (Or.inl hc1_ltR0.le), hn1b.1 _ (S.c_bounds (by omega)).1 hc1_ltR0.le] at hef_n1
      rw [S.hrig.1 a0 _ (Or.inl hc1_ltR0.le), h0b.1 _ (S.c_bounds (by omega)).1 hc1_ltR0.le]
      have ht1 : S.c' 1 / ncR n 0 ≤ 1 := (div_le_one (by rw [← hL0]; exact hLR 0)).mpr hc1_ltR0.le
      generalize S.c' 1 / ncR n 0 = t at hef_n1 ht1 ⊢; nlinarith); have hv0_2 : 1 - ncW2 n ≤ (S.v a0).cdf (S.c' 2) := by
      rw [S.hrig.1 a0 _ (Or.inr (le_trans (hLR 1).le hR1.le)), h0b.2.2.2.2.2.2.1 _ hR1.le hL2.le]
      linarith [(ncWinFrac_bounds hn hR1.le hL2.le).1]
    have hτ0 := S.eq_of_gt_half (i := a0) (k := a1) (by unfold NCSetup.U; dsimp [a1]; linarith)
    have := congrArg Fin.val (S.hτ_bij.1 (hτ0.trans hEq1.symm)); dsimp [a0, an1] at this; omega
  have hτ_adj : ∀ i : Fin n, (S.τ i).val = i.val ∨ (S.τ i).val = (i.val + 1) % n := by
    intro i; have hi_lt : i.val < n := i.isLt; by_cases hi0 : i.val = 0
    · have hi_eq : i = a0 := Fin.ext hi0; rw [hi0, hi_eq, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]
      have hlt := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr0_ub hR1); change (S.τ a0).val < 2 at hlt; omega
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = a1 := Fin.ext hi1; rw [hi1, hi_eq, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
        have hR2 : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using hstep3 3 (by omega) (by omega)
        have hlt := S.lt_of_c_lt (by omega) (by omega) (lt_trans hr1_ub hR2); change (S.τ a1).val < 3 at hlt
        have hne0 : (S.τ a1).val ≠ 0 := fun h => hτ1_ne0 (Fin.ext h); omega
      · by_cases hin1 : i.val = n - 1
        · have hi_eq : i = an1 := Fin.ext hin1; rw [hin1, hi_eq, show n - 1 + 1 = n by omega, Nat.mod_self]
          by_contra hnot; push Not at hnot
          have hge2 : 2 ≤ (S.τ an1).val := by have : (S.τ an1).val ≠ 1 := fun h => hτn1_ne1 (Fin.ext h); omega
          have hle_n2 : (S.τ an1).val + 1 ≤ n - 1 := by have := (S.τ an1).isLt; omega
          have hL1v : (S.v an1).cdf (ncL n 1) = 1/2 - ncW2 n / 4 + ncW1 n / 4 := by
            rw [S.hrig.1 an1 _ (Or.inr (le_refl _)), hn1b.2.2.2.2.1 _ (le_refl _)
              (le_trans (hLmo 1 (n - 2) (by omega)) (hLR _).le)]
          have hvn1_Ln1 : (S.v an1).cdf (ncL n (n - 1)) = 1/2 + 3 * ncW2 n / 4 + ncW1 n / 4 := by
            rw [S.hrig.1 an1 _ (Or.inr (hLmo 1 (n - 1) (by omega)))]; exact hn1b.2.2.2.2.2.2.1
          have hlo := (S.v an1).mono _ _ (by rw [← hL0]; exact hLmo 0 1 (by omega))
            (le_trans (hLR 1).le (lt_of_lt_of_le hR1 (S.c_mono hge2 (by omega))).le) (S.c_bounds (by omega)).2
          have hhi := (S.v an1).mono _ _ (S.c_bounds (by omega)).1 (lt_of_le_of_lt (S.c_mono hle_n2 (by omega)) (hstep4
            (n - 1) (by omega) (le_refl _))).le (by rw [← hRn1]; exact (hLR (n - 1)).le)
          have hp := S.prop an1; unfold NCSetup.U at hp; linarith
        · have heq_i : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          have hrm_lb := hrmid_lb i.val (by omega) (by omega); rw [heq_i] at hrm_lb
          have hge := S.lt_of_c_lt (by omega) (by omega) (lt_trans (hstep4 i.val (by omega) (by omega)) hrm_lb)
          rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]; by_cases hin2 : i.val = n - 2
          · have := (S.τ i).isLt; omega
          · have hrm_ub := hrmid_ub i.val (by omega) (by omega); rw [heq_i] at hrm_ub
            have hR2 : ncR n (i.val + 1) < S.c' (i.val + 2) := by
              simpa [show i.val + 2 - 1 = i.val + 1 by omega] using hstep3 (i.val + 2) (by omega) (by omega)
            have hlt := S.lt_of_c_lt (by omega) (by omega) (lt_trans hrm_ub hR2); omega
  let b : ℕ → ℚ := fun k => ncWinFrac n k (S.c' k); let D : ℕ → ℚ := fun k => 2 * b (k + 1) - b k - b (k + 2)
  have htele1 : ∀ r : ℕ, 2 + r ≤ n - 2 → (∑ j : Fin r, (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val))) + (((n -
    1 - (2 + r) : ℕ) : ℚ) * (2 * b (3 + r) - b (2 + r)) - ((n - 2 - (2 + r) : ℕ) : ℚ) * b (3 + r)) = ((n : ℚ) - 2)
    * b 3 - ((n : ℚ) - 3) * b 2 := by
    intro r; induction r with
    | zero =>
      intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.add_zero]
      have h1 : ((n - 1 - 2 : ℕ) : ℚ) = (n : ℚ) - 3 := by
        rw [show n - 1 - 2 = n - 3 by omega, Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      have h2 : ((n - 2 - 2 : ℕ) : ℚ) = (n : ℚ) - 4 := (by
        rw [show n - 2 - 2 = n - 4 by omega, Nat.cast_sub (by omega : 4 ≤ n)]; norm_num); rw [h1, h2]; ring
    | succ r ih =>
      intro hr; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (by omega); have hsum : (∑ j : Fin r, (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val))) =
          ((n : ℚ) - 2) * b 3 - ((n : ℚ) - 3) * b 2 -
            (((n - 1 - (2 + r) : ℕ) : ℚ) * (2 * b (3 + r) - b (2 + r)) -
              ((n - 2 - (2 + r) : ℕ) : ℚ) * b (3 + r)) := by linarith only [h1]
      have hDr : D (2 + r) = 2 * b (3 + r) - b (2 + r) - b (3 + (r + 1)) := by
        dsimp only [D]; rw [show 2 + r + 1 = 3 + r by omega, show 2 + r + 2 = 3 + (r + 1) by omega]
      have hc1 : ((n - 1 - (2 + r) : ℕ) : ℚ) = ((n - 2 - (2 + (r + 1)) : ℕ) : ℚ) + 2 := by
        rw [show n - 1 - (2 + r) = (n - 2 - (2 + (r + 1))) + 2 by omega]; push_cast; ring
      have hc2 : ((n - 2 - (2 + r) : ℕ) : ℚ) = ((n - 2 - (2 + (r + 1)) : ℕ) : ℚ) + 1 := by
        rw [show n - 2 - (2 + r) = (n - 2 - (2 + (r + 1))) + 1 by omega]; push_cast; ring
      have hc3 : ((n - 1 - (2 + (r + 1)) : ℕ) : ℚ) = ((n - 2 - (2 + (r + 1)) : ℕ) : ℚ) + 1 := by
        rw [show n - 1 - (2 + (r + 1)) = (n - 2 - (2 + (r + 1))) + 1 by omega]; push_cast; ring
      rw [hsum, hDr, hc1, hc2, hc3, show 2 + (r + 1) = 3 + r by omega]; ring
  have htele2 : ∀ r : ℕ, 2 + r ≤ n - 2 → (∑ j : Fin r, (((2 + j.val : ℕ) : ℚ) * D (2 + j.val))) + ((2 + r : ℕ) :
    ℚ) * (2 * b (3 + r) - b (2 + r)) = ((3 + r : ℕ) : ℚ) * b (3 + r) + b 3 - 2 * b 2 := by
    intro r; induction r with
    | zero => intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.add_zero]; push_cast; ring
    | succ r ih =>
      intro hr; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (by omega); have hsum : (∑ j : Fin r, (((2 + j.val : ℕ) : ℚ) * D (2 + j.val))) =
          ((3 + r : ℕ) : ℚ) * b (3 + r) + b 3 - 2 * b 2 -
            ((2 + r : ℕ) : ℚ) * (2 * b (3 + r) - b (2 + r)) := by linarith only [h1]
      have hDr : D (2 + r) = 2 * b (3 + r) - b (2 + r) - b (3 + (r + 1)) := by
        dsimp only [D]; rw [show 2 + r + 1 = 3 + r by omega, show 2 + r + 2 = 3 + (r + 1) by omega]
      have hc1 : ((3 + (r + 1) : ℕ) : ℚ) = ((2 + r : ℕ) : ℚ) + 2 := by push_cast; ring
      have hc2 : ((3 + r : ℕ) : ℚ) = ((2 + r : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hsum, hDr, show 2 + (r + 1) = 3 + r by omega, hc1, hc2]; ring
  have hT1 := htele1 (n - 4) (by omega); have hT2 := htele2 (n - 4) (by omega)
  rw [show 2 + (n - 4) = n - 2 by omega, show 3 + (n - 4) = n - 1 by omega,
    show n - 1 - (n - 2) = 1 by omega, show n - 2 - (n - 2) = 0 by omega] at hT1
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hT1
  have hc_n2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hc_n1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [show 2 + (n - 4) = n - 2 by omega, show 3 + (n - 4) = n - 1 by omega,
    hc_n2, hc_n1] at hT2
  have hU0 : S.U a0 a0 - S.U a0 a1 = 2 * ((S.v a0).cdf (S.c' 1) - ncActiveBase n 0) - b 2 + ncW2 n / 2 - ncW1 n := by
    unfold NCSetup.U ncActiveBase; dsimp [a0, a1, b]
    rw [S.hc0, (S.v a0).cdf_zero, sub_zero, S.hrig.1 a0 _ (Or.inr (le_trans (hLR 1).le hR1.le)),
      h0b.2.2.2.2.2.2.1 _ hR1.le hL2.le]; ring
  have hU1 : S.U a1 a1 - S.U a1 ⟨2, by omega⟩ = -(S.v a1).cdf (S.c' 1) + 2 * b 2 - b 3 - ncW2 n / 2 + ncW1 n / 2 := by
    unfold NCSetup.U; dsimp [a1, b]
    have hR2 : ncR n 2 < S.c' 3 := by simpa [show 3 - 1 = 2 by omega] using hstep3 3 (by omega) (by omega)
    have hL3 := hstep4 3 (by omega) (by omega)
    rw [S.hrig.1 a1 _ (Or.inr (le_trans (hLR 1).le hR1.le)), h1b.2.2.2.1 _ hR1.le hL2.le, S.hrig.1 a1 _ (Or.inr
      (le_trans (hLmo 1 2 (by omega)) (le_trans (hLR 2).le hR2.le))), h1b.2.2.2.2.1 _ hR2.le hL3.le]; ring
  have hUmid : ∀ (k : ℕ) (_hk1 : 2 ≤ k) (_hk2 : k ≤ n - 3),
      S.U ⟨k, by omega⟩ ⟨k, by omega⟩ - S.U ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = D k := (by
    intro k hk1 hk2; unfold NCSetup.U; dsimp [D, b]; have hcm := ncRigid_mid_cdf hn S.hrig k hk1 (by omega)
    have hRk := hstep3 k hk1 (by omega); have hLk := hstep4 k hk1 (by omega); have hRk1 : ncR n k < S.c' (k + 1) := by
      simpa [show k + 1 - 1 = k by omega] using hstep3 (k + 1) (by omega) (by omega)
    have hLk1 := hstep4 (k + 1) (by omega) (by omega); have hRk2 : ncR n (k + 1) < S.c' (k + 2) := by
      simpa [show k + 2 - 1 = k + 1 by omega] using hstep3 (k + 2) (by omega) (by omega)
    have hLk2 := hstep4 (k + 2) (by omega) (by omega)
    rw [hcm.2.1 _ hRk.le hLk.le, hcm.2.2.2.2.1 _ hRk1.le hLk1.le, (hcm.2.2.2.2.2.2 hk2).2.1 _ hRk2.le hLk2.le]
    simp only [show ¬ k = n - 2 by omega, ↓reduceIte]; ring); have hRn2 : ncR n (n - 2) < S.c' (n - 1) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using hstep3 (n - 1) (by omega) (le_refl _)
  have hLn1 := hstep4 (n - 1) (by omega) (le_refl _)
  have hUn2 : S.U an2 an2 - S.U an2 an1 = 2 * b (n - 1) - b (n - 2) - ncW2 n / 2 := (by
    unfold NCSetup.U; dsimp [an2, an1, b]
    rw [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega, S.hcn, (S.v _).cdf_one]
    have hcm := ncRigid_mid_cdf hn S.hrig (n - 2) (by omega) (le_refl _); have hRn3 : ncR n (n - 3) < S.c' (n - 2) := by
      simpa [show n - 2 - 1 = n - 3 by omega] using hstep3 (n - 2) (by omega) (by omega)
    rw [hcm.2.1 _ (by simpa [show n - 2 - 1 = n - 3 by omega] using hRn3.le) (hstep4 (n - 2) (by omega) (by omega)).le,
      hcm.2.2.2.2.1 _ hRn2.le (by simpa [show n - 2 + 1 = n - 1 by omega] using hLn1.le)]
    simp only [show n - 2 + 1 = n - 1 by omega, ↓reduceIte]; ring); have hUn1 : S.U an1 an1 - S.U an1 a0 =
      ncW2 n / 2 + ncW1 n / 2 - b (n - 1) - ((S.v an1).cdf (S.c' 1) - ncActiveBase n 2) := by
    unfold NCSetup.U ncActiveBase; dsimp [an1, a0, b]
    rw [show n - 1 + 1 = n by omega, S.hcn, S.hc0, (S.v an1).cdf_one, (S.v an1).cdf_zero, sub_zero,
      S.hrig.1 an1 _ (Or.inr (le_trans (hLmo 1 (n - 2) (by omega)) (le_trans (hLR _).le hRn2.le))),
      hn1b.2.2.2.2.2.1 _ hRn2.le hLn1.le]; ring
  have hS1 : (∑ j : Fin (n - 4), (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val))) =
      ((n : ℚ) - 2) * b 3 - ((n : ℚ) - 3) * b 2 - (2 * b (n - 1) - b (n - 2)) := by linarith only [hT1]
  have hPsi1_id : ncPsi1 n hn S.v (S.c' 1) = ((n : ℚ) - 1) * (S.U a0 a0 - S.U a0 a1) + ((n : ℚ) - 2) * (S.U a1 a1 - S.U
    a1 ⟨2, by omega⟩) + (∑ j : Fin (n - 4), (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val))) + (S.U an2 an2 - S.U
    an2 an1) := by
    unfold ncPsi1; change 2 * ((n : ℚ) - 1) * ((S.v a0).cdf (S.c' 1) - ncActiveBase n 0) -
      ((n : ℚ) - 2) * (S.v a1).cdf (S.c' 1) - (n : ℚ) * ncW1 n / 2 = _; rw [hU0, hU1, hS1, hUn2]; ring
  have hS2 : (∑ j : Fin (n - 4), (((2 + j.val : ℕ) : ℚ) * D (2 + j.val))) =
      ((n : ℚ) - 1) * b (n - 1) + b 3 - 2 * b 2 - ((n : ℚ) - 2) * (2 * b (n - 1) - b (n - 2)) := by linarith only [hT2]
  have hPsi2_id : ncPsi2 n hn S.v (S.c' 1) = -((S.U a1 a1 - S.U a1 ⟨2, by omega⟩) + (∑ j : Fin (n - 4), (((2 + j.val :
    ℕ) : ℚ) * D (2 + j.val))) + ((n : ℚ) - 2) * (S.U an2 an2 - S.U an2 an1) + ((n : ℚ) - 1) * (S.U an1 an1 - S.U an1
    a0)) := (by
    unfold ncPsi2; change (S.v a1).cdf (S.c' 1) +
      ((n : ℚ) - 1) * ((S.v an1).cdf (S.c' 1) - ncActiveBase n 2) - (n : ℚ) * ncW1 n / 2 = _
    rw [hU1, hS2, hUn2, hUn1]; ring); have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn); have h0c := hτ_adj a0
  rw [show a0.val = 0 by rfl, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at h0c; rcases h0c with hA0 | hB0
  · left; have hA : ∀ k : ℕ, (hk : k < n) → (S.τ ⟨k, hk⟩).val = k := by
      intro k; induction k with
      | zero => intro _; exact hA0
      | succ k ih =>
        intro hk; rcases hτ_adj ⟨k + 1, hk⟩ with h1 | h2; · exact h1
        exfalso; have hch : ∀ (d : ℕ) (hd : k + 1 + d < n), (S.τ ⟨k + 1 + d, hd⟩).val = (k + 1 + d + 1) % n := (by
          intro d; induction d with
          | zero => intro _; simpa using h2
          | succ d ihd =>
            intro hd; have hp := ihd (by omega)
            rcases hτ_adj ⟨k + 1 + (d + 1), hd⟩ with h1' | h2'
            · rw [Nat.mod_eq_of_lt (by omega : k + 1 + d + 1 < n)] at hp
              have := congrArg Fin.val (S.hτ_bij.1 (Fin.ext (hp.trans h1'.symm))); dsimp at this; omega
            · exact h2'); have hl := hch (n - 1 - (k + 1)) (by omega)
        have hidx : (⟨k + 1 + (n - 1 - (k + 1)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hl' : (S.τ ⟨n - 1, by omega⟩).val = 0 := by
          rw [← hidx, hl, show k + 1 + (n - 1 - (k + 1)) + 1 = n by omega, Nat.mod_self]
        have := congrArg Fin.val (S.hτ_bij.1 (Fin.ext (hl'.trans hA0.symm))); dsimp [a0] at this; omega
    have h0_nn : 0 ≤ S.U a0 a0 - S.U a0 a1 := by
      have h := S.hef a0 a1; rw [show S.τ a0 = a0 from Fin.ext (hA 0 (by omega))] at h; unfold NCSetup.U; linarith
    have h1_nn : 0 ≤ S.U a1 a1 - S.U a1 ⟨2, by omega⟩ := by
      have h := S.hef a1 ⟨2, by omega⟩; unfold NCSetup.U
      rw [show S.τ a1 = a1 from Fin.ext (hA 1 (by omega))] at h; linarith
    have hD_nn : ∀ j : Fin (n - 4), 0 ≤ D (2 + j.val) := fun j => by
      have hj_lt := j.isLt; rw [← hUmid (2 + j.val) (by omega) (by omega)]
      have h := S.hef ⟨2 + j.val, by omega⟩ ⟨2 + j.val + 1, by omega⟩
      rw [show S.τ ⟨2 + j.val, by omega⟩ = ⟨2 + j.val, by omega⟩ from Fin.ext (hA _ (by omega))] at h
      unfold NCSetup.U; linarith
    have hn2_nn : 0 ≤ S.U an2 an2 - S.U an2 an1 := by
      have h := S.hef an2 an1; unfold NCSetup.U
      rw [show S.τ an2 = an2 from Fin.ext (hA (n - 2) (by omega))] at h; linarith
    have hn1_nn : 0 ≤ S.U an1 an1 - S.U an1 a0 := by
      have h := S.hef an1 a0; unfold NCSetup.U
      rw [show S.τ an1 = an1 from Fin.ext (hA (n - 1) (by omega))] at h; linarith
    have hs1 : 0 ≤ ∑ j : Fin (n - 4), (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hD_nn j))
    have hs2 : 0 ≤ ∑ j : Fin (n - 4), (((2 + j.val : ℕ) : ℚ) * D (2 + j.val)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hD_nn j))
    rw [hPsi1_id, hPsi2_id]; exact ⟨by nlinarith only [h0_nn, h1_nn, hs1, hn2_nn, hnQ],
      by nlinarith only [h1_nn, hs2, hn2_nn, hn1_nn, hnQ]⟩
  · right; have hB : ∀ k : ℕ, (hk : k < n) → (S.τ ⟨k, hk⟩).val = (k + 1) % n := (by
      intro k; induction k with
      | zero => intro _; simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hB0
      | succ k ih =>
        intro hk; have hp := ih (by omega); rw [Nat.mod_eq_of_lt (by omega : k + 1 < n)] at hp
        rcases hτ_adj ⟨k + 1, hk⟩ with h1 | h2
        · exfalso; have := congrArg Fin.val (S.hτ_bij.1 (Fin.ext (hp.trans h1.symm))); dsimp at this; omega
        · exact h2); have h0_np : S.U a0 a0 - S.U a0 a1 ≤ 0 := by
      have h := S.hef a0 a0; rw [show S.τ a0 = a1 from Fin.ext hB0] at h; unfold NCSetup.U; linarith
    have h1_np : S.U a1 a1 - S.U a1 ⟨2, by omega⟩ ≤ 0 := by
      have h := S.hef a1 a1; rw [show S.τ a1 = ⟨2, by omega⟩ from Fin.ext (by
        simpa [Nat.mod_eq_of_lt (by omega : 2 < n)] using hB 1 (by omega))] at h; unfold NCSetup.U; linarith
    have hD_np : ∀ j : Fin (n - 4), D (2 + j.val) ≤ 0 := fun j => by
      have hj_lt := j.isLt; rw [← hUmid (2 + j.val) (by omega) (by omega)]
      have h := S.hef ⟨2 + j.val, by omega⟩ ⟨2 + j.val, by omega⟩
      rw [show S.τ ⟨2 + j.val, by omega⟩ = ⟨2 + j.val + 1, by omega⟩ from
        Fin.ext (by simpa [Nat.mod_eq_of_lt (by omega : 2 + j.val + 1 < n)] using hB (2 + j.val) (by omega))] at h
      unfold NCSetup.U; linarith
    have hn2_np : S.U an2 an2 - S.U an2 an1 ≤ 0 := (by
      have h := S.hef an2 an2; rw [show S.τ an2 = an1 from Fin.ext (by
        simpa [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          using hB (n - 2) (by omega))] at h
      unfold NCSetup.U; linarith); have hn1_np : S.U an1 an1 - S.U an1 a0 ≤ 0 := by
      have h := S.hef an1 an1; rw [show S.τ an1 = a0 from Fin.ext (by
        simpa [show n - 1 + 1 = n by omega, Nat.mod_self] using hB (n - 1) (by omega))] at h; unfold NCSetup.U; linarith
    have hs1 : ∑ j : Fin (n - 4), (((n - 1 - (2 + j.val) : ℕ) : ℚ) * D (2 + j.val)) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hD_np j))
    have hs2 : ∑ j : Fin (n - 4), (((2 + j.val : ℕ) : ℚ) * D (2 + j.val)) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hD_np j))
    rw [hPsi1_id, hPsi2_id]; exact ⟨by nlinarith only [h0_np, h1_np, hs1, hn2_np, hnQ],
      by nlinarith only [h1_np, hs2, hn2_np, hn1_np, hnQ]⟩
/-- **General `n ≥ 4` Rigid `n`-Cycle Impossibility:** same-side `(ncPsi1, ncPsi2)` at `c 1` bars contiguous EF. -/
theorem nCycle_rigid_no_ef {n : Nat} (hn : 4 ≤ n) {v : Fin n → CakeVal} (hrig : IsNCycleRigid n hn v) {A :
    ContiguousAllocation n} (hef : IsEnvyFree v A.toAllocation) {c : Fin (n + 1) → ℚ} {σ : Fin n → Fin n} (hσ :
    Function.Bijective σ) (hc0 : c 0 = 0) (hc1 : c (Fin.last n) = 1) (hc_mono : ∀ k : Fin n, c k.castSucc ≤ c k.succ)
    (hpiece : ∀ k : Fin n, A.piece (σ k) = (c k.castSucc, c k.succ)) {g : ℚ} (hg : 0 < g) (hsep : (ncPsi1 n hn v (c ⟨1,
    by omega⟩) ≤ -g ∧ ncPsi2 n hn v (c ⟨1, by omega⟩) ≤ -g) ∨ (g ≤ ncPsi1 n hn v (c ⟨1, by omega⟩) ∧ g ≤ ncPsi2 n hn v
    (c ⟨1, by omega⟩))) : False := by
  let eσ := Equiv.ofBijective σ hσ; let c' : ℕ → ℚ := fun k => if hk : k ≤ n then c ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  let hS : NCSetup n hn :=
    { v := v
      c' := c'
      τ := eσ.symm
      hrig := hrig
      hτ_bij := eσ.symm.bijective
      hc0 := by simp [c', hc0]
      hcn := by simp [c', show (⟨n, Nat.lt_succ_of_le (le_refl n)⟩ : Fin (n + 1)) = Fin.last n from rfl, hc1]
      hc_step := fun k hk => by
        simp only [c', show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceDIte]; exact hc_mono ⟨k, hk⟩
      hef := fun i k => by
        have h := hef i (σ k); have hσi : σ (eσ.symm i) = i := eσ.apply_symm_apply i
        have hpi : A.toAllocation.pieces i = [(c (eσ.symm i).castSucc, c (eσ.symm i).succ)] := by
          change [A.piece i] = _; conv_lhs => rw [← hσi, hpiece (eσ.symm i)]
        have hpk : A.toAllocation.pieces (σ k) = [(c k.castSucc, c k.succ)] := by
          change [A.piece (σ k)] = _; rw [hpiece k]
        rw [hpi, hpk] at h; simp only [CakeVal.allocVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, CakeVal.pieceVal, hc_mono k, hc_mono (eσ.symm i), ↓reduceIte] at h
        simp only [c', show k.val ≤ n by omega, show k.val + 1 ≤ n by omega,
          show (eσ.symm i).val ≤ n by omega, show (eσ.symm i).val + 1 ≤ n by omega, ↓reduceDIte]
        exact h }
  have hx : hS.c' 1 = c ⟨1, by omega⟩ := by dsimp [hS, c']; simp only [show 1 ≤ n by omega, ↓reduceDIte]
  have h5 := hS.step5; rw [hx] at h5
  change (0 ≤ ncPsi1 n hn v (c ⟨1, by omega⟩) ∧ ncPsi2 n hn v (c ⟨1, by omega⟩) ≤ 0) ∨
    (ncPsi1 n hn v (c ⟨1, by omega⟩) ≤ 0 ∧ 0 ≤ ncPsi2 n hn v (c ⟨1, by omega⟩)) at h5
  rcases h5 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hsep with ⟨x, y⟩ | ⟨x, y⟩ <;> linarith
/-- First generic Stromquist linear form `Φ₁(v, z) - T` (`T = n * w1 / 2`). -/
def genPsi1 {n : Nat} (w1 : ℚ) (base : Fin 3 → ℚ) (act : Fin 3 → Fin n) (v : Fin n → CakeVal) (z : ℚ) : ℚ :=
  2 * ((n : ℚ) - 1) * ((v (act 0)).cdf z - base 0) -
    ((n : ℚ) - 2) * ((v (act 1)).cdf z - base 1) - (n : ℚ) * w1 / 2
/-- Second generic Stromquist linear form `Φ₂(v, z) - T` (`T = n * w1 / 2`). -/
def genPsi2 {n : Nat} (w1 : ℚ) (base : Fin 3 → ℚ) (act : Fin 3 → Fin n) (v : Fin n → CakeVal) (z : ℚ) : ℚ :=
  ((v (act 1)).cdf z - base 1) + ((n : ℚ) - 1) * ((v (act 2)).cdf z - base 2) - (n : ℚ) * w1 / 2
/-- Prepend one recorded `cut` reply to the table of agent `i : Fin n`. -/
def consCutN {n : Nat} (cuts : Fin n → List (ℚ × ℚ × ℚ)) (i : Fin n) (t : ℚ × ℚ × ℚ) : Fin n → List (ℚ × ℚ × ℚ) :=
  fun j => if j = i then t :: cuts i else cuts j
/-- Parameters configuring the adaptive Stromquist adversary for `n ≥ 3` agents. -/
structure SqParams (n : Nat) where
  hn : 3 ≤ n
  w1 : ℚ
  xL0 : ℚ
  xR0 : ℚ
  base : Fin 3 → ℚ
  act : Fin 3 → Fin n
  initRef : Fin n → CakeVal
  hxL0 : 0 ≤ xL0
  hxR0 : xR0 ≤ 1
  act_inj : Function.Injective act
  nonact_zero : ∀ i : Fin n, (∀ j : Fin 3, i ≠ act j) → ∀ z : ℚ, z ≤ xR0 → (initRef i).cdf z = 0
/-- State of the unified `n`-agent adaptive Stromquist adversary (`n ≥ 3`). -/
structure SqStateGen {n : Nat} (P : SqParams n) where
  box : StromquistBoxN n P.w1
  xL : ℚ
  xR : ℚ
  ref : Fin n → CakeVal
  cuts : Fin n → List (ℚ × ℚ × ℚ)
/-- Invariant of the unified adaptive Stromquist adversary state. -/
structure SqStateGen.Inv {n : Nat} {P : SqParams n} (S : SqStateGen P) : Prop where
  hL : P.xL0 ≤ S.xL
  hLR : S.xL < S.xR
  hR : S.xR ≤ P.xR0
  out_eq : ∀ (i : Fin n) (z : ℚ), (z ≤ P.xL0 ∨ P.xR0 ≤ z) → (S.ref i).cdf z = (P.initRef i).cdf z
  nonact_eq : ∀ (i : Fin n), (∀ j : Fin 3, i ≠ P.act j) → ∀ z : ℚ, (S.ref i).cdf z = (P.initRef i).cdf z
  affine : ∀ (j : Fin 3) (z : ℚ), S.xL ≤ z → z ≤ S.xR → (S.ref (P.act j)).cdf z =
      P.base j + S.box.aL j + (S.box.aR j - S.box.aL j) * ((z - S.xL) / (S.xR - S.xL))
  left : ∀ z : ℚ, 0 ≤ z → z ≤ S.xL → genPsi1 P.w1 P.base P.act S.ref z ≤ -S.box.gap ∧
      genPsi2 P.w1 P.base P.act S.ref z ≤ -S.box.gap
  right : ∀ z : ℚ, S.xR ≤ z → z ≤ 1 → S.box.gap ≤ genPsi1 P.w1 P.base P.act S.ref z ∧
      S.box.gap ≤ genPsi2 P.w1 P.base P.act S.ref z
  cuts_ok : ∀ (i : Fin n), ∀ t ∈ S.cuts i, (t.1 ≤ S.xL ∨ S.xR ≤ t.1) ∧ (t.2.2 ≤ S.xL ∨ S.xR ≤ t.2.2) ∧
    (0 ≤ t.1 → t.1 ≤ 1 → 0 ≤ t.2.1 → (S.ref i).cdf t.1 + t.2.1 ≤ 1 →
      t.1 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧ (S.ref i).cdf t.2.2 = (S.ref i).cdf t.1 + t.2.1)
  cuts_fun : ∀ (i : Fin n), ∀ t ∈ S.cuts i, lookupCutOverride (S.cuts i) t.1 t.2.1 = some t.2.2
/-- Compatibility of a valuation profile `v` with adversary state `S`. -/
def SqStateGen.Compat {n : Nat} {P : SqParams n} (S : SqStateGen P) (v : Fin n → CakeVal) : Prop :=
  (∀ (i : Fin n) (z : ℚ), (z ≤ S.xL ∨ S.xR ≤ z) → (v i).cdf z = (S.ref i).cdf z) ∧
  (∀ (i : Fin n), ∀ t ∈ S.cuts i, (v i).cutFn t.1 t.2.1 = t.2.2)
/-- Monotone state extension relation for `SqStateGen`. -/
def SqStateGen.Extends {n : Nat} {P : SqParams n} (S S' : SqStateGen P) : Prop :=
  S.xL ≤ S'.xL ∧ S'.xR ≤ S.xR ∧
  (∀ (i : Fin n) (z : ℚ), (z ≤ S.xL ∨ S.xR ≤ z) → (S'.ref i).cdf z = (S.ref i).cdf z) ∧
  (∀ (i : Fin n), ∀ t ∈ S.cuts i, t ∈ S'.cuts i)
/-- Reflexivity of `SqStateGen.Extends`. -/
theorem SqStateGen.Extends.refl {n : Nat} {P : SqParams n} (S : SqStateGen P) : S.Extends S :=
  ⟨le_refl _, le_refl _, fun _ _ _ => rfl, fun _ _ h => h⟩
/-- Transitivity of `SqStateGen.Extends`. -/
theorem SqStateGen.Extends.trans {n : Nat} {P : SqParams n} {S₁ S₂ S₃ : SqStateGen P}
    (h₁ : S₁.Extends S₂) (h₂ : S₂.Extends S₃) : S₁.Extends S₃ :=
  ⟨le_trans h₁.1 h₂.1, le_trans h₂.2.1 h₁.2.1, fun i z hz => by
    have hz₂ : z ≤ S₂.xL ∨ S₂.xR ≤ z :=
      hz.elim (fun h => Or.inl (le_trans h h₁.1)) (fun h => Or.inr (le_trans h₁.2.1 h))
    rw [h₂.2.2.1 i z hz₂, h₁.2.2.1 i z hz], fun i t ht => h₂.2.2.2 i t (h₁.2.2.2 i t ht)⟩
/-- Compatibility pulls back along `SqStateGen.Extends`. -/
theorem SqStateGen.Compat.of_extends {n : Nat} {P : SqParams n} {S S' : SqStateGen P}
    {v : Fin n → CakeVal} (hc : S'.Compat v) (he : S.Extends S') : S.Compat v :=
  ⟨fun i z hz => by
    have hz' : z ≤ S'.xL ∨ S'.xR ≤ z :=
      hz.elim (fun h => Or.inl (le_trans h he.1)) (fun h => Or.inr (le_trans he.2.1 h))
    rw [hc.1 i z hz', he.2.2.1 i z hz], fun i t ht => hc.2 i t (he.2.2.2 i t ht)⟩
/-- Every invariant-satisfying `SqStateGen` admits a compatible valuation profile matching `S.ref`. -/
theorem SqStateGen.exists_compat {n : Nat} {P : SqParams n} (S : SqStateGen P) (hS : S.Inv) :
    ∃ v : Fin n → CakeVal, S.Compat v ∧ ∀ (i : Fin n) (z : ℚ), (v i).cdf z = (S.ref i).cdf z :=
  ⟨fun i => (S.ref i).withCutOverrides (S.cuts i) (fun t ht => (hS.cuts_ok i t ht).2.2),
    ⟨fun _ _ _ => rfl, fun i t ht => by simp only [CakeVal.withCutOverrides, hS.cuts_fun i t ht]⟩,
    fun _ _ => rfl⟩
/-- Window split for `SqStateGen`: contracts `gap` by `8 * (n - 1)` and forces `p` outside `(xL, xR)`. -/
theorem SqStateGen.split {n : Nat} {P : SqParams n} (S : SqStateGen P) (hS : S.Inv) (p : ℚ) (hp1 : S.xL < p) (hp2 : p <
    S.xR) (j : Fin 3) (α : ℚ) (hα1 : S.box.aL j < α) (hα2 : α < S.box.aR j) : ∃ S' : SqStateGen P, S'.Inv ∧ S.Extends
    S' ∧ S'.box.gap = S.box.gap / (8 * ((n : ℚ) - 1)) ∧ S'.cuts = S.cuts ∧ (p ≤ S'.xL ∨ S'.xR ≤ p) ∧ (S'.ref (P.act
    j)).cdf p = P.base j + α := by
  obtain ⟨M, nextB, hMc, hMb, hgap, hend⟩ := sqSplitN_exists P.hn S.box j α hα1 hα2
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast P.hn); have hl0 : 0 ≤ S.xL := le_trans P.hxL0 hS.hL
  have hr1 : S.xR ≤ 1 := le_trans hS.hR P.hxR0; have hgpos := S.box.gap_pos
  have hg_le : nextB.gap ≤ S.box.gap := by rw [hgap, div_le_iff₀ (by linarith)]; nlinarith
  have hcL : ∀ k : Fin 3, (S.ref (P.act k)).cdf S.xL = P.base k + S.box.aL k := fun k => by
    rw [hS.affine k S.xL (le_refl _) hS.hLR.le, sub_self, zero_div, mul_zero, add_zero]
  have hcR : ∀ k : Fin 3, (S.ref (P.act k)).cdf S.xR = P.base k + S.box.aR k := fun k => by
    rw [hS.affine k S.xR hS.hLR.le (le_refl _), div_self (sub_pos.mpr hS.hLR).ne']; ring
  have hlm : ∀ k : Fin 3, (S.ref (P.act k)).cdf S.xL < P.base k + M k := fun k => by rw [hcL k]; linarith [(hMb k).1]
  have hmr : ∀ k : Fin 3, P.base k + M k < (S.ref (P.act k)).cdf S.xR := fun k => by rw [hcR k]; linarith [(hMb k).2]
  let refAct : Fin 3 → CakeVal := fun k =>
    refineWindow (S.ref (P.act k)) S.xL p S.xR (P.base k + M k) hl0 hp1 hp2 hr1 (hlm k) (hmr k)
  let ref' : Fin n → CakeVal := fun i =>
    if h0 : i = P.act 0 then refAct 0
    else if h1 : i = P.act 1 then refAct 1
    else if h2 : i = P.act 2 then refAct 2
    else S.ref i
  have href_act : ∀ k : Fin 3, ref' (P.act k) = refAct k := by
    intro k; fin_cases k
    (· simp [ref']); (· have h10 : P.act 1 ≠ P.act 0 := fun h => absurd (P.act_inj h) (by decide); simp [ref', h10])
    · have h20 : P.act 2 ≠ P.act 0 := fun h => absurd (P.act_inj h) (by decide)
      have h21 : P.act 2 ≠ P.act 1 := fun h => absurd (P.act_inj h) (by decide); simp [ref', h20, h21]
  have href_nonact : ∀ i : Fin n, (∀ k : Fin 3, i ≠ P.act k) → ref' i = S.ref i := fun i hi => by
    simp [ref', hi 0, hi 1, hi 2]
  have href_out : ∀ (i : Fin n) (z : ℚ), (z ≤ S.xL ∨ S.xR ≤ z) → (ref' i).cdf z = (S.ref i).cdf z := (by
    intro i z hz; by_cases h0 : i = P.act 0
    · rw [h0, href_act 0]; exact hz.elim refineCdf_of_le (refineCdf_of_ge hp1 hp2)
    · by_cases h1 : i = P.act 1
      · rw [h1, href_act 1]; exact hz.elim refineCdf_of_le (refineCdf_of_ge hp1 hp2)
      · by_cases h2 : i = P.act 2
        · rw [h2, href_act 2]; exact hz.elim refineCdf_of_le (refineCdf_of_ge hp1 hp2)
        · have hall : ∀ k : Fin 3, i ≠ P.act k := fun k => by fin_cases k <;> assumption
          rw [href_nonact i hall]); have href_left : ∀ (k : Fin 3) (z : ℚ), S.xL ≤ z → z ≤ p → (ref' (P.act k)).cdf z =
      P.base k + S.box.aL k + (M k - S.box.aL k) * ((z - S.xL) / (p - S.xL)) := fun k z h1 h2 => by
    rw [href_act k]; have h := refineCdf_left (f := (S.ref (P.act k)).cdf) (r := S.xR) (m := P.base k + M k) hp1 h1 h2
    rw [hcL k] at h; change refineCdf _ _ _ _ _ z = _; rw [h]; ring
  have href_right : ∀ (k : Fin 3) (z : ℚ), p ≤ z → z ≤ S.xR → (ref' (P.act k)).cdf z =
      P.base k + M k + (S.box.aR k - M k) * ((z - p) / (S.xR - p)) := fun k z h1 h2 => by
    rw [href_act k]; have h := refineCdf_right (f := (S.ref (P.act k)).cdf) (m := P.base k + M k) hp1 hp2 h1 h2
    rw [hcR k] at h; change refineCdf _ _ _ _ _ z = _; rw [h]; ring
  have hout' : ∀ (i : Fin n) (z : ℚ), (z ≤ P.xL0 ∨ P.xR0 ≤ z) →
      (ref' i).cdf z = (P.initRef i).cdf z := fun i z hz => by
    rw [href_out i z (hz.elim (fun h => Or.inl (le_trans h hS.hL))
      (fun h => Or.inr (le_trans hS.hR h))), hS.out_eq i z hz]
  have hnonact' : ∀ (i : Fin n), (∀ k : Fin 3, i ≠ P.act k) →
      ∀ z : ℚ, (ref' i).cdf z = (P.initRef i).cdf z := fun i hi z => by rw [href_nonact i hi, hS.nonact_eq i hi z]
  have hpsi_out : ∀ z : ℚ, (z ≤ S.xL ∨ S.xR ≤ z) →
      genPsi1 P.w1 P.base P.act ref' z = genPsi1 P.w1 P.base P.act S.ref z ∧
      genPsi2 P.w1 P.base P.act ref' z = genPsi2 P.w1 P.base P.act S.ref z := fun z hz => by
    unfold genPsi1 genPsi2; rw [href_out _ z hz, href_out _ z hz, href_out _ z hz]; exact ⟨rfl, rfl⟩
  have hcuts' : ∀ (xl xr : ℚ), S.xL ≤ xl → xr ≤ S.xR → ∀ (i : Fin n), ∀ t ∈ S.cuts i, (t.1 ≤ xl ∨ xr ≤ t.1) ∧ (t.2.2 ≤
    xl ∨ xr ≤ t.2.2) ∧ (0 ≤ t.1 → t.1 ≤ 1 → 0 ≤ t.2.1 → (ref' i).cdf t.1 + t.2.1 ≤ 1 → t.1 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧ (ref'
    i).cdf t.2.2 = (ref' i).cdf t.1 + t.2.1) := (by
    intro xl xr hxl hxr i t ht; obtain ⟨h1, h2, h3⟩ := hS.cuts_ok i t ht
    refine ⟨h1.elim (fun h => Or.inl (le_trans h hxl)) (fun h => Or.inr (le_trans hxr h)),
      h2.elim (fun h => Or.inl (le_trans h hxl)) (fun h => Or.inr (le_trans hxr h)), ?_⟩
    rw [href_out i t.1 h1, href_out i t.2.2 h2]; exact h3); have hpcdf : (ref' (P.act j)).cdf p = P.base j + α := by
    rw [href_left j p hp1.le (le_refl p), div_self (sub_pos.mpr hp1).ne', hMc]; ring
  rcases hend with ⟨hNL, hNR⟩ | ⟨hNL, hNR⟩
  · have n1 := nextB.phi1_L; have n2 := nextB.phi2_L; rw [hNL] at n1 n2
    refine ⟨⟨nextB, p, S.xR, ref', S.cuts⟩, ?_, ⟨hp1.le, le_refl _, href_out, fun _ _ h => h⟩,
      hgap, rfl, Or.inl (le_refl p), hpcdf⟩; refine ⟨le_trans hS.hL hp1.le, hp2, hS.hR, hout', hnonact', ?_, ?_, ?_,
      hcuts' p S.xR hp1.le (le_refl _), hS.cuts_fun⟩
    · intro k z hz1 hz2; dsimp only; rw [hNL, hNR]; exact href_right k z hz1 hz2
    · intro z hz0 hz1; dsimp only; by_cases hzL : z ≤ S.xL
      · obtain ⟨e1, e2⟩ := hpsi_out z (Or.inl hzL); obtain ⟨l1, l2⟩ := hS.left z hz0 hzL
        rw [e1, e2]; exact ⟨by linarith, by linarith⟩
      · have hzL' : S.xL ≤ z := le_of_lt (lt_of_not_ge hzL)
        have e0 := href_left 0 z hzL' hz1; have e1 := href_left 1 z hzL' hz1; have e2 := href_left 2 z hzL' hz1
        have hs0 : 0 ≤ (z - S.xL) / (p - S.xL) := div_nonneg (by linarith) (by linarith)
        have hs1 : (z - S.xL) / (p - S.xL) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        generalize (z - S.xL) / (p - S.xL) = s at e0 e1 e2 hs0 hs1; have b1 := S.box.phi1_L; have b2 := S.box.phi2_L
        unfold genPsi1 genPsi2; rw [e0, e1, e2]; exact ⟨by nlinarith only [n1, b1, hs0, hs1, hg_le, hnQ, hgpos],
          by nlinarith only [n2, b2, hs0, hs1, hg_le, hnQ, hgpos]⟩
    · intro z hz0 hz1; dsimp only; obtain ⟨e1, e2⟩ := hpsi_out z (Or.inr hz0); obtain ⟨r1, r2⟩ := hS.right z hz0 hz1
      rw [e1, e2]; exact ⟨by linarith only [r1, hg_le], by linarith only [r2, hg_le]⟩
  · have n1 := nextB.phi1_R; have n2 := nextB.phi2_R; rw [hNR] at n1 n2
    refine ⟨⟨nextB, S.xL, p, ref', S.cuts⟩, ?_, ⟨le_refl _, hp2.le, href_out, fun _ _ h => h⟩,
      hgap, rfl, Or.inr (le_refl p), hpcdf⟩; refine ⟨hS.hL, hp1, le_trans hp2.le hS.hR, hout', hnonact', ?_, ?_, ?_,
      hcuts' S.xL p (le_refl _) hp2.le, hS.cuts_fun⟩
    · intro k z hz1 hz2; dsimp only; rw [hNL, hNR]; exact href_left k z hz1 hz2
    · intro z hz0 hz1; dsimp only; obtain ⟨e1, e2⟩ := hpsi_out z (Or.inl hz1); obtain ⟨l1, l2⟩ := hS.left z hz0 hz1
      rw [e1, e2]; exact ⟨by linarith only [l1, hg_le], by linarith only [l2, hg_le]⟩
    · intro z hz0 hz1; dsimp only; by_cases hzR : S.xR ≤ z
      · obtain ⟨e1, e2⟩ := hpsi_out z (Or.inr hzR); obtain ⟨r1, r2⟩ := hS.right z hzR hz1
        rw [e1, e2]; exact ⟨by linarith only [r1, hg_le], by linarith only [r2, hg_le]⟩
      · have hzR' : z ≤ S.xR := le_of_lt (lt_of_not_ge hzR)
        have e0 := href_right 0 z hz0 hzR'; have e1 := href_right 1 z hz0 hzR'; have e2 := href_right 2 z hz0 hzR'
        have hs0 : 0 ≤ (z - p) / (S.xR - p) := div_nonneg (by linarith) (by linarith)
        have hs1 : (z - p) / (S.xR - p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        generalize (z - p) / (S.xR - p) = s at e0 e1 e2 hs0 hs1; have b1 := S.box.phi1_R; have b2 := S.box.phi2_R
        unfold genPsi1 genPsi2; rw [e0, e1, e2]; exact ⟨by nlinarith only [n1, b1, hs0, hs1, hg_le, hnQ, hgpos],
          by nlinarith only [n2, b2, hs0, hs1, hg_le, hnQ, hgpos]⟩
/-- Force any point `z : ℚ` outside `(S'.xL, S'.xR)` with gap factor at least `1 / (8 * (n - 1))`. -/
theorem SqStateGen.ensureOutside {n : Nat} {P : SqParams n} (S : SqStateGen P) (hS : S.Inv) (z : ℚ) : ∃ S' : SqStateGen
    P, S'.Inv ∧ S.Extends S' ∧ S.box.gap / (8 * ((n : ℚ) - 1)) ≤ S'.box.gap ∧ S'.box.gap ≤ S.box.gap ∧ S'.cuts = S.cuts
    ∧ (z ≤ S'.xL ∨ S'.xR ≤ z) := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast P.hn); have hg := S.box.gap_pos; by_cases hz : z ≤ S.xL ∨ S.xR ≤ z
  · refine ⟨S, hS, SqStateGen.Extends.refl S, ?_, le_refl _, rfl, hz⟩; rw [div_le_iff₀ (by linarith)]; nlinarith
  · push Not at hz; have hw := S.box.width_ge 0; obtain ⟨S', hI, hE, hgap, hc, hout, _⟩ := S.split hS z hz.1 hz.2 0
      ((S.box.aL 0 + S.box.aR 0) / 2) (by linarith) (by linarith)
    refine ⟨S', hI, hE, le_of_eq hgap.symm, ?_, hc, hout⟩; rw [hgap, div_le_iff₀ (by linarith)]; nlinarith
/-- Record a fresh `cut(x, α) = y` reply in `SqStateGen`. -/
theorem SqStateGen.record {n : Nat} {P : SqParams n} (S : SqStateGen P) (hS : S.Inv) (i : Fin n) (x α y : ℚ) (hnone :
    lookupCutOverride (S.cuts i) x α = none) (hx : x ≤ S.xL ∨ S.xR ≤ x) (hy : y ≤ S.xL ∨ S.xR ≤ y) (hval : 0 ≤ x → x ≤
    1 → 0 ≤ α → (S.ref i).cdf x + α ≤ 1 → x ≤ y ∧ y ≤ 1 ∧ (S.ref i).cdf y = (S.ref i).cdf x + α) : ∃ S' : SqStateGen P,
    S'.Inv ∧ S.Extends S' ∧ S'.box.gap = S.box.gap ∧ ∀ v : Fin n → CakeVal, S'.Compat v → (v i).cutFn x α = y := by
  refine ⟨⟨S.box, S.xL, S.xR, S.ref, consCutN S.cuts i (x, α, y)⟩, ?_, ?_, rfl, ?_⟩
  · refine ⟨hS.hL, hS.hLR, hS.hR, hS.out_eq, hS.nonact_eq, hS.affine, hS.left, hS.right, ?_, ?_⟩
    · intro j t ht; dsimp only [consCutN] at ht; by_cases hj : j = i
      · subst hj; simp only [↓reduceIte, List.mem_cons] at ht; rcases ht with rfl | ht'
        (· exact ⟨hx, hy, hval⟩); (· exact hS.cuts_ok _ _ ht')
      · simp only [hj, ↓reduceIte] at ht; exact hS.cuts_ok j t ht
    · intro j t ht; dsimp only [consCutN] at ht ⊢; by_cases hj : j = i
      · subst hj; simp only [↓reduceIte, List.mem_cons] at ht ⊢; rcases ht with rfl | ht'
        · simp [lookupCutOverride]
        · have hold := hS.cuts_fun j t ht'
          have hne : ¬ (x = t.1 ∧ α = t.2.1) := by rintro ⟨rfl, rfl⟩; rw [hnone] at hold; cases hold
          simp only [lookupCutOverride, hne, ↓reduceIte]; exact hold
      · simp only [hj, ↓reduceIte] at ht ⊢; exact hS.cuts_fun j t ht
  · refine ⟨le_refl _, le_refl _, fun _ _ _ => rfl, fun j t ht => ?_⟩
    dsimp only [consCutN]; split_ifs with hj; · subst hj; exact List.mem_cons_of_mem _ ht
    · exact ht
  · intro v hv; exact hv.2 i (x, α, y) (by simp [consCutN])
/-- Adaptive step for any `RWQuery n`: contracts `gap` by at most `(8 * (n - 1))^2` (`= 256` at `n = 3`). -/
theorem SqStateGen.step {n : Nat} {P : SqParams n} (S : SqStateGen P) (hS : S.Inv) (q : RWQuery n) : ∃ (S' : SqStateGen
    P) (r : ℚ), S'.Inv ∧ S.Extends S' ∧ S.box.gap / (8 * ((n : ℚ) - 1)) ^ 2 ≤ S'.box.gap ∧ S'.box.gap ≤ S.box.gap ∧ ∀ v
    : Fin n → CakeVal, S'.Compat v → rwAnswer v q = r := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast P.hn); have hfac : (16 : ℚ) ≤ 8 * ((n : ℚ) - 1) := (by linarith)
  have hfac_pos : (0 : ℚ) < 8 * ((n : ℚ) - 1) := (by linarith); have hg := S.box.gap_pos
  have hg_div1 : ∀ {a b : ℚ}, 0 < a → a / (8 * ((n : ℚ) - 1)) ≤ b → a / (8 * ((n : ℚ) - 1)) ^ 2 ≤ b := by
    intro a b ha hab; have h1 : a / (8 * ((n : ℚ) - 1)) ≤ a := div_le_self ha.le (by linarith only [hfac])
    rw [sq, ← div_div]; exact le_trans (div_le_div_of_nonneg_right h1 hfac_pos.le) hab
  have hg_div2 : ∀ {a b c : ℚ}, a / (8 * ((n : ℚ) - 1)) ≤ b → b / (8 * ((n : ℚ) - 1)) ≤ c →
      a / (8 * ((n : ℚ) - 1)) ^ 2 ≤ c := by
    intro a b c h1 h2; have h1' : a / (8 * ((n : ℚ) - 1)) ^ 2 ≤ b / (8 * ((n : ℚ) - 1)) := (by
      rw [sq, ← div_div]; exact div_le_div_of_nonneg_right h1 hfac_pos.le); exact le_trans h1' h2
  cases q with
  | eval i x y =>
    obtain ⟨S1, hI1, hE1, hg1, hle1, _, hx1⟩ := S.ensureOutside hS x
    obtain ⟨S2, hI2, hE2, hg2, hle2, _, hy2⟩ := S1.ensureOutside hI1 y; have hx2 : x ≤ S2.xL ∨ S2.xR ≤ x :=
      hx1.elim (fun h => Or.inl (le_trans h hE2.1)) (fun h => Or.inr (le_trans hE2.2.1 h))
    refine ⟨S2, (S2.ref i).pieceVal x y, hI2, hE1.trans hE2, hg_div2 hg1 hg2, le_trans hle2 hle1, fun v hv => ?_⟩
    unfold rwAnswer CakeVal.pieceVal; dsimp only; rw [hv.1 i x hx2, hv.1 i y hy2]
  | cut i x α =>
    cases hlook : lookupCutOverride (S.cuts i) x α with
    | some y =>
      refine ⟨S, y, hS, SqStateGen.Extends.refl S, ?_, le_refl _,
        fun v hv => hv.2 i (x, α, y) (lookupCutOverride_mem hlook)⟩; exact div_le_self hg.le (by nlinarith only [hfac])
    | none =>
      obtain ⟨S1, hI1, hE1, hg1, hle1, hc1, hx1⟩ := S.ensureOutside hS x
      have hnone1 : lookupCutOverride (S1.cuts i) x α = none := by rw [hc1]; exact hlook
      by_cases hvalid : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ α ∧ (S1.ref i).cdf x + α ≤ 1
      · obtain ⟨hv0, hv1, hv2, hv3⟩ := hvalid; by_cases hα0 : α = 0
        · subst hα0; obtain ⟨S2, hI2, hE2, hg2, hans⟩ := S1.record hI1 i x 0 x hnone1 hx1 hx1
            (fun _ _ _ _ => ⟨le_refl x, hv1, by ring⟩)
          exact ⟨S2, x, hI2, hE1.trans hE2, by rw [hg2]; exact hg_div1 hg hg1,
            by rw [hg2]; exact hle1, hans⟩
        · have hα_pos : 0 < α := lt_of_le_of_ne hv2 (Ne.symm hα0)
          obtain ⟨hy_ge, hy_le, hy_cdf⟩ := (S1.ref i).cutFn_spec x α hv0 hv1 hv2 hv3
          generalize (S1.ref i).cutFn x α = y0 at hy_ge hy_le hy_cdf; by_cases hy0 : y0 ≤ S1.xL ∨ S1.xR ≤ y0
          · obtain ⟨S2, hI2, hE2, hg2, hans⟩ := S1.record hI1 i x α y0 hnone1 hx1 hy0
              (fun _ _ _ _ => ⟨hy_ge, hy_le, hy_cdf⟩)
            exact ⟨S2, y0, hI2, hE1.trans hE2, by rw [hg2]; exact hg_div1 hg hg1,
              by rw [hg2]; exact hle1, hans⟩
          · push Not at hy0; have hex_act : ∃ j : Fin 3, i = P.act j := by
              by_contra hno; push Not at hno; have hzy : (S1.ref i).cdf y0 = 0 := by
                rw [hI1.nonact_eq i hno y0]; exact P.nonact_zero i hno y0 (le_trans hy0.2.le hI1.hR)
              have hzx : 0 ≤ (S1.ref i).cdf x := (by
                rw [← (S1.ref i).cdf_zero]; exact (S1.ref i).mono 0 x (le_refl 0) hv0 hv1); linarith
            rcases hex_act with ⟨j, rfl⟩
            have hw := S1.box.width_ge j; have hg1pos := S1.box.gap_pos; have haff := hI1.affine j y0 hy0.1.le hy0.2.le
            have hs0 : 0 < (y0 - S1.xL) / (S1.xR - S1.xL) := div_pos (by linarith) (by linarith [hI1.hLR])
            have hs1 : (y0 - S1.xL) / (S1.xR - S1.xL) < 1 := (div_lt_one (by linarith [hI1.hLR])).mpr (by linarith)
            generalize (y0 - S1.xL) / (S1.xR - S1.xL) = s at haff hs0 hs1
            have hwpos : 0 < S1.box.aR j - S1.box.aL j := by linarith
            have hα1 : S1.box.aL j < (S1.ref (P.act j)).cdf y0 - P.base j := by rw [haff]; nlinarith [mul_pos hwpos hs0]
            have hα2 : (S1.ref (P.act j)).cdf y0 - P.base j < S1.box.aR j := by
              rw [haff]; nlinarith [mul_pos hwpos (sub_pos.mpr hs1)]
            obtain ⟨S2, hI2, hE2, hg2, hc2, hy2, hcdf2⟩ := S1.split hI1 y0 hy0.1 hy0.2 j _ hα1 hα2
            have hx2 : x ≤ S2.xL ∨ S2.xR ≤ x :=
              hx1.elim (fun h => Or.inl (le_trans h hE2.1)) (fun h => Or.inr (le_trans hE2.2.1 h))
            have hnone2 : lookupCutOverride (S2.cuts (P.act j)) x α = none := by rw [hc2]; exact hnone1
            have hcx : (S2.ref (P.act j)).cdf x = (S1.ref (P.act j)).cdf x := hE2.2.2.1 _ x hx1
            obtain ⟨S3, hI3, hE3, hg3, hans⟩ := S2.record hI2 (P.act j) x α y0 hnone2 hx2 hy2
              (fun _ _ _ _ => ⟨hy_ge, hy_le, by rw [hcdf2, hcx, ← hy_cdf]; ring⟩)
            have hle2 : S2.box.gap ≤ S1.box.gap := by rw [hg2, div_le_iff₀ hfac_pos]; nlinarith
            exact ⟨S3, y0, hI3, (hE1.trans hE2).trans hE3,
              by rw [hg3]; exact hg_div2 hg1 (le_of_eq hg2.symm),
              by rw [hg3]; exact le_trans hle2 hle1, hans⟩
      · obtain ⟨S2, hI2, hE2, hg2, hans⟩ := S1.record hI1 i x α x hnone1 hx1 hx1
          (fun h0 h1 h2 h3 => absurd ⟨h0, h1, h2, h3⟩ hvalid)
        exact ⟨S2, x, hI2, hE1.trans hE2, by rw [hg2]; exact hg_div1 hg hg1,
          by rw [hg2]; exact hle1, hans⟩
/-- Unified adaptive adversary: runs any `RWProtocol n (ContiguousAllocation n)` against `SqStateGen` (`n ≥ 3`). -/
theorem SqStateGen.run_adversary {n : Nat} {P : SqParams n} (p : RWProtocol n (ContiguousAllocation n)) : ∀ S :
    SqStateGen P, S.Inv → ∃ (v : Fin n → CakeVal) (g : ℚ), S.Compat v ∧ (∀ (i : Fin n) (z : ℚ), (z ≤ P.xL0 ∨ P.xR0 ≤ z)
    → (v i).cdf z = (P.initRef i).cdf z) ∧ (∀ (i : Fin n), (∀ j : Fin 3, i ≠ P.act j) → ∀ z : ℚ, (v i).cdf z =
    (P.initRef i).cdf z) ∧ S.box.gap / (8 * ((n : ℚ) - 1)) * (1 / (8 * ((n : ℚ) - 1)) ^ 2) ^ (p.queriesUsed v) ≤ g ∧ g
    ≤ S.box.gap / (8 * ((n : ℚ) - 1)) ∧ ((p.run v).toAllocation.IsComplete → ∃ (c : Fin (n + 1) → ℚ) (σ : Fin n → Fin
    n), Function.Bijective σ ∧ c 0 = 0 ∧ c (Fin.last n) = 1 ∧ (∀ k : Fin n, c k.castSucc ≤ c k.succ) ∧ (∀ k : Fin n,
    (p.run v).piece (σ k) = (c k.castSucc, c k.succ)) ∧ ((genPsi1 P.w1 P.base P.act v (c ⟨1, by have := P.hn; omega⟩) ≤
    -g ∧ genPsi2 P.w1 P.base P.act v (c ⟨1, by have := P.hn; omega⟩) ≤ -g) ∨ (g ≤ genPsi1 P.w1 P.base P.act v (c ⟨1, by
    have := P.hn; omega⟩) ∧ g ≤ genPsi2 P.w1 P.base P.act v (c ⟨1, by have := P.hn; omega⟩)))) := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast P.hn); have hfac_pos : (0 : ℚ) < 8 * ((n : ℚ) - 1) := (by linarith)
  induction p with
  | output A =>
    intro S hS
    by_cases hcomp : A.toAllocation.IsComplete
    · obtain ⟨c, σ, hσ, hc0, hc1, hc_mono, hpiece⟩ := contiguousN_complete_eq_cuts (by have := P.hn; omega) A hcomp
      let x := c ⟨1, by have := P.hn; omega⟩
      have hx0 : 0 ≤ x := (by rw [← hc0]; exact hc_mono ⟨0, by have := P.hn; omega⟩); have hx1 : x ≤ 1 := by
        have hhn := P.hn; have hstep : ∀ (d : ℕ) (hd : 1 + d ≤ n), x ≤ c ⟨1 + d, by omega⟩ := by
          intro d; induction d with
          | zero => intro _; exact le_refl x
          | succ d ih => intro hd; exact le_trans (ih (by omega)) (hc_mono ⟨1 + d, by omega⟩)
        have h := hstep (n - 1) (by omega)
        have hlast : (⟨1 + (n - 1), by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        have hc1' : c (Fin.last n) = 1 := hc1; rwa [hlast, hc1'] at h
      obtain ⟨S1, hI1, hE1, hg1, _, _, hx_out⟩ := S.ensureOutside hS x; obtain ⟨v, hv, hcdf⟩ := S1.exists_compat hI1
      set g := S.box.gap / (8 * ((n : ℚ) - 1)); refine ⟨v, g, hv.of_extends hE1,
        fun i z hz => by rw [hcdf, hI1.out_eq i z hz],
        fun i hi z => by rw [hcdf, hI1.nonact_eq i hi z],
        by simp [RWProtocol.queriesUsed], le_refl g, fun _ => ⟨c, σ, hσ, hc0, hc1, hc_mono, hpiece, ?_⟩⟩
      have hp1 : genPsi1 P.w1 P.base P.act v x = genPsi1 P.w1 P.base P.act S1.ref x := by simp only [genPsi1, hcdf]
      have hp2 : genPsi2 P.w1 P.base P.act v x = genPsi2 P.w1 P.base P.act S1.ref x := by simp only [genPsi2, hcdf]
      rw [hp1, hp2]; rcases hx_out with hL | hR
      · obtain ⟨a, b⟩ := hI1.left x hx0 hL; exact Or.inl ⟨by linarith, by linarith⟩
      · obtain ⟨a, b⟩ := hI1.right x hR hx1; exact Or.inr ⟨by linarith, by linarith⟩
    · obtain ⟨v, hv, hcdf⟩ := S.exists_compat hS; exact ⟨v, S.box.gap / (8 * ((n : ℚ) - 1)), hv,
        fun i z hz => by rw [hcdf, hS.out_eq i z hz],
        fun i hi z => by rw [hcdf, hS.nonact_eq i hi z],
        by simp [RWProtocol.queriesUsed], le_refl _, fun hc => absurd hc hcomp⟩
  | query q next ih =>
    intro S hS
    obtain ⟨S', r, hI', hE', hg', hle', hans⟩ := S.step hS q
    obtain ⟨v, g, hv, hout, hnon, hg_lb, hg_ub, hmain⟩ := ih r S' hI'; have hr : rwAnswer v q = r := hans v hv
    have hrun : (RWProtocol.query q next).run v = (next r).run v := by
      show (next (rwAnswer v q)).run v = (next r).run v; rw [hr]
    have hqu : (RWProtocol.query q next).queriesUsed v = 1 + (next r).queriesUsed v := by
      show 1 + (next (rwAnswer v q)).queriesUsed v = 1 + (next r).queriesUsed v; rw [hr]
    refine ⟨v, g, hv.of_extends hE', hout, hnon, ?_, le_trans hg_ub (div_le_div_of_nonneg_right hle' hfac_pos.le), ?_⟩
    · rw [hqu, pow_add, pow_one, ← mul_assoc]
      have h1 : S.box.gap / (8 * ((n : ℚ) - 1)) * (1 / (8 * ((n : ℚ) - 1)) ^ 2) ≤
          S'.box.gap / (8 * ((n : ℚ) - 1)) := by
        have hrew : S.box.gap / (8 * ((n : ℚ) - 1)) * (1 / (8 * ((n : ℚ) - 1)) ^ 2) =
            S.box.gap / (8 * ((n : ℚ) - 1)) ^ 2 / (8 * ((n : ℚ) - 1)) := by ring
        rw [hrew]; exact div_le_div_of_nonneg_right hg' hfac_pos.le
      have hpow_nn : 0 ≤ (1 / (8 * ((n : ℚ) - 1)) ^ 2) ^ ((next r).queriesUsed v) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_right h1 hpow_nn) hg_lb
    · rw [hrun]; exact hmain
/-! ### `n = 3` Quantitative & Exact Impossibility Instantiation -/
/-- Adversary parameters for the `n = 3` centered 5-region Stromquist system (`w1 = 6 / 100`). -/
def sqParams3 : SqParams 3 where
  hn := le_refl 3
  w1 := 6/100
  xL0 := 1/5
  xR0 := 2/5
  base := sqR1Mass
  act := id
  initRef := stromquistBaselineProfile
  hxL0 := by norm_num
  hxR0 := by norm_num
  act_inj := Function.injective_id
  nonact_zero := fun i hi => absurd rfl (hi i)
/-- Initial `n = 3` adversary state on `W_x = [1/5, 2/5]` with gap `6 / 100`. -/
def sqInitState : SqStateGen sqParams3 :=
  ⟨ncInitBox (le_refl 3) (6/100) (by norm_num), 1/5, 2/5, stromquistBaselineProfile, fun _ => []⟩
/-- Exact agreement of `(genPsi1, genPsi2)` with `(sqPsi1, sqPsi2)` at `n = 3`. -/
theorem genPsi_eq_sqPsi (v : Fin 3 → CakeVal) (z : ℚ) : genPsi1 (6/100) sqR1Mass id v z = sqPsi1 v z ∧ genPsi2 (6/100)
    sqR1Mass id v z = sqPsi2 v z := by unfold genPsi1 genPsi2 sqPsi1 sqPsi2; norm_num [sqR1Mass]; constructor <;> ring
/-- The initial `n = 3` adversary state satisfies `SqStateGen.Inv`. -/
theorem sqInitState_inv : sqInitState.Inv := by
  have hrig := stromquistBaseline_envyFree.1; obtain ⟨hout_l, hout_r⟩ := sqRigid_forms_outside hrig
  refine ⟨le_refl _, by norm_num [sqInitState], le_refl _, fun _ _ _ => rfl,
    fun i hi => absurd rfl (hi i), ?_, ?_, ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro j z hz1 hz2; change 1/5 ≤ z at hz1; change z ≤ 2/5 at hz2
    have hs := (sqFullCells_cdf_spec j (wxCells := [⟨1/5, 2/5, 6/100⟩])
      ⟨rfl, by norm_num, rfl⟩ (by simp [plCellsMass])).2.1 z hz1 hz2
    change plCdfAux z (sqFullCells j [⟨1/5, 2/5, 6/100⟩]) =
      sqR1Mass j + 0 + (6/100 - 0) * ((z - 1/5) / (2/5 - 1/5)); rw [hs]; by_cases hz : z ≤ 1/5
    (· rw [le_antisymm hz hz1]; norm_num [plCdfAux]); (· simp only [plCdfAux, hz, hz2, ↓reduceIte]; ring)
  · intro z hz0 hz1; obtain ⟨a, b⟩ := hout_l z hz0 hz1; obtain ⟨e1, e2⟩ := genPsi_eq_sqPsi stromquistBaselineProfile z
    change genPsi1 (6/100) sqR1Mass id stromquistBaselineProfile z ≤ -(6/100) ∧
      genPsi2 (6/100) sqR1Mass id stromquistBaselineProfile z ≤ -(6/100); rw [e1, e2]; exact ⟨by linarith, by linarith⟩
  · intro z hz0 hz1; obtain ⟨a, b⟩ := hout_r z hz0 hz1; obtain ⟨e1, e2⟩ := genPsi_eq_sqPsi stromquistBaselineProfile z
    change (6/100 : ℚ) ≤ genPsi1 (6/100) sqR1Mass id stromquistBaselineProfile z ∧
      (6/100 : ℚ) ≤ genPsi2 (6/100) sqR1Mass id stromquistBaselineProfile z
    rw [e1, e2]; exact ⟨by linarith, by linarith⟩
/-- **Stromquist ('08) Query-Sensitive Lower Bound:** complete output suffers envy `≥ (1/800) * (1/256)^q`. -/
theorem stromquist_queries_envy_lb (p : RWProtocol 3 (ContiguousAllocation 3)) : ∃ v : Fin 3 → CakeVal,
    IsStromquistRigid v ∧ ((p.run v).toAllocation.IsComplete → ∃ i j : Fin 3, (v i).allocVal ((p.run
    v).toAllocation.pieces i) + (1/800) * (1/256 : ℚ) ^ (p.queriesUsed v) ≤ (v i).allocVal ((p.run
    v).toAllocation.pieces j)) := by
  obtain ⟨v, g, _, hout, _, hg_lb, hg_ub, hmain⟩ := SqStateGen.run_adversary p sqInitState sqInitState_inv
  have hrig0 := stromquistBaseline_envyFree.1; have hrig : IsStromquistRigid v := fun i =>
    ⟨fun z h0 h1 => by rw [hout i z (Or.inl h1)]; exact (hrig0 i).1 z h0 h1,
     fun z h0 h1 => by rw [hout i z (Or.inr h0)]; exact (hrig0 i).2.1 z h0 h1,
     fun z h0 h1 => by rw [hout i z (Or.inr (show (2/5 : ℚ) ≤ z by linarith))]; exact (hrig0 i).2.2.1 z h0 h1,
     fun z h0 h1 => by rw [hout i z (Or.inr (show (2/5 : ℚ) ≤ z by linarith))]; exact (hrig0 i).2.2.2 z h0 h1⟩
  refine ⟨v, hrig, fun hc => ?_⟩; obtain ⟨c, σ, hσ, hc0, hc1, hc_mono, hpiece, hsep⟩ := hmain hc
  have hg_lb' : (3/800 : ℚ) * (1/256 : ℚ) ^ (p.queriesUsed v) ≤ g := by
    dsimp only [sqInitState, sqParams3, ncInitBox] at hg_lb; norm_num at hg_lb; exact hg_lb
  have hg_ub' : g ≤ 3/800 := by dsimp only [sqInitState, sqParams3, ncInitBox] at hg_ub; norm_num at hg_ub; exact hg_ub
  have hg_pos : 0 < g := lt_of_lt_of_le (by positivity) hg_lb'; obtain ⟨e1, e2⟩ := genPsi_eq_sqPsi v (c 1)
  have hsep' : (sqPsi1 v (c 1) ≤ -g ∧ sqPsi2 v (c 1) ≤ -g) ∨ (g ≤ sqPsi1 v (c 1) ∧ g ≤ sqPsi2 v (c 1)) := by
    dsimp only [sqParams3] at hsep
    change (genPsi1 (6/100) sqR1Mass id v (c 1) ≤ -g ∧ genPsi2 (6/100) sqR1Mass id v (c 1) ≤ -g) ∨
      (g ≤ genPsi1 (6/100) sqR1Mass id v (c 1) ∧ g ≤ genPsi2 (6/100) sqR1Mass id v (c 1)) at hsep; rwa [e1, e2] at hsep
  have hx0 : 0 ≤ c 1 := (by rw [← hc0]; exact hc_mono 0); have hxy : c 1 ≤ c 2 := hc_mono 1
  have hy1 : c 2 ≤ 1 := (by rw [← hc1]; exact hc_mono 2); have hp0 : (p.run v).piece (σ 0) = (0, c 1) := by
    have h0 : c ((0 : Fin 3).castSucc) = 0 := hc0; rw [hpiece 0, h0]; rfl
  have hp2 : (p.run v).piece (σ 2) = (c 2, 1) := by have h3 : c ((2 : Fin 3).succ) = 1 := hc1; rw [hpiece 2, h3]; rfl
  obtain ⟨i, j, hij⟩ := stromquist_rigid_envy_lb hrig hx0 hxy hy1 hσ hp0 (hpiece 1) hp2 hg_pos (by linarith) hsep'
  exact ⟨i, j, by linarith⟩
/-- **Stromquist ('08) Depth-`d` Bound:** depth-`d` contiguous 3-agent RW protocol has envy `≥ (1/800)*(1/256)^d`. -/
theorem stromquist_quantitative_envy_lb {d : Nat} (p : RWProtocol 3 (ContiguousAllocation 3)) (hd : p.DepthLe d) : ∃ v
    : Fin 3 → CakeVal, IsStromquistRigid v ∧ ((p.run v).toAllocation.IsComplete → ∃ i j : Fin 3, (v i).allocVal ((p.run
    v).toAllocation.pieces i) + (1/800) * (1/256 : ℚ) ^ d ≤ (v i).allocVal ((p.run v).toAllocation.pieces j)) := by
  obtain ⟨v, hrig, h⟩ := stromquist_queries_envy_lb p; refine ⟨v, hrig, fun hc => ?_⟩; obtain ⟨i, j, hij⟩ := h hc
  have hpow : (1/256 : ℚ) ^ d ≤ (1/256 : ℚ) ^ (p.queriesUsed v) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (RWProtocol.queriesUsed_le_of_depthLe hd v)
  exact ⟨i, j, by linarith⟩
/-- No depth-`d` RW protocol guarantees complete contiguous `ε`-EF for `n = 3` when `ε < (1/800) * (1/256)^d`. -/
theorem stromquist_no_eps_envyFree_of_depthLe {d : Nat} (p : RWProtocol 3 (ContiguousAllocation 3)) (hd : p.DepthLe d)
    {ε : ℚ} (hε : ε < (1/800) * (1/256 : ℚ) ^ d) : ∃ v : Fin 3 → CakeVal, ¬ ((p.run v).toAllocation.IsComplete ∧
    IsEpsEnvyFree ε v (p.run v).toAllocation) := by
  obtain ⟨v, _, h⟩ := stromquist_quantitative_envy_lb p hd
  exact ⟨v, fun ⟨hc, hef⟩ => by obtain ⟨i, j, hij⟩ := h hc; linarith [hef i j]⟩
/-- **Stromquist ('08) Impossibility (`n = 3`):** no finite RW protocol guarantees complete exact contiguous EF. -/
theorem stromquist_impossibility_n3 (p : RWProtocol 3 (ContiguousAllocation 3)) : ∃ v : Fin 3 → CakeVal,
    IsStromquistRigid v ∧ ¬ ((p.run v).toAllocation.IsComplete ∧ IsEnvyFree v (p.run v).toAllocation) := by
  obtain ⟨v, hrig, h⟩ := stromquist_queries_envy_lb p; refine ⟨v, hrig, fun ⟨hc, hef⟩ => ?_⟩; obtain ⟨i, j, hij⟩ := h hc
  have hpow : 0 < (1/800 : ℚ) * (1/256 : ℚ) ^ (p.queriesUsed v) := (by positivity); linarith [hef i j]
/-! ### General `n ≥ 3` Impossibility Instantiation (`stromquist_impossibility_ge3`) -/
/-- Adversary parameters for the `n`-cycle rigid family (`n ≥ 4`). -/
def ncParams (n : Nat) (hn : 4 ≤ n) : SqParams n where
  hn := by omega
  w1 := ncW1 n
  xL0 := ncR n 0
  xR0 := ncL n 1
  base := ncActiveBase n
  act := ncActiveIdx hn
  initRef := ncBaselineVal n hn
  hxL0 := ncR_nn hn 0
  hxR0 := by
    obtain ⟨_, hRn1, hLR, _, _, hRmo, _⟩ := ncLR_props hn
    rw [← hRn1]; exact le_trans (hLR 1).le (hRmo 1 (n - 1) (by omega))
  act_inj := fun a b hab => by
    have := congrArg Fin.val hab; fin_cases a <;> fin_cases b <;> simp [ncActiveIdx] at this ⊢ <;> omega
  nonact_zero := fun i hi z hz => by
    obtain ⟨_, _, hLR, _, hLmo, _, _⟩ := ncLR_props hn; have hi_lo : 2 ≤ i.val := by
      have h0 : i.val ≠ 0 := fun h => hi 0 (Fin.ext h); have h1 : i.val ≠ 1 := fun h => hi 1 (Fin.ext h); omega
    have hi_hi : i.val ≤ n - 2 := by have hn1 : i.val ≠ n - 1 := fun h => hi 2 (Fin.ext h); have := i.isLt; omega
    have hzR : z ≤ ncR n (i.val - 1) := le_trans hz (le_trans (hLmo 1 (i.val - 1) (by omega)) (hLR _).le)
    by_cases hin2 : i.val = n - 2
    · exact (ncBaseline_cdf_n2 hn i hin2).1 z (by simpa [show n - 3 = i.val - 1 by omega] using hzR)
    · exact (ncBaseline_cdf_mid hn i hi_lo (by omega)).1 z hzR
/-- Initial `n`-cycle adversary state (`n ≥ 4`). -/
def ncInitState (n : Nat) (hn : 4 ≤ n) : SqStateGen (ncParams n hn) :=
  ⟨ncInitBox (by omega) (ncW1 n) (ncW_bounds hn).1, ncR n 0, ncL n 1, ncBaselineVal n hn, fun _ => []⟩
/-- Exact agreement of `(genPsi1, genPsi2)` with `(ncPsi1, ncPsi2)` for `n ≥ 4`. -/
theorem genPsi_eq_ncPsi {n : Nat} (hn : 4 ≤ n) (v : Fin n → CakeVal) (z : ℚ) :
    genPsi1 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) v z = ncPsi1 n hn v z ∧
    genPsi2 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) v z = ncPsi2 n hn v z := by
  unfold genPsi1 genPsi2 ncPsi1 ncPsi2 ncActiveBase; constructor <;> ring
/-- The initial `n`-cycle adversary state satisfies `SqStateGen.Inv`. -/
theorem ncInitState_inv (n : Nat) (hn : 4 ≤ n) : (ncInitState n hn).Inv := by
  obtain ⟨_, _, _, hRL, _, _, _⟩ := ncLR_props hn; obtain ⟨hw1, _, _, _, _⟩ := ncW_bounds hn
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hrig : IsNCycleRigid n hn (ncBaselineVal n hn) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨hout_l, hout_r⟩ := ncRigid_forms_outside hn hrig
  refine ⟨le_refl _, hRL 0, le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_,
    (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro j z hz1 hz2; change (ncBaselineVal n hn (ncActiveIdx hn j)).cdf z =
      ncActiveBase n j + 0 + (ncW1 n - 0) * ((z - ncR n 0) / (ncL n 1 - ncR n 0)); fin_cases j
    · rw [(ncBaseline_cdf_0 hn _ rfl).2.2.2.2.1 z hz1 hz2]; unfold ncActiveBase; ring
    · rw [(ncBaseline_cdf_1 hn _ rfl).2.1 z hz1 hz2]; unfold ncActiveBase; ring
    · rw [(ncBaseline_cdf_n1 hn _ rfl).2.2.2.1 z hz1 hz2]; unfold ncActiveBase; ring
  · intro z hz0 hz1; obtain ⟨a, b⟩ := hout_l z hz0 hz1; obtain ⟨e1, e2⟩ := genPsi_eq_ncPsi hn (ncBaselineVal n hn) z
    change genPsi1 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) (ncBaselineVal n hn) z ≤ -ncW1 n ∧
      genPsi2 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) (ncBaselineVal n hn) z ≤ -ncW1 n
    rw [e1, e2]; exact ⟨by nlinarith, by nlinarith⟩
  · intro z hz0 hz1; obtain ⟨a, b⟩ := hout_r z hz0 hz1; obtain ⟨e1, e2⟩ := genPsi_eq_ncPsi hn (ncBaselineVal n hn) z
    change ncW1 n ≤ genPsi1 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) (ncBaselineVal n hn) z ∧
      ncW1 n ≤ genPsi2 (ncW1 n) (ncActiveBase n) (ncActiveIdx hn) (ncBaselineVal n hn) z
    rw [e1, e2]; exact ⟨by nlinarith, by nlinarith⟩
/-- **Stromquist ('08) General Impossibility (`n ≥ 3`):** no finite RW protocol guarantees complete contiguous EF. -/
theorem stromquist_impossibility_ge3 {n : Nat} (hn : 3 ≤ n) (p : RWProtocol n (ContiguousAllocation n)) : ∃ v : Fin n →
    CakeVal, ¬ ((p.run v).toAllocation.IsComplete ∧ IsEnvyFree v (p.run v).toAllocation) := by
  by_cases hn3 : n = 3
  · subst hn3; obtain ⟨v, _, h⟩ := stromquist_impossibility_n3 p; exact ⟨v, h⟩
  · have hn4 : 4 ≤ n := (by omega); obtain ⟨v, g, _, hout, hnon, hg_lb, _, hmain⟩ :=
      SqStateGen.run_adversary p (ncInitState n hn4) (ncInitState_inv n hn4); have hrig : IsNCycleRigid n hn4 v :=
      ⟨hout, fun i hlo hhi => hnon i (fun j hj => by
        have := congrArg Fin.val hj; fin_cases j <;> simp [ncParams, ncActiveIdx] at this <;> omega)⟩
    have hnQ : (4 : ℚ) ≤ (n : ℚ) := (by exact_mod_cast hn4); have hw1 : 0 < ncW1 n := (ncW_bounds hn4).1
    have hfac_pos : (0 : ℚ) < 8 * ((n : ℚ) - 1) := (by linarith); have hg_pos : 0 < g := by
      have hpos_init : 0 < (ncInitState n hn4).box.gap / (8 * ((n : ℚ) - 1)) *
          (1 / (8 * ((n : ℚ) - 1)) ^ 2) ^ (p.queriesUsed v) := by
        have hbg : (ncInitState n hn4).box.gap = ncW1 n := rfl; rw [hbg]; positivity
      exact lt_of_lt_of_le hpos_init hg_lb
    refine ⟨v, fun ⟨hc, hef⟩ => ?_⟩; obtain ⟨c, σ, hσ, hc0, hc1, hc_mono, hpiece, hsep⟩ := hmain hc
    obtain ⟨e1, e2⟩ := genPsi_eq_ncPsi hn4 v (c ⟨1, by omega⟩)
    have hsep' : (ncPsi1 n hn4 v (c ⟨1, by omega⟩) ≤ -g ∧ ncPsi2 n hn4 v (c ⟨1, by omega⟩) ≤ -g) ∨ (g ≤ ncPsi1 n hn4 v
      (c ⟨1, by omega⟩) ∧ g ≤ ncPsi2 n hn4 v (c ⟨1, by omega⟩)) := by
      dsimp only [ncParams] at hsep; rwa [e1, e2] at hsep
    exact nCycle_rigid_no_ef hn4 hrig hef hσ hc0 hc1 hc_mono hpiece hg_pos hsep'
/-! ## Section 4: Selfridge–Conway Non-Contiguous Protocol, `n = 3` Separation & Aziz–Mackenzie -/
/-- Cut `I` into 3 equal-value subintervals for `cutter` in `≤ 2` `cut` queries (`0` when `mass ≤ 0`). -/
def scCutThirds {Out : Type} (cutter : Fin 3) (I : CakeInterval) (mass : ℚ)
    (k : CakeInterval → CakeInterval → CakeInterval → RWProtocol 3 Out) : RWProtocol 3 Out :=
  if mass ≤ 0 then
    k (I.1, I.1) (I.1, I.1) I
  else
    .query (.cut cutter I.1 (mass / 3)) fun y1 =>
      .query (.cut cutter y1 (mass / 3)) fun y2 =>
        k (I.1, y1) (y1, y2) (y2, I.2)
/-- Monotonicity of `RWProtocol.DepthLe` in the depth bound. -/
theorem rwProtocol_depthLe_mono {n : Nat} {Out : Type} {a b : Nat} {p : RWProtocol n Out}
    (hab : a ≤ b) (hp : p.DepthLe a) : p.DepthLe b := by
  induction p generalizing a b with
  | output _ => cases b <;> trivial
  | query q next ih =>
    cases a with
    | zero => cases hp
    | succ a' =>
      cases b with
      | zero => omega | succ b' => exact fun r => ih r (by omega) (hp r)
/-- `scCutThirds` adds at most `2` to protocol depth. -/
theorem scCutThirds_depthLe {Out : Type} {d : Nat} (cutter : Fin 3) (I : CakeInterval) (mass : ℚ) (k : CakeInterval →
    CakeInterval → CakeInterval → RWProtocol 3 Out) (hk : ∀ T0 T1 T2, (k T0 T1 T2).DepthLe d) : (scCutThirds cutter I
    mass k).DepthLe (d + 2) := by
  unfold scCutThirds; split_ifs; (· exact rwProtocol_depthLe_mono (by omega) (hk _ _ _)); (· exact fun _ _ => hk _ _ _)
/-- Specification of `scCutThirds`: 3 valid disjoint subintervals partitioning `I` valued equally by `cutter`. -/
theorem scCutThirds_run {Out : Type} (cutter : Fin 3) (I : CakeInterval) (mass : ℚ) (v : Fin 3 → CakeVal) (hI :
    I.Valid) (hmass : mass = (v cutter).pieceVal I.1 I.2) (k : CakeInterval → CakeInterval → CakeInterval → RWProtocol
    3 Out) : ∃ T0 T1 T2 : CakeInterval, (scCutThirds cutter I mass k).run v = (k T0 T1 T2).run v ∧ T0.1 = I.1 ∧ T0.2 =
    T1.1 ∧ T1.2 = T2.1 ∧ T2.2 = I.2 ∧ T0.Valid ∧ T1.Valid ∧ T2.Valid ∧ (v cutter).pieceVal T0.1 T0.2 = (v
    cutter).pieceVal T1.1 T1.2 ∧ (v cutter).pieceVal T1.1 T1.2 = (v cutter).pieceVal T2.1 T2.2 := by
  have hI_val : (v cutter).pieceVal I.1 I.2 = (v cutter).cdf I.2 - (v cutter).cdf I.1 := by
    simp [CakeVal.pieceVal, hI.2.1]
  have hmass_nn : 0 ≤ mass := (by rw [hmass]; exact (v cutter).pieceVal_nonneg hI); unfold scCutThirds
  by_cases hm0 : mass ≤ 0
  · simp only [hm0, ↓reduceIte]; have hm_eq : mass = 0 := le_antisymm hm0 hmass_nn
    refine ⟨(I.1, I.1), (I.1, I.1), I, rfl, rfl, rfl, rfl, rfl, ⟨hI.1, le_refl _, le_trans hI.2.1 hI.2.2⟩, ⟨hI.1,
      le_refl _, le_trans hI.2.1 hI.2.2⟩, hI, ?_, ?_⟩
    · simp [CakeVal.pieceVal]
    · have h0 : (v cutter).pieceVal I.1 I.1 = 0 := (by simp [CakeVal.pieceVal]); rw [h0, ← hmass, hm_eq]
  · simp only [hm0, ↓reduceIte]; have hm_pos : 0 < mass := lt_of_not_ge hm0; have hcI2 : (v cutter).cdf I.2 ≤ 1 := by
      have := (v cutter).mono I.2 1 (le_trans hI.1 hI.2.1) hI.2.2 (le_refl 1); rwa [(v cutter).cdf_one] at this
    have hsum1 : (v cutter).cdf I.1 + mass / 3 ≤ 1 := by linarith
    obtain ⟨hy1_ge, hy1_le1, hy1_cdf⟩ := (v cutter).cutFn_spec I.1 (mass / 3)
      hI.1 (le_trans hI.2.1 hI.2.2) (by linarith) hsum1
    set y1 := (v cutter).cutFn I.1 (mass / 3); have hy1_lt : y1 < I.2 := by
      by_contra hge; push Not at hge; have hmo := (v cutter).mono I.2 y1 (le_trans hI.1 hI.2.1) hge hy1_le1; linarith
    have hsum2 : (v cutter).cdf y1 + mass / 3 ≤ 1 := by linarith
    obtain ⟨hy2_ge, hy2_le1, hy2_cdf⟩ := (v cutter).cutFn_spec y1 (mass / 3)
      (le_trans hI.1 hy1_ge) hy1_le1 (by linarith) hsum2
    set y2 := (v cutter).cutFn y1 (mass / 3); have hy2_lt : y2 < I.2 := by
      by_contra hge; push Not at hge; have hmo := (v cutter).mono I.2 y2 (le_trans hI.1 hI.2.1) hge hy2_le1; linarith
    refine ⟨(I.1, y1), (y1, y2), (y2, I.2), rfl, rfl, rfl, rfl, rfl, ⟨hI.1, hy1_ge, hy1_le1⟩, ⟨le_trans hI.1 hy1_ge,
      hy2_ge, hy2_le1⟩, ⟨le_trans hI.1 (le_trans hy1_ge hy2_ge), hy2_lt.le, hI.2.2⟩, ?_, ?_⟩
    · change (v cutter).pieceVal I.1 y1 = (v cutter).pieceVal y1 y2; unfold CakeVal.pieceVal
      simp only [hy1_ge, hy2_ge, ↓reduceIte, hy1_cdf, hy2_cdf]; ring
    · change (v cutter).pieceVal y1 y2 = (v cutter).pieceVal y2 I.2; unfold CakeVal.pieceVal
      simp only [hy2_ge, hy2_lt.le, ↓reduceIte, hy1_cdf, hy2_cdf]; linarith
/-- Build `Allocation 3` assigning agent `i` pieces `[M i, R i]` given validity and pairwise disjointness. -/
def mkSCAllocation (M R : Fin 3 → CakeInterval) (hMv : ∀ i, (M i).Valid) (hRv : ∀ i, (R i).Valid) (hMM : ∀ i j, i ≠ j →
    (M i).Disjoint (M j)) (hRR : ∀ i j, i ≠ j → (R i).Disjoint (R j)) (hMR : ∀ i j, (M i).Disjoint (R j)) : Allocation
    3 where
  pieces i := [M i, R i]
  valid i I hI := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI; rcases hI with rfl | rfl
    (· exact hMv i); (· exact hRv i)
  disjoint_agents i j hij I hI J hJ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI hJ
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl
    (· exact hMM i j hij); (· exact hMR i j); (· exact (hMR j i).symm); (· exact hRR i j hij)
  disjoint_self i := by
    rw [List.pairwise_cons]; exact ⟨fun J hJ => by simp only [List.mem_singleton] at hJ; rw [hJ]; exact hMR i i,
      List.pairwise_singleton _ _⟩
/-- Fallback valid `Allocation 3` assigning empty piece lists (unreachable on valid protocol runs). -/
def emptySCAllocation : Allocation 3 where
  pieces _ := []
  valid _ _ h := by cases h
  disjoint_agents _ _ _ _ h := by cases h
  disjoint_self _ := List.Pairwise.nil
/-- Decidable validity check for a cake interval. -/
instance instDecidableCakeIntervalValid (I : CakeInterval) : Decidable I.Valid :=
  inferInstanceAs (Decidable (0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 1))
/-- Decidable interior-disjointness check for two cake intervals. -/
instance instDecidableCakeIntervalDisjoint (I J : CakeInterval) : Decidable (I.Disjoint J) :=
  inferInstanceAs (Decidable (I.2 ≤ J.1 ∨ J.2 ≤ I.1))
/-- Construct a valid `Allocation 3` from two 3-tuples of intervals `M` and `R`, returning `emptySCAllocation` if any
validity or disjointness check fails (never reached on valid runs). -/
def safeSCAllocation (M R : Fin 3 → CakeInterval) : Allocation 3 :=
  if h : (∀ i, (M i).Valid) ∧ (∀ i, (R i).Valid) ∧
      (∀ i j, i ≠ j → (M i).Disjoint (M j)) ∧
      (∀ i j, i ≠ j → (R i).Disjoint (R j)) ∧
      (∀ i j, (M i).Disjoint (R j)) then
    mkSCAllocation M R h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else emptySCAllocation
/-- When all validity and disjointness invariants hold, `safeSCAllocation` equals `mkSCAllocation`. -/
theorem safeSCAllocation_eq {M R : Fin 3 → CakeInterval} (hMv : ∀ i, (M i).Valid) (hRv : ∀ i, (R i).Valid) (hMM : ∀ i
    j, i ≠ j → (M i).Disjoint (M j)) (hRR : ∀ i j, i ≠ j → (R i).Disjoint (R j)) (hMR : ∀ i j, (M i).Disjoint (R j)) :
    safeSCAllocation M R = mkSCAllocation M R hMv hRv hMM hRR hMR := by
  unfold safeSCAllocation
  have h : (∀ i, (M i).Valid) ∧ (∀ i, (R i).Valid) ∧ (∀ i j, i ≠ j → (M i).Disjoint (M j)) ∧ (∀ i j, i ≠ j → (R
    i).Disjoint (R j)) ∧ (∀ i j, (M i).Disjoint (R j)) := ⟨hMv, hRv, hMM, hRR, hMR⟩; split_ifs
  rfl
/-- Second trimming pick: Agent `0` evaluates `(remA, remB)` (`2` `eval`s) and picks favorite; `cutter` gets other. -/
def scTrimSecondPick (first : Fin 3) (M : Fin 3 → CakeInterval)
    (rFirst remA remB : CakeInterval) : RWProtocol 3 (Allocation 3) :=
  .query (.eval 0 remA.1 remA.2) fun zA =>
    .query (.eval 0 remB.1 remB.2) fun zB =>
      if zA ≥ zB then
        .output (safeSCAllocation M (fun i => if i = 0 then remA else if i = first then rFirst else remB))
      else
        .output (safeSCAllocation M (fun i => if i = 0 then remB else if i = first then rFirst else remA))
/-- Selfridge–Conway trimming continuation: `first` picks (`2` `eval`s), then `scTrimSecondPick` (`2` `eval`s). -/
def scTrimCont (first : Fin 3) (M : Fin 3 → CakeInterval) (firstMass : ℚ)
    (T0 T1 T2 : CakeInterval) : RWProtocol 3 (Allocation 3) :=
  .query (.eval first T0.1 T0.2) fun f0 =>
    .query (.eval first T1.1 T1.2) fun f1 =>
      let f2 := firstMass - f0 - f1
      if f0 ≥ f1 ∧ f0 ≥ f2 then scTrimSecondPick first M T0 T1 T2
      else if f1 ≥ f2 then scTrimSecondPick first M T1 T0 T2
      else scTrimSecondPick first M T2 T0 T1
/-- Selfridge–Conway trimming sub-protocol (`≤ 6` queries): `cutter` cuts `T` into thirds, then `scTrimCont` runs. -/
def scTrimPhase (first cutter : Fin 3) (M : Fin 3 → CakeInterval) (T : CakeInterval)
    (cutterMass firstMass : ℚ) : RWProtocol 3 (Allocation 3) :=
  scCutThirds cutter T cutterMass (scTrimCont first M firstMass)
/-- `scTrimSecondPick` has depth at most `2`. -/
theorem scTrimSecondPick_depthLe (first : Fin 3) (M : Fin 3 → CakeInterval) (rFirst remA remB : CakeInterval) :
    (scTrimSecondPick first M rFirst remA remB).DepthLe 2 := by
  intro zA zB; dsimp only [scTrimSecondPick]; split_ifs <;> trivial
/-- `scTrimPhase` has depth at most `6`. -/
theorem scTrimPhase_depthLe (first cutter : Fin 3) (M : Fin 3 → CakeInterval) (T : CakeInterval) (cutterMass firstMass
    : ℚ) : (scTrimPhase first cutter M T cutterMass firstMass).DepthLe 6 := by
  refine scCutThirds_depthLe cutter T cutterMass (scTrimCont first M firstMass) (fun T0 T1 T2 => ?_); intro f0 f1
  dsimp only [scTrimCont]; split_ifs <;> exact scTrimSecondPick_depthLe _ _ _ _ _
/-- `scTrimPhase` outputs a complete EF `Allocation 3` under main-cake EF and Agent-`0` domination of `first` by `T`. -/
theorem scTrimPhase_correct (v : Fin 3 → CakeVal) {first cutter : Fin 3}
    (hf0 : first ≠ 0) (hc0 : cutter ≠ 0) (hfc : first ≠ cutter)
    {M : Fin 3 → CakeInterval} {T : CakeInterval}
    (hMv : ∀ i, (M i).Valid) (hTv : T.Valid)
    (hMM : ∀ i j, i ≠ j → (M i).Disjoint (M j)) (hMT : ∀ i, (M i).Disjoint T)
    (hsumLen : (M 0).len + (M 1).len + (M 2).len + T.len = 1)
    {cutterMass firstMass : ℚ}
    (hcm : cutterMass = (v cutter).pieceVal T.1 T.2)
    (hfm : firstMass = (v first).pieceVal T.1 T.2)
    (hef_f : ∀ j, (v first).pieceVal (M j).1 (M j).2 ≤ (v first).pieceVal (M first).1 (M first).2)
    (hef_c : ∀ j, (v cutter).pieceVal (M j).1 (M j).2 ≤ (v cutter).pieceVal (M cutter).1 (M cutter).2)
    (h0_c : (v 0).pieceVal (M cutter).1 (M cutter).2 ≤ (v 0).pieceVal (M 0).1 (M 0).2)
    (h0_dom : (v 0).pieceVal (M first).1 (M first).2 + (v 0).pieceVal T.1 T.2 ≤ (v 0).pieceVal (M 0).1 (M 0).2) :
    let A := (scTrimPhase first cutter M T cutterMass firstMass).run v
    A.IsComplete ∧ IsEnvyFree v A := by
  obtain ⟨T0, T1, T2, hrun, hT01, h01, h12, hT22, hV0, hV1, hV2, hEq1, hEq2⟩ :=
    scCutThirds_run cutter T cutterMass v hTv hcm (scTrimCont first M firstMass)
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = first ∨ i = cutter := fun i => by
    fin_cases first <;> fin_cases cutter <;> fin_cases i <;>
      first | exact absurd rfl hf0 | exact absurd rfl hc0 | exact absurd rfl hfc |
        exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have hT_sub : ∀ X ∈ [T0, T1, T2], T.1 ≤ X.1 ∧ X.2 ≤ T.2 := by
    intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with rfl | rfl | rfl
    · exact ⟨le_of_eq hT01.symm, by linarith [h01, h12, hT22, hV1.2.1, hV2.2.1]⟩
    · exact ⟨by linarith [hT01, h01, hV0.2.1], by linarith [h12, hT22, hV2.2.1]⟩
    · exact ⟨by linarith [hT01, h01, h12, hV0.2.1, hV1.2.1], le_of_eq hT22⟩
  have hDisjT : ∀ i, ∀ X ∈ [T0, T1, T2], (M i).Disjoint X := by
    intro i X hX; obtain ⟨h1, h2⟩ := hT_sub X hX; rcases hMT i with h | h
    (· exact Or.inl (le_trans h h1)); (· exact Or.inr (le_trans h2 h))
  have hT01_d : T0.Disjoint T1 := Or.inl (le_of_eq h01)
  have hT02_d : T0.Disjoint T2 := Or.inl (by linarith [h01, h12, hV1.2.1])
  have hT12_d : T1.Disjoint T2 := Or.inl (le_of_eq h12)
  have hTsumLen : T0.len + T1.len + T2.len = T.len := by unfold CakeInterval.len; linarith [hT01, h01, h12, hT22]
  have hTsumVal : ∀ u : CakeVal,
      u.pieceVal T0.1 T0.2 + u.pieceVal T1.1 T1.2 + u.pieceVal T2.1 T2.2 = u.pieceVal T.1 T.2 := by
    intro u; unfold CakeVal.pieceVal; simp only [hV0.2.1, hV1.2.1, hV2.2.1, hTv.2.1, ↓reduceIte]
    rw [hT01, h01, h12, hT22]; ring
  have h0_le_T : ∀ X ∈ [T0, T1, T2], (v 0).pieceVal X.1 X.2 ≤ (v 0).pieceVal T.1 T.2 := by
    intro X hX; have hnn0 := (v 0).pieceVal_nonneg hV0; have hnn1 := (v 0).pieceVal_nonneg hV1
    have hnn2 := (v 0).pieceVal_nonneg hV2; have hs := hTsumVal (v 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with rfl | rfl | rfl <;> linarith
  have finish : ∀ (rF rZ rC : CakeInterval), rF.Valid → rZ.Valid → rC.Valid → rF.Disjoint rZ → rF.Disjoint rC →
      rZ.Disjoint rC → (∀ i, (M i).Disjoint rF) → (∀ i, (M i).Disjoint rZ) → (∀ i, (M i).Disjoint rC) →
      rF.len + rZ.len + rC.len = T.len → (v first).pieceVal rZ.1 rZ.2 ≤ (v first).pieceVal rF.1 rF.2 →
      (v first).pieceVal rC.1 rC.2 ≤ (v first).pieceVal rF.1 rF.2 →
      (v 0).pieceVal rC.1 rC.2 ≤ (v 0).pieceVal rZ.1 rZ.2 → (v 0).pieceVal rF.1 rF.2 ≤ (v 0).pieceVal T.1 T.2 →
      (v cutter).pieceVal rF.1 rF.2 = (v cutter).pieceVal rC.1 rC.2 →
      (v cutter).pieceVal rZ.1 rZ.2 = (v cutter).pieceVal rC.1 rC.2 →
      let R : Fin 3 → CakeInterval := fun i => if i = 0 then rZ else if i = first then rF else rC
      (safeSCAllocation M R).IsComplete ∧ IsEnvyFree v (safeSCAllocation M R) := by
    intro rF rZ rC hvF hvZ hvC hdFZ hdFC hdZC hmF hmZ hmC hlen hff1 hff2 h0zc h0fT hcF hcZ
    let R : Fin 3 → CakeInterval := fun i => if i = 0 then rZ else if i = first then rF else rC
    have hR0 : R 0 = rZ := (by simp [R]); have hRf : R first = rF := (by simp [R, hf0])
    have hRc : R cutter = rC := (by simp [R, hc0, hfc.symm]); have hRv : ∀ i, (R i).Valid := fun i => by
      rcases hfin3 i with rfl | rfl | rfl; (· rwa [hR0]); (· rwa [hRf]); (· rwa [hRc])
    have hRR : ∀ i j, i ≠ j → (R i).Disjoint (R j) := fun i j hij => by
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        first | exact absurd rfl hij | (rw [hR0, hRf]; exact hdFZ.symm) | (rw [hR0, hRc]; exact hdZC) |
          (rw [hRf, hR0]; exact hdFZ) | (rw [hRf, hRc]; exact hdFC) | (rw [hRc, hR0]; exact hdZC.symm) |
          (rw [hRc, hRf]; exact hdFC.symm)
    have hMR : ∀ i j, (M i).Disjoint (R j) := fun i j => by
      rcases hfin3 j with rfl | rfl | rfl; (· rw [hR0]; exact hmZ i)
      (· rw [hRf]; exact hmF i); (· rw [hRc]; exact hmC i)
    dsimp only; rw [safeSCAllocation_eq hMv hRv hMM hRR hMR]; constructor
    · unfold Allocation.IsComplete; simp only [mkSCAllocation, intervalsLen, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Fin.sum_univ_three]
      have hRsum : (R 0).len + (R 1).len + (R 2).len = T.len := (by
        fin_cases first <;> fin_cases cutter <;>
          first | exact absurd rfl hf0 | exact absurd rfl hc0 | exact absurd rfl hfc |
            (dsimp only [R]; norm_num; linarith)); linarith
    · intro i j
      simp only [mkSCAllocation, CakeVal.allocVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hR0]; rcases hfin3 j with rfl | rfl | rfl
        (· rw [hR0]); (· rw [hRf]; have h0z_nn : 0 ≤ (v 0).pieceVal rZ.1 rZ.2 := (v 0).pieceVal_nonneg hvZ; linarith)
        · rw [hRc]; linarith
      · rw [hRf]; have hm := hef_f j; rcases hfin3 j with rfl | rfl | rfl
        (· rw [hR0]; linarith); (· rw [hRf]); (· rw [hRc]; linarith)
      · rw [hRc]; have hm := hef_c j; rcases hfin3 j with rfl | rfl | rfl
        (· rw [hR0]; linarith); (· rw [hRf]; linarith); (· rw [hRc])
  have runSecond : ∀ (rF remA remB : CakeInterval), rF.Valid → remA.Valid → remB.Valid → rF.Disjoint remA →
      rF.Disjoint remB → remA.Disjoint remB → (∀ i, (M i).Disjoint rF) → (∀ i, (M i).Disjoint remA) →
      (∀ i, (M i).Disjoint remB) → rF.len + remA.len + remB.len = T.len →
      (v first).pieceVal remA.1 remA.2 ≤ (v first).pieceVal rF.1 rF.2 →
      (v first).pieceVal remB.1 remB.2 ≤ (v first).pieceVal rF.1 rF.2 →
      (v 0).pieceVal rF.1 rF.2 ≤ (v 0).pieceVal T.1 T.2 →
      (v cutter).pieceVal rF.1 rF.2 = (v cutter).pieceVal remA.1 remA.2 →
      (v cutter).pieceVal remA.1 remA.2 = (v cutter).pieceVal remB.1 remB.2 →
      let A := (scTrimSecondPick first M rF remA remB).run v
      A.IsComplete ∧ IsEnvyFree v A := by
    intro rF remA remB hvF hvA hvB hdFA hdFB hdAB hmF hmA hmB hlen hffA hffB h0fT hcFA hcAB
    dsimp only [scTrimSecondPick, RWProtocol.run, rwAnswer]
    by_cases h2 : (v 0).pieceVal remA.1 remA.2 ≥ (v 0).pieceVal remB.1 remB.2
    · simp only [h2, ↓reduceIte, RWProtocol.run]
      exact finish rF remA remB hvF hvA hvB hdFA hdFB hdAB hmF hmA hmB hlen hffA hffB h2 h0fT (hcFA.trans hcAB) hcAB
    · simp only [h2, ↓reduceIte, RWProtocol.run]
      exact finish rF remB remA hvF hvB hvA hdFB hdFA hdAB.symm hmF hmB hmA (by linarith) hffB hffA
        (le_of_lt (lt_of_not_ge h2)) h0fT hcFA hcAB.symm
  dsimp only [scTrimPhase]; rw [hrun]; dsimp only [scTrimCont, RWProtocol.run, rwAnswer]
  have hf2_eq : firstMass - (v first).pieceVal T0.1 T0.2 - (v first).pieceVal T1.1 T1.2 =
      (v first).pieceVal T2.1 T2.2 := by rw [hfm]; linarith [hTsumVal (v first)]
  by_cases h1 : (v first).pieceVal T0.1 T0.2 ≥ (v first).pieceVal T1.1 T1.2 ∧ (v first).pieceVal T0.1 T0.2 ≥ firstMass -
    (v first).pieceVal T0.1 T0.2 - (v first).pieceVal T1.1 T1.2
  · simp only [h1]; exact runSecond T0 T1 T2 hV0 hV1 hV2 hT01_d hT02_d hT12_d (fun i => hDisjT i T0 (by simp))
      (fun i => hDisjT i T1 (by simp)) (fun i => hDisjT i T2 (by simp)) hTsumLen h1.1 (by linarith [h1.2, hf2_eq])
      (h0_le_T T0 (by simp)) hEq1 hEq2
  · simp only [h1, ↓reduceIte]; by_cases h1' : (v first).pieceVal T1.1 T1.2 ≥
        firstMass - (v first).pieceVal T0.1 T0.2 - (v first).pieceVal T1.1 T1.2
    · simp only [h1', ↓reduceIte]; have hf01 : (v first).pieceVal T0.1 T0.2 ≤ (v first).pieceVal T1.1 T1.2 := by
        by_contra hlt; push Not at hlt; exact h1 ⟨le_of_lt hlt, le_trans h1' (le_of_lt hlt)⟩
      exact runSecond T1 T0 T2 hV1 hV0 hV2 hT01_d.symm hT12_d hT02_d (fun i => hDisjT i T1 (by simp))
        (fun i => hDisjT i T0 (by simp)) (fun i => hDisjT i T2 (by simp)) (by linarith) hf01
        (by linarith [h1', hf2_eq]) (h0_le_T T1 (by simp)) hEq1.symm (hEq1.trans hEq2)
    · simp only [h1', ↓reduceIte]
      have hf12 : (v first).pieceVal T1.1 T1.2 ≤ (v first).pieceVal T2.1 T2.2 := by linarith [lt_of_not_ge h1', hf2_eq]
      have hf02 : (v first).pieceVal T0.1 T0.2 ≤ (v first).pieceVal T2.1 T2.2 := by
        by_contra hlt; push Not at hlt; exact h1 ⟨by linarith, by linarith⟩
      exact runSecond T2 T0 T1 hV2 hV0 hV1 hT02_d.symm hT12_d.symm hT01_d (fun i => hDisjT i T2 (by simp))
        (fun i => hDisjT i T0 (by simp)) (fun i => hDisjT i T1 (by simp)) (by linarith) hf02 hf12
        (h0_le_T T2 (by simp)) (hEq1.trans hEq2).symm hEq1
/-- Stage 3–4 of Selfridge–Conway (`≤ 9` queries): Agent `2` picks main, Agent `1` takes trimmed, `scTrimPhase`. -/
def scAfterTrim (Ihi Imid Ilo : CakeInterval) (vhi vmid t : ℚ) : RWProtocol 3 (Allocation 3) :=
  let Amain : CakeInterval := (Ihi.1, t); let T : CakeInterval := (t, Ihi.2)
  .query (.eval 2 Amain.1 Amain.2) fun cA => .query (.eval 2 Imid.1 Imid.2) fun cB =>
    .query (.eval 2 Ilo.1 Ilo.2) fun cC =>
      let v2T := 1 - cA - cB - cC
      if cA ≥ cB ∧ cA ≥ cC then scTrimPhase 2 1 (fun | 0 => Ilo | 1 => Imid | 2 => Amain) T (vhi - vmid) v2T
      else if cB ≥ cC then scTrimPhase 1 2 (fun | 0 => Ilo | 1 => Amain | 2 => Imid) T v2T (vhi - vmid)
      else scTrimPhase 1 2 (fun | 0 => Imid | 1 => Amain | 2 => Ilo) T v2T (vhi - vmid)
/-- Stage 2–4 of Selfridge–Conway (`≤ 10` queries): Agent `1` trims `Ihi` (`≤ 1` `cut`) and runs `scAfterTrim`. -/
def scFromSorted (Ihi Imid Ilo : CakeInterval) (vhi vmid : ℚ) : RWProtocol 3 (Allocation 3) :=
  if vmid < vhi then .query (.cut 1 Ihi.1 vmid) (scAfterTrim Ihi Imid Ilo vhi vmid)
  else scAfterTrim Ihi Imid Ilo vhi vmid Ihi.2
/-- Sort Agent `1`'s three values `(a0, a1, 1 - a0 - a1)` and invoke `scFromSorted`. -/
def scSelectBranch (P0 P1 P2 : CakeInterval) (a0 a1 : ℚ) : RWProtocol 3 (Allocation 3) :=
  let a2 := 1 - a0 - a1
  if a0 ≥ a1 ∧ a0 ≥ a2 then if a1 ≥ a2 then scFromSorted P0 P1 P2 a0 a1 else scFromSorted P0 P2 P1 a0 a2
  else if a1 ≥ a2 then if a0 ≥ a2 then scFromSorted P1 P0 P2 a1 a0 else scFromSorted P1 P2 P0 a1 a2
  else if a0 ≥ a1 then scFromSorted P2 P0 P1 a2 a0 else scFromSorted P2 P1 P0 a2 a1
/-- **Selfridge–Conway (`n = 3`, `≤ 14` Queries):** Agent `0` cuts thirds, Agent `1` sorts/trims, Agent `2` picks. -/
def selfridgeConwayRWProtocol : RWProtocol 3 (Allocation 3) :=
  .query (.cut 0 0 (1/3)) fun x1 => .query (.cut 0 x1 (1/3)) fun x2 =>
    let P0 : CakeInterval := (0, x1); let P1 : CakeInterval := (x1, x2); let P2 : CakeInterval := (x2, 1)
    .query (.eval 1 P0.1 P0.2) fun a0 => .query (.eval 1 P1.1 P1.2) fun a1 => scSelectBranch P0 P1 P2 a0 a1
/-- `scAfterTrim` has depth at most `9`. -/
theorem scAfterTrim_depthLe (Ihi Imid Ilo : CakeInterval) (vhi vmid t : ℚ) :
    (scAfterTrim Ihi Imid Ilo vhi vmid t).DepthLe 9 := by
  intro cA cB cC; dsimp only [scAfterTrim]; split_ifs <;> exact scTrimPhase_depthLe _ _ _ _ _ _
/-- `scFromSorted` has depth at most `10`. -/
theorem scFromSorted_depthLe (Ihi Imid Ilo : CakeInterval) (vhi vmid : ℚ) :
    (scFromSorted Ihi Imid Ilo vhi vmid).DepthLe 10 := by
  unfold scFromSorted; split_ifs
  · intro t; exact scAfterTrim_depthLe _ _ _ _ _ _
  · exact rwProtocol_depthLe_mono (by omega) (scAfterTrim_depthLe _ _ _ _ _ _)
/-- `selfridgeConwayRWProtocol` has uniform worst-case depth at most `14` queries. -/
theorem selfridgeConway_depthLe : selfridgeConwayRWProtocol.DepthLe 14 := by
  intro x1 x2 a0 a1; dsimp only [selfridgeConwayRWProtocol, scSelectBranch]
  split_ifs <;> exact scFromSorted_depthLe _ _ _ _ _
/-- Correctness of `scAfterTrim`. -/
theorem scAfterTrim_correct (v : Fin 3 → CakeVal) (Ihi Imid Ilo : CakeInterval) (vhi vmid t : ℚ)
    (hIhi : Ihi.Valid) (hImid : Imid.Valid) (hIlo : Ilo.Valid)
    (hdHM : Ihi.Disjoint Imid) (hdHL : Ihi.Disjoint Ilo) (hdML : Imid.Disjoint Ilo)
    (hLsum : Ihi.len + Imid.len + Ilo.len = 1)
    (hVsum : ∀ u : CakeVal, u.pieceVal Ihi.1 Ihi.2 + u.pieceVal Imid.1 Imid.2 + u.pieceVal Ilo.1 Ilo.2 = 1)
    (h0H : (v 0).pieceVal Ihi.1 Ihi.2 = 1/3) (h0M : (v 0).pieceVal Imid.1 Imid.2 = 1/3)
    (h0L : (v 0).pieceVal Ilo.1 Ilo.2 = 1/3)
    (hvhi : vhi = (v 1).pieceVal Ihi.1 Ihi.2) (hvmid : vmid = (v 1).pieceVal Imid.1 Imid.2)
    (hlm : (v 1).pieceVal Ilo.1 Ilo.2 ≤ vmid)
    (ht1 : Ihi.1 ≤ t) (ht2 : t ≤ Ihi.2) (hv1A : (v 1).pieceVal Ihi.1 t = vmid) :
    let A := (scAfterTrim Ihi Imid Ilo vhi vmid t).run v
    A.IsComplete ∧ IsEnvyFree v A := by
  set Amain : CakeInterval := (Ihi.1, t); set T : CakeInterval := (t, Ihi.2)
  have hAv : Amain.Valid := ⟨hIhi.1, ht1, le_trans ht2 hIhi.2.2⟩
  have hTv : T.Valid := ⟨le_trans hIhi.1 ht1, ht2, hIhi.2.2⟩; have hAT : Amain.Disjoint T := Or.inl (le_refl t)
  have hAM : Amain.Disjoint Imid := by rcases hdHM with h | h; (· exact Or.inl (le_trans ht2 h)); (· exact Or.inr h)
  have hAL : Amain.Disjoint Ilo := by rcases hdHL with h | h; (· exact Or.inl (le_trans ht2 h)); (· exact Or.inr h)
  have hTM : Imid.Disjoint T := by rcases hdHM with h | h; (· exact Or.inr h); (· exact Or.inl (le_trans h ht1))
  have hTL : Ilo.Disjoint T := by rcases hdHL with h | h; (· exact Or.inr h); (· exact Or.inl (le_trans h ht1))
  have hLen4 : Amain.len + Imid.len + Ilo.len + T.len = 1 := by
    have : Amain.len + T.len = Ihi.len := (by unfold CakeInterval.len; dsimp [Amain, T]; ring); linarith
  have hAT_val : ∀ u : CakeVal, u.pieceVal Amain.1 Amain.2 + u.pieceVal T.1 T.2 = u.pieceVal Ihi.1 Ihi.2 :=
    fun u => u.pieceVal_add ht1 ht2
  have hv1T : vhi - vmid = (v 1).pieceVal T.1 T.2 := by linarith [hvhi, hv1A, hAT_val (v 1)]
  have hv2T_eq : 1 - (v 2).pieceVal Amain.1 Amain.2 - (v 2).pieceVal Imid.1 Imid.2 -
      (v 2).pieceVal Ilo.1 Ilo.2 = (v 2).pieceVal T.1 T.2 := by linarith [hVsum (v 2), hAT_val (v 2)]
  have run12 : ∀ (M0 M2 : CakeInterval), M0.Valid → M2.Valid → Amain.Disjoint M0 → Amain.Disjoint M2 →
      M2.Disjoint M0 → M0.Disjoint T → M2.Disjoint T → Amain.len + M0.len + M2.len + T.len = 1 →
      (v 0).pieceVal M0.1 M0.2 = 1/3 → (v 0).pieceVal M2.1 M2.2 = 1/3 →
      (v 1).pieceVal M0.1 M0.2 ≤ vmid → (v 1).pieceVal M2.1 M2.2 ≤ vmid →
      (v 2).pieceVal Amain.1 Amain.2 ≤ (v 2).pieceVal M2.1 M2.2 →
      (v 2).pieceVal M0.1 M0.2 ≤ (v 2).pieceVal M2.1 M2.2 →
      let A := (scTrimPhase 1 2 (fun | 0 => M0 | 1 => Amain | 2 => M2) T
        (1 - (v 2).pieceVal Amain.1 Amain.2 - (v 2).pieceVal Imid.1 Imid.2 - (v 2).pieceVal Ilo.1 Ilo.2)
        (vhi - vmid)).run v
      A.IsComplete ∧ IsEnvyFree v A := fun M0 M2 hv0 hv2 hdA0 hdA2 hd20 hd0T hd2T hL4 h00 h02 h10 h12 h2A h20 =>
    let M : Fin 3 → CakeInterval := fun | 0 => M0 | 1 => Amain | 2 => M2
    scTrimPhase_correct v (first := 1) (cutter := 2) (by decide) (by decide) (by decide) (M := M) (T := T)
      (fun i => by fin_cases i <;> assumption) hTv
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact hdA0.symm | exact hd20.symm |
            exact hdA0 | exact hdA2 | exact hd20 | exact hdA2.symm)
      (fun i => by fin_cases i <;> first | exact hd0T | exact hAT | exact hd2T)
      (by dsimp only [M]; linarith) hv2T_eq hv1T
      (fun j => by fin_cases j <;> dsimp only [M] <;> linarith [hvmid, hv1A, h10, h12])
      (fun j => by fin_cases j <;> dsimp only [M] <;> linarith [h2A, h20])
      (by dsimp only [M]; linarith) (by dsimp only [M]; linarith [hAT_val (v 0)])
  dsimp only [scAfterTrim, RWProtocol.run, rwAnswer]
  by_cases hc1 : (v 2).pieceVal Ihi.1 t ≥ (v 2).pieceVal Imid.1 Imid.2 ∧
      (v 2).pieceVal Ihi.1 t ≥ (v 2).pieceVal Ilo.1 Ilo.2
  · simp only [hc1]; let M : Fin 3 → CakeInterval := fun | 0 => Ilo | 1 => Imid | 2 => Amain
    exact scTrimPhase_correct v (first := 2) (cutter := 1) (by decide) (by decide) (by decide) (M := M) (T := T)
      (fun i => by fin_cases i <;> assumption) hTv
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact hdML.symm | exact hAL.symm |
            exact hdML | exact hAM.symm | exact hAL | exact hAM)
      (fun i => by fin_cases i <;> first | exact hTL | exact hTM | exact hAT)
      (by dsimp only [M]; linarith) hv1T hv2T_eq
      (fun j => by fin_cases j <;> dsimp only [M] <;> linarith [hc1.1, hc1.2])
      (fun j => by fin_cases j <;> dsimp only [M] <;> linarith [hvmid, hv1A, hlm])
      (by dsimp only [M]; linarith) (by dsimp only [M]; linarith [hAT_val (v 0)])
  · simp only [hc1, ↓reduceIte]; by_cases hc2 : (v 2).pieceVal Imid.1 Imid.2 ≥ (v 2).pieceVal Ilo.1 Ilo.2
    · simp only [hc2, ↓reduceIte]; have hcAB : (v 2).pieceVal Amain.1 Amain.2 ≤ (v 2).pieceVal Imid.1 Imid.2 := by
        by_contra hlt; push Not at hlt; exact hc1 ⟨le_of_lt hlt, le_trans hc2 (le_of_lt hlt)⟩
      exact run12 Ilo Imid hIlo hImid hAL hAM hdML hTL hTM (by linarith) h0L h0M hlm (le_of_eq hvmid.symm) hcAB hc2
    · simp only [hc2, ↓reduceIte]
      have hcBC : (v 2).pieceVal Imid.1 Imid.2 ≤ (v 2).pieceVal Ilo.1 Ilo.2 := le_of_lt (lt_of_not_ge hc2)
      have hcAC : (v 2).pieceVal Amain.1 Amain.2 ≤ (v 2).pieceVal Ilo.1 Ilo.2 := by
        by_contra hlt; push Not at hlt; exact hc1 ⟨le_trans hcBC (le_of_lt hlt), le_of_lt hlt⟩
      exact run12 Imid Ilo hImid hIlo hAM hAL hdML.symm hTM hTL (by linarith) h0M h0L (le_of_eq hvmid.symm) hlm
        hcAC hcBC
/-- Correctness of `scFromSorted`. -/
theorem scFromSorted_correct (v : Fin 3 → CakeVal) (Ihi Imid Ilo : CakeInterval) (vhi vmid : ℚ)
    (hIhi : Ihi.Valid) (hImid : Imid.Valid) (hIlo : Ilo.Valid)
    (hdHM : Ihi.Disjoint Imid) (hdHL : Ihi.Disjoint Ilo) (hdML : Imid.Disjoint Ilo)
    (hLsum : Ihi.len + Imid.len + Ilo.len = 1)
    (hVsum : ∀ u : CakeVal, u.pieceVal Ihi.1 Ihi.2 + u.pieceVal Imid.1 Imid.2 + u.pieceVal Ilo.1 Ilo.2 = 1)
    (h0H : (v 0).pieceVal Ihi.1 Ihi.2 = 1/3) (h0M : (v 0).pieceVal Imid.1 Imid.2 = 1/3)
    (h0L : (v 0).pieceVal Ilo.1 Ilo.2 = 1/3)
    (hvhi : vhi = (v 1).pieceVal Ihi.1 Ihi.2) (hvmid : vmid = (v 1).pieceVal Imid.1 Imid.2)
    (hmh : vmid ≤ vhi) (hlm : (v 1).pieceVal Ilo.1 Ilo.2 ≤ vmid) :
    let A := (scFromSorted Ihi Imid Ilo vhi vmid).run v
    A.IsComplete ∧ IsEnvyFree v A := by
  have hv1_hi : (v 1).pieceVal Ihi.1 Ihi.2 = (v 1).cdf Ihi.2 - (v 1).cdf Ihi.1 := by simp [CakeVal.pieceVal, hIhi.2.1]
  have hvmid_nn : 0 ≤ vmid := (by rw [hvmid]; exact (v 1).pieceVal_nonneg hImid); dsimp only [scFromSorted]
  by_cases hlt : vmid < vhi
  · simp only [hlt, ↓reduceIte, RWProtocol.run, rwAnswer]; have hcIhi2 : (v 1).cdf Ihi.2 ≤ 1 := by
      have := (v 1).mono Ihi.2 1 (le_trans hIhi.1 hIhi.2.1) hIhi.2.2 (le_refl 1); rwa [(v 1).cdf_one] at this
    have hsum : (v 1).cdf Ihi.1 + vmid ≤ 1 := by linarith
    obtain ⟨ht_ge, ht_1, ht_cdf⟩ := (v 1).cutFn_spec Ihi.1 vmid hIhi.1 (le_trans hIhi.2.1 hIhi.2.2) hvmid_nn hsum
    have ht_le : (v 1).cutFn Ihi.1 vmid ≤ Ihi.2 := by
      by_contra hgt; push Not at hgt
      have hmo := (v 1).mono Ihi.2 ((v 1).cutFn Ihi.1 vmid) (le_trans hIhi.1 hIhi.2.1) (le_of_lt hgt) ht_1; linarith
    have hv1A : (v 1).pieceVal Ihi.1 ((v 1).cutFn Ihi.1 vmid) = vmid := by
      simp only [CakeVal.pieceVal, ht_ge, ↓reduceIte, ht_cdf]; ring
    exact scAfterTrim_correct v Ihi Imid Ilo vhi vmid _ hIhi hImid hIlo hdHM hdHL hdML hLsum hVsum
      h0H h0M h0L hvhi hvmid hlm ht_ge ht_le hv1A
  · simp only [hlt, ↓reduceIte]; have heq : vmid = vhi := le_antisymm hmh (not_lt.mp hlt)
    exact scAfterTrim_correct v Ihi Imid Ilo vhi vmid Ihi.2 hIhi hImid hIlo hdHM hdHL hdML hLsum
      hVsum h0H h0M h0L hvhi hvmid hlm hIhi.2.1 (le_refl _) (by rw [← hvhi, heq])
/-- Correctness of `scSelectBranch`. -/
theorem scSelectBranch_correct (v : Fin 3 → CakeVal) (P0 P1 P2 : CakeInterval) (a0 a1 : ℚ)
    (hP0v : P0.Valid) (hP1v : P1.Valid) (hP2v : P2.Valid)
    (hP01 : P0.Disjoint P1) (hP02 : P0.Disjoint P2) (hP12 : P1.Disjoint P2)
    (hPsumLen : P0.len + P1.len + P2.len = 1)
    (hPsumVal : ∀ u : CakeVal, u.pieceVal P0.1 P0.2 + u.pieceVal P1.1 P1.2 + u.pieceVal P2.1 P2.2 = 1)
    (h0P0 : (v 0).pieceVal P0.1 P0.2 = 1/3) (h0P1 : (v 0).pieceVal P1.1 P1.2 = 1/3)
    (h0P2 : (v 0).pieceVal P2.1 P2.2 = 1/3)
    (ha0 : a0 = (v 1).pieceVal P0.1 P0.2) (ha1 : a1 = (v 1).pieceVal P1.1 P1.2) :
    let A := (scSelectBranch P0 P1 P2 a0 a1).run v
    A.IsComplete ∧ IsEnvyFree v A := by
  have ha2 : 1 - a0 - a1 = (v 1).pieceVal P2.1 P2.2 := by rw [ha0, ha1]; linarith [hPsumVal (v 1)]
  dsimp only [scSelectBranch]; by_cases h0 : a0 ≥ a1 ∧ a0 ≥ 1 - a0 - a1
  · simp only [h0, ↓reduceIte]; by_cases h12 : a1 ≥ 1 - a0 - a1
    · simp only [h12, ↓reduceIte]; exact scFromSorted_correct v P0 P1 P2 a0 a1 hP0v hP1v hP2v hP01 hP02 hP12 hPsumLen
        hPsumVal h0P0 h0P1 h0P2 ha0 ha1 h0.1 (by linarith [h12, ha2])
    · simp only [h12, ↓reduceIte]; exact scFromSorted_correct v P0 P2 P1 a0 (1 - a0 - a1) hP0v hP2v hP1v hP02 hP01
        hP12.symm (by linarith) (fun u => by linarith [hPsumVal u]) h0P0 h0P2 h0P1 ha0 ha2 h0.2
        (by linarith [lt_of_not_ge h12, ha1])
  · simp only [h0, ↓reduceIte]; by_cases h1 : a1 ≥ 1 - a0 - a1
    · simp only [h1, ↓reduceIte]
      have ha01 : a0 ≤ a1 := by by_contra hlt; push Not at hlt; exact h0 ⟨le_of_lt hlt, le_trans h1 (le_of_lt hlt)⟩
      by_cases h02 : a0 ≥ 1 - a0 - a1
      · simp only [h02, ↓reduceIte]; exact scFromSorted_correct v P1 P0 P2 a1 a0 hP1v hP0v hP2v hP01.symm hP12 hP02
          (by linarith) (fun u => by linarith [hPsumVal u]) h0P1 h0P0 h0P2 ha1 ha0 ha01 (by linarith [h02, ha2])
      · simp only [h02, ↓reduceIte]; exact scFromSorted_correct v P1 P2 P0 a1 (1 - a0 - a1) hP1v hP2v hP0v hP12
          hP01.symm hP02.symm (by linarith) (fun u => by linarith [hPsumVal u]) h0P1 h0P2 h0P0 ha1 ha2 h1
          (by linarith [lt_of_not_ge h02, ha0])
    · simp only [h1, ↓reduceIte]; have ha12 : a1 ≤ 1 - a0 - a1 := le_of_lt (lt_of_not_ge h1)
      have ha02 : a0 ≤ 1 - a0 - a1 := (by
        by_contra hlt; push Not at hlt; exact h0 ⟨le_trans ha12 (le_of_lt hlt), le_of_lt hlt⟩); by_cases h01 : a0 ≥ a1
      · simp only [h01, ↓reduceIte]; exact scFromSorted_correct v P2 P0 P1 (1 - a0 - a1) a0 hP2v hP0v hP1v hP02.symm
          hP12.symm hP01 (by linarith) (fun u => by linarith [hPsumVal u]) h0P2 h0P0 h0P1 ha2 ha0 ha02
          (by linarith [h01, ha1])
      · simp only [h01, ↓reduceIte]; exact scFromSorted_correct v P2 P1 P0 (1 - a0 - a1) a1 hP2v hP1v hP0v hP12.symm
          hP02.symm hP01.symm (by linarith) (fun u => by linarith [hPsumVal u]) h0P2 h0P1 h0P0 ha2 ha1 ha12
          (by linarith [lt_of_not_ge h01, ha0])
/-- **Selfridge–Conway Theorem:** produces a complete exact envy-free `Allocation 3` (`≤ 2` pieces/agent). -/
theorem selfridgeConway_complete_and_envyFree (v : Fin 3 → CakeVal) :
    let A := selfridgeConwayRWProtocol.run v
    A.IsComplete ∧ IsEnvyFree v A := by
  obtain ⟨hx1_0, hx1_1, hx1_cdf⟩ := (v 0).cutFn_spec 0 (1/3)
    (le_refl 0) zero_le_one (by norm_num) (by rw [(v 0).cdf_zero]; norm_num)
  rw [(v 0).cdf_zero, zero_add] at hx1_cdf; set x1 := (v 0).cutFn 0 (1/3)
  obtain ⟨hx2_ge, hx2_1, hx2_cdf⟩ := (v 0).cutFn_spec x1 (1/3) hx1_0 hx1_1 (by norm_num) (by rw [hx1_cdf]; norm_num)
  set x2 := (v 0).cutFn x1 (1/3); let P0 : CakeInterval := (0, x1); let P1 : CakeInterval := (x1, x2)
  let P2 : CakeInterval := (x2, 1); have hP0v : P0.Valid := ⟨le_refl 0, hx1_0, hx1_1⟩
  have hP1v : P1.Valid := ⟨hx1_0, hx2_ge, hx2_1⟩; have hP2v : P2.Valid := ⟨le_trans hx1_0 hx2_ge, hx2_1, le_refl 1⟩
  have hP01 : P0.Disjoint P1 := Or.inl (le_refl x1); have hP02 : P0.Disjoint P2 := Or.inl hx2_ge
  have hP12 : P1.Disjoint P2 := Or.inl (le_refl x2)
  have hPsumLen : P0.len + P1.len + P2.len = 1 := by unfold CakeInterval.len; dsimp [P0, P1, P2]; ring
  have hPsumVal : ∀ u : CakeVal,
      u.pieceVal P0.1 P0.2 + u.pieceVal P1.1 P1.2 + u.pieceVal P2.1 P2.2 = 1 := fun u => by
    have h1 := u.pieceVal_add hx1_0 hx2_ge; have h2 := u.pieceVal_add (le_trans hx1_0 hx2_ge) hx2_1
    have h01 := u.pieceVal_zero_one; dsimp only [P0, P1, P2]; linarith
  have h0P0 : (v 0).pieceVal P0.1 P0.2 = 1/3 := by simp [P0, CakeVal.pieceVal, hx1_0, hx1_cdf, (v 0).cdf_zero]
  have h0P1 : (v 0).pieceVal P1.1 P1.2 = 1/3 := by
    simp only [P1, CakeVal.pieceVal, hx2_ge, ↓reduceIte, hx2_cdf, hx1_cdf]; ring
  have h0P2 : (v 0).pieceVal P2.1 P2.2 = 1/3 := by linarith [hPsumVal (v 0), h0P0, h0P1]
  have hrun : selfridgeConwayRWProtocol.run v =
      (scSelectBranch P0 P1 P2 ((v 1).pieceVal P0.1 P0.2) ((v 1).pieceVal P1.1 P1.2)).run v := rfl
  dsimp only; rw [hrun]; exact scSelectBranch_correct v P0 P1 P2 _ _ hP0v hP1v hP2v hP01 hP02 hP12 hPsumLen hPsumVal
    h0P0 h0P1 h0P2 rfl rfl
/-- **`n = 3` Separation:** no finite contiguous EF RW exists (Stromquist '08), while Selfridge–Conway is EF. -/
theorem contiguous_vs_noncontiguous_separation_n3 : (∀ p : RWProtocol 3 (ContiguousAllocation 3), ∃ v : Fin 3 → CakeVal,
      ¬ ((p.run v).toAllocation.IsComplete ∧ IsEnvyFree v (p.run v).toAllocation)) ∧
    (∃ p : RWProtocol 3 (Allocation 3), p.DepthLe 14 ∧
      ∀ v : Fin 3 → CakeVal, (p.run v).IsComplete ∧ IsEnvyFree v (p.run v)) :=
  ⟨fun p => let ⟨v, _, h⟩ := stromquist_impossibility_n3 p; ⟨v, h⟩,
   ⟨selfridgeConwayRWProtocol, selfridgeConway_depthLe, selfridgeConway_complete_and_envyFree⟩⟩
/-! ### Aziz–Mackenzie ('16) Domination Invariance & Tower Bound -/
/-- Partial EF allocation of `[0, 1]` with valid disjoint `residue` summing with allocated pieces to length `1`. -/
structure PartialEFAllocation (n : Nat) (v : Fin n → CakeVal) where
  alloc : Allocation n
  residue : List CakeInterval
  residue_valid : ∀ I ∈ residue, I.Valid
  residue_disjoint : residue.Pairwise CakeInterval.Disjoint
  disjoint_alloc : ∀ i, ∀ I ∈ alloc.pieces i, ∀ J ∈ residue, I.Disjoint J
  covers_cake : (∑ i : Fin n, intervalsLen (alloc.pieces i)) + intervalsLen residue = 1
  envyFree : IsEnvyFree v alloc
/-- **Aziz–Mackenzie ('16) Domination:** `i` prefers its bundle even to `j`'s bundle plus all of `residue`. -/
def Dominates {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) (residue : List CakeInterval) (i j : Fin n) : Prop :=
  (v i).allocVal (A.pieces j) + (v i).allocVal residue ≤ (v i).allocVal (A.pieces i)
/-- **Domination Invariance:** if `i` dominates `j`, any sub-bundle `≤ v_i(residue)` preserves non-envy. -/
theorem domination_preserves_ef_under_residue_split {n : Nat} {v : Fin n → CakeVal} {A : Allocation n} {residue : List
    CakeInterval} {i j : Fin n} (hdom : Dominates v A residue i j) (R : Fin n → List CakeInterval) (hRi_nn : 0 ≤ (v
    i).allocVal (R i)) (hRj_le : (v i).allocVal (R j) ≤ (v i).allocVal residue) : (v i).allocVal (A.pieces j ++ R j) ≤
    (v i).allocVal (A.pieces i ++ R i) := by
  have happ : ∀ ps qs : List CakeInterval,
      (v i).allocVal (ps ++ qs) = (v i).allocVal ps + (v i).allocVal qs := fun ps qs => by
    simp [CakeVal.allocVal, List.map_append, List.sum_append]
  rw [happ, happ]; unfold Dominates at hdom; linarith
/-- **Aziz–Mackenzie ('16) Group Reduction:** if `D` dominates `Dᶜ`, an EF split of `P.residue` on `Dᶜ` preserves EF. -/
theorem domination_group_reduction {n : Nat} {v : Fin n → CakeVal} (P : PartialEFAllocation n v) (D : Fin n → Bool)
    (hdom : ∀ i j, D i = true → D j = false → Dominates v P.alloc P.residue i j) (R : Fin n → List CakeInterval) (hR_D
    : ∀ i, D i = true → R i = []) (hR_nn : ∀ i j, 0 ≤ (v i).allocVal (R j)) (hR_le : ∀ i j, (v i).allocVal (R j) ≤ (v
    i).allocVal P.residue) (hR_ef_out : ∀ i j, D i = false → (v i).allocVal (R j) ≤ (v i).allocVal (R i)) : ∀ i j : Fin
    n, (v i).allocVal (P.alloc.pieces j ++ R j) ≤ (v i).allocVal (P.alloc.pieces i ++ R i) := by
  have happ : ∀ (i : Fin n) (ps qs : List CakeInterval),
      (v i).allocVal (ps ++ qs) = (v i).allocVal ps + (v i).allocVal qs := fun i ps qs => by
    simp [CakeVal.allocVal, List.map_append, List.sum_append]
  intro i j; cases hi : D i
  · rw [happ, happ]; linarith [P.envyFree i j, hR_ef_out i j hi]
  · cases hj : D j
    · exact domination_preserves_ef_under_residue_split (hdom i j hi hj) R
        (hR_nn i i) (hR_le i j)
    · rw [hR_D i hi, hR_D j hj, List.append_nil, List.append_nil]; exact P.envyFree i j
/-- The classical Aziz–Mackenzie (*FOCS '16*, `doi:10.1109/FOCS.2016.52`) 6-level exponential tower upper-bound function
`n ^ (n ^ (n ^ (n ^ (n ^ n))))` for discrete non-contiguous envy-free cake cutting. (Stated strictly as the classical
Aziz–Mackenzie '16 theorem without claiming optimality or absence of subsequent upper-bound improvements.) -/
def azizMackenzieBound (n : Nat) : Nat := n ^ (n ^ (n ^ (n ^ (n ^ n))))
/-- For every `n ≥ 2`, the Aziz–Mackenzie '16 tower `n ^ (n ^ (n ^ (n ^ (n ^ n))))` strictly exceeds the quadratic
threshold `n²` of Procaccia (*Commun. ACM* 2013, `doi:10.1145/2483852.2483870`; *Handbook of Computational Social
Choice* 2016, `doi:10.1017/CBO9781107446984.014`). -/
theorem azizMackenzieBound_gt_sq {n : Nat} (hn : 2 ≤ n) : n * n < azizMackenzieBound n := by
  have h1 : 2 < n ^ n := by
    have : 2 ^ 2 ≤ n ^ n := Nat.pow_le_pow_left hn 2 |> fun h => le_trans h (Nat.pow_le_pow_right (by omega) hn); omega
  have hpow_gt : ∀ k : ℕ, 2 < k → k < n ^ k := fun k hk => by
    have : k < 2 ^ k := Nat.lt_two_pow_self; exact lt_of_lt_of_le this (Nat.pow_le_pow_left hn k)
  have h2 : 2 < n ^ (n ^ n) := lt_trans h1 (hpow_gt _ h1); have h3 : 2 < n ^ (n ^ (n ^ n)) := lt_trans h2 (hpow_gt _ h2)
  have h4 : 2 < n ^ (n ^ (n ^ (n ^ n))) := lt_trans h3 (hpow_gt _ h3); have hsq : n * n = n ^ 2 := (by ring)
  rw [hsq, azizMackenzieBound]; exact Nat.pow_lt_pow_right (by omega) h4
end PNP.StromquistImpossibilityAndBoundedEF
