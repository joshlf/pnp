/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Nikolaev24SparseCutsAndBRMCore

/-!
# Complete and Complete `k`-Partite Cut Polytopes (Nikolaev 2024, Corollary 1 & Section 5)

This zero-`Mathlib` (`ℚ`-rational) module formalizes Corollary 1 (Section 3) and Section 5 of
Andrei V. Nikolaev, *"On 1-skeleton of the cut polytopes"*, *MOTOR 2024*, Springer LNCS 14766,
`doi:10.1007/978-3-031-62792-7_10` (`arXiv:2402.13591v1`):

1. **Canonical Cut Enumeration and Complete Graphs (`Section 1`, Corollary 1):**
   Duplicate-free enumeration `allBoolVecs m` (`length = 2^m`), canonical vertex-`0`-pinned cuts
   `canonicalCuts n` (`length = 2^{n-1}`), universal upper bound `ω(CUT(G)) ≤ 2^{|V|-1}` for every
   connected graph `G`, and **Corollary 1** (`n ≥ 2`: `d(CUT(K_n)) = 1`, `ω(CUT(K_n)) = 2^{n-1}`).
2. **Complete `k`-Partite, Bipartite, and Tripartite Graphs (`Section 2`, Theorems 8–12):**
   Exact Barahona–Mahjoub adjacency criterion on `completeKPartite part` (`|S| = 1` or `S` spans
   `≥ 2` parts, symmetrically for `V \ S`), unified cross-part midpoint repair
   `Z = X Δ {v_in, v_other}` with explicit `part v_in ≠ part v_other` guard proving **Theorem 11**
   (`d(CUT(K_{n_1,...,n_k})) = 2` for `k ≥ 2`, `n_i ≥ 2`) together with **Theorems 8 & 10**, and
   symmetric-cut cliques proving **Theorem 9** (`ω ≥ 2^{min(n_1,n_2) - 1}`) and guarded
   **Theorem 12** (`k ≥ 2`, `n_2 ≥ 1`: `ω ≥ 2^{n_2 - 1}`).
3. **Kernel-Checked Refutations and Sharpness Witnesses (`Section 3`):**
   Explicit refutation of the published Case 3 WLOG on `K_{2,2,2}`, refutation of same-part vertex
   selection on `K_{3,3}` contrasted with the cross-part repair, sharpness of `n_i ≥ 2` on the star
   `K_{1,3}` (`d = 3 ≠ 2`) vs. non-necessity on `K_{1,2,2}` (`d = 2`), and the `k = 1` / `n_2 = 1`
   boundary witnesses for Theorem 12.
4. **Handshaking Lemma, Bipartite Edge Count, and Table 1 Phase Transition (`Section 4`):**
   Exact degree-sum identity `∑_v deg G v = 2 |E|`, `|E(K_{n₁,n₂})| = n₁ * n₂`, and the Table 1
   linear-to-superpolynomial leap `ω(CUT(K_{s,s})) ≥ 2^(s - 1) > 4 |E|` for all `s ≥ 12`.
-/

set_option autoImplicit false

namespace PNP.Nikolaev24KPartiteDiameterCliqueTheorem

open PNP.ErmelWalter18OrderedParityCore
open PNP.Nikolaev24CutPolytopeAdjacencyCore
open PNP.Nikolaev24SparseCutsAndBRMCore

/-! ## Section 1: Canonical Cut Enumeration and Complete Graphs (Corollary 1) -/

/-- Append a final Boolean coordinate `b` to a vector `f : Fin m → Bool`. -/
def snocBool {m : Nat} (b : Bool) (f : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else b

private theorem snocBool_inj {m : Nat} {b₁ b₂ : Bool} {f₁ f₂ : Fin m → Bool}
    (h : snocBool b₁ f₁ = snocBool b₂ f₂) : b₁ = b₂ ∧ f₁ = f₂ := by
  have hb : b₁ = b₂ := by
    have hlast := congrFun h ⟨m, Nat.lt_succ_self m⟩
    have hnot : ¬ ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m) := Nat.lt_irrefl m
    simpa [snocBool, hnot] using hlast
  have hf : f₁ = f₂ := funext fun i => by
    have hi := congrFun h i.castSucc
    simpa [snocBool, Fin.castSucc, i.isLt] using hi
  exact ⟨hb, hf⟩

/-- Duplicate-free enumeration of all `2^m` Boolean vectors `Fin m → Bool`. -/
def allBoolVecs : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 => (allBoolVecs m).map (snocBool false) ++ (allBoolVecs m).map (snocBool true)

/-- `(allBoolVecs m).length = 2 ^ m`. -/
@[simp] theorem allBoolVecs_length (m : Nat) : (allBoolVecs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allBoolVecs, ih, Nat.pow_succ']; omega

private theorem list_nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hmem with ⟨b, hbl, hfb⟩
    exact hnd.1 (hinj b a hfb ▸ hbl)

/-- `allBoolVecs m` is duplicate-free. -/
theorem allBoolVecs_nodup (m : Nat) : (allBoolVecs m).Nodup := by
  induction m with
  | zero => simp [allBoolVecs]
  | succ m ih =>
    rw [allBoolVecs, List.nodup_append]
    refine ⟨list_nodup_map_inj ih fun _ _ h => (snocBool_inj h).2,
            list_nodup_map_inj ih fun _ _ h => (snocBool_inj h).2,
            fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_map.mp hx with ⟨f₁, _, hf1⟩
    rcases List.mem_map.mp hy with ⟨f₂, _, hf2⟩
    have hbool := (snocBool_inj (hf1.trans hf2.symm)).1
    cases hbool

/-- Every Boolean vector `Fin m → Bool` appears in `allBoolVecs m`. -/
theorem mem_allBoolVecs (m : Nat) (f : Fin m → Bool) : f ∈ allBoolVecs m := by
  induction m with
  | zero =>
    simp only [allBoolVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    let f' : Fin m → Bool := fun i => f i.castSucc
    have hrec : snocBool (f ⟨m, Nat.lt_succ_self m⟩) f' = f := funext fun i => by
      by_cases hi : i.val < m
      · simp only [snocBool, hi, ↓reduceDIte, f', Fin.castSucc]
        exact congrArg f (Fin.ext rfl)
      · have hid : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        subst hid; have hnot : ¬ ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m) := Nat.lt_irrefl m
        simp [snocBool, hnot]
    rw [allBoolVecs, List.mem_append]
    cases hb : f ⟨m, Nat.lt_succ_self m⟩
    · left; exact List.mem_map.mpr ⟨f', ih f', by rw [← hb, hrec]⟩
    · right; exact List.mem_map.mpr ⟨f', ih f', by rw [← hb, hrec]⟩

/-- Canonical vertex-`0`-pinned cut constructed from `f : Fin (n - 1) → Bool`. -/
def pinZeroCut (n : Nat) (f : Fin (n - 1) → Bool) : Cut n :=
  fun v => if h : v.val = 0 then false else f ⟨v.val - 1, by have := v.isLt; omega⟩

/-- Canonical list of `2^(n - 1)` cuts on `Fin n` with vertex `0` pinned to `false`. -/
def canonicalCuts (n : Nat) (_hn : 1 ≤ n) : List (Cut n) :=
  (allBoolVecs (n - 1)).map (pinZeroCut n)

/-- `(canonicalCuts n hn).length = 2 ^ (n - 1)`. -/
@[simp] theorem canonicalCuts_length (n : Nat) (hn : 1 ≤ n) :
    (canonicalCuts n hn).length = 2 ^ (n - 1) := by
  simp [canonicalCuts]

/-- Distinct entries of `canonicalCuts n hn` yield distinct cut vectors in every connected graph. -/
theorem canonicalCuts_distinct_cutVec {n : Nat} (G : FinGraph n) (hconn : IsConnected G)
    {i j : Fin (canonicalCuts n hconn.1).length} (hij : i ≠ j) :
    cutVec G (canonicalCuts n hconn.1)[i.val] ≠ cutVec G (canonicalCuts n hconn.1)[j.val] := by
  intro heq
  have hi : i.val < (allBoolVecs (n - 1)).length := by simpa [canonicalCuts] using i.isLt
  have hj : j.val < (allBoolVecs (n - 1)).length := by simpa [canonicalCuts] using j.isLt
  let fi := (allBoolVecs (n - 1))[i.val]'hi
  let fj := (allBoolVecs (n - 1))[j.val]'hj
  have hci : (canonicalCuts n hconn.1)[i.val] = pinZeroCut n fi := by simp [canonicalCuts, fi]
  have hcj : (canonicalCuts n hconn.1)[j.val] = pinZeroCut n fj := by simp [canonicalCuts, fj]
  rw [hci, hcj, cutVec_eq_iff_of_connected G hconn] at heq
  rcases heq with hsame | hcompl
  · have hfeq : fi = fj := funext fun k => by
      have hk := congrFun hsame ⟨k.val + 1, by have := k.isLt; have := hconn.1; omega⟩
      have hnz : ¬ (k.val + 1 = 0) := Nat.succ_ne_zero k.val
      simpa [pinZeroCut, hnz] using hk
    have hidx := list_nodup_getElem_inj (allBoolVecs_nodup (n - 1)) hi hj hfeq
    exact hij (Fin.ext hidx)
  · have h0 := congrFun hcompl ⟨0, hconn.1⟩
    simp [pinZeroCut, complCut] at h0

/-- Every cut of a connected graph has the same cut vector as some member of `canonicalCuts`. -/
theorem cutVec_in_canonicalCuts {n : Nat} (G : FinGraph n) (hn : 1 ≤ n) (S : Cut n) :
    ∃ X ∈ canonicalCuts n hn, cutVec G X = cutVec G S := by
  let f : Fin (n - 1) → Bool := fun k => xor (S ⟨0, hn⟩) (S ⟨k.val + 1, by have := k.isLt; omega⟩)
  refine ⟨pinZeroCut n f, List.mem_map.mpr ⟨f, mem_allBoolVecs (n - 1) f, rfl⟩, ?_⟩
  cases h0 : S ⟨0, hn⟩
  · have hEq : pinZeroCut n f = S := funext fun v => by
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hn⟩ := Fin.ext hv
        subst hv0; simp [pinZeroCut, h0]
      · simp only [pinZeroCut, hv, ↓reduceDIte, f, h0, Bool.false_xor]
        exact congrArg S (Fin.ext (by dsimp only; omega))
    rw [hEq]
  · have hEq : pinZeroCut n f = complCut S := funext fun v => by
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hn⟩ := Fin.ext hv
        subst hv0; simp [pinZeroCut, complCut, h0]
      · simp only [pinZeroCut, hv, ↓reduceDIte, f, h0, Bool.true_xor, complCut]
        exact congrArg (fun x => !S x) (Fin.ext (by dsimp only; omega))
    rw [hEq, cutVec_compl]

/-- Canonical `2^(n - 1)`-coloring code identifying a cut up to complementation. -/
def canonicalCutCode {n : Nat} (hn : 1 ≤ n) (S : Cut n) : Fin (2 ^ (n - 1)) :=
  ⟨bitsToNat (fun k : Fin (n - 1) => xor (S ⟨0, hn⟩) (S ⟨k.val + 1, by have := k.isLt; omega⟩)),
   bitsToNat_lt _⟩

/-- Every connected graph `G` satisfies `χ(CUT(G)) ≤ 2^(n - 1)` and `ω(CUT(G)) ≤ 2^(n - 1)`. -/
theorem connected_cutClique_le_pow {n : Nat} (G : FinGraph n) (hconn : IsConnected G) :
    HasCutChromLe G (2 ^ (n - 1)) ∧ HasCutCliqueLe G (2 ^ (n - 1)) := by
  have hprop : IsProperCutColoring G (2 ^ (n - 1)) (canonicalCutCode hconn.1) := fun X Y hadj heq => by
    have hbits := bitsToNat_inj (congrArg Fin.val heq)
    have hstep : ∀ v : Fin n, xor (X ⟨0, hconn.1⟩) (X v) = xor (Y ⟨0, hconn.1⟩) (Y v) := fun v => by
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hconn.1⟩ := Fin.ext hv
        rw [hv0]; cases X ⟨0, hconn.1⟩ <;> cases Y ⟨0, hconn.1⟩ <;> rfl
      · have hk := congrFun hbits ⟨v.val - 1, by have := v.isLt; omega⟩
        have hveq : (⟨v.val - 1 + 1, by have := v.isLt; omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
        exact hveq ▸ hk
    apply hadj.ne; rw [cutVec_eq_iff_of_connected G hconn]
    cases hX0 : X ⟨0, hconn.1⟩ <;> cases hY0 : Y ⟨0, hconn.1⟩
    · left; funext v; have := hstep v; rw [hX0, hY0] at this; simpa using this
    · right; funext v; have := hstep v; rw [hX0, hY0] at this; simpa [complCut] using this
    · right; funext v; have := hstep v; rw [hX0, hY0] at this; simpa [complCut] using this
    · left; funext v; have := hstep v; rw [hX0, hY0] at this; simpa using this
  exact ⟨⟨canonicalCutCode hconn.1, hprop⟩, hasCutCliqueLe_of_hasCutChromLe ⟨_, hprop⟩⟩

/-- Connectedness of `K_n` (`n ≥ 1`). -/
theorem completeGraph_connected {n : Nat} (hn : 1 ≤ n) : IsConnected (completeGraph n) :=
  ⟨hn, fun u v => by
    by_cases h : u = v
    · subst h; exact Reachable.refl u
    · exact Reachable.step (by simp [completeGraph, h]) (Reachable.refl v)⟩

/-- In `K_n` (`n ≥ 1`), any two cuts with distinct incidence vectors are adjacent in `CUT(K_n)`. -/
theorem completeGraph_cutAdj_iff {n : Nat} (hn : 1 ≤ n) (X Y : Cut n) :
    CutAdj (completeGraph n) X Y ↔ cutVec (completeGraph n) X ≠ cutVec (completeGraph n) Y := by
  have hconn := completeGraph_connected hn
  constructor
  · exact CutAdj.ne
  · intro hne
    rw [CutAdj, (theorem1_barahona_mahjoub (completeGraph n) hconn X Y).1,
        compCount_cutRemain_eq_two_iff _ _ hconn]
    rcases (cutVec_ne_iff_symDiff_splits (completeGraph n) hconn X Y).mp hne with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hIC : ∀ S : Fin n → Bool, (∃ w, S w = true) → InducedConnected (completeGraph n) S :=
      fun S hS => ⟨hS, fun a b ha hb => by
        by_cases hab : a = b
        · subst hab; exact Reachable.refl a
        · exact Reachable.step (by simp [FinGraph.restrict, completeGraph, ha, hb, hab]) (Reachable.refl b)⟩
    exact ⟨hIC _ ⟨u, hu⟩, hIC _ ⟨v, by simp [hv]⟩⟩

/-- **Corollary 1 (Barahona and Mahjoub 1986; Nikolaev 2024, Section 3):** For every `n ≥ 2`,
the 1-skeleton of `CUT(K_n)` is a complete graph on `2^(n - 1)` vertices:
`d(CUT(K_n)) = 1` and `ω(CUT(K_n)) = 2^(n - 1)`. -/
theorem corollary1_completeGraph {n : Nat} (hn : 2 ≤ n) :
    HasExactCutDiam (completeGraph n) 1 ∧ HasExactCutClique (completeGraph n) (2 ^ (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hconn := completeGraph_connected hn1
  have hdiamLe : HasCutDiamLe (completeGraph n) 1 := fun X Y => by
    by_cases heq : cutVec (completeGraph n) X = cutVec (completeGraph n) Y
    · exact ⟨0, Nat.zero_le 1, CutWalk.zero heq⟩
    · exact ⟨1, Nat.le_refl 1, CutWalk.step ((completeGraph_cutAdj_iff hn1 X Y).mpr heq) (CutWalk.zero rfl)⟩
  have hdiamGe : HasCutDiamGe (completeGraph n) 1 := by
    let X : Cut n := fun v => decide (v.val = 0)
    let Y : Cut n := fun _ => false
    have hne : cutVec (completeGraph n) X ≠ cutVec (completeGraph n) Y :=
      (cutVec_ne_iff_symDiff_splits (completeGraph n) hconn X Y).mpr
        ⟨⟨⟨0, hn1⟩, by simp [symDiff, X, Y]⟩, ⟨⟨1, by omega⟩, by simp [symDiff, X, Y]⟩⟩
    refine ⟨X, Y, fun k hw => ?_⟩
    cases hw with
    | zero hXY => exact absurd hXY hne
    | step _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hclGe : HasCutCliqueGe (completeGraph n) (2 ^ (n - 1)) :=
    ⟨canonicalCuts n hn1, canonicalCuts_length n hn1, fun i j hij =>
      (completeGraph_cutAdj_iff hn1 _ _).mpr (canonicalCuts_distinct_cutVec (completeGraph n) hconn hij)⟩
  exact ⟨⟨hdiamLe, hdiamGe⟩, ⟨hclGe, (connected_cutClique_le_pow (completeGraph n) hconn).2⟩⟩

/-! ## Section 2: Complete `k`-Partite, Bipartite, and Tripartite Graphs (Theorems 8–12) -/

/-- The complete `k`-partite graph determined by part assignment `part : Fin n → Fin k`. -/
def completeKPartite {n k : Nat} (part : Fin n → Fin k) : FinGraph n where
  adj u v := decide (part u ≠ part v)
  symm u v := by by_cases h : part u = part v <;> simp [h, Ne.symm]
  loopless v := by simp

/-- Cardinality `|V_r|` of part `r` under partition `part : Fin n → Fin k`. -/
def partSize {n k : Nat} (part : Fin n → Fin k) (r : Fin k) : Nat :=
  (List.finRange n).countP (fun v => decide (part v = r))

/-- Canonical bipartition of `Fin (n₁ + n₂)` into sizes `n₁` and `n₂`. -/
def bipartitePart (n₁ n₂ : Nat) : Fin (n₁ + n₂) → Fin 2 :=
  fun v => if v.val < n₁ then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- The complete bipartite graph `K_{n₁, n₂}` on `Fin (n₁ + n₂)`. -/
abbrev completeBipartite (n₁ n₂ : Nat) : FinGraph (n₁ + n₂) :=
  completeKPartite (bipartitePart n₁ n₂)

/-- Canonical tripartition of `Fin (n₁ + n₂ + n₃)` into sizes `n₁`, `n₂`, and `n₃`. -/
def tripartitePart (n₁ n₂ n₃ : Nat) : Fin (n₁ + n₂ + n₃) → Fin 3 :=
  fun v =>
    if v.val < n₁ then ⟨0, by omega⟩
    else if v.val < n₁ + n₂ then ⟨1, by omega⟩
    else ⟨2, by omega⟩

/-- The complete tripartite graph `K_{n₁, n₂, n₃}` on `Fin (n₁ + n₂ + n₃)`. -/
abbrev completeTripartite (n₁ n₂ n₃ : Nat) : FinGraph (n₁ + n₂ + n₃) :=
  completeKPartite (tripartitePart n₁ n₂ n₃)

private theorem countP_finRange_lt (m k : Nat) (hk : k ≤ m) :
    (List.finRange m).countP (fun v : Fin m => decide (v.val < k)) = k := by
  suffices ∀ (n : Nat), (List.finRange n).countP (fun v : Fin n => decide (v.val < k)) = min n k by
    rw [this m]; omega
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hr : List.finRange (n + 1) =
        (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
      apply List.ext_getElem; · simp
      · intro i hi _; simp only [List.length_finRange] at hi
        by_cases hlt : i < n
        · simp [List.getElem_append_left, hlt]
        · have hie : i = n := by omega
          subst hie; simp
    rw [hr, List.countP_append, List.countP_map, List.countP_singleton]
    have hmap : (List.finRange n).countP ((fun v : Fin (n + 1) => decide (v.val < k)) ∘ Fin.castSucc) =
        (List.finRange n).countP (fun v : Fin n => decide (v.val < k)) :=
      list_countP_congr_eq fun _ _ => rfl
    rw [hmap, ih]; by_cases hnk : n < k <;> simp [hnk] <;> omega

/-- Exact part sizes of `bipartitePart n₁ n₂`. -/
theorem bipartitePart_partSize (n₁ n₂ : Nat) :
    partSize (bipartitePart n₁ n₂) ⟨0, by omega⟩ = n₁ ∧
    partSize (bipartitePart n₁ n₂) ⟨1, by omega⟩ = n₂ := by
  have h0 : partSize (bipartitePart n₁ n₂) ⟨0, by omega⟩ = n₁ := by
    unfold partSize
    rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂) => decide (v.val < n₁)) fun v _ => by
      simp only [bipartitePart]; by_cases h : v.val < n₁ <;> simp [h]]
    exact countP_finRange_lt (n₁ + n₂) n₁ (by omega)
  have h1 : partSize (bipartitePart n₁ n₂) ⟨1, by omega⟩ = n₂ := by
    have hcompl := list_countP_compl (List.finRange (n₁ + n₂)) (fun v : Fin (n₁ + n₂) => decide (v.val < n₁))
    rw [List.length_finRange, countP_finRange_lt (n₁ + n₂) n₁ (by omega)] at hcompl
    unfold partSize
    rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂) => !decide (v.val < n₁)) fun v _ => by
      simp only [bipartitePart]; by_cases h : v.val < n₁ <;> simp [h]]
    omega
  exact ⟨h0, h1⟩

/-- Exact part sizes of `tripartitePart n₁ n₂ n₃`. -/
theorem tripartitePart_partSize (n₁ n₂ n₃ : Nat) :
    partSize (tripartitePart n₁ n₂ n₃) ⟨0, by omega⟩ = n₁ ∧
    partSize (tripartitePart n₁ n₂ n₃) ⟨1, by omega⟩ = n₂ ∧
    partSize (tripartitePart n₁ n₂ n₃) ⟨2, by omega⟩ = n₃ := by
  have hlt1 := countP_finRange_lt (n₁ + n₂ + n₃) n₁ (by omega)
  have hlt12 := countP_finRange_lt (n₁ + n₂ + n₃) (n₁ + n₂) (by omega)
  have h0 : partSize (tripartitePart n₁ n₂ n₃) ⟨0, by omega⟩ = n₁ := by
    unfold partSize
    rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁)) fun v _ => by
      simp only [tripartitePart]; by_cases h1 : v.val < n₁
      · simp [h1]
      · by_cases h2 : v.val < n₁ + n₂ <;> simp [h1, h2]]
    exact hlt1
  have h1 : partSize (tripartitePart n₁ n₂ n₃) ⟨1, by omega⟩ = n₂ := by
    have hsplit := list_countP_split_by (List.finRange (n₁ + n₂ + n₃))
      (fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁))
      (fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁ + n₂))
    have ha : (List.finRange (n₁ + n₂ + n₃)).countP
        (fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁) && decide (v.val < n₁ + n₂)) = n₁ := by
      rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁)) fun v _ => by
        by_cases h1 : v.val < n₁
        · simp [h1, show v.val < n₁ + n₂ by omega]
        · simp [h1]]
      exact hlt1
    unfold partSize
    rw [list_countP_congr_eq
      (q := fun v : Fin (n₁ + n₂ + n₃) => !decide (v.val < n₁) && decide (v.val < n₁ + n₂)) fun v _ => by
      simp only [tripartitePart]; by_cases h1 : v.val < n₁
      · simp [h1]
      · by_cases h2 : v.val < n₁ + n₂ <;> simp [h1, h2]]
    omega
  have h2 : partSize (tripartitePart n₁ n₂ n₃) ⟨2, by omega⟩ = n₃ := by
    have hcompl := list_countP_compl (List.finRange (n₁ + n₂ + n₃))
      (fun v : Fin (n₁ + n₂ + n₃) => decide (v.val < n₁ + n₂))
    rw [List.length_finRange, hlt12] at hcompl
    unfold partSize
    rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂ + n₃) => !decide (v.val < n₁ + n₂)) fun v _ => by
      simp only [tripartitePart]; by_cases h1 : v.val < n₁
      · simp [h1, show v.val < n₁ + n₂ by omega]
      · by_cases h2 : v.val < n₁ + n₂ <;> simp [h1, h2]]
    omega
  exact ⟨h0, h1, h2⟩

/-- A nonempty part contains at least one vertex. -/
theorem exists_in_part_of_pos {n k : Nat} {part : Fin n → Fin k} {r : Fin k}
    (h : 1 ≤ partSize part r) : ∃ v : Fin n, part v = r := by
  obtain ⟨v, _, hv⟩ := exists_mem_of_countP_pos (by unfold partSize at h; omega :
    0 < (List.finRange n).countP (fun v => decide (part v = r)))
  exact ⟨v, decide_eq_true_eq.mp hv⟩

/-- A part of size at least `2` contains two distinct vertices. -/
theorem exists_two_in_part {n k : Nat} {part : Fin n → Fin k} {r : Fin k}
    (h : 2 ≤ partSize part r) : ∃ u v : Fin n, u ≠ v ∧ part u = r ∧ part v = r := by
  have hfilt : 2 ≤ ((List.finRange n).filter (fun v => decide (part v = r))).length := by
    rw [← List.countP_eq_length_filter]; exact h
  have hnd : ((List.finRange n).filter (fun v => decide (part v = r))).Nodup :=
    (List.nodup_finRange n).filter _
  cases hf : (List.finRange n).filter (fun v => decide (part v = r)) with
  | nil => simp [hf] at hfilt
  | cons u rest =>
    cases rest with
    | nil => simp [hf] at hfilt
    | cons v _ =>
      rw [hf, List.nodup_cons] at hnd
      have hmu : u ∈ (List.finRange n).filter (fun v => decide (part v = r)) := hf ▸ List.mem_cons_self
      have hmv : v ∈ (List.finRange n).filter (fun v => decide (part v = r)) :=
        hf ▸ List.mem_cons_of_mem u List.mem_cons_self
      exact ⟨u, v, fun heq => hnd.1 (heq ▸ List.mem_cons_self),
        decide_eq_true_eq.mp (List.mem_filter.mp hmu).2,
        decide_eq_true_eq.mp (List.mem_filter.mp hmv).2⟩

/-- Predicate: vertex subset `S` is a singleton `{u}`. -/
def IsSingletonSide {n : Nat} (S : Fin n → Bool) : Prop :=
  ∃ u : Fin n, S u = true ∧ ∀ v : Fin n, S v = true → v = u

/-- Predicate: vertex subset `S` intersects at least two distinct parts of `part`. -/
def SpansTwoParts {n k : Nat} (part : Fin n → Fin k) (S : Fin n → Bool) : Prop :=
  ∃ u v : Fin n, S u = true ∧ S v = true ∧ part u ≠ part v

/-- Connectedness of `completeKPartite part` whenever two distinct parts are nonempty. -/
theorem completeKPartite_connected_of_two_parts {n k : Nat} {part : Fin n → Fin k}
    {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) (h1 : 1 ≤ partSize part r₁) (h2 : 1 ≤ partSize part r₂) :
    IsConnected (completeKPartite part) := by
  obtain ⟨a, ha⟩ := exists_in_part_of_pos h1
  obtain ⟨b, hb⟩ := exists_in_part_of_pos h2
  have hab : (completeKPartite part).adj a b = true := by simp [completeKPartite, ha, hb, hne]
  have hra : ∀ x : Fin n, Reachable (completeKPartite part) x a := fun x => by
    by_cases hx : part x = r₁
    · exact Reachable.step (by simp [completeKPartite, hx, hb, hne])
        (Reachable.step ((completeKPartite part).symm a b ▸ hab) (Reachable.refl a))
    · exact Reachable.step (by simp [completeKPartite, ha, hx]) (Reachable.refl a)
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt, fun u v => (hra u).trans (hra v).symm⟩

/-- Connectedness of `completeKPartite part` for `k ≥ 2` with all parts nonempty. -/
theorem completeKPartite_connected {n k : Nat} {part : Fin n → Fin k} (hk : 2 ≤ k)
    (hne : ∀ r : Fin k, 1 ≤ partSize part r) : IsConnected (completeKPartite part) :=
  completeKPartite_connected_of_two_parts
    (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩) (fun h => by have := congrArg Fin.val h; simp at this)
    (hne ⟨0, by omega⟩) (hne ⟨1, by omega⟩)

/-- Exact induced-connectedness criterion on `completeKPartite part`: a subset `S` induces a
connected subgraph iff `S` is a singleton or intersects at least two distinct parts. -/
theorem completeKPartite_inducedConnected_iff {n k : Nat} (part : Fin n → Fin k) (S : Fin n → Bool) :
    InducedConnected (completeKPartite part) S ↔ IsSingletonSide S ∨ SpansTwoParts part S := by
  constructor
  · rintro ⟨⟨u, hu⟩, hall⟩
    by_cases hsing : ∀ v, S v = true → v = u
    · exact Or.inl ⟨u, hu, hsing⟩
    · right
      have hex : ∃ v, S v = true ∧ v ≠ u := by
        by_cases h : ∃ v, S v = true ∧ v ≠ u
        · exact h
        · exfalso; exact hsing fun v hv => by
            by_cases hvu : v = u
            · exact hvu
            · exact absurd ⟨v, hv, hvu⟩ h
      rcases hex with ⟨v, hv, hvu⟩
      cases hr : hall u v hu hv with
      | refl => exact absurd rfl hvu
      | step hadj _ =>
        simp only [FinGraph.restrict, completeKPartite, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact ⟨u, _, hadj.1.1, hadj.1.2, hadj.2⟩
  · rintro (⟨u, hu, huniq⟩ | ⟨a, b, ha, hb, hab⟩)
    · exact ⟨⟨u, hu⟩, fun x y hx hy => by rw [huniq x hx, huniq y hy]; exact Reachable.refl u⟩
    · refine ⟨⟨a, ha⟩, fun x y hx hy => ?_⟩
      have hba : ((completeKPartite part).restrict S).adj b a = true := by
        simp [FinGraph.restrict, completeKPartite, ha, hb, Ne.symm hab]
      have hra : ∀ z, S z = true → Reachable ((completeKPartite part).restrict S) z a := fun z hz => by
        by_cases hza : part z = part a
        · exact Reachable.step (by simp [FinGraph.restrict, completeKPartite, hz, hb, hza, hab])
            (Reachable.step hba (Reachable.refl a))
        · exact Reachable.step (by simp [FinGraph.restrict, completeKPartite, hz, ha, hza]) (Reachable.refl a)
      exact (hra x hx).trans (hra y hy).symm

/-- Exact Barahona–Mahjoub adjacency criterion in `CUT(completeKPartite part)`. -/
theorem completeKPartite_cutAdj_iff {n k : Nat} {part : Fin n → Fin k}
    (hconn : IsConnected (completeKPartite part)) (X Y : Cut n) :
    CutAdj (completeKPartite part) X Y ↔
      (IsSingletonSide (symDiff X Y) ∨ SpansTwoParts part (symDiff X Y)) ∧
      (IsSingletonSide (complCut (symDiff X Y)) ∨ SpansTwoParts part (complCut (symDiff X Y))) := by
  rw [CutAdj, (theorem1_barahona_mahjoub (completeKPartite part) hconn X Y).1,
      compCount_cutRemain_eq_two_iff _ _ hconn,
      completeKPartite_inducedConnected_iff, completeKPartite_inducedConnected_iff]
  rfl

/-- Core cross-part midpoint repair (`[Nikolaev24-E1, P2-1]`): when `S = X Δ Y` is monochromatic
of size `≥ 2` in part `r₀` and another part `r₁ ≠ r₀` has `≥ 2` vertices, selecting `v_in ∈ S ∩ V_{r₀}`
and `v_other ∈ (V \ S) ∩ V_{r₁}` with explicit guard `part v_in ≠ part v_other` yields
`Z := X Δ {v_in, v_other}` adjacent to BOTH `X` and `Y`. -/
theorem completeKPartite_crossPart_midpoint_of_mono {n k : Nat} {part : Fin n → Fin k}
    (hconn : IsConnected (completeKPartite part)) {X Y : Cut n}
    (hS_ne : ∃ v, symDiff X Y v = true)
    (hS_not_sing : ¬ IsSingletonSide (symDiff X Y))
    (hS_not_span : ¬ SpansTwoParts part (symDiff X Y))
    (hother : ∀ r₀ : Fin k, (∃ s, symDiff X Y s = true ∧ part s = r₀) →
      ∃ r₁ : Fin k, r₁ ≠ r₀ ∧ 2 ≤ partSize part r₁) :
    ∃ (v_in v_other : Fin n),
      symDiff X Y v_in = true ∧ symDiff X Y v_other = false ∧ part v_in ≠ part v_other ∧
      let Z : Cut n := fun v => xor (X v) (decide (v = v_in ∨ v = v_other))
      CutAdj (completeKPartite part) X Z ∧ CutAdj (completeKPartite part) Y Z := by
  let S := symDiff X Y
  rcases hS_ne with ⟨s₁, hs₁⟩
  let r₀ := part s₁
  have hs₂_ex : ∃ s₂ : Fin n, S s₂ = true ∧ s₂ ≠ s₁ := by
    by_cases h : ∃ s₂, S s₂ = true ∧ s₂ ≠ s₁
    · exact h
    · exfalso; exact hS_not_sing ⟨s₁, hs₁, fun v hv => by
        by_cases hvs : v = s₁
        · exact hvs
        · exact absurd ⟨v, hv, hvs⟩ h⟩
  rcases hs₂_ex with ⟨s₂, hs₂, hs21⟩
  have hmono : ∀ u : Fin n, S u = true → part u = r₀ := fun u hu => by
    by_cases h : part u = r₀
    · exact h
    · exfalso; exact hS_not_span ⟨u, s₁, hu, hs₁, h⟩
  have hps2 : part s₂ = r₀ := hmono s₂ hs₂
  obtain ⟨r₁, hr10, hsz1⟩ := hother r₀ ⟨s₁, hs₁, rfl⟩
  obtain ⟨t₁, t₂, ht12, hpt1, hpt2⟩ := exists_two_in_part hsz1
  have hSt1 : S t₁ = false := by
    cases h : S t₁
    · rfl
    · exact absurd (hpt1.symm.trans (hmono t₁ h)) hr10
  have hSt2 : S t₂ = false := by
    cases h : S t₂
    · rfl
    · exact absurd (hpt2.symm.trans (hmono t₂ h)) hr10
  have hst11 : s₁ ≠ t₁ := fun h => hr10 (hpt1.symm.trans (h ▸ rfl))
  have hst21 : s₂ ≠ t₁ := fun h => hr10 (hpt1.symm.trans (h ▸ hps2))
  have hst12 : s₁ ≠ t₂ := fun h => hr10 (hpt2.symm.trans (h ▸ rfl))
  have hst22 : s₂ ≠ t₂ := fun h => hr10 (hpt2.symm.trans (h ▸ hps2))
  let Z : Cut n := fun v => xor (X v) (decide (v = s₁ ∨ v = t₁))
  have hXZ_diff : ∀ v, symDiff X Z v = decide (v = s₁ ∨ v = t₁) := fun v => by
    simp only [symDiff, Z]; cases X v <;> cases decide (v = s₁ ∨ v = t₁) <;> rfl
  have hYZ_diff : ∀ v, symDiff Y Z v = xor (S v) (decide (v = s₁ ∨ v = t₁)) := fun v => by
    simp only [symDiff, S, Z]; cases X v <;> cases Y v <;> cases decide (v = s₁ ∨ v = t₁) <;> rfl
  have hXZ : CutAdj (completeKPartite part) X Z := by
    rw [completeKPartite_cutAdj_iff hconn]
    refine ⟨Or.inr ⟨s₁, t₁, by rw [hXZ_diff]; simp, by rw [hXZ_diff]; simp, by rw [hpt1]; exact Ne.symm hr10⟩,
            Or.inr ⟨s₂, t₂, ?_, ?_, by rw [hps2, hpt2]; exact Ne.symm hr10⟩⟩
    · simp [complCut, hXZ_diff, hs21, hst21]
    · simp [complCut, hXZ_diff, Ne.symm hst12, Ne.symm ht12]
  have hYZ : CutAdj (completeKPartite part) Y Z := by
    rw [completeKPartite_cutAdj_iff hconn]
    refine ⟨Or.inr ⟨s₂, t₁, ?_, ?_, by rw [hps2, hpt1]; exact Ne.symm hr10⟩,
            Or.inr ⟨s₁, t₂, ?_, ?_, by rw [hpt2]; exact Ne.symm hr10⟩⟩
    · simp [hYZ_diff, hs₂, hs21, hst21]
    · simp [hYZ_diff, hSt1]
    · simp [complCut, hYZ_diff, S, hs₁]
    · simp [complCut, hYZ_diff, hSt2, Ne.symm hst12, Ne.symm ht12]
  exact ⟨s₁, t₁, hs₁, hSt1, by rw [hpt1]; exact Ne.symm hr10, hXZ, hYZ⟩

/-- General distance-`2` midpoint theorem (`[Nikolaev24-E1, P2-1]`): if `X, Y` are non-adjacent
distinct cuts of `completeKPartite part`, and every part of size `≥ 2` has another part of size
`≥ 2`, then there exist cross-part `v_in ∈ X Δ Y` and `v_other ∈ V \ (X Δ Y)` (`part v_in ≠ part v_other`)
such that `Z := X Δ {v_in, v_other}` is adjacent to both `X` and `Y`. -/
theorem completeKPartite_crossPart_midpoint {n k : Nat} {part : Fin n → Fin k}
    (hconn : IsConnected (completeKPartite part)) {X Y : Cut n}
    (hne : cutVec (completeKPartite part) X ≠ cutVec (completeKPartite part) Y)
    (hnadj : ¬ CutAdj (completeKPartite part) X Y)
    (hpair : ∀ r₀ : Fin k, 2 ≤ partSize part r₀ → ∃ r₁ : Fin k, r₁ ≠ r₀ ∧ 2 ≤ partSize part r₁) :
    ∃ (v_in v_other : Fin n),
      symDiff X Y v_in = true ∧ symDiff X Y v_other = false ∧ part v_in ≠ part v_other ∧
      let Z : Cut n := fun v => xor (X v) (decide (v = v_in ∨ v = v_other))
      CutAdj (completeKPartite part) X Z ∧ CutAdj (completeKPartite part) Y Z := by
  have hparts_ge2 : ∀ (S : Cut n) (r₀ : Fin k), (∀ u, S u = true → part u = r₀) →
      (∃ u, S u = true) → ¬ IsSingletonSide S → 2 ≤ partSize part r₀ := fun S r₀ hsub ⟨u, hu⟩ hns => by
    have hv_ex : ∃ v, S v = true ∧ v ≠ u := by
      by_cases h : ∃ v, S v = true ∧ v ≠ u
      · exact h
      · exfalso; exact hns ⟨u, hu, fun v hv => by
          by_cases hvu : v = u
          · exact hvu
          · exact absurd ⟨v, hv, hvu⟩ h⟩
    rcases hv_ex with ⟨v, hv, hvu⟩
    have h1 := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange u)
    have hlt := list_countP_lt_of_witness (l := List.finRange n)
      (p := fun x => decide (x = u)) (q := fun x => decide (part x = r₀))
      (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; rw [hx]; exact hsub u hu)
      (List.mem_finRange v) (decide_eq_false hvu) (decide_eq_true (hsub v hv))
    unfold partSize; omega
  have hother_of : ∀ (S : Cut n), ¬ IsSingletonSide S → ¬ SpansTwoParts part S →
      ∀ r₀ : Fin k, (∃ s, S s = true ∧ part s = r₀) → ∃ r₁ : Fin k, r₁ ≠ r₀ ∧ 2 ≤ partSize part r₁ :=
    fun S hns hsp r₀ ⟨s, hs, hps⟩ =>
      hpair r₀ (hparts_ge2 S r₀ (fun u hu => by
        by_cases h : part u = r₀
        · exact h
        · exfalso; exact hsp ⟨u, s, hu, hs, hps ▸ h⟩) ⟨s, hs⟩ hns)
  rcases (cutVec_ne_iff_symDiff_splits (completeKPartite part) hconn X Y).mp hne with ⟨hSt, ⟨w, hSf⟩⟩
  by_cases h1 : IsSingletonSide (symDiff X Y) ∨ SpansTwoParts part (symDiff X Y)
  · have h2 : ¬ (IsSingletonSide (complCut (symDiff X Y)) ∨ SpansTwoParts part (complCut (symDiff X Y))) :=
      fun h2 => hnadj ((completeKPartite_cutAdj_iff hconn X Y).mpr ⟨h1, h2⟩)
    have heqS : symDiff X (complCut Y) = complCut (symDiff X Y) :=
      funext fun v => by simp only [symDiff, complCut]; cases X v <;> cases Y v <;> rfl
    have hnot_s : ¬ IsSingletonSide (symDiff X (complCut Y)) := fun hs => h2 (Or.inl (heqS ▸ hs))
    have hnot_sp : ¬ SpansTwoParts part (symDiff X (complCut Y)) := fun hs => h2 (Or.inr (heqS ▸ hs))
    obtain ⟨a, b, ha, hb, hab, hXa, hYa⟩ := completeKPartite_crossPart_midpoint_of_mono hconn
      ⟨w, by rw [heqS]; simp [complCut, hSf]⟩ hnot_s hnot_sp (hother_of _ hnot_s hnot_sp)
    have hSa : symDiff X Y a = false := by
      rw [heqS] at ha; simp only [complCut] at ha; cases h : symDiff X Y a <;> simp_all
    have hSb : symDiff X Y b = true := by
      rw [heqS] at hb; simp only [complCut] at hb; cases h : symDiff X Y b <;> simp_all
    have hZeq : (fun v => xor (X v) (decide (v = b ∨ v = a))) =
        (fun v => xor (X v) (decide (v = a ∨ v = b))) :=
      funext fun v => by by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp [h1, h2]
    exact ⟨b, a, hSb, hSa, Ne.symm hab, hZeq ▸ hXa, hZeq ▸ hYa.congr (cutVec_compl (completeKPartite part) Y) rfl⟩
  · exact completeKPartite_crossPart_midpoint_of_mono hconn hSt (fun h => h1 (Or.inl h))
      (fun h => h1 (Or.inr h)) (hother_of _ (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h)))

/-- Helper for `HasCutDiamGe G 2` whenever `G` admits a non-adjacent pair of distinct cuts. -/
theorem hasCutDiamGe_two_of_nonadj {n : Nat} {G : FinGraph n} {X Y : Cut n}
    (hne : cutVec G X ≠ cutVec G Y) (hnadj : ¬ CutAdj G X Y) : HasCutDiamGe G 2 := by
  refine ⟨X, Y, fun k hw => ?_⟩
  cases hw with
  | zero hXY => exact absurd hXY hne
  | step hadj rest =>
    cases rest with
    | zero hYZ => exact absurd (hadj.congr rfl hYZ) hnadj
    | step _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

/-- **Theorem 11 (Nikolaev 2024, repaired `[Nikolaev24-E1, P2-1]`):** For every complete
`k`-partite graph `K_{n_1,...,n_k}` with `k ≥ 2` and every part size `n_i ≥ 2`,
`d(CUT(K_{n_1,...,n_k})) = 2`. -/
theorem theorem11_completeKPartite_diam {n k : Nat} {part : Fin n → Fin k}
    (hk : 2 ≤ k) (hsz : ∀ r : Fin k, 2 ≤ partSize part r) :
    HasExactCutDiam (completeKPartite part) 2 := by
  have hconn := completeKPartite_connected hk fun r => Nat.le_trans (by omega) (hsz r)
  have hle : HasCutDiamLe (completeKPartite part) 2 := fun X Y => by
    by_cases heq : cutVec (completeKPartite part) X = cutVec (completeKPartite part) Y
    · exact ⟨0, Nat.zero_le 2, CutWalk.zero heq⟩
    · by_cases hadj : CutAdj (completeKPartite part) X Y
      · exact ⟨1, by omega, CutWalk.step hadj (CutWalk.zero rfl)⟩
      · obtain ⟨v_in, v_other, _, _, _, hXZ, hYZ⟩ :=
          completeKPartite_crossPart_midpoint hconn heq hadj fun r₀ _ => by
            by_cases h0 : r₀.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega, hsz ⟨1, by omega⟩⟩
            · exact ⟨⟨0, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega, hsz ⟨0, by omega⟩⟩
        exact ⟨2, Nat.le_refl 2, CutWalk.step hXZ (CutWalk.step hYZ.symm (CutWalk.zero rfl))⟩
  have hge : HasCutDiamGe (completeKPartite part) 2 := by
    let r₀ : Fin k := ⟨0, by omega⟩; let r₁ : Fin k := ⟨1, by omega⟩
    let X : Cut n := fun v => decide (part v = r₀); let Y : Cut n := fun _ => false
    obtain ⟨u₁, u₂, hu12, hpu1, hpu2⟩ := exists_two_in_part (hsz r₀)
    obtain ⟨w, hpw⟩ := exists_in_part_of_pos (Nat.le_trans (by omega) (hsz r₁))
    have hr10 : r₁ ≠ r₀ := fun h => by have := congrArg Fin.val h; simp [r₀, r₁] at this
    have hne : cutVec (completeKPartite part) X ≠ cutVec (completeKPartite part) Y :=
      (cutVec_ne_iff_symDiff_splits (completeKPartite part) hconn X Y).mpr
        ⟨⟨u₁, by simp [symDiff, X, Y, hpu1]⟩, ⟨w, by simp [symDiff, X, Y, hpw, hr10]⟩⟩
    have hnadj : ¬ CutAdj (completeKPartite part) X Y := by
      rw [completeKPartite_cutAdj_iff hconn]; rintro ⟨⟨a, _, huniq⟩ | ⟨a, b, ha, hb, hab⟩, _⟩
      · have h1 := huniq u₁ (by simp [symDiff, X, Y, hpu1])
        have h2 := huniq u₂ (by simp [symDiff, X, Y, hpu2]); exact hu12 (h1.trans h2.symm)
      · simp only [symDiff, X, Y, Bool.xor_false, decide_eq_true_eq] at ha hb
        exact hab (ha.trans hb.symm)
    exact hasCutDiamGe_two_of_nonadj hne hnadj
  exact ⟨hle, hge⟩

/-- **Theorem 8 (Neto 2016; Nikolaev 2024):** For `n₁ ≥ 2` and `n₂ ≥ 2`,
`d(CUT(K_{n₁, n₂})) = 2`. -/
theorem theorem8_completeBipartite_diam {n₁ n₂ : Nat} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) :
    HasExactCutDiam (completeBipartite n₁ n₂) 2 := by
  have hps := bipartitePart_partSize n₁ n₂
  refine theorem11_completeKPartite_diam (Nat.le_refl 2) fun r => ?_
  cases r with
  | mk rv hlt =>
    have hcases : rv = 0 ∨ rv = 1 := by omega
    rcases hcases with rfl | rfl <;> omega

/-- **Theorem 10 (Nikolaev 2024, repaired `[Nikolaev24-E1]`):** For `n₁, n₂, n₃ ≥ 2`,
`d(CUT(K_{n₁, n₂, n₃})) = 2`. -/
theorem theorem10_completeTripartite_diam {n₁ n₂ n₃ : Nat} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (h3 : 2 ≤ n₃) :
    HasExactCutDiam (completeTripartite n₁ n₂ n₃) 2 := by
  have hps := tripartitePart_partSize n₁ n₂ n₃
  refine theorem11_completeKPartite_diam (by omega) fun r => ?_
  cases r with
  | mk rv hlt =>
    have hcases : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega

/-- Symmetric-cut clique construction on any two distinct parts of size `≥ m ≥ 1`:
`ω(CUT(completeKPartite part)) ≥ 2^(m - 1)`. -/
theorem completeKPartite_clique_ge_of_two_parts {n k m : Nat} {part : Fin n → Fin k}
    {r₁ r₂ : Fin k} (hrne : r₁ ≠ r₂) (hm : 1 ≤ m)
    (h1 : m ≤ partSize part r₁) (h2 : m ≤ partSize part r₂) :
    HasCutCliqueGe (completeKPartite part) (2 ^ (m - 1)) := by
  have hconn := completeKPartite_connected_of_two_parts hrne (Nat.le_trans hm h1) (Nat.le_trans hm h2)
  let L₁ : List (Fin n) := (List.finRange n).filter (fun v => decide (part v = r₁))
  let L₂ : List (Fin n) := (List.finRange n).filter (fun v => decide (part v = r₂))
  have hlen1 : m ≤ L₁.length := by simpa [L₁, partSize, ← List.countP_eq_length_filter] using h1
  have hlen2 : m ≤ L₂.length := by simpa [L₂, partSize, ← List.countP_eq_length_filter] using h2
  have hnd1 : L₁.Nodup := (List.nodup_finRange n).filter _
  have hnd2 : L₂.Nodup := (List.nodup_finRange n).filter _
  let a : Fin m → Fin n := fun i => L₁[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen1)
  let b : Fin m → Fin n := fun i => L₂[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen2)
  have hpa : ∀ i : Fin m, part (a i) = r₁ := fun i =>
    decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt hlen1))).2
  have hpb : ∀ i : Fin m, part (b i) = r₂ := fun i =>
    decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt hlen2))).2
  have hainj : ∀ i j : Fin m, a i = a j → i = j := fun i j h =>
    Fin.ext (list_nodup_getElem_inj hnd1 (Nat.lt_of_lt_of_le i.isLt hlen1) (Nat.lt_of_lt_of_le j.isLt hlen1) h)
  have hbinj : ∀ i j : Fin m, b i = b j → i = j := fun i j h =>
    Fin.ext (list_nodup_getElem_inj hnd2 (Nat.lt_of_lt_of_le i.isLt hlen2) (Nat.lt_of_lt_of_le j.isLt hlen2) h)
  have hab_ne : ∀ i j : Fin m, a i ≠ b j := fun i j h => hrne ((hpa i).symm.trans (h ▸ hpb j))
  let symCut (f : Fin (m - 1) → Bool) : Cut n := fun v =>
    (List.finRange (m - 1)).any fun j =>
      f j && (decide (v = a ⟨j.val + 1, by have := j.isLt; omega⟩) ||
              decide (v = b ⟨j.val + 1, by have := j.isLt; omega⟩))
  have hsym_a0 : ∀ f, symCut f (a ⟨0, by omega⟩) = false := fun f => by
    cases h : symCut f (a ⟨0, by omega⟩); · rfl
    · simp only [symCut, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨j, _, _, ha0 | hb0⟩
      · have := congrArg Fin.val (hainj _ _ ha0); simp at this
      · exact absurd hb0 (hab_ne _ _)
  have hsym_b0 : ∀ f, symCut f (b ⟨0, by omega⟩) = false := fun f => by
    cases h : symCut f (b ⟨0, by omega⟩); · rfl
    · simp only [symCut, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨j, _, _, ha0 | hb0⟩
      · exact absurd ha0.symm (hab_ne _ _)
      · have := congrArg Fin.val (hbinj _ _ hb0); simp at this
  have hsym_as : ∀ f (j : Fin (m - 1)), symCut f (a ⟨j.val + 1, by have := j.isLt; omega⟩) = f j := fun f j => by
    apply Bool.eq_iff_iff.mpr; simp only [symCut, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_finRange, true_and]
    refine ⟨fun ⟨j', hfj', h'⟩ => h'.elim
      (fun ha' => (Fin.ext (by have := congrArg Fin.val (hainj _ _ ha'); dsimp only at this; omega) : j = j') ▸ hfj')
      (fun hb' => absurd hb' (hab_ne _ _)), fun hfj => ⟨j, hfj, Or.inl rfl⟩⟩
  have hsym_bs : ∀ f (j : Fin (m - 1)), symCut f (b ⟨j.val + 1, by have := j.isLt; omega⟩) = f j := fun f j => by
    apply Bool.eq_iff_iff.mpr; simp only [symCut, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_finRange, true_and]
    refine ⟨fun ⟨j', hfj', h'⟩ => h'.elim (fun ha' => absurd ha'.symm (hab_ne _ _))
      (fun hb' => (Fin.ext (by have := congrArg Fin.val (hbinj _ _ hb'); dsimp only at this; omega) : j = j') ▸ hfj'),
      fun hfj => ⟨j, hfj, Or.inr rfl⟩⟩
  let C : List (Cut n) := (allBoolVecs (m - 1)).map symCut
  refine ⟨C, by simp [C], fun i j hij => ?_⟩
  have hi : i.val < (allBoolVecs (m - 1)).length := by simpa [C] using i.isLt
  have hj : j.val < (allBoolVecs (m - 1)).length := by simpa [C] using j.isLt
  let fi := (allBoolVecs (m - 1))[i.val]'hi; let fj := (allBoolVecs (m - 1))[j.val]'hj
  have hci : C[i.val] = symCut fi := by simp [C, fi]
  have hcj : C[j.val] = symCut fj := by simp [C, fj]
  rw [hci, hcj, completeKPartite_cutAdj_iff hconn]
  have hfne : fi ≠ fj := fun h => hij (Fin.ext (list_nodup_getElem_inj (allBoolVecs_nodup (m - 1)) hi hj h))
  have hdiff : ∃ t : Fin (m - 1), fi t ≠ fj t := by
    by_cases h : ∃ t, fi t ≠ fj t; · exact h
    · exfalso; apply hfne; funext t; by_cases ht : fi t = fj t; · exact ht
      · exact absurd ⟨t, ht⟩ h
  rcases hdiff with ⟨t, ht⟩
  have hxor : xor (fi t) (fj t) = true := by cases h1' : fi t <;> cases h2' : fj t <;> simp_all
  refine ⟨Or.inr ⟨a ⟨t.val + 1, by have := t.isLt; omega⟩, b ⟨t.val + 1, by have := t.isLt; omega⟩,
            by simp [symDiff, hsym_as, hxor], by simp [symDiff, hsym_bs, hxor],
            by rw [hpa, hpb]; exact hrne⟩,
          Or.inr ⟨a ⟨0, by omega⟩, b ⟨0, by omega⟩,
            by simp [complCut, symDiff, hsym_a0], by simp [complCut, symDiff, hsym_b0],
            by rw [hpa, hpb]; exact hrne⟩⟩

/-- **Theorem 9 (Nikolaev 2024):** For any complete bipartite graph `K_{n₁, n₂}` with
`n₁ ≥ 1` and `n₂ ≥ 1`, `ω(CUT(K_{n₁, n₂})) ≥ 2^(min n₁ n₂ - 1)`. -/
theorem theorem9_completeBipartite_clique {n₁ n₂ : Nat} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    HasCutCliqueGe (completeBipartite n₁ n₂) (2 ^ (min n₁ n₂ - 1)) := by
  have hps := bipartitePart_partSize n₁ n₂
  exact completeKPartite_clique_ge_of_two_parts
    (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩)
    (fun h => by have := congrArg Fin.val h; simp at this)
    (by omega) (by omega) (by omega)

/-- **Theorem 12 (Nikolaev 2024, guarded `k ≥ 2`, `n₂ ≥ 1`, `[Nikolaev24-E2]`):** For any
complete `k`-partite graph with `k ≥ 2` and non-increasing part sizes `n₁ ≥ n₂ ≥ … ≥ n_k`
(`1 ≤ n₂`), `ω(CUT(K_{n_1,...,n_k})) ≥ 2^(n₂ - 1)`. -/
theorem theorem12_completeKPartite_clique {n k : Nat} {part : Fin n → Fin k}
    (hk : 2 ≤ k) (hsorted : ∀ i j : Fin k, i.val ≤ j.val → partSize part j ≤ partSize part i)
    (hn2 : 1 ≤ partSize part ⟨1, by omega⟩) :
    HasCutCliqueGe (completeKPartite part) (2 ^ (partSize part ⟨1, by omega⟩ - 1)) :=
  completeKPartite_clique_ge_of_two_parts
    (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩)
    (fun h => by have := congrArg Fin.val h; simp at this)
    hn2 (hsorted ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (Nat.le_refl _)

/-! ## Section 3: Kernel-Checked Refutations and Sharpness Witnesses -/

/-- **`[Nikolaev24-E1]` Refutation of published Theorem 10 Case 3 WLOG on `K_{2,2,2}`:**
Setting `X := V₀ ∪ V₁` and `Y := ∅` satisfies Case 3 (`V₀ \ (X Δ Y) = ∅` and `V₁ \ (X Δ Y) = ∅`),
yet `X` covers BOTH `V₀` and `V₁` so neither `(X, Y)` nor `(Y, X)` satisfies the published WLOG
`X ∩ V_a ≠ V_a ∧ Y ∩ V_b ≠ V_b`; meanwhile the repaired cross-part midpoint `Z = X Δ {0, 4}`
(`0 ∈ V₀`, `4 ∈ V₂`) is adjacent to both `X` and `Y`. -/
theorem refutation_thm10_case3_K222 :
    let G := completeTripartite 2 2 2
    let p := tripartitePart 2 2 2
    let X : Cut 6 := fun v => decide (v.val < 4)
    let Y : Cut 6 := fun _ => false
    let Z : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 4))
    (∀ v : Fin 6, p v = ⟨0, by omega⟩ → symDiff X Y v = true) ∧
    (∀ v : Fin 6, p v = ⟨1, by omega⟩ → symDiff X Y v = true) ∧
    ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ X v = false) ∧
       (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ Y v = false)) ∧
    ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ Y v = false) ∧
       (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ X v = false)) ∧
    ¬ CutAdj G X Y ∧ CutAdj G X Z ∧ CutAdj G Y Z := by
  intro G p X Y Z
  have hps := tripartitePart_partSize 2 2 2
  have hconn : IsConnected G := completeKPartite_connected (by omega) fun r => by
    cases r with | mk rv hlt =>
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
  have hc0 : ∀ v : Fin 6, p v = ⟨0, by omega⟩ → symDiff X Y v = true := fun v hv => by
    simp only [p, tripartitePart] at hv; by_cases h1 : v.val < 2
    · simp [symDiff, X, Y, show v.val < 4 by omega]
    · by_cases h2 : v.val < 4 <;> simp [h1, h2] at hv
  have hc1 : ∀ v : Fin 6, p v = ⟨1, by omega⟩ → symDiff X Y v = true := fun v hv => by
    simp only [p, tripartitePart] at hv; by_cases h1 : v.val < 2; · simp [h1] at hv
    · by_cases h2 : v.val < 4; · simp [symDiff, X, Y, h2]
      · simp [h1, h2] at hv
  have hnot1 : ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ X v = false) ∧
      (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ Y v = false)) := by
    rintro ⟨⟨v, hv, hXv⟩, _⟩; have := hc0 v hv; simp [symDiff, Y, hXv] at this
  have hnot2 : ¬ ((∃ v : Fin 6, p v = ⟨0, by omega⟩ ∧ Y v = false) ∧
      (∃ v : Fin 6, p v = ⟨1, by omega⟩ ∧ X v = false)) := by
    rintro ⟨_, ⟨v, hv, hXv⟩⟩; have := hc1 v hv; simp [symDiff, Y, hXv] at this
  have hnadj : ¬ CutAdj G X Y := by
    rw [completeKPartite_cutAdj_iff hconn]; rintro ⟨_, ⟨a, _, hu⟩ | ⟨a, b, ha, hb, hab⟩⟩
    · have h4 := hu ⟨4, by omega⟩ rfl; have h5 := hu ⟨5, by omega⟩ rfl
      have := congrArg Fin.val (h4.trans h5.symm); simp at this
    · simp only [complCut, symDiff, X, Y, Bool.xor_false, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      have hpa : p a = ⟨2, by omega⟩ := by
        simp only [p, tripartitePart]; simp [show ¬(a.val < 2) by omega, show ¬(a.val < 4) by omega]
      have hpb : p b = ⟨2, by omega⟩ := by
        simp only [p, tripartitePart]; simp [show ¬(b.val < 2) by omega, show ¬(b.val < 4) by omega]
      exact hab (hpa.trans hpb.symm)
  have hXZ : CutAdj G X Z := (completeKPartite_cutAdj_iff hconn X Z).mpr
    ⟨Or.inr ⟨⟨0, by omega⟩, ⟨4, by omega⟩, rfl, rfl, by decide⟩,
     Or.inr ⟨⟨1, by omega⟩, ⟨5, by omega⟩, rfl, rfl, by decide⟩⟩
  have hYZ : CutAdj G Y Z := (completeKPartite_cutAdj_iff hconn Y Z).mpr
    ⟨Or.inr ⟨⟨1, by omega⟩, ⟨4, by omega⟩, rfl, rfl, by decide⟩,
     Or.inr ⟨⟨0, by omega⟩, ⟨5, by omega⟩, rfl, rfl, by decide⟩⟩
  exact ⟨hc0, hc1, hnot1, hnot2, hnadj, hXZ, hYZ⟩

/-- **`[Nikolaev24-P2-1]` Refutation of same-part vertex selection on `K_{3,3}`:**
For `X = {0, 1}` and `Y = ∅` in `K_{3,3}` (`V₀ = {0, 1, 2}`, `V₁ = {3, 4, 5}`), picking same-part
`v_in = 0 ∈ S ∩ V₀` and `v_other = 2 ∈ (V \ S) ∩ V₀` produces `Z_bad = {1, 2}` which is adjacent
to NEITHER `X` nor `Y`; contrasting with cross-part `v_other = 3 ∈ V₁`, where `Z_good = {1, 3}` is
adjacent to BOTH `X` and `Y`. -/
theorem refutation_same_part_witness_K33 :
    let G := completeBipartite 3 3
    let X : Cut 6 := fun v => decide (v.val < 2)
    let Y : Cut 6 := fun _ => false
    let Z_bad : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 2))
    let Z_good : Cut 6 := fun v => xor (X v) (decide (v.val = 0 ∨ v.val = 3))
    ¬ CutAdj G X Y ∧ ¬ CutAdj G X Z_bad ∧ ¬ CutAdj G Y Z_bad ∧
    CutAdj G X Z_good ∧ CutAdj G Y Z_good := by
  intro G X Y Z_bad Z_good
  have hps := bipartitePart_partSize 3 3
  have hconn : IsConnected G := completeKPartite_connected (Nat.le_refl 2) fun r => by
    cases r with | mk rv hlt =>
      have : rv = 0 ∨ rv = 1 := by omega
      rcases this with rfl | rfl <;> omega
  have hmono_fail : ∀ (A B : Cut 6) (u₁ u₂ : Fin 6), u₁ ≠ u₂ →
      symDiff A B u₁ = true → symDiff A B u₂ = true →
      (∀ v : Fin 6, symDiff A B v = true → v.val < 3) → ¬ CutAdj G A B := by
    intro A B u₁ u₂ hu12 h1 h2 hlt hadj
    rcases ((completeKPartite_cutAdj_iff hconn A B).mp hadj).1 with ⟨a, _, hu⟩ | ⟨a, b, ha, hb, hab⟩
    · exact hu12 ((hu u₁ h1).trans (hu u₂ h2).symm)
    · have hpa : bipartitePart 3 3 a = ⟨0, by omega⟩ := by simp [bipartitePart, hlt a ha]
      have hpb : bipartitePart 3 3 b = ⟨0, by omega⟩ := by simp [bipartitePart, hlt b hb]
      exact hab (hpa.trans hpb.symm)
  have hXY : ¬ CutAdj G X Y :=
    hmono_fail X Y ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) rfl rfl (by decide)
  have hXZb : ¬ CutAdj G X Z_bad :=
    hmono_fail X Z_bad ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) rfl rfl (by decide)
  have hYZb : ¬ CutAdj G Y Z_bad :=
    hmono_fail Y Z_bad ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) rfl rfl (by decide)
  exact ⟨hXY, hXZb, hYZb,
    (completeKPartite_cutAdj_iff hconn X Z_good).mpr
      ⟨Or.inr ⟨⟨0, by omega⟩, ⟨3, by omega⟩, rfl, rfl, by decide⟩,
       Or.inr ⟨⟨1, by omega⟩, ⟨4, by omega⟩, rfl, rfl, by decide⟩⟩,
    (completeKPartite_cutAdj_iff hconn Y Z_good).mpr
      ⟨Or.inr ⟨⟨1, by omega⟩, ⟨3, by omega⟩, rfl, rfl, by decide⟩,
       Or.inr ⟨⟨0, by omega⟩, ⟨4, by omega⟩, rfl, rfl, by decide⟩⟩⟩

/-- Every star `K_{1, m}` (`m ≥ 1`) is a tree. -/
theorem completeBipartite_one_isTree {m : Nat} (hm : 1 ≤ m) : IsTree (completeBipartite 1 m) := by
  have hps := bipartitePart_partSize 1 m
  have hconn : IsConnected (completeBipartite 1 m) := completeKPartite_connected (Nat.le_refl 2) fun r => by
    cases r with | mk rv hlt => have : rv = 0 ∨ rv = 1 := (by omega); rcases this with rfl | rfl <;> omega
  refine ⟨hconn, fun u v huv hr => ?_⟩
  have hne := (completeBipartite 1 m).adj_ne huv; have hm0 : 0 < 1 + m := by omega
  have hstar : ∀ w : Fin (1 + m), w.val ≠ 0 → ∀ x : Fin (1 + m),
      ((completeBipartite 1 m).delEdge ⟨0, hm0⟩ w).adj w x = false := fun w hw x => by
    simp only [FinGraph.delEdge, completeBipartite, completeKPartite, bipartitePart, sameUnorderedEdge]
    by_cases hx : x.val = 0
    · rw [show x = ⟨0, hm0⟩ from Fin.ext hx]; simp
    · simp [show ¬(w.val < 1) by omega, show ¬(x.val < 1) by omega]
  have hno_step : ∀ w : Fin (1 + m), w.val ≠ 0 → ∀ z : Fin (1 + m), z ≠ w →
      ¬ Reachable ((completeBipartite 1 m).delEdge ⟨0, hm0⟩ w) w z := fun w hw z hzw hrw => by
    cases hrw with | refl => exact hzw rfl | step hadj _ => rw [hstar w hw _] at hadj; cases hadj
  by_cases hu : u.val = 0
  · rw [show u = ⟨0, hm0⟩ from Fin.ext hu] at hne hr
    exact hno_step v (fun h => hne (Fin.ext h.symm)) ⟨0, hm0⟩ hne hr.symm
  · have hv : v.val = 0 := by
      by_cases hv1 : v.val < 1; · omega
      · exfalso; simp only [completeBipartite, completeKPartite, bipartitePart,
          show ¬(u.val < 1) by omega, hv1, ↓reduceIte] at huv; exact absurd huv (by decide)
    rw [show v = ⟨0, hm0⟩ from Fin.ext hv, FinGraph.delEdge_comm] at hr
    rw [show v = ⟨0, hm0⟩ from Fin.ext hv] at hne
    exact hno_step u hu ⟨0, hm0⟩ (Ne.symm hne) hr

/-- Sharpness of `n_i ≥ 2` in Theorem 8: `K_{1,3}` is a tree on `4` vertices, so
`d(CUT(K_{1,3})) = 3 ≠ 2`. -/
theorem sharpness_thm8_K13 :
    IsTree (completeBipartite 1 3) ∧ HasExactCutDiam (completeBipartite 1 3) 3 :=
  ⟨completeBipartite_one_isTree (by omega),
   (corollary2_tree_diam_clique (completeBipartite 1 3) (completeBipartite_one_isTree (by omega)) (by omega)).1⟩

/-- Non-necessity of `n_i ≥ 2` for `k ≥ 3`: `K_{1,2,2}` still satisfies `d(CUT(K_{1,2,2})) = 2`
because every part of size `≥ 2` (`V₁` and `V₂`) still has a partner part of size `≥ 2`. -/
theorem sharpness_thm10_K122 : HasExactCutDiam (completeTripartite 1 2 2) 2 := by
  have hps := tripartitePart_partSize 1 2 2
  have hconn : IsConnected (completeTripartite 1 2 2) :=
    completeKPartite_connected (by omega) fun r => by
      cases r with | mk rv hlt =>
        have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
  have hle : HasCutDiamLe (completeTripartite 1 2 2) 2 := fun X Y => by
    by_cases heq : cutVec (completeTripartite 1 2 2) X = cutVec (completeTripartite 1 2 2) Y
    · exact ⟨0, Nat.zero_le 2, CutWalk.zero heq⟩
    · by_cases hadj : CutAdj (completeTripartite 1 2 2) X Y
      · exact ⟨1, by omega, CutWalk.step hadj (CutWalk.zero rfl)⟩
      · obtain ⟨_, _, _, _, _, hXZ, hYZ⟩ := completeKPartite_crossPart_midpoint hconn heq hadj fun r₀ hr₀ => by
          cases r₀ with | mk rv hlt =>
            have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
            rcases this with rfl | rfl | rfl
            · omega
            · exact ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this, by omega⟩
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this, by omega⟩
        exact ⟨2, Nat.le_refl 2, CutWalk.step hXZ (CutWalk.step hYZ.symm (CutWalk.zero rfl))⟩
  have hge : HasCutDiamGe (completeTripartite 1 2 2) 2 := by
    let X : Cut 5 := fun v => decide (v.val = 1 ∨ v.val = 2); let Y : Cut 5 := fun _ => false
    have hne : cutVec (completeTripartite 1 2 2) X ≠ cutVec (completeTripartite 1 2 2) Y :=
      (cutVec_ne_iff_symDiff_splits (completeTripartite 1 2 2) hconn X Y).mpr
        ⟨⟨⟨1, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    have hnadj : ¬ CutAdj (completeTripartite 1 2 2) X Y := by
      rw [completeKPartite_cutAdj_iff hconn]; rintro ⟨⟨a, _, hu⟩ | ⟨a, b, ha, hb, hab⟩, _⟩
      · have h1 := hu ⟨1, by omega⟩ rfl; have h2 := hu ⟨2, by omega⟩ rfl
        have := congrArg Fin.val (h1.trans h2.symm); simp at this
      · simp only [symDiff, X, Y, Bool.xor_false, decide_eq_true_eq] at ha hb
        have hpa : tripartitePart 1 2 2 a = ⟨1, by omega⟩ :=
          ha.elim (fun h1 => by simp [tripartitePart, h1]) (fun h2 => by simp [tripartitePart, h2])
        have hpb : tripartitePart 1 2 2 b = ⟨1, by omega⟩ :=
          hb.elim (fun h1 => by simp [tripartitePart, h1]) (fun h2 => by simp [tripartitePart, h2])
        exact hab (hpa.trans hpb.symm)
    exact hasCutDiamGe_two_of_nonadj hne hnadj
  exact ⟨hle, hge⟩

/-- **`[Nikolaev24-E2]` Boundary witnesses for Theorem 12 (`k = 1` and `n₂ = 1`):**
For `k = 1`, `completeKPartite (fun _ : Fin n => 0)` is edgeless with exact clique number `1`
(showing why `k ≥ 2` is essential); for `k = 2` and `n₂ = 1`, `K_{3,1}` satisfies the guarded
lower bound `ω ≥ 2^(1 - 1) = 1` (with exact clique number `2`). -/
theorem boundary_thm12_k1_and_n2_one (n : Nat) :
    let G1 := completeKPartite (fun _ : Fin n => (⟨0, Nat.zero_lt_one⟩ : Fin 1))
    G1.edgeCount = 0 ∧ HasExactCutClique G1 1 ∧
    HasCutCliqueGe (completeBipartite 3 1) (2 ^ (min 3 1 - 1)) := by
  intro G1
  have hempty : G1 = emptyGraph n := FinGraph.ext fun u v => by simp [G1, completeKPartite, emptyGraph]
  have hec : G1.edgeCount = 0 := by rw [hempty, emptyGraph_edgeCount]
  have hno_adj : ∀ X Y : Cut n, ¬ CutAdj G1 X Y := fun X Y hadj => by
    apply hadj.ne; funext e; exfalso; have hlt := e.isLt; omega
  have hclGe1 : HasCutCliqueGe G1 1 := ⟨[fun _ => false], rfl, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    simp only [List.length_singleton] at hi hj; exact absurd (Fin.ext (by dsimp only; omega)) hij⟩
  have hclLe1 : HasCutCliqueLe G1 1 := fun C hC => by
    cases C with
    | nil => exact Nat.zero_le 1
    | cons X rest => cases rest with
      | nil => exact Nat.le_refl 1
      | cons Y _ =>
        exact absurd (hC ⟨0, by simp⟩ ⟨1, by simp⟩ (fun h => by have := congrArg Fin.val h; simp at this)) (hno_adj X Y)
  exact ⟨hec, ⟨hclGe1, hclLe1⟩, theorem9_completeBipartite_clique (by omega) (by omega)⟩

/-! ## Section 4: Handshaking Lemma, Bipartite Edge Count, and Table 1 Phase Transition -/

/-- Shifting the initial accumulator of an additive `List.foldl`. -/
theorem list_foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun a x => a + f x) init = init + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih (f a)]; omega

/-- Additivity of `List.foldl` sums over pointwise sums. -/
theorem list_foldl_add_add {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun a x => a + (f x + g x)) 0 =
    l.foldl (fun a x => a + f x) 0 + l.foldl (fun a x => a + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift xs (fun y => f y + g y), list_foldl_add_shift xs f,
        list_foldl_add_shift xs g, ih]; omega

/-- Summing a `0/1` Boolean indicator via `List.foldl` equals `List.countP`. -/
theorem list_foldl_add_ite_one {α : Type} (l : List α) (p : α → Bool) :
    l.foldl (fun a x => a + if p x then 1 else 0) 0 = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.countP_cons]
    rw [list_foldl_add_shift xs, ih]; cases p x <;> simp <;> omega

/-- Monotonicity of additive `List.foldl` under pointwise `≤`. -/
theorem list_foldl_add_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : l.foldl (fun a x => a + f x) 0 ≤ l.foldl (fun a x => a + g x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift xs f, list_foldl_add_shift xs g]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy); omega

/-- Deleting an existing edge `{a, b}` lowers the degree of `a` and `b` by `1` and preserves all others. -/
theorem deg_delEdge {n : Nat} (G : FinGraph n) {a b : Fin n} (hab : G.adj a b = true) (v : Fin n) :
    deg G v = deg (G.delEdge a b) v + if decide (v = a ∨ v = b) then 1 else 0 := by
  have hne := G.adj_ne hab; unfold deg
  by_cases hv1 : v = a
  · subst hv1; simp only [true_or, decide_true, ↓reduceIte]
    refine list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange b)
      (by simp [FinGraph.delEdge, sameUnorderedEdge]) hab fun y _ hy => ?_
    have hs : sameUnorderedEdge v y v b = false := by
      simp only [sameUnorderedEdge, decide_eq_false_iff_not]; rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hy h2
      · exact hne h1
    simp [FinGraph.delEdge, hs]
  · by_cases hv2 : v = b
    · subst hv2; simp only [hv1, or_true, decide_true, ↓reduceIte]
      refine list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange a)
        (by simp [FinGraph.delEdge, sameUnorderedEdge]) (G.symm _ _ ▸ hab) fun y _ hy => ?_
      have hs : sameUnorderedEdge v y a v = false := by
        simp only [sameUnorderedEdge, decide_eq_false_iff_not]; rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hne h1.symm
        · exact hy h2
      simp [FinGraph.delEdge, hs]
    · simp only [hv1, hv2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine list_countP_congr_eq fun y _ => ?_
      have hs : sameUnorderedEdge v y a b = false := by
        simp only [sameUnorderedEdge, decide_eq_false_iff_not]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hv1 h1
        · exact hv2 h1
      simp [FinGraph.delEdge, hs]

/-- Adding a non-existing edge `{a, b}` increases the degree of `a` and `b` by `1` and preserves all others. -/
theorem deg_addEdge {n : Nat} (G : FinGraph n) {a b : Fin n} (hab : a ≠ b)
    (hnot : G.adj a b = false) (v : Fin n) :
    deg (addEdge G a b hab) v = deg G v + if decide (v = a ∨ v = b) then 1 else 0 := by
  have h1 : (addEdge G a b hab).adj a b = true := by simp [addEdge, sameUnorderedEdge]
  have hdel : (addEdge G a b hab).delEdge a b = G := FinGraph.ext fun u w => by
    simp only [FinGraph.delEdge, addEdge]; cases hs : sameUnorderedEdge u w a b
    · simp
    · simp only [Bool.not_true, Bool.and_false]; simp only [sameUnorderedEdge, decide_eq_true_eq] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot.symm
      · rw [G.symm]; exact hnot.symm
  have hd := deg_delEdge (addEdge G a b hab) h1 v; rw [hdel] at hd; exact hd

/-- Handshaking Lemma: `∑_v deg G v = 2 * G.edgeCount`. -/
theorem sum_deg_eq_two_mul_edgeCount {n : Nat} (G : FinGraph n) :
    (List.finRange n).foldl (fun acc v => acc + deg G v) 0 = 2 * G.edgeCount := by
  suffices ∀ (m : Nat) (H : FinGraph n), H.edgeCount = m →
      (List.finRange n).foldl (fun acc v => acc + deg H v) 0 = 2 * H.edgeCount from
    this G.edgeCount G rfl
  intro m; induction m with
  | zero =>
    intro H hm
    have he : H = emptyGraph n := FinGraph.ext fun u v => by
      cases h : H.adj u v
      · rfl
      · obtain ⟨i, _⟩ := H.exists_edgeIdx_symm h; exact absurd i.isLt (by omega)
    rw [he, emptyGraph_edgeCount]
    have h0 : ∀ l : List (Fin n), l.foldl (fun acc v => acc + deg (emptyGraph n) v) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ xs ih =>
        simp only [List.foldl_cons, Nat.zero_add]; rw [list_foldl_add_shift xs, ih]
        simp [deg, emptyGraph, list_countP_false]
    exact h0 _
  | succ m ih =>
    intro H hm
    let e := H.edgeAt ⟨0, by omega⟩; have hspec := H.edgeAt_spec ⟨0, by omega⟩
    have hab := H.adj_ne hspec.2; let H' := H.delEdge e.1 e.2
    have hdel : H'.edgeCount + 1 = H.edgeCount := H.edgeCount_delEdge hspec.2
    have hih := ih H' (by omega)
    have hfold_eq : (List.finRange n).foldl (fun acc v => acc + deg H v) 0 =
        (List.finRange n).foldl (fun acc v => acc + (deg H' v +
          if decide (v = e.1 ∨ v = e.2) then 1 else 0)) 0 := by
      congr 1; funext acc v; rw [deg_delEdge H hspec.2 v]
    have hpair2 : (List.finRange n).countP (fun v => decide (v = e.1 ∨ v = e.2)) = 2 := by
      have h1 := list_countP_singleton (List.nodup_finRange n) (List.mem_finRange e.1)
      have h2 := list_countP_flip_one (List.nodup_finRange n) (List.mem_finRange e.2)
        (p := fun v => decide (v = e.1)) (q := fun v => decide (v = e.1 ∨ v = e.2))
        (decide_eq_false (Ne.symm hab)) (by simp) (fun y _ hy => by simp [hy])
      omega
    rw [hfold_eq, list_foldl_add_add, hih, list_foldl_add_ite_one, hpair2]; omega

/-- Exact edge count `|E(K_{n₁, n₂})| = n₁ * n₂`. -/
theorem completeBipartite_edgeCount (n₁ n₂ : Nat) :
    (completeBipartite n₁ n₂).edgeCount = n₁ * n₂ := by
  have hsum := sum_deg_eq_two_mul_edgeCount (completeBipartite n₁ n₂)
  have hps := bipartitePart_partSize n₁ n₂
  have hdeg : ∀ v : Fin (n₁ + n₂), deg (completeBipartite n₁ n₂) v =
      if decide (v.val < n₁) then n₂ else n₁ := fun v => by
    unfold deg; by_cases hv : v.val < n₁
    · simp only [hv, decide_true, ↓reduceIte]
      rw [list_countP_congr_eq (q := fun u : Fin (n₁ + n₂) => decide (bipartitePart n₁ n₂ u = ⟨1, by omega⟩))
        fun u _ => by simp only [completeBipartite, completeKPartite, bipartitePart, hv, ↓reduceIte]
                      by_cases hu : u.val < n₁ <;> simp [hu]]
      exact hps.2
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [list_countP_congr_eq (q := fun u : Fin (n₁ + n₂) => decide (bipartitePart n₁ n₂ u = ⟨0, by omega⟩))
        fun u _ => by simp only [completeBipartite, completeKPartite, bipartitePart, hv, ↓reduceIte]
                      by_cases hu : u.val < n₁ <;> simp [hu]]
      exact hps.1
  have hfold_const : ∀ (l : List (Fin (n₁ + n₂))) (p : Fin (n₁ + n₂) → Bool) (a b : Nat),
      l.foldl (fun acc v => acc + if p v then a else b) 0 =
      a * l.countP p + b * l.countP (fun v => !p v) := by
    intro l p a b; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.countP_cons]
      rw [list_foldl_add_shift xs, ih]; cases p x <;> simp <;> rw [Nat.mul_succ] <;> omega
  have hfold_eq : (List.finRange (n₁ + n₂)).foldl (fun acc v => acc + deg (completeBipartite n₁ n₂) v) 0 =
      (List.finRange (n₁ + n₂)).foldl (fun acc v => acc + if decide (v.val < n₁) then n₂ else n₁) 0 := by
    congr 1; funext acc v; rw [hdeg v]
  rw [hfold_eq, hfold_const] at hsum
  have hc0 : (List.finRange (n₁ + n₂)).countP (fun v : Fin (n₁ + n₂) => decide (v.val < n₁)) = n₁ := by
    rw [list_countP_congr_eq (q := fun v : Fin (n₁ + n₂) => decide (bipartitePart n₁ n₂ v = ⟨0, by omega⟩))
      fun v _ => by simp only [bipartitePart]; by_cases h : v.val < n₁ <;> simp [h]]
    exact hps.1
  have hc1 : (List.finRange (n₁ + n₂)).countP (fun v : Fin (n₁ + n₂) => !decide (v.val < n₁)) = n₂ := by
    have hcomp := list_countP_compl (List.finRange (n₁ + n₂)) (fun v : Fin (n₁ + n₂) => decide (v.val < n₁))
    rw [List.length_finRange, hc0] at hcomp; omega
  rw [hc0, hc1, Nat.mul_comm n₂ n₁] at hsum; omega

/-- **Table 1 Linear-to-Superpolynomial Phase Transition (Nikolaev 2024, Sections 1 & 6):**
For every `s ≥ 12`, `K_{s,s}` has `|E| = s^2` edges and `ω(CUT(K_{s,s})) ≥ 2^(s - 1) > 4 * |E|`,
strictly exceeding both cactus (`≤ 2|E|`) and almost-tree-`(2)` (`≤ 4|E|`) linear upper bounds. -/
theorem table1_phase_transition_Kss {s : Nat} (hs : 12 ≤ s) :
    (completeBipartite s s).edgeCount = s * s ∧
    HasCutCliqueGe (completeBipartite s s) (2 ^ (s - 1)) ∧
    4 * (completeBipartite s s).edgeCount < 2 ^ (s - 1) := by
  have hpow : ∀ k : Nat, 12 ≤ k → 4 * (k * k) < 2 ^ (k - 1) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk12 : k = 11
      · subst hk12; decide
      · have hprev := ih (by omega)
        have hstep : 2 ^ k = 2 * 2 ^ (k - 1) := by
          cases k with
          | zero => omega
          | succ m => simp [Nat.pow_succ']
        have hquad : 4 * ((k + 1) * (k + 1)) ≤ 8 * (k * k) := by
          have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have : 2 * k + 1 ≤ k * k := by have := Nat.mul_le_mul_left k (show 3 ≤ k by omega); omega
          omega
        change 4 * ((k + 1) * (k + 1)) < 2 ^ k; omega
  refine ⟨completeBipartite_edgeCount s s, ?_, ?_⟩
  · have h9 := theorem9_completeBipartite_clique (n₁ := s) (n₂ := s) (by omega) (by omega)
    simpa [Nat.min_self] using h9
  · rw [completeBipartite_edgeCount]; exact hpow s hs

end PNP.Nikolaev24KPartiteDiameterCliqueTheorem
