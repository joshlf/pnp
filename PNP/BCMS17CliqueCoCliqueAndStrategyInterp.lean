/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17IRMCalcInterpolationAndDuality
import PNP.BCMS16QBFCPHierarchySeparations

/-!
# `CliqueCoClique` Exponential Lower Bounds & `Frege+∀red` Separation (`PNP.BCMS17CliqueCoCliqueAndStrategyInterp`)

Instantiates the monotone feasible interpolation and strategy-extraction theorems of Beyersdorff,
Chew, Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"*
(LMCS 13(2:7), 2017, `https://doi.org/10.23638/LMCS-13(2:7)2017` ; ICALP 2015,
`https://doi.org/10.1007/978-3-662-47672-7_15` ; arXiv:1611.01328; ECCC TR15-059)
directly on the live genuine-QBF formula family `BCMS16QBFCPMonotoneInterpolation.cliqueCoCliquePCNF`:

1. **Concrete `K_4` Refutation of the Paper Edge-Polarity Typo:**
   - Section 4 of BCMS17 writes `F_{i,j,u,v} = ¬q_{i,u} ∨ ¬q_{j,v} ∨ p_{u,v}` (positive `p_{u,v}`)
     while simultaneously annotating `p_{u,v} = 0` for "edge present". We give a kernel-checked
     `decide` refutation (`bcms17_k4_edge_polarity_typo_refutation`) over all `2^8 = 256`
     clique-matrix assignments on `K_4` (`n = 4, k = 2`) proving that under `p_{u,v} = false`
     the formula is unsatisfiable on `K_4` and satisfiable on the edgeless graph `E_4` (encoding
     Independent Set rather than Clique), whereas under `p_{u,v} = true` (as in
     `BCMS16QBFCPMonotoneInterpolation.ccQBFClausesA`) `K_4` is satisfied and `E_4` is refuted.

2. **Exact Alignment with Live `cliqueCoCliquePCNF`:**
   - Constructs `cliqueCoCliqueSplitPCNF n k : SplitPCNF` with exact propositional equality
     `(cliqueCoCliqueSplitPCNF n k).toPCNF = cliqueCoCliquePCNF n k`, positive-only `p`-occurrences
     in `A` (`pPosInA`), and exact semantic equivalences
     `evalPCNF ((cliqueCoCliqueSplitPCNF n k).leftPCNF p) = true ↔ hasClique n k p` and
     `evalPCNF ((cliqueCoCliqueSplitPCNF n k).rightPCNF p) = true ↔ ¬hasClique n k p`.

3. **Unconditional `2^{Ω(n^{1/8})}` Exponential Lower Bounds & `Frege+∀red` Separation (Thm 4.2, Sec 5 Cor):**
   - Transfers `MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound` (`t ≥ 2`,
     `n ≥ 256 * t ^ 8`, `k = t ^ 2 + 1`) to unconditional `2 ^ t` exponential lower bounds on
     `cliqueCoCliquePCNF n (t ^ 2 + 1)` across all seven QBF resolution calculi (`Q-Res`, `QU-Res`,
     `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`, `IR(M)-calc`) as well as the selector family
     `Φ_{n, k}^b` (`BCMS17` Section 5 Corollary).
   - Pairs these lower bounds with `BCMS16QBFCPHierarchySeparations.qfrege_cliqueCoClique_poly_refutation`
     to establish an unconditional exponential separation between `Frege+∀red` and every QBF
     resolution calculus on the exact same `cliqueCoCliquePCNF` formula family.
-/

namespace PNP.BCMS17CliqueCoCliqueAndStrategyInterp

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.BCMS17LQUPlusAndSubsumptionCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BCMS16QBFExtendedCPForallRed
open PNP.BCMS16QBFCPMonotoneInterpolation
open PNP.BCMS16QBFCPHierarchySeparations
open PNP.BCMS17QBFResFeasibleInterpolation
open PNP.BCMS17IRMCalcInterpolationAndDuality
open PNP.FregeAndEFForallRedCore (forwardSchemaConst)
open PNP.QBFFregeStrategyCore (QFregeProof)

private theorem intSum_eq_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : ThresholdAndNaturalProofsFrontier.intSum xs f = 0 := by
  have hgen : ∀ (ys : List α) (acc : Int), (∀ x ∈ ys, f x = 0) →
      ys.foldl (fun a x => a + f x) acc = acc := by
    intro ys
    induction ys with
    | nil => intro acc _; rfl
    | cons y rest ih =>
        intro acc hall
        simp only [List.foldl_cons, hall y List.mem_cons_self, Int.add_zero]
        exact ih acc fun x hx => hall x (List.mem_cons_of_mem _ hx)
  exact hgen xs 0 h

/-! ## Section 1: Concrete `K_4` Refutation of the BCMS17 Section 4 Edge-Polarity Typo -/

/-- Direct Boolean evaluator for the `n = 4, k = 2` `A_4(p, q)` clause system
`C_i ∧ D_{i,j,u} ∧ E_{i,u,v} ∧ F_{i,j,u,v}` with positive edge literals `p_{u,v}`, testing
existence of a `2 × 4` matrix `q` (encoded as two 4-bit row masks `m0, m1 : Fin 16`, covering
all `16 * 16 = 256` matrices) satisfying all clauses. -/
def evalBCMS17A4 (edgePresent : Fin 4 → Fin 4 → Bool) (pVal : Bool → Bool) : Bool :=
  (List.finRange 16).any fun m0 =>
    (List.finRange 16).any fun m1 =>
      let q : Fin 2 → Fin 4 → Bool := fun i u =>
        let m := if i.val == 0 then m0.val else m1.val
        (m / (2 ^ u.val)) % 2 == 1
      -- C_i: each row i ∈ {0, 1} selects at least one vertex u ∈ {0, 1, 2, 3}
      let okC := (List.finRange 2).all fun i => (List.finRange 4).any fun u => q i u
      -- D_{i,j,u}: no vertex u selected in both rows 0 and 1
      let okD := (List.finRange 4).all fun u => !(q 0 u && q 1 u)
      -- E_{i,u,v}: each row selects at most one vertex
      let okE := (List.finRange 2).all fun i =>
        (List.finRange 4).all fun u => (List.finRange 4).all fun v =>
          u == v || !(q i u && q i v)
      -- F_{i,j,u,v} = ¬q_{i,u} ∨ ¬q_{j,v} ∨ p_{u,v} (positive p_{u,v})
      let okF := (List.finRange 4).all fun u => (List.finRange 4).all fun v =>
        u == v || !(q 0 u && q 1 v) || pVal (edgePresent u v)
      okC && okD && okE && okF

/-- **Concrete `K_4` Refutation of the BCMS17 Section 4 Polarity Typo (`bcms17_k4_edge_polarity_typo_refutation`):**
Kernel-checked over all `2^8 = 256` matrix assignments on `K_4` (`edgePresent u v = (u != v)`)
and the edgeless graph `E_4` (`edgePresent u v = false`):
- Under the paper's `p_{u,v} = 0` convention (`pVal b = !b`), `A_4` evaluates to **`false`** on
  `K_4` (despite `K_4` containing a `2`-clique) and **`true`** on `E_4` (despite `E_4` having no
  edges).
- Under the corrected `p_{u,v} = 1` convention (`pVal b = b`, matching `ccQBFClausesA`), `A_4`
  evaluates to **`true`** on `K_4` and **`false`** on `E_4`. -/
theorem bcms17_k4_edge_polarity_typo_refutation :
    let k4 : Fin 4 → Fin 4 → Bool := fun u v => u != v
    let e4 : Fin 4 → Fin 4 → Bool := fun _ _ => false
    evalBCMS17A4 k4 (fun b => !b) = false ∧
    evalBCMS17A4 e4 (fun b => !b) = true ∧
    evalBCMS17A4 k4 id = true ∧
    evalBCMS17A4 e4 id = false := by
  decide

/-! ## Section 2: Exact Alignment of `cliqueCoCliqueSplitPCNF` with Live `cliqueCoCliquePCNF` -/

/-- Private quantifier prefix `∃ q ∀ r ∃ w` for `cliqueCoCliquePCNF n k`, matching
`(cliqueCoCliqueSplitQCP n k).privQuant` verbatim on variable indices `n * n + j`. -/
def ccPrivPrefix (n k : Nat) : Prefix :=
  (List.finRange (ccPrivCount n k)).map fun j =>
    ((cliqueCoCliqueSplitQCP n k).privQuant j, n * n + j.val)

private theorem prefixVars_ccPrivPrefix (n k : Nat) :
    prefixVars (ccPrivPrefix n k) = (List.finRange (ccPrivCount n k)).map (fun j => n * n + j.val) := by
  simp [prefixVars, ccPrivPrefix, List.map_map]

private theorem nodup_ccPrivPrefix (n k : Nat) : (prefixVars (ccPrivPrefix n k)).Nodup := by
  rw [prefixVars_ccPrivPrefix]
  refine (List.nodup_finRange _).map fun i j hij => Fin.ext (by omega)

private theorem ccPrivPrefix_ge (n k : Nat) :
    ∀ v ∈ prefixVars (ccPrivPrefix n k), n * n ≤ v := by
  intro v hv
  rw [prefixVars_ccPrivPrefix] at hv
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  omega

private theorem ccQBFClausesA_bounds_pub {n k : Nat} {c : PigeonholeTreeResolution.Clause (ccTotalQBFVars n k)}
    (hc : c ∈ ccQBFClausesA n k) {l : PigeonholeTreeResolution.Lit (ccTotalQBFVars n k)} (hl : l ∈ c) :
    l.var.val < n * n + k * n ∧ (l.var.val < n * n → l.sign = true) := by
  dsimp only [ccQBFClausesA] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      have hlt := (ccPairIdx i u).isLt
      exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega, fun _ => rfl⟩
    · simp only [List.mem_flatMap] at h2
      obtain ⟨i, _, j, _, hm⟩ := h2
      split at hm
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · have hlt := (ccPairIdx i u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (ccPairIdx j u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
      · cases hm
  · simp only [List.mem_flatMap] at h3
    obtain ⟨i, _, j, _, hm⟩ := h3
    split at hm
    · simp only [List.mem_flatMap] at hm
      obtain ⟨u, _, v, _, hmuv⟩ := hm
      split at hmuv
      · simp only [List.mem_singleton] at hmuv
        subst hmuv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · have hlt := (ccPairIdx i u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (ccPairIdx j v).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (edgeVar n u v).isLt
          exact ⟨by dsimp [ccQBFVarP, splitPVar]; omega, fun _ => rfl⟩
      · cases hmuv
    · cases hm

private theorem ccQBFClausesB_bounds_pub {n k : Nat} {c : PigeonholeTreeResolution.Clause (ccTotalQBFVars n k)}
    (hc : c ∈ ccQBFClausesB n k) {l : PigeonholeTreeResolution.Lit (ccTotalQBFVars n k)} (hl : l ∈ c) :
    l.var.val < n * n ∨ n * n + k * n ≤ l.var.val := by
  have hw_ok : ∀ wIdx : Fin (ccNumW n k), n * n + k * n ≤ (ccQBFVarW n k wIdx).val := fun _ => by
    dsimp [ccQBFVarW, splitPrivVar]; omega
  have hr_ok : ∀ (i : Fin k) (u : Fin n), n * n + k * n ≤ (ccQBFVarR n k i u).val := fun _ _ => by
    dsimp [ccQBFVarR, splitPrivVar]; omega
  dsimp only [ccQBFClausesB] at hc
  rcases List.mem_append.mp hc with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_flatMap] at h1
        obtain ⟨i, _, hm⟩ := h1
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inr (hw_ok _)
        · exact Or.inr (hr_ok i u)
      · simp only [List.mem_flatMap] at h2
        obtain ⟨i, _, j, _, u, _, hm⟩ := h2
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, List.mem_singleton] at hm
          subst hm; simp only [List.mem_singleton] at hl; subst hl
          exact Or.inr (hw_ok _)
        · simp only [hij, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl
          · exact Or.inr (hw_ok _)
          · exact Or.inr (hr_ok i u)
          · exact Or.inr (hw_ok _)
          · exact Or.inr (hr_ok j u)
    · simp only [List.mem_flatMap] at h3
      obtain ⟨i, _, j, _, u, _, v, _, hm⟩ := h3
      by_cases hij : i = j ∨ u = v
      · simp only [hij, ↓reduceIte, List.mem_singleton] at hm
        subst hm; simp only [List.mem_singleton] at hl; subst hl
        exact Or.inr (hw_ok _)
      · simp only [hij, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl
        · exact Or.inr (hw_ok _)
        · exact Or.inr (hr_ok i u)
        · exact Or.inr (hw_ok _)
        · exact Or.inr (hr_ok j v)
        · exact Or.inr (hw_ok _)
        · exact Or.inl (by dsimp [ccQBFVarP, splitPVar]; exact (edgeVar n u v).isLt)
  · simp only [List.mem_singleton] at h4; subst h4
    obtain ⟨wIdx, _, rfl⟩ := List.mem_map.mp hl
    exact Or.inr (hw_ok wIdx)

/-- **Live `CliqueCoClique` `SplitPCNF` (`cliqueCoCliqueSplitPCNF n k`):**
Split-QBF presentation of `BCMS16QBFCPMonotoneInterpolation.cliqueCoCliquePCNF n k` with
exact `.toPCNF = cliqueCoCliquePCNF n k` and positive-only `p`-occurrences in `A`. -/
def cliqueCoCliqueSplitPCNF (n k : Nat) : SplitPCNF where
  nP := n * n
  privPrefix := ccPrivPrefix n k
  isR := fun v => decide (n * n + k * n ≤ v)
  matrixA := (ccQBFClausesA n k).map clauseToQClause
  matrixB := (ccQBFClausesB n k).map clauseToQClause
  priv_nodup := nodup_ccPrivPrefix n k
  priv_ge := ccPrivPrefix_ge n k
  matrixA_vars := by
    intro qc hqc ql hql
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hql
    have hbd := (ccQBFClausesA_bounds_pub hc hl).1
    dsimp only [litToQLit]
    by_cases hlt : l.var.val < n * n
    · exact Or.inl hlt
    · refine Or.inr ⟨?_, decide_eq_false (by omega)⟩
      rw [prefixVars_ccPrivPrefix]
      have hpriv : l.var.val - n * n < ccPrivCount n k := by
        have := l.var.isLt; dsimp only [ccTotalQBFVars] at this; omega
      exact List.mem_map.mpr ⟨⟨l.var.val - n * n, hpriv⟩, List.mem_finRange _, by dsimp; omega⟩
  matrixB_vars := by
    intro qc hqc ql hql
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hql
    dsimp only [litToQLit]
    rcases ccQBFClausesB_bounds_pub hc hl with hlt | hge
    · exact Or.inl hlt
    · refine Or.inr ⟨?_, decide_eq_true hge⟩
      rw [prefixVars_ccPrivPrefix]
      have hpriv : l.var.val - n * n < ccPrivCount n k := by
        have := l.var.isLt; dsimp only [ccTotalQBFVars] at this; omega
      exact List.mem_map.mpr ⟨⟨l.var.val - n * n, hpriv⟩, List.mem_finRange _, by dsimp; omega⟩

/-- Exact propositional equality `(cliqueCoCliqueSplitPCNF n k).toPCNF = cliqueCoCliquePCNF n k`. -/
theorem cliqueCoCliqueSplitPCNF_toPCNF_eq (n k : Nat) :
    (cliqueCoCliqueSplitPCNF n k).toPCNF = cliqueCoCliquePCNF n k := by
  have hq : (cliqueCoCliqueSplitPCNF n k).toPCNF.qprefix = (cliqueCoCliquePCNF n k).qprefix := by
    dsimp only [cliqueCoCliqueSplitPCNF, SplitPCNF.toPCNF, cliqueCoCliquePCNF, indexedCNFToPCNF,
      pPrefix, ccPrivPrefix]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.length_append, List.length_map, List.length_range, List.length_finRange] at hi₁ hi₂
    by_cases hilt : i < n * n
    · rw [List.getElem_append_left (by simp [hilt])]
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      dsimp only [SplitQCPInstance.toQCP]
      simp [hilt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_range,
        Fin.val_cast, SplitQCPInstance.toQCP]
      split
      · omega
      · exact Prod.ext rfl (by omega)
  have hm : (cliqueCoCliqueSplitPCNF n k).toPCNF.matrix = (cliqueCoCliquePCNF n k).matrix := by
    dsimp only [cliqueCoCliqueSplitPCNF, SplitPCNF.toPCNF, cliqueCoCliquePCNF, indexedCNFToPCNF]
    rw [List.map_append]
  cases h1 : (cliqueCoCliqueSplitPCNF n k).toPCNF with
  | mk q1 m1 wp1 wm1 =>
    cases h2 : cliqueCoCliquePCNF n k with
    | mk q2 m2 wp2 wm2 =>
      rw [h1, h2] at hq hm
      dsimp only at hq hm
      subst hq hm; rfl

/-- Shared edge variables `p` occur strictly positively in the `A`-part of `cliqueCoCliqueSplitPCNF`. -/
theorem cliqueCoCliqueSplitPCNF_pPosInA (n k : Nat) :
    (cliqueCoCliqueSplitPCNF n k).pPosInA := by
  intro qc hqc ql hql hlt
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hql
  dsimp only [litToQLit] at hlt ⊢
  exact (ccQBFClausesA_bounds_pub hc hl).2 hlt

/-- Exact bridge between `evalPrefixAux` over an indexed suffix `(List.finRange m).map (quantP j, nP + j)`
and `QCPInstance.eval` whenever unused variables can differ in quantifier kind and matrices agree. -/
private theorem evalPrefixAux_finRange_eq_qcpEval {nP m : Nat}
    (quantP : Fin m → Quant) (F : QCPInstance m)
    (mat : List QClause) (p : Assignment nP)
    (hmat_vars : ∀ c ∈ mat, ∀ l ∈ c, l.var < nP ∨
      ∃ h : l.var - nP < m, nP ≤ l.var ∧ quantP ⟨l.var - nP, h⟩ = F.quant ⟨l.var - nP, h⟩)
    (hmat_eq : ∀ y : Assignment m,
      evalMatrix mat (extendPAssign nP p (fun v =>
        if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false)) =
      evalCPLineqList F.ineqs y) :
    evalPrefixAux ((List.finRange m).map fun j => (quantP j, nP + j.val)) mat
      (extendPAssign nP p (fun _ => false)) = F.eval := by
  suffices hgen : ∀ (d : Nat) (t : Nat) (ht : t + d = m) (y : Assignment m),
      evalPrefixAux (((List.finRange m).drop t).map fun j => (quantP j, nP + j.val)) mat
        (extendPAssign nP p (fun v =>
          if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false)) =
      F.evalAux t y by
    have h0 := hgen m 0 (Nat.zero_add m) (fun _ => false)
    have hbg : (extendPAssign nP p fun v =>
        if h : nP ≤ v ∧ v - nP < m then (fun _ : Fin m => false) ⟨v - nP, h.2⟩ else false) =
        extendPAssign nP p (fun _ => false) := by
      funext v; dsimp only [extendPAssign]
      split
      · rfl
      · split <;> rfl
    simpa [hbg, QCPInstance.eval] using h0
  intro d
  induction d with
  | zero =>
      intro t ht y
      have hge : m ≤ t := by omega
      have hdrop : (List.finRange m).drop t = [] :=
        List.drop_eq_nil_of_le (by simp [hge])
      rw [hdrop, List.map_nil, evalPrefixAux, QCPInstance.evalAux]
      have hnot : ¬(t < m) := by omega
      simp only [hnot, ↓reduceDIte]
      exact hmat_eq y
  | succ r ih =>
      intro t ht y
      have hlt : t < m := by omega
      let vt : Fin m := ⟨t, hlt⟩
      have hdrop : (List.finRange m).drop t = vt :: (List.finRange m).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]
        simp [vt]
      rw [hdrop, List.map_cons]
      have hupd : ∀ b : Bool,
          QBFProofComplexityCore.updateAssign (extendPAssign nP p fun v =>
            if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false) (nP + t) b =
          extendPAssign nP p (fun v =>
            if h : nP ≤ v ∧ v - nP < m then
              (BCMS16QBFExtendedCPForallRed.updateAssign y vt b) ⟨v - nP, h.2⟩
            else false) := by
        intro b; funext v
        by_cases hv : v = nP + t
        · subst hv
          have hok : nP ≤ nP + t ∧ nP + t - nP < m :=
            ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hlt⟩
          rw [QBFProofComplexityCore.updateAssign_self]
          dsimp only [extendPAssign]
          split
          · omega
          · have hfin' : (⟨nP + t - nP, hok.2⟩ : Fin m) = vt :=
              Fin.ext (by dsimp [vt]; exact Nat.add_sub_cancel_left nP t)
            rw [hfin']
            simp only [BCMS16QBFExtendedCPForallRed.updateAssign, ↓reduceIte]
        · rw [QBFProofComplexityCore.updateAssign_ne _ hv]
          dsimp only [extendPAssign]
          by_cases hvlt : v < nP
          · simp only [hvlt, ↓reduceDIte]
          · simp only [hvlt, ↓reduceDIte]
            split
            · rename_i hok
              have hne : (⟨v - nP, hok.2⟩ : Fin m) ≠ vt := fun h =>
                hv (by have := congrArg Fin.val h; dsimp [vt] at this; omega)
              simp only [BCMS16QBFExtendedCPForallRed.updateAssign, hne, ↓reduceIte]
            · rfl
      have hrec : ∀ b : Bool,
          evalPrefixAux (((List.finRange m).drop (t + 1)).map fun j => (quantP j, nP + j.val)) mat
            (QBFProofComplexityCore.updateAssign (extendPAssign nP p fun v =>
              if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false) (nP + vt.val) b) =
          F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt b) := fun b => by
        dsimp only [vt]; rw [hupd b]; exact ih (t + 1) (by omega) _
      conv_rhs => rw [QCPInstance.evalAux]
      simp only [hlt, ↓reduceDIte]
      change evalPrefixAux ((quantP vt, nP + vt.val) :: _) mat _ =
        match F.quant vt with
        | .exist => F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt false) ||
            F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt true)
        | .univ => F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt false) &&
            F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt true)
      by_cases hqeq : quantP vt = F.quant vt
      · cases hq : quantP vt <;> rw [hq] at hqeq <;> simp only [evalPrefixAux, ← hqeq, hrec]
      · have hunused : ∀ c ∈ mat, ∀ l ∈ c, l.var ≠ nP + vt.val := fun c hc l hl heq => by
          rcases hmat_vars c hc l hl with hlt' | ⟨hsub, _, hq_same⟩
          · omega
          · have hfin : (⟨l.var - nP, hsub⟩ : Fin m) = vt := Fin.ext (by dsimp [vt] at heq ⊢; omega)
            rw [hfin] at hq_same; exact hqeq hq_same
        have hcongr_b :
            evalPrefixAux (((List.finRange m).drop (t + 1)).map fun j => (quantP j, nP + j.val)) mat
              (QBFProofComplexityCore.updateAssign (extendPAssign nP p fun v =>
                if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false) (nP + vt.val) false) =
            evalPrefixAux (((List.finRange m).drop (t + 1)).map fun j => (quantP j, nP + j.val)) mat
              (QBFProofComplexityCore.updateAssign (extendPAssign nP p fun v =>
                if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false) (nP + vt.val) true) :=
          evalPrefixAux_congr _ mat fun c hc l hl _ => by
            rw [QBFProofComplexityCore.updateAssign_ne _ (hunused c hc l hl) false,
                QBFProofComplexityCore.updateAssign_ne _ (hunused c hc l hl) true]
        have hF_eq : F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt false) =
            F.evalAux (t + 1) (BCMS16QBFExtendedCPForallRed.updateAssign y vt true) := by
          rw [← hrec false, ← hrec true]; exact hcongr_b
        cases hq1 : quantP vt <;> cases hq2 : F.quant vt
        · simp only [evalPrefixAux, hrec]
        · simp only [evalPrefixAux, hrec, hF_eq, Bool.or_self, Bool.and_self]
        · simp only [evalPrefixAux, hrec, hF_eq, Bool.or_self, Bool.and_self]
        · simp only [evalPrefixAux, hrec]

/-- Exact clause-evaluation bridge between `evalMatrix (clauses.map clauseToQClause)` and `CNF.eval`. -/
private theorem evalMatrix_map_clauseToQClause {nP m : Nat} (clauses : PigeonholeTreeResolution.CNF (nP + m))
    (p : Assignment nP) (y : Assignment m) :
    evalMatrix (clauses.map clauseToQClause)
      (extendPAssign nP p (fun v => if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false)) =
    clauses.eval (joinPPriv p y) := by
  induction clauses with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, evalMatrix, List.all_cons, PigeonholeTreeResolution.CNF.eval] at ih ⊢
      have hc_eq : QClause.eval (clauseToQClause c)
          (extendPAssign nP p (fun v => if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false)) =
          c.eval (joinPPriv p y) := by
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            simp only [clauseToQClause, List.map_cons, QClause.eval, List.any_cons, QLit.eval,
              litToQLit, PigeonholeTreeResolution.Clause.eval_cons,
              PigeonholeTreeResolution.Lit.eval] at ihc ⊢
            have hvar : extendPAssign nP p
                (fun v => if h : nP ≤ v ∧ v - nP < m then y ⟨v - nP, h.2⟩ else false) l.var.val =
                joinPPriv p y l.var := by
              dsimp only [extendPAssign, joinPPriv]
              split
              · rfl
              · split
                · rfl
                · exfalso; have := l.var.isLt; omega
            rw [hvar, ihc]
      rw [hc_eq, ih]

/-- Left sub-QBF of `cliqueCoCliqueSplitPCNF n k` is true on `p` iff `hasClique n k p`. -/
theorem evalPCNF_cliqueCoClique_left_iff (n k : Nat) (p : Assignment (n * n)) :
    evalPCNF ((cliqueCoCliqueSplitPCNF n k).leftPCNF p) = true ↔ hasClique n k p := by
  have hin := (cliqueCoCliqueSplitQCP_in_class n k).2 p
  rw [← hin.1]
  have heq : evalPCNF ((cliqueCoCliqueSplitPCNF n k).leftPCNF p) =
      ((cliqueCoCliqueSplitQCP n k).leftQCP p).eval := by
    dsimp only [evalPCNF, SplitPCNF.leftPCNF, cliqueCoCliqueSplitPCNF]
    rw [evalPrefixAux_restrictClauseP p (ccPrivPrefix n k) (ccPrivPrefix_ge n k)]
    refine evalPrefixAux_finRange_eq_qcpEval
      (cliqueCoCliqueSplitQCP n k).privQuant ((cliqueCoCliqueSplitQCP n k).leftQCP p)
      ((ccQBFClausesA n k).map clauseToQClause) p ?_ ?_
    · intro qc hqc ql hql
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hql
      have hbd := (ccQBFClausesA_bounds_pub hc hl).1
      dsimp only [litToQLit]
      by_cases hlt : l.var.val < n * n
      · exact Or.inl hlt
      · have hsub : l.var.val - n * n < ccPrivCount n k := by
          have := l.var.isLt; dsimp only [ccTotalQBFVars] at this; omega
        refine Or.inr ⟨hsub, by omega, ?_⟩
        dsimp only [SplitQCPInstance.leftQCP, cliqueCoCliqueSplitQCP]
        have hnr : ¬(k * n ≤ l.var.val - n * n) := by omega
        simp [hnr]
    · intro y
      rw [evalMatrix_map_clauseToQClause]
      have hiff : evalCPLineqList ((cliqueCoCliqueSplitQCP n k).leftQCP p).ineqs y = true ↔
          (ccQBFClausesA n k).eval (joinPPriv p y) = true := by
        rw [evalCPLineqList_leftQCP_iff, PigeonholeTreeResolution.CNF.eval_eq_true_iff]
        constructor
        · intro hall c hc
          have hl : clauseToCPLineq c ∈ (cliqueCoCliqueSplitQCP n k).ineqsA :=
            List.mem_map_of_mem hc
          have hineq := hall _ hl
          have hR0 : lhsR (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) y = 0 :=
            intSum_eq_zero fun j _ => by
              cases hside : (cliqueCoCliqueSplitQCP n k).isRight j with
              | false => simp
              | true => rw [(cliqueCoCliqueSplitQCP n k).wf_A _ hl j hside]; simp
          have hev : (clauseToCPLineq c).eval (joinPPriv p y) = true := by
            rw [CPLineq.eval_eq_true_iff,
              lhs_joinPPriv_eq (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) p y, hR0]
            omega
          rwa [clauseToCPLineq_eval_eq] at hev
        · intro hall l hl
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
          have hev : (clauseToCPLineq c).eval (joinPPriv p y) = true := by
            rw [clauseToCPLineq_eval_eq]; exact hall c hc
          rw [CPLineq.eval_eq_true_iff,
            lhs_joinPPriv_eq (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) p y] at hev
          have hR0 : lhsR (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) y = 0 :=
            intSum_eq_zero fun j _ => by
              cases hside : (cliqueCoCliqueSplitQCP n k).isRight j with
              | false => simp
              | true =>
                  rw [(cliqueCoCliqueSplitQCP n k).wf_A _ (List.mem_map_of_mem hc) j hside]; simp
          omega
      cases h1 : (ccQBFClausesA n k).eval (joinPPriv p y) <;>
        cases h2 : evalCPLineqList ((cliqueCoCliqueSplitQCP n k).leftQCP p).ineqs y
      · rfl
      · exact absurd (hiff.mp h2) (by rw [h1]; decide)
      · exact absurd (hiff.mpr h1) (by rw [h2]; decide)
      · rfl
  rw [heq]

/-- Right sub-QBF of `cliqueCoCliqueSplitPCNF n k` is true on `p` iff `¬hasClique n k p`. -/
theorem evalPCNF_cliqueCoClique_right_iff (n k : Nat) (p : Assignment (n * n)) :
    evalPCNF ((cliqueCoCliqueSplitPCNF n k).rightPCNF p) = true ↔ ¬hasClique n k p := by
  have hin := (cliqueCoCliqueSplitQCP_in_class n k).2 p
  rw [← hin.2]
  have heq : evalPCNF ((cliqueCoCliqueSplitPCNF n k).rightPCNF p) =
      ((cliqueCoCliqueSplitQCP n k).rightQCP p).eval := by
    dsimp only [evalPCNF, SplitPCNF.rightPCNF, cliqueCoCliqueSplitPCNF]
    rw [evalPrefixAux_restrictClauseP p (ccPrivPrefix n k) (ccPrivPrefix_ge n k)]
    refine evalPrefixAux_finRange_eq_qcpEval
      (cliqueCoCliqueSplitQCP n k).privQuant ((cliqueCoCliqueSplitQCP n k).rightQCP p)
      ((ccQBFClausesB n k).map clauseToQClause) p ?_ ?_
    · intro qc hqc ql hql
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hql
      dsimp only [litToQLit]
      rcases ccQBFClausesB_bounds_pub hc hl with hlt | hge
      · exact Or.inl hlt
      · have hsub : l.var.val - n * n < ccPrivCount n k := by
          have := l.var.isLt; dsimp only [ccTotalQBFVars] at this; omega
        refine Or.inr ⟨hsub, by omega, ?_⟩
        dsimp only [SplitQCPInstance.rightQCP, cliqueCoCliqueSplitQCP]
        have hr : k * n ≤ l.var.val - n * n := by omega
        simp [hr]
    · intro y
      rw [evalMatrix_map_clauseToQClause]
      have hiff : evalCPLineqList ((cliqueCoCliqueSplitQCP n k).rightQCP p).ineqs y = true ↔
          (ccQBFClausesB n k).eval (joinPPriv p y) = true := by
        rw [evalCPLineqList_rightQCP_iff, PigeonholeTreeResolution.CNF.eval_eq_true_iff]
        constructor
        · intro hall c hc
          have hl : clauseToCPLineq c ∈ (cliqueCoCliqueSplitQCP n k).ineqsB :=
            List.mem_map_of_mem hc
          have hineq := hall _ hl
          have hQ0 : lhsQ (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) y = 0 :=
            intSum_eq_zero fun j _ => by
              cases hside : (cliqueCoCliqueSplitQCP n k).isRight j with
              | true => simp
              | false => rw [(cliqueCoCliqueSplitQCP n k).wf_B _ hl j hside]; simp
          have hev : (clauseToCPLineq c).eval (joinPPriv p y) = true := by
            rw [CPLineq.eval_eq_true_iff,
              lhs_joinPPriv_eq (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) p y, hQ0]
            omega
          rwa [clauseToCPLineq_eval_eq] at hev
        · intro hall l hl
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
          have hev : (clauseToCPLineq c).eval (joinPPriv p y) = true := by
            rw [clauseToCPLineq_eval_eq]; exact hall c hc
          rw [CPLineq.eval_eq_true_iff,
            lhs_joinPPriv_eq (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) p y] at hev
          have hQ0 : lhsQ (cliqueCoCliqueSplitQCP n k) (clauseToCPLineq c) y = 0 :=
            intSum_eq_zero fun j _ => by
              cases hside : (cliqueCoCliqueSplitQCP n k).isRight j with
              | true => simp
              | false =>
                  rw [(cliqueCoCliqueSplitQCP n k).wf_B _ (List.mem_map_of_mem hc) j hside]; simp
          omega
      cases h1 : (ccQBFClausesB n k).eval (joinPPriv p y) <;>
        cases h2 : evalCPLineqList ((cliqueCoCliqueSplitQCP n k).rightQCP p).ineqs y
      · rfl
      · exact absurd (hiff.mp h2) (by rw [h1]; decide)
      · exact absurd (hiff.mpr h1) (by rw [h2]; decide)
      · rfl
  rw [heq]

/-- Every monotone QBF interpolant of `cliqueCoCliqueSplitPCNF n k` computes `hasClique n k`
exactly (`ComputesClique n k C`). -/
theorem computesClique_of_monoInterpolant {n k : Nat} {C : MonotoneCircuit (n * n)}
    (hI : IsQBFMonoInterpolantCircuit (cliqueCoCliqueSplitPCNF n k) C) :
    ComputesClique n k C := by
  intro p
  obtain ⟨h0, h1⟩ := hI.2 p
  constructor
  · intro hC
    by_contra hnc
    have hR := (evalPCNF_cliqueCoClique_right_iff n k p).mpr hnc
    rw [h1 hC] at hR; cases hR
  · intro hc
    cases hC : C.eval p
    · exfalso
      have hL := (evalPCNF_cliqueCoClique_left_iff n k p).mpr hc
      rw [h0 hC] at hL; cases hL
    · rfl

/-- Any monotone interpolant of `cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)` requires size `≥ 2 ^ t`
for `t ≥ 2` and `n ≥ 256 * t ^ 8` (via `razborov_alon_boppana_exp_bound`). -/
theorem cliqueCoClique_monoInterpolant_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {C : MonotoneCircuit (n * n)}
    (hI : IsQBFMonoInterpolantCircuit (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)) C) :
    2 ^ t ≤ C.size :=
  razborov_alon_boppana_exp_bound ht hn
    (separatesCliqueColoring_of_computesClique (by omega) (computesClique_of_monoInterpolant hI))

/-! ## Section 3: BCMS17 Theorem 4.2, Section 5 Corollary, & `Frege+∀red` Separation -/

/-- **BCMS17 Theorem 4.2 for `LQU+-Res` (`lquPlus_cliqueCoClique_exp_lb`):**
Every `LQU+-Res` refutation of the live genuine QBF `cliqueCoCliquePCNF n (t ^ 2 + 1)` requires
size `2 ^ t ≤ 2 * π.size` for all `t ≥ 2` and `n ≥ 256 * t ^ 8`. -/
theorem lquPlus_cliqueCoClique_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : LQUPlusProof (cliqueCoCliquePCNF n (t ^ 2 + 1))) :
    2 ^ t ≤ 2 * π.size := by
  have heq := (cliqueCoCliqueSplitPCNF_toPCNF_eq n (t ^ 2 + 1)).symm
  let π' : LQUPlusProof (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)).toPCNF := heq ▸ π
  have hcast : ∀ {Φ₁ Φ₂ : PCNF} (h : Φ₁ = Φ₂) (p : LQUPlusProof Φ₁), (h ▸ p).size = p.size := by
    intro Φ₁ Φ₂ h p; cases h; rfl
  have hsz_eq : π'.size = π.size := hcast heq π
  have hI := lquPlus_monotone_feasible_interpolation
    (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)) (cliqueCoCliqueSplitPCNF_pPosInA n (t ^ 2 + 1)) π'
  have hlb := cliqueCoClique_monoInterpolant_exp_lb ht hn hI.1
  have hsz := hI.2
  rw [hsz_eq] at hsz
  exact Nat.le_trans hlb hsz

/-- **BCMS17 Theorem 4.2 for `IR(M)-calc` (`irmCalc_cliqueCoClique_exp_lb`):**
Every `IR(M)-calc` refutation of the live genuine QBF `cliqueCoCliquePCNF n (t ^ 2 + 1)` requires
size `2 ^ t ≤ 2 * π.size` for all `t ≥ 2` and `n ≥ 256 * t ^ 8`. -/
theorem irmCalc_cliqueCoClique_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : IRMCalcProof (cliqueCoCliquePCNF n (t ^ 2 + 1))) :
    2 ^ t ≤ 2 * π.size := by
  have heq := (cliqueCoCliqueSplitPCNF_toPCNF_eq n (t ^ 2 + 1)).symm
  let π' : IRMCalcProof (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)).toPCNF := heq ▸ π
  have hcast : ∀ {Φ₁ Φ₂ : PCNF} (h : Φ₁ = Φ₂) (p : IRMCalcProof Φ₁), (h ▸ p).size = p.size := by
    intro Φ₁ Φ₂ h p; cases h; rfl
  have hsz_eq : π'.size = π.size := hcast heq π
  have hI := irmCalc_monotone_feasible_interpolation
    (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)) (cliqueCoCliqueSplitPCNF_pPosInA n (t ^ 2 + 1)) π'
  have hlb := cliqueCoClique_monoInterpolant_exp_lb ht hn hI.1
  have hsz := hI.2
  rw [hsz_eq] at hsz
  exact Nat.le_trans hlb hsz

/-- Fresh selector variable index `bVar = ccTotalQBFVars n k` for `Φ_{n, k}^b`. -/
def ccSelectorPCNF (n k : Nat) : PCNF :=
  (cliqueCoCliqueSplitPCNF n k).toSelectorPCNF (ccTotalQBFVars n k)
    (by dsimp [cliqueCoCliqueSplitPCNF, ccTotalQBFVars]; omega)
    (by
      intro hm
      dsimp only [cliqueCoCliqueSplitPCNF] at hm
      rw [prefixVars_ccPrivPrefix] at hm
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
      have := j.isLt; dsimp only [ccTotalQBFVars] at hj; omega)

/-- **BCMS17 Section 5 Corollary (`selector_cliqueCoClique_exp_lb`):**
The selector-variable reformulation `Φ_{n, t^2+1}^b = ccSelectorPCNF n (t ^ 2 + 1)` requires
exponential refutation size `2 ^ t ≤ 2 * π.size` in both `LQU+-Res` and `IR(M)-calc`
(and hence in all seven QBF resolution calculi). -/
theorem selector_cliqueCoClique_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n) :
    (∀ π : LQUPlusProof (ccSelectorPCNF n (t ^ 2 + 1)), 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : IRMCalcProof (ccSelectorPCNF n (t ^ 2 + 1)), 2 ^ t ≤ 2 * π.size) := by
  constructor
  · intro π
    have hI := lquPlus_selector_monotone_feasible_interpolation
      (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)) (cliqueCoCliqueSplitPCNF_pPosInA n (t ^ 2 + 1))
      (ccTotalQBFVars n (t ^ 2 + 1)) _ _ π
    exact Nat.le_trans (cliqueCoClique_monoInterpolant_exp_lb ht hn hI.1) hI.2
  · intro π
    have hI := irmCalc_selector_monotone_feasible_interpolation
      (cliqueCoCliqueSplitPCNF n (t ^ 2 + 1)) (cliqueCoCliqueSplitPCNF_pPosInA n (t ^ 2 + 1))
      (ccTotalQBFVars n (t ^ 2 + 1)) _ _ π
    exact Nat.le_trans (cliqueCoClique_monoInterpolant_exp_lb ht hn hI.1) hI.2

/-- **Complete BCMS17 Theorem 4.2 + `Frege+∀red` Separation Across All 7 QBF Resolution Calculi
(`qbf_seven_systems_cliqueCoClique_exp_lb_and_qfrege_sep`):**
For every `t ≥ 2`, `n ≥ 256 * t ^ 8`, and `k = t ^ 2 + 1`, the live genuine QBF
`cliqueCoCliquePCNF n k` simultaneously:
1. Requires exponential refutation size `2^{Ω(n^{1/8})}` in all seven QBF resolution calculi
   (`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`, `IR(M)-calc`).
2. Requires exponential refutation size in its selector reformulation `Φ_{n, k}^b` (`ccSelectorPCNF`).
3. Admits a polynomial-size `O((n + k + 2)^16)` refutation in `Frege+∀red` (`QFregeProof`). -/
theorem qbf_seven_systems_cliqueCoClique_exp_lb_and_qfrege_sep {t n : Nat}
    (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n) :
    let k := t ^ 2 + 1
    let Φ := cliqueCoCliquePCNF n k
    (∀ π : QResProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : QUResProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : LDQResProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : LQUPlusProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : ForallExpResProof Φ, 2 ^ t ≤ 4 * π.size + 2) ∧
    (∀ π : IRCalcProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : IRMCalcProof Φ, 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : LQUPlusProof (ccSelectorPCNF n k), 2 ^ t ≤ 2 * π.size) ∧
    (∀ π : IRMCalcProof (ccSelectorPCNF n k), 2 ^ t ≤ 2 * π.size) ∧
    (∃ π : QFregeProof Φ,
      π.proofSize ≤ 1000 * forwardSchemaConst * (25000 * ccSchemaConst * (n + k + 2) ^ 8) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (selector_cliqueCoClique_exp_lb ht hn).1,
    (selector_cliqueCoClique_exp_lb ht hn).2, qfrege_cliqueCoClique_poly_refutation n (t ^ 2 + 1)⟩
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_qRes π
    have h := lquPlus_cliqueCoClique_exp_lb ht hn π'; omega
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_quRes π
    have h := lquPlus_cliqueCoClique_exp_lb ht hn π'; omega
  · intro π; obtain ⟨π', hsz⟩ := lquPlus_p_simulates_ldQRes π
    have h := lquPlus_cliqueCoClique_exp_lb ht hn π'; omega
  · exact lquPlus_cliqueCoClique_exp_lb ht hn
  · intro π
    obtain ⟨p1, hsz1⟩ := irCalc_p_simulates_forallExpRes π
    obtain ⟨p2, hsz2⟩ := irmCalc_p_simulates_irCalc p1
    have h := irmCalc_cliqueCoClique_exp_lb ht hn p2; omega
  · intro π
    obtain ⟨π', hsz⟩ := irmCalc_p_simulates_irCalc π
    have h := irmCalc_cliqueCoClique_exp_lb ht hn π'; omega
  · exact irmCalc_cliqueCoClique_exp_lb ht hn

end PNP.BCMS17CliqueCoCliqueAndStrategyInterp
