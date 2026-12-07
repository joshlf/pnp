/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AO96GapLAndDeterminantEquivCore
import PNP.AO96PLBooleanClosureAndHierarchyCore
import PNP.AO96HierarchySharpnessAndWitnessTheorem
import PNP.Cook85NC1ReducibilityCore
import PNP.Cook85DETInNC2AndTaxonomyTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Computability.DFA
import Mathlib.Tactic.Linarith

/-!
# Allender–Ogihara (1996) Unified Atlas: `GapL`, `PL`, `det`, and Cross-Repository Bridges

Unifies the four-module mechanization of Eric Allender & Mitsunori Ogihara, *Relationships among
`PL`, `#L`, and the Determinant*, *RAIRO - Theoretical Informatics and Applications* 30(1):1–21
(1996, `doi:10.1051/ita/1996300100011`; conference version: *9th IEEE Structure in Complexity
Theory Conference (SCT '94)*, pp. 267–278, `doi:10.1109/sct.1994.315797`) with five live
complexity-theory modules in the public repository:

1. **Cook (1985) `DET ⊆ NC²` & Parallel Taxonomy Bridge (`Section 1`):**
   Connects `det_in_gapL` (using exact two's-complement bit-encoding equivalence
   `decodeSignedBits = bitsToInt`) with `Cook85DETInNC2AndTaxonomy.intDetProblem_inNC2`,
   `cook85_det_in_nc2`, `stconnProblem_inNC2`, and `cook85_parallel_taxonomy_chain`.

2. **Samuelson–Berkowitz Division-Free `O(log² n)` Determinant Bridge (`Section 2`):**
   Pairs the sequential logspace counting characterization `(clowDAG M).pathSum = M.det`
   (`det ∈ GapL`) with Berkowitz's Toeplitz characteristic-polynomial factorization
   (`berkowitz_charpoly_eq_prod_toeplitz`, `berkowitzDetCirc_computes_det`,
   `det_in_log2_depth_vp`, and `detF2_in_NC2`).

3. **Finite-Automaton Compilation into `#L` / `NL` / `C=L` / `PL` / `NC²` (`Section 3`):**
   Compiles any finite `DFA Bool Q` into a deterministic `0`/`1`-valued layered
   `CountingDAGTemplate` (`dfaCountingTemplate`), proving exact path-sum correspondence with
   `DFA.accepts` and specializing directly to `FiniteAutomata.wordDFA` and `FiniteAutomata.compile`.

4. **Chandra–Kozen–Stockmeyer Alternation Bridge (`Section 4`):**
   Connects the `AO96` logspace counting chain `NL ⊆ C=L ∪ co-C=L ⊆ PL ⊆ NC²` with
   `CKSAPTimeEqPSPACETheorem.alogspace_p_simulations` and `aptime_pspace_simulations`.

5. **Complexity-Barrier Context & Unified Capstone Atlas (`Section 5`):**
   Integrates `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and assembles
   `ao96_gapL_PL_det_unified_atlas`.
-/

namespace PNP.GapLPLDetAllenderOgihara96Atlas

open scoped BigOperators
open Matrix
open PNP.AO96GapLAndDeterminantEquiv
open PNP.AO96PLBooleanClosureAndHierarchy
open PNP.AO96HierarchySharpnessAndWitness
open PNP.Cook85NC1Reducibility
open PNP.Cook85DETInNC2AndTaxonomy
open PNP.BerkowitzNC2Determinant
open PNP.FiniteAutomata
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to Cook (1985) `DET ⊆ NC²` & Parallel Taxonomy -/

/-- Exact square `n × n` `n`-bit determinant lies in `GapL` on input length `n * n * n`, matching
the bit-encoding convention (`decodeSignedBits = bitsToInt`) of `Cook85NC1Reducibility`. -/
theorem squareDet_in_gapL :
    InGapL (fun n => n * n * n)
      (fun n x => (detMatrixFromBits n n (le_refl (n * n * n)) x).det) := by
  have hdim : PolyBound (fun n => n * n * n) (fun n => n) := by
    refine ⟨1, 1, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : n ≤ n * n := Nat.le_mul_self n
      have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hpos
      simp only [one_mul, pow_one]
      omega
  exact det_in_gapL hdim hdim (fun n => le_refl (n * n * n))

/-- **Bridge 1 (`ao96_cook85_det_and_taxonomy_bridge`):**
Unites the Allender–Ogihara `GapL = {det}` & `PL ⊆ NC²` chain with Cook's (1985) `INT_DET ∈ NC²`
and parallel taxonomy chain `NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly`. -/
theorem ao96_cook85_det_and_taxonomy_bridge :
    (∀ {W : ℕ} (bs : Fin W → Bool), decodeSignedBits bs = bitsToInt bs) ∧
    InGapL (fun n => n * n * n)
      (fun n x => (detMatrixFromBits n n (le_refl (n * n * n)) x).det) ∧
    InNC2 PNP.Cook85DETEquivalenceWeb.intDetProblem ∧
    InNC2 PNP.Cook85DETEquivalenceWeb.stconnProblem ∧
    (∀ f, PNP.Cook85DETEquivalenceWeb.InDET f → InNC2 f) ∧
    (∀ f, InNC2 f → InNC f) ∧
    (∀ f, InNC f → InPPoly f) :=
  ⟨fun bs => decodeSignedBits_eq_bitsToInt bs,
   squareDet_in_gapL,
   intDetProblem_inNC2,
   stconnProblem_inNC2,
   fun _ hf => cook85_det_in_nc2 hf,
   fun _ hf => cook85_parallel_taxonomy_chain.2.2.2.2.1 _ hf,
   fun _ hf => cook85_parallel_taxonomy_chain.2.2.2.2.2.1 _ hf⟩

/-! ## Section 2: Bridge to Samuelson–Berkowitz `O(log² n)`-Depth Determinant Circuits -/

/-- **Bridge 2 (`ao96_berkowitz_determinant_duality_bridge`):**
Pairs the Mahajan–Vinay clow-DAG determinant identity `(clowDAG M).pathSum = M.det` (`det ∈ GapL`)
with Samuelson–Berkowitz division-free Toeplitz factorization (`DET ∈ VNC² ⊆ VP` over every
commutative ring and Boolean `DET_{𝔽₂} ∈ NC²`). -/
theorem ao96_berkowitz_determinant_duality_bridge :
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (clowDAG M).pathSum = M.det) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
      charpolyCoeffsVec M = berkowitzChainProd M) ∧
    (∀ (R : Type) [CommRing R],
      InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool :=
  ⟨fun M => clowDAG_pathSum_eq_det M,
   fun M => (berkowitz_charpoly_eq_prod_toeplitz M).1,
   fun R _ => det_in_log2_depth_vp R,
   detF2_in_NC2⟩

/-! ## Section 3: Finite-Automaton Compilation into `#L`, `NL`, `C=L`, `PL`, and `NC²` -/

/-- Strictly forward layered `CountingDAGTemplate` compiling a finite `DFA Bool Q` (indexed via
an equivalence `e : Q ≃ Fin K`) on `n`-bit inputs using `(n + 1) * K + 2` vertices:
source `0`, layer-state vertices `1 + t * K + e q` (`0 ≤ t ≤ n`), and sink `1 + (n + 1) * K`. -/
def dfaCountingTemplate {Q : Type} {K : ℕ} (hK : 1 ≤ K) (e : Q ≃ Fin K)
    (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] [DecidableEq Q] (n : ℕ) :
    CountingDAGTemplate n where
  numVerts := (n + 1) * K + 2
  hPos := by omega
  edge := fun u v =>
    if u.val = 0 then
      if v.val = 1 + (e M.start).val then .constTrue else .constFalse
    else if hu : 1 ≤ u.val ∧ u.val ≤ (n + 1) * K then
      let su := u.val - 1
      let tu := su / K
      let qu := e.symm ⟨su % K, Nat.mod_lt su (by omega)⟩
      if hv : 1 ≤ v.val ∧ v.val ≤ (n + 1) * K then
        let sv := v.val - 1
        let tv := sv / K
        let qv := e.symm ⟨sv % K, Nat.mod_lt sv (by omega)⟩
        if ht : tu < n ∧ tv = tu + 1 then
          if M.step qu true = qv ∧ M.step qu false = qv then .constTrue
          else if M.step qu true = qv then .posBit ⟨tu, ht.1⟩
          else if M.step qu false = qv then .negBit ⟨tu, ht.1⟩
          else .constFalse
        else .constFalse
      else if v.val = (n + 1) * K + 1 then
        if tu = n ∧ qu ∈ M.accept then .constTrue else .constFalse
      else .constFalse
    else .constFalse
  hForward := fun u v hne => by
    dsimp only at hne
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte] at hne
      split_ifs at hne with hv1
      · omega
      · exact absurd rfl hne
    · simp only [hu0, ↓reduceIte] at hne
      by_cases hu : 1 ≤ u.val ∧ u.val ≤ (n + 1) * K
      · simp only [hu, and_self, ↓reduceDIte] at hne
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ (n + 1) * K
        · simp only [hv, and_self, ↓reduceDIte] at hne
          by_cases ht : (u.val - 1) / K < n ∧ (v.val - 1) / K = (u.val - 1) / K + 1
          · have hdu := Nat.div_add_mod (u.val - 1) K
            have hmu := Nat.mod_lt (u.val - 1) (by omega : 0 < K)
            have hdv := Nat.div_add_mod (v.val - 1) K
            rw [ht.2] at hdv
            have hexp : K * ((u.val - 1) / K + 1) = K * ((u.val - 1) / K) + K := by ring
            omega
          · simp only [ht, ↓reduceDIte] at hne; exact absurd rfl hne
        · simp only [hv, ↓reduceDIte] at hne
          by_cases hvsnk : v.val = (n + 1) * K + 1
          · omega
          · simp only [hvsnk, ↓reduceIte] at hne; exact absurd rfl hne
      · simp only [hu, ↓reduceDIte] at hne; exact absurd rfl hne

/-- Prefix bit-list of length `t ≤ n` extracted from `x : Fin n → Bool`. -/
def bitPrefix {n : ℕ} (x : Fin n → Bool) (t : ℕ) (ht : t ≤ n) : List Bool :=
  List.ofFn (fun i : Fin t => x ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)

/-- Appending one more bit to `bitPrefix x t` yields `bitPrefix x (t + 1)`. -/
theorem bitPrefix_succ {n : ℕ} (x : Fin n → Bool) {t : ℕ} (ht : t + 1 ≤ n) :
    bitPrefix x (t + 1) ht = bitPrefix x t (by omega) ++ [x ⟨t, ht⟩] := by
  unfold bitPrefix
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Decidability of membership in `M.accepts` induced by `[DecidablePred (· ∈ M.accept)]`. -/
instance dfaAcceptsDecidable {Q : Type} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    ∀ w : List Bool, Decidable (w ∈ M.accepts) :=
  fun w => inferInstanceAs (Decidable (M.evalFrom M.start w ∈ M.accept))

/-- `dfaCountingTemplate hK e M n` evaluates to `1` if `List.ofFn x ∈ M.accepts` and `0` otherwise. -/
theorem dfaCountingTemplate_evalPathSum {Q : Type} {K : ℕ} (hK : 1 ≤ K) (e : Q ≃ Fin K)
    (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] [DecidableEq Q] (n : ℕ)
    (x : Fin n → Bool) :
    (dfaCountingTemplate hK e M n).evalPathSum x =
      if List.ofFn x ∈ M.accepts then 1 else 0 := by
  let G := (dfaCountingTemplate hK e M n).evalDAG x
  have hGnum : G.numVerts = (n + 1) * K + 2 := rfl
  let valFn : Fin G.numVerts → ℕ := fun v =>
    if v.val = 0 then 1
    else if hv : 1 ≤ v.val ∧ v.val ≤ (n + 1) * K then
      let sv := v.val - 1
      let tv := sv / K
      let qv := e.symm ⟨sv % K, Nat.mod_lt sv (by omega)⟩
      if htv : tv ≤ n then
        if M.evalFrom M.start (bitPrefix x tv htv) = qv then 1 else 0
      else 0
    else if List.ofFn x ∈ M.accepts then 1 else 0
  have huniq : ∀ v : Fin G.numVerts, G.dp v.val = valFn v := by
    refine G.dp_eq_unique valFn (by simp [valFn]) ?_
    intro v hvpos
    by_cases hv : 1 ≤ v.val ∧ v.val ≤ (n + 1) * K
    · set sv := v.val - 1
      set tv := sv / K
      set qv := e.symm ⟨sv % K, Nat.mod_lt sv (by omega)⟩
      have htv_le : tv ≤ n := by
        have h1 : sv < (n + 1) * K := by omega
        have h2 : sv / K < n + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        omega
      have hv0 : v.val ≠ 0 := by omega
      have hval_v : valFn v = if M.evalFrom M.start (bitPrefix x tv htv_le) = qv then 1 else 0 := by
        dsimp only [valFn]
        have htv_le' : (v.val - 1) / K ≤ n := htv_le
        simp only [hv0, ↓reduceIte, hv, and_self, htv_le', ↓reduceDIte]
        rfl
      rw [hval_v]
      by_cases htv0 : tv = 0
      · let u0 : Fin G.numVerts := ⟨0, G.hPos⟩
        symm
        rw [Finset.sum_eq_single u0]
        · have hfu0 : valFn u0 = 1 := rfl
          have hev0 : M.evalFrom M.start (bitPrefix x tv htv_le) = M.start := by
            have hbp : bitPrefix x tv htv_le = [] := by
              unfold bitPrefix; simp [htv0]
            rw [hbp]; rfl
          have hiff_eq : v.val = 1 + (e M.start).val ↔ M.start = qv := by
            have hdiv := Nat.div_add_mod sv K
            have hsv_eq : sv = sv % K := by
              have : sv / K = 0 := htv0
              rw [this, mul_zero, zero_add] at hdiv; exact hdiv.symm
            constructor
            · intro hv1
              have hm : sv % K = (e M.start).val := by omega
              have hfin : (⟨sv % K, Nat.mod_lt sv (by omega)⟩ : Fin K) = e M.start := Fin.ext hm
              dsimp only [qv]; rw [hfin, Equiv.symm_apply_apply]
            · intro hst
              have he1 := congrArg (fun q => (e q).val) hst
              dsimp only [qv] at he1
              rw [Equiv.apply_symm_apply] at he1
              dsimp only at he1
              have hsv_def : sv = v.val - 1 := rfl
              omega
          have hw0 : G.weight u0 v = if M.start = qv then 1 else 0 := by
            have he : (dfaCountingTemplate hK e M n).edge u0 v =
                if v.val = 1 + (e M.start).val then .constTrue else .constFalse := by
              dsimp only [dfaCountingTemplate, u0]; simp
            change (if ((dfaCountingTemplate hK e M n).edge u0 v).eval x then 1 else 0) = _
            rw [he]
            by_cases hst : M.start = qv
            · have hv1 : v.val = 1 + (e M.start).val := hiff_eq.mpr hst
              simp [hst, hv1, DAGEdgeCond.eval]
            · have hv1 : v.val ≠ 1 + (e M.start).val := fun h => hst (hiff_eq.mp h)
              simp [hst, hv1, DAGEdgeCond.eval]
          rw [hfu0, one_mul, hw0, hev0]
        · intro u _ hne
          have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
          have hw : G.weight u v = 0 := by
            have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
              dsimp only [dfaCountingTemplate]
              simp only [hu0, ↓reduceIte]
              by_cases hu1 : 1 ≤ u.val ∧ u.val ≤ (n + 1) * K
              · simp only [hu1, and_self, hv, ↓reduceDIte]
                have hnt : ¬ ((u.val - 1) / K < n ∧ (v.val - 1) / K = (u.val - 1) / K + 1) := by
                  intro h
                  have h1 : (v.val - 1) / K = 0 := htv0
                  have h2 := h.2
                  rw [h1] at h2
                  exact Nat.succ_ne_zero _ h2.symm
                simp only [hnt, ↓reduceDIte]
              · simp only [hu1, ↓reduceDIte]
            change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
            rw [he]; rfl
          rw [hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ u0) h
      · let t' := tv - 1
        have htv_eq : tv = t' + 1 := by
          have : 0 < tv := Nat.pos_of_ne_zero htv0
          dsimp only [t']; omega
        have ht'_lt : t' < n := by omega
        let qPrev := M.evalFrom M.start (bitPrefix x t' (by omega))
        have hstep_eq : M.evalFrom M.start (bitPrefix x tv htv_le) =
            M.step qPrev (x ⟨t', ht'_lt⟩) := by
          have hbp_eq : bitPrefix x tv htv_le = bitPrefix x (t' + 1) (by omega) := by
            unfold bitPrefix; simp [htv_eq]
          rw [hbp_eq, bitPrefix_succ x (by omega : t' + 1 ≤ n), DFA.evalFrom_append_singleton]
        have huPrev_lt : 1 + t' * K + (e qPrev).val < G.numVerts := by
          have he_lt := (e qPrev).isLt
          have h1 : (t' + 1) * K ≤ (n + 1) * K := Nat.mul_le_mul_right K (by omega)
          have h2 : (t' + 1) * K = t' * K + K := by ring
          omega
        let uPrev : Fin G.numVerts := ⟨1 + t' * K + (e qPrev).val, huPrev_lt⟩
        have huPrev_s : uPrev.val - 1 = t' * K + (e qPrev).val := by dsimp [uPrev]; omega
        have huPrev_div : (uPrev.val - 1) / K = t' := by
          rw [huPrev_s, mul_comm t' K, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (e qPrev).isLt, add_zero]
        have huPrev_mod : (uPrev.val - 1) % K = (e qPrev).val := by
          rw [huPrev_s, mul_comm t' K, Nat.mul_add_mod, Nat.mod_eq_of_lt (e qPrev).isLt]
        have huPrev_in : 1 ≤ uPrev.val ∧ uPrev.val ≤ (n + 1) * K := by
          have he_lt := (e qPrev).isLt
          have h1 : (t' + 1) * K ≤ (n + 1) * K := Nat.mul_le_mul_right K (by omega)
          have h2 : (t' + 1) * K = t' * K + K := by ring
          dsimp only [uPrev]; omega
        have huPrev_q : e.symm ⟨(uPrev.val - 1) % K, Nat.mod_lt _ (by omega)⟩ = qPrev := by
          have hfin : (⟨(uPrev.val - 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = e qPrev :=
            Fin.ext huPrev_mod
          rw [hfin, Equiv.symm_apply_apply]
        have hf_uPrev : valFn uPrev = 1 := by
          dsimp only [valFn]
          have hu0 : uPrev.val ≠ 0 := by dsimp [uPrev]; omega
          have ht'_le : (uPrev.val - 1) / K ≤ n := by rw [huPrev_div]; omega
          simp only [hu0, ↓reduceIte, huPrev_in, and_self, ht'_le, ↓reduceDIte, huPrev_q]
          have heq : M.evalFrom M.start (bitPrefix x ((uPrev.val - 1) / K) ht'_le) = qPrev := by
            simp only [huPrev_div, qPrev]
          simp [heq]
        symm
        rw [Finset.sum_eq_single uPrev]
        · rw [hf_uPrev, one_mul, hstep_eq]
          have hu0 : uPrev.val ≠ 0 := by dsimp [uPrev]; omega
          have hcond_t : (uPrev.val - 1) / K < n ∧ (v.val - 1) / K = (uPrev.val - 1) / K + 1 :=
            ⟨by rw [huPrev_div]; exact ht'_lt, by rw [huPrev_div]; exact htv_eq⟩
          have hw_eq : G.weight uPrev v =
              if M.step qPrev (x ⟨t', ht'_lt⟩) = qv then 1 else 0 := by
            change (if ((dfaCountingTemplate hK e M n).edge uPrev v).eval x then 1 else 0) = _
            dsimp only [dfaCountingTemplate]
            simp only [hu0, ↓reduceIte, huPrev_in, hv, and_self, hcond_t, ↓reduceDIte, huPrev_q]
            have hbit_eq : (⟨(uPrev.val - 1) / K, hcond_t.1⟩ : Fin n) = ⟨t', ht'_lt⟩ :=
              Fin.ext huPrev_div
            change (if (if M.step qPrev true = qv ∧ M.step qPrev false = qv then DAGEdgeCond.constTrue
              else if M.step qPrev true = qv then DAGEdgeCond.posBit ⟨(uPrev.val - 1) / K, hcond_t.1⟩
              else if M.step qPrev false = qv then DAGEdgeCond.negBit ⟨(uPrev.val - 1) / K, hcond_t.1⟩
              else DAGEdgeCond.constFalse).eval x then 1 else 0) = _
            rw [hbit_eq]
            cases hx : x ⟨t', ht'_lt⟩ <;> split_ifs <;> simp_all [DAGEdgeCond.eval]
          exact hw_eq
        · intro u _ hne
          by_cases hu0 : u.val = 0
          · have hw : G.weight u v = 0 := by
              have hv_ne : v.val ≠ 1 + (e M.start).val := by
                have hdiv := Nat.div_add_mod sv K
                have : sv / K = t' + 1 := htv_eq
                have hlt := (e M.start).isLt
                have hexp : K * (t' + 1) = K * t' + K := by ring
                rw [this, hexp] at hdiv
                omega
              have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
                dsimp only [dfaCountingTemplate]; simp [hu0, hv_ne]
              change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
              rw [he]; rfl
            rw [hw, mul_zero]
          · by_cases hu : 1 ≤ u.val ∧ u.val ≤ (n + 1) * K
            · by_cases htu : (u.val - 1) / K = t'
              · have hne_q : e.symm ⟨(u.val - 1) % K, Nat.mod_lt _ (by omega)⟩ ≠ qPrev := by
                  intro hqeq
                  have heq_mod : (u.val - 1) % K = (e qPrev).val := by
                    have := congrArg (fun q => (e q).val) hqeq
                    rwa [Equiv.apply_symm_apply] at this
                  have hdu := Nat.div_add_mod (u.val - 1) K
                  rw [htu, heq_mod, mul_comm K t'] at hdu
                  exact hne (Fin.ext (by dsimp [uPrev]; omega))
                have hfu : valFn u = 0 := by
                  dsimp only [valFn]
                  have ht_le : (u.val - 1) / K ≤ n := by rw [htu]; omega
                  simp only [hu0, ↓reduceIte, hu, and_self, ht_le, ↓reduceDIte]
                  have hneq : M.evalFrom M.start (bitPrefix x ((u.val - 1) / K) ht_le) ≠
                      e.symm ⟨(u.val - 1) % K, Nat.mod_lt _ (by omega)⟩ := by
                    simp only [htu]; exact hne_q.symm
                  simp [hneq]
                rw [hfu, zero_mul]
              · have hw : G.weight u v = 0 := by
                  have hnt : ¬ ((u.val - 1) / K < n ∧ (v.val - 1) / K = (u.val - 1) / K + 1) := by
                    intro h; have : (v.val - 1) / K = t' + 1 := htv_eq; omega
                  have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
                    dsimp only [dfaCountingTemplate]
                    simp only [hu0, ↓reduceIte, hu, hv, and_self, hnt, ↓reduceDIte]
                  change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
                  rw [he]; rfl
                rw [hw, mul_zero]
            · have hw : G.weight u v = 0 := by
                have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
                  dsimp only [dfaCountingTemplate]; simp [hu0, hu]
                change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
                rw [he]; rfl
              rw [hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ uPrev) h
    · have hvsnk : v.val = (n + 1) * K + 1 := by have := v.isLt; omega
      have hv0 : v.val ≠ 0 := by omega
      have hval_snk : valFn v = if List.ofFn x ∈ M.accepts then 1 else 0 := by
        dsimp only [valFn]; simp only [hv0, ↓reduceIte, hv, ↓reduceDIte]
      rw [hval_snk]
      let qFin := M.evalFrom M.start (List.ofFn x)
      have hbp_n : bitPrefix x n (le_refl n) = List.ofFn x := rfl
      have huFin_lt : 1 + n * K + (e qFin).val < G.numVerts := by
        have he_lt := (e qFin).isLt
        have h1 : (n + 1) * K = n * K + K := by ring
        omega
      let uFin : Fin G.numVerts := ⟨1 + n * K + (e qFin).val, huFin_lt⟩
      have huFin_s : uFin.val - 1 = n * K + (e qFin).val := by dsimp [uFin]; omega
      have huFin_div : (uFin.val - 1) / K = n := by
        rw [huFin_s, mul_comm n K, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (e qFin).isLt, add_zero]
      have huFin_mod : (uFin.val - 1) % K = (e qFin).val := by
        rw [huFin_s, mul_comm n K, Nat.mul_add_mod, Nat.mod_eq_of_lt (e qFin).isLt]
      have huFin_in : 1 ≤ uFin.val ∧ uFin.val ≤ (n + 1) * K := by
        have he_lt := (e qFin).isLt
        have h1 : (n + 1) * K = n * K + K := by ring
        dsimp only [uFin]; omega
      have huFin_q : e.symm ⟨(uFin.val - 1) % K, Nat.mod_lt _ (by omega)⟩ = qFin := by
        have hfin : (⟨(uFin.val - 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = e qFin :=
          Fin.ext huFin_mod
        rw [hfin, Equiv.symm_apply_apply]
      have hf_uFin : valFn uFin = 1 := by
        dsimp only [valFn]
        have hu0 : uFin.val ≠ 0 := by dsimp [uFin]; omega
        have hn_le : (uFin.val - 1) / K ≤ n := by rw [huFin_div]
        simp only [hu0, ↓reduceIte, huFin_in, and_self, hn_le, ↓reduceDIte, huFin_q]
        have heq : M.evalFrom M.start (bitPrefix x ((uFin.val - 1) / K) hn_le) = qFin := by
          simp only [huFin_div, hbp_n, qFin]
        simp [heq]
      symm
      rw [Finset.sum_eq_single uFin]
      · rw [hf_uFin, one_mul]
        have hu0 : uFin.val ≠ 0 := by dsimp [uFin]; omega
        change (if ((dfaCountingTemplate hK e M n).edge uFin v).eval x then 1 else 0) = _
        dsimp only [dfaCountingTemplate]
        simp only [hu0, ↓reduceIte, huFin_in, hv, and_self, ↓reduceDIte]
        simp only [hvsnk, huFin_div, huFin_q, true_and, ↓reduceIte]
        by_cases hacc : qFin ∈ M.accept
        · have hmem : List.ofFn x ∈ M.accepts := hacc
          simp [hacc, hmem, DAGEdgeCond.eval]
        · have hmem : List.ofFn x ∉ M.accepts := hacc
          simp [hacc, hmem, DAGEdgeCond.eval]
      · intro u _ hne
        by_cases hu0 : u.val = 0
        · have hv_ne : v.val ≠ 1 + (e M.start).val := by
            have := (e M.start).isLt
            have h1 : K ≤ (n + 1) * K := Nat.le_mul_of_pos_left K (by omega)
            omega
          have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
            dsimp only [dfaCountingTemplate]; simp [hu0, hv_ne]
          have hw : G.weight u v = 0 := by
            change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
            rw [he]; rfl
          rw [hw, mul_zero]
        · by_cases hu : 1 ≤ u.val ∧ u.val ≤ (n + 1) * K
          · by_cases htu : (u.val - 1) / K = n
            · have hne_q : e.symm ⟨(u.val - 1) % K, Nat.mod_lt _ (by omega)⟩ ≠ qFin := by
                intro hqeq
                have heq_mod : (u.val - 1) % K = (e qFin).val := by
                  have := congrArg (fun q => (e q).val) hqeq
                  rwa [Equiv.apply_symm_apply] at this
                have hdu := Nat.div_add_mod (u.val - 1) K
                rw [htu, heq_mod, mul_comm K n] at hdu
                exact hne (Fin.ext (by dsimp [uFin]; omega))
              have hfu : valFn u = 0 := by
                dsimp only [valFn]
                have ht_le : (u.val - 1) / K ≤ n := by rw [htu]
                simp only [hu0, ↓reduceIte, hu, and_self, ht_le, ↓reduceDIte]
                have hneq : M.evalFrom M.start (bitPrefix x ((u.val - 1) / K) ht_le) ≠
                    e.symm ⟨(u.val - 1) % K, Nat.mod_lt _ (by omega)⟩ := by
                  simp only [htu, hbp_n]; exact hne_q.symm
                simp [hneq]
              rw [hfu, zero_mul]
            · have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
                dsimp only [dfaCountingTemplate]
                simp only [hu0, ↓reduceIte, hu, hv, and_self, ↓reduceDIte]
                simp only [hvsnk, htu, false_and, ↓reduceIte]
              have hw : G.weight u v = 0 := by
                change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
                rw [he]; rfl
              rw [hw, mul_zero]
          · have he : (dfaCountingTemplate hK e M n).edge u v = .constFalse := by
              dsimp only [dfaCountingTemplate]; simp [hu0, hu]
            have hw : G.weight u v = 0 := by
              change (if ((dfaCountingTemplate hK e M n).edge u v).eval x then 1 else 0) = 0
              rw [he]; rfl
            rw [hw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ uFin) h
  rw [CountingDAGTemplate.evalPathSum, G.pathSum_eq_dp]
  have hsnk := huniq ⟨G.numVerts - 1, by have := G.hPos; omega⟩
  rw [hsnk]
  dsimp only [valFn]
  have h0 : G.numVerts - 1 ≠ 0 := by omega
  have hnot : ¬ (1 ≤ G.numVerts - 1 ∧ G.numVerts - 1 ≤ (n + 1) * K) := by omega
  simp only [h0, ↓reduceIte, hnot, ↓reduceDIte]

/-- Every finite-state regular language over `Bool` lies simultaneously in `#L` (as a `0`/`1`
indicator), `NL`, `co-NL`, `C=L`, `co-C=L`, `PL`, and `NC²`. -/
theorem dfa_language_in_counting_logspace_hierarchy {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    InSharpL id (fun _ x => if List.ofFn x ∈ M.accepts then 1 else 0) ∧
    InNL id (fun _ x => List.ofFn x ∈ M.accepts) ∧
    InCoNL id (fun _ x => List.ofFn x ∉ M.accepts) ∧
    InCeqL id (fun _ x => List.ofFn x ∉ M.accepts) ∧
    InCoCeqL id (fun _ x => List.ofFn x ∈ M.accepts) ∧
    InPL id (fun _ x => List.ofFn x ∈ M.accepts) ∧
    InNC2 (langToBoolProblem (inLen := id) (fun _ x => List.ofFn x ∈ M.accepts)) := by
  have hK : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have e : Q ≃ Fin (Fintype.card Q) := (Fintype.truncEquivFin Q).out
  have hsharp : InSharpL id (fun n x => if List.ofFn x ∈ M.accepts then 1 else 0) := by
    refine ⟨fun n => dfaCountingTemplate hK e M n, ?_, fun n x =>
      dfaCountingTemplate_evalPathSum hK e M n x⟩
    refine ⟨Fintype.card Q + 2, 1, fun n => ?_⟩
    dsimp only [dfaCountingTemplate, id]
    rw [pow_one]
    have : (Fintype.card Q + 2) * (n + 2) = (n + 1) * Fintype.card Q + Fintype.card Q + 2 * n + 4 := by
      ring
    omega
  have hNL : InNL id (fun n x => List.ofFn x ∈ M.accepts) :=
    ⟨_, hsharp, fun n x => by dsimp only; split_ifs with h <;> simp [h]⟩
  have hCoNL : InCoNL id (fun n x => List.ofFn x ∉ M.accepts) :=
    ⟨_, hsharp, fun n x => by dsimp only; split_ifs with h <;> simp [h]⟩
  have hCeqL : InCeqL id (fun n x => List.ofFn x ∉ M.accepts) := inCoNL_subset_inCeqL hCoNL
  have hCoCeqL : InCoCeqL id (fun n x => List.ofFn x ∈ M.accepts) := inNL_subset_inCoCeqL hNL
  have hPL : InPL id (fun n x => List.ofFn x ∈ M.accepts) := inCoCeqL_subset_inPL hCoCeqL
  exact ⟨hsharp, hNL, hCoNL, hCeqL, hCoCeqL, hPL, ao96_PL_subset_NC2 hPL⟩

/-- **Bridge 3 (`ao96_finite_automata_bridge`):**
Every finite word list compiled via `FiniteAutomata.compile words` (and every singleton
`FiniteAutomata.wordDFA word`) lies in `#L`, `NL`, `co-C=L`, `PL`, and `NC²`. -/
theorem ao96_finite_automata_bridge (words : List (List Bool)) :
    InSharpL id (fun _ x => if List.ofFn x ∈ words then 1 else 0) ∧
    InNL id (fun _ x => List.ofFn x ∈ words) ∧
    InPL id (fun _ x => List.ofFn x ∈ words) ∧
    InNC2 (langToBoolProblem (inLen := id) (fun _ x => List.ofFn x ∈ words)) := by
  let _ : DecidableEq (ListState words) := Classical.decEq _
  let _ : DecidablePred (· ∈ (compile words).accept) := fun s =>
    decidable_of_iff (acceptState words s = true) (acceptState_iff words s)
  have hdfa := dfa_language_in_counting_logspace_hierarchy (compile words)
  have hEqProp : (fun (n : ℕ) (x : Fin n → Bool) => List.ofFn x ∈ (compile words).accepts) =
      (fun (n : ℕ) (x : Fin n → Bool) => List.ofFn x ∈ words) := by
    funext n x; exact propext (compile_accepts words (List.ofFn x))
  have hEqNat : (fun (n : ℕ) (x : Fin n → Bool) =>
        if List.ofFn x ∈ (compile words).accepts then 1 else 0) =
      (fun (n : ℕ) (x : Fin n → Bool) => if List.ofFn x ∈ words then 1 else 0) := by
    funext n x; simp [compile_accepts]
  have hsharp : InSharpL id (fun n x => if List.ofFn x ∈ words then 1 else 0) :=
    hEqNat ▸ hdfa.1
  have hNL : InNL id (fun n x => List.ofFn x ∈ words) := hEqProp ▸ hdfa.2.1
  have hPL : InPL id (fun n x => List.ofFn x ∈ words) := hEqProp ▸ hdfa.2.2.2.2.2.1
  exact ⟨hsharp, hNL, hPL, ao96_PL_subset_NC2 hPL⟩

/-! ## Section 4: Bridge to Chandra–Kozen–Stockmeyer (`ALOGSPACE = P`, `APTIME = PSPACE`) -/

/-- **Bridge 4 (`ao96_cks_alternation_bridge`):**
Pairs the Allender–Ogihara `PL ⊆ NC²` inclusion with the Chandra–Kozen–Stockmeyer (1981)
alternating-machine simulations `ALOGSPACE = P` (`alogspace_p_simulations`) and `APTIME = PSPACE`
(`aptime_pspace_simulations`). -/
theorem ao96_cks_alternation_bridge :
    (∀ {inLen : ℕ → ℕ} (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InPL inLen L → InNC2 (langToBoolProblem L)) ∧
    (∀ L, ALOGSPACE L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
      (_ : Fintype Γ) (_ : DecidableEq Γ) (M : CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ),
      ∀ x : List Bool,
      (L x = true ↔ M.init ∈ CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
          (CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
          (CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card) ∧
      (CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
          (c * Nat.log 2 x.length + c)).card ≤
        Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
          ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
      CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
        (CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
        (CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card *
          (CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card * (b + 1)) :=
  ⟨fun _ _ h => ao96_PL_subset_NC2 h, alogspace_p_simulations.1⟩

/-! ## Section 5: Complexity-Barrier Context & Unified Capstone Atlas -/

/-- **Allender–Ogihara (1996) Unified Atlas (`ao96_gapL_PL_det_unified_atlas`):**
Single-entry capstone combining:
1. `GapL = #L - #L = {det}` characterization & algebraic closures (`ao96_gapL_characterization_master`),
2. `NL ⊆ co-C=L`, `co-NL ⊆ C=L`, `C=L ∪ co-C=L ⊆ PL ⊆ NC²`, and full `btt` Boolean closure of `PL`
   (`ao96_counting_logspace_hierarchy_and_PL_closure_master`),
3. Sharpness boundaries (`sharpL_nonneg_vs_det_neg_one`, `newman_odd_shift_necessity`,
   `clow_involution_cancels_explicit_pair`) and executable `decide` witnesses,
4. Cross-repository bridges to Cook (1985), Samuelson–Berkowitz (1984), `FiniteAutomata`,
   Chandra–Kozen–Stockmeyer (1981), and `GrandBarrierSynthesis` (relativization, natural proofs,
   indirect diagonalization, and Williams/meta-complexity boundaries). -/
theorem ao96_gapL_PL_det_unified_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) GapL = {det}:
    ((∀ G : SignedDAG, G.pathSum = (-1 : ℤ) ^ (G.numVerts - 1) * G.pathDetMatrix.det) ∧
      (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (clowDAG M).pathSum = M.det) ∧
      InGapL (fun n => n * n * n)
        (fun n x => (detMatrixFromBits n n (le_refl (n * n * n)) x).det)) ∧
    -- (2) Counting logspace hierarchy, PL Boolean closure, and NC² upper bound:
    (∀ {inLen : ℕ → ℕ},
      (∀ L, InNL inLen L → InCoCeqL inLen L) ∧
      (∀ L, InCoNL inLen L → InCeqL inLen L) ∧
      (∀ L, InCeqL inLen L → InPL inLen L) ∧
      (∀ L, InCoCeqL inLen L → InPL inLen L) ∧
      (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∧ L₂ n x)) ∧
      (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∨ L₂ n x)) ∧
      (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
        InPL inLen L → InNC2 (langToBoolProblem L))) ∧
    -- (3) Sharpness boundaries and executable `decide` witnesses:
    ((swapMat2.det = -1 ∧ ∀ G : CountingDAG, (G.pathSum : ℤ) ≠ swapMat2.det) ∧
      ((clowDAG PNP.AO96HierarchySharpnessAndWitness.witnessMat3).pathSum = 2 ∧
        PNP.AO96HierarchySharpnessAndWitness.witnessMat3.det = 2) ∧
      (witnessSignedDAG.pathSum = 2 ∧
        (sinkLoopMatrix witnessSignedDAG ^ 4) ⟨0, by decide⟩ ⟨3, by decide⟩ = 2) ∧
      (∀ a ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ),
        ∀ b ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ),
          (0 < andSignPoly 2 a b ↔ 0 < a ∧ 0 < b))) ∧
    -- (4) Cross-repository bridges (Cook 1985, Berkowitz 1984, FiniteAutomata, CKS 1981, Barriers):
    (InNC2 PNP.Cook85DETEquivalenceWeb.intDetProblem ∧
      InBoolNC2 (fun n => n * n) detF2Bool ∧
      (∀ words : List (List Bool),
        InPL id (fun n x => List.ofFn x ∈ words) ∧
        InNC2 (langToBoolProblem (inLen := id) (fun n x => List.ofFn x ∈ words))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun G => gapL_reduces_to_det G,
    fun M => clowDAG_pathSum_eq_det M,
    squareDet_in_gapL⟩,
   fun {_} =>
     ⟨fun _ => inNL_subset_inCoCeqL,
      fun _ => inCoNL_subset_inCeqL,
      fun _ => inCeqL_subset_inPL,
      fun _ => inCoCeqL_subset_inPL,
      fun _ _ => inPL_and,
      fun _ _ => inPL_or,
      fun _ _ => ao96_PL_subset_NC2⟩,
   ⟨sharpL_nonneg_vs_det_neg_one,
    ⟨witnessMat3_clowDAG_eq_det.2.1, witnessMat3_clowDAG_eq_det.2.2.1⟩,
    ⟨witnessSignedDAG_minor_and_sinkLoop.1, witnessSignedDAG_minor_and_sinkLoop.2.2⟩,
    witness_andSignPoly_exhaustive_m2.1⟩,
   ⟨intDetProblem_inNC2,
    detF2_in_NC2,
    fun words => ⟨(ao96_finite_automata_bridge words).2.2.1,
      (ao96_finite_automata_bridge words).2.2.2⟩,
    hbar.2.1.1⟩⟩

end PNP.GapLPLDetAllenderOgihara96Atlas
