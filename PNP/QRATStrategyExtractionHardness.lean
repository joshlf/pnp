/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedAltQResExpansionSimulation
import PNP.QuantifiedRATProofSystemCore
import PNP.QRATSimulatesQEFAndSeparations
import PNP.BoundedDepthFregeAndInterpolation
import PNP.QBFStrategyAndSeparations
import PNP.SelfReduciblePSPACE
import PNP.OptimalProofSystems

/-!
# `QRAT + ∀Exp` Strategy-Extraction Hardness (`PNP.QRATStrategyExtractionHardness`)

Formalizes universal expansion within `QRAT` (`QRAT + ∀Exp`) and the strategy-extraction
hardness theorems of **Chew & Clymo** (*How QBF Expansion Makes Strategy Extraction Hard*,
IJCAR 2020, `doi:10.1007/978-3-030-51074-9_5`):

1. **Single-Variable Universal Expansion (`expandUnivSinglePCNF`) & Iterated Expansion
   (`expandUnivSeqPCNF`):**
   - Expanding a universal variable `u` in `pre ++ [(.univ, u)] ++ post` duplicates `post` into
     disjoint copies `post` (for `u = false`) and shifted `post + shift` (for `u = true`) while
     preserving shared outer variables `pre`, proving exact QBF semantic preservation
     (`evalPCNF (expandUnivSinglePCNF Φ u) = evalPCNF Φ`) across arbitrary quantifier alternations.
2. **Soundness & Completeness of `QRAT + ∀Exp` (`QRATExpStep`, `QRATExpProof`):**
   - Formalizes both expansion-first `QRATExpProof` and general interleaved `QRAT + ∀Exp`
     derivations (`InterleavedQRATExpProof`), proving unconditional soundness (`qratExpProof_sound`,
     `interleavedQRATExpProof_sound`) and refutational completeness (`qratExpProof_complete`).
3. **Single-Variable Expansion Breaks `EF` Feasible Interpolation (`SplitCNF`):**
   - Lifting a Pudlák–Krajíček `SplitCNF nA nB nZ` (`A(x, z) ∧ B(y, z)`) to `splitToSigma3PCNF S`
     (`∃ z ∀ u ∃ x, y`) and expanding **only** the single universal variable `u` recovers a purely
     existential CNF containing renamed `S.toCNF`.
   - Compiles arbitrary propositional Extended Frege (`PEFDeriv`) refutations of `S.toCNF` into
     polynomial-size `1`-expansion `QRATExpProof`s of `splitToSigma3PCNF S`.
   - Proves the exact interpolation converse (`univStrategy_splitToSigma3_separates`): any
     circuit computing a winning universal strategy for `splitToSigma3PCNF S` separates `A` and
     `B` (`SeparatesDisjointPair`), showing that `QRAT + ∀Exp` escapes the `QEF` (`BBCP '20`)
     strategy-circuit ceiling while refusing `P/poly` strategy extraction under any
     poly-EF-refutable `CryptoCommitmentPair` or `SuperPolyDisjointPairHard` pair.
4. **General `P = PSPACE` Collapse Criterion on `dualSwitchPCNF`:**
   - Constructs the Tseitin-guarded dual-switch QBF `dualSwitchPCNF qs f` (`evalPCNF = false`
     unconditionally; every winning universal strategy plays `evalQBF qs f` at the root `∀ u`),
     derives explicit `QRATExpProof` refutability, and proves via
     `OptimalProofSystems.branchPreprocessProgramBool` that polynomial-time switch-refutation
     strategy extraction collapses `SATCertificate.InP SelfReduciblePSPACE.qbfWord` (`P = PSPACE`),
     keeping `P ≠ PSPACE` (`OrdinaryPSPACE_Q1`–`Q4`) explicitly open.
-/


namespace PNP.QRATStrategyExtractionHardness

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.BoundedDepthFregeAndInterpolation
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeGenuineTransfer
open PNP.QuantifiedRATProofSystemCore
open PNP.QRATSimulatesQEFAndSeparations
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.BoundedAltQResExpansionSimulation
open PNP.SelfReduciblePSPACE
open PNP.OptimalProofSystems

/-! ## Section 1: Single-Variable Universal Expansion (`∀Exp`) & Exact QBF Equivalence -/

/-- Split prefix `P` at the first occurrence of variable `u` into `(pre, post)`, returning
`(P, [])` when `u` does not occur. -/
def splitPrefixAt (u : Nat) : Prefix → Prefix × Prefix
  | [] => ([], [])
  | qv :: rest =>
      if qv.2 == u then ([], rest)
      else let lr := splitPrefixAt u rest; (qv :: lr.1, lr.2)

private theorem splitPrefixAt_eq_of_mem (u : Nat) :
    ∀ (P : Prefix), u ∈ prefixVars P → (prefixVars P).Nodup →
      ∃ q, quantOf P u = some q ∧
        P = (splitPrefixAt u P).1 ++ [(q, u)] ++ (splitPrefixAt u P).2 ∧
        u ∉ prefixVars (splitPrefixAt u P).1 ∧
        u ∉ prefixVars (splitPrefixAt u P).2
  | [], hu, _ => by cases hu
  | (q0, w) :: rest, hu, hnd => by
      obtain ⟨hwn, hnd'⟩ := List.nodup_cons.mp hnd
      by_cases hwu : w = u
      · subst hwu
        refine ⟨q0, by simp [quantOf], by simp [splitPrefixAt],
          by simp [splitPrefixAt, prefixVars], ?_⟩
        simpa [splitPrefixAt] using hwn
      · have hu' : u ∈ prefixVars rest := (List.mem_cons.mp hu).resolve_left (Ne.symm hwu)
        obtain ⟨q, hq, hP, h1, h2⟩ := splitPrefixAt_eq_of_mem u rest hu' hnd'
        have hbeq : (w == u) = false := beq_false_of_ne hwu
        refine ⟨q, ?_, ?_, ?_, ?_⟩
        · simpa only [quantOf, Ne.symm hwu, ↓reduceIte] using hq
        · simp only [splitPrefixAt, hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact congrArg ((q0, w) :: ·) hP
        · simp only [splitPrefixAt, hbeq, Bool.false_eq_true, ↓reduceIte, prefixVars,
            List.map_cons, List.mem_cons]
          exact fun hm => hm.elim (Ne.symm hwu) h1
        · simp only [splitPrefixAt, hbeq, Bool.false_eq_true, ↓reduceIte]; exact h2

private theorem prefixVars_append (P₁ P₂ : Prefix) :
    prefixVars (P₁ ++ P₂) = prefixVars P₁ ++ prefixVars P₂ :=
  List.map_append

private theorem quantOf_eq_none_of_not_mem {P : Prefix} {v : Nat}
    (h : v ∉ prefixVars P) : quantOf P v = none := by
  induction P with
  | nil => rfl
  | cons qv rest ih =>
      rcases qv with ⟨q, w⟩
      have hvw : v ≠ w := fun he => h (he ▸ List.mem_cons_self)
      simp only [quantOf, hvw, ↓reduceIte]
      exact ih fun hm => h (List.mem_cons_of_mem _ hm)

/-- Strictly positive variable shift exceeding every variable occurring in `P`. -/
def maxPrefixShift (P : Prefix) : Nat :=
  (prefixVars P).foldl max 0 + 1

private theorem foldl_max_ge_init_exp : ∀ (xs : List Nat) (init : Nat),
    init ≤ xs.foldl max init
  | [], _ => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init_exp xs (max init x))

private theorem lt_maxPrefixShift_of_mem {P : Prefix} {v : Nat} (hv : v ∈ prefixVars P) :
    v < maxPrefixShift P := by
  suffices h : ∀ (xs : List Nat) (init : Nat), v ∈ xs → v ≤ xs.foldl max init from
    Nat.lt_succ_of_le (h (prefixVars P) 0 hv)
  intro xs
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
      intro init hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init_exp xs (max init v))
      · exact ih (max init x) hm'

/-- Shift every variable in a prefix by `+ shift`. -/
def shiftPrefix (shift : Nat) (P : Prefix) : Prefix :=
  P.map fun qv => (qv.1, qv.2 + shift)

/-- Variables of `shiftPrefix shift P` are shifted by `+ shift`. -/
theorem prefixVars_shiftPrefix (shift : Nat) (P : Prefix) :
    prefixVars (shiftPrefix shift P) = (prefixVars P).map (· + shift) := by
  simp [prefixVars, shiftPrefix]

/-- Branch-specialization of a `QClause` under universal assignment `u := b`, renaming
variables in `post` (`inPost v = true`) by `+ shift` (`none` when the clause is satisfied). -/
def substClauseBranch (shift : Nat) (inPost : Nat → Bool) (u : Nat) (b : Bool)
    (c : QClause) : Option QClause :=
  if ⟨u, b⟩ ∈ c then none
  else some ((c.filter fun l => decide (l.var ≠ u)).map fun l =>
    if inPost l.var then ⟨l.var + shift, l.sign⟩ else l)

private theorem substClauseBranch_eval_false (u : Nat) (c : QClause) (a : QAssign) :
    match substClauseBranch 0 (fun _ => false) u false c with
    | none => QClause.eval c (updateAssign a u false) = true
    | some c' => QClause.eval c' a = QClause.eval c (updateAssign a u false) := by
  dsimp only [substClauseBranch]
  by_cases hm : ({ var := u, sign := false } : QLit) ∈ c
  · simp only [hm, ↓reduceIte]
    exact (QClause.eval_eq_true_iff c _).mpr
      ⟨⟨u, false⟩, hm, by simp [QLit.eval, updateAssign_self]⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, QClause.eval_eq_true_iff, QClause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hle⟩
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hl0c, hne⟩ := List.mem_filter.mp hl0
      have hne' : l0.var ≠ u := of_decide_eq_true hne
      exact ⟨l0, hl0c, by simpa [QLit.eval, updateAssign_ne _ hne'] using hle⟩
    · rintro ⟨l, hl, hle⟩
      by_cases hlu : l.var = u
      · cases hs : l.sign with
        | false =>
            exfalso; apply hm
            rcases l with ⟨lv, ls⟩; simp only at hlu hs; subst hlu hs; exact hl
        | true =>
            have hf : l.eval (updateAssign a u false) = false := by
              simp [QLit.eval, hlu, updateAssign_self, hs]
            rw [hf] at hle; cases hle
      · refine ⟨l, List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true hlu⟩, rfl⟩, ?_⟩
        simpa [QLit.eval, updateAssign_ne _ hlu] using hle

private theorem evalMatrix_filterMap_branch_false (u : Nat) (M : List QClause) (a : QAssign) :
    evalMatrix (M.filterMap (substClauseBranch 0 (fun _ => false) u false)) a =
      evalMatrix M (updateAssign a u false) := by
  induction M with
  | nil => rfl
  | cons c cs ih =>
      have h0 := substClauseBranch_eval_false u c a
      cases hsub : substClauseBranch 0 (fun _ => false) u false c with
      | none =>
          rw [hsub] at h0
          dsimp only at h0
          simp only [List.filterMap_cons, hsub]
          dsimp only [evalMatrix]
          rw [List.all_cons, h0, Bool.true_and]
          exact ih
      | some c' =>
          rw [hsub] at h0
          dsimp only at h0
          simp only [List.filterMap_cons, hsub]
          dsimp only [evalMatrix] at ih ⊢
          rw [List.all_cons, List.all_cons, h0, ih]

/-- Expand a single universal variable `u` in `P`: `pre ++ [(.univ, u)] ++ post` becomes
`pre ++ post ++ shiftPrefix (maxPrefixShift P) post`. -/
def expandUnivPrefix (P : Prefix) (u : Nat) : Prefix :=
  if quantOf P u == some .univ then
    let lr := splitPrefixAt u P
    lr.1 ++ lr.2 ++ shiftPrefix (maxPrefixShift P) lr.2
  else P

/-- Expand a single universal variable `u` in `M` across `u = false` (unshifted) and
`u = true` (with `post` variables shifted by `+ maxPrefixShift P`). -/
def expandUnivMatrix (P : Prefix) (M : List QClause) (u : Nat) : List QClause :=
  if quantOf P u == some .univ then
    let post := (splitPrefixAt u P).2
    let shift := maxPrefixShift P
    M.filterMap (substClauseBranch 0 (fun _ => false) u false) ++
      M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)
  else M

/-- Duplicate-freeness of `expandUnivPrefix P u`. -/
theorem wf_prefix_expandUnivPrefix {P : Prefix} (hnd : (prefixVars P).Nodup) (u : Nat) :
    (prefixVars (expandUnivPrefix P u)).Nodup := by
  dsimp only [expandUnivPrefix]
  split
  · rename_i hq
    have hqu : quantOf P u = some .univ := beq_iff_eq.mp hq
    have hu_mem : u ∈ prefixVars P := by
      by_contra hnin; rw [quantOf_eq_none_of_not_mem hnin] at hqu; cases hqu
    obtain ⟨q, hq', hP, _, _⟩ := splitPrefixAt_eq_of_mem u P hu_mem hnd
    rw [hq'] at hqu; cases Option.some.inj hqu
    have hP_vars : prefixVars P =
        prefixVars (splitPrefixAt u P).1 ++ [u] ++ prefixVars (splitPrefixAt u P).2 := by
      calc prefixVars P
          = prefixVars ((splitPrefixAt u P).1 ++ [(Quant.univ, u)] ++ (splitPrefixAt u P).2) :=
            congrArg prefixVars hP
        _ = prefixVars (splitPrefixAt u P).1 ++ [u] ++ prefixVars (splitPrefixAt u P).2 := by
            rw [prefixVars_append, prefixVars_append]; rfl
    have hnd_orig : (prefixVars ((splitPrefixAt u P).1 ++ (splitPrefixAt u P).2)).Nodup := by
      rw [hP_vars] at hnd
      obtain ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
      have hnd1 := (List.nodup_append.mp hndL).1
      rw [prefixVars_append]
      refine List.nodup_append.mpr ⟨hnd1, hndR, fun x hx y hy hxy => ?_⟩
      exact hdisj x (List.mem_append_left _ hx) y hy hxy
    have hlt_orig : ∀ x ∈ prefixVars ((splitPrefixAt u P).1 ++ (splitPrefixAt u P).2),
        x < maxPrefixShift P := by
      intro x hx
      apply lt_maxPrefixShift_of_mem
      rw [hP_vars]
      rw [prefixVars_append] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hnd_sh : (prefixVars (shiftPrefix (maxPrefixShift P) (splitPrefixAt u P).2)).Nodup := by
      rw [prefixVars_shiftPrefix]
      have hnd_app2 : (prefixVars (splitPrefixAt u P).1 ++ prefixVars (splitPrefixAt u P).2).Nodup := by
        simpa only [prefixVars_append] using hnd_orig
      refine nodup_map_of_inj (List.nodup_append.mp hnd_app2).2.1 fun a _ b _ h => by omega
    rw [prefixVars_append, prefixVars_append]
    have hnd_app : (prefixVars ((splitPrefixAt u P).1 ++ (splitPrefixAt u P).2) ++
        prefixVars (shiftPrefix (maxPrefixShift P) (splitPrefixAt u P).2)).Nodup := by
      refine List.nodup_append.mpr ⟨hnd_orig, hnd_sh, fun x hx y hy hxy => ?_⟩
      have hxlt := hlt_orig x (by simpa only [prefixVars_append] using hx)
      rw [prefixVars_shiftPrefix] at hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      omega
    simpa only [prefixVars_append, List.append_assoc] using hnd_app
  · exact hnd

/-- Closedness of `expandUnivMatrix P M u` w.r.t. `expandUnivPrefix P u`. -/
theorem wf_matrix_expandUnivMatrix {P : Prefix} {M : List QClause}
    (hwfM : ∀ c ∈ M, ∀ l ∈ c, l.var ∈ prefixVars P) (u : Nat) :
    ∀ c ∈ expandUnivMatrix P M u, ∀ l ∈ c, l.var ∈ prefixVars (expandUnivPrefix P u) := by
  dsimp only [expandUnivMatrix, expandUnivPrefix]
  split
  · intro c hc l hl
    rcases List.mem_append.mp hc with h0 | h1
    · obtain ⟨c0, hc0, hsub⟩ := List.mem_filterMap.mp h0
      dsimp only [substClauseBranch] at hsub
      split at hsub
      · cases hsub
      · cases Option.some.inj hsub
        obtain ⟨l0, hl0f, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hl0c, hne⟩ := List.mem_filter.mp hl0f
        have hne' : l0.var ≠ u := of_decide_eq_true hne
        have hin := hwfM c0 hc0 l0 hl0c
        have hsplit : l0.var ∈ prefixVars (splitPrefixAt u P).1 ++ [u] ++
            prefixVars (splitPrefixAt u P).2 := by
          have : ∀ P0 : Prefix, l0.var ∈ prefixVars P0 → l0.var ≠ u →
              l0.var ∈ prefixVars (splitPrefixAt u P0).1 ∨
              l0.var ∈ prefixVars (splitPrefixAt u P0).2 := by
            intro P0 hp hn
            induction P0 with
            | nil => cases hp
            | cons qv rest ih =>
                rcases List.mem_cons.mp hp with h_eq | hr
                · have hqvu : qv.2 ≠ u := fun he => hn (h_eq.trans he)
                  have hbeq : (qv.2 == u) = false := beq_false_of_ne hqvu
                  simp [splitPrefixAt, hbeq, prefixVars, h_eq]
                · by_cases hqv : qv.2 = u
                  · simp only [splitPrefixAt, beq_iff_eq.mpr hqv, ↓reduceIte]
                    exact Or.inr hr
                  · have hbeq : (qv.2 == u) = false := beq_false_of_ne hqv
                    simp only [splitPrefixAt, hbeq, Bool.false_eq_true, ↓reduceIte, prefixVars,
                      List.map_cons, List.mem_cons]
                    rcases ih (by simpa only [prefixVars] using hr) with ha | hb
                    · exact Or.inl (Or.inr ha)
                    · exact Or.inr hb
          rcases this P hin hne' with ha | hb
          · exact List.mem_append_left _ (List.mem_append_left _ ha)
          · exact List.mem_append_right _ hb
        simp only [prefixVars, List.map_append, List.mem_append, List.append_assoc] at hsplit ⊢
        rcases hsplit with hL | hU | hR
        · exact Or.inl hL
        · simp at hU; exact absurd hU hne'
        · exact Or.inr (Or.inl hR)
    · obtain ⟨c0, hc0, hsub⟩ := List.mem_filterMap.mp h1
      dsimp only [substClauseBranch] at hsub
      split at hsub
      · cases hsub
      · cases Option.some.inj hsub
        obtain ⟨l0, hl0f, hl_eq⟩ := List.mem_map.mp hl
        obtain ⟨hl0c, hne⟩ := List.mem_filter.mp hl0f
        have hne' : l0.var ≠ u := of_decide_eq_true hne
        have hin := hwfM c0 hc0 l0 hl0c
        by_cases hp : l0.var ∈ prefixVars (splitPrefixAt u P).2
        · simp only [decide_eq_true hp, ↓reduceIte] at hl_eq
          rw [← hl_eq]; simp only [prefixVars, List.map_append, List.mem_append, List.append_assoc]
          exact Or.inr (Or.inr (by
            rw [← prefixVars, prefixVars_shiftPrefix]; exact List.mem_map_of_mem hp))
        · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte] at hl_eq
          rw [← hl_eq]
          have hmem1 : l0.var ∈ prefixVars (splitPrefixAt u P).1 := by
            clear * - hin hne' hp
            induction P with
            | nil => cases hin
            | cons qv rest ih =>
                by_cases hqv : qv.2 = u
                · simp only [splitPrefixAt, beq_iff_eq.mpr hqv, ↓reduceIte] at hp
                  rcases List.mem_cons.mp hin with h_eq | hr
                  · exact absurd (h_eq.trans hqv) hne'
                  · exact absurd hr (by simpa only [prefixVars] using hp)
                · simp only [splitPrefixAt, beq_false_of_ne hqv, Bool.false_eq_true, ↓reduceIte,
                    prefixVars, List.map_cons, List.mem_cons] at hp ⊢
                  rcases List.mem_cons.mp hin with h_eq | hr
                  · exact Or.inl h_eq
                  · exact Or.inr (ih (by simpa only [prefixVars] using hr)
                      (by simpa only [prefixVars] using hp))
          simp only [prefixVars, List.map_append, List.mem_append, List.append_assoc]
          exact Or.inl hmem1
  · exact hwfM

/-- Single-variable universal expansion `∀Exp` on a closed `PCNF` (`expandUnivSinglePCNF Φ u`). -/
def expandUnivSinglePCNF (Φ : PCNF) (u : Nat) : PCNF where
  qprefix := expandUnivPrefix Φ.qprefix u
  matrix := expandUnivMatrix Φ.qprefix Φ.matrix u
  wf_prefix := wf_prefix_expandUnivPrefix Φ.wf_prefix u
  wf_matrix := wf_matrix_expandUnivMatrix Φ.wf_matrix u

/-- After expanding universal variable `u`, `u` no longer occurs anywhere in the prefix. -/
theorem quantOf_expandUnivSinglePCNF_eq_none {Φ : PCNF} {u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ) :
    quantOf (expandUnivSinglePCNF Φ u).qprefix u = none := by
  apply quantOf_eq_none_of_not_mem
  have hu_mem : u ∈ prefixVars Φ.qprefix := by
    by_contra hnin; rw [quantOf_eq_none_of_not_mem hnin] at hu; cases hu
  obtain ⟨q, hq', _, hn1, hn2⟩ := splitPrefixAt_eq_of_mem u Φ.qprefix hu_mem Φ.wf_prefix
  rw [hq'] at hu; cases Option.some.inj hu
  have hlt_u : u < maxPrefixShift Φ.qprefix := lt_maxPrefixShift_of_mem hu_mem
  dsimp only [expandUnivSinglePCNF, expandUnivPrefix]
  rw [beq_iff_eq.mpr hq']
  simp only [↓reduceIte, prefixVars, List.map_append, List.mem_append, List.append_assoc]
  rintro (h1 | h2 | h3)
  · exact hn1 h1
  · exact hn2 h2
  · rw [← prefixVars, prefixVars_shiftPrefix] at h3
    obtain ⟨z, _, hz⟩ := List.mem_map.mp h3
    omega

private theorem evalPrefixAux_prepend_constant_left :
    ∀ (P : Prefix) (M₀ M₁ : List QClause) (a : QAssign),
      (∀ c ∈ M₀, ∀ l ∈ c, l.var ∉ prefixVars P) →
      evalPrefixAux P (M₀ ++ M₁) a = (evalMatrix M₀ a && evalPrefixAux P M₁ a)
  | [], _, _, _, _ => by simp [evalPrefixAux, evalMatrix]
  | (q, v) :: rest, M₀, M₁, a, hdisj => by
      have hdisj_r : ∀ c ∈ M₀, ∀ l ∈ c, l.var ∉ prefixVars rest := fun c hc l hl hm =>
        hdisj c hc l hl (List.mem_cons_of_mem _ hm)
      have hne_v : ∀ (b : Bool), evalMatrix M₀ (updateAssign a v b) = evalMatrix M₀ a := fun b =>
        evalMatrix_congr fun c hc l hl =>
          updateAssign_ne _ (fun he => hdisj c hc l hl (by simp [prefixVars, he])) b
      have ihF := evalPrefixAux_prepend_constant_left rest M₀ M₁ (updateAssign a v false) hdisj_r
      have ihT := evalPrefixAux_prepend_constant_left rest M₀ M₁ (updateAssign a v true) hdisj_r
      cases q <;> simp only [evalPrefixAux, ihF, ihT, hne_v] <;>
        cases evalMatrix M₀ a <;> cases evalPrefixAux rest M₁ (updateAssign a v false) <;>
          cases evalPrefixAux rest M₁ (updateAssign a v true) <;> rfl

/-- Disjoint conjunction distribution across `evalPrefixAux (P₁ ++ P₂) (M₁ ++ M₂)`. -/
theorem evalPrefixAux_disjoint_and :
    ∀ (P₁ P₂ : Prefix) (M₁ M₂ : List QClause) (a : QAssign),
      (∀ c ∈ M₁, ∀ l ∈ c, l.var ∉ prefixVars P₂) →
      (∀ c ∈ M₂, ∀ l ∈ c, l.var ∉ prefixVars P₁) →
      evalPrefixAux (P₁ ++ P₂) (M₁ ++ M₂) a =
        (evalPrefixAux P₁ M₁ a && evalPrefixAux P₂ M₂ a)
  | [], P₂, M₁, M₂, a, h12, _ => by
      simp only [List.nil_append, evalPrefixAux]
      exact evalPrefixAux_prepend_constant_left P₂ M₁ M₂ a h12
  | (q, v) :: rest, P₂, M₁, M₂, a, h12, h21 => by
      have h21_r : ∀ c ∈ M₂, ∀ l ∈ c, l.var ∉ prefixVars rest := fun c hc l hl hm =>
        h21 c hc l hl (List.mem_cons_of_mem _ hm)
      have hv_m2 : ∀ b, evalPrefixAux P₂ M₂ (updateAssign a v b) = evalPrefixAux P₂ M₂ a := fun b =>
        evalPrefixAux_congr P₂ M₂ fun c hc l hl _ =>
          updateAssign_ne _ (fun he => h21 c hc l hl (by simp [prefixVars, he])) b
      have ihF := evalPrefixAux_disjoint_and rest P₂ M₁ M₂ (updateAssign a v false) h12 h21_r
      have ihT := evalPrefixAux_disjoint_and rest P₂ M₁ M₂ (updateAssign a v true) h12 h21_r
      cases q <;> simp only [List.cons_append, evalPrefixAux, ihF, ihT, hv_m2] <;>
        cases evalPrefixAux P₂ M₂ a <;> cases evalPrefixAux rest M₁ (updateAssign a v false) <;>
          cases evalPrefixAux rest M₁ (updateAssign a v true) <;> rfl

private def pullPostTrue (post : Prefix) (shift u : Nat) (x : QAssign) (v : Nat) : Bool :=
  if v = u then true else if v ∈ prefixVars post then x (v + shift) else x v

private theorem substClauseBranch_eval_true_clause (shift : Nat) (post : Prefix) (u : Nat)
    (c : QClause) (x : QAssign) :
    match substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true c with
    | none => QClause.eval c (pullPostTrue post shift u x) = true
    | some c' => QClause.eval c' x = QClause.eval c (pullPostTrue post shift u x) := by
  dsimp only [substClauseBranch]
  by_cases hm : ({ var := u, sign := true } : QLit) ∈ c
  · simp only [hm, ↓reduceIte]
    exact (QClause.eval_eq_true_iff c _).mpr
      ⟨⟨u, true⟩, hm, by simp [QLit.eval, pullPostTrue]⟩
  · simp only [hm, ↓reduceIte]
    rw [Bool.eq_iff_iff, QClause.eval_eq_true_iff, QClause.eval_eq_true_iff]
    constructor
    · rintro ⟨l', hl', hle⟩
      obtain ⟨l0, hl0f, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨hl0c, hne⟩ := List.mem_filter.mp hl0f
      have hne' : l0.var ≠ u := of_decide_eq_true hne
      refine ⟨l0, hl0c, ?_⟩
      dsimp only [QLit.eval, pullPostTrue] at hle ⊢
      by_cases hp : l0.var ∈ prefixVars post
      · simp only [decide_eq_true hp, ↓reduceIte] at hle
        simp only [hne', ↓reduceIte, hp, hle]
      · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte] at hle
        simp only [hne', ↓reduceIte, hp]; exact hle
    · rintro ⟨l, hl, hle⟩
      by_cases hlu : l.var = u
      · cases hs : l.sign with
        | true =>
            exfalso; apply hm
            rcases l with ⟨lv, ls⟩; simp only at hlu hs; subst hlu hs; exact hl
        | false =>
            have hf : l.eval (pullPostTrue post shift u x) = false := by
              simp [QLit.eval, hlu, pullPostTrue, hs]
            rw [hf] at hle; cases hle
      · refine ⟨if l.var ∈ prefixVars post then ⟨l.var + shift, l.sign⟩ else l,
            List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true hlu⟩, by
              by_cases hp : l.var ∈ prefixVars post <;> simp [hp]⟩, ?_⟩
        dsimp only [QLit.eval, pullPostTrue] at hle ⊢
        simp only [hlu, ↓reduceIte] at hle
        by_cases hp : l.var ∈ prefixVars post <;> simp only [hp, ↓reduceIte] at hle ⊢ <;>
          exact hle

private theorem evalMatrix_filterMap_branch_true (shift : Nat) (post : Prefix) (u : Nat)
    (M : List QClause) (x : QAssign) :
    evalMatrix (M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)) x =
      evalMatrix M (pullPostTrue post shift u x) := by
  induction M with
  | nil => rfl
  | cons c cs ih =>
      have h0 := substClauseBranch_eval_true_clause shift post u c x
      cases hsub : substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true c with
      | none =>
          rw [hsub] at h0
          dsimp only at h0
          simp only [List.filterMap_cons, hsub]
          dsimp only [evalMatrix]
          rw [List.all_cons, h0, Bool.true_and]
          exact ih
      | some c' =>
          rw [hsub] at h0
          dsimp only at h0
          simp only [List.filterMap_cons, hsub]
          dsimp only [evalMatrix] at ih ⊢
          rw [List.all_cons, List.all_cons, h0, ih]

private theorem evalPrefixAux_branch_true (shift : Nat) (post : Prefix) (u : Nat)
    (hu_nin : u ∉ prefixVars post) (M : List QClause)
    (hlt_M : ∀ c ∈ M, ∀ l ∈ c, l.var < shift) (a : QAssign) :
    evalPrefixAux (shiftPrefix shift post)
      (M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)) a =
    evalPrefixAux post M (updateAssign a u true) := by
  suffices hgen : ∀ (P' : Prefix) (x : QAssign),
      (∀ v ∈ prefixVars P', v ∈ prefixVars post) →
      evalPrefixAux (shiftPrefix shift P')
        (M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)) x =
      evalPrefixAux P' M (pullPostTrue post shift u x) by
    have h0 := hgen post a (fun _ h => h)
    refine h0.trans (evalPrefixAux_congr post M fun c hc l hl hnin => ?_)
    dsimp only [pullPostTrue, updateAssign]
    by_cases hlu : l.var = u
    · subst hlu; simp
    · by_cases hlp : l.var ∈ prefixVars post
      · exact False.elim (hnin hlp)
      · simp [hlu, hlp]
  intro P'
  induction P' with
  | nil =>
      intro x _
      exact evalMatrix_filterMap_branch_true shift post u M x
  | cons qv rest ih =>
      intro x hsub
      rcases qv with ⟨q, w⟩
      have hw_post : w ∈ prefixVars post := hsub w List.mem_cons_self
      have hw_ne_u : w ≠ u := fun he => hu_nin (he ▸ hw_post)
      have hstep : ∀ b : Bool,
          evalPrefixAux (shiftPrefix shift rest)
            (M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true))
            (updateAssign x (w + shift) b) =
          evalPrefixAux rest M (updateAssign (pullPostTrue post shift u x) w b) := by
        intro b
        rw [ih (updateAssign x (w + shift) b) (fun v hv => hsub v (List.mem_cons_of_mem _ hv))]
        apply evalPrefixAux_congr rest M
        intro c hc l hl _
        have hv_lt : l.var < shift := hlt_M c hc l hl
        dsimp only [pullPostTrue, updateAssign]
        by_cases hlu : l.var = u
        · subst hlu
          have hne_wu : l.var ≠ w := hw_ne_u.symm
          have hne_sh : l.var ≠ w + shift := by omega
          simp [hne_wu]
        · by_cases hlw : l.var = w
          · subst hlw; simp [hlu, hw_post]
          · by_cases hlp : l.var ∈ prefixVars post
            · have hne_s : l.var + shift ≠ w + shift := fun he => hlw (by omega)
              simp [hlu, hlw, hlp]
            · have hne_s : l.var ≠ w + shift := by omega
              simp [hlu, hlw, hlp, hne_s]
      have hsf : shiftPrefix shift ((q, w) :: rest) = (q, w + shift) :: shiftPrefix shift rest := rfl
      rw [hsf]
      cases q <;> simp only [evalPrefixAux, hstep]

private theorem evalPrefixAux_expand_split :
    ∀ (pre post : Prefix) (u shift : Nat) (M : List QClause) (a : QAssign),
      u ∉ prefixVars post →
      (∀ c ∈ M, ∀ l ∈ c, l.var < shift) →
      (∀ v ∈ prefixVars post, v < shift) →
      evalPrefixAux (pre ++ post ++ shiftPrefix shift post)
        (M.filterMap (substClauseBranch 0 (fun _ => false) u false) ++
         M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)) a =
      evalPrefixAux (pre ++ [(.univ, u)] ++ post) M a
  | [], post, u, shift, M, a, hu_nin, hlt_M, hlt_post => by
      simp only [List.nil_append]
      let M₀ := M.filterMap (substClauseBranch 0 (fun _ => false) u false)
      let M₁ := M.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars post)) u true)
      have h01 : ∀ c ∈ M₀, ∀ l ∈ c, l.var ∉ prefixVars (shiftPrefix shift post) := by
        intro c hc l hl hm
        obtain ⟨c0, hc0, hsub⟩ := List.mem_filterMap.mp hc
        dsimp only [substClauseBranch] at hsub; split at hsub
        · cases hsub
        · cases Option.some.inj hsub
          obtain ⟨l0, hl0f, hl_eq⟩ := List.mem_map.mp hl
          obtain ⟨hl0c, _⟩ := List.mem_filter.mp hl0f
          have hlt0 : l0.var < shift := hlt_M c0 hc0 l0 hl0c
          simp only [Bool.false_eq_true, ↓reduceIte] at hl_eq
          rw [← hl_eq] at hm
          rw [prefixVars_shiftPrefix] at hm
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hm
          omega
      have h10 : ∀ c ∈ M₁, ∀ l ∈ c, l.var ∉ prefixVars post := by
        intro c hc l hl hm
        obtain ⟨c0, hc0, hsub⟩ := List.mem_filterMap.mp hc
        dsimp only [substClauseBranch] at hsub; split at hsub
        · cases hsub
        · cases Option.some.inj hsub
          obtain ⟨l0, hl0f, hl_eq⟩ := List.mem_map.mp hl
          by_cases hp : l0.var ∈ prefixVars post
          · simp only [decide_eq_true hp, ↓reduceIte] at hl_eq
            have hltp := hlt_post l.var hm
            rw [← hl_eq] at hltp; dsimp only at hltp; omega
          · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte] at hl_eq
            rw [← hl_eq] at hm; exact hp hm
      rw [evalPrefixAux_disjoint_and post (shiftPrefix shift post) M₀ M₁ a h01 h10]
      have hL : evalPrefixAux post M₀ a = evalPrefixAux post M (updateAssign a u false) := by
        clear h01 h10
        induction post generalizing a with
        | nil => exact evalMatrix_filterMap_branch_false u M a
        | cons qv rest ih =>
            rcases qv with ⟨q, w⟩
            have hwn : w ≠ u := fun he => hu_nin (he ▸ List.mem_cons_self)
            have hrn : u ∉ prefixVars rest := fun hm => hu_nin (List.mem_cons_of_mem _ hm)
            have hF : updateAssign (updateAssign a w false) u false =
                updateAssign (updateAssign a u false) w false := by
              funext v
              by_cases hvw : v = w <;> by_cases hvu : v = u <;>
                simp [updateAssign, hvw, hvu, hwn, hwn.symm]
            have hT : updateAssign (updateAssign a w true) u false =
                updateAssign (updateAssign a u false) w true := by
              funext v
              by_cases hvw : v = w <;> by_cases hvu : v = u <;>
                simp [updateAssign, hvw, hvu, hwn, hwn.symm]
            have ih' : ∀ a', evalPrefixAux rest M₀ a' =
                evalPrefixAux rest M (updateAssign a' u false) := fun a' =>
              ih a' hrn (fun v hv => hlt_post v (List.mem_cons_of_mem _ hv))
            cases q <;> simp only [evalPrefixAux, ih', hF, hT]
      have hR : evalPrefixAux (shiftPrefix shift post) M₁ a =
          evalPrefixAux post M (updateAssign a u true) :=
        evalPrefixAux_branch_true shift post u hu_nin M hlt_M a
      rw [hL, hR]
      rfl
  | (q, w) :: rest, post, u, shift, M, a, hu_nin, hlt_M, hlt_post => by
      have ihF := evalPrefixAux_expand_split rest post u shift M (updateAssign a w false) hu_nin hlt_M hlt_post
      have ihT := evalPrefixAux_expand_split rest post u shift M (updateAssign a w true) hu_nin hlt_M hlt_post
      cases q <;> simpa only [List.cons_append, evalPrefixAux] using
        (by first | exact congrArg₂ (· || ·) ihF ihT | exact congrArg₂ (· && ·) ihF ihT)

/-- Exact semantic preservation for `expandUnivSinglePCNF`: for every closed `PCNF` `Φ` and
variable `u`, single-variable universal expansion preserves `evalPCNF Φ` identically. -/
theorem evalPCNF_expandUnivSinglePCNF (Φ : PCNF) (u : Nat) :
    evalPCNF (expandUnivSinglePCNF Φ u) = evalPCNF Φ := by
  dsimp only [evalPCNF, expandUnivSinglePCNF, expandUnivPrefix, expandUnivMatrix]
  split
  · rename_i hq
    have hqu : quantOf Φ.qprefix u = some .univ := beq_iff_eq.mp hq
    have hu_mem : u ∈ prefixVars Φ.qprefix := by
      by_contra hnin; rw [quantOf_eq_none_of_not_mem hnin] at hqu; cases hqu
    obtain ⟨q, hq', hP, _, hn2⟩ := splitPrefixAt_eq_of_mem u Φ.qprefix hu_mem Φ.wf_prefix
    rw [hq'] at hqu; cases Option.some.inj hqu
    have hlt_M : ∀ c ∈ Φ.matrix, ∀ l ∈ c, l.var < maxPrefixShift Φ.qprefix := fun c hc l hl =>
      lt_maxPrefixShift_of_mem (Φ.wf_matrix c hc l hl)
    have hlt_post : ∀ v ∈ prefixVars (splitPrefixAt u Φ.qprefix).2, v < maxPrefixShift Φ.qprefix :=
      fun v hv => lt_maxPrefixShift_of_mem (by
        conv_lhs => rw [hP]
        simp only [prefixVars, List.map_append, List.mem_append, List.append_assoc]
        exact Or.inr (Or.inr hv))
    conv_rhs => rw [hP]
    exact evalPrefixAux_expand_split (splitPrefixAt u Φ.qprefix).1 (splitPrefixAt u Φ.qprefix).2
      u (maxPrefixShift Φ.qprefix) Φ.matrix (fun _ => false) hn2 hlt_M hlt_post
  · rfl

/-- Sequential universal expansion `∀Exp*` over a list of universal variables `us`. -/
def expandUnivSeqPCNF (Φ : PCNF) : List Nat → PCNF
  | [] => Φ
  | u :: us => expandUnivSeqPCNF (expandUnivSinglePCNF Φ u) us

/-- Exact semantic preservation for sequential universal expansion `expandUnivSeqPCNF`. -/
theorem evalPCNF_expandUnivSeqPCNF (Φ : PCNF) (us : List Nat) :
    evalPCNF (expandUnivSeqPCNF Φ us) = evalPCNF Φ := by
  induction us generalizing Φ with
  | nil => rfl
  | cons u us ih => rw [expandUnivSeqPCNF, ih, evalPCNF_expandUnivSinglePCNF]

/-- Extract the list of all universal variables appearing in `P` in prefix order. -/
def prefixUnivVars : Prefix → List Nat
  | [] => []
  | (.univ, u) :: rest => u :: prefixUnivVars rest
  | (.exist, _) :: rest => prefixUnivVars rest

private theorem prefixUnivVars_append (P1 P2 : Prefix) :
    prefixUnivVars (P1 ++ P2) = prefixUnivVars P1 ++ prefixUnivVars P2 := by
  induction P1 with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨qx, vx⟩; cases qx <;> simp [prefixUnivVars, ih]

private theorem prefixUnivVars_shiftPrefix (s : Nat) (P : Prefix) :
    prefixUnivVars (shiftPrefix s P) = (prefixUnivVars P).map (· + s) := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨qx, vx⟩
      have hsf : shiftPrefix s ((qx, vx) :: xs) = (qx, vx + s) :: shiftPrefix s xs := rfl
      rw [hsf]
      cases qx <;> simp only [prefixUnivVars, List.map_cons, ih]

/-- Return the innermost (rightmost) universal variable in `P`, or `none` if `P` is purely
existential. -/
def findLastUniv : Prefix → Option Nat
  | [] => none
  | (q, v) :: rest =>
      match findLastUniv rest with
      | some w => some w
      | none => if q == .univ then some v else none

private theorem findLastUniv_eq_none_iff : ∀ P : Prefix,
    findLastUniv P = none ↔ prefixUnivVars P = []
  | [] => by simp [findLastUniv, prefixUnivVars]
  | (.univ, v) :: rest => by
      dsimp only [findLastUniv, prefixUnivVars]
      cases h : findLastUniv rest <;> simp
  | (.exist, v) :: rest => by
      dsimp only [findLastUniv, prefixUnivVars]
      cases h : findLastUniv rest
      · simp [(findLastUniv_eq_none_iff rest).mp h]
      · simp; intro he; rw [(findLastUniv_eq_none_iff rest).mpr he] at h; cases h

private theorem findLastUniv_spec : ∀ (P : Prefix) (u : Nat),
    (prefixVars P).Nodup → findLastUniv P = some u →
    quantOf P u = some .univ ∧ prefixUnivVars (splitPrefixAt u P).2 = []
  | [], _, _, h => by cases h
  | (q0, w) :: rest, u, hnd, h => by
      obtain ⟨hwn, hnd'⟩ := List.nodup_cons.mp hnd
      dsimp only [findLastUniv] at h
      cases hrest : findLastUniv rest with
      | some v =>
          rw [hrest] at h
          have hvu : v = u := Option.some.inj h
          subst hvu
          obtain ⟨hqv, hpost⟩ := findLastUniv_spec rest v hnd' hrest
          have hne_wu : w ≠ v := fun he => by
            apply hwn; rw [he]
            by_contra hnin; rw [quantOf_eq_none_of_not_mem hnin] at hqv; cases hqv
          have hbeq : (w == v) = false := beq_false_of_ne hne_wu
          refine ⟨by simpa only [quantOf, Ne.symm hne_wu, ↓reduceIte] using hqv, ?_⟩
          simpa only [splitPrefixAt, hbeq, Bool.false_eq_true, ↓reduceIte] using hpost
      | none =>
          rw [hrest] at h
          cases q0 with
          | exist => cases h
          | univ =>
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
              exact ⟨by simp [quantOf, h],
                by simpa [splitPrefixAt, h] using (findLastUniv_eq_none_iff rest).mp hrest⟩

/-- Sequence of innermost universal variables expanded to eliminate all universal quantifiers. -/
def expandAllUnivSeq : Nat → PCNF → List Nat
  | 0, _ => []
  | fuel + 1, Φ =>
      match findLastUniv Φ.qprefix with
      | none => []
      | some u => u :: expandAllUnivSeq fuel (expandUnivSinglePCNF Φ u)

/-- Expand **all** universal variables from innermost to outermost, producing an equivalent
purely existential `PCNF` (`prefixUnivVars = []`). -/
def expandAllUnivPCNF (Φ : PCNF) : PCNF :=
  expandUnivSeqPCNF Φ (expandAllUnivSeq (prefixUnivVars Φ.qprefix).length Φ)

private theorem expandAllUnivSeq_spec : ∀ (k : Nat) (Φ : PCNF),
    (prefixUnivVars Φ.qprefix).length ≤ k →
    prefixUnivVars (expandUnivSeqPCNF Φ (expandAllUnivSeq k Φ)).qprefix = []
  | 0, Φ, hk => by
      simp [expandAllUnivSeq, expandUnivSeqPCNF]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
  | fuel + 1, Φ, hk => by
      dsimp only [expandAllUnivSeq]
      cases hlast : findLastUniv Φ.qprefix with
      | none =>
          simp only [expandUnivSeqPCNF]
          exact (findLastUniv_eq_none_iff Φ.qprefix).mp hlast
      | some u =>
          dsimp only [expandUnivSeqPCNF]
          obtain ⟨hqu, hpost0⟩ := findLastUniv_spec Φ.qprefix u Φ.wf_prefix hlast
          have hu_mem : u ∈ prefixVars Φ.qprefix := by
            by_contra hnin; rw [quantOf_eq_none_of_not_mem hnin] at hqu; cases hqu
          obtain ⟨q, hq', hP, _, _⟩ := splitPrefixAt_eq_of_mem u Φ.qprefix hu_mem Φ.wf_prefix
          rw [hq'] at hqu; cases Option.some.inj hqu
          have hp_len : (prefixUnivVars Φ.qprefix).length =
              (prefixUnivVars (splitPrefixAt u Φ.qprefix).1).length + 1 := by
            conv_lhs => rw [hP]
            rw [prefixUnivVars_append, prefixUnivVars_append, hpost0]
            simp [prefixUnivVars]
          have hlen_next : (prefixUnivVars (expandUnivSinglePCNF Φ u).qprefix).length =
              (prefixUnivVars Φ.qprefix).length - 1 := by
            dsimp only [expandUnivSinglePCNF, expandUnivPrefix]
            simp only [beq_iff_eq.mpr hq', ↓reduceIte]
            rw [prefixUnivVars_append, prefixUnivVars_append,
              prefixUnivVars_shiftPrefix, hpost0, List.map_nil]
            simp; omega
          exact expandAllUnivSeq_spec fuel (expandUnivSinglePCNF Φ u) (by omega)

/-- Exact semantic preservation and universal-freeness for `expandAllUnivPCNF`. -/
theorem expandAllUnivPCNF_spec (Φ : PCNF) :
    evalPCNF (expandAllUnivPCNF Φ) = evalPCNF Φ ∧
    prefixUnivVars (expandAllUnivPCNF Φ).qprefix = [] :=
  ⟨evalPCNF_expandUnivSeqPCNF Φ _, expandAllUnivSeq_spec _ Φ (Nat.le_refl _)⟩

/-! ## Section 2: `QRAT + ∀Exp` Proof System (`QRATExpProof` & `InterleavedQRATExpProof`) -/

/-- Expansion-first `QRAT + ∀Exp` refutation of `Φ`: expand the universal sequence `expVars` via
`expandUnivSeqPCNF Φ expVars`, insert fresh existential extension variables (`extPrefix`), and
derive `[]` via `QRAT` (`qratRefutes`). -/
structure QRATExpProof (Φ : PCNF) where
  expVars : List Nat
  extPrefix : Prefix
  prefix_nodup : (prefixVars extPrefix).Nodup
  prefix_ext : isExistPrefixExt (expandUnivSeqPCNF Φ expVars).qprefix extPrefix = true
  steps : List QRATStep
  refutes : qratRefutes extPrefix (expandUnivSeqPCNF Φ expVars).matrix steps = true

/-- Step count of a `QRATExpProof` (total `QRAT` steps plus universal-expansion rounds). -/
def QRATExpProof.size {Φ : PCNF} (π : QRATExpProof Φ) : Nat :=
  π.steps.length + π.expVars.length

/-- Number of universal expansion steps performed by `π`. -/
def QRATExpProof.numExpansions {Φ : PCNF} (π : QRATExpProof Φ) : Nat :=
  π.expVars.length

/-- Every `ExtQRATProof Φ` embeds into `QRATExpProof Φ` with zero universal expansions and
identical size. -/
def ExtQRATProof.toQRATExp {Φ : PCNF} (π : ExtQRATProof Φ) : QRATExpProof Φ where
  expVars := []
  extPrefix := π.extPrefix
  prefix_nodup := π.prefix_nodup
  prefix_ext := π.prefix_ext
  steps := π.steps
  refutes := π.refutes

/-- **Unconditional Refutation Soundness of `QRAT + ∀Exp` (`qratExpProof_sound`):**
every valid `QRATExpProof Φ` refutation certifies `evalPCNF Φ = false`. -/
theorem qratExpProof_sound {Φ : PCNF} (π : QRATExpProof Φ) : evalPCNF Φ = false := by
  let πext : ExtQRATProof (expandUnivSeqPCNF Φ π.expVars) :=
    ⟨π.extPrefix, π.prefix_nodup, π.prefix_ext, π.steps, π.refutes⟩
  have h := extQRATProof_sound πext
  rwa [evalPCNF_expandUnivSeqPCNF] at h

/-- Constructive check that every literal in clause `C` references a variable in `prefixVars P`. -/
def clauseVarsInPrefix (P : Prefix) (C : QClause) : Bool :=
  C.all fun l => decide (l.var ∈ prefixVars P)

private theorem clauseVarsInPrefix_iff (P : Prefix) (C : QClause) :
    clauseVarsInPrefix P C = true ↔ ∀ l ∈ C, l.var ∈ prefixVars P := by
  simp [clauseVarsInPrefix, List.all_eq_true]

/-- Interleaved `QRAT + ∀Exp` proof step on `(P, F)`: either a `QRATStep` preserving matrix
well-formedness (`clauseVarsInPrefix`), an arbitrary fresh existential quantifier insertion, or
a single-variable universal expansion `∀Exp u`. -/
inductive InterleavedQRATExpStep where
  | qrat (s : QRATStep)
  | insertExist (pre post : Prefix) (zs : List Nat)
  | expandUniv (u : Nat)

private def qratStepWFBool (P : Prefix) : QRATStep → Bool
  | .atAdd C _ => clauseVarsInPrefix P C
  | .qratAdd C _ _ => clauseVarsInPrefix P C
  | _ => true

/-- Validity predicate for one `InterleavedQRATExpStep` relative to current prefix `P` and
matrix `F`. -/
def InterleavedQRATExpStep.apply (st : Prefix × List QClause) :
    InterleavedQRATExpStep → Option (Prefix × List QClause)
  | .qrat s =>
      if qratStepWFBool st.1 s then (QRATStep.apply st.1 st.2 s).map (st.1, ·) else none
  | .insertExist pre post zs =>
      if decide (st.1 = pre ++ post) && decide zs.Nodup &&
          zs.all (fun z => decide (z ∉ prefixVars st.1)) then
        some (padPrefix pre post zs, st.2)
      else none
  | .expandUniv u =>
      if quantOf st.1 u == some .univ then
        some (expandUnivPrefix st.1 u, expandUnivMatrix st.1 st.2 u)
      else none

/-- Execute a list of `InterleavedQRATExpStep`s starting from `(P, F)`. -/
def runInterleavedQRATExp (st : Prefix × List QClause) :
    List InterleavedQRATExpStep → Option (Prefix × List QClause)
  | [] => some st
  | s :: ss =>
      match s.apply st with
      | some st' => runInterleavedQRATExp st' ss
      | none => none

/-- General interleaved `QRAT + ∀Exp` refutation of `Φ`. -/
structure InterleavedQRATExpProof (Φ : PCNF) where
  steps : List InterleavedQRATExpStep
  refutes : ∃ st', runInterleavedQRATExp (Φ.qprefix, Φ.matrix) steps = some st' ∧ [] ∈ st'.2

private def qratStepWFCheck (P : Prefix) : QRATStep → Prop
  | .atAdd C _ => ∀ l ∈ C, l.var ∈ prefixVars P
  | .qratAdd C _ _ => ∀ l ∈ C, l.var ∈ prefixVars P
  | _ => True

private theorem qratStepWFCheck_of_wFBool {P : Prefix} {s : QRATStep}
    (h : qratStepWFBool P s = true) : qratStepWFCheck P s := by
  cases s with
  | atAdd C _ => exact (clauseVarsInPrefix_iff P C).mp h
  | qratAdd C _ _ => exact (clauseVarsInPrefix_iff P C).mp h
  | _ => trivial

private theorem qratStep_preserves_wf_matrix {P : Prefix} {F F' : List QClause} {s : QRATStep}
    (hwfF : ∀ c ∈ F, ∀ l ∈ c, l.var ∈ prefixVars P)
    (hwfC : qratStepWFCheck P s)
    (happ : QRATStep.apply P F s = some F') :
    ∀ c ∈ F', ∀ l ∈ c, l.var ∈ prefixVars P := by
  cases s with
  | atAdd C hs =>
      simp only [QRATStep.apply] at happ; split at happ
      · cases Option.some.inj happ
        intro c hc l hl
        rcases List.mem_append.mp hc with h1 | h2
        · exact hwfF c h1 l hl
        · rw [List.mem_singleton.mp h2] at hl; exact hwfC l hl
      · cases happ
  | qratAdd C k H =>
      simp only [QRATStep.apply] at happ; split at happ
      · cases Option.some.inj happ
        intro c hc l hl
        rcases List.mem_append.mp hc with h1 | h2
        · exact hwfF c h1 l hl
        · rw [List.mem_singleton.mp h2] at hl; exact hwfC l hl
      · cases happ
  | qratElim C k H =>
      simp only [QRATStep.apply] at happ; split at happ
      · cases Option.some.inj happ
        exact fun c hc l hl => hwfF c (mem_of_mem_erase hc) l hl
      · cases happ
  | qratUniv C k H =>
      simp only [QRATStep.apply] at happ; split at happ
      · rename_i hcond
        cases Option.some.inj happ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hCin := hcond.1.1.1
        intro c hc l hl
        rcases List.mem_append.mp hc with h1 | h2
        · exact hwfF c h1 l hl
        · rw [List.mem_singleton.mp h2] at hl
          exact hwfF C hCin l (mem_reduceLit.mp hl).1
      · cases happ
  | univRed C k =>
      simp only [QRATStep.apply] at happ; split at happ
      · rename_i hcond
        cases Option.some.inj happ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hCin := hcond.1.1.1
        intro c hc l hl
        rcases List.mem_append.mp hc with h1 | h2
        · exact hwfF c h1 l hl
        · rw [List.mem_singleton.mp h2] at hl
          exact hwfF C hCin l (mem_reduceLit.mp hl).1
      · cases happ
  | delete C =>
      simp only [QRATStep.apply] at happ; cases Option.some.inj happ
      exact fun c hc l hl => hwfF c (mem_of_mem_erase hc) l hl

/-- Stepwise soundness of `InterleavedQRATExpStep` preserving prefix well-formedness and
`SkolemModel`. -/
theorem interleavedQRATExpStep_preserves_sat {st st' : Prefix × List QClause}
    {s : InterleavedQRATExpStep}
    (hnd : (prefixVars st.1).Nodup)
    (hwf : ∀ c ∈ st.2, ∀ l ∈ c, l.var ∈ prefixVars st.1)
    (happ : s.apply st = some st') :
    (prefixVars st'.1).Nodup ∧
    (∀ c ∈ st'.2, ∀ l ∈ c, l.var ∈ prefixVars st'.1) ∧
    (SkolemModel st.1 st.2 → SkolemModel st'.1 st'.2) := by
  cases s with
  | qrat qs =>
      dsimp only [InterleavedQRATExpStep.apply] at happ
      split at happ
      · rename_i hwc
        cases hqapp : QRATStep.apply st.1 st.2 qs with
        | none => rw [hqapp] at happ; cases happ
        | some F' =>
            rw [hqapp] at happ; cases Option.some.inj happ
            exact ⟨hnd, qratStep_preserves_wf_matrix hwf (qratStepWFCheck_of_wFBool hwc) hqapp,
              fun hsk => qrat_step_preserves_sat hqapp hsk⟩
      · cases happ
  | insertExist pre post zs =>
      dsimp only [InterleavedQRATExpStep.apply] at happ
      split at happ
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        cases Option.some.inj happ
        let Ψ := padPCNF ⟨st.1, st.2, hnd, hwf⟩ pre post zs hcond.1.1 hcond.1.2
          (fun z hz => hcond.2 z hz)
        refine ⟨Ψ.wf_prefix, Ψ.wf_matrix, fun hsk => ?_⟩
        have horig : evalPCNF (⟨st.1, st.2, hnd, hwf⟩ : PCNF) = true :=
          (skolemModel_iff_evalPCNF ⟨st.1, st.2, hnd, hwf⟩).mp hsk
        have hnew : evalPCNF Ψ = true := by
          dsimp only [evalPCNF, Ψ, padPCNF]
          rw [evalPrefixAux_padPrefix pre post st.2 zs
            (fun z hz c hc k hk he => hcond.2 z hz (he ▸ hwf c hc k hk))]
          dsimp only [evalPCNF] at horig
          rwa [← hcond.1.1]
        exact (skolemModel_iff_evalPCNF Ψ).mpr hnew
      · cases happ
  | expandUniv u =>
      dsimp only [InterleavedQRATExpStep.apply] at happ
      split at happ
      · cases Option.some.inj happ
        let Φ₀ : PCNF := ⟨st.1, st.2, hnd, hwf⟩
        let Φ₁ := expandUnivSinglePCNF Φ₀ u
        refine ⟨Φ₁.wf_prefix, Φ₁.wf_matrix, fun hsk => ?_⟩
        have horig : evalPCNF Φ₀ = true := (skolemModel_iff_evalPCNF Φ₀).mp hsk
        have hnew : evalPCNF Φ₁ = true := by rw [evalPCNF_expandUnivSinglePCNF]; exact horig
        exact (skolemModel_iff_evalPCNF Φ₁).mpr hnew
      · cases happ

/-- **Unconditional Soundness of Interleaved `QRAT + ∀Exp` (`interleavedQRATExpProof_sound`):**
every valid `InterleavedQRATExpProof Φ` certifies `evalPCNF Φ = false`. -/
theorem interleavedQRATExpProof_sound {Φ : PCNF} (π : InterleavedQRATExpProof Φ) :
    evalPCNF Φ = false := by
  obtain ⟨st', hrun, hnil⟩ := π.refutes
  cases h : evalPCNF Φ with
  | false => rfl
  | true =>
      exfalso
      have hgo : ∀ (ss : List InterleavedQRATExpStep) (st st' : Prefix × List QClause),
          (prefixVars st.1).Nodup → (∀ c ∈ st.2, ∀ l ∈ c, l.var ∈ prefixVars st.1) →
          runInterleavedQRATExp st ss = some st' → SkolemModel st.1 st.2 →
          SkolemModel st'.1 st'.2 := by
        intro ss
        induction ss with
        | nil => intro st st' _ _ h0 hsk; simp [runInterleavedQRATExp] at h0; exact h0 ▸ hsk
        | cons s ss ih =>
            intro st st' hnd hwf hr hsk
            dsimp only [runInterleavedQRATExp] at hr
            cases ha : s.apply st with
            | none => rw [ha] at hr; cases hr
            | some st1 =>
                rw [ha] at hr
                obtain ⟨hnd1, hwf1, hstep⟩ := interleavedQRATExpStep_preserves_sat hnd hwf ha
                exact ih st1 st' hnd1 hwf1 hr (hstep hsk)
      have hsk_end := hgo π.steps (Φ.qprefix, Φ.matrix) st' Φ.wf_prefix Φ.wf_matrix hrun
        ((skolemModel_iff_evalPCNF Φ).mpr h)
      exact not_skolemModel_of_nil_mem hnil hsk_end

/-- **Completeness of `QRAT + ∀Exp` (`qratExpProof_complete`):** every false `PCNF` `Φ` admits an
explicit `QRATExpProof Φ` obtained by expanding all universal variables and refuting the
resulting propositional matrix via `stdPFormRules_complete` + `qratOfQEF`. -/
theorem qratExpProof_complete {Φ : PCNF} (hfalse : evalPCNF Φ = false) :
    Nonempty (QRATExpProof Φ) := by
  let us := expandAllUnivSeq (prefixUnivVars Φ.qprefix).length Φ
  let Ψ := expandUnivSeqPCNF Φ us
  have hspec := expandAllUnivPCNF_spec Φ
  have hΨ_eval : evalPCNF Ψ = false := hspec.1 ▸ hfalse
  have hΨ_pure : prefixUnivVars Ψ.qprefix = [] := hspec.2
  have hunsat : ∀ ρ : Nat → Bool, (∀ h ∈ pcnfMatrixPForms Ψ, h.eval ρ = true) →
      PForm.bot.eval ρ = true := by
    intro ρ hhyps
    exfalso
    have hm : evalMatrix Ψ.matrix ρ = true := (pcnfMatrixPForms_eval_iff Ψ ρ).mp hhyps
    have hev_t : ∀ (P : Prefix) (M : List QClause) (a : QAssign),
        prefixUnivVars P = [] → evalMatrix M (fun v => if v ∈ prefixVars P then ρ v else a v) = true →
        evalPrefixAux P M a = true := by
      intro P M a hp hme
      induction P generalizing a with
      | nil => simpa [prefixVars, evalPrefixAux] using hme
      | cons qv rest ih =>
          rcases qv with ⟨q, v⟩
          cases q with
          | univ => simp [prefixUnivVars] at hp
          | exist =>
              simp only [prefixUnivVars] at hp
              simp only [evalPrefixAux, Bool.or_eq_true]
              cases hrv : ρ v with
              | false =>
                  left; apply ih (updateAssign a v false) hp
                  convert hme using 1; apply evalMatrix_congr
                  intro c hc l hl
                  by_cases hlv : l.var = v
                  · subst hlv; simp [updateAssign_self, hrv, prefixVars]
                  · by_cases hlr : l.var ∈ prefixVars rest
                    · simp [hlr, prefixVars, hlv]
                    · simp [hlr, prefixVars, hlv]
              | true =>
                  right; apply ih (updateAssign a v true) hp
                  convert hme using 1; apply evalMatrix_congr
                  intro c hc l hl
                  by_cases hlv : l.var = v
                  · subst hlv; simp [updateAssign_self, hrv, prefixVars]
                  · by_cases hlr : l.var ∈ prefixVars rest
                    · simp [hlr, prefixVars, hlv]
                    · simp [hlr, prefixVars, hlv]
    have htrue : evalPCNF Ψ = true := hev_t Ψ.qprefix Ψ.matrix (fun _ => false) hΨ_pure (by
      convert hm using 1; apply evalMatrix_congr
      intro c hc l hl; simp [Ψ.wf_matrix c hc l hl])
    rw [htrue] at hΨ_eval; cases hΨ_eval
  let d : GenFregeDeriv stdPFormRules (pcnfMatrixPForms Ψ) PForm.bot :=
    fDerivToGenFrege (fDeriv_complete hunsat)
  let qsteps : List QEFStep := d.steps.map QEFStep.prop
  let base := max (pcnfVarBound Ψ)
    (qsteps.foldr (fun s acc => max (s.formula.maxVarSucc) acc) 0)
  have hsteps_ne : qsteps ≠ [] := by simp [qsteps, d.nonempty]
  have hsteps_valid : qefStepsValid Ψ base [] [] qsteps = true := by
    have hgo : ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
        genFregeStepsValid (pcnfMatrixPForms Ψ) stdPFormRules prev ss = true →
        (∀ s ∈ ss, (s.formula stdPFormRules).maxVarSucc ≤ base) →
        qefStepsValid Ψ base [] prev (ss.map QEFStep.prop) = true := by
      intro ss
      induction ss with
      | nil => intro _ _ _; rfl
      | cons s ss ih =>
          intro prev hv hmx
          simp only [genFregeStepsValid, Bool.and_eq_true] at hv
          simp only [List.map_cons, qefStepsValid, QEFStep.isValid, pefExtHyps, List.nil_append,
            List.length_nil, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hv.1, hmx s List.mem_cons_self⟩, ?_⟩
          exact ih (prev ++ [s.formula stdPFormRules]) hv.2 fun s' hs' =>
            hmx s' (List.mem_cons_of_mem _ hs')
    apply hgo d.steps ([] : List pformLang.Form) d.valid
    intro s hs
    have hmem : QEFStep.prop s ∈ qsteps := List.mem_map_of_mem hs
    have hle_foldr : ∀ (xs : List QEFStep) {st : QEFStep}, st ∈ xs →
        st.formula.maxVarSucc ≤ xs.foldr (fun q acc => max q.formula.maxVarSucc acc) 0 := by
      intro xs st hm
      induction xs with
      | nil => cases hm
      | cons hd tl ih =>
          rcases List.mem_cons.mp hm with rfl | hr
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)
    exact Nat.le_trans (hle_foldr qsteps hmem) (Nat.le_max_right _ _)
  let πqef : QEFProof Ψ :=
    { base := base
      base_ge := Nat.le_max_left _ _
      defs := []
      extValid := trivial
      steps := qsteps
      valid := hsteps_valid
      nonempty := hsteps_ne
      last_bot := by
        have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
        have hlt : d.steps.length - 1 < d.steps.length := Nat.sub_lt hpos Nat.one_pos
        have h1 := d.last_eq
        have hrun : genFregeRun stdPFormRules ([] : List pformLang.Form) d.steps =
            d.steps.map (·.formula stdPFormRules) := by
          clear * -
          suffices h : ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
              genFregeRun stdPFormRules prev ss = prev ++ ss.map (·.formula stdPFormRules) from
            h d.steps []
          intro ss; induction ss with
          | nil => intro prev; exact (List.append_nil prev).symm
          | cons s' ss' ih' =>
              intro prev
              rw [genFregeRun.eq_def]
              dsimp only
              rw [ih' (prev ++ [s'.formula stdPFormRules]), List.map_cons,
                List.append_assoc, List.singleton_append]
        rw [hrun, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at h1
        rw [List.getLast_eq_getElem]
        simp only [qsteps, List.length_map, List.getElem_map, QEFStep.formula]
        exact h1 }
  let πext := qratOfQEF πqef
  exact ⟨⟨us, πext.extPrefix, πext.prefix_nodup, πext.prefix_ext, πext.steps, πext.refutes⟩⟩

/-! ## Section 3: Single-Variable Expansion Breaks `EF` Feasible Interpolation -/

/-- Translate a `SplitCNF nA nB nZ` clause to a `QClause`. -/
def splitToQClause {m : Nat} (c : PigeonholeTreeResolution.Clause m) : QClause :=
  c.map fun lt => ⟨lt.var.val, lt.sign⟩

/-- Propositional `PForm` hypotheses corresponding to `S.toCNF`. -/
def splitCNFPForms {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : List PForm :=
  S.toCNF.map fun c => qClauseToPForm (splitToQClause c)

private theorem splitCNFPForms_maxVarSucc_le {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ h ∈ splitCNFPForms S, h.maxVarSucc ≤ nA + nB + nZ := by
  intro h hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  refine maxVarSucc_qClauseToPForm_le _ fun l hl => ?_
  obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hl
  exact lt.var.isLt

/-- Syntactic variable renaming `ren : Nat → Nat` lifted over `PForm`. -/
def pformRename (ren : Nat → Nat) (φ : PForm) : PForm :=
  φ.subst (fun v => PForm.var (ren v))

@[simp] private theorem pformRename_formSize (ren : Nat → Nat) (φ : PForm) :
    (pformRename ren φ).formSize = φ.formSize := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih1 ih2 =>
      simp only [pformRename] at ih1 ih2 ⊢
      simp only [PForm.subst, PForm.formSize, ih1, ih2]

private theorem pformRename_subst (ren : Nat → Nat) (σ : Nat → PForm) (φ : PForm) :
    pformRename ren (φ.subst σ) = φ.subst (fun v => pformRename ren (σ v)) := by
  dsimp only [pformRename]
  rw [PForm.subst_comp]

private theorem pformRename_maxVarSucc_le (ren : Nat → Nat) {M : Nat} :
    ∀ (φ : PForm), (∀ v, φ.occursIn v = true → ren v < M) →
      (pformRename ren φ).maxVarSucc ≤ M
  | .var v, h => by
      have hv := h v (decide_eq_true rfl)
      simp only [pformRename, PForm.subst, PForm.maxVarSucc]; omega
  | .bot, _ => by simp [pformRename, PForm.subst, PForm.maxVarSucc]
  | .imp α β, h => by
      have ha : (pformRename ren α).maxVarSucc ≤ M :=
        pformRename_maxVarSucc_le ren α fun v hv =>
          h v (by simp [PForm.occursIn, hv])
      have hb : (pformRename ren β).maxVarSucc ≤ M :=
        pformRename_maxVarSucc_le ren β fun v hv =>
          h v (by simp [PForm.occursIn, hv])
      simp only [pformRename, PForm.subst, PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨ha, hb⟩

/-- Clamping + renaming substitution: maps `v < N` to `var (ren v)` and `v ≥ N` to `⊥`. -/
def clampRenameSubst (N : Nat) (ren : Nat → Nat) (v : Nat) : PForm :=
  if v < N then PForm.var (ren v) else PForm.bot

@[simp] private theorem formSize_subst_clampRename (N : Nat) (ren : Nat → Nat) (φ : PForm) :
    (φ.subst (clampRenameSubst N ren)).formSize = φ.formSize := by
  induction φ with
  | var v => simp only [PForm.subst, clampRenameSubst]; split <;> rfl
  | bot => rfl
  | imp α β ih1 ih2 => simp [PForm.subst, PForm.formSize, ih1, ih2]

private theorem maxVarSucc_subst_clampRename_le (N : Nat) (ren : Nat → Nat) {M : Nat}
    (hM : ∀ v < N, ren v < M) :
    ∀ (φ : PForm), (φ.subst (clampRenameSubst N ren)).maxVarSucc ≤ M
  | .var v => by
      dsimp only [PForm.subst, clampRenameSubst]
      split
      · rename_i hlt; have := hM v hlt; simp only [PForm.maxVarSucc]; omega
      · simp [PForm.maxVarSucc]
  | .bot => by simp [PForm.subst, PForm.maxVarSucc]
  | .imp α β => by
      simp only [PForm.subst, PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨maxVarSucc_subst_clampRename_le N ren hM α,
        maxVarSucc_subst_clampRename_le N ren hM β⟩

private theorem subst_clampRename_eq_rename_of_le (N : Nat) (ren : Nat → Nat) :
    ∀ {φ : PForm}, φ.maxVarSucc ≤ N → φ.subst (clampRenameSubst N ren) = pformRename ren φ
  | .var v, h => by
      simp only [PForm.maxVarSucc] at h
      have hlt : v < N := by omega
      simp [PForm.subst, clampRenameSubst, pformRename, hlt]
  | .bot, _ => rfl
  | .imp α β, h => by
      simp only [PForm.maxVarSucc, Nat.max_le] at h
      simp [PForm.subst, pformRename,
        subst_clampRename_eq_rename_of_le N ren h.1,
        subst_clampRename_eq_rename_of_le N ren h.2]

/-- Lift arbitrary `PForm` substitution `σ : Nat → pformLang.Form` across a `GenFregeStep pformLang`. -/
def genFregeStepSubst (σ : Nat → pformLang.Form) :
    GenFregeStep pformLang → GenFregeStep pformLang
  | .hyp φ => .hyp (pformLang.subst σ φ)
  | .rule idx ps τ => .rule idx ps (fun v => pformLang.subst σ (τ v))

private theorem genFregeStepSubst_formula (σ : Nat → PForm) (s : GenFregeStep pformLang) :
    (genFregeStepSubst σ s).formula stdPFormRules =
      (s.formula stdPFormRules).subst σ := by
  cases s with
  | hyp _ => rfl
  | rule idx ps τ =>
      dsimp only [genFregeStepSubst, GenFregeStep.formula]
      split
      · exact (PForm.subst_comp τ σ _).symm
      · rfl

private theorem genFregeRun_map_subst (σ : Nat → PForm) :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeRun stdPFormRules (prev.map (pformLang.subst σ)) (ss.map (genFregeStepSubst σ)) =
      (genFregeRun stdPFormRules prev ss).map (pformLang.subst σ)
  | [], _ => rfl
  | s :: ss, prev => by
      rw [List.map_cons, genFregeRun]
      have h1 : (prev.map (pformLang.subst σ)) ++ [(genFregeStepSubst σ s).formula stdPFormRules] =
          (prev ++ [s.formula stdPFormRules]).map (pformLang.subst σ) := by
        have hf : (genFregeStepSubst σ s).formula stdPFormRules =
            pformLang.subst σ (s.formula stdPFormRules) := genFregeStepSubst_formula σ s
        rw [hf, List.map_append, List.map_singleton]
      rw [h1]
      exact genFregeRun_map_subst σ ss (prev ++ [s.formula stdPFormRules])

private theorem genFregeStepsValid_map_subst (σ : Nat → PForm)
    (hyps : List pformLang.Form) :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeStepsValid hyps stdPFormRules prev ss = true →
      genFregeStepsValid (hyps.map (pformLang.subst σ)) stdPFormRules
        (prev.map (pformLang.subst σ)) (ss.map (genFregeStepSubst σ)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hval => by
      simp only [List.map_cons, genFregeStepsValid, Bool.and_eq_true] at hval ⊢
      have hs : (genFregeStepSubst σ s).isValid (hyps.map (pformLang.subst σ)) stdPFormRules
          (prev.map (pformLang.subst σ)) = true := by
        cases s with
        | hyp φ =>
            simp only [GenFregeStep.isValid, genFregeStepSubst, decide_eq_true_eq] at hval ⊢
            exact List.mem_map_of_mem hval.1
        | rule idx ps τ =>
            dsimp only [GenFregeStep.isValid, genFregeStepSubst] at hval ⊢
            by_cases hlt : idx < stdPFormRules.length
            · simp only [hlt, ↓reduceDIte] at hval ⊢
              have hv := hval.1
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
              refine ⟨hv.1, ?_⟩
              intro ⟨pi, p⟩ hzp
              have horig := hv.2 (pi, p) hzp
              have hpi_lt : pi < prev.length := horig.1
              have hpi_eq : prev.getD pi pformLang.botForm = pformLang.subst τ p := horig.2
              have hlen_lt : pi < (prev.map (pformLang.subst σ)).length := by
                rw [List.length_map]; exact hpi_lt
              have hget_m : (prev.map (pformLang.subst σ)).getD pi pformLang.botForm =
                  pformLang.subst σ (prev.getD pi pformLang.botForm) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hpi_lt, Option.map_some, Option.getD_some,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi_lt, Option.getD_some]
              refine ⟨hlen_lt, ?_⟩
              dsimp only
              rw [hget_m, hpi_eq]
              exact PForm.subst_comp τ σ p
            · simp only [hlt, ↓reduceDIte] at hval
              cases hval.1
      refine ⟨hs, ?_⟩
      have hrun1 : (prev.map (pformLang.subst σ)) ++ [(genFregeStepSubst σ s).formula stdPFormRules] =
          (prev ++ [s.formula stdPFormRules]).map (pformLang.subst σ) := by
        have hf : (genFregeStepSubst σ s).formula stdPFormRules =
            pformLang.subst σ (s.formula stdPFormRules) := genFregeStepSubst_formula σ s
        rw [List.map_append, List.map_singleton, hf]
      rw [hrun1]
      exact genFregeStepsValid_map_subst σ hyps ss (prev ++ [s.formula stdPFormRules]) hval.2

private theorem genFregeStepsValid_mono_hyps {hyps₁ hyps₂ : List pformLang.Form}
    (hsub : ∀ h ∈ hyps₁, h ∈ hyps₂) :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeStepsValid hyps₁ stdPFormRules prev ss = true →
      genFregeStepsValid hyps₂ stdPFormRules prev ss = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, genFregeStepsValid_mono_hyps hsub ss _ hv.2⟩
      cases s with
      | hyp φ =>
          simp only [GenFregeStep.isValid, decide_eq_true_eq] at hv ⊢
          exact hsub φ hv.1
      | rule _ _ _ => exact hv.1

private theorem pefExtHyps_maxVarSucc_le :
    ∀ (base : Nat) (defs : List PForm),
      pefExtValid base defs →
      ∀ h ∈ pefExtHyps base defs, h.maxVarSucc ≤ base + defs.length
  | _, [], _, _, hm => by cases hm
  | base, D :: rest, hval, h, hm => by
      rcases hval with ⟨hD, hrest⟩
      rcases List.mem_cons.mp hm with rfl | hr
      · simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, List.length_cons]
        have hm0 : ∀ a b : Nat, a ≤ base → b ≤ base → max a b ≤ base + (rest.length + 1) :=
          fun a b ha hb => Nat.le_trans (Nat.max_le.mpr ⟨ha, hb⟩) (Nat.le_add_right _ _)
        omega
      · have ih := pefExtHyps_maxVarSucc_le (base + 1) rest hrest h hr
        simp only [List.length_cons]
        omega

private theorem pformRename_iff (ren : Nat → Nat) (a b : PForm) :
    pformRename ren (a.iff b) = (pformRename ren a).iff (pformRename ren b) := by
  simp [pformRename, PForm.iff, PForm.and, PForm.neg, PForm.subst]

private theorem pefExtHyps_map_rename (ren : Nat → Nat) :
    ∀ (base baseNew : Nat) (defs : List PForm),
      (∀ j < defs.length, ren (base + j) = baseNew + j) →
      (pefExtHyps base defs).map (pformRename ren) =
        pefExtHyps baseNew (defs.map (pformRename ren))
  | _, _, [], _ => rfl
  | base, baseNew, D :: rest, hren => by
      simp only [pefExtHyps, List.map_cons]
      have h0 := hren 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero] at h0
      have hhd : pformRename ren ((PForm.var base).iff D) =
          (PForm.var baseNew).iff (pformRename ren D) := by
        rw [pformRename_iff]
        change (PForm.var (ren base)).iff (pformRename ren D) = _
        rw [h0]
      rw [hhd, pefExtHyps_map_rename ren (base + 1) (baseNew + 1) rest fun j hj => ?_]
      have hs := hren (j + 1) (Nat.succ_lt_succ hj)
      rw [Nat.add_comm j 1, ← Nat.add_assoc] at hs
      omega

private theorem splitPrefixAt_append_eq {P1 P2 : Prefix} {q : Quant} {u : Nat}
    (h1 : u ∉ prefixVars P1) :
    splitPrefixAt u (P1 ++ [(q, u)] ++ P2) = (P1, P2) := by
  induction P1 with
  | nil => simp [splitPrefixAt]
  | cons qv rest ih =>
      have hne : (qv.2 == u) = false := beq_false_of_ne fun he => h1 (he ▸ List.mem_cons_self)
      simp only [List.cons_append, splitPrefixAt, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih fun hm => h1 (List.mem_cons_of_mem _ hm)]

private theorem quantOf_append_mid {P1 P2 : Prefix} {u : Nat} (q : Quant)
    (h1 : u ∉ prefixVars P1) :
    quantOf (P1 ++ [(q, u)] ++ P2) u = some q := by
  induction P1 with
  | nil => simp [quantOf]
  | cons qv rest ih =>
      have hne : u ≠ qv.2 := fun he => h1 (he ▸ List.mem_cons_self)
      simp only [List.cons_append, quantOf, hne, ↓reduceIte]
      exact ih fun hm => h1 (List.mem_cons_of_mem _ hm)

private def splitExpRenameVar (nA nB nZ shift piBase baseNew v : Nat) : Nat :=
  if v < piBase then
    if v < nA then v + shift
    else if v < nA + nB + nZ then v
    else 0
  else baseNew + (v - piBase)

private theorem pformRename_qLit (ren : Nat → Nat) (l : QLit) :
    pformRename ren (qLitToPForm l) = qLitToPForm ⟨ren l.var, l.sign⟩ := by
  dsimp only [qLitToPForm, pformRename]
  cases l.sign <;> simp [PForm.subst, PForm.neg]

private theorem pformRename_qClause (ren : Nat → Nat) (c : QClause) :
    pformRename ren (qClauseToPForm c) =
      qClauseToPForm (c.map fun l => ⟨ren l.var, l.sign⟩) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      change pformRename ren ((qLitToPForm l).or (qClauseToPForm ls)) = _
      have hor : ∀ α β : PForm, pformRename ren (PForm.or α β) =
          PForm.or (pformRename ren α) (pformRename ren β) := fun _ _ => rfl
      rw [hor, pformRename_qLit, ih]
      rfl

private theorem listFormSize_map_subst_eq (σ : Nat → PForm)
    (hsz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize) :
    ∀ (xs : List PForm), PForm.listFormSize (xs.map (·.subst σ)) = PForm.listFormSize xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, PForm.listFormSize, List.map_cons, List.sum_cons, hsz x]
      exact congrArg (x.formSize + ·) (listFormSize_map_subst_eq σ hsz xs)

private theorem foldl_add_formSize_map (σ : Nat → PForm)
    (hsz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize) :
    ∀ (xs : List PForm) (acc : Nat),
      (xs.map (·.subst σ)).foldl (fun a φ => a + φ.formSize) acc =
      xs.foldl (fun a φ => a + φ.formSize) acc
  | [], _ => rfl
  | x :: xs, acc => by
      simp only [List.map_cons, List.foldl_cons, hsz x]
      exact foldl_add_formSize_map σ hsz xs (acc + x.formSize)

private theorem foldl_add_formSize_eq_sum (acc : Nat) :
    ∀ (xs : List PForm),
      xs.foldl (fun a φ => a + φ.formSize) acc = acc + (xs.map PForm.formSize).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_formSize_eq_sum (acc + x.formSize) xs]
      omega

private theorem genFregeRun_eq_append_map_form (rules : List (GenFregeRule pformLang)) :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeRun rules prev ss = prev ++ ss.map (·.formula rules)
  | [], prev => (List.append_nil prev).symm
  | s :: ss, prev => by
      rw [genFregeRun.eq_def]
      dsimp only
      rw [genFregeRun_eq_append_map_form rules ss (prev ++ [s.formula rules]),
        List.map_cons, List.append_assoc, List.singleton_append]

private theorem mem_splitToQClause_lt {m : Nat} {c : PigeonholeTreeResolution.Clause m}
    {l : QLit} (hl : l ∈ splitToQClause c) : l.var < m := by
  obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hl
  exact lt.var.isLt

private theorem foldl_qefFormula_subst_eq (σ : Nat → PForm)
    (hsz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize)
    (ss : List (GenFregeStep pformLang)) :
    (((ss.map (genFregeStepSubst σ)).map QEFStep.prop).map QEFStep.formula).foldl
        (fun acc (φ : PForm) => acc + φ.formSize) 0 =
      langListFormSize (L := pformLang) (genFregeRun stdPFormRules [] ss) := by
  have hrun : genFregeRun stdPFormRules [] ss = ss.map (GenFregeStep.formula stdPFormRules) := by
    rw [genFregeRun_eq_append_map_form, List.nil_append]
  have hgen : ∀ (ts : List (GenFregeStep pformLang)) (acc : Nat),
      (((ts.map (genFregeStepSubst σ)).map QEFStep.prop).map QEFStep.formula).foldl
          (fun a (φ : PForm) => a + φ.formSize) acc =
        acc + ((ts.map (GenFregeStep.formula stdPFormRules)).map PForm.formSize).sum := by
    intro ts
    induction ts with
    | nil => intro acc; rfl
    | cons t ts ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        change ((((ts.map (genFregeStepSubst σ)).map QEFStep.prop).map QEFStep.formula).foldl
            (fun a (φ : PForm) => a + φ.formSize)
            (acc + ((genFregeStepSubst σ t).formula stdPFormRules).formSize)) =
          acc + (((t.formula stdPFormRules).formSize) +
            ((ts.map (GenFregeStep.formula stdPFormRules)).map PForm.formSize).sum)
        have hf : ((genFregeStepSubst σ t).formula stdPFormRules : PForm) =
            (t.formula stdPFormRules).subst σ := genFregeStepSubst_formula σ t
        have hsz_t : ((t.formula stdPFormRules : PForm).subst σ).formSize =
            (t.formula stdPFormRules : PForm).formSize := hsz _
        rw [hf, hsz_t, ih, Nat.add_assoc]
  have h0 := hgen ss 0
  rw [Nat.zero_add] at h0
  rw [h0, hrun]
  rfl

private theorem pefExtValid_maxVarSucc_getElem_qexp : ∀ (base : Nat) (defs : List PForm),
    pefExtValid base defs → ∀ (j : Nat) (hj : j < defs.length),
      (defs[j]'hj).maxVarSucc ≤ base + j
  | _, [], _, _, hj => by cases hj
  | base, _ :: _, hval, 0, _ => hval.1
  | base, _ :: rest, hval, j + 1, hj => by
      have h := pefExtValid_maxVarSucc_getElem_qexp (base + 1) rest hval.2 j
        (Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem lt_of_mem_qClauseToPForm_maxVarSucc_le :
    ∀ {c : QClause} {N : Nat}, (qClauseToPForm c).maxVarSucc ≤ N → ∀ l ∈ c, l.var < N
  | [], _, _, _, hl => by cases hl
  | a :: ls, N, hle, l, hl => by
      simp only [qClauseToPForm, PForm.or, PForm.neg, PForm.maxVarSucc, maxVarSucc_qLitToPForm] at hle
      rcases List.mem_cons.mp hl with rfl | hls
      · omega
      · exact lt_of_mem_qClauseToPForm_maxVarSucc_le (by omega) l hls

private theorem pefExtValid_of_getElem_qexp : ∀ (base : Nat) (defs : List PForm),
    (∀ (j : Nat) (hj : j < defs.length), (defs[j]'hj).maxVarSucc ≤ base + j) →
    pefExtValid base defs
  | _, [], _ => trivial
  | base, D :: rest, h =>
      ⟨by have h0 := h 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero, List.getElem_cons_zero] using h0,
       pefExtValid_of_getElem_qexp (base + 1) rest fun j hj => by
         have hj' := h (j + 1) (Nat.succ_lt_succ hj)
         simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using hj'⟩

/-- Translate an arbitrary Extended Frege (`PEFDeriv (splitCNFPForms S) .bot`) refutation of
`S.toCNF` into a **1-expansion** `QRATExpProof (splitToSigma3PCNF S)` (`expVars = [nA + nB + nZ]`)
of quadratic size `≤ 16 * (π.proofSize + 1) ^ 2 + 1`. -/
theorem splitCNF_pefDeriv_to_oneExp_qrat {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : PEFDeriv (splitCNFPForms S) PForm.bot) :
    ∃ πq : QRATExpProof (splitToSigma3PCNF S),
      πq.expVars = [nA + nB + nZ] ∧
      πq.size ≤ 16 * (π.proofSize + 1) ^ 2 + 1 := by
  let u := nA + nB + nZ
  let Φ := splitToSigma3PCNF S
  let Ψ := expandUnivSinglePCNF Φ u
  let shift := maxPrefixShift Φ.qprefix
  let Ppre := (List.range nZ).map fun i => (Quant.exist, nA + nB + i)
  let Ppost := (List.range (nA + nB)).map (Quant.exist, ·)
  have hΦ_pre : Φ.qprefix = Ppre ++ [(.univ, u)] ++ Ppost := rfl
  have hu_not_pre : u ∉ prefixVars Ppre := by
    simp only [Ppre, prefixVars, List.map_map, Function.comp_def, List.mem_map]
    rintro ⟨i, hi, heq⟩; have := List.mem_range.mp hi; omega
  have hsplit : splitPrefixAt u Φ.qprefix = (Ppre, Ppost) := by
    rw [hΦ_pre]; exact splitPrefixAt_append_eq hu_not_pre
  have hq_u : quantOf Φ.qprefix u = some .univ := by
    rw [hΦ_pre]; exact quantOf_append_mid .univ hu_not_pre
  have hpost_vars : ∀ v, v ∈ prefixVars Ppost ↔ v < nA + nB := by
    intro v; simp [Ppost, prefixVars, List.mem_range]
  have hpre_vars : ∀ v, nA + nB ≤ v → v < u → v ∈ prefixVars Ppre := by
    intro v h1 h2
    simp only [Ppre, prefixVars, List.map_map, Function.comp_def, List.mem_map]
    exact ⟨v - (nA + nB), List.mem_range.mpr (by omega), by omega⟩
  have hΨ_pre : Ψ.qprefix = Ppre ++ Ppost ++ shiftPrefix shift Ppost := by
    dsimp only [Ψ, expandUnivSinglePCNF, expandUnivPrefix, shift]
    simp only [beq_iff_eq.mpr hq_u, ↓reduceIte, hsplit]
  let baseNew := max 1 (pcnfVarBound Ψ)
  have hbase_pos : 0 < baseNew := Nat.le_max_left 1 _
  have hbase_ge : pcnfVarBound Ψ ≤ baseNew := Nat.le_max_right 1 _
  let ren := splitExpRenameVar nA nB nZ shift π.base baseNew
  have hren_lt : ∀ v < π.base, ren v < baseNew := by
    intro v hv
    dsimp only [ren, splitExpRenameVar]
    simp only [hv, ↓reduceIte]
    split_ifs with h1 h2
    · have hv_mem : v + shift ∈ prefixVars Ψ.qprefix := by
        rw [hΨ_pre, prefixVars, List.map_append, ← prefixVars, ← prefixVars,
          prefixVars_shiftPrefix]
        exact List.mem_append_right _ (List.mem_map_of_mem ((hpost_vars v).mpr (by omega)))
      exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hv_mem) hbase_ge
    · have hv_mem : v ∈ prefixVars Ψ.qprefix := by
        rw [hΨ_pre, prefixVars, List.map_append, List.map_append, ← prefixVars, ← prefixVars]
        by_cases hvb : v < nA + nB
        · exact List.mem_append_left _ (List.mem_append_right _ ((hpost_vars v).mpr hvb))
        · exact List.mem_append_left _ (List.mem_append_left _ (hpre_vars v (by omega) h2))
      exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hv_mem) hbase_ge
    · exact hbase_pos
  let N := π.base + π.defs.length
  let σ := clampRenameSubst N ren
  let defs' := π.defs.map (pformRename ren)
  have hren_ext : ∀ v < N, ren v < baseNew + defs'.length := by
    intro v hv
    by_cases hvb : v < π.base
    · exact Nat.lt_of_lt_of_le (hren_lt v hvb) (Nat.le_add_right _ _)
    · dsimp only [ren, splitExpRenameVar, defs']
      simp only [hvb, ↓reduceIte, List.length_map]
      omega
  have hdefs'_valid : pefExtValid baseNew defs' := by
    refine pefExtValid_of_getElem_qexp baseNew defs' fun j hj => ?_
    rw [List.length_map] at hj
    have horig := pefExtValid_maxVarSucc_getElem_qexp π.base π.defs π.extValid j hj
    dsimp only [defs']
    rw [List.getElem_map]
    refine pformRename_maxVarSucc_le ren _ fun v hv => ?_
    have hv_lt : v < π.base + j := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) horig
    by_cases hvb : v < π.base
    · exact Nat.lt_of_lt_of_le (hren_lt v hvb) (Nat.le_add_right _ _)
    · dsimp only [ren, splitExpRenameVar]
      simp only [hvb, ↓reduceIte]
      omega
  have hren_base : ∀ j < π.defs.length, ren (π.base + j) = baseNew + j := by
    intro j _
    dsimp only [ren, splitExpRenameVar]
    have hnot : ¬(π.base + j < π.base) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  have hext_map : (pefExtHyps π.base π.defs).map (·.subst σ) = pefExtHyps baseNew defs' := by
    have hcr : (pefExtHyps π.base π.defs).map (·.subst σ) =
        (pefExtHyps π.base π.defs).map (pformRename ren) := by
      refine List.map_congr_left fun h hh => ?_
      exact subst_clampRename_eq_rename_of_le N ren
        (pefExtHyps_maxVarSucc_le π.base π.defs π.extValid h hh)
    rw [hcr]
    exact pefExtHyps_map_rename ren π.base baseNew π.defs hren_base
  have hΨ_mat : Ψ.matrix =
      Φ.matrix.filterMap (substClauseBranch 0 (fun _ => false) u false) ++
      Φ.matrix.filterMap (substClauseBranch shift (fun v => decide (v ∈ prefixVars Ppost)) u true) := by
    dsimp only [Ψ, expandUnivSinglePCNF, expandUnivMatrix, shift]
    simp only [beq_iff_eq.mpr hq_u, ↓reduceIte, hsplit]
  have hΦ_mat_eq : Φ.matrix =
      (S.clausesA.map fun c => ⟨u, false⟩ :: splitToQClause c) ++
      (S.clausesB.map fun c => ⟨u, true⟩ :: splitToQClause c) := rfl
  have hhyps_in : ∀ h ∈ (pefExtHyps π.base π.defs ++ splitCNFPForms S).map (·.subst σ),
      h ∈ pefExtHyps baseNew defs' ++ pcnfMatrixPForms Ψ := by
    intro h hm
    rw [List.map_append] at hm
    rw [hext_map, List.mem_append] at hm
    rw [List.mem_append]
    rcases hm with h_ext | h_cnf
    · exact Or.inl h_ext
    · right
      obtain ⟨hs, hsm, rfl⟩ := List.mem_map.mp h_cnf
      have hs_cr : hs.subst σ = pformRename ren hs :=
        subst_clampRename_eq_rename_of_le N ren (Nat.le_trans (π.hyps_lt hs hsm) (Nat.le_add_right _ _))
      rw [hs_cr]
      obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hsm
      have hc_le : (qClauseToPForm (splitToQClause c)).maxVarSucc ≤ π.base :=
        π.hyps_lt _ (List.mem_map_of_mem hc_mem)
      rcases List.mem_append.mp hc_mem with hcA | hcB
      · have hac := S.onlyXZ c hcA
        dsimp only [isAClause, isVarY] at hac
        rw [List.all_eq_true] at hac
        have hc_br : (splitToQClause c).map (fun l => ⟨ren l.var, l.sign⟩) ∈ Ψ.matrix := by
          rw [hΨ_mat]; apply List.mem_append_right; apply List.mem_filterMap.mpr
          refine ⟨⟨u, false⟩ :: splitToQClause c, ?_, ?_⟩
          · rw [hΦ_mat_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hcA)
          · dsimp only [substClauseBranch]
            have hnotin : ({ var := u, sign := true } : QLit) ∉ (⟨u, false⟩ :: splitToQClause c) := by
              simp only [List.mem_cons]
              rintro (he | hm)
              · cases he
              · have hlt := mem_splitToQClause_lt hm; dsimp only at hlt; omega
            simp only [hnotin, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              ne_eq, not_true_eq_false, decide_false, Option.some.injEq]
            have hflt : (splitToQClause c).filter (fun l => decide (l.var ≠ u)) = splitToQClause c := by
              rw [List.filter_eq_self]
              intro l hl; exact decide_eq_true (Nat.ne_of_lt (mem_splitToQClause_lt hl))
            rw [hflt]
            dsimp only [splitToQClause]
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun lt hlt => ?_
            dsimp only [Function.comp_def]
            have hlt_pi : lt.var.val < π.base :=
              lt_of_mem_qClauseToPForm_maxVarSucc_le hc_le ⟨lt.var.val, lt.sign⟩
                (List.mem_map_of_mem (f := fun lt : PigeonholeTreeResolution.Lit _ =>
                  ({ var := lt.var.val, sign := lt.sign } : QLit)) hlt)
            have hnoty := hac lt hlt
            simp only [Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              Nat.not_le] at hnoty
            have hlt_u : lt.var.val < nA + nB + nZ := lt.var.isLt
            by_cases hx : lt.var.val < nA
            · have hp : decide (lt.var.val ∈ prefixVars Ppost) = true :=
                decide_eq_true ((hpost_vars _).mpr (by omega))
              dsimp only [ren, splitExpRenameVar, u]
              simp only [hp, ↓reduceIte, hlt_pi, hx]
            · have hge_ab : nA + nB ≤ lt.var.val := by rcases hnoty with h1 | h2 <;> omega
              have hp : decide (lt.var.val ∈ prefixVars Ppost) = false :=
                decide_eq_false (fun h => by have := (hpost_vars _).mp h; omega)
              dsimp only [ren, splitExpRenameVar, u]
              simp only [hp, Bool.false_eq_true, ↓reduceIte, hlt_pi, hx, hlt_u]
        rw [pformRename_qClause]
        exact List.mem_map_of_mem hc_br
      · have hbc := S.onlyYZ c hcB
        dsimp only [isBClause, isVarX] at hbc
        rw [List.all_eq_true] at hbc
        have hc_br : (splitToQClause c).map (fun l => ⟨ren l.var, l.sign⟩) ∈ Ψ.matrix := by
          rw [hΨ_mat]; apply List.mem_append_left; apply List.mem_filterMap.mpr
          refine ⟨⟨u, true⟩ :: splitToQClause c, ?_, ?_⟩
          · rw [hΦ_mat_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hcB)
          · dsimp only [substClauseBranch]
            have hnotin : ({ var := u, sign := false } : QLit) ∉ (⟨u, true⟩ :: splitToQClause c) := by
              simp only [List.mem_cons]
              rintro (he | hm)
              · cases he
              · have hlt := mem_splitToQClause_lt hm; dsimp only at hlt; omega
            simp only [hnotin, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              ne_eq, not_true_eq_false, decide_false, Option.some.injEq]
            have hflt : (splitToQClause c).filter (fun l => decide (l.var ≠ u)) = splitToQClause c := by
              rw [List.filter_eq_self]
              intro l hl; exact decide_eq_true (Nat.ne_of_lt (mem_splitToQClause_lt hl))
            rw [hflt]
            dsimp only [splitToQClause]
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun lt hlt => ?_
            dsimp only [Function.comp_def]
            have hlt_pi : lt.var.val < π.base :=
              lt_of_mem_qClauseToPForm_maxVarSucc_le hc_le ⟨lt.var.val, lt.sign⟩
                (List.mem_map_of_mem (f := fun lt : PigeonholeTreeResolution.Lit _ =>
                  ({ var := lt.var.val, sign := lt.sign } : QLit)) hlt)
            have hnotx := hbc lt hlt
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnotx
            have hlt_u : lt.var.val < nA + nB + nZ := lt.var.isLt
            dsimp only [ren, splitExpRenameVar, u]
            simp only [hlt_pi, ↓reduceIte, hnotx, hlt_u]
        rw [pformRename_qClause]
        exact List.mem_map_of_mem hc_br
  let ss' := π.proof.steps.map (genFregeStepSubst σ)
  let qsteps := ss'.map QEFStep.prop
  have hss'_val : genFregeStepsValid (pefExtHyps baseNew defs' ++ pcnfMatrixPForms Ψ)
      stdPFormRules [] ss' = true :=
    genFregeStepsValid_mono_hyps hhyps_in ss' []
      (genFregeStepsValid_map_subst σ _ π.proof.steps [] π.proof.valid)
  have hqsteps_val : qefStepsValid Ψ baseNew defs' [] qsteps = true := by
    have hgo : ∀ (ts : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
        genFregeStepsValid (pefExtHyps baseNew defs' ++ pcnfMatrixPForms Ψ) stdPFormRules prev ts = true →
        (∀ t ∈ ts, (t.formula stdPFormRules).maxVarSucc ≤ baseNew + defs'.length) →
        qefStepsValid Ψ baseNew defs' prev (ts.map QEFStep.prop) = true := by
      intro ts
      induction ts with
      | nil => intro _ _ _; rfl
      | cons t ts ih =>
          intro prev hv hmx
          simp only [genFregeStepsValid, Bool.and_eq_true] at hv
          simp only [List.map_cons, qefStepsValid, QEFStep.isValid, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨hv.1, hmx t List.mem_cons_self⟩, ?_⟩
          exact ih (prev ++ [t.formula stdPFormRules]) hv.2 fun t' ht' =>
            hmx t' (List.mem_cons_of_mem _ ht')
    apply hgo ss' ([] : List pformLang.Form) hss'_val
    intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    rw [show (genFregeStepSubst σ s).formula stdPFormRules =
      (s.formula stdPFormRules).subst σ from genFregeStepSubst_formula σ s]
    exact maxVarSucc_subst_clampRename_le N ren hren_ext _
  have hne_ss' : ss' ≠ [] := by simp [ss', π.proof.nonempty]
  have hne_qsteps : qsteps ≠ [] := by simp [qsteps, hne_ss']
  have hlast_bot : (qsteps.getLast hne_qsteps).formula = PForm.bot := by
    have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
    have hlt : π.proof.steps.length - 1 < π.proof.steps.length := Nat.sub_lt hpos Nat.one_pos
    have h1 := π.proof.last_eq
    rw [genFregeRun_eq_append_map_form, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at h1
    rw [List.getLast_eq_getElem]
    simp only [qsteps, ss', List.length_map, List.getElem_map, QEFStep.formula]
    rw [show (genFregeStepSubst σ (π.proof.steps[π.proof.steps.length - 1])).formula stdPFormRules =
      ((π.proof.steps[π.proof.steps.length - 1]).formula stdPFormRules).subst σ from
        genFregeStepSubst_formula σ _]
    rw [h1]
    rfl
  let πqef : QEFProof Ψ :=
    { base := baseNew
      base_ge := hbase_ge
      defs := defs'
      extValid := hdefs'_valid
      steps := qsteps
      valid := hqsteps_val
      nonempty := hne_qsteps
      last_bot := hlast_bot }
  have hqef_sz : πqef.proofSize = π.proofSize + 1 := by
    dsimp only [QEFProof.proofSize, PEFDeriv.proofSize, πqef]
    rw [← hext_map, listFormSize_map_subst_eq σ (formSize_subst_clampRename N ren)]
    have hfold_eq : (qsteps.map QEFStep.formula).foldl (fun acc (φ : PForm) => acc + φ.formSize) 0 =
        π.proof.proofSize := by
      dsimp only [qsteps, ss', GenFregeDeriv.proofSize]
      exact foldl_qefFormula_subst_eq σ (formSize_subst_clampRename N ren) π.proof.steps
    rw [hfold_eq]
  let πext := qratOfQEF πqef
  have hπext_sz : πext.size ≤ 16 * (π.proofSize + 1) ^ 2 := by
    have hq := qratOfQEF_size πqef
    rwa [hqef_sz] at hq
  refine ⟨⟨[u], πext.extPrefix, πext.prefix_nodup, ?_, πext.steps, ?_⟩, rfl, ?_⟩
  · simpa [expandUnivSeqPCNF, expandUnivSinglePCNF, Ψ] using πext.prefix_ext
  · simpa [expandUnivSeqPCNF, expandUnivSinglePCNF, Ψ] using πext.refutes
  · dsimp only [QRATExpProof.size, List.length_singleton]
    have hs_eq : πext.steps.length = πext.size := rfl
    omega

/-- Combined raw `QAssign` representing `(x, y, z)` on `0 .. nA + nB + nZ - 1`. -/
def splitQAssign {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) : QAssign := fun k =>
  if hA : k < nA then x ⟨k, hA⟩
  else if hB : k < nA + nB then y ⟨k - nA, by omega⟩
  else if hZ : k < nA + nB + nZ then z ⟨k - (nA + nB), by omega⟩
  else false

private theorem splitQAssign_eq_splitAssign {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (k : Fin (nA + nB + nZ)) :
    splitQAssign x y z k.val = splitAssign x y z k := by
  dsimp only [splitQAssign, splitAssign]
  by_cases hA : k.val < nA
  · simp only [hA, ↓reduceDIte]
  · by_cases hB : k.val < nA + nB
    · simp only [hA, hB, ↓reduceDIte]
    · simp only [hA, hB, k.isLt, ↓reduceDIte]

private theorem quantOf_map_exist_eq {α : Type _} (f : α → Nat) :
    ∀ (xs : List α) (k : Nat), k ∈ xs.map f →
      quantOf (xs.map fun x => (Quant.exist, f x)) k = some .exist
  | [], _, hk => by cases hk
  | x :: xs, k, hk => by
      simp only [List.map_cons, quantOf] at hk ⊢
      by_cases hkx : k = f x
      · simp [hkx]
      · simp only [hkx, ↓reduceIte]
        exact quantOf_map_exist_eq f xs k ((List.mem_cons.mp hk).resolve_left hkx)

/-- **Converse Extraction (`univStrategy_splitToSigma3_separates`):**
Any winning universal strategy `U` for `splitToSigma3PCNF S` computed by a well-formed circuit
`I : InterpCircuit nZ` on `z` (`U.resp u e = I.eval z`) separates the disjoint `NP`-pair halves
`S.evalA` (`I.eval z = false`) and `S.evalB` (`I.eval z = true`). -/
theorem univStrategy_splitToSigma3_separates {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (U : UnivStrategy (splitToSigma3PCNF S)) (hU : U.falsifies)
    (I : InterpCircuit nZ) (hIwf : I.WellFormed)
    (hAgree : ∀ e : QAssign,
      U.resp (nA + nB + nZ) e = I.eval (fun i => e (nA + nB + i.val))) :
    I.WellFormed ∧
    (∀ (z : Assignment nZ) (x : Assignment nA), S.evalA x z = true → I.eval z = false) ∧
    (∀ (z : Assignment nZ) (y : Assignment nB), S.evalB y z = true → I.eval z = true) := by
  let u := nA + nB + nZ
  let Φ := splitToSigma3PCNF S
  have hqu : quantOf Φ.qprefix u = some .univ := by
    change quantOf (((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) ++
      [(Quant.univ, u)] ++ ((List.range (nA + nB)).map (Quant.exist, ·))) u = some .univ
    apply quantOf_append_mid .univ
    simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map]
    rintro ⟨i, hi, heq⟩; have := List.mem_range.mp hi; omega
  have hnot_u : ∀ k : Fin u, quantOf Φ.qprefix k.val ≠ some .univ := by
    intro k hk
    have hsplit_q : Φ.qprefix = (((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) ++
        [(.univ, u)]) ++ ((List.range (nA + nB)).map (Quant.exist, ·)) := rfl
    rw [hsplit_q] at hk
    by_cases h1 : k.val < nA + nB
    · have hk_post : k.val ∈ (List.range (nA + nB)).map id := by
        simp [List.mem_range, h1]
      have hnin1 : k.val ∉ prefixVars (((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) ++
          [(Quant.univ, u)]) := by
        simp only [prefixVars, List.map_append, List.map_cons, List.map_nil, List.map_map,
          Function.comp_def, List.mem_append, List.mem_map, List.mem_singleton]
        rintro (⟨i, _, heq⟩ | heq) <;> omega
      rw [quantOf_append_right hnin1] at hk
      have hqex : quantOf ((List.range (nA + nB)).map (Quant.exist, ·)) k.val = some .exist :=
        quantOf_map_exist_eq id (List.range (nA + nB)) k.val hk_post
      rw [hqex] at hk; cases hk
    · have hk_pre : k.val ∈ prefixVars ((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) := by
        simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map]
        exact ⟨k.val - (nA + nB), List.mem_range.mpr (by have := k.isLt; omega), by omega⟩
      have hk_pre' : k.val ∈ (List.range nZ).map (nA + nB + ·) := by
        simpa [prefixVars] using hk_pre
      have hqex : quantOf ((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) k.val =
          some .exist := quantOf_map_exist_eq (nA + nB + ·) (List.range nZ) k.val hk_pre'
      rw [List.append_assoc, quantOf_append_left hk_pre, hqex] at hk
      cases hk
  have he_z : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (i : Fin nZ),
      splitQAssign x y z (nA + nB + i.val) = z i := by
    intro x y z i
    have hlt := i.isLt
    rw [splitQAssign_eq_splitAssign x y z ⟨nA + nB + i.val, by omega⟩]
    simpa [splitVarZ] using splitAssign_varZ x y z i
  have hplay_u : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ),
      U.playAssign (splitQAssign x y z) u = I.eval z := by
    intro x y z
    dsimp only [UnivStrategy.playAssign]
    rw [beq_iff_eq.mpr hqu]
    simp only [↓reduceIte]
    dsimp only [u]
    rw [hAgree]
    congr 1; funext i; exact he_z x y z i
  have hplay_k : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (k : Fin u),
      U.playAssign (splitQAssign x y z) k.val = splitAssign x y z k := by
    intro x y z k
    dsimp only [UnivStrategy.playAssign]
    have hbf : (quantOf Φ.qprefix k.val == some .univ) = false := beq_false_of_ne (hnot_u k)
    change (if quantOf Φ.qprefix k.val == some .univ then _ else _) = _
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, splitQAssign_eq_splitAssign]
  have hcl_eval : ∀ (c : PigeonholeTreeResolution.Clause u) (x : Assignment nA)
      (y : Assignment nB) (z : Assignment nZ),
      QClause.eval (splitToQClause c) (U.playAssign (splitQAssign x y z)) = c.eval (splitAssign x y z) := by
    intro c x y z
    induction c with
    | nil => rfl
    | cons lt ls ih =>
        change ((U.playAssign (splitQAssign x y z) lt.var == lt.sign) ||
            QClause.eval (splitToQClause ls) (U.playAssign (splitQAssign x y z))) = _
        rw [hplay_k x y z lt.var, ih]; rfl
  have hmat_eq : Φ.matrix =
      (S.clausesA.map fun c => ⟨u, false⟩ :: splitToQClause c) ++
      (S.clausesB.map fun c => ⟨u, true⟩ :: splitToQClause c) := rfl
  refine ⟨hIwf, ?_, ?_⟩
  · intro z x hAx
    by_cases hIz : I.eval z = false
    · exact hIz
    · exfalso
      have hIzT : I.eval z = true := Bool.eq_true_of_not_eq_false hIz
      have hA_cnf : S.clausesA.eval (splitAssign x (fun _ => false) z) = true := by
        rwa [S.evalA_eq]
      obtain ⟨c, hc_in, hc_f⟩ :=
        (evalMatrix_eq_false_iff _ _).mp (hU (splitQAssign x (fun (_ : Fin nB) => false) z))
      rw [hmat_eq, List.mem_append] at hc_in
      rcases hc_in with hA | hB
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hA
        have hc0_t := (CNF.eval_eq_true_iff S.clausesA _).mp hA_cnf c0 hc0
        have hcl_t : QClause.eval (⟨u, false⟩ :: splitToQClause c0)
            (U.playAssign (splitQAssign x (fun (_ : Fin nB) => false) z)) = true := by
          dsimp only [QClause.eval]; simp only [List.any_cons]
          change (U.playAssign (splitQAssign x (fun (_ : Fin nB) => false) z) u == false ||
            QClause.eval (splitToQClause c0) _) = true
          rw [hcl_eval c0, hc0_t, Bool.or_true]
        rw [hcl_t] at hc_f; cases hc_f
      · obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hB
        have hcl_t : QClause.eval (⟨u, true⟩ :: splitToQClause c0)
            (U.playAssign (splitQAssign x (fun (_ : Fin nB) => false) z)) = true := by
          dsimp only [QClause.eval]; simp only [List.any_cons]
          change (U.playAssign (splitQAssign x (fun (_ : Fin nB) => false) z) u == true ||
            QClause.eval (splitToQClause c0) _) = true
          rw [hplay_u, hIzT]; rfl
        rw [hcl_t] at hc_f; cases hc_f
  · intro z y hBy
    by_cases hIz : I.eval z = true
    · exact hIz
    · exfalso
      have hIzF : I.eval z = false := Bool.eq_false_of_not_eq_true hIz
      have hB_cnf : S.clausesB.eval (splitAssign (fun _ => false) y z) = true := by
        rwa [S.evalB_eq]
      obtain ⟨c, hc_in, hc_f⟩ :=
        (evalMatrix_eq_false_iff _ _).mp (hU (splitQAssign (fun (_ : Fin nA) => false) y z))
      rw [hmat_eq, List.mem_append] at hc_in
      rcases hc_in with hA | hB
      · obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hA
        have hcl_t : QClause.eval (⟨u, false⟩ :: splitToQClause c0)
            (U.playAssign (splitQAssign (fun (_ : Fin nA) => false) y z)) = true := by
          dsimp only [QClause.eval]; simp only [List.any_cons]
          change (U.playAssign (splitQAssign (fun (_ : Fin nA) => false) y z) u == false ||
            QClause.eval (splitToQClause c0) _) = true
          rw [hplay_u, hIzF]; rfl
        rw [hcl_t] at hc_f; cases hc_f
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hB
        have hc0_t := (CNF.eval_eq_true_iff S.clausesB _).mp hB_cnf c0 hc0
        have hcl_t : QClause.eval (⟨u, true⟩ :: splitToQClause c0)
            (U.playAssign (splitQAssign (fun (_ : Fin nA) => false) y z)) = true := by
          dsimp only [QClause.eval]; simp only [List.any_cons]
          change (U.playAssign (splitQAssign (fun (_ : Fin nA) => false) y z) u == true ||
            QClause.eval (splitToQClause c0) _) = true
          rw [hcl_eval c0, hc0_t, Bool.or_true]
        rw [hcl_t] at hc_f; cases hc_f

/-- A `QRATExpProof` refutation system admits polynomial-size circuit strategy extraction on
`1`-expansion refutations iff there exist polynomial bounds `(c, k)` extracting a well-formed
`InterpCircuit nZ` computing `U.resp u` on every `splitToSigma3PCNF (P.splitCNF n)` refutation. -/
def OneExpQRATAdmitsPolyCircuitStrategy : Prop :=
  ∃ c k : Nat, ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : QRATExpProof (splitToSigma3PCNF S)),
    π.expVars.length ≤ 1 →
    ∃ (I : InterpCircuit nZ) (U : UnivStrategy (splitToSigma3PCNF S)),
      I.WellFormed ∧
      I.size ≤ c * (π.size + 1) ^ k ∧
      U.falsifies ∧
      ∀ e : QAssign, U.resp (nA + nB + nZ) e = I.eval (fun i => e (nA + nB + i.val))

private theorem sep_of_univStrategy_splitCNF {P : DisjointNPVerifierPair} {n : Nat}
    {I : InterpCircuit n} {U : UnivStrategy (splitToSigma3PCNF (P.splitCNF n))}
    (hIwf : I.WellFormed) (hU : U.falsifies)
    (hAgree : ∀ e : QAssign,
      U.resp (P.witnessLenA n + (P.verifierA n).gates.length +
        (P.witnessLenB n + (P.verifierB n).gates.length) + n) e =
      I.eval (fun i =>
        e (P.witnessLenA n + (P.verifierA n).gates.length +
          (P.witnessLenB n + (P.verifierB n).gates.length) + i.val))) :
    SeparatesDisjointPair P n I := by
  have hsep := univStrategy_splitToSigma3_separates (P.splitCNF n) U hU I hIwf hAgree
  refine ⟨hsep.1, ?_, ?_⟩
  · intro z x hx
    obtain ⟨x₀, hx₀⟩ := (circuitPairToSplitCNF_evalA_iff (P.verifierA n) (P.verifierB n)
      (P.wfA n) z).mpr ⟨x, hx⟩
    exact hsep.2.1 z x₀ hx₀
  · intro z y hy
    obtain ⟨y₀, hy₀⟩ := (circuitPairToSplitCNF_evalB_iff (P.verifierA n) (P.verifierB n)
      (P.wfB n) z).mpr ⟨y, hy⟩
    exact hsep.2.2 z y₀ hy₀

/-- **Chew–Clymo ('20) Single-Expansion Barrier Against `EF` Feasible Interpolation:**
1. Every `PEFDeriv (splitCNFPForms S) .bot` compiles to a `1`-expansion `QRATExpProof` of size
   `≤ 16 * (π.proofSize + 1) ^ 2 + 1`.
2. Any polynomial-size circuit strategy extractor for `1`-expansion `QRAT + ∀Exp` yields
   polynomial-size `InterpCircuit` separators for `P.splitCNF n` from polynomial-size `PEFDeriv`
   refutations, refuting `OneExpQRATAdmitsPolyCircuitStrategy` against any `CryptoCommitmentPair`
   (or `SuperPolyDisjointPairHard` pair) with polynomial `EF` refutations — sharply escaping
   `QEF` (`BBCP '20`). -/
theorem chewClymo_singleUnivExp_breaks_ef_interpolation :
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
      (π : PEFDeriv (splitCNFPForms S) PForm.bot),
      ∃ πq : QRATExpProof (splitToSigma3PCNF S),
        πq.expVars = [nA + nB + nZ] ∧ πq.size ≤ 16 * (π.proofSize + 1) ^ 2 + 1) ∧
    (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
      SuperPolyDisjointPairHard P →
      (∀ n : Nat, ∃ π : PEFDeriv (splitCNFPForms (P.splitCNF n)) PForm.bot,
        π.proofSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ OneExpQRATAdmitsPolyCircuitStrategy) ∧
    (∀ (C : CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : PEFDeriv (splitCNFPForms (C.toDisjointPair.splitCNF n)) PForm.bot,
        π.proofSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ OneExpQRATAdmitsPolyCircuitStrategy) := by
  have hhard : ∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
      SuperPolyDisjointPairHard P →
      (∀ n : Nat, ∃ π : PEFDeriv (splitCNFPForms (P.splitCNF n)) PForm.bot,
        π.proofSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ OneExpQRATAdmitsPolyCircuitStrategy := by
    intro P cRef kRef hHard hPoly ⟨cS, kS, hExt⟩
    let D := 16 * (cRef + 1) ^ 2 + 2
    let E := 2 * kRef
    obtain ⟨n, hn⟩ := hHard (cS * (D + 1) ^ kS) (E * kS)
    obtain ⟨π, hπ⟩ := hPoly n
    obtain ⟨πq, hexp, hqsz⟩ := splitCNF_pefDeriv_to_oneExp_qrat (P.splitCNF n) π
    obtain ⟨I, U, hIwf, hIsz, hUf, hAg⟩ := hExt (P.splitCNF n) πq (by simp [hexp])
    have hsep := sep_of_univStrategy_splitCNF hIwf hUf hAg
    have hlt := hn I hsep
    have hpow_pos : 1 ≤ (n + 1) ^ kRef := Nat.pow_pos (Nat.succ_pos n)
    have hp1 : π.proofSize + 1 ≤ (cRef + 1) * (n + 1) ^ kRef := by
      rw [Nat.add_one_mul]
      exact Nat.add_le_add hπ hpow_pos
    have hsq : (π.proofSize + 1) ^ 2 ≤ (cRef + 1) ^ 2 * (n + 1) ^ E := by
      have h1 := Nat.pow_le_pow_left hp1 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kRef 2] at h1
      exact h1
    have hpowE : 1 ≤ (n + 1) ^ E := Nat.pow_pos (Nat.succ_pos n)
    have h2E : 2 ≤ 2 * (n + 1) ^ E := by
      simpa using Nat.mul_le_mul_left 2 hpowE
    have hqs1 : πq.size + 1 ≤ D * (n + 1) ^ E := by
      have hmul := Nat.mul_le_mul_left 16 hsq
      rw [← Nat.mul_assoc] at hmul
      dsimp only [D]
      rw [Nat.add_mul]
      omega
    have hqk : (πq.size + 1) ^ kS ≤ D ^ kS * (n + 1) ^ (E * kS) := by
      have h1 := Nat.pow_le_pow_left hqs1 kS
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      exact h1
    have hD : D ^ kS ≤ (D + 1) ^ kS := Nat.pow_le_pow_left (Nat.le_succ D) kS
    have hfin : cS * (πq.size + 1) ^ kS ≤ cS * (D + 1) ^ kS * (n + 1) ^ (E * kS) := by
      calc cS * (πq.size + 1) ^ kS
          ≤ cS * (D ^ kS * (n + 1) ^ (E * kS)) := Nat.mul_le_mul_left cS hqk
        _ ≤ cS * ((D + 1) ^ kS * (n + 1) ^ (E * kS)) :=
            Nat.mul_le_mul_left cS (Nat.mul_le_mul_right _ hD)
        _ = cS * (D + 1) ^ kS * (n + 1) ^ (E * kS) := (Nat.mul_assoc _ _ _).symm
    omega
  refine ⟨fun S π => splitCNF_pefDeriv_to_oneExp_qrat S π, hhard, ?_⟩
  exact fun C cRef kRef hPoly => hhard C.toDisjointPair cRef kRef C.toDisjointPair_hard hPoly

/-! ## Section 4: `dualSwitchPCNF` & Conditional `P = PSPACE` Collapse Criterion -/

/-- Quantifier prefix mapping `qs` onto consecutive variables `varOff, ..., varOff + |qs| - 1`. -/
def qbfPrefixAt (varOff : Nat) : List Bool → Prefix
  | [] => []
  | q :: qs => (if q then .exist else .univ, varOff) :: qbfPrefixAt (varOff + 1) qs

/-- Consecutive existential variables `start, ..., start + len - 1`. -/
def existRange (start len : Nat) : Prefix :=
  (List.range len).map fun i => (.exist, start + i)

private theorem mem_prefixVars_qbfPrefixAt_iff (varOff : Nat) :
    ∀ (qs : List Bool) (v : Nat),
      v ∈ prefixVars (qbfPrefixAt varOff qs) ↔ varOff ≤ v ∧ v < varOff + qs.length
  | [], v => by simp [qbfPrefixAt, prefixVars]
  | q :: qs, v => by
      simp only [qbfPrefixAt, prefixVars, List.map_cons, List.mem_cons,
        mem_prefixVars_qbfPrefixAt_iff (varOff + 1) qs v, List.length_cons]
      omega

private theorem nodup_prefixVars_qbfPrefixAt (varOff : Nat) :
    ∀ qs : List Bool, (prefixVars (qbfPrefixAt varOff qs)).Nodup
  | [] => List.nodup_nil
  | _ :: qs => by
      simp only [qbfPrefixAt, prefixVars, List.map_cons, List.nodup_cons,
        mem_prefixVars_qbfPrefixAt_iff]
      exact ⟨fun h => by omega, nodup_prefixVars_qbfPrefixAt (varOff + 1) qs⟩

private theorem mem_prefixVars_existRange_iff (start len v : Nat) :
    v ∈ prefixVars (existRange start len) ↔ start ≤ v ∧ v < start + len := by
  simp only [existRange, prefixVars, List.map_map, Function.comp_def, List.mem_map,
    List.mem_range]
  exact ⟨fun ⟨i, hi, he⟩ => ⟨by omega, by omega⟩,
    fun ⟨h1, h2⟩ => ⟨v - start, by omega, by omega⟩⟩

private theorem nodup_prefixVars_existRange (start len : Nat) :
    (prefixVars (existRange start len)).Nodup := by
  simp only [existRange, prefixVars, List.map_map, Function.comp_def]
  exact nodup_map_of_inj List.nodup_range fun a _ b _ h => by omega

/-- Cast variable bound of a `FiniteSearch.Formula` across an index equality. -/
def formulaCast {m n : Nat} (h : m = n) :
    FiniteSearch.Formula m → FiniteSearch.Formula n
  | .var i => .var (Fin.cast h i)
  | .falsum => .falsum
  | .conj a b => .conj (formulaCast h a) (formulaCast h b)
  | .neg a => .neg (formulaCast h a)

private theorem formulaCast_eval {m n : Nat} (h : m = n) (g : FiniteSearch.Formula m)
    (a : Assignment n) :
    (formulaCast h g).eval a = g.eval (fun i => a (Fin.cast h i)) := by
  induction g with
  | var _ | falsum => rfl
  | conj a b iha ihb => simp [formulaCast, FiniteSearch.Formula.eval, iha, ihb]
  | neg a iha => simp [formulaCast, FiniteSearch.Formula.eval, iha]

private theorem evalQBF_congr_f {qs : List Bool} {f₁ f₂ : FiniteSearch.Formula qs.length}
    (h : ∀ a : Assignment qs.length, f₁.eval a = f₂.eval a) :
    evalQBF qs f₁ = evalQBF qs f₂ := by
  induction qs with
  | nil => exact h Fin.elim0
  | cons q qs ih =>
      have h0 : evalQBF qs (f₁.restrict false) = evalQBF qs (f₂.restrict false) :=
        ih fun a => by rw [Formula.eval_restrict, Formula.eval_restrict, h]
      have h1 : evalQBF qs (f₁.restrict true) = evalQBF qs (f₂.restrict true) :=
        ih fun a => by rw [Formula.eval_restrict, Formula.eval_restrict, h]
      cases q <;> simp only [evalQBF, h0, h1]

private theorem evalQBF_neg_flip :
    ∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      evalQBF (qs.map (!·)) (formulaCast (List.length_map _).symm (.neg f)) = ! evalQBF qs f
  | [], f => by
      have hev : evalQBF (List.map (!·) []) (formulaCast (List.length_map _).symm (.neg f)) =
          (formulaCast (List.length_map _).symm (.neg f)).eval Fin.elim0 := rfl
      rw [hev, formulaCast_eval, Formula.eval, evalQBF]
      congr 1
  | q :: qs, f => by
      have hF := evalQBF_neg_flip qs (f.restrict false)
      have hT := evalQBF_neg_flip qs (f.restrict true)
      cases q with
      | false =>
          have heq : evalQBF ((false :: qs).map (!·))
              (formulaCast (List.length_map _).symm (.neg f)) =
              (evalQBF (qs.map (!·))
                ((formulaCast (List.length_map _).symm (.neg f)).restrict false) ||
               evalQBF (qs.map (!·))
                ((formulaCast (List.length_map _).symm (.neg f)).restrict true)) := rfl
          have hc0 : evalQBF (qs.map (!·))
              ((formulaCast (List.length_map _).symm (.neg f)).restrict false) =
              ! evalQBF qs (f.restrict false) := by
            rw [← hF]
            refine evalQBF_congr_f fun a => ?_
            rw [Formula.eval_restrict, formulaCast_eval, Formula.eval, formulaCast_eval,
              Formula.eval, Formula.eval_restrict]
            congr 1; congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
          have hc1 : evalQBF (qs.map (!·))
              ((formulaCast (List.length_map _).symm (.neg f)).restrict true) =
              ! evalQBF qs (f.restrict true) := by
            rw [← hT]
            refine evalQBF_congr_f fun a => ?_
            rw [Formula.eval_restrict, formulaCast_eval, Formula.eval, formulaCast_eval,
              Formula.eval, Formula.eval_restrict]
            congr 1; congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [heq, hc0, hc1]; dsimp only [evalQBF]
          cases evalQBF qs (f.restrict false) <;> cases evalQBF qs (f.restrict true) <;> rfl
      | true =>
          have heq : evalQBF ((true :: qs).map (!·))
              (formulaCast (List.length_map _).symm (.neg f)) =
              (evalQBF (qs.map (!·))
                ((formulaCast (List.length_map _).symm (.neg f)).restrict false) &&
               evalQBF (qs.map (!·))
                ((formulaCast (List.length_map _).symm (.neg f)).restrict true)) := rfl
          have hc0 : evalQBF (qs.map (!·))
              ((formulaCast (List.length_map _).symm (.neg f)).restrict false) =
              ! evalQBF qs (f.restrict false) := by
            rw [← hF]
            refine evalQBF_congr_f fun a => ?_
            rw [Formula.eval_restrict, formulaCast_eval, Formula.eval, formulaCast_eval,
              Formula.eval, Formula.eval_restrict]
            congr 1; congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
          have hc1 : evalQBF (qs.map (!·))
              ((formulaCast (List.length_map _).symm (.neg f)).restrict true) =
              ! evalQBF qs (f.restrict true) := by
            rw [← hT]
            refine evalQBF_congr_f fun a => ?_
            rw [Formula.eval_restrict, formulaCast_eval, Formula.eval, formulaCast_eval,
              Formula.eval, Formula.eval_restrict]
            congr 1; congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [heq, hc0, hc1]; dsimp only [evalQBF]
          cases evalQBF qs (f.restrict false) <;> cases evalQBF qs (f.restrict true) <;> rfl

/-- Tseitin CNF compiler over `FiniteSearch.Formula m`: returns `(nextVar, outVar, clauses)`
with primary inputs mapped to `varOff + i.val` and fresh existential gates allocated from `next`. -/
def tseitinCompileAux {m : Nat} (varOff : Nat) :
    Nat → FiniteSearch.Formula m → Nat × Nat × List QClause
  | next, .var i => (next, varOff + i.val, [])
  | next, .falsum => (next + 1, next, [[⟨next, false⟩]])
  | next, .neg g =>
      let r := tseitinCompileAux varOff next g
      (r.1 + 1, r.1, r.2.2 ++
        [[⟨r.1, false⟩, ⟨r.2.1, false⟩], [⟨r.1, true⟩, ⟨r.2.1, true⟩]])
  | next, .conj g h =>
      let r1 := tseitinCompileAux varOff next g
      let r2 := tseitinCompileAux varOff r1.1 h
      let out := r2.1
      (out + 1, out, r1.2.2 ++ r2.2.2 ++
        [[⟨out, false⟩, ⟨r1.2.1, true⟩], [⟨out, false⟩, ⟨r2.2.1, true⟩],
         [⟨out, true⟩, ⟨r1.2.1, false⟩, ⟨r2.2.1, false⟩]])

private theorem tseitinCompileAux_bounds {m : Nat} (varOff : Nat) :
    ∀ (next : Nat) (g : FiniteSearch.Formula m),
      varOff + m ≤ next →
      let r := tseitinCompileAux varOff next g
      next ≤ r.1 ∧
      ((varOff ≤ r.2.1 ∧ r.2.1 < varOff + m) ∨ (next ≤ r.2.1 ∧ r.2.1 < r.1)) ∧
      r.2.1 < r.1 ∧
      ∀ c ∈ r.2.2, ∀ l ∈ c,
        (varOff ≤ l.var ∧ l.var < varOff + m) ∨ (next ≤ l.var ∧ l.var < r.1)
  | next, .var i, hle => by
      dsimp only [tseitinCompileAux]
      refine ⟨Nat.le_refl _, Or.inl ⟨Nat.le_add_right _ _, by omega⟩, by omega, ?_⟩
      intro _ hc; cases hc
  | next, .falsum, _ => by
      dsimp only [tseitinCompileAux]
      refine ⟨Nat.le_succ _, Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, Nat.lt_succ_self _, ?_⟩
      intro c hc l hl
      obtain rfl := List.mem_singleton.mp hc
      obtain rfl := List.mem_singleton.mp hl
      exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | next, .neg g, hle => by
      have ih := tseitinCompileAux_bounds varOff next g hle
      dsimp only at ih
      dsimp only [tseitinCompileAux]
      refine ⟨by omega, Or.inr ⟨ih.1, Nat.lt_succ_self _⟩, Nat.lt_succ_self _, ?_⟩
      intro c hc l hl
      rcases List.mem_append.mp hc with hg | hnew
      · rcases ih.2.2.2 c hg l hl with hi | hi
        · exact Or.inl hi
        · exact Or.inr ⟨hi.1, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl <;> dsimp only
        · exact Or.inr ⟨ih.1, Nat.lt_succ_self _⟩
        · rcases ih.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨ho.1, by omega⟩]
        · exact Or.inr ⟨ih.1, Nat.lt_succ_self _⟩
        · rcases ih.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨ho.1, by omega⟩]
  | next, .conj g h, hle => by
      have ih1 := tseitinCompileAux_bounds varOff next g hle
      dsimp only at ih1
      have ih2 := tseitinCompileAux_bounds varOff (tseitinCompileAux varOff next g).1 h (by omega)
      dsimp only at ih2
      dsimp only [tseitinCompileAux]
      refine ⟨by omega, Or.inr ⟨by omega, Nat.lt_succ_self _⟩, Nat.lt_succ_self _, ?_⟩
      intro c hc l hl
      rcases List.mem_append.mp hc with hgh | hnew
      · rcases List.mem_append.mp hgh with hg | hh
        · rcases ih1.2.2.2 c hg l hl with hi | hi
          · exact Or.inl hi
          · exact Or.inr ⟨hi.1, by omega⟩
        · rcases ih2.2.2.2 c hh l hl with hi | hi
          · exact Or.inl hi
          · exact Or.inr ⟨by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl | rfl <;> dsimp only
        · exact Or.inr ⟨by omega, Nat.lt_succ_self _⟩
        · rcases ih1.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨ho.1, by omega⟩]
        · exact Or.inr ⟨by omega, Nat.lt_succ_self _⟩
        · rcases ih2.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨by omega, by omega⟩]
        · exact Or.inr ⟨by omega, Nat.lt_succ_self _⟩
        · rcases ih1.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨ho.1, by omega⟩]
        · rcases ih2.2.1 with ho | ho <;> [exact Or.inl ho; exact Or.inr ⟨by omega, by omega⟩]

private def tseitinExtend {m : Nat} (varOff : Nat) :
    Nat → FiniteSearch.Formula m → (Fin m → Bool) → QAssign → QAssign
  | _, .var _, _, a => a
  | next, .falsum, _, a => updateAssign a next false
  | next, .neg g, σ, a =>
      let r := tseitinCompileAux varOff next g
      updateAssign (tseitinExtend varOff next g σ a) r.1 (!g.eval σ)
  | next, .conj g h, σ, a =>
      let r1 := tseitinCompileAux varOff next g
      let r2 := tseitinCompileAux varOff r1.1 h
      updateAssign (tseitinExtend varOff r1.1 h σ (tseitinExtend varOff next g σ a))
        r2.1 (g.eval σ && h.eval σ)

private theorem tseitinExtend_spec {m : Nat} (varOff : Nat) :
    ∀ (next : Nat) (g : FiniteSearch.Formula m) (_hle : varOff + m ≤ next)
      (σ : Fin m → Bool) (a : QAssign),
      (∀ i : Fin m, a (varOff + i.val) = σ i) →
      let r := tseitinCompileAux varOff next g
      let a' := tseitinExtend varOff next g σ a
      (∀ v, v < next ∨ r.1 ≤ v → a' v = a v) ∧
      a' r.2.1 = g.eval σ ∧
      evalMatrix r.2.2 a' = true
  | next, .var i, _, σ, a, hag => by
      dsimp only [tseitinCompileAux, tseitinExtend, Formula.eval]
      exact ⟨fun _ _ => rfl, hag i, rfl⟩
  | next, .falsum, _, σ, a, _ => by
      dsimp only [tseitinCompileAux, tseitinExtend, Formula.eval]
      refine ⟨fun v hv => updateAssign_ne a (by rcases hv with h | h <;> omega) false, ?_, ?_⟩
      · simp [updateAssign_self]
      · simp [evalMatrix, QClause.eval, QLit.eval, updateAssign_self]
  | next, .neg g, hle, σ, a, hag => by
      have ih := tseitinExtend_spec varOff next g hle σ a hag
      have hb := tseitinCompileAux_bounds varOff next g hle
      dsimp only at ih hb
      dsimp only [tseitinCompileAux, tseitinExtend, Formula.eval]
      refine ⟨fun v hv => ?_, updateAssign_self _ _ _, ?_⟩
      · have hne : v ≠ (tseitinCompileAux varOff next g).1 := by
          rcases hv with h | h <;> omega
        rw [updateAssign_ne _ hne]
        exact ih.1 v (hv.imp id (fun h => Nat.le_of_succ_le h))
      · rw [evalMatrix, List.all_append, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · rw [← evalMatrix, evalMatrix_congr fun c hc l hl => by
            rcases hb.2.2.2 c hc l hl with h1 | h1 <;>
              exact updateAssign_ne _ (by omega) _]
          exact ih.2.2
        · have ho_ne : (tseitinCompileAux varOff next g).2.1 ≠
              (tseitinCompileAux varOff next g).1 := Nat.ne_of_lt hb.2.2.1
          have ho : updateAssign (tseitinExtend varOff next g σ a)
              (tseitinCompileAux varOff next g).1 (!g.eval σ)
              (tseitinCompileAux varOff next g).2.1 = g.eval σ := by
            rw [updateAssign_ne _ ho_ne]; exact ih.2.1
          simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
            List.any_nil, Bool.or_false, QLit.eval, updateAssign_self, ho]
          cases g.eval σ <;> decide
  | next, .conj g h, hle, σ, a, hag => by
      have ih1 := tseitinExtend_spec varOff next g hle σ a hag
      have hb1 := tseitinCompileAux_bounds varOff next g hle
      dsimp only at ih1 hb1
      have hag1 : ∀ i : Fin m, tseitinExtend varOff next g σ a (varOff + i.val) = σ i := fun i => by
        rw [ih1.1 (varOff + i.val) (Or.inl (by omega)), hag i]
      have ih2 := tseitinExtend_spec varOff (tseitinCompileAux varOff next g).1 h
        (by omega) σ (tseitinExtend varOff next g σ a) hag1
      have hb2 := tseitinCompileAux_bounds varOff (tseitinCompileAux varOff next g).1 h (by omega)
      dsimp only at ih2 hb2
      dsimp only [tseitinCompileAux, tseitinExtend, Formula.eval]
      refine ⟨fun v hv => ?_, updateAssign_self _ _ _, ?_⟩
      · have hne : v ≠ (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1 := by
          rcases hv with h' | h' <;> omega
        rw [updateAssign_ne _ hne]
        rcases hv with h' | h'
        · rw [ih2.1 v (Or.inl (by omega)), ih1.1 v (Or.inl h')]
        · rw [ih2.1 v (Or.inr (by omega)), ih1.1 v (Or.inr (by omega))]
      · rw [evalMatrix, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← evalMatrix, evalMatrix_congr fun c hc l hl => by
            have hlt : l.var < (tseitinCompileAux varOff next g).1 := by
              rcases hb1.2.2.2 c hc l hl with h' | h' <;> omega
            rw [updateAssign_ne _ (by omega), ih2.1 l.var (Or.inl hlt)]]
          exact ih1.2.2
        · rw [← evalMatrix, evalMatrix_congr fun c hc l hl => by
            have hlt : l.var < (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1 := by
              rcases hb2.2.2.2 c hc l hl with h' | h' <;> omega
            exact updateAssign_ne _ (by omega) _]
          exact ih2.2.2
        · have ho1_lt : (tseitinCompileAux varOff next g).2.1 <
              (tseitinCompileAux varOff next g).1 := hb1.2.2.1
          have ho2_lt : (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).2.1 <
              (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1 := hb2.2.2.1
          have ho1 : updateAssign
              (tseitinExtend varOff (tseitinCompileAux varOff next g).1 h σ
                (tseitinExtend varOff next g σ a))
              (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1
              (g.eval σ && h.eval σ)
              (tseitinCompileAux varOff next g).2.1 = g.eval σ := by
            rw [updateAssign_ne _ (by omega), ih2.1 _ (Or.inl ho1_lt)]; exact ih1.2.1
          have ho2 : updateAssign
              (tseitinExtend varOff (tseitinCompileAux varOff next g).1 h σ
                (tseitinExtend varOff next g σ a))
              (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1
              (g.eval σ && h.eval σ)
              (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).2.1 = h.eval σ := by
            rw [updateAssign_ne _ (by omega)]; exact ih2.2.1
          simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
            List.any_nil, Bool.or_false, QLit.eval, updateAssign_self, ho1, ho2]
          cases g.eval σ <;> cases h.eval σ <;> decide

private theorem tseitinCompileAux_sound {m : Nat} (varOff : Nat) :
    ∀ (next : Nat) (g : FiniteSearch.Formula m) (a' : QAssign),
      evalMatrix (tseitinCompileAux varOff next g).2.2 a' = true →
      a' (tseitinCompileAux varOff next g).2.1 = g.eval (fun i => a' (varOff + i.val))
  | _, .var _, _, _ => rfl
  | next, .falsum, a', hm => by
      simp only [tseitinCompileAux, evalMatrix, List.all_cons, List.all_nil, Bool.and_true,
        QClause.eval, List.any_cons, List.any_nil, Bool.or_false, QLit.eval] at hm
      exact beq_iff_eq.mp hm
  | next, .neg g, a', hm => by
      dsimp only [tseitinCompileAux] at hm ⊢
      rw [evalMatrix, List.all_append, Bool.and_eq_true] at hm
      have ih := tseitinCompileAux_sound varOff next g a' hm.1
      have hc := hm.2
      simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
        List.any_nil, Bool.or_false, QLit.eval] at hc
      rw [ih] at hc
      dsimp only [Formula.eval]
      generalize hx : a' (tseitinCompileAux varOff next g).1 = vx
      generalize hg : g.eval (fun i => a' (varOff + i.val)) = vg
      rw [hx, hg] at hc
      cases vx <;> cases vg <;> first | rfl | cases hc
  | next, .conj g h, a', hm => by
      dsimp only [tseitinCompileAux] at hm ⊢
      rw [evalMatrix, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hm
      have ih1 := tseitinCompileAux_sound varOff next g a' hm.1.1
      have ih2 := tseitinCompileAux_sound varOff _ h a' hm.1.2
      have hc := hm.2
      simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
        List.any_nil, Bool.or_false, QLit.eval] at hc
      rw [ih1, ih2] at hc
      dsimp only [Formula.eval]
      generalize hx : a' (tseitinCompileAux varOff (tseitinCompileAux varOff next g).1 h).1 = vx
      generalize hg : g.eval (fun i => a' (varOff + i.val)) = vg
      generalize hh : h.eval (fun i => a' (varOff + i.val)) = vh
      rw [hx, hg, hh] at hc
      cases vx <;> cases vg <;> cases vh <;> first | rfl | cases hc

private def evalQuantList : Prefix → (QAssign → Bool) → QAssign → Bool
  | [], F, a => F a
  | (.exist, v) :: rest, F, a =>
      evalQuantList rest F (updateAssign a v false) ||
      evalQuantList rest F (updateAssign a v true)
  | (.univ, v) :: rest, F, a =>
      evalQuantList rest F (updateAssign a v false) &&
      evalQuantList rest F (updateAssign a v true)

private theorem evalPrefixAux_append_quantList (P₁ P₂ : Prefix) (M : List QClause) (a : QAssign) :
    evalPrefixAux (P₁ ++ P₂) M a = evalQuantList P₁ (evalPrefixAux P₂ M) a := by
  induction P₁ generalizing a with
  | nil => rfl
  | cons qv rest ih =>
      rcases qv with ⟨q, v⟩
      cases q <;> simp only [List.cons_append, evalPrefixAux, evalQuantList, ih]

private theorem evalQuantList_congr (P : Prefix) {F₁ F₂ : QAssign → Bool}
    (h : ∀ a, F₁ a = F₂ a) (a : QAssign) :
    evalQuantList P F₁ a = evalQuantList P F₂ a := by
  induction P generalizing a with
  | nil => exact h a
  | cons qv rest ih =>
      rcases qv with ⟨q, v⟩
      cases q <;> simp only [evalQuantList, ih]

private theorem existRange_succ (start n : Nat) :
    existRange start (n + 1) = (.exist, start) :: existRange (start + 1) n := by
  simp only [existRange, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.add_zero]
  congr 1; refine List.map_congr_left fun i _ => ?_; exact congrArg (Quant.exist, ·) (by omega)

private theorem evalPrefixAux_existRange_true (M : List QClause) :
    ∀ (n start : Nat) (a : QAssign),
      evalPrefixAux (existRange start n) M a = true →
      ∃ a' : QAssign, (∀ v, v < start ∨ start + n ≤ v → a' v = a v) ∧
        evalMatrix M a' = true
  | 0, _, a, ha => ⟨a, fun _ _ => rfl, ha⟩
  | n + 1, start, a, ha => by
      rw [existRange_succ] at ha
      simp only [evalPrefixAux, Bool.or_eq_true] at ha
      rcases ha with hf | ht
      · obtain ⟨a', hag, hm⟩ := evalPrefixAux_existRange_true M n (start + 1)
          (updateAssign a start false) hf
        refine ⟨a', fun v hv => ?_, hm⟩
        have hlt : v < start + 1 ∨ start + 1 + n ≤ v := by omega
        rw [hag v hlt, updateAssign_ne _ (by omega)]
      · obtain ⟨a', hag, hm⟩ := evalPrefixAux_existRange_true M n (start + 1)
          (updateAssign a start true) ht
        refine ⟨a', fun v hv => ?_, hm⟩
        have hlt : v < start + 1 ∨ start + 1 + n ≤ v := by omega
        rw [hag v hlt, updateAssign_ne _ (by omega)]

private theorem evalPrefixAux_existRange_of_sat (M : List QClause) :
    ∀ (n start : Nat) (a a' : QAssign),
      (∀ v, v < start ∨ start + n ≤ v → a' v = a v) →
      evalMatrix M a' = true →
      evalPrefixAux (existRange start n) M a = true
  | 0, start, a, a', hag, hm => by
      have heq : a' = a := funext fun v => hag v (by omega)
      simpa [existRange, evalPrefixAux, heq] using hm
  | n + 1, start, a, a', hag, hm => by
      rw [existRange_succ]
      simp only [evalPrefixAux, Bool.or_eq_true]
      cases hb : a' start with
      | false =>
          left
          refine evalPrefixAux_existRange_of_sat M n (start + 1) (updateAssign a start false) a'
            (fun v hv => ?_) hm
          by_cases hvs : v = start
          · rw [hvs, hb, updateAssign_self]
          · rw [updateAssign_ne _ hvs]; exact hag v (by omega)
      | true =>
          right
          refine evalPrefixAux_existRange_of_sat M n (start + 1) (updateAssign a start true) a'
            (fun v hv => ?_) hm
          by_cases hvs : v = start
          · rw [hvs, hb, updateAssign_self]
          · rw [updateAssign_ne _ hvs]; exact hag v (by omega)

private theorem evalPrefixAux_existRange_tseitin {m : Nat} (varOff next : Nat)
    (g : FiniteSearch.Formula m) (hle : varOff + m ≤ next) (a : QAssign) :
    evalPrefixAux (existRange next ((tseitinCompileAux varOff next g).1 - next))
      ((tseitinCompileAux varOff next g).2.2 ++ [[⟨(tseitinCompileAux varOff next g).2.1, true⟩]]) a =
      g.eval (fun i => a (varOff + i.val)) := by
  have hb := tseitinCompileAux_bounds varOff next g hle
  dsimp only at hb
  cases hev : g.eval (fun i => a (varOff + i.val)) with
  | true =>
      let σ : Fin m → Bool := fun i => a (varOff + i.val)
      have hsp := tseitinExtend_spec varOff next g hle σ a fun _ => rfl
      dsimp only at hsp
      refine evalPrefixAux_existRange_of_sat _ ((tseitinCompileAux varOff next g).1 - next) next a
        (tseitinExtend varOff next g σ a) (fun v hv => hsp.1 v (by omega)) ?_
      rw [evalMatrix, List.all_append, Bool.and_eq_true]
      refine ⟨hsp.2.2, ?_⟩
      dsimp only [σ] at *
      simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
        List.any_nil, Bool.or_false, QLit.eval, hsp.2.1, hev]
      rfl
  | false =>
      cases hval : evalPrefixAux (existRange next ((tseitinCompileAux varOff next g).1 - next))
          ((tseitinCompileAux varOff next g).2.2 ++
            [[⟨(tseitinCompileAux varOff next g).2.1, true⟩]]) a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨a', hag, hm⟩ := evalPrefixAux_existRange_true _
            ((tseitinCompileAux varOff next g).1 - next) next a hval
          rw [evalMatrix, List.all_append, Bool.and_eq_true] at hm
          have hs := tseitinCompileAux_sound varOff next g a' hm.1
          have hout : a' (tseitinCompileAux varOff next g).2.1 = true := by
            have hcl := hm.2
            simp only [List.all_cons, List.all_nil, Bool.and_true, QClause.eval, List.any_cons,
              List.any_nil, Bool.or_false, QLit.eval] at hcl
            exact beq_iff_eq.mp hcl
          have hag_in : (fun i : Fin m => a' (varOff + i.val)) =
              (fun i : Fin m => a (varOff + i.val)) :=
            funext fun i => hag (varOff + i.val) (Or.inl (by omega))
          rw [hout, hag_in, hev] at hs
          cases hs

private theorem evalQuantList_qbfPrefixAt :
    ∀ (qs : List Bool) (varOff : Nat) (g : FiniteSearch.Formula qs.length) (a : QAssign),
      evalQuantList (qbfPrefixAt varOff qs)
        (fun a' => g.eval (fun i => a' (varOff + i.val))) a = evalQBF qs g
  | [], _, g, _ => by
      simp only [qbfPrefixAt, evalQuantList, evalQBF]
      congr 1; funext i; exact Fin.elim0 i
  | q :: qs, varOff, g, a => by
      have hres : ∀ b : Bool,
          evalQuantList (qbfPrefixAt (varOff + 1) qs)
            (fun a' => g.eval (fun i => a' (varOff + i.val))) (updateAssign a varOff b) =
          evalQBF qs (g.restrict b) := by
        intro b
        have hstep : ∀ a' : QAssign, a' varOff = b →
            g.eval (fun i => a' (varOff + i.val)) =
            (g.restrict b).eval (fun j => a' ((varOff + 1) + j.val)) := by
          intro a' ha0
          rw [Formula.eval_restrict]
          congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [extend] using ha0
          · simp [extend, Nat.add_assoc, Nat.add_comm 1 j.val]
        have hcon : evalQuantList (qbfPrefixAt (varOff + 1) qs)
            (fun a' => g.eval (fun i => a' (varOff + i.val))) (updateAssign a varOff b) =
            evalQuantList (qbfPrefixAt (varOff + 1) qs)
              (fun a' => (g.restrict b).eval (fun j => a' ((varOff + 1) + j.val)))
              (updateAssign a varOff b) := by
          have hin : ∀ (P : Prefix) (a₁ : QAssign), varOff ∉ prefixVars P → a₁ varOff = b →
              evalQuantList P (fun a' => g.eval (fun i => a' (varOff + i.val))) a₁ =
              evalQuantList P (fun a' => (g.restrict b).eval (fun j => a' ((varOff + 1) + j.val))) a₁ := by
            intro P; induction P with
            | nil => intro a₁ _ ha1; exact hstep a₁ ha1
            | cons hd tl ihP =>
                intro a₁ hnin ha1
                rcases hd with ⟨q', w⟩
                have hnw : varOff ≠ w := fun he => hnin (he ▸ List.mem_cons_self)
                have hnin' : varOff ∉ prefixVars tl := fun hm => hnin (List.mem_cons_of_mem _ hm)
                have hu : ∀ d : Bool, updateAssign a₁ w d varOff = b := fun d => by
                  rw [updateAssign_ne _ hnw, ha1]
                cases q' <;> simp only [evalQuantList, ihP _ hnin' (hu false), ihP _ hnin' (hu true)]
          exact hin _ _ (fun hm => by have := (mem_prefixVars_qbfPrefixAt_iff _ _ _).mp hm; omega)
            (updateAssign_self a varOff b)
        rw [hcon]
        exact evalQuantList_qbfPrefixAt qs (varOff + 1) (g.restrict b) (updateAssign a varOff b)
      cases q <;> simp only [qbfPrefixAt, Bool.false_eq_true, ↓reduceIte, evalQuantList, evalQBF,
        hres false, hres true]

/-- Compiled branch `(nextEnd, prefix, clauses)` for a quantified Boolean formula `(qs, g)`
allocated across variable block `varOff .. nextEnd - 1`. -/
def compileQBFBranch (varOff : Nat) (qs : List Bool)
    (g : FiniteSearch.Formula qs.length) : Nat × Prefix × List QClause :=
  let startT := varOff + qs.length
  let r := tseitinCompileAux varOff startT g
  (r.1, qbfPrefixAt varOff qs ++ existRange startT (r.1 - startT), r.2.2 ++ [[⟨r.2.1, true⟩]])

private theorem prefixVars_cons_qexp (qv : Quant × Nat) (P : Prefix) :
    prefixVars (qv :: P) = qv.2 :: prefixVars P := rfl

private theorem evalPrefixAux_nil_matrix_qexp : ∀ (P : Prefix) (a : QAssign),
    evalPrefixAux P [] a = true
  | [], _ => rfl
  | (q, v) :: rest, a => by cases q <;> simp [evalPrefixAux, evalPrefixAux_nil_matrix_qexp rest]

private theorem compileQBFBranch_spec (varOff : Nat) (qs : List Bool)
    (g : FiniteSearch.Formula qs.length) :
    let b := compileQBFBranch varOff qs g
    varOff + qs.length ≤ b.1 ∧
    (prefixVars b.2.1).Nodup ∧
    (∀ v, v ∈ prefixVars b.2.1 ↔ varOff ≤ v ∧ v < b.1) ∧
    (∀ c ∈ b.2.2, ∀ l ∈ c, l.var ∈ prefixVars b.2.1) ∧
    ∀ a : QAssign, evalPrefixAux b.2.1 b.2.2 a = evalQBF qs g := by
  have hb := tseitinCompileAux_bounds varOff (varOff + qs.length) g (Nat.le_refl _)
  dsimp only at hb
  have hvars : ∀ v, v ∈ prefixVars (qbfPrefixAt varOff qs ++
      existRange (varOff + qs.length)
        ((tseitinCompileAux varOff (varOff + qs.length) g).1 - (varOff + qs.length))) ↔
      varOff ≤ v ∧ v < (tseitinCompileAux varOff (varOff + qs.length) g).1 := by
    intro v
    rw [prefixVars_append, List.mem_append, mem_prefixVars_qbfPrefixAt_iff,
      mem_prefixVars_existRange_iff]
    omega
  have hnd : (prefixVars (qbfPrefixAt varOff qs ++
      existRange (varOff + qs.length)
        ((tseitinCompileAux varOff (varOff + qs.length) g).1 - (varOff + qs.length)))).Nodup := by
    rw [prefixVars_append]
    refine List.nodup_append.mpr ⟨nodup_prefixVars_qbfPrefixAt varOff qs,
      nodup_prefixVars_existRange _ _, fun x hx y hy _ => ?_⟩
    rw [mem_prefixVars_qbfPrefixAt_iff] at hx
    rw [mem_prefixVars_existRange_iff] at hy
    omega
  have hcl : ∀ c ∈ (tseitinCompileAux varOff (varOff + qs.length) g).2.2 ++
      [[⟨(tseitinCompileAux varOff (varOff + qs.length) g).2.1, true⟩]],
      ∀ l ∈ c, l.var ∈ prefixVars (qbfPrefixAt varOff qs ++
        existRange (varOff + qs.length)
          ((tseitinCompileAux varOff (varOff + qs.length) g).1 - (varOff + qs.length))) := by
    intro c hc l hl
    rw [hvars]
    rcases List.mem_append.mp hc with h1 | h2
    · rcases hb.2.2.2 c h1 l hl with h' | h' <;> omega
    · obtain rfl := List.mem_singleton.mp h2
      obtain rfl := List.mem_singleton.mp hl
      dsimp only
      rcases hb.2.1 with h' | h' <;> omega
  refine ⟨hb.1, hnd, hvars, hcl, fun a => ?_⟩
  dsimp only [compileQBFBranch]
  rw [evalPrefixAux_append_quantList]
  have hcon : evalQuantList (qbfPrefixAt varOff qs)
      (evalPrefixAux (existRange (varOff + qs.length)
        ((tseitinCompileAux varOff (varOff + qs.length) g).1 - (varOff + qs.length)))
        ((tseitinCompileAux varOff (varOff + qs.length) g).2.2 ++
          [[⟨(tseitinCompileAux varOff (varOff + qs.length) g).2.1, true⟩]])) a =
      evalQuantList (qbfPrefixAt varOff qs) (fun a' => g.eval (fun i => a' (varOff + i.val))) a :=
    evalQuantList_congr (qbfPrefixAt varOff qs)
      (evalPrefixAux_existRange_tseitin varOff (varOff + qs.length) g (Nat.le_refl _)) a
  rw [hcon]
  exact evalQuantList_qbfPrefixAt qs varOff g a

/-- **Tseitin-Guarded Dual-Switch QBF (`dualSwitchPCNF qs f`):**
Root universal variable `u = 0` switches between `(qs, f)` (guarded by `⟨0, true⟩`, active when
`u = false`) and its dual `(qs.map (!·), ¬f)` (guarded by `⟨0, false⟩`, active when `u = true`) on
strictly disjoint variable blocks `[1, next₁)` and `[next₁, next₂)`. -/
def dualSwitchPCNF (qs : List Bool) (f : FiniteSearch.Formula qs.length) : PCNF :=
  let bPos := compileQBFBranch 1 qs f
  let bNeg := compileQBFBranch bPos.1 (qs.map (!·))
    (formulaCast (List.length_map _).symm (.neg f))
  { qprefix := [(.univ, 0)] ++ bPos.2.1 ++ bNeg.2.1
    matrix := bPos.2.2.map (⟨0, true⟩ :: ·) ++ bNeg.2.2.map (⟨0, false⟩ :: ·)
    wf_prefix := by
      have hs1 := compileQBFBranch_spec 1 qs f
      have hs2 := compileQBFBranch_spec bPos.1 (qs.map (!·))
        (formulaCast (List.length_map _).symm (.neg f))
      dsimp only [bPos, bNeg] at hs1 hs2
      simp only [List.length_map] at hs2
      have hnd12 : (prefixVars (bPos.2.1 ++ bNeg.2.1)).Nodup := by
        rw [prefixVars_append]
        refine List.nodup_append.mpr ⟨hs1.2.1, hs2.2.1, fun x hx y hy hxy => ?_⟩
        dsimp only [bPos, bNeg] at hx hy
        rw [hs1.2.2.1] at hx; rw [hs2.2.2.1] at hy; omega
      rw [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.map_append,
        List.nodup_cons]
      refine ⟨?_, by rw [prefixVars_append] at hnd12; exact hnd12⟩
      change 0 ∉ prefixVars bPos.2.1 ++ prefixVars bNeg.2.1
      rw [List.mem_append]
      rintro (hx | hy)
      · dsimp only [bPos] at hx; rw [hs1.2.2.1] at hx; omega
      · dsimp only [bNeg] at hy; rw [hs2.2.2.1] at hy; omega
    wf_matrix := by
      intro c hc l hl
      have hs1 := compileQBFBranch_spec 1 qs f
      have hs2 := compileQBFBranch_spec bPos.1 (qs.map (!·))
        (formulaCast (List.length_map _).symm (.neg f))
      dsimp only [bPos, bNeg] at hs1 hs2
      rw [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.mem_cons,
        List.map_append, List.mem_append]
      rcases List.mem_append.mp hc with hA | hB
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hA
        rcases List.mem_cons.mp hl with rfl | hl0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hs1.2.2.2.1 c0 hc0 l hl0))
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hB
        rcases List.mem_cons.mp hl with rfl | hl0
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hs2.2.2.2.1 c0 hc0 l hl0)) }

private theorem evalPrefixAux_replace_matrix_of_agree (P : Prefix) (M₁ M₂ : List QClause)
    (a : QAssign)
    (h : ∀ a' : QAssign, (∀ v ∉ prefixVars P, a' v = a v) →
      evalMatrix M₁ a' = evalMatrix M₂ a') :
    evalPrefixAux P M₁ a = evalPrefixAux P M₂ a := by
  induction P generalizing a with
  | nil => exact h a fun _ _ => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hsub : ∀ (b : Bool),
          evalPrefixAux rest M₁ (updateAssign a w b) =
          evalPrefixAux rest M₂ (updateAssign a w b) := fun b =>
        ih (updateAssign a w b) fun a' ha' => h a' fun v hnv => by
          rw [prefixVars_cons_qexp] at hnv
          by_cases hvw : v = w
          · exfalso; exact hnv (hvw ▸ List.mem_cons_self)
          · have hnr : v ∉ prefixVars rest := fun hm => hnv (List.mem_cons_of_mem w hm)
            rw [ha' v hnr, updateAssign_ne _ hvw]
      cases q <;> simp only [evalPrefixAux, hsub]

/-- **Unconditional Falsity of `dualSwitchPCNF`:** for every `(qs, f)`,
`evalPCNF (dualSwitchPCNF qs f) = false` (`Φ ∧ ¬Φ = false`). -/
theorem evalPCNF_dualSwitchPCNF_eq_false (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) :
    evalPCNF (dualSwitchPCNF qs f) = false := by
  let bPos := compileQBFBranch 1 qs f
  let bNeg := compileQBFBranch bPos.1 (qs.map (!·))
    (formulaCast (List.length_map _).symm (.neg f))
  have hs1 := compileQBFBranch_spec 1 qs f
  have hs2 := compileQBFBranch_spec bPos.1 (qs.map (!·))
    (formulaCast (List.length_map _).symm (.neg f))
  dsimp only [bPos, bNeg] at hs1 hs2
  simp only [List.length_map] at hs2
  have h0_1 : 0 ∉ prefixVars bPos.2.1 := fun h => by
    dsimp only [bPos] at h; rw [hs1.2.2.1] at h; omega
  have h0_2 : 0 ∉ prefixVars bNeg.2.1 := fun h => by
    dsimp only [bNeg] at h; rw [hs2.2.2.1] at h; omega
  have h0_12 : 0 ∉ prefixVars (bPos.2.1 ++ bNeg.2.1) := by
    rw [prefixVars_append, List.mem_append]
    exact fun hm => hm.elim h0_1 h0_2
  have hdisj1 : ∀ c ∈ bPos.2.2, ∀ l ∈ c, l.var ∉ prefixVars bNeg.2.1 := fun c hc l hl hm => by
    dsimp only [bPos] at hc; dsimp only [bNeg] at hm
    have h1 := (hs1.2.2.1 l.var).mp (hs1.2.2.2.1 c hc l hl)
    have h2 := (hs2.2.2.1 l.var).mp hm
    omega
  have hdisj2 : ∀ c ∈ bNeg.2.2, ∀ l ∈ c, l.var ∉ prefixVars bPos.2.1 := fun c hc l hl hm => by
    dsimp only [bNeg] at hc; dsimp only [bPos] at hm
    have h2 := (hs2.2.2.1 l.var).mp (hs2.2.2.2.1 c hc l hl)
    have h1 := (hs1.2.2.1 l.var).mp hm
    omega
  have hf_branch : evalPrefixAux (bPos.2.1 ++ bNeg.2.1)
      (dualSwitchPCNF qs f).matrix (updateAssign (fun _ => false) 0 false) =
      evalQBF qs f := by
    rw [evalPrefixAux_replace_matrix_of_agree (bPos.2.1 ++ bNeg.2.1) _ (bPos.2.2 ++ []) _
      fun a' ha' => ?_]
    · rw [evalPrefixAux_disjoint_and bPos.2.1 bNeg.2.1 bPos.2.2 [] _ hdisj1 (fun _ h => by cases h)]
      rw [evalPrefixAux_nil_matrix_qexp, Bool.and_true]
      exact hs1.2.2.2.2 _
    · have ha0 : a' 0 = false := by rw [ha' 0 h0_12, updateAssign_self]
      dsimp only [dualSwitchPCNF]
      rw [evalMatrix, List.all_append, List.all_map, List.all_map]
      have hA : (bPos.2.2.all ((fun c => QClause.eval c a') ∘ (⟨0, true⟩ :: ·))) =
          evalMatrix bPos.2.2 a' := by
        dsimp only [evalMatrix]; congr 1; funext c
        simp [QClause.eval, QLit.eval, ha0]
      have hB : (bNeg.2.2.all ((fun c => QClause.eval c a') ∘ (⟨0, false⟩ :: ·))) = true := by
        rw [List.all_eq_true]; intro c _
        dsimp only [Function.comp_def, QClause.eval]
        simp only [List.any_cons, QLit.eval, ha0]
        rfl
      rw [hA, hB, Bool.and_true, List.append_nil]
  have ht_branch : evalPrefixAux (bPos.2.1 ++ bNeg.2.1)
      (dualSwitchPCNF qs f).matrix (updateAssign (fun _ => false) 0 true) =
      ! evalQBF qs f := by
    rw [evalPrefixAux_replace_matrix_of_agree (bPos.2.1 ++ bNeg.2.1) _ ([] ++ bNeg.2.2) _
      fun a' ha' => ?_]
    · rw [evalPrefixAux_disjoint_and bPos.2.1 bNeg.2.1 [] bNeg.2.2 _ (fun _ h => by cases h) hdisj2]
      rw [evalPrefixAux_nil_matrix_qexp, Bool.true_and, hs2.2.2.2.2 _]
      exact evalQBF_neg_flip qs f
    · have ha0 : a' 0 = true := by rw [ha' 0 h0_12, updateAssign_self]
      dsimp only [dualSwitchPCNF]
      rw [evalMatrix, List.all_append, List.all_map, List.all_map]
      have hA : (bPos.2.2.all ((fun c => QClause.eval c a') ∘ (⟨0, true⟩ :: ·))) = true := by
        rw [List.all_eq_true]; intro c _
        dsimp only [Function.comp_def, QClause.eval]
        simp only [List.any_cons, QLit.eval, ha0]
        rfl
      have hB : (bNeg.2.2.all ((fun c => QClause.eval c a') ∘ (⟨0, false⟩ :: ·))) =
          evalMatrix bNeg.2.2 a' := by
        dsimp only [evalMatrix]; congr 1; funext c
        simp [QClause.eval, QLit.eval, ha0]
      rw [hA, hB, Bool.true_and, List.nil_append]
  change evalPrefixAux ([(.univ, 0)] ++ (bPos.2.1 ++ bNeg.2.1)) (dualSwitchPCNF qs f).matrix
    (fun _ => false) = false
  dsimp only [List.cons_append, List.nil_append, evalPrefixAux]
  rw [hf_branch, ht_branch]
  cases evalQBF qs f <;> rfl

private theorem evalPrefixAux_true_against_univ {Φ : PCNF} (U : UnivStrategy Φ) :
    ∀ (P₀ P P₂ : Prefix) (M : List QClause) (a : QAssign),
      Φ.qprefix = P₀ ++ P ++ P₂ →
      evalPrefixAux P M a = true →
      ∃ e : QAssign, (∀ v ∉ prefixVars P, e v = a v) ∧
        evalMatrix M (fun v => if v ∈ prefixVars P then U.playAssign e v else a v) = true
  | _, [], _, M, a, _, ha => ⟨a, fun _ _ => rfl, by
      simpa only [evalPrefixAux, prefixVars, List.map_nil, List.not_mem_nil, Bool.false_eq_true,
        ↓reduceIte] using ha⟩
  | P₀, (q, w) :: rest, P₂, M, a, hP, ha => by
      have hnd := Φ.wf_prefix
      rw [hP] at hnd
      have hP' : Φ.qprefix = (P₀ ++ [(q, w)]) ++ rest ++ P₂ := by
        simpa [List.append_assoc, List.cons_append, List.nil_append] using hP
      have hnd' : (prefixVars P₀ ++ w :: (prefixVars rest ++ prefixVars P₂)).Nodup := by
        dsimp only [prefixVars]
        simpa only [List.map_append, List.map_cons, List.cons_append, List.append_assoc] using hnd
      have hw_not_0 : w ∉ prefixVars P₀ := fun hm =>
        (List.nodup_append.mp hnd').2.2 w hm w List.mem_cons_self rfl
      have hqw : quantOf Φ.qprefix w = some q := by
        have hP_mid : Φ.qprefix = P₀ ++ [(q, w)] ++ (rest ++ P₂) := by
          simpa [List.append_assoc] using hP
        rw [hP_mid]
        exact quantOf_append_mid q hw_not_0
      have hlev_w : levelOf Φ.qprefix w = P₀.length := by
        have hP_mid : Φ.qprefix = P₀ ++ ((q, w) :: (rest ++ P₂)) := by
          simpa [List.append_assoc] using hP
        rw [hP_mid, levelOf_append_right hw_not_0]
        simp [levelOf]
      have hw_not_rest : w ∉ prefixVars rest := fun hm =>
        (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (List.mem_append_left _ hm)
      cases q with
      | univ =>
          let bw := U.resp w a
          have ha_bw := Bool.and_eq_true_iff.mp ha
          have hsub : evalPrefixAux rest M (updateAssign a w bw) = true := by
            cases hb : bw <;> [exact ha_bw.1; exact ha_bw.2]
          obtain ⟨e, he_out, hsat⟩ :=
            evalPrefixAux_true_against_univ U (P₀ ++ [(.univ, w)]) rest P₂ M
              (updateAssign a w bw) hP' hsub
          refine ⟨e, fun v hnv => ?_, ?_⟩
          · have hvw : v ≠ w := fun he => hnv (he ▸ List.mem_cons_self)
            have hnr : v ∉ prefixVars rest := fun hm => hnv (List.mem_cons_of_mem _ hm)
            rw [he_out v hnr, updateAssign_ne _ hvw]
          · have hagree : AgreeBeforeExist Φ.qprefix w e a := by
              intro x _ hx_lt
              rw [hlev_w, hP, List.append_assoc] at hx_lt
              have hx_in0 : x ∈ prefixVars P₀ := by
                by_contra hnin0
                rw [levelOf_append_right hnin0] at hx_lt
                omega
              have hx_not_rest : x ∉ prefixVars rest := fun hm =>
                (List.nodup_append.mp hnd').2.2 x hx_in0 x
                  (List.mem_cons_of_mem _ (List.mem_append_left _ hm)) rfl
              have hxw : x ≠ w := fun he => hw_not_0 (he ▸ hx_in0)
              rw [he_out x hx_not_rest, updateAssign_ne _ hxw]
            have hresp_eq : U.resp w e = bw := U.respects_prefix w hqw e a hagree
            have hew : U.playAssign e w = bw := by
              dsimp only [UnivStrategy.playAssign]
              simp only [beq_iff_eq.mpr hqw, ↓reduceIte, hresp_eq]
            convert hsat using 1; apply evalMatrix_congr
            intro c _ l _
            by_cases hlw : l.var = w
            · rw [hlw]
              simp only [prefixVars_cons_qexp, List.mem_cons, true_or, ↓reduceIte, hw_not_rest,
                updateAssign_self, hew]
            · by_cases hlr : l.var ∈ prefixVars rest
              · simp [prefixVars, hlw, hlr]
              · simp [prefixVars, hlw, hlr]
      | exist =>
          have hchoose : ∃ bw : Bool, evalPrefixAux rest M (updateAssign a w bw) = true := by
            rcases Bool.or_eq_true_iff.mp ha with hf | ht
            · exact ⟨false, hf⟩
            · exact ⟨true, ht⟩
          obtain ⟨bw, hsub⟩ := hchoose
          obtain ⟨e, he_out, hsat⟩ :=
            evalPrefixAux_true_against_univ U (P₀ ++ [(.exist, w)]) rest P₂ M
              (updateAssign a w bw) hP' hsub
          have he_w : e w = bw := by rw [he_out w hw_not_rest, updateAssign_self]
          have hplay_w : U.playAssign e w = bw := by
            dsimp only [UnivStrategy.playAssign]
            have hbf : (quantOf Φ.qprefix w == some .univ) = false := by rw [hqw]; rfl
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, he_w]
          refine ⟨e, fun v hnv => ?_, ?_⟩
          · have hvw : v ≠ w := fun he => hnv (he ▸ List.mem_cons_self)
            have hnr : v ∉ prefixVars rest := fun hm => hnv (List.mem_cons_of_mem _ hm)
            rw [he_out v hnr, updateAssign_ne _ hvw]
          · convert hsat using 1; apply evalMatrix_congr
            intro c _ l _
            by_cases hlw : l.var = w
            · rw [hlw]
              simp only [prefixVars_cons_qexp, List.mem_cons, true_or, ↓reduceIte, hw_not_rest,
                updateAssign_self, hplay_w]
            · by_cases hlr : l.var ∈ prefixVars rest
              · simp [prefixVars, hlw, hlr]
              · simp [prefixVars, hlw, hlr]

/-- **Winning-Move Exactness on `dualSwitchPCNF`:** every falsifying universal strategy
`U : UnivStrategy (dualSwitchPCNF qs f)` plays `evalQBF qs f` at the root `∀ u = 0`. -/
theorem dualSwitchPCNF_winning_move (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (U : UnivStrategy (dualSwitchPCNF qs f)) (hU : U.falsifies) :
    U.resp 0 (fun _ => false) = evalQBF qs f := by
  let Φ := dualSwitchPCNF qs f
  let bPos := compileQBFBranch 1 qs f
  let bNeg := compileQBFBranch bPos.1 (qs.map (!·))
    (formulaCast (List.length_map _).symm (.neg f))
  have hs1 := compileQBFBranch_spec 1 qs f
  have hs2 := compileQBFBranch_spec bPos.1 (qs.map (!·))
    (formulaCast (List.length_map _).symm (.neg f))
  dsimp only [bPos, bNeg] at hs1 hs2
  have hq0 : quantOf Φ.qprefix 0 = some .univ := by
    dsimp only [Φ, dualSwitchPCNF]; rw [List.append_assoc]; rfl
  have hlev0 : levelOf Φ.qprefix 0 = 0 := by
    dsimp only [Φ, dualSwitchPCNF]; rw [List.append_assoc]; rfl
  have hplay0 : ∀ e : QAssign, U.playAssign e 0 = U.resp 0 (fun _ => false) := fun e => by
    dsimp only [UnivStrategy.playAssign]
    rw [beq_iff_eq.mpr hq0]
    simp only [↓reduceIte]
    exact U.respects_prefix 0 hq0 e _ fun x _ hx => by rw [hlev0] at hx; omega
  cases hresp : U.resp 0 (fun _ => false) with
  | false =>
      cases hqbf : evalQBF qs f with
      | false => rfl
      | true =>
          exfalso
          have hbr := hs1.2.2.2.2 (updateAssign (fun _ => false) 0 false)
          rw [hqbf] at hbr
          obtain ⟨e, _, hsat1⟩ := evalPrefixAux_true_against_univ U
            [(.univ, 0)] bPos.2.1 bNeg.2.1 bPos.2.2 (updateAssign (fun _ => false) 0 false)
            rfl hbr
          have he0 : U.playAssign e 0 = false := by rw [hplay0 e, hresp]
          have hbad := hU e
          have htrue : evalMatrix Φ.matrix (U.playAssign e) = true := by
            change evalMatrix
              (bPos.2.2.map (⟨0, true⟩ :: ·) ++ bNeg.2.2.map (⟨0, false⟩ :: ·))
              (U.playAssign e) = true
            rw [evalMatrix, List.all_append, List.all_map, List.all_map, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · have hpos_t : (bPos.2.2.all
                  ((fun c => QClause.eval c (U.playAssign e)) ∘ (⟨0, true⟩ :: ·))) =
                  evalMatrix bPos.2.2 (U.playAssign e) := by
                dsimp only [evalMatrix]; congr 1; funext c
                simp [QClause.eval, QLit.eval, he0]
              rw [hpos_t]
              convert hsat1 using 1; apply evalMatrix_congr
              intro c hc l hl
              have hln : l.var ∈ prefixVars bPos.2.1 := hs1.2.2.2.1 c hc l hl
              simp only [hln, ↓reduceIte]
            · rw [List.all_eq_true]; intro c _
              dsimp only [Function.comp_def, QClause.eval]
              simp only [List.any_cons, QLit.eval, he0]
              rfl
          rw [htrue] at hbad; cases hbad
  | true =>
      cases hqbf : evalQBF qs f with
      | true => rfl
      | false =>
          exfalso
          have hbr := hs2.2.2.2.2 (updateAssign (fun _ => false) 0 true)
          rw [evalQBF_neg_flip, hqbf] at hbr
          obtain ⟨e, _, hsat2⟩ := evalPrefixAux_true_against_univ U
            ([(.univ, 0)] ++ bPos.2.1) bNeg.2.1 [] bNeg.2.2
            (updateAssign (fun _ => false) 0 true)
            (by dsimp only [Φ, dualSwitchPCNF, bPos, bNeg]; rw [List.append_nil]) hbr
          have he0 : U.playAssign e 0 = true := by rw [hplay0 e, hresp]
          have hbad := hU e
          have htrue : evalMatrix Φ.matrix (U.playAssign e) = true := by
            change evalMatrix
              (bPos.2.2.map (⟨0, true⟩ :: ·) ++ bNeg.2.2.map (⟨0, false⟩ :: ·))
              (U.playAssign e) = true
            rw [evalMatrix, List.all_append, List.all_map, List.all_map, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [List.all_eq_true]; intro c _
              dsimp only [Function.comp_def, QClause.eval]
              simp only [List.any_cons, QLit.eval, he0]
              rfl
            · have hneg_t : (bNeg.2.2.all
                  ((fun c => QClause.eval c (U.playAssign e)) ∘ (⟨0, false⟩ :: ·))) =
                  evalMatrix bNeg.2.2 (U.playAssign e) := by
                dsimp only [evalMatrix]; congr 1; funext c
                simp [QClause.eval, QLit.eval, he0]
              rw [hneg_t]
              convert hsat2 using 1; apply evalMatrix_congr
              intro c hc l hl
              have hln : l.var ∈ prefixVars bNeg.2.1 := hs2.2.2.2.1 c hc l hl
              simp only [hln, ↓reduceIte]
          rw [htrue] at hbad; cases hbad

/-- Every `dualSwitchPCNF qs f` unconditionally admits a valid `QRATExpProof` refutation. -/
theorem dualSwitchPCNF_qratExp_refutable (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) :
    Nonempty (QRATExpProof (dualSwitchPCNF qs f)) :=
  qratExpProof_complete (evalPCNF_dualSwitchPCNF_eq_false qs f)

/-- **Conditional `P = PSPACE` Collapse Criterion (`Chew–Clymo '20`):**
Given any canonical codec `enc` for `(Φ : PCNF, π : QRATExpProof Φ)`, if a polynomial-time
`BinaryMachine` preprocessing block `B` transforms valid `decodeQBF x = some ⟨qs, f⟩` inputs into
valid `enc (dualSwitchPCNF qs f) π` instances (exiting `1` on malformed inputs) and a
polynomial-time `BinaryMachine` strategy extractor `p_ext` computes a winning universal move
`U.resp 0 (fun _ => false)` from `enc Φ π` (on any `PCNF` with `∀ 0` at level `0`), then
`OptimalProofSystems.branchPreprocessProgramBool` puts `SelfReduciblePSPACE.qbfWord` in `P`
(`SATCertificate.InP qbfWord` / `SelfReduciblePSPACE.qbfExists.Evalb ![]`), linking cleanly to
`OrdinaryPSPACE_Q1`–`Q4` while keeping `P ≠ PSPACE` explicitly open. -/
theorem pTime_qratExp_strategy_extraction_implies_inP_qbfWord
    (enc : (Φ : PCNF) → QRATExpProof Φ → BinaryMachine.Word)
    (B : BinaryBlock.Block 2) (hB_pos : 0 < B.len)
    (c₁ k₁ : Nat) (f_gen : BinaryMachine.Word → BinaryMachine.Word)
    (hf_len : ∀ x : BinaryMachine.Word, (f_gen x).length ≤ c₁ * (x.length + 1) ^ k₁)
    (p_ext : BinaryMachine.Program) (c₂ k₂ : Nat)
    (hB_mal : ∀ x : BinaryMachine.Word, decodeQBF x = none →
      ∀ {exB : Fin 2 → Nat},
        BinaryBlock.Installed B (branchPreprocessProgramBool B p_ext false) 1 exB →
        ∃ tf td, tf + 3 ≤ c₁ * (x.length + 10) ^ k₁ ∧
          PNP.ClockedSearch.Executes
            (BinaryMachine.step (branchPreprocessProgramBool B p_ext false))
            (1, [], none, SATUniversalSearch.encodeFields [x] ++ FramedCallLayout.blanks 0) tf
            (exB 1, td))
    (hB_ok : ∀ (x : BinaryMachine.Word) (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      decodeQBF x = some ⟨qs, f⟩ →
      (∃ π : QRATExpProof (dualSwitchPCNF qs f), f_gen x = enc (dualSwitchPCNF qs f) π) ∧
      ∀ {exB : Fin 2 → Nat},
        BinaryBlock.Installed B (branchPreprocessProgramBool B p_ext false) 1 exB →
        ∃ tf M', tf ≤ c₁ * (x.length + 10) ^ k₁ ∧
          PNP.ClockedSearch.Executes
            (BinaryMachine.step (branchPreprocessProgramBool B p_ext false))
            (1, [], none, SATUniversalSearch.encodeFields [x] ++ FramedCallLayout.blanks 0) tf
            (exB 0, [], none, SATUniversalSearch.encodeFields [f_gen x] ++
              FramedCallLayout.blanks M'))
    (hp_ext : ∀ (Φ : PCNF) (π : QRATExpProof Φ),
      quantOf Φ.qprefix 0 = some .univ → levelOf Φ.qprefix 0 = 0 →
      ∃ U : UnivStrategy Φ, U.falsifies ∧
        BinaryMachine.evaluate p_ext (enc Φ π) (c₂ * ((enc Φ π).length + 1) ^ k₂) =
          some (U.resp 0 (fun _ => false))) :
    SATCertificate.InP qbfWord ∧ qbfExists.Evalb (M := Nat) ![] := by
  let p := branchPreprocessProgramBool B p_ext false
  let K := k₁ + k₁ * k₂ + 1
  let C := c₁ * 10 ^ k₁ + c₂ * (c₁ + 1) ^ k₂ + 3
  have hInP : SATCertificate.InP qbfWord := by
    refine ⟨p, C, K, fun x => ?_⟩
    have hM1 : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h1_K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ hM1
    have hpow1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right hM1 (by clear * -; omega)
    have hpow_mul : ((x.length + 1) ^ k₁) ^ k₂ ≤ (x.length + 1) ^ K := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hM1 (by clear * -; omega)
    have h10 : x.length + 10 ≤ 10 * (x.length + 1) := by omega
    have ht1 : c₁ * (x.length + 10) ^ k₁ ≤ c₁ * 10 ^ k₁ * (x.length + 1) ^ K := by
      have h1 := Nat.pow_le_pow_left h10 k₁
      rw [Nat.mul_pow] at h1
      calc c₁ * (x.length + 10) ^ k₁
          ≤ c₁ * (10 ^ k₁ * (x.length + 1) ^ k₁) := Nat.mul_le_mul_left c₁ h1
        _ = (c₁ * 10 ^ k₁) * (x.length + 1) ^ k₁ := (Nat.mul_assoc _ _ _).symm
        _ ≤ (c₁ * 10 ^ k₁) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hpow1
    have hfx_1 : (f_gen x).length + 1 ≤ (c₁ + 1) * (x.length + 1) ^ k₁ := by
      have hfx := hf_len x
      have h1 : 1 ≤ (x.length + 1) ^ k₁ := Nat.one_le_pow k₁ _ hM1
      rw [Nat.add_one_mul]
      exact Nat.add_le_add hfx h1
    have ht2 : c₂ * ((f_gen x).length + 1) ^ k₂ ≤ c₂ * (c₁ + 1) ^ k₂ * (x.length + 1) ^ K := by
      have h1 := Nat.pow_le_pow_left hfx_1 k₂
      rw [Nat.mul_pow] at h1
      calc c₂ * ((f_gen x).length + 1) ^ k₂
          ≤ c₂ * ((c₁ + 1) ^ k₂ * ((x.length + 1) ^ k₁) ^ k₂) := Nat.mul_le_mul_left c₂ h1
        _ = (c₂ * (c₁ + 1) ^ k₂) * ((x.length + 1) ^ k₁) ^ k₂ := (Nat.mul_assoc _ _ _).symm
        _ ≤ (c₂ * (c₁ + 1) ^ k₂) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hpow_mul
    cases hdec : decodeQBF x with
    | none =>
        rw [qbfWord_malformed hdec]
        refine branchPreprocessBool_exit1 hB_pos p_ext false fun hi => ?_
        obtain ⟨tf, td, htf, hex⟩ := hB_mal x hdec hi
        have hle : tf + 3 ≤ C * (x.length + 1) ^ K := by
          have : 3 ≤ 3 * (x.length + 1) ^ K := by simpa using Nat.mul_le_mul_left 3 h1_K
          dsimp only [C]; rw [Nat.add_mul, Nat.add_mul]; omega
        exact ⟨tf, td, hle, hex⟩
    | some qf =>
        rcases qf with ⟨qs, f⟩
        have hxs := decodeQBF_sound hdec
        have hqw : qbfWord x = evalQBF qs f := by rw [hxs, qbfWord_encode_eq_evalQBF]
        rw [hqw]
        obtain ⟨⟨π, hfg⟩, hrun⟩ := hB_ok x qs f hdec
        have hq0 : quantOf (dualSwitchPCNF qs f).qprefix 0 = some .univ := by
          dsimp only [dualSwitchPCNF]; rw [List.append_assoc]; rfl
        have hlev0 : levelOf (dualSwitchPCNF qs f).qprefix 0 = 0 := by
          dsimp only [dualSwitchPCNF]; rw [List.append_assoc]; rfl
        obtain ⟨U, hUf, hevU⟩ := hp_ext (dualSwitchPCNF qs f) π hq0 hlev0
        have hwin : U.resp 0 (fun _ => false) = evalQBF qs f :=
          dualSwitchPCNF_winning_move qs f U hUf
        rw [hwin, ← hfg] at hevU
        refine branchPreprocessBool_exit0 hB_pos p_ext false (fun hi => ?_) hevU
        obtain ⟨tf, M', htf, hex⟩ := hrun hi
        have hle : tf + 2 + c₂ * ((f_gen x).length + 1) ^ k₂ ≤ C * (x.length + 1) ^ K := by
          have h3 : 2 ≤ 3 * (x.length + 1) ^ K := by
            have := Nat.mul_le_mul_left 3 h1_K; omega
          dsimp only [C]; rw [Nat.add_mul, Nat.add_mul]; omega
        exact ⟨tf, M', hle, hex⟩
  exact ⟨hInP, inP_qbfWord_iff_qbfExists.mp hInP⟩

section
open FFL.FirstOrder FFL.FirstOrder.Arithmetic
/-- Open-question status check: `pTime_qratExp_strategy_extraction_implies_inP_qbfWord` links
directly to `OrdinaryPSPACE_Q1`–`Q4` while keeping `SATCertificate.InP qbfWord` / `¬ InP qbfWord`
explicitly undecided. -/
theorem ordinaryPSPACE_Q3_of_inP_qbfWord (h : SATCertificate.InP qbfWord)
    (hQ3 : OrdinaryPSPACE_Q3) :
    ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  hQ3 (inP_qbfWord_iff_qbfExists.mp h)
end

/-! ## Section 5: Synthesis — Contrasting `∀Exp+Res`/`IR-calc` with `QRAT + ∀Exp` -/

/-- **`QRAT + ∀Exp` Strategy-Extraction Hardness Synthesis (`Chew–Clymo '20`):**
1. **`∀Exp` semantics & `QRAT + ∀Exp` soundness/completeness:** `expandUnivSinglePCNF` and
   `expandAllUnivPCNF` preserve `evalPCNF` exactly; both `QRATExpProof` and
   `InterleavedQRATExpProof` are sound and complete (`qratExpProof_sound`,
   `interleavedQRATExpProof_sound`, `qratExpProof_complete`).
2. **Sharp contrast with `∀Exp+Res` & `IR-calc`:** `ForallExpResProof` and `IRCalcProof` admit
   constructive winning universal strategy extraction, whereas `1`-expansion `QRATExpProof`
   breaks `EF` feasible interpolation (`chewClymo_singleUnivExp_breaks_ef_interpolation`).
3. **`dualSwitchPCNF` `P = PSPACE` reduction:** `dualSwitchPCNF qs f` is unconditionally false,
   forces every winning universal move at root `0` to equal `evalQBF qs f`, and yields
   `SATCertificate.InP SelfReduciblePSPACE.qbfWord` under polynomial-time strategy extraction
   (`pTime_qratExp_strategy_extraction_implies_inP_qbfWord`), keeping `P ≠ PSPACE` open. -/
theorem qrat_strategy_extraction_hardness_synthesis :
    (∀ (Φ : PCNF) (u : Nat), evalPCNF (expandUnivSinglePCNF Φ u) = evalPCNF Φ) ∧
    (∀ (Φ : PCNF), evalPCNF (expandAllUnivPCNF Φ) = evalPCNF Φ ∧
      prefixUnivVars (expandAllUnivPCNF Φ).qprefix = []) ∧
    (∀ {Φ : PCNF}, QRATExpProof Φ → evalPCNF Φ = false) ∧
    (∀ {Φ : PCNF}, InterleavedQRATExpProof Φ → evalPCNF Φ = false) ∧
    (∀ {Φ : PCNF}, evalPCNF Φ = false → Nonempty (QRATExpProof Φ)) ∧
    (∀ (Φ : PCNF), ForallExpResProof Φ → ∃ S : UnivStrategy Φ, S.falsifies) ∧
    (∀ (Φ : PCNF), IRCalcProof Φ → ∃ S : UnivStrategy Φ, S.falsifies) ∧
    (∀ (C : CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : PEFDeriv (splitCNFPForms (C.toDisjointPair.splitCNF n)) PForm.bot,
        π.proofSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ OneExpQRATAdmitsPolyCircuitStrategy) ∧
    (∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      evalPCNF (dualSwitchPCNF qs f) = false ∧
      (∀ U : UnivStrategy (dualSwitchPCNF qs f), U.falsifies →
        U.resp 0 (fun _ => false) = evalQBF qs f) ∧
      Nonempty (QRATExpProof (dualSwitchPCNF qs f))) :=
  ⟨fun Φ u => evalPCNF_expandUnivSinglePCNF Φ u,
   fun Φ => expandAllUnivPCNF_spec Φ,
   fun π => qratExpProof_sound π,
   fun π => interleavedQRATExpProof_sound π,
   fun h => qratExpProof_complete h,
   fun _ π => by
     obtain ⟨π', _⟩ := irCalc_p_simulates_forallExpRes π
     exact ⟨_, irCalc_extracts_winning_strategy π'⟩,
   fun _ π => ⟨_, irCalc_extracts_winning_strategy π⟩,
   chewClymo_singleUnivExp_breaks_ef_interpolation.2.2,
   fun qs f => ⟨evalPCNF_dualSwitchPCNF_eq_false qs f,
     fun U hU => dualSwitchPCNF_winning_move qs f U hU,
     dualSwitchPCNF_qratExp_refutable qs f⟩⟩

/-! ## Section 6: Propositional List Combinators (`irConj`, `irDisj`, `irIte`) -/

/-- Big conjunction of a list of propositional formulas encoded as `¬(x₁ → ... → xₙ → ⊥)`. -/
def irConj (xs : List PForm) : PForm :=
  (PForm.wrapImp xs PForm.bot).neg

/-- Big disjunction of a list of propositional formulas encoded as `¬x₁ → ... → ¬xₙ → ⊥`. -/
def irDisj (xs : List PForm) : PForm :=
  PForm.wrapImp (xs.map PForm.neg) PForm.bot

/-- Conditional branch formula `(c → t) ∧ (¬c → e)`. -/
def irIte (c t e : PForm) : PForm :=
  (c.imp t).and (c.neg.imp e)

/-- Polynomial formula-size bound for `irConj xs`. -/
theorem irConj_formSize_le (xs : List PForm) (M : Nat) (hM : ∀ x ∈ xs, x.formSize ≤ M) :
    (irConj xs).formSize ≤ xs.length * (M + 1) + 3 := by
  have hsum : (xs.map PForm.formSize).sum ≤ xs.length * M := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := hM x List.mem_cons_self
        have hxs := ih fun y hy => hM y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  dsimp only [irConj]; rw [PForm.formSize_neg, PForm.formSize_wrapImp]
  have hmul : xs.length * M + xs.length = xs.length * (M + 1) := by ring
  have hbot : PForm.bot.formSize = 1 := rfl; clear * - hsum hmul hbot; omega

/-- Polynomial formula-size bound for `irDisj xs`. -/
theorem irDisj_formSize_le (xs : List PForm) (M : Nat) (hM : ∀ x ∈ xs, x.formSize ≤ M) :
    (irDisj xs).formSize ≤ xs.length * (M + 3) + 1 := by
  have hsum : ((xs.map PForm.neg).map PForm.formSize).sum ≤ xs.length * (M + 2) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := hM x List.mem_cons_self
        have hxs := ih fun y hy => hM y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, List.length_cons, PForm.formSize_neg,
          Nat.add_mul, Nat.one_mul]; omega
  dsimp only [irDisj]; rw [PForm.formSize_wrapImp, List.length_map]
  have hmul : xs.length * (M + 2) + xs.length = xs.length * (M + 3) := by ring
  have hbot : PForm.bot.formSize = 1 := rfl; clear * - hsum hmul hbot; omega

/-- Variable upper bound for `irConj xs`. -/
theorem irConj_maxVarSucc_le {N : Nat} (xs : List PForm) (h : ∀ x ∈ xs, x.maxVarSucc ≤ N) :
    (irConj xs).maxVarSucc ≤ N := by
  refine PForm.maxVarSucc_le_of_all_lt fun v hv => ?_
  dsimp only [irConj, PForm.neg] at hv; simp only [PForm.occursIn, Bool.or_false] at hv
  have hw : ∀ (ys : List PForm) (g : PForm), (∀ y ∈ ys, y.maxVarSucc ≤ N) → g.maxVarSucc ≤ N →
      (PForm.wrapImp ys g).occursIn v = true → v < N := by
    intro ys g hys hg hvo
    induction ys with
    | nil => exact Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hvo) hg
    | cons y ys ih =>
        simp only [PForm.wrapImp_cons, PForm.occursIn, Bool.or_eq_true] at hvo
        rcases hvo with hy | hys'
        · exact Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hy) (hys y List.mem_cons_self)
        · exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hys'
  exact hw xs PForm.bot h (Nat.zero_le N) hv

/-- Variable upper bound for `irDisj xs`. -/
theorem irDisj_maxVarSucc_le {N : Nat} (xs : List PForm) (h : ∀ x ∈ xs, x.maxVarSucc ≤ N) :
    (irDisj xs).maxVarSucc ≤ N := by
  have h' : (irConj (xs.map PForm.neg)).maxVarSucc ≤ N := by
    refine irConj_maxVarSucc_le _ fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    simpa [PForm.neg, PForm.maxVarSucc] using h x hx
  dsimp only [irConj, PForm.neg, PForm.maxVarSucc] at h'
  exact (Nat.max_le.mp h').1

/-- Variable upper bound for `irIte c t e`. -/
theorem irIte_maxVarSucc_le {N : Nat} {c t e : PForm}
    (hc : c.maxVarSucc ≤ N) (ht : t.maxVarSucc ≤ N) (he : e.maxVarSucc ≤ N) :
    (irIte c t e).maxVarSucc ≤ N := by
  simp [irIte, PForm.and, PForm.neg, PForm.maxVarSucc, hc, ht, he]

private def elimWrapId_qr2 (Ξ : List PForm) :
    (xs : List PForm) → (∀ x ∈ xs, FDeriv Ξ x) →
    ∀ {goal : PForm}, FDeriv Ξ (PForm.wrapImp xs goal) → FDeriv Ξ goal
  | [], _, _, d => d
  | x :: xs, hxs, _, d =>
      elimWrapId_qr2 Ξ xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        (.mp d (hxs x List.mem_cons_self))

private theorem elimWrapId_treeSize_qr2 (Ξ : List PForm) (M : Nat) :
    ∀ (xs : List PForm), (∀ x ∈ xs, x.formSize ≤ M) →
    ∀ (hxs : ∀ x, x ∈ xs → FDeriv Ξ x) (B : Nat), (∀ x (hx : x ∈ xs), (hxs x hx).treeSize ≤ B) →
    ∀ {goal : PForm} (d : FDeriv Ξ (PForm.wrapImp xs goal)),
    (elimWrapId_qr2 Ξ xs hxs d).treeSize ≤
      d.treeSize + xs.length * (B + xs.length * (M + 1) + goal.formSize)
  | [], _, _, _, _, _, d => by
      dsimp only [elimWrapId_qr2]; rw [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact le_refl _
  | x :: xs, hM, hxs, B, hB, goal, d => by
      have hx := hB x List.mem_cons_self
      have ih := elimWrapId_treeSize_qr2 Ξ M xs (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) B
        (fun y hy => hB y (List.mem_cons_of_mem _ hy)) (.mp d (hxs x List.mem_cons_self))
      have hw : (PForm.wrapImp xs goal).formSize ≤ xs.length * (M + 1) + goal.formSize := by
        clear * - hM; induction xs with
        | nil => simp
        | cons y ys ihy =>
            have h1 := hM y (List.mem_cons_of_mem _ List.mem_cons_self)
            have h2 := ihy fun z hz => hM z (List.mem_cons.mp hz |>.elim
              (fun e => e ▸ List.mem_cons_self)
              (fun hz2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz2)))
            simp only [PForm.wrapImp_cons, PForm.formSize, List.length_cons, Nat.add_mul,
              Nat.one_mul]; omega
      simp only [elimWrapId_qr2, FDeriv.treeSize, List.length_cons] at ih ⊢
      have hL := Nat.mul_le_mul_right (M + 1) (Nat.le_succ xs.length)
      rw [Nat.succ_eq_add_one] at hL
      have hmul : xs.length * (B + xs.length * (M + 1) + goal.formSize) ≤
          xs.length * (B + (xs.length + 1) * (M + 1) + goal.formSize) :=
        Nat.mul_le_mul_left _ (by clear * - hL; omega)
      have hsm : d.treeSize + (hxs x List.mem_cons_self).treeSize +
          (PForm.wrapImp xs goal).formSize ≤
          d.treeSize + (B + (xs.length + 1) * (M + 1) + goal.formSize) := by
        have hstep : xs.length * (M + 1) + M + 1 = (xs.length + 1) * (M + 1) := by ring
        clear * - hx hw hstep; omega
      have hres := le_trans ih (Nat.add_le_add hsm hmul)
      rwa [show d.treeSize + (B + (xs.length + 1) * (M + 1) + goal.formSize) +
          xs.length * (B + (xs.length + 1) * (M + 1) + goal.formSize) =
          d.treeSize + (xs.length + 1) * (B + (xs.length + 1) * (M + 1) + goal.formSize) by ring]
        at hres

/-- Derive `irConj xs` from pointwise derivations of every element `x ∈ xs`. -/
def irConjIntro (Γ : List PForm) (xs : List PForm)
    (hxs : ∀ x ∈ xs, FDeriv Γ x) : FDeriv Γ (irConj xs) :=
  fDeriv_deduction_cons (PForm.wrapImp xs PForm.bot)
    (elimWrapId_qr2 (PForm.wrapImp xs PForm.bot :: Γ) xs
      (fun x hx => (hxs x hx).weaken fun _ h => List.mem_cons_of_mem _ h)
      (.hyp _ (PForm.wrapImp xs PForm.bot) List.mem_cons_self))

/-- Polynomial tree-size bound for `irConjIntro`. -/
theorem irConjIntro_treeSize_le (Γ : List PForm) (xs : List PForm)
    (hxs : ∀ x ∈ xs, FDeriv Γ x) (M B : Nat) (hB1 : 1 ≤ B) (hM1 : 1 ≤ M)
    (hM : ∀ x ∈ xs, x.formSize ≤ M) (hB : ∀ x (hx : x ∈ xs), (hxs x hx).treeSize ≤ B) :
    (irConjIntro Γ xs hxs).treeSize ≤ 1000 * (xs.length + 1) ^ 3 * (M + 1) ^ 2 * B := by
  let dBase : FDeriv (PForm.wrapImp xs PForm.bot :: Γ) (PForm.wrapImp xs PForm.bot) :=
    .hyp _ (PForm.wrapImp xs PForm.bot) List.mem_cons_self
  let dElim := elimWrapId_qr2 (PForm.wrapImp xs PForm.bot :: Γ) xs
    (fun x hx => (hxs x hx).weaken fun _ h => List.mem_cons_of_mem _ h) dBase
  have hd := fDeriv_deduction_cons_treeSize_le (PForm.wrapImp xs PForm.bot) dElim
  have hel := elimWrapId_treeSize_qr2 (PForm.wrapImp xs PForm.bot :: Γ) M xs hM
    (fun x hx => (hxs x hx).weaken fun _ h => List.mem_cons_of_mem _ h) B
    (fun x hx => by rw [FDeriv.treeSize_weaken]; exact hB x hx) dBase
  have hwf : (PForm.wrapImp xs PForm.bot).formSize ≤ xs.length * (M + 1) + 1 := by
    have := irConj_formSize_le xs M hM; simp only [irConj, PForm.neg, PForm.formSize] at this; omega
  have hhyp : dBase.treeSize = (PForm.wrapImp xs PForm.bot).formSize := rfl
  rw [hhyp] at hel
  change dElim.treeSize ≤ (PForm.wrapImp xs PForm.bot).formSize +
    xs.length * (B + xs.length * (M + 1) + PForm.bot.formSize) at hel
  set L := xs.length + 1
  have hbot1 : PForm.bot.formSize = 1 := rfl
  have h1 : dElim.treeSize ≤ 4 * L ^ 2 * (M + 1) * B := by
    rw [hbot1] at hel
    set W := L * (M + 1) * B
    have hL2 : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
    have hb : B ≤ W := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have hlm : L * (M + 1) ≤ W := Nat.le_mul_of_pos_right _ hB1
    have hw1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB1
    have hxsL : xs.length * (M + 1) ≤ L * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3W : B + xs.length * (M + 1) + 1 ≤ 3 * W := by omega
    have hm : xs.length * (B + xs.length * (M + 1) + 1) ≤ L * (3 * W) := Nat.mul_le_mul (by omega) h3W
    have hLU : L * W = L ^ 2 * (M + 1) * B := by dsimp [W]; rw [Nat.pow_two]; ring
    have hwf2 : (PForm.wrapImp xs PForm.bot).formSize ≤ L ^ 2 * (M + 1) * B := by
      have h0 : xs.length * (M + 1) + 1 ≤ L * (M + 1) := by
        have : L * (M + 1) = xs.length * (M + 1) + (M + 1) := by dsimp [L]; ring
        clear * - this hM1; omega
      have h1' : L * (M + 1) ≤ L ^ 2 * (M + 1) * B :=
        le_trans (Nat.mul_le_mul_right (M + 1) hL2) (Nat.le_mul_of_pos_right _ hB1)
      clear * - hwf h0 h1'; omega
    have h3U : L * (3 * W) = 3 * (L ^ 2 * (M + 1) * B) := by rw [← hLU]; ring
    rw [h3U] at hm; rw [show 4 * L ^ 2 * (M + 1) * B = 4 * (L ^ 2 * (M + 1) * B) by ring]
    clear * - hel hwf2 hm; omega
  have hc1 : 64 * ((PForm.wrapImp xs PForm.bot).formSize + 1) ≤ 128 * L * (M + 1) := by
    have hL1 : M + 1 ≤ L * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hxsL : xs.length * (M + 1) + (M + 1) = L * (M + 1) := by dsimp [L]; ring
    have h2 : (PForm.wrapImp xs PForm.bot).formSize + 1 ≤ 2 * (L * (M + 1)) := by omega
    have h64 := Nat.mul_le_mul_left 64 h2
    rwa [show 64 * (2 * (L * (M + 1))) = 128 * L * (M + 1) by ring] at h64
  calc (irConjIntro Γ xs hxs).treeSize
      ≤ (128 * L * (M + 1)) * (4 * L ^ 2 * (M + 1) * B) := le_trans hd (Nat.mul_le_mul hc1 h1)
    _ = 512 * L ^ 3 * (M + 1) ^ 2 * B := by ring
    _ ≤ 1000 * L ^ 3 * (M + 1) ^ 2 * B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

private def wrapImpFromNegMem_qr2 (Γ : List PForm) (x : PForm) :
    (ys : List PForm) → x ∈ ys → FDeriv (x.neg :: Γ) (PForm.wrapImp ys PForm.bot)
  | [], h => absurd h (List.not_mem_nil)
  | y :: ys, h =>
      if hy : y = x then
        hy ▸ fDeriv_deduction_cons x
          (.mp (fDeriv_efq (x :: x.neg :: Γ) (PForm.wrapImp ys PForm.bot))
            (.mp (.hyp _ x.neg (List.mem_cons_of_mem _ List.mem_cons_self))
              (.hyp _ x List.mem_cons_self)))
      else
        fDeriv_liftImp y
          (wrapImpFromNegMem_qr2 Γ x ys ((List.mem_cons.mp h).resolve_left (Ne.symm hy)))

private theorem wrapImpFromNegMem_treeSize_qr2 (Γ : List PForm) (x : PForm) (M : Nat)
    (hM1 : 1 ≤ M) (hx : x.formSize ≤ M) :
    ∀ (ys : List PForm) (h : x ∈ ys), (∀ y ∈ ys, y.formSize ≤ M) →
    (wrapImpFromNegMem_qr2 Γ x ys h).treeSize ≤ 30000 * (ys.length + 1) ^ 2 * (M + 1) ^ 2
  | [], h, _ => absurd h (List.not_mem_nil)
  | y :: ys, h, hys => by
      have hyM := hys y List.mem_cons_self
      have hysM : ∀ z ∈ ys, z.formSize ≤ M := fun z hz => hys z (List.mem_cons_of_mem _ hz)
      have hwrap : (PForm.wrapImp ys PForm.bot).formSize ≤ ys.length * (M + 1) + 1 := by
        clear * - hysM; induction ys with
        | nil => simp [PForm.formSize]
        | cons z zs ih =>
            have h1 := hysM z List.mem_cons_self
            have h2 := ih fun w hw => hysM w (List.mem_cons_of_mem _ hw)
            simp only [PForm.wrapImp_cons, PForm.formSize, List.length_cons, Nat.add_mul,
              Nat.one_mul]; omega
      dsimp only [wrapImpFromNegMem_qr2]
      by_cases hy : y = x
      · subst hy; simp only [↓reduceDIte]
        have hd := fDeriv_deduction_cons_treeSize_le y
          (.mp (fDeriv_efq (y :: y.neg :: Γ) (PForm.wrapImp ys PForm.bot))
            (.mp (.hyp _ y.neg (List.mem_cons_of_mem _ List.mem_cons_self))
              (.hyp _ y List.mem_cons_self)))
        have hef := fDeriv_efq_treeSize_le (y :: y.neg :: Γ) (PForm.wrapImp ys PForm.bot)
        simp only [FDeriv.treeSize, PForm.formSize] at hd
        have hbot1 : PForm.bot.formSize = 1 := rfl
        have h1 : 64 * (y.formSize + 1) ≤ 128 * (ys.length + 2) * (M + 1) := by nlinarith
        have h2 : (fDeriv_efq (y :: y.neg :: Γ) (PForm.wrapImp ys PForm.bot)).treeSize +
            ((1 + y.formSize + 1) + y.formSize + PForm.bot.formSize) +
            (PForm.wrapImp ys PForm.bot).formSize ≤ 120 * (ys.length + 2) * (M + 1) := by nlinarith
        calc (fDeriv_deduction_cons y _).treeSize
            ≤ (128 * (ys.length + 2) * (M + 1)) * (120 * (ys.length + 2) * (M + 1)) :=
              le_trans hd (Nat.mul_le_mul h1 h2)
          _ ≤ 30000 * (ys.length + 1 + 1) ^ 2 * (M + 1) ^ 2 := by
              rw [Nat.pow_two, Nat.pow_two]; nlinarith
      · simp only [hy, ↓reduceDIte, List.length_cons]
        let hmem := (List.mem_cons.mp h).resolve_left (Ne.symm hy)
        let dSub := wrapImpFromNegMem_qr2 Γ x ys hmem
        have ih := wrapImpFromNegMem_treeSize_qr2 Γ x M hM1 hx ys hmem hysM
        change dSub.treeSize ≤ _ at ih; change (fDeriv_liftImp y dSub).treeSize ≤ _
        rw [fDeriv_liftImp_treeSize]
        have hM2 : M + 1 ≤ (M + 1) ^ 2 := Nat.le_self_pow (by decide) _
        have hstep : 3 * (PForm.wrapImp ys PForm.bot).formSize + 2 * y.formSize + 3 ≤
            10 * (ys.length + 1) * (M + 1) := by nlinarith
        have hdiff : 10 * (ys.length + 1) * (M + 1) ≤ 30000 * (2 * ys.length + 3) * (M + 1) ^ 2 :=
          Nat.mul_le_mul (by omega : 10 * (ys.length + 1) ≤ 30000 * (2 * ys.length + 3)) hM2
        have hsq : 30000 * (ys.length + 1 + 1) ^ 2 * (M + 1) ^ 2 =
            30000 * (ys.length + 1) ^ 2 * (M + 1) ^ 2 +
              30000 * (2 * ys.length + 3) * (M + 1) ^ 2 := by ring
        clear * - ih hstep hdiff hsq; omega

/-- Project an arbitrary conjunct `x ∈ xs` out of `FDeriv Γ (irConj xs)`. -/
def irConjElim {Γ : List PForm} {xs : List PForm} {x : PForm}
    (d : FDeriv Γ (irConj xs)) (hx : x ∈ xs) : FDeriv Γ x :=
  .mp (.axDN Γ x)
    (fDeriv_deduction_cons x.neg
      (.mp (d.weaken fun _ h => List.mem_cons_of_mem _ h) (wrapImpFromNegMem_qr2 Γ x xs hx)))

/-- Polynomial tree-size bound for `irConjElim`. -/
theorem irConjElim_treeSize_le {Γ : List PForm} {xs : List PForm} {x : PForm}
    (d : FDeriv Γ (irConj xs)) (hx : x ∈ xs) (M : Nat) (hM1 : 1 ≤ M)
    (hxs : ∀ y ∈ xs, y.formSize ≤ M) :
    (irConjElim d hx).treeSize ≤ 6000000 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1) := by
  have hxM := hxs x hx
  have hw := wrapImpFromNegMem_treeSize_qr2 Γ x M hM1 hxM xs hx hxs
  let dW := d.weaken (Γ' := x.neg :: Γ) fun _ h => List.mem_cons_of_mem _ h
  have hd := fDeriv_deduction_cons_treeSize_le x.neg (.mp dW (wrapImpFromNegMem_qr2 Γ x xs hx))
  have hdw : dW.treeSize = d.treeSize := FDeriv.treeSize_weaken _ _
  have hax : (FDeriv.axDN Γ x).treeSize ≤ 2 * M + 6 := by
    simp only [FDeriv.treeSize, PForm.formSize]; omega
  dsimp only [irConjElim, FDeriv.treeSize]
  simp only [FDeriv.treeSize, PForm.formSize_neg, PForm.formSize] at hd
  have hL1 : 1 ≤ (xs.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hM2 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hLM1 : 1 ≤ (xs.length + 1) ^ 2 * (M + 1) ^ 2 := Nat.mul_pos hL1 hM2
  have hc1 : 64 * (x.formSize + 2 + 1) ≤ 192 * (M + 1) := by omega
  have hc2 : dW.treeSize + (wrapImpFromNegMem_qr2 Γ x xs hx).treeSize + 1 ≤
      30005 * (xs.length + 1) ^ 2 * (M + 1) ^ 2 * (d.treeSize + 1) := by
    set V := (xs.length + 1) ^ 2 * (M + 1) ^ 2 * (d.treeSize + 1)
    have hV1 : 1 ≤ V := Nat.mul_pos hLM1 (by omega)
    have hd1 : dW.treeSize ≤ V := by
      have := Nat.le_mul_of_pos_left (d.treeSize + 1) hLM1
      rw [hdw]; clear * - this; omega
    have hw1 : (wrapImpFromNegMem_qr2 Γ x xs hx).treeSize ≤ 30000 * V := by
      have hm := Nat.mul_le_mul_right (d.treeSize + 1) hw
      have hp : (wrapImpFromNegMem_qr2 Γ x xs hx).treeSize ≤
          (wrapImpFromNegMem_qr2 Γ x xs hx).treeSize * (d.treeSize + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      rw [show 30000 * (xs.length + 1) ^ 2 * (M + 1) ^ 2 * (d.treeSize + 1) = 30000 * V by
        dsimp [V]; ring] at hm
      clear * - hm hp; omega
    rw [show 30005 * (xs.length + 1) ^ 2 * (M + 1) ^ 2 * (d.treeSize + 1) = 30005 * V by
      dsimp [V]; ring]
    clear * - hd1 hw1 hV1; omega
  have hd3 : (fDeriv_deduction_cons x.neg (.mp dW (wrapImpFromNegMem_qr2 Γ x xs hx))).treeSize ≤
      5760960 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1) := by
    calc _ ≤ (192 * (M + 1)) * (30005 * (xs.length + 1) ^ 2 * (M + 1) ^ 2 * (d.treeSize + 1)) :=
          le_trans hd (Nat.mul_le_mul hc1 hc2)
      _ = 5760960 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1) := by ring
  have hMp : M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow (by decide) _
  set U := (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1)
  have hU : 2 * M + 6 + x.formSize ≤ 200000 * U := by
    have ha : 3 * M + 6 ≤ 200000 * (M + 1) ^ 3 := by clear * - hMp hM1; omega
    have hb := Nat.le_mul_of_pos_left (200000 * (M + 1) ^ 3) hL1
    have hc := Nat.le_mul_of_pos_right ((xs.length + 1) ^ 2 * (200000 * (M + 1) ^ 3))
      (show 0 < d.treeSize + 1 by omega)
    rw [show (xs.length + 1) ^ 2 * (200000 * (M + 1) ^ 3) * (d.treeSize + 1) = 200000 * U by
      dsimp [U]; ring] at hc
    clear * - hxM ha hb hc; omega
  rw [show 5760960 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1) = 5760960 * U by
    dsimp [U]; ring] at hd3
  rw [show 6000000 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (d.treeSize + 1) = 6000000 * U by
    dsimp [U]; ring]
  change (FDeriv.axDN Γ x).treeSize +
    (fDeriv_deduction_cons x.neg (.mp dW (wrapImpFromNegMem_qr2 Γ x xs hx))).treeSize +
    x.formSize ≤ 6000000 * U
  clear * - hax hxM hU hd3; omega

end PNP.QRATStrategyExtractionHardness
