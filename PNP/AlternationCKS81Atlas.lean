/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SecondOrderPSpaceExpArith
import PNP.SATTimeSpaceTradeoff

/-!
# Alternation (Chandra–Kozen–Stockmeyer 1981): Atlas

This capstone bundles the formalization of Chandra, Kozen, and Stockmeyer, *Alternation*
(J. ACM 28(1):114–133, 1981, `doi:10.1145/322234.322243`; preliminary version FOCS 1976),
developed in `PNP.CKSAlternatingTMCore`, `PNP.CKSAlternatingTimeVsSpaceCore`, and
`PNP.CKSAPTimeEqPSPACETheorem`, and connects it to published modules of this repository.

1. **Bridges to the published `PSPACE` development.**
   * `PNP.SelfReduciblePSPACE`: the raw-word `TQBF` language `qbfWord` on canonical encodings
     is decided by the alternating evaluator `qbfATM` at depth `|qs|` (`qbfWord_eq_qbfATM`).
   * `PNP.SecondOrderPSpaceExpArith`: arbitrary (non-prenex) quantified Boolean formulas of the
     quantified propositional calculus `G` are evaluated by an alternating machine
     (`gqbfATM`) at depth equal to their syntactic size (`gqbfATM_eval`), hence by path replay
     in space equal to their size (`gqbf_in_dspace`).
2. **Bridge to `PNP.SATTimeSpaceTradeoff`.** The repository's concrete `BinaryMachine` programs
   are deterministic machines in the sense of `PNP.CKSAlternatingTMCore.DTM` (`bmDTM`), the
   published space measure `SpaceBounded` is a size bound on configurations
   (`spaceBounded_iff`), and every space-bounded run `stepNSpace` is an active path of the
   induced configuration graph (`reach_of_stepNSpace`), so the CKS simulations apply to them.
3. **Atlas (`cks81_atlas`).** One statement collecting duality and complement closure, the
   zero-overhead embeddings, the four time–space simulations, the class identities in
   two-way simulation form, bounded alternation, and the `TQBF`/`CVP` evaluators.

**Scope caveats.**
* Alternating, nondeterministic, and deterministic classes are defined on concrete finite
  `TapeATM`s (read-only input tape, one work tape) and one-tape `DTM1`s. The deterministic
  simulators (path replay, bottom-up fixed point) are Lean functions with explicit storage and
  operation accounting, and the alternating simulators (midpoint splitting, tableau
  verification, quantifier blocks) are configuration-graph machines with measured
  configuration sizes. Compiling these back to tape machines with constant-factor overhead is
  not formalized, so the class identities are stated as two-way simulations, not as literal
  equalities of `TapeATM` classes.
* Space classes require every computation path to halt; CKS's clock construction for
  space-constructible bounds is not formalized. Midpoint splitting runs over index encodings of
  a finite configuration enumeration; tableau verification reads input cells by position.
* The separations `P ≠ PSPACE` and `ALOGSPACE ≠ APTIME` (equivalently `P ≠ PSPACE`) remain open;
  they are recorded as propositions (`PNeqPSPACE`) and not asserted.
-/

namespace PNP.AlternationCKS81Atlas

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bridge to `PNP.SelfReduciblePSPACE` -/

open PNP.FiniteSearch in
/-- **`TQBF` on raw words.** The published raw-word `TQBF` language agrees with the alternating
evaluator on canonical encodings. -/
theorem qbfWord_eq_qbfATM (qs : List Bool) (f : Formula qs.length) :
    PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
      qbfATM.eval qs.length ⟨qs, f⟩ := by
  rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF, qbfATM_eval]

open PNP.FiniteSearch in
/-- Every computation path of the `TQBF` evaluator halts within `|qs|` steps. -/
theorem qbfATM_halts : ∀ (qs : List Bool) (f : Formula qs.length),
    qbfATM.HaltsIn qs.length ⟨qs, f⟩
  | [], f => by
    show (if f.eval Fin.elim0 = true then Mode.acc else Mode.rej) = .acc ∨
      (if f.eval Fin.elim0 = true then Mode.acc else Mode.rej) = .rej
    split_ifs <;> simp
  | q :: qs, f => by
    refine Or.inr (Or.inr fun d hd => ?_)
    have hn : qbfATM.next ⟨q :: qs, f⟩ = [⟨qs, f.restrict false⟩, ⟨qs, f.restrict true⟩] := rfl
    rw [hn] at hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact qbfATM_halts qs _

open PNP.FiniteSearch in
/-- **`TQBF` complement.** The dual evaluator decides the complement of `TQBF` at the same
depth (CKS duality applied to `TQBF`). -/
theorem qbfATM_dual_eval (qs : List Bool) (f : Formula qs.length) :
    qbfATM.dual.eval qs.length ⟨qs, f⟩ = !PNP.SelfReduciblePSPACE.evalQBF qs f := by
  rw [ATM.eval_dual _ (qbfATM_halts qs f), qbfATM_eval]

/-! ## Section 2: Bridge to `PNP.SecondOrderPSpaceExpArith` -/

section GQBF

open PNP.SecondOrderPSpaceExpArith PNP.ParisWilkieAC0FregeIndependence

/-- The alternating evaluator for quantified Boolean formulas of `G`: configuration
`(a, φ, b)` claims `φ.eval a = b`. Connectives and quantifiers branch existentially or
universally according to the claimed value; negation flips the claim. -/
def gqbfATM : ATM ((ℕ → Bool) × QBF × Bool) where
  mode
    | (a, .var i, b) => if a i = b then .acc else .rej
    | (_, .const c, b) => if c = b then .acc else .rej
    | (_, .neg _, _) => .exist
    | (_, .and _ _, b) => if b then .univ else .exist
    | (_, .or _ _, b) => if b then .exist else .univ
    | (_, .ex _ _, b) => if b then .exist else .univ
    | (_, .all _ _, b) => if b then .univ else .exist
  next
    | (_, .var _, _) => []
    | (_, .const _, _) => []
    | (a, .neg φ, b) => [(a, φ, !b)]
    | (a, .and φ ψ, b) => [(a, φ, b), (a, ψ, b)]
    | (a, .or φ ψ, b) => [(a, φ, b), (a, ψ, b)]
    | (a, .ex x φ, b) => [(updateEnv a x false, φ, b), (updateEnv a x true, φ, b)]
    | (a, .all x φ, b) => [(updateEnv a x false, φ, b), (updateEnv a x true, φ, b)]

/-- Two-successor existential evaluation. -/
theorem eval_exist_two {C : Type} {M : ATM C} {c d₁ d₂ : C} {t : ℕ} (hm : M.mode c = .exist)
    (hn : M.next c = [d₁, d₂]) : M.eval (t + 1) c = (M.eval t d₁ || M.eval t d₂) := by
  simp [ATM.eval, hm, hn]

/-- Two-successor universal evaluation. -/
theorem eval_univ_two {C : Type} {M : ATM C} {c d₁ d₂ : C} {t : ℕ} (hm : M.mode c = .univ)
    (hn : M.next c = [d₁, d₂]) : M.eval (t + 1) c = (M.eval t d₁ && M.eval t d₂) := by
  simp [ATM.eval, hm, hn]

/-- **`TQBF ∈ ATIME(O(n))` for `G` formulas.** At every depth `t ≥ size φ`, the claim
`(a, φ, b)` accepts iff `φ.eval a = b`. -/
theorem gqbfATM_eval : ∀ (φ : QBF) (a : ℕ → Bool) (b : Bool) (t : ℕ), φ.size ≤ t →
    gqbfATM.eval t (a, φ, b) = (φ.eval a == b)
  | .var i, a, b, t, ht => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp only [QBF.size] at ht; omega⟩
    by_cases h : a i = b
    · rw [ATM.eval_succ_acc t' (by simp [gqbfATM, h])]; simp [QBF.eval, h]
    · rw [ATM.eval_succ_rej t' (by simp [gqbfATM, h])]; simp [QBF.eval, h]
  | .const c, a, b, t, ht => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp only [QBF.size] at ht; omega⟩
    by_cases h : c = b
    · rw [ATM.eval_succ_acc t' (by simp [gqbfATM, h])]; simp [QBF.eval, h]
    · rw [ATM.eval_succ_rej t' (by simp [gqbfATM, h])]; simp [QBF.eval, h]
  | .neg φ, a, b, t, ht => by
    simp only [QBF.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hm : gqbfATM.mode (a, .neg φ, b) = .exist := rfl
    have hn : gqbfATM.next (a, .neg φ, b) = [(a, φ, !b)] := rfl
    simp only [ATM.eval, hm, hn, List.any_cons, List.any_nil, Bool.or_false,
      gqbfATM_eval φ a (!b) t' (by omega), QBF.eval]
    cases φ.eval a <;> cases b <;> rfl
  | .and φ ψ, a, b, t, ht => by
    simp only [QBF.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hn : gqbfATM.next (a, .and φ ψ, b) = [(a, φ, b), (a, ψ, b)] := rfl
    have e1 := gqbfATM_eval φ a b t' (by omega)
    have e2 := gqbfATM_eval ψ a b t' (by omega)
    cases b
    · rw [eval_exist_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
    · rw [eval_univ_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
  | .or φ ψ, a, b, t, ht => by
    simp only [QBF.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hn : gqbfATM.next (a, .or φ ψ, b) = [(a, φ, b), (a, ψ, b)] := rfl
    have e1 := gqbfATM_eval φ a b t' (by omega)
    have e2 := gqbfATM_eval ψ a b t' (by omega)
    cases b
    · rw [eval_univ_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
    · rw [eval_exist_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
  | .ex x φ, a, b, t, ht => by
    simp only [QBF.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hn : gqbfATM.next (a, .ex x φ, b) =
        [(updateEnv a x false, φ, b), (updateEnv a x true, φ, b)] := rfl
    have e1 := gqbfATM_eval φ (updateEnv a x false) b t' (by omega)
    have e2 := gqbfATM_eval φ (updateEnv a x true) b t' (by omega)
    cases b
    · rw [eval_univ_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval (updateEnv a x false) <;> cases φ.eval (updateEnv a x true) <;> rfl
    · rw [eval_exist_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval (updateEnv a x false) <;> cases φ.eval (updateEnv a x true) <;> rfl
  | .all x φ, a, b, t, ht => by
    simp only [QBF.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hn : gqbfATM.next (a, .all x φ, b) =
        [(updateEnv a x false, φ, b), (updateEnv a x true, φ, b)] := rfl
    have e1 := gqbfATM_eval φ (updateEnv a x false) b t' (by omega)
    have e2 := gqbfATM_eval φ (updateEnv a x true) b t' (by omega)
    cases b
    · rw [eval_exist_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval (updateEnv a x false) <;> cases φ.eval (updateEnv a x true) <;> rfl
    · rw [eval_univ_two rfl hn, e1, e2]; simp only [QBF.eval]
      cases φ.eval (updateEnv a x false) <;> cases φ.eval (updateEnv a x true) <;> rfl

/-- The `G`-formula evaluator branches at most two ways. -/
theorem gqbfATM_branching (c : (ℕ → Bool) × QBF × Bool) : (gqbfATM.next c).length ≤ 2 := by
  obtain ⟨a, φ, b⟩ := c
  cases φ <;> simp [gqbfATM]

/-- **`TQBF ∈ PSPACE` for `G` formulas.** The path-replay evaluator decides the truth of `φ` under
`a` with a stack of at most `size φ` binary branch indices. -/
theorem gqbf_in_dspace (φ : QBF) (a : ℕ → Bool) :
    dfsEval gqbfATM (a, φ, true) φ.size [] = φ.eval a ∧
      ∀ t' q, Calls gqbfATM (a, φ, true) φ.size [] t' q → q.length ≤ φ.size ∧ ∀ i ∈ q, i < 2 := by
  refine ⟨?_, fun t' q hc => ?_⟩
  · rw [dfsEval_eq_eval, gqbfATM_eval φ a true _ le_rfl]
    cases φ.eval a <;> rfl
  · obtain ⟨h1, h2, -⟩ := dfs_calls_bound gqbfATM _ (fun _ => 0) 2 _ 0 gqbfATM_branching
      (fun _ _ _ => le_refl 0) hc
    exact ⟨h1, h2⟩

end GQBF

/-! ## Section 3: Bridge to `PNP.SATTimeSpaceTradeoff` and `PNP.BinaryMachine` -/

section BinaryMachineBridge

open PNP.BinaryMachine

/-- A `BinaryMachine` program as a deterministic machine: running configurations step with
`BinaryMachine.step`; terminal configurations output their `haltOutput` (default `false`). -/
def bmDTM (p : Program) : DTM Config where
  halt c := match step p c with
    | some _ => none
    | none => some ((haltOutput p c).getD false)
  step c := (step p c).getD c

/-- The published physical space footprint of a configuration (left cells, head cell, right
cells). -/
def bmSize (c : Config) : ℕ := c.2.1.length + 1 + c.2.2.2.length

/-- The published space predicate `SpaceBounded` is exactly a size bound. -/
theorem spaceBounded_iff (S : ℕ) (c : Config) :
    PNP.SATTimeSpaceTradeoff.SpaceBounded S c ↔ bmSize c ≤ S := Iff.rfl

/-- The configuration graph of a `BinaryMachine` program is deterministic. -/
theorem bmDTM_isDet (p : Program) : (bmDTM p).toATM.IsDet := DTM.toATM_isDet _

/-- **Space-bounded runs are active paths.** Every published space-bounded run
`stepNSpace p S t c = some d` is an active path of length `t` in the deterministic configuration
graph of `p` whose endpoints satisfy the space bound. -/
theorem reach_of_stepNSpace (p : Program) (S : ℕ) :
    ∀ (t : ℕ) {c d : Config}, PNP.SATTimeSpaceTradeoff.stepNSpace p S t c = some d →
      (bmDTM p).toATM.Reach t c d ∧ bmSize c ≤ S ∧ bmSize d ≤ S
  | 0, c, d, h => by
    simp only [PNP.SATTimeSpaceTradeoff.stepNSpace] at h
    split_ifs at h with hs
    cases h
    exact ⟨.refl c, hs, hs⟩
  | t + 1, c, d, h => by
    simp only [PNP.SATTimeSpaceTradeoff.stepNSpace] at h
    split_ifs at h with hs
    rcases hst : step p c with _ | c'
    · rw [hst] at h; cases h
    · rw [hst, Option.bind_some] at h
      obtain ⟨hr, -, hd⟩ := reach_of_stepNSpace p S t h
      have hm : (bmDTM p).toATM.mode c = .exist := by
        simp [DTM.toATM, bmDTM, hst, DTM.modeOf]
      have hn : c' ∈ (bmDTM p).toATM.next c := by simp [DTM.toATM, bmDTM, hst]
      exact ⟨.step (Or.inl hm) hn hr, hs, hd⟩

/-- **Path replay on `BinaryMachine` programs.** For a published program, the path-replay
evaluator decides depth-`T` acceptance of its deterministic configuration graph with a stack of
at most `T` indices, all equal to `0`. -/
theorem bm_dfs (p : Program) (c : Config) (T : ℕ) :
    dfsEval (bmDTM p).toATM c T [] = (bmDTM p).run T c ∧
      ∀ t' q, Calls (bmDTM p).toATM c T [] t' q → q.length ≤ T ∧ ∀ i ∈ q, i < 1 := by
  refine ⟨by rw [dfsEval_eq_eval, DTM.eval_toATM], fun t' q hc => ?_⟩
  obtain ⟨h1, h2, -⟩ := dfs_calls_bound (bmDTM p).toATM c (fun _ => 0) 1 T 0
    (fun c => by simp [DTM.toATM]) (fun _ _ _ => le_refl 0) hc
  exact ⟨h1, h2⟩

end BinaryMachineBridge

/-! ## Section 4: Open Separations -/

/-- `P ≠ PSPACE` on the models of this development: some `PSPACE` language is not decided by any
polynomial-time one-tape machine. This is open and is not asserted here. -/
def PNeqPSPACE : Prop := ∃ L, PSPACE L ∧ ¬ PTIME1 L

/-- `ALOGSPACE ≠ APTIME`: some `APTIME` language is not in `ALOGSPACE`. By the CKS identities this
is the same open question as `P ≠ PSPACE`; it is not asserted here. -/
def ALogSpaceNeqAPTime : Prop := ∃ L, APTIME L ∧ ¬ ALOGSPACE L

/-! ## Section 5: Atlas -/

/-- **Chandra–Kozen–Stockmeyer (1981) atlas.** In one statement:
1. duality: the dual of a configuration graph halting within depth `t` computes the negated
   value, and `ATIME(T)`, `ASPACE(S)` are closed under complement;
2. zero-overhead embeddings `DTIME ⊆ NTIME ⊆ ATIME` and `DSPACE ⊆ NSPACE ⊆ ASPACE`;
3. Theorem 3.1: path replay decides depth-`T` acceptance;
4. Theorem 3.2: midpoint splitting decides reachability at depth `k (W + 2)`;
5. Theorem 3.3: `N` bottom-up rounds decide acceptance over `N` configurations;
6. Theorem 3.4: tableau verification decides local tableaux at depth `2t`;
7. bounded alternation: quantifier blocks are decided at depth `k (m + 1)`;
8. `TQBF` is decided at depth equal to its number of quantifiers. -/
theorem cks81_atlas :
    (∀ (C : Type) (M : ATM C) (t : ℕ) (c : C), M.HaltsIn t c → M.dual.eval t c = !M.eval t c) ∧
    (∀ T L, ATIME T (fun x => !L x) ↔ ATIME T L) ∧
    (∀ S L, ASPACE S (fun x => !L x) ↔ ASPACE S L) ∧
    (∀ T L, DTIME T L → NTIME T L) ∧ (∀ T L, NTIME T L → ATIME T L) ∧
    (∀ S L, DSPACE S L → NSPACE S L) ∧ (∀ S L, NSPACE S L → ASPACE S L) ∧
    (∀ (C : Type) (M : ATM C) (root : C) (T : ℕ), dfsEval M root T [] = M.eval T root) ∧
    (∀ (E : List Bool → List Bool → Bool) (G : List Bool → Bool) (W k : ℕ) (u v : List Bool),
      u.length = W → ((savitchATM E G W).eval (k * (W + 2)) (.reach u v k) = true ↔
        ReachLe E W (2 ^ k) u v)) ∧
    (∀ (C : Type) [DecidableEq C] (M : ATM C) (U : Finset C) (c : C),
      (restrictSet M U).Accepts c ↔ c ∈ labels M U U.card) ∧
    (∀ (Γ : Type) [DecidableEq Γ] (A : LocalTableau Γ) (cells goal : List Γ),
      (∀ a, a ∈ cells) → ∀ (t : ℕ) (p : ℤ) (a : Γ),
        (tableauATM A cells goal).eval (2 * t) (.claim t p a) = true ↔ A.cell t p = a) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool) (ys : List (List Bool)),
      (sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ = true ↔ QPred m V k ex ys) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨fun _ M _ _ h => M.eval_dual h, fun _ _ => atime_compl_iff, fun _ _ => aspace_compl_iff,
    fun _ _ => dtime_subset_ntime, fun _ _ => ntime_subset_atime,
    fun _ _ => dspace_subset_nspace, fun _ _ => nspace_subset_aspace,
    fun _ M root T => dfsEval_eq_eval M root T,
    fun _ _ _ k u v hu => savitch_reach_eval k u v hu,
    fun _ _ M U c => accepts_iff_mem_fixpoint M U c,
    fun _ _ A cells goal hcells => tableau_eval_iff A cells goal hcells,
    fun m V => sigmaATM_eval m V, qbfATM_eval⟩

/-- **CKS (1981) class identities, two-way simulation form.** `APTIME = PSPACE`,
`ALOGSPACE = P`, and `APSPACE = EXPTIME`, each as its pair of simulations (see
`PNP.CKSAPTimeEqPSPACETheorem`). -/
theorem cks81_identities :
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, NPSPACE L → APSPACE L) ∧ (∀ L, PSPACE L → NPSPACE L) ∧
    (∀ L, APTIME L → APTIME (fun x => !L x)) ∧
    (∀ L, ALOGSPACE L → ALOGSPACE (fun x => !L x)) ∧
    (∀ L, APSPACE L → APSPACE (fun x => !L x)) :=
  ⟨fun _ h => aptime_subset_pspace_eval h, fun _ => npspace_subset_apspace,
    fun _ => pspace_subset_npspace, fun _ => aptime_compl, fun _ => alogspace_compl,
    fun _ => apspace_compl⟩

end PNP.AlternationCKS81Atlas
