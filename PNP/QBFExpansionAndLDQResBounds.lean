import PNP.IRMStrategySoundness

/-!
# Quantitative Upper and Lower Bounds for `QU-Res`, `LD-Q-Res`, `∀Exp+Res`, and `IR-calc`

This file establishes the unconditional polynomial upper bounds and exponential/super-polynomial
lower bounds needed to complete the 6-system QBF resolution–expansion lattice across
`{Q-Res, QU-Res, ∀Exp+Res, LD-Q-Res, IR-calc, IR(M)-calc}`:

1. **Unconditional `AC⁰` Strategy Extraction & `QParity_n` Lower Bound for `QU-Res`:**
   Because Balabanov–Jiang / Beyersdorff–Chew–Janota active-core extraction applies verbatim when
   universal pivots are allowed in resolution steps, every `QUResProof` of a `Σ_3` formula with
   universal middle variable `zVar` yields a well-formed depth-`≤ 3` `AC⁰` circuit of size
   `≤ 2 * n + 2 * π.size + 2` computing `(extractQUResStrategy π).resp zVar`, yielding
   `qures_qparity_exp_lower_bound` (`3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2)`) and
   `qures_qparity_superpoly_lower_bound`.
2. **Explicit `O(n)` `LD-Q-Res` Refutations on `QParity_n` and `KBKF_n`:**
   - `ldQRes_qparity_poly_refutation`: `O(n)` (`≤ 10 * n + 2` steps) `LDQResProof (qparityPCNF n)`.
   - `ldQRes_kbkf_poly_refutation`: `O(n)` (`≤ 11 * n + 5` steps) `LDQResProof (kbkfPCNF n)`
     following Egly–Lonsing–Oetsch (*SAT 2013*).
3. **`LQParity_n` Separation (`∀Exp+Res, IR-calc ≰_p LD-Q-Res`):**
   `lqparityPCNF n` doubles each `xorChain` clause of `qparityPCNF n` with `+z` and `¬z`,
   preserving `O(n)` `∀Exp+Res` (`≤ 18 * n + 4`) and `IR-calc` (`≤ 36 * n + 9`) refutations while
   forcing any non-poisoned `LD-Q-Res` refutation to translate linearly (`≤ 2 * π.size`) to
   `Q-Res` on `lqparityPCNF n` and inherit the `AC⁰` `QParity_n` super-polynomial lower bound.
-/

namespace PNP.QBFExpansionAndLDQResBounds

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness

/-! ## Section 1: Local Utilities and `QU-Res` `AC⁰` Strategy Extraction -/

private theorem exists_min_true : ∀ (p : Nat → Bool) (k : Nat), p k = true →
    ∃ m ≤ k, p m = true ∧ ∀ j < m, p j = false
  | _, 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | p, k + 1, hk1 => by
      cases hp0 : p 0
      · obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true (fun i => p (i + 1)) k hk1
        refine ⟨m + 1, Nat.succ_le_succ hm_le, hpm, fun j hj => ?_⟩
        cases j with
        | zero => exact hp0
        | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)
      · exact ⟨0, Nat.zero_le _, hp0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

private theorem findSome?_range'_first {f : Nat → Option Bool} :
    ∀ (s len m : Nat) {b : Bool}, s ≤ m → m < s + len →
      (∀ j, s ≤ j → j < m → f j = none) → f m = some b →
      (List.range' s len).findSome? f = some b
  | _, 0, _, _, _, hlt, _, _ => False.elim (by omega)
  | s, len + 1, m, _, hsm, hlt, hnone, hsome => by
      dsimp only [List.range', List.findSome?]
      by_cases heq : s = m
      · subst heq; rw [hsome]
      · rw [hnone s (Nat.le_refl s) (by omega)]
        exact findSome?_range'_first (s + 1) len m (by omega) (by omega)
          (fun j hj1 hj2 => hnone j (by omega) hj2) hsome

private theorem findSome?_range_first {f : Nat → Option Bool} {n m : Nat} {b : Bool}
    (hm : m < n) (hnone : ∀ j < m, f j = none) (hsome : f m = some b) :
    (List.range n).findSome? f = some b := by
  rw [List.range_eq_range']
  exact findSome?_range'_first 0 n m (Nat.zero_le m) (by omega) (fun j _ hj => hnone j hj) hsome

private theorem findSome?_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      dsimp only [List.findSome?]
      rw [h a List.mem_cons_self]
      cases g a with
      | some _ => rfl
      | none => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem getD_append_left_of_lt {α : Type} (l₁ l₂ : List α) {k : Nat} (d : α)
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem getD_append_singleton_self {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_take_of_lt {α : Type} (l : List α) {k m : Nat} (d : α) (hk : k < m) :
    (l.take m).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem qbfStepsValid_append {allow : Bool} {Φ : PCNF} {s₁ s₂ : List QBFResStep} :
    ∀ (prev : List QClause),
      qbfStepsValid allow Φ prev (s₁ ++ s₂) =
        (qbfStepsValid allow Φ prev s₁ &&
         qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [qbfStepsValid]
  | cons s ss ih =>
      intro prev
      dsimp only [List.cons_append, qbfStepsValid]
      rw [ih (prev ++ [s.clause]), Bool.and_assoc]
      have hmap : (prev ++ [s.clause]) ++ ss.map QBFResStep.clause =
          prev ++ (s :: ss).map QBFResStep.clause := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      rw [hmap]

private theorem qbfStep_preserves_invariants_qu {allow : Bool} {Φ : PCNF} {prev : List QClause}
    (hprev : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix)
    {s : QBFResStep} (hs : s.isValid allow Φ prev = true) :
    isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hs ⊢
      obtain ⟨hc, hnt⟩ := Bool.and_eq_true_iff.mp hs
      exact ⟨hnt, fun l hl => Φ.wf_matrix c (of_decide_eq_true hc) l hl⟩
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hs ⊢
      rcases hg : prev[idx]? with _ | c₀ <;> rw [hg] at hs
      · cases hs
      · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hsub1⟩, hnt⟩ := hs
        have hc₀ := hprev c₀ (List.mem_of_getElem? hg)
        refine ⟨hnt, fun l hl => ?_⟩
        exact hc₀.2 l (hsub1 l hl).1
  | resolve piv iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hs ⊢
      rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hs
      · cases hs
      · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hs
        · cases hs
        · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsubC⟩, hnt⟩ := hs
          have hcL := hprev cL (List.mem_of_getElem? hL)
          have hcR := hprev cR (List.mem_of_getElem? hR)
          refine ⟨hnt, fun l hl => ?_⟩
          rcases hsubC l hl with h1 | h2
          · exact hcL.2 l h1.1
          · exact hcR.2 l h2.1

private def activeCoreEntryInvQU (Φ : PCNF) (steps : List QBFResStep) (cores : List QClause) : Prop :=
  cores.length = steps.length ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let cK := (steps[k]'hk).clause
    let dK := cores.getD k []
    isNonTaut cK = true ∧
    (∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ l ∈ dK, l ∈ cK) ∧
    dK = stepActiveCore Φ.qprefix (cores.take k) (steps[k]'hk) ∧
    (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
      idx < k ∧ quantOf Φ.qprefix u₀ = some .univ ∧
      ∀ l ∈ dK, levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀)

private theorem buildActiveCores_qu_inv {Φ : PCNF} {steps : List QBFResStep}
    (hv : qbfStepsValid true Φ [] steps = true) :
    activeCoreEntryInvQU Φ steps (buildActiveCores Φ.qprefix steps) := by
  suffices hfold : ∀ (ss : List QBFResStep) (accSteps : List QBFResStep) (cores : List QClause),
      qbfStepsValid true Φ (accSteps.map QBFResStep.clause) ss = true →
      activeCoreEntryInvQU Φ accSteps cores →
      activeCoreEntryInvQU Φ (accSteps ++ ss)
        (ss.foldl (fun cs s => cs ++ [stepActiveCore Φ.qprefix cs s]) cores) by
    simpa only [buildActiveCores, List.nil_append] using
      hfold steps [] [] hv ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  intro ss
  induction ss with
  | nil =>
      intro accSteps cores _ hinv
      simpa only [List.append_nil, List.foldl_nil] using hinv
  | cons s ss ih =>
      intro accSteps cores hss ⟨hlen, hk_inv⟩
      simp only [qbfStepsValid, Bool.and_eq_true] at hss
      let dNew := stepActiveCore Φ.qprefix cores s
      let prevCl := accSteps.map QBFResStep.clause
      have hprev_wf : ∀ d ∈ prevCl, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
        intro d hd
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hd
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hst
        exact ⟨(hk_inv idx hidx).1, (hk_inv idx hidx).2.1⟩
      have hs_wf := qbfStep_preserves_invariants_qu hprev_wf hss.1
      have hprev_eq : ∀ {idx : Nat} {c₀ : QClause}, prevCl[idx]? = some c₀ →
          ∃ hidx : idx < accSteps.length, (accSteps[idx]'hidx).clause = c₀ := by
        intro idx c₀ hg
        obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hg
        have hidx : idx < accSteps.length := by dsimp only [prevCl] at hlt; rwa [List.length_map] at hlt
        exact ⟨hidx, by simpa only [prevCl, List.getElem_map] using hval⟩
      have hdNew_sub : ∀ l ∈ dNew, l ∈ s.clause := by
        have hsv : s.isValid true Φ prevCl = true := hss.1
        cases s with
        | axiomClause _ => intro _ h; exact h
        | univRed u₀ idx qc =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause, dNew, stepActiveCore] at hsv ⊢
            rcases hget : prevCl[idx]? with _ | c₀ <;> rw [hget] at hsv
            · cases hsv
            · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hsv
              obtain ⟨⟨⟨⟨hu_u, _⟩, hc₀_sub⟩, _⟩, _⟩ := hsv
              obtain ⟨hidx, hc₀_eq⟩ := hprev_eq hget
              intro l hl
              obtain ⟨hl_in, hl_keep⟩ := List.mem_filter.mp hl
              have hl_c₀ : l ∈ c₀ := hc₀_eq ▸ (hk_inv idx hidx).2.2.1 l hl_in
              have hl_ne_u : l.var ≠ u₀ := fun heq => by
                rw [heq, hu_u] at hl_keep
                simp only [beq_self_eq_true, Nat.le_refl, decide_true, Bool.and_self,
                  Bool.not_true, Bool.false_eq_true] at hl_keep
              exact (hc₀_sub l hl_c₀).elim (fun h => False.elim (hl_ne_u (of_decide_eq_true h))) of_decide_eq_true
        | resolve piv iL iR qc =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause, dNew, stepActiveCore] at hsv ⊢
            rcases hL : prevCl[iL]? with _ | cL <;> rw [hL] at hsv
            · cases hsv
            · rcases hR : prevCl[iR]? with _ | cR <;> rw [hR] at hsv
              · cases hsv
              · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsv
                obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hsv
                obtain ⟨hiL, hcL_eq⟩ := hprev_eq hL
                obtain ⟨hiR, hcR_eq⟩ := hprev_eq hR
                cases hbL : decide (({ var := piv, sign := true } : QLit) ∈ cores.getD iL [])
                · simp only [Bool.not_false, ↓reduceIte]
                  intro l hl
                  exact (hsL l (hcL_eq ▸ (hk_inv iL hiL).2.2.1 l hl)).resolve_left
                    fun heq => of_decide_eq_false hbL (heq ▸ hl)
                · cases hbR : decide (({ var := piv, sign := false } : QLit) ∈ cores.getD iR [])
                  · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    intro l hl
                    exact (hsR l (hcR_eq ▸ (hk_inv iR hiR).2.2.1 l hl)).resolve_left
                      fun heq => of_decide_eq_false hbR (heq ▸ hl)
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    intro l hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                      exact (hsL l (hcL_eq ▸ (hk_inv iL hiL).2.2.1 l hm)).resolve_left (of_decide_eq_true hne)
                    · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                      exact (hsR l (hcR_eq ▸ (hk_inv iR hiR).2.2.1 l hm)).resolve_left (of_decide_eq_true hne)
      have hinv' : activeCoreEntryInvQU Φ (accSteps ++ [s]) (cores ++ [dNew]) := by
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < accSteps.length
        · have hk_c : k < cores.length := by omega
          simp only [List.getElem_append_left hlt, getD_append_left_of_lt _ _ _ hk_c,
            List.take_append_of_le_length (Nat.le_of_lt hk_c)]
          exact hk_inv k hlt
        · have hkeq : k = accSteps.length := by omega
          subst hkeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [← hlen, getD_append_singleton_self, List.take_append_of_le_length (Nat.le_refl _),
            List.take_of_length_le (Nat.le_refl _)]
          refine ⟨hs_wf.1, hs_wf.2, hdNew_sub, rfl, fun u₀ idx qc heq => ?_⟩
          subst heq
          have hsv : (QBFResStep.univRed u₀ idx qc).isValid true Φ prevCl = true := hss.1
          dsimp only [QBFResStep.isValid] at hsv
          rcases hget : prevCl[idx]? with _ | c₀ <;> rw [hget] at hsv
          · cases hsv
          · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true'] at hsv
            obtain ⟨⟨⟨⟨hu_u, hlev_ex⟩, _⟩, _⟩, _⟩ := hsv
            obtain ⟨hidx, hc₀_eq⟩ := hprev_eq hget
            refine ⟨by omega, hu_u, fun l hl => ?_⟩
            obtain ⟨hl_in, hl_keep⟩ := List.mem_filter.mp hl
            have hl_c₀ : l ∈ c₀ := hc₀_eq ▸ (hk_inv idx hidx).2.2.1 l hl_in
            have hl_memP : l.var ∈ prefixVars Φ.qprefix := (hk_inv idx hidx).2.1 l (hc₀_eq.symm ▸ hl_c₀)
            rcases hql : quantOf Φ.qprefix l.var with _ | (_ | _)
            · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) hl_memP)
            · rcases hlev_ex l hl_c₀ with hnot | hok
              · rw [hql] at hnot; cases hnot
              · exact of_decide_eq_true hok
            · rw [hql] at hl_keep
              simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
                decide_eq_false_iff_not] at hl_keep
              omega
      have hrec := ih (accSteps ++ [s]) (cores ++ [dNew])
        (by simpa only [prevCl, List.map_append, List.map_singleton] using hss.2) hinv'
      simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using hrec

private theorem runQResStrategyAux_congr_qu (PFull : Prefix) (cores : List QClause)
    (steps : List QBFResStep) (P : Prefix) (hnd : (prefixVars P).Nodup)
    (cur : QAssign) {targetU : Nat} (hu : quantOf P targetU = some .univ)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist P targetU e₁ e₂) :
    runQResStrategyAux PFull cores steps P cur targetU e₁ =
      runQResStrategyAux PFull cores steps P cur targetU e₂ := by
  induction P generalizing cur with
  | nil => cases hu
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨(_ | _), w⟩
      · have htu_ne : targetU ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte] at hu; cases hu
        have hu_rest : quantOf rest targetU = some .univ := by
          simpa only [quantOf, htu_ne, ↓reduceIte] using hu
        have he_w : e₁ w = e₂ w := by
          apply he w (by simp only [quantOf, ↓reduceIte])
          simp only [levelOf, ↓reduceIte, htu_ne]
          omega
        dsimp only [runQResStrategyAux]
        rw [he_w]
        apply ih hrest_nd (updateAssign cur w (e₂ w)) hu_rest
        intro x hx hlt
        have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
        apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
        simp only [levelOf, hxw, htu_ne, ↓reduceIte]
        omega
      · dsimp only [runQResStrategyAux]
        by_cases htu_eq : targetU = w
        · simp only [htu_eq, ↓reduceIte]
        · simp only [htu_eq, ↓reduceIte]
          have hu_rest : quantOf rest targetU = some .univ := by
            simpa only [quantOf, htu_eq, ↓reduceIte] using hu
          apply ih hrest_nd _ hu_rest
          intro x hx hlt
          have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
          apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
          simp only [levelOf, hxw, htu_eq, ↓reduceIte]
          omega

/-- **Balabanov–Jiang / Beyersdorff–Chew–Janota `QU-Res` Strategy Extractor:**
Constructively extracts a causal `UnivStrategy Φ` from any `QUResProof Φ`. -/
def extractQUResStrategy {Φ : PCNF} (π : QUResProof Φ) : UnivStrategy Φ where
  resp u e :=
    runQResStrategyAux Φ.qprefix (buildActiveCores Φ.qprefix π.steps) π.steps Φ.qprefix (fun _ => false) u e
  respects_prefix _u hu _a₁ _a₂ hagree :=
    runQResStrategyAux_congr_qu Φ.qprefix (buildActiveCores Φ.qprefix π.steps) π.steps
      Φ.qprefix Φ.wf_prefix (fun _ => false) hu hagree

private theorem runQUResStrategyAux_eq_evalDecision {Φ : PCNF} (π : QUResProof Φ) (e : QAssign) :
    let cores := buildActiveCores Φ.qprefix π.steps
    let a := (extractQUResStrategy π).playAssign e
    ∀ {u : Nat}, quantOf Φ.qprefix u = some .univ →
      a u = evalQResUnivDecision Φ.qprefix cores π.steps u a := by
  intro cores a
  have hinv := buildActiveCores_qu_inv π.valid
  suffices haux : ∀ (P₁ P₂ : Prefix) (heq : Φ.qprefix = P₁ ++ P₂) (cur : QAssign)
      (hcur : ∀ w ∈ prefixVars P₁, cur w = a w)
      (htrace : ∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        runQResStrategyAux Φ.qprefix cores π.steps P₂ cur v e = (extractQUResStrategy π).resp v e),
      ∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        a v = evalQResUnivDecision Φ.qprefix cores π.steps v a by
    intro u hu
    exact haux [] Φ.qprefix rfl (fun _ => false) (fun _ h => by cases h)
      (fun _ _ _ => rfl) u (mem_vars_of_quantOf_eq_some hu) hu
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil => intro _ _ _ _ _ hv; cases hv
  | cons hd rest ih =>
      intro heq cur hcur htrace
      have hnd_split : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have hnd := Φ.wf_prefix; rw [heq] at hnd
        simpa only [prefixVars, List.map_append] using hnd
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd_split).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1
      have hsplit : P₁ ++ hd :: rest = (P₁ ++ [hd]) ++ rest := by
        simp only [List.append_assoc, List.singleton_append]
      rcases hd with ⟨(_ | _), w⟩
      · dsimp only at hw_not_P₁ hw_not_rest
        have hqw : quantOf Φ.qprefix w = some .exist := by
          rw [heq, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
        have haw : a w = e w := by
          dsimp only [a, UnivStrategy.playAssign]; rw [hqw]; rfl
        have hcur' : ∀ z ∈ prefixVars (P₁ ++ [(Quant.exist, w)]), updateAssign cur w (e w) z = a z := by
          intro z hz
          rcases List.mem_append.mp (by simpa only [prefixVars, List.map_append] using hz) with hz1 | hz2
          · rw [updateAssign_ne _ (fun (h : z = w) => hw_not_P₁ (h ▸ hz1))]; exact hcur z hz1
          · have hzw : z = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hz2
            subst hzw; rw [updateAssign_self, haw]
        intro v hv hqv
        have hvw : v ≠ w := fun h => by rw [h, hqw] at hqv; cases hqv
        exact ih (P₁ ++ [(Quant.exist, w)]) (heq.trans hsplit) (updateAssign cur w (e w)) hcur'
          (fun u hu hqu => htrace u (List.mem_cons_of_mem _ hu) hqu)
          v ((List.mem_cons.mp hv).resolve_left hvw) hqv
      · dsimp only at hw_not_P₁ hw_not_rest
        have hqw : quantOf Φ.qprefix w = some .univ := by
          rw [heq, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
        let b := evalQResUnivDecision Φ.qprefix cores π.steps w cur
        have haw : a w = b := by
          dsimp only [a, UnivStrategy.playAssign]
          rw [hqw]; simp only [beq_self_eq_true, ↓reduceIte]
          have ht := htrace w List.mem_cons_self hqw
          dsimp only [runQResStrategyAux] at ht
          simpa only [↓reduceIte] using ht.symm
        have hb_eq : b = evalQResUnivDecision Φ.qprefix cores π.steps w a := by
          dsimp only [b, evalQResUnivDecision]
          have hfind : (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps w cur) =
              (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps w a) := by
            refine findSome?_congr_mem (l := List.range π.steps.length) fun k hk => ?_
            have hk_lt : k < π.steps.length := List.mem_range.mp hk
            dsimp only [matchUnivRedRule]
            rw [List.getElem?_eq_getElem hk_lt]
            cases hsk : π.steps[k]'hk_lt with
            | axiomClause _ => rfl
            | resolve _ _ _ _ => rfl
            | univRed u₀ idx qc =>
                dsimp only
                by_cases hlev_uw : levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix w
                · have heval_eq : QClause.eval (cores.getD k []) cur = QClause.eval (cores.getD k []) a := by
                    apply QClause.eval_congr
                    intro l hl
                    have hlev_l := ((hinv.2 k hk_lt).2.2.2.2 u₀ idx qc hsk).2.2 l hl
                    have hlt_w : levelOf Φ.qprefix l.var < levelOf Φ.qprefix w :=
                      Nat.lt_of_lt_of_le hlev_l hlev_uw
                    have hlw_P₁ : l.var ∈ prefixVars P₁ := by
                      by_cases hm : l.var ∈ prefixVars P₁
                      · exact hm
                      · have hge : P₁.length ≤ levelOf Φ.qprefix l.var := by
                          rw [heq, levelOf_append_right hm]; omega
                        have hw_len : levelOf Φ.qprefix w = P₁.length := by
                          rw [heq, levelOf_append_right hw_not_P₁]
                          simp only [levelOf, ↓reduceIte, Nat.add_zero]
                        omega
                    exact hcur l.var hlw_P₁
                  rw [heval_eq]
                · simp only [decide_eq_false hlev_uw, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hfind]
        intro v hv hqv
        by_cases hvw : v = w
        · subst hvw; exact haw.trans hb_eq
        · have hcur' : ∀ z ∈ prefixVars (P₁ ++ [(Quant.univ, w)]), updateAssign cur w b z = a z := by
            intro z hz
            rcases List.mem_append.mp (by simpa only [prefixVars, List.map_append] using hz) with hz1 | hz2
            · rw [updateAssign_ne _ (fun (h : z = w) => hw_not_P₁ (h ▸ hz1))]; exact hcur z hz1
            · have hzw : z = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hz2
              subst hzw; rw [updateAssign_self, haw]
          refine ih (P₁ ++ [(Quant.univ, w)]) (heq.trans hsplit) (updateAssign cur w b) hcur' ?_
            v ((List.mem_cons.mp hv).resolve_left hvw) hqv
          intro u hu hqu
          have huw : u ≠ w := fun h => hw_not_rest (h ▸ hu)
          have ht := htrace u (List.mem_cons_of_mem _ hu) hqu
          dsimp only [runQResStrategyAux] at ht
          simpa only [huw, ↓reduceIte] using ht

/-- **Balabanov–Jiang / Beyersdorff–Chew–Janota `QU-Res` Strategy Extraction Correctness:**
For every `QU-Res` refutation `π : QUResProof Φ`, `extractQUResStrategy π` is a winning
universal countermodel strategy (`(extractQUResStrategy π).falsifies`). -/
theorem qures_extracts_winning_strategy {Φ : PCNF} (π : QUResProof Φ) :
    (extractQUResStrategy π).falsifies := by
  intro e
  let cores := buildActiveCores Φ.qprefix π.steps
  let a := (extractQUResStrategy π).playAssign e
  have hinv := buildActiveCores_qu_inv π.valid
  have hdec : ∀ {u : Nat}, quantOf Φ.qprefix u = some .univ →
      a u = evalQResUnivDecision Φ.qprefix cores π.steps u a :=
    runQUResStrategyAux_eq_evalDecision π e
  cases hmat : evalMatrix Φ.matrix a with
  | false => rfl
  | true =>
      exfalso
      have hS_pos : 0 < π.steps.length := π.one_le_size
      have hlast_idx : π.steps.length - 1 < π.steps.length := by omega
      have hlast_cl : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
        have hgl := π.last_nil; rwa [List.getLast_eq_getElem π.nonempty] at hgl
      have hlast_core : cores.getD (π.steps.length - 1) [] = [] := by
        have hsub := (hinv.2 _ hlast_idx).2.2.1
        rw [hlast_cl] at hsub
        cases hc : cores.getD (π.steps.length - 1) [] with
        | nil => rfl
        | cons l _ => cases hsub l (hc ▸ List.mem_cons_self)
      let p : Nat → Bool := fun k => !QClause.eval (cores.getD k []) a
      have hp_last : p (π.steps.length - 1) = true := by
        simp only [p, hlast_core, QClause.eval, List.any_nil, Bool.not_false]
      obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true p (π.steps.length - 1) hp_last
      have hm_lt : m < π.steps.length := by omega
      have hdM_false : QClause.eval (cores.getD m []) a = false := by
        dsimp only [p] at hpm; simpa only [Bool.not_eq_true'] using hpm
      have hprev_true : ∀ j < m, QClause.eval (cores.getD j []) a = true := by
        intro j hj; have hpj := hmin j hj; dsimp only [p] at hpj; simpa only [Bool.not_eq_false'] using hpj
      have hsplit_steps : π.steps = π.steps.take m ++ (π.steps[m]'hm_lt) :: π.steps.drop (m + 1) := by
        have h1 := (List.take_append_drop m π.steps).symm
        rwa [List.drop_eq_getElem_cons hm_lt] at h1
      let prevCl := (π.steps.take m).map QBFResStep.clause
      have hvalid_m : (π.steps[m]'hm_lt).isValid true Φ prevCl = true := by
        have hv := π.valid
        rw [hsplit_steps, qbfStepsValid_append] at hv
        simp only [List.nil_append, qbfStepsValid, Bool.and_eq_true] at hv
        exact hv.2.1
      have hcore_m : cores.getD m [] = stepActiveCore Φ.qprefix (cores.take m) (π.steps[m]'hm_lt) :=
        (hinv.2 m hm_lt).2.2.2.1
      cases hsm : π.steps[m]'hm_lt with
      | axiomClause qc =>
          rw [hsm] at hvalid_m hcore_m
          dsimp only [QBFResStep.isValid, stepActiveCore] at hvalid_m hcore_m
          obtain ⟨hmem, _⟩ := Bool.and_eq_true_iff.mp hvalid_m
          have htrue := (evalMatrix_eq_true_iff Φ.matrix a).mp hmat qc (of_decide_eq_true hmem)
          rw [hcore_m, htrue] at hdM_false; cases hdM_false
      | resolve piv iL iR qc =>
          rw [hsm] at hvalid_m hcore_m
          dsimp only [QBFResStep.isValid, stepActiveCore] at hvalid_m hcore_m
          rcases hL : prevCl[iL]? with _ | cL <;> rw [hL] at hvalid_m
          · cases hvalid_m
          · rcases hR : prevCl[iR]? with _ | cR <;> rw [hR] at hvalid_m
            · cases hvalid_m
            · have hiL : iL < m := by
                obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hL
                dsimp only [prevCl] at hlt
                rwa [List.length_map, List.length_take_of_le (by omega)] at hlt
              have hiR : iR < m := by
                obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hR
                dsimp only [prevCl] at hlt
                rwa [List.length_map, List.length_take_of_le (by omega)] at hlt
              rw [getD_take_of_lt _ _ hiL, getD_take_of_lt _ _ hiR] at hcore_m
              have hevL := hprev_true iL hiL
              have hevR := hprev_true iR hiR
              cases hbL : decide (({ var := piv, sign := true } : QLit) ∈ cores.getD iL [])
              · simp only [hbL, Bool.not_false, ↓reduceIte] at hcore_m
                rw [hcore_m, hevL] at hdM_false; cases hdM_false
              · cases hbR : decide (({ var := piv, sign := false } : QLit) ∈ cores.getD iR [])
                · simp only [hbL, hbR, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcore_m
                  rw [hcore_m, hevR] at hdM_false; cases hdM_false
                · simp only [hbL, hbR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore_m
                  have hev_res : QClause.eval (cores.getD m []) a = true := by
                    rw [hcore_m]
                    cases hpiv : a piv with
                    | false =>
                        obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff _ a).mp hevL
                        have hne : l ≠ ⟨piv, true⟩ := fun h => by
                          subst h; simp only [QLit.eval, hpiv] at hle; cases hle
                        exact (QClause.eval_eq_true_iff _ a).mpr
                          ⟨l, List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true hne⟩), hle⟩
                    | true =>
                        obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff _ a).mp hevR
                        have hne : l ≠ ⟨piv, false⟩ := fun h => by
                          subst h; simp only [QLit.eval, hpiv] at hle; cases hle
                        exact (QClause.eval_eq_true_iff _ a).mpr
                          ⟨l, List.mem_append_right _ (List.mem_filter.mpr ⟨hl, decide_eq_true hne⟩), hle⟩
                  rw [hev_res] at hdM_false; cases hdM_false
      | univRed u₀ idx qc =>
          obtain ⟨hidx_lt, _, _⟩ := (hinv.2 m hm_lt).2.2.2.2 u₀ idx qc hsm
          rw [hsm] at hcore_m
          dsimp only [stepActiveCore] at hcore_m
          rw [getD_take_of_lt _ _ hidx_lt] at hcore_m
          obtain ⟨l, hl_idx, hl_ev⟩ := (QClause.eval_eq_true_iff _ a).mp (hprev_true idx hidx_lt)
          have hl_not_dM : l ∉ cores.getD m [] := fun hm_in => by
            have ht := (QClause.eval_eq_true_iff _ a).mpr ⟨l, hm_in, hl_ev⟩
            rw [ht] at hdM_false; cases hdM_false
          have hfilt_false : (quantOf Φ.qprefix l.var == some .univ &&
              decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)) = true := by
            cases hb : (quantOf Φ.qprefix l.var == some .univ &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))
            · exfalso; apply hl_not_dM; rw [hcore_m]
              exact List.mem_filter.mpr ⟨hl_idx, by simp only [hb, Bool.not_false]⟩
            · rfl
          obtain ⟨hl_univ_b, hlev_b⟩ := Bool.and_eq_true_iff.mp hfilt_false
          have hl_univ : quantOf Φ.qprefix l.var = some .univ := beq_iff_eq.mp hl_univ_b
          let v := l.var
          let bPick : Bool :=
            if decide (({ var := v, sign := true } : QLit) ∈ cores.getD idx []) then false else true
          have hnone_before : ∀ j < m, matchUnivRedRule Φ.qprefix cores π.steps v a j = none := by
            intro j hj
            dsimp only [matchUnivRedRule]
            rcases hstj : π.steps[j]? with _ | sj
            · rfl
            · cases sj with
              | axiomClause _ => rfl
              | resolve _ _ _ _ => rfl
              | univRed _ _ _ =>
                  dsimp only
                  rw [hprev_true j hj]
                  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hsome_m : matchUnivRedRule Φ.qprefix cores π.steps v a m = some bPick := by
            dsimp only [matchUnivRedRule]
            rw [List.getElem?_eq_getElem hm_lt, hsm]
            dsimp only
            rw [hdM_false]
            have hhas_v : (decide (({ var := v, sign := true } : QLit) ∈ cores.getD idx []) ||
                decide (({ var := v, sign := false } : QLit) ∈ cores.getD idx [])) = true := by
              rcases l with ⟨lv, ls⟩
              dsimp only [v]
              cases ls
              · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hl_idx))
              · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hl_idx))
            dsimp only [v] at hhas_v
            dsimp only [v, bPick]
            simp only [hlev_b, hhas_v, Bool.not_false, Bool.and_true, ↓reduceIte]
          have hav : a v = bPick := by
            rw [hdec hl_univ]
            dsimp only [evalQResUnivDecision]
            rw [findSome?_range_first hm_lt hnone_before hsome_m]
          have hdIdx_nt : isNonTaut (cores.getD idx []) = true :=
            isNonTaut_of_subset (hinv.2 idx (by omega)).2.2.1 (hinv.2 idx (by omega)).1
          dsimp only [QLit.eval] at hl_ev
          have hav_sign : a v = l.sign := beq_iff_eq.mp hl_ev
          dsimp only [bPick] at hav
          rcases l with ⟨lv, ls⟩
          dsimp only [v] at hav hav_sign
          cases ls
          · have hnot_pos : ({ var := lv, sign := true } : QLit) ∉ cores.getD idx [] :=
              fun hpos => nonTaut_no_complementary hdIdx_nt hpos hl_idx
            simp only [decide_eq_false hnot_pos, Bool.false_eq_true, ↓reduceIte] at hav
            rw [hav] at hav_sign; cases hav_sign
          · simp only [decide_eq_true hl_idx, ↓reduceIte] at hav
            rw [hav] at hav_sign; cases hav_sign

/-- Extract an explicit `DecisionList n` of `≤ π.size` rules computing `zVar`'s response in
`extractQUResStrategy π` on any prefix starting with `∃ 0 .. n - 1 ∀ zVar`. -/
def extractQUResDecisionList (n zVar : Nat) {Φ : PCNF} (π : QUResProof Φ) : DecisionList n where
  rules := (List.range π.steps.length).filterMap
    (mkQResDLRule n zVar Φ.qprefix (buildActiveCores Φ.qprefix π.steps) π.steps)
  defaultOut := false

private theorem find?_filterMap_rule_qu {n : Nat} (ks : List Nat)
    (mkR : Nat → Option (List (Fin n × Bool) × Bool)) (x : OracleCircuit.Word) :
    (DecisionList.mk (ks.filterMap mkR) false).eval x =
    (match ks.findSome? (fun k => match mkR k with
        | some (conj, b) => if evalRuleConj conj x then some b else none
        | none => none) with
      | some b => b | none => false) := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      dsimp only [DecisionList.eval, List.filterMap, List.findSome?]
      cases hmk : mkR k with
      | none => exact ih
      | some rb =>
          rcases rb with ⟨conj, b⟩
          dsimp only [List.find?]
          cases evalRuleConj conj x
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte]

private theorem evalRuleConj_filterMap_eq_not_eval_qu {n : Nat} {d : QClause}
    (hd : ∀ l ∈ d, l.var < n) {cur : QAssign} {x : OracleCircuit.Word}
    (hcur : ∀ i < n, cur i = OracleCircuit.lookup x i) :
    evalRuleConj (d.filterMap fun l => if h : l.var < n then some (⟨l.var, h⟩, !l.sign) else none) x =
      !QClause.eval d cur := by
  induction d with
  | nil => rfl
  | cons l ls ih =>
      have hl : l.var < n := hd l List.mem_cons_self
      have hrec := ih (fun l' hl' => hd l' (List.mem_cons_of_mem _ hl'))
      dsimp only [List.filterMap]
      simp only [hl, ↓reduceDIte]
      dsimp only [evalRuleConj, QClause.eval, List.all, List.any, QLit.eval] at hrec ⊢
      rw [hcur l.var hl, hrec]
      cases OracleCircuit.lookup x l.var <;> cases l.sign <;> rfl

/-- **Constructive Linear-Size `DecisionList` Strategy Extraction for `QU-Res`:**
Generalizes `qres_extracts_poly_strategy` verbatim to `QU-Res`: for any `π : QUResProof Φ`,
`extractQUResStrategy π` is winning and agrees identically on `∃ 0 .. n - 1 ∀ zVar` with
`extractQUResDecisionList n zVar π` (of `≤ π.size` conjunction rules). -/
theorem qures_extracts_poly_strategy {Φ : PCNF} (π : QUResProof Φ) :
    (extractQUResStrategy π).falsifies ∧
    ∀ (n zVar : Nat) (rest : Prefix),
      Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest →
      (extractQUResDecisionList n zVar π).rules.length ≤ π.size ∧
      ∀ (x : OracleCircuit.Word) (e : QAssign),
        (∀ i < n, e i = OracleCircuit.lookup x i) →
        (extractQUResStrategy π).resp zVar e = (extractQUResDecisionList n zVar π).eval x := by
  refine ⟨qures_extracts_winning_strategy π, fun n zVar rest hpre => ?_⟩
  refine ⟨(List.length_filterMap_le _ _).trans (by simp [QUResProof.size]), fun x e hxe => ?_⟩
  let cores := buildActiveCores Φ.qprefix π.steps
  have hinv := buildActiveCores_qu_inv π.valid
  let initCur := (List.range n).foldl (fun c i => updateAssign c i (e i)) (fun _ => false)
  have hwalk : ∀ (m : Nat) (tail : Prefix) (c₀ : QAssign),
      runQResStrategyAux Φ.qprefix cores π.steps (embedExistentialPrefix m ++ tail) c₀ zVar e =
        runQResStrategyAux Φ.qprefix cores π.steps tail
          ((List.range m).foldl (fun c i => updateAssign c i (e i)) c₀) zVar e := by
    intro m; induction m with
    | zero => intro tail c₀; simp [embedExistentialPrefix]
    | succ m ih =>
        intro tail c₀
        have hexp : embedExistentialPrefix (m + 1) ++ tail =
            embedExistentialPrefix m ++ ((.exist, m) :: tail) := by
          simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton,
            List.append_assoc, List.singleton_append]
        rw [hexp, ih]
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, runQResStrategyAux]
  have hresp : (extractQUResStrategy π).resp zVar e =
      evalQResUnivDecision Φ.qprefix cores π.steps zVar initCur := by
    dsimp only [extractQUResStrategy]
    conv => lhs; arg 4; rw [hpre]
    rw [hwalk]
    dsimp only [runQResStrategyAux]
    simp only [↓reduceIte, cores, initCur]
  have hinit_eq : ∀ i < n, initCur i = OracleCircuit.lookup x i := by
    suffices h : ∀ (m : Nat) (c₀ : QAssign) (i : Nat), i < m →
        ((List.range m).foldl (fun c j => updateAssign c j (e j)) c₀) i = e i by
      intro i hi; exact (h n (fun _ => false) i hi).trans (hxe i hi)
    intro m; induction m with
    | zero => intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ m ih =>
        intro c₀ i hi
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases him : i = m
        · subst him; exact updateAssign_self _ _ _
        · rw [updateAssign_ne _ him]; exact ih c₀ i (by omega)
  have hz_not_n : zVar ∉ prefixVars (embedExistentialPrefix n) := by
    have hnd := Φ.wf_prefix; rw [hpre] at hnd
    have hnd' : (prefixVars (embedExistentialPrefix n) ++ prefixVars ((.univ, zVar) :: rest)).Nodup := by
      simpa only [prefixVars, List.map_append] using hnd
    exact fun hm => (List.nodup_append.mp hnd').2.2 zVar hm zVar List.mem_cons_self rfl
  have hz_lev : levelOf Φ.qprefix zVar = n := by
    rw [hpre, levelOf_append_right hz_not_n]
    simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf, ↓reduceIte, Nat.add_zero]
  rw [hresp]
  change _ = (DecisionList.mk ((List.range π.steps.length).filterMap
      (mkQResDLRule n zVar Φ.qprefix cores π.steps)) false).eval x
  rw [find?_filterMap_rule_qu]
  dsimp only [evalQResUnivDecision]
  have hfind : (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps zVar initCur) =
      (List.range π.steps.length).findSome? (fun k =>
        match mkQResDLRule n zVar Φ.qprefix cores π.steps k with
        | some (conj, b) => if evalRuleConj conj x then some b else none
        | none => none) := by
    refine findSome?_congr_mem fun k hk => ?_
    have hk_lt : k < π.steps.length := List.mem_range.mp hk
    dsimp only [matchUnivRedRule, mkQResDLRule]
    rw [List.getElem?_eq_getElem hk_lt]
    cases hsk : π.steps[k]'hk_lt with
    | axiomClause _ | resolve _ _ _ _ => rfl
    | univRed u₀ idx qc =>
        dsimp only
        by_cases hcond : (decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar) &&
            (decide (({ var := zVar, sign := true } : QLit) ∈ cores.getD idx []) ||
             decide (({ var := zVar, sign := false } : QLit) ∈ cores.getD idx []))) = true
        · simp only [hcond, Bool.true_and, ↓reduceIte]
          have hlev_uz : levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
          have hd_lt : ∀ l ∈ cores.getD k [], l.var < n := by
            intro l hl
            have hlt_z : levelOf Φ.qprefix l.var < n := by
              have h1 := ((hinv.2 k hk_lt).2.2.2.2 u₀ idx qc hsk).2.2 l hl
              omega
            by_cases hlt : l.var < n
            · exact hlt
            · have hnin : l.var ∉ prefixVars (embedExistentialPrefix n) := by
                rw [prefixVars_embedExistentialPrefix]; intro hm; exact hlt (List.mem_range.mp hm)
              have hge : n ≤ levelOf Φ.qprefix l.var := by
                rw [hpre, levelOf_append_right hnin]
                simp only [embedExistentialPrefix, List.length_map, List.length_range]; omega
              omega
          rw [evalRuleConj_filterMap_eq_not_eval_qu hd_lt hinit_eq]
        · have hcf : (decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar) &&
              (decide (({ var := zVar, sign := true } : QLit) ∈ cores.getD idx []) ||
               decide (({ var := zVar, sign := false } : QLit) ∈ cores.getD idx []))) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]
  rfl

/-- **Constant-Depth `AC⁰` Universal Strategy Extraction for `QU-Res`:**
From any `π : QUResProof Φ` with `Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest`,
constructively extracts a well-formed `AC0Circuit` of `varCount = n`, constant depth `≤ 3`, and
gate count `≤ 2 * n + 2 * π.size + 2` computing `(extractQUResStrategy π).resp zVar`. -/
theorem qures_extracts_ac0_strategy {Φ : PCNF} {n zVar : Nat} {rest : Prefix}
    (hpre : Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest)
    (π : QUResProof Φ) :
    let S := extractQUResStrategy π
    let C := decisionListToAC0 (extractQUResDecisionList n zVar π)
    S.falsifies ∧ C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 3 ∧
    C.gates.length ≤ 2 * n + 2 * π.size + 2 ∧
    ∀ (x : OracleCircuit.Word) (e : QAssign),
      (∀ i < n, e i = OracleCircuit.lookup x i) → S.resp zVar e = C.eval x := by
  obtain ⟨hfals, hdl⟩ := qures_extracts_poly_strategy π
  obtain ⟨hlen_dl, heval_dl⟩ := hdl n zVar rest hpre
  obtain ⟨hwf, hvc, hdepth, hClen, hCeval⟩ :=
    decisionListToAC0_spec (extractQUResDecisionList n zVar π)
  refine ⟨hfals, hwf, hvc, hdepth, by omega, fun x e hxe => ?_⟩
  rw [heval_dl x e hxe, hCeval x]

/-- **Unconditional Exponential Lower Bound for `QU-Res` on `QParity_n`:**
Whenever `1 ≤ n`, `1 ≤ ℓ`, and `16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1`, every `QU-Res` refutation
`π` of `qparityPCNF n` satisfies `3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2)` (`π.size = 2^{Ω(n^{1/6})}`). -/
theorem qures_qparity_exp_lower_bound {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1)
    (π : QUResProof (qparityPCNF n)) :
    3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2) := by
  obtain ⟨hfals, hwf, hvc, hdepth, hsz, heval⟩ :=
    qures_extracts_ac0_strategy (Φ := qparityPCNF n) (n := n) (zVar := n)
      (rest := (List.range n).map fun i => (.exist, n + 1 + i)) rfl π
  let C := decisionListToAC0 (extractQUResDecisionList n n π)
  have hcomp : ∀ x ∈ wordsOfLen n, C.eval x = parityWord x := by
    intro x hx
    rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
    exact qparity_unique_winning_strategy hn (extractQUResStrategy π) hfals x hx
  have hdegC : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hp : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ 3 :=
      Nat.pow_le_pow_right (by omega) hdepth
    have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ 3 + 1 := by omega
    have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ 3 + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hlb := AC0ParityLowerBound.parity_ac0_lower_bound n ℓ hℓ C hwf hvc hcomp hdegC
  dsimp only [C] at hlb
  omega

/-- **Super-Polynomial `QU-Res` Lower Bound on `QParity_n`:**
No family of `QU-Res` refutations of `qparityPCNF n` has polynomial size `≤ A * (n + 2) ^ k`. -/
theorem qures_qparity_superpoly_lower_bound (A k : Nat)
    (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)) :
    ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k) := by
  intro hpoly
  let C (n : Nat) : AC0Circuit :=
    match n with
    | 0 => { varCount := 0, gates := [.const false], output := 0 }
    | m + 1 => decisionListToAC0 (extractQUResDecisionList (m + 1) (m + 1) (π (m + 1) (Nat.succ_pos m)))
  have hwf : ∀ n, (C n).WellFormed := by
    intro n; cases n with
    | zero =>
        refine ⟨Nat.zero_lt_one, fun i => ?_⟩
        rcases i with ⟨iv, hi⟩
        have hiv : iv = 0 := by change iv < 1 at hi; omega
        subst hiv; rfl
    | succ m => exact (decisionListToAC0_spec _).1
  have hvc : ∀ n, (C n).varCount = n := by
    intro n; cases n <;> rfl
  have hdepth : ∀ n, (C n).depth ≤ 3 := by
    intro n; cases n with
    | zero => exact Nat.zero_le 3
    | succ m => exact (decisionListToAC0_spec _).2.2.1
  have hsize : ∀ n, (C n).gates.length ≤ (2 * A + 2) * (n + 2) ^ (k + 1) := by
    intro n; cases n with
    | zero =>
        change 1 ≤ (2 * A + 2) * 2 ^ (k + 1)
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        exact Nat.le_trans hpos (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
        let N := m + 1
        obtain ⟨_, _, _, _, hsz, _⟩ :=
          qures_extracts_ac0_strategy (Φ := qparityPCNF N) (n := N) (zVar := N)
            (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl (π N (Nat.succ_pos m))
        have hp := hpoly N (Nat.succ_pos m)
        have h2A : 2 * (π N (Nat.succ_pos m)).size ≤ 2 * A * (N + 2) ^ k := by
          have := Nat.mul_le_mul_left 2 hp; rwa [← Nat.mul_assoc] at this
        have hpow_ge1 : 1 ≤ (N + 2) ^ k := Nat.pow_pos (by omega)
        have hlin : 2 * N + 2 ≤ 2 * (N + 2) := by omega
        calc
          (C N).gates.length ≤ 2 * N + 2 * (π N (Nat.succ_pos m)).size + 2 := hsz
          _ ≤ 2 * (N + 2) * (N + 2) ^ k + 2 * A * (N + 2) ^ (k + 1) := by
                have h1 : 2 * N + 2 ≤ 2 * (N + 2) * (N + 2) ^ k :=
                  Nat.le_trans hlin (Nat.le_mul_of_pos_right _ hpow_ge1)
                have h2 : 2 * A * (N + 2) ^ k ≤ 2 * A * (N + 2) ^ (k + 1) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
                omega
          _ = 2 * (N + 2) ^ (k + 1) + 2 * A * (N + 2) ^ (k + 1) := by
                rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm ((N + 2) ^ k) (N + 2)]
          _ = (2 * A + 2) * (N + 2) ^ (k + 1) := by rw [Nat.add_comm, ← Nat.add_mul]
  apply parity_not_in_AC0 3 (2 * A + 2) (k + 1) C hwf hvc hdepth hsize
  intro n x hx
  cases n with
  | zero =>
      obtain rfl : x = [] := (mem_wordsOfLen_iff 0 x).mp hx |> List.eq_nil_of_length_eq_zero
      rfl
  | succ m =>
      obtain ⟨hfals, _, _, _, _, heval⟩ :=
        qures_extracts_ac0_strategy (Φ := qparityPCNF (m + 1)) (n := m + 1) (zVar := m + 1)
          (rest := (List.range (m + 1)).map fun i => (.exist, m + 2 + i)) rfl (π (m + 1) (Nat.succ_pos m))
      rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
      exact qparity_unique_winning_strategy (Nat.succ_pos m) _ hfals x hx

/-! ## Section 2: Explicit `O(n)` `LD-Q-Res` Refutations of `QParity_n` and `KBKF_n` -/

/-- The variable list of `qparityPrefix n` is `List.range (2 * n + 1)`. -/
theorem qparityPrefix_vars_eq (n : Nat) :
    prefixVars (qparityPrefix n) = List.range (2 * n + 1) := by
  have h1 : prefixVars (embedExistentialPrefix n) = List.range n := prefixVars_embedExistentialPrefix n
  have h2 : prefixVars ((.univ, n) :: (List.range n).map fun i => (.exist, n + 1 + i)) =
      n :: (List.range n).map (n + 1 + ·) := by
    simp only [prefixVars, List.map_cons, List.map_map]
    rfl
  rw [show qparityPrefix n = embedExistentialPrefix n ++
      (.univ, n) :: (List.range n).map fun i => (.exist, n + 1 + i) from rfl]
  simp only [prefixVars, List.map_append] at h1 h2 ⊢
  rw [h1, h2]
  have hshift : ∀ m a : Nat, List.range a ++ (List.range m).map (a + ·) = List.range (a + m) := by
    intro m; induction m with
    | zero => intro a; simp
    | succ m ih =>
        intro a
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, ih a]
        rw [show a + (m + 1) = (a + m) + 1 from by omega, List.range_succ]
  have hleft : List.range n ++ [n] = List.range (n + 1) := by
    rw [List.range_succ]
  calc
    List.range n ++ (n :: (List.range n).map (n + 1 + ·))
      = (List.range n ++ [n]) ++ (List.range n).map (n + 1 + ·) := by simp [List.append_assoc]
    _ = List.range (n + 1) ++ (List.range n).map (n + 1 + ·) := by rw [hleft]
    _ = List.range ((n + 1) + n) := hshift n (n + 1)
    _ = List.range (2 * n + 1) := by rw [show (n + 1) + n = 2 * n + 1 from by omega]

/-- A clause whose variable list is duplicate-free (`Nodup`) is non-tautological. -/
theorem isNonTaut_of_nodup_vars {c : QClause} (hnd : (c.map QLit.var).Nodup) :
    isNonTaut c = true := by
  dsimp only [isNonTaut, isTautology]
  rw [Bool.not_eq_true', List.any_eq_false]
  intro l hl
  rw [decide_eq_true_eq]
  intro hcomp
  have hinj : ∀ (d : QClause), (d.map QLit.var).Nodup →
      ∀ {x y : QLit}, x ∈ d → y ∈ d → x.var = y.var → x = y := by
    intro d hd
    induction d with
    | nil => intro x _ hx; cases hx
    | cons a as ih =>
        intro x y hx hy hv
        obtain ⟨hnin, hnd_as⟩ := List.nodup_cons.mp hd
        rcases List.mem_cons.mp hx with rfl | hxs
        · rcases List.mem_cons.mp hy with rfl | hys
          · rfl
          · exfalso; exact hnin (List.mem_map.mpr ⟨y, hys, hv.symm⟩)
        · rcases List.mem_cons.mp hy with rfl | hys
          · exfalso; exact hnin (List.mem_map.mpr ⟨x, hxs, hv⟩)
          · exact ih hnd_as hxs hys hv
  have heq := hinj c hnd hl hcomp rfl
  have hsg := congrArg QLit.sign heq
  dsimp only at hsg
  cases hs : l.sign <;> rw [hs] at hsg <;> cases hsg

/-- Quantification and level of `v < n` in `embedExistentialPrefix n`. -/
theorem quantOf_embed_exist_lt {n v : Nat} (hv : v < n) :
    quantOf (embedExistentialPrefix n) v = some .exist ∧
    levelOf (embedExistentialPrefix n) v = v := by
  induction n with
  | zero => omega
  | succ m ih =>
      have hsp : embedExistentialPrefix (m + 1) = embedExistentialPrefix m ++ [(.exist, m)] := by
        simp [embedExistentialPrefix, List.range_succ]
      rw [hsp]
      by_cases hlt : v < m
      · have hm : v ∈ prefixVars (embedExistentialPrefix m) := by
          rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hlt
        rw [quantOf_append_left hm, levelOf_append_left hm]
        exact ih hlt
      · have hvm : v = m := by omega
        subst hvm
        have hnin : v ∉ prefixVars (embedExistentialPrefix v) := by
          rw [prefixVars_embedExistentialPrefix, List.mem_range]; omega
        rw [quantOf_append_right hnin, levelOf_append_right hnin]
        simp [embedExistentialPrefix, quantOf, levelOf]

/-- Quantification and level inside a shifted uniform quantifier block `(q, base + i)`. -/
theorem quantOf_map_shift {q : Quant} :
    ∀ (m base v : Nat), v < m →
      quantOf ((List.range m).map fun i => (q, base + i)) (base + v) = some q ∧
      levelOf ((List.range m).map fun i => (q, base + i)) (base + v) = v
  | 0, _, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | m + 1, base, v, hv => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hvars : prefixVars ((List.range m).map fun i => (q, base + i)) =
          (List.range m).map (base + ·) := by
        simp [prefixVars]
      by_cases hlt : v < m
      · have hm : base + v ∈ prefixVars ((List.range m).map fun i => (q, base + i)) := by
          rw [hvars]; exact List.mem_map.mpr ⟨v, List.mem_range.mpr hlt, rfl⟩
        rw [quantOf_append_left hm, levelOf_append_left hm]
        exact quantOf_map_shift m base v hlt
      · have hvm : v = m := by omega
        subst hvm
        have hnin : base + v ∉ prefixVars ((List.range v).map fun i => (q, base + i)) := by
          rw [hvars, List.mem_map]; rintro ⟨i, hi, heq⟩; have := List.mem_range.mp hi; omega
        rw [quantOf_append_right hnin, levelOf_append_right hnin]
        simp [quantOf, levelOf]

/-- In `qparityPrefix n`, variable `n` is universally quantified at level `n`. -/
theorem qparity_quantOf_univ_n (n : Nat) :
    quantOf (qparityPrefix n) n = some .univ ∧ levelOf (qparityPrefix n) n = n := by
  have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix, List.mem_range]; omega
  dsimp only [qparityPrefix]
  rw [quantOf_append_right hnin, levelOf_append_right hnin]
  simp [embedExistentialPrefix, quantOf, levelOf]

/-- Every variable `v ≤ 2 * n` in `qparityPrefix n` has level `v`, universal iff `v = n`. -/
theorem qparity_quantOf_var {n v : Nat} (hv : v ≤ 2 * n) :
    quantOf (qparityPrefix n) v = some (if v == n then .univ else .exist) ∧
    levelOf (qparityPrefix n) v = v := by
  by_cases hlt : v < n
  · have hm : v ∈ prefixVars (embedExistentialPrefix n) := by
      rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hlt
    dsimp only [qparityPrefix]
    rw [quantOf_append_left hm, levelOf_append_left hm, beq_false_of_ne (by omega)]
    exact quantOf_embed_exist_lt hlt
  · by_cases heq : v = n
    · subst heq; simp [qparity_quantOf_univ_n]
    · have hnin : v ∉ prefixVars (embedExistentialPrefix n) := by
        rw [prefixVars_embedExistentialPrefix, List.mem_range]; omega
      dsimp only [qparityPrefix]
      rw [quantOf_append_right hnin, levelOf_append_right hnin]
      have hne_vn : v ≠ n := heq
      simp only [quantOf, levelOf, hne_vn, ↓reduceIte, beq_false_of_ne hne_vn,
        show (embedExistentialPrefix n).length = n from by simp [embedExistentialPrefix]]
      have hsh := quantOf_map_shift (q := .exist) n (n + 1) (v - (n + 1)) (by omega)
      rw [show (n + 1) + (v - (n + 1)) = v from by omega] at hsh
      exact ⟨hsh.1, by rw [hsh.2]; omega⟩

/-- Composition of sequential `LD-Q-Res` step validity across `s₁ ++ s₂`. -/
theorem ldStepsValid_append {Φ : PCNF} {s₁ s₂ : List LDStep} :
    ∀ (prev : List LDClause),
      ldStepsValid Φ prev (s₁ ++ s₂) =
        (ldStepsValid Φ prev s₁ && ldStepsValid Φ (prev ++ s₁.map LDStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [ldStepsValid]
  | cons s ss ih =>
      intro prev
      dsimp only [List.cons_append, ldStepsValid]
      rw [ih (prev ++ [s.clause]), Bool.and_assoc]
      have hmap : (prev ++ [s.clause]) ++ ss.map LDStep.clause =
          prev ++ (s :: ss).map LDStep.clause := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      rw [hmap]

/-- Every literal in `ldMergeClauses cL cR piv` avoids `piv` and inherits its variable from `cL` or `cR`. -/
theorem mem_ldMerge_var_in {cL cR : LDClause} {piv : Nat} {x : LDLit}
    (hx : x ∈ ldMergeClauses cL cR piv) :
    x.var ≠ piv ∧ ((∃ a ∈ cL, a.var = x.var) ∨ (∃ a ∈ cR, a.var = x.var)) := by
  let comb := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  obtain ⟨⟨a, ha, hav⟩, _, _⟩ := (normLDClause_spec comb).2.2 x hx
  rcases List.mem_append.mp ha with haL | haR
  · obtain ⟨haL_in, hne⟩ := List.mem_filter.mp haL
    exact ⟨hav ▸ bne_iff_ne.mp hne, Or.inl ⟨a, haL_in, hav⟩⟩
  · obtain ⟨haR_in, hne⟩ := List.mem_filter.mp haR
    exact ⟨hav ▸ bne_iff_ne.mp hne, Or.inr ⟨a, haR_in, hav⟩⟩

/-- If both `cL` and `cR` agree on non-star polarity `p` for variable `v ≠ piv`, `ldMergeClauses` preserves `⟨v, p⟩`. -/
theorem ldMerge_only_of_agree {cL cR : LDClause} {piv v : Nat} {p : LDPol}
    (hp : p ≠ .star)
    (hagree : ∀ l ∈ cL ++ cR, l.var = v → l.pol = p) :
    (∀ l ∈ ldMergeClauses cL cR piv, l.var = v → l.pol = p) ∧
    (v ≠ piv → (⟨v, p⟩ ∈ cL ∨ ⟨v, p⟩ ∈ cR) → ⟨v, p⟩ ∈ ldMergeClauses cL cR piv) := by
  let comb := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  have hcomb_ag : ∀ l ∈ comb, l.var = v → l.pol = p := by
    intro l hl hlv
    rcases List.mem_append.mp hl with h1 | h2
    · exact hagree l (List.mem_append_left _ (List.mem_filter.mp h1).1) hlv
    · exact hagree l (List.mem_append_right _ (List.mem_filter.mp h2).1) hlv
  refine ⟨fun l hl hlv => ?_, fun hne hmem => ?_⟩
  · obtain ⟨⟨a, ha, hav⟩, hns, hst⟩ := (normLDClause_spec comb).2.2 l hl
    by_cases hls : l.pol = .star
    · rcases hst hls with ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne_ab⟩
      · exact False.elim (hp ((hcomb_ag b hb (hbv.trans hlv)).symm.trans hbs))
      · have h1 := hcomb_ag a₁ ha₁ (hv₁.trans hlv)
        have h2 := hcomb_ag a₂ ha₂ (hv₂.trans hlv)
        exact False.elim (hne_ab (h1.trans h2.symm))
    · obtain ⟨b, hb, rfl⟩ := hns hls
      exact hcomb_ag b hb hlv
  · have hmem_comb : ⟨v, p⟩ ∈ comb := by
      rcases hmem with hL | hR
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hL, bne_iff_ne.mpr hne⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hR, bne_iff_ne.mpr hne⟩)
    obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, p⟩ hmem_comb
    dsimp only at hvy hpy
    have hyp : y.pol = p := by
      obtain ⟨⟨_, _, _⟩, hns, hst⟩ := (normLDClause_spec comb).2.2 y hy_in
      by_cases hys : y.pol = .star
      · rcases hst hys with ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne_ab⟩
        · exact False.elim (hp ((hcomb_ag b hb (hbv.trans hvy.symm)).symm.trans hbs))
        · have h1 := hcomb_ag a₁ ha₁ (hv₁.trans hvy.symm)
          have h2 := hcomb_ag a₂ ha₂ (hv₂.trans hvy.symm)
          exact False.elim (hne_ab (h1.trans h2.symm))
      · obtain ⟨b, hb, rfl⟩ := hns hys
        exact hcomb_ag b hb hvy.symm
    have hy_eq : y = ⟨v, p⟩ := by cases y; simp_all
    rwa [← hy_eq]

/-- Helper proving `LDStep.ldResolve piv iL iR (ldMergeClauses cL cR piv)` is valid. -/
theorem ldMerge_valid_pair {Φ : PCNF} {prev : List LDClause}
    {piv iL iR : Nat} {cL cR : LDClause}
    (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hpiv : isExistVar Φ.qprefix piv = true)
    (hposL : ⟨piv, .pos⟩ ∈ cL) (hnegR : ⟨piv, .neg⟩ ∈ cR)
    (honlyL : ∀ l ∈ cL, l.var = piv → l.pol = .pos)
    (honlyR : ∀ l ∈ cR, l.var = piv → l.pol = .neg)
    (hcompat : ldResolveCompat Φ.qprefix piv cL cR = true) :
    (LDStep.ldResolve piv iL iR (ldMergeClauses cL cR piv)).isValid Φ prev = true := by
  dsimp only [LDStep.isValid]
  rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hpiv, hposL⟩, hnegR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩, hcompat⟩, trivial⟩
  · by_cases hv : l.var = piv
    · exact Or.inr (beq_iff_eq.mpr (honlyL l hl hv))
    · exact Or.inl (bne_iff_ne.mpr hv)
  · by_cases hv : l.var = piv
    · exact Or.inr (beq_iff_eq.mpr (honlyR l hl hv))
    · exact Or.inl (bne_iff_ne.mpr hv)

/-- Helper proving `LDStep.univRed u idx c` is valid when all existential literals precede `u`. -/
theorem ldUnivRed_valid {Φ : PCNF} {prev : List LDClause} {u idx : Nat}
    {c₀ c : LDClause} (hidx : prev[idx]? = some c₀) (hu : isUnivVar Φ.qprefix u = true)
    (hlev : ∀ l ∈ c₀, isExistVar Φ.qprefix l.var = false ∨ levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)
    (hfilt : c = c₀.filter (fun l => l.var != u)) :
    (LDStep.univRed u idx c).isValid Φ prev = true := by
  dsimp only [LDStep.isValid]
  rw [hidx]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  exact ⟨⟨hu, hlev⟩, hfilt⟩

/-- Helper proving `ldExistWellFormed P c = true` when all existential literals share `(v, p)`. -/
theorem ldExistWellFormed_of_only_exist {P : Prefix} {c : LDClause} {v : Nat} {p : LDPol}
    (hp : p ≠ .star)
    (honly : ∀ l ∈ c, isExistVar P l.var = true → l.var = v ∧ l.pol = p) :
    ldExistWellFormed P c = true := by
  dsimp only [ldExistWellFormed]
  rw [List.all_eq_true]
  intro l hl
  by_cases hex : isExistVar P l.var = true
  · simp only [hex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    obtain ⟨hlv, hlp⟩ := honly l hl hex
    refine ⟨bne_iff_ne.mpr (hlp ▸ hp), fun l' hl' => ?_⟩
    by_cases hne : l'.var = l.var
    · obtain ⟨_, hl'p⟩ := honly l' hl' (hne ▸ hex)
      exact Or.inr (beq_iff_eq.mpr (hl'p.trans hlp.symm))
    · exact Or.inl (bne_iff_ne.mpr hne)
  · simp [hex]

/-- Helper proving `ldResolveCompat P piv cL cR = true` when shared non-pivot variables either
agree on non-star polarity or are universal at level `≥ levelOf P piv`. -/
theorem ldResolveCompat_of_agree_or_ge {P : Prefix} {piv : Nat} {cL cR : LDClause}
    (hwfL : ldExistWellFormed P cL = true) (hwfR : ldExistWellFormed P cR = true)
    (hcond : ∀ l ∈ cL, ∀ l' ∈ cR, l.var = l'.var → l.var ≠ piv →
      (l.pol ≠ .star ∧ l'.pol ≠ .star ∧ l.pol = l'.pol) ∨
      (isExistVar P l.var = false ∧ levelOf P piv ≤ levelOf P l.var)) :
    ldResolveCompat P piv cL cR = true := by
  dsimp only [ldResolveCompat]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr fun l' hl' => ?_, hwfL⟩, hwfR⟩
  by_cases hv : l.var = l'.var
  · rw [← hv]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : l.var = piv
    · simp [hp]
    · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
      rcases hcond l hl l' hl' hv hp with ⟨hnsL, hnsR, heqp⟩ | ⟨hex, hge⟩
      · have h1 : (l.pol != .star) = true := bne_iff_ne.mpr hnsL
        have h2 : (l'.pol != .star) = true := bne_iff_ne.mpr hnsR
        have h3 : (l.pol == l'.pol) = true := beq_iff_eq.mpr heqp
        have hok : (l.pol != .star && l'.pol != .star && l.pol == l'.pol) = true := by
          rw [h1, h2, h3]; rfl
        by_cases he : isExistVar P l.var = true
        · simp [he, hok]
        · have hf : isExistVar P l.var = false := Bool.eq_false_iff.mpr he
          by_cases hlt : levelOf P l.var < levelOf P piv
          · simp [hf, hlt, hok]
          · simp [hf, decide_eq_false hlt]
      · simp only [hex, Bool.false_eq_true, ↓reduceIte]
        simp [decide_eq_false (Nat.not_lt.mpr hge)]
  · simp [bne_iff_ne.mpr hv]

private theorem ld_qparity_exist_var {n v : Nat} (hv : v ≤ 2 * n) (hne : v ≠ n) :
    isExistVar (qparityPrefix n) v = true := by
  have hq := (qparity_quantOf_var hv).1
  simp only [isExistVar, hq, beq_false_of_ne hne]
  rfl

private theorem ld_qparity_univ_n (n : Nat) :
    isUnivVar (qparityPrefix n) n = true := by
  simp only [isUnivVar, (qparity_quantOf_univ_n n).1]
  rfl

private def qpLDClauseInv (n k : Nat) (s : Bool) (c : LDClause) : Prop :=
  ⟨n + 1 + k, if s then .pos else .neg⟩ ∈ c ∧
  ∀ l ∈ c, l.var = n ∨ l = ⟨n + 1 + k, if s then .pos else .neg⟩

private theorem qpLDClauseInv_step {n k : Nat} (hk_lt : k + 1 < n)
    {prev : List LDClause} {iPos iNeg : Nat} {cPos cNeg : LDClause}
    (hPos : prev[iPos]? = some cPos) (hNeg : prev[iNeg]? = some cNeg)
    (hcPos : qpLDClauseInv n (k + 1) true cPos)
    (hcNeg : qpLDClauseInv n (k + 1) false cNeg) :
    let prevT := n + 1 + k
    let curX := k + 1
    let curT := n + 1 + k + 1
    let x0 : QClause := [⟨prevT, true⟩, ⟨curX, true⟩, ⟨curT, false⟩]
    let x1 : QClause := [⟨prevT, true⟩, ⟨curX, false⟩, ⟨curT, true⟩]
    let x2 : QClause := [⟨prevT, false⟩, ⟨curX, true⟩, ⟨curT, true⟩]
    let x3 : QClause := [⟨prevT, false⟩, ⟨curX, false⟩, ⟨curT, false⟩]
    let M := prev.length
    let ax0 := normLDClause (ldClauseFromQClause x0)
    let ax1 := normLDClause (ldClauseFromQClause x1)
    let ax2 := normLDClause (ldClauseFromQClause x2)
    let ax3 := normLDClause (ldClauseFromQClause x3)
    let cR0 := ldMergeClauses cPos ax0 curT
    let cR1 := ldMergeClauses cPos ax3 curT
    let cR2 := ldMergeClauses ax1 cNeg curT
    let cR3 := ldMergeClauses ax2 cNeg curT
    let cOutPos := ldMergeClauses cR0 cR2 curX
    let cOutNeg := ldMergeClauses cR3 cR1 curX
    let blk : List LDStep :=
      [ .axiomClause x0, .axiomClause x1, .axiomClause x2, .axiomClause x3,
        .ldResolve curT iPos (M + 0) cR0,
        .ldResolve curT iPos (M + 3) cR1,
        .ldResolve curT (M + 1) iNeg cR2,
        .ldResolve curT (M + 2) iNeg cR3,
        .ldResolve curX (M + 4) (M + 6) cOutPos,
        .ldResolve curX (M + 7) (M + 5) cOutNeg ]
    ldStepsValid (qparityPCNF n) prev blk = true ∧
    qpLDClauseInv n k true cOutPos ∧ qpLDClauseInv n k false cOutNeg := by
  intro prevT curX curT x0 x1 x2 x3 M ax0 ax1 ax2 ax3 cR0 cR1 cR2 cR3 cOutPos cOutNeg blk
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hxor_in : ∀ (a b c : Bool),
      [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩] ∈ xorGateClauses prevT curX curT →
      [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩] ∈ (qparityPCNF n).matrix := fun a b c hmem => by
    dsimp only [qparityPCNF, qparityMatrix]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_left _ ?_
    dsimp only [xorChainClauses]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩)
    simpa [prevT, curX, curT, Nat.add_assoc] using hmem
  have hx0_in : x0 ∈ (qparityPCNF n).matrix := hxor_in true true false (by simp [xorGateClauses])
  have hx1_in : x1 ∈ (qparityPCNF n).matrix := hxor_in true false true (by simp [xorGateClauses])
  have hx2_in : x2 ∈ (qparityPCNF n).matrix := hxor_in false true true (by simp [xorGateClauses])
  have hx3_in : x3 ∈ (qparityPCNF n).matrix := hxor_in false false false (by simp [xorGateClauses])
  have hnt3 : ∀ (a b c : Bool), isNonTaut [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩] = true := fun a b c =>
    isNonTaut_of_nodup_vars (by simp [List.nodup_cons, show prevT ≠ curX from by omega,
      show prevT ≠ curT from by omega, show curX ≠ curT from by omega])
  have hax_mem : ∀ (raw : QClause) (hnt : isNonTaut raw = true) (l : LDLit),
      l ∈ normLDClause (ldClauseFromQClause raw) ↔ l ∈ ldClauseFromQClause raw :=
    fun raw hnt l => mem_normLDClause_of_nonTaut hnt l
  have hax_only : ∀ (a b c : Bool) (l : LDLit),
      l ∈ normLDClause (ldClauseFromQClause [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩]) →
      l = ⟨prevT, if a then .pos else .neg⟩ ∨
      l = ⟨curX, if b then .pos else .neg⟩ ∨
      l = ⟨curT, if c then .pos else .neg⟩ := fun a b c l hl => by
    rw [hax_mem _ (hnt3 a b c)] at hl
    simpa [ldClauseFromQClause, ldLitFromQLit] using hl
  have hcurT_ex : isExistVar (qparityPrefix n) curT = true :=
    ld_qparity_exist_var (by omega) (by omega)
  have hcurX_ex : isExistVar (qparityPrefix n) curX = true :=
    ld_qparity_exist_var (by omega) (by omega)
  have hprevT_ex : isExistVar (qparityPrefix n) prevT = true :=
    ld_qparity_exist_var (by omega) (by omega)
  have hcompat_t : ∀ c₁ c₂ : LDClause,
      (∀ l ∈ c₁, ∀ l' ∈ c₂, l.var = l'.var → l.var ≠ curT → False) →
      ldExistWellFormed (qparityPrefix n) c₁ = true →
      ldExistWellFormed (qparityPrefix n) c₂ = true →
      ldResolveCompat (qparityPrefix n) curT c₁ c₂ = true := by
    intro c₁ c₂ hnoSh hwf1 hwf2
    exact ldResolveCompat_of_agree_or_ge hwf1 hwf2 fun l hl l' hl' hveq hnep =>
      False.elim (hnoSh l hl l' hl' hveq hnep)
  have hwf_pos : ldExistWellFormed (qparityPrefix n) cPos = true :=
    ldExistWellFormed_of_only_exist (v := n + 1 + (k + 1)) (p := .pos) (by simp) fun l hl hex => by
      rcases hcPos.2 l hl with hn | rfl
      · exfalso; rw [hn] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hwf_neg : ldExistWellFormed (qparityPrefix n) cNeg = true :=
    ldExistWellFormed_of_only_exist (v := n + 1 + (k + 1)) (p := .neg) (by simp) fun l hl hex => by
      rcases hcNeg.2 l hl with hn | rfl
      · exfalso; rw [hn] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hwf_ax : ∀ (a b c : Bool),
      ldExistWellFormed (qparityPrefix n)
        (normLDClause (ldClauseFromQClause [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩])) = true := by
    intro a b c
    dsimp only [ldExistWellFormed]
    rw [List.all_eq_true]
    intro l hl
    rcases hax_only a b c l hl with rfl | rfl | rfl
    · simp only [hprevT_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by cases a <;> rfl, fun l' hl' => ?_⟩
      rcases hax_only a b c l' hl' with rfl | rfl | rfl
      · exact Or.inr (beq_self_eq_true _)
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
    · simp only [hcurX_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by cases b <;> rfl, fun l' hl' => ?_⟩
      rcases hax_only a b c l' hl' with rfl | rfl | rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inr (beq_self_eq_true _)
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
    · simp only [hcurT_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by cases c <;> rfl, fun l' hl' => ?_⟩
      rcases hax_only a b c l' hl' with rfl | rfl | rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inr (beq_self_eq_true _)
  have hn_not_ax : ∀ (a b c : Bool) (l : LDLit),
      l ∈ normLDClause (ldClauseFromQClause [⟨prevT, a⟩, ⟨curX, b⟩, ⟨curT, c⟩]) → l.var ≠ n := by
    intro a b c l hl
    rcases hax_only a b c l hl with rfl | rfl | rfl <;> dsimp only <;> omega
  have hcompat0 : ldResolveCompat (qparityPrefix n) curT cPos ax0 = true :=
    hcompat_t cPos ax0 (fun l hl l' hl' hveq hnep => by
      rcases hcPos.2 l hl with hn | rfl
      · exact hn_not_ax true true false l' hl' (hveq.symm.trans hn)
      · exact hnep rfl) hwf_pos (hwf_ax true true false)
  have hcompat3 : ldResolveCompat (qparityPrefix n) curT cPos ax3 = true :=
    hcompat_t cPos ax3 (fun l hl l' hl' hveq hnep => by
      rcases hcPos.2 l hl with hn | rfl
      · exact hn_not_ax false false false l' hl' (hveq.symm.trans hn)
      · exact hnep rfl) hwf_pos (hwf_ax false false false)
  have hcompat1 : ldResolveCompat (qparityPrefix n) curT ax1 cNeg = true :=
    hcompat_t ax1 cNeg (fun l hl l' hl' hveq hnep => by
      rcases hcNeg.2 l' hl' with hn | rfl
      · exact hn_not_ax true false true l hl (hveq.trans hn)
      · exact hnep (hveq.trans rfl)) (hwf_ax true false true) hwf_neg
  have hcompat2 : ldResolveCompat (qparityPrefix n) curT ax2 cNeg = true :=
    hcompat_t ax2 cNeg (fun l hl l' hl' hveq hnep => by
      rcases hcNeg.2 l' hl' with hn | rfl
      · exact hn_not_ax false true true l hl (hveq.trans hn)
      · exact hnep (hveq.trans rfl)) (hwf_ax false true true) hwf_neg
  -- Describe `cR0`, `cR1`, `cR2`, `cR3` via `ldMerge_only_of_agree` and `mem_ldMerge_var_in`.
  have hr_props :
      ∀ {c₁ c₂ : LDClause} {sp sx : LDPol}, sp ≠ .star → sx ≠ .star →
        (∀ l ∈ c₁ ++ c₂, l.var = prevT → l.pol = sp) →
        (∀ l ∈ c₁ ++ c₂, l.var = curX → l.pol = sx) →
        (⟨prevT, sp⟩ ∈ c₁ ∨ ⟨prevT, sp⟩ ∈ c₂) →
        (⟨curX, sx⟩ ∈ c₁ ∨ ⟨curX, sx⟩ ∈ c₂) →
        (∀ l ∈ c₁ ++ c₂, l.var = n ∨ l.var = prevT ∨ l.var = curX ∨ l.var = curT) →
        let m := ldMergeClauses c₁ c₂ curT
        ⟨prevT, sp⟩ ∈ m ∧ ⟨curX, sx⟩ ∈ m ∧
        ∀ l ∈ m, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l = ⟨curX, sx⟩ := by
    intro c₁ c₂ sp sx hsp hsx haggP haggX hmP hmX hvAll m
    have h1 := ldMerge_only_of_agree (piv := curT) hsp haggP
    have h2 := ldMerge_only_of_agree (piv := curT) hsx haggX
    refine ⟨h1.2 (by omega) hmP, h2.2 (by omega) hmX, fun l hl => ?_⟩
    obtain ⟨hne, hor⟩ := mem_ldMerge_var_in hl
    have hvar : l.var = n ∨ l.var = prevT ∨ l.var = curX ∨ l.var = curT := by
      rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
      · rw [← hav]; exact hvAll a (List.mem_append_left _ ha)
      · rw [← hav]; exact hvAll a (List.mem_append_right _ ha)
    rcases hvar with hn | hp | hx | ht
    · exact Or.inl hn
    · exact Or.inr (Or.inl (by
        rcases l with ⟨lv, lp⟩; dsimp at hp; subst hp
        exact congrArg (LDLit.mk prevT) (h1.1 ⟨prevT, lp⟩ hl rfl)))
    · exact Or.inr (Or.inr (by
        rcases l with ⟨lv, lp⟩; dsimp at hx; subst hx
        exact congrArg (LDLit.mk curX) (h2.1 ⟨curX, lp⟩ hl rfl)))
    · exact False.elim (hne ht)
  have hcPos_n : ∀ l ∈ cPos, l.var ≠ prevT ∧ l.var ≠ curX := fun l hl => by
    rcases hcPos.2 l hl with hn | rfl <;> refine ⟨by dsimp; omega, by dsimp; omega⟩
  have hcNeg_n : ∀ l ∈ cNeg, l.var ≠ prevT ∧ l.var ≠ curX := fun l hl => by
    rcases hcNeg.2 l hl with hn | rfl <;> refine ⟨by dsimp; omega, by dsimp; omega⟩
  have hR0 := hr_props (sp := .pos) (sx := .pos) (by simp) (by simp)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · exfalso; exact (hcPos_n l h1).1 hlv
      · rcases hax_only true true false l h2 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega))
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · exfalso; exact (hcPos_n l h1).2 hlv
      · rcases hax_only true true false l h2 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega))
    (Or.inr (by rw [hax_mem _ (hnt3 true true false)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (Or.inr (by rw [hax_mem _ (hnt3 true true false)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · exact (hcPos.2 l h1).elim Or.inl fun h => Or.inr (Or.inr (Or.inr (by rw [h]; dsimp only [curT]; omega)))
      · rcases hax_only true true false l h2 with rfl | rfl | rfl <;> simp)
  have hR1 := hr_props (sp := .neg) (sx := .neg) (by simp) (by simp)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · exfalso; exact (hcPos_n l h1).1 hlv
      · rcases hax_only false false false l h2 with rfl | rfl | rfl <;> rfl)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · exfalso; exact (hcPos_n l h1).2 hlv
      · rcases hax_only false false false l h2 with rfl | rfl | rfl <;> rfl)
    (Or.inr (by rw [hax_mem _ (hnt3 false false false)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (Or.inr (by rw [hax_mem _ (hnt3 false false false)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · exact (hcPos.2 l h1).elim Or.inl fun h => Or.inr (Or.inr (Or.inr (by rw [h]; dsimp only [curT]; omega)))
      · rcases hax_only false false false l h2 with rfl | rfl | rfl <;> simp)
  have hR2 := hr_props (sp := .pos) (sx := .neg) (by simp) (by simp)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only true false true l h1 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega)
      · exfalso; exact (hcNeg_n l h2).1 hlv)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only true false true l h1 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega)
      · exfalso; exact (hcNeg_n l h2).2 hlv)
    (Or.inl (by rw [hax_mem _ (hnt3 true false true)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (Or.inl (by rw [hax_mem _ (hnt3 true false true)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only true false true l h1 with rfl | rfl | rfl <;> simp
      · exact (hcNeg.2 l h2).elim Or.inl fun h => Or.inr (Or.inr (Or.inr (by rw [h]; dsimp only [curT]; omega))))
  have hR3 := hr_props (sp := .neg) (sx := .pos) (by simp) (by simp)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only false true true l h1 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega)
      · exfalso; exact (hcNeg_n l h2).1 hlv)
    (fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only false true true l h1 with rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp at hlv; omega)
      · exfalso; exact (hcNeg_n l h2).2 hlv)
    (Or.inl (by rw [hax_mem _ (hnt3 false true true)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (Or.inl (by rw [hax_mem _ (hnt3 false true true)]; simp [ldClauseFromQClause, ldLitFromQLit]))
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hax_only false true true l h1 with rfl | rfl | rfl <;> simp
      · exact (hcNeg.2 l h2).elim Or.inl fun h => Or.inr (Or.inr (Or.inr (by rw [h]; dsimp only [curT]; omega))))
  have hwf_R : ∀ {c : LDClause} {sp sx : LDPol}, sp ≠ .star → sx ≠ .star →
      (∀ l ∈ c, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l = ⟨curX, sx⟩) →
      ldExistWellFormed (qparityPrefix n) c = true := by
    intro c sp sx hsp hsx hc
    dsimp only [ldExistWellFormed]
    rw [List.all_eq_true]
    intro l hl
    rcases hc l hl with hn | rfl | rfl
    · simp [isExistVar, (qparity_quantOf_univ_n n).1, hn]
    · simp only [hprevT_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨bne_iff_ne.mpr hsp, fun l' hl' => ?_⟩
      rcases hc l' hl' with hn' | h1 | h2
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inr (by rw [h1]; exact beq_self_eq_true _)
      · exact Or.inl (bne_iff_ne.mpr (by rw [h2]; dsimp; omega))
    · simp only [hcurX_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨bne_iff_ne.mpr hsx, fun l' hl' => ?_⟩
      rcases hc l' hl' with hn' | h1 | h2
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inl (bne_iff_ne.mpr (by rw [h1]; dsimp; omega))
      · exact Or.inr (by rw [h2]; exact beq_self_eq_true _)
  have hcompat_x : ∀ {c₁ c₂ : LDClause} {sp sx1 sx2 : LDPol}, sp ≠ .star → sx1 ≠ .star → sx2 ≠ .star →
      (∀ l ∈ c₁, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l = ⟨curX, sx1⟩) →
      (∀ l ∈ c₂, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l = ⟨curX, sx2⟩) →
      ldResolveCompat (qparityPrefix n) curX c₁ c₂ = true := by
    intro c₁ c₂ sp sx1 sx2 hsp hs1 hs2 hc1 hc2
    refine ldResolveCompat_of_agree_or_ge (hwf_R hsp hs1 hc1) (hwf_R hsp hs2 hc2)
      fun l hl l' hl' hveq hnep => ?_
    rcases hc1 l hl with hn | rfl | rfl
    · have hln := (qparity_quantOf_univ_n n).2
      have hlx := (qparity_quantOf_var (n := n) (v := curX) (by omega)).2
      exact Or.inr ⟨by rw [hn, isExistVar, (qparity_quantOf_univ_n n).1]; rfl, by
        rw [hn, hln, hlx]; dsimp only [curX]; omega⟩
    · rcases hc2 l' hl' with hn' | rfl | rfl
      · exfalso; dsimp at hveq; omega
      · exact Or.inl ⟨hsp, hsp, rfl⟩
      · exfalso; dsimp at hveq; omega
    · exact False.elim (hnep rfl)
  have hm_out :
      ∀ {c₁ c₂ : LDClause} {sp : LDPol}, sp ≠ .star →
        ⟨prevT, sp⟩ ∈ c₁ → ⟨prevT, sp⟩ ∈ c₂ →
        (∀ l ∈ c₁, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l.var = curX) →
        (∀ l ∈ c₂, l.var = n ∨ l = ⟨prevT, sp⟩ ∨ l.var = curX) →
        ⟨prevT, sp⟩ ∈ ldMergeClauses c₁ c₂ curX ∧
        ∀ l ∈ ldMergeClauses c₁ c₂ curX, l.var = n ∨ l = ⟨prevT, sp⟩ := by
    intro c₁ c₂ sp hsp hm1 _ hc1 hc2
    have hagg : ∀ l ∈ c₁ ++ c₂, l.var = prevT → l.pol = sp := fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hc1 l h1 with hn | rfl | hx
        · exfalso; omega
        · rfl
        · exfalso; omega
      · rcases hc2 l h2 with hn | rfl | hx
        · exfalso; omega
        · rfl
        · exfalso; omega
    have hld := ldMerge_only_of_agree (cL := c₁) (cR := c₂) (piv := curX) hsp hagg
    refine ⟨hld.2 (by omega) (Or.inl hm1), fun l hl => ?_⟩
    obtain ⟨hne, hor⟩ := mem_ldMerge_var_in hl
    rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
    · rcases hc1 a ha with hn | rfl | hx
      · exact Or.inl (hav.symm.trans hn)
      · exact Or.inr (by cases l; exact congrArg₂ LDLit.mk hav.symm (hld.1 ⟨_, _⟩ hl hav.symm))
      · exact False.elim (hne (hav.symm.trans hx))
    · rcases hc2 a ha with hn | rfl | hx
      · exact Or.inl (hav.symm.trans hn)
      · exact Or.inr (by cases l; exact congrArg₂ LDLit.mk hav.symm (hld.1 ⟨_, _⟩ hl hav.symm))
      · exact False.elim (hne (hav.symm.trans hx))
  have hcOutP := hm_out (sp := .pos) (by simp) hR0.1 hR2.1
    (fun l hl => (hR0.2.2 l hl).imp id (fun h => h.imp id (fun h2 => by rw [h2])))
    (fun l hl => (hR2.2.2 l hl).imp id (fun h => h.imp id (fun h2 => by rw [h2])))
  have hcOutN := hm_out (sp := .neg) (by simp) hR3.1 hR1.1
    (fun l hl => (hR3.2.2 l hl).imp id (fun h => h.imp id (fun h2 => by rw [h2])))
    (fun l hl => (hR1.2.2 l hl).imp id (fun h => h.imp id (fun h2 => by rw [h2])))
  have hiPos_lt : iPos < prev.length := (List.getElem?_eq_some_iff.mp hPos).1
  have hiNeg_lt : iNeg < prev.length := (List.getElem?_eq_some_iff.mp hNeg).1
  have hoff : ∀ (tl : List LDClause) (j : Nat), getElem? (prev ++ tl) (M + j) = tl[j]? := fun tl j => by
    have h := List.getElem?_append_right (l₁ := prev) (l₂ := tl) (Nat.le_add_right M j)
    simpa [M, Nat.add_sub_cancel_left] using h
  refine ⟨?_, hcOutP, hcOutN⟩
  dsimp only [blk, ldStepsValid, LDStep.clause, LDStep.isValid]
  simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true hx0_in, hnt3 true true false⟩, ⟨decide_eq_true hx1_in, hnt3 true false true⟩,
    ⟨decide_eq_true hx2_in, hnt3 false true true⟩, ⟨decide_eq_true hx3_in, hnt3 false false false⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ldMerge_valid_pair
      (by rw [List.getElem?_append_left hiPos_lt, hPos])
      (hoff _ 0) hcurT_ex hcPos.1
      (by rw [hax_mem _ (hnt3 true true false)]; simp [ldClauseFromQClause, ldLitFromQLit])
      (fun l hl hlv => by rcases hcPos.2 l hl with hn | rfl; exfalso; omega; rfl)
      (fun l hl hlv => by
        rcases hax_only true true false l hl with rfl | rfl | rfl
        · exfalso; dsimp at hlv; omega
        · exfalso; dsimp at hlv; omega
        · rfl)
      hcompat0
  · exact ldMerge_valid_pair
      (by rw [List.getElem?_append_left hiPos_lt, hPos])
      (hoff _ 3) hcurT_ex hcPos.1
      (by rw [hax_mem _ (hnt3 false false false)]; simp [ldClauseFromQClause, ldLitFromQLit])
      (fun l hl hlv => by rcases hcPos.2 l hl with hn | rfl; exfalso; omega; rfl)
      (fun l hl hlv => by
        rcases hax_only false false false l hl with rfl | rfl | rfl
        · exfalso; dsimp at hlv; omega
        · exfalso; dsimp at hlv; omega
        · rfl)
      hcompat3
  · exact ldMerge_valid_pair
      (hoff _ 1)
      (by rw [List.getElem?_append_left hiNeg_lt, hNeg])
      hcurT_ex
      (by rw [hax_mem _ (hnt3 true false true)]; simp [ldClauseFromQClause, ldLitFromQLit])
      hcNeg.1
      (fun l hl hlv => by
        rcases hax_only true false true l hl with rfl | rfl | rfl
        · exfalso; dsimp at hlv; omega
        · exfalso; dsimp at hlv; omega
        · rfl)
      (fun l hl hlv => by rcases hcNeg.2 l hl with hn | rfl; exfalso; omega; rfl)
      hcompat1
  · exact ldMerge_valid_pair
      (hoff _ 2)
      (by rw [List.getElem?_append_left hiNeg_lt, hNeg])
      hcurT_ex
      (by rw [hax_mem _ (hnt3 false true true)]; simp [ldClauseFromQClause, ldLitFromQLit])
      hcNeg.1
      (fun l hl hlv => by
        rcases hax_only false true true l hl with rfl | rfl | rfl
        · exfalso; dsimp at hlv; omega
        · exfalso; dsimp at hlv; omega
        · rfl)
      (fun l hl hlv => by rcases hcNeg.2 l hl with hn | rfl; exfalso; omega; rfl)
      hcompat2
  · exact ldMerge_valid_pair
      (hoff _ 4) (hoff _ 6) hcurX_ex hR0.2.1 hR2.2.1
      (fun l hl hlv => by
        rcases hR0.2.2 l hl with hn | h1 | h2
        · exfalso; omega
        · exfalso; rw [h1] at hlv; dsimp at hlv; omega
        · rw [h2])
      (fun l hl hlv => by
        rcases hR2.2.2 l hl with hn | h1 | h2
        · exfalso; omega
        · exfalso; rw [h1] at hlv; dsimp at hlv; omega
        · rw [h2])
      (hcompat_x (by simp) (by simp) (by simp) hR0.2.2 hR2.2.2)
  · exact ldMerge_valid_pair
      (hoff _ 7) (hoff _ 5) hcurX_ex hR3.2.1 hR1.2.1
      (fun l hl hlv => by
        rcases hR3.2.2 l hl with hn | h1 | h2
        · exfalso; omega
        · exfalso; rw [h1] at hlv; dsimp at hlv; omega
        · rw [h2])
      (fun l hl hlv => by
        rcases hR1.2.2 l hl with hn | h1 | h2
        · exfalso; omega
        · exfalso; rw [h1] at hlv; dsimp at hlv; omega
        · rw [h2])
      (hcompat_x (by simp) (by simp) (by simp) hR3.2.2 hR1.2.2)

private theorem qpLDChain_build {n : Nat} (hn : 1 ≤ n) :
    ∀ (d : Nat), d ≤ n - 1 →
      ∃ (steps : List LDStep) (iPos iNeg : Nat) (cPos cNeg : LDClause),
        ldStepsValid (qparityPCNF n) [] steps = true ∧
        steps.length ≤ 10 * d + 2 ∧
        getElem? (steps.map LDStep.clause) iPos = some cPos ∧
        getElem? (steps.map LDStep.clause) iNeg = some cNeg ∧
        qpLDClauseInv n (n - 1 - d) true cPos ∧
        qpLDClauseInv n (n - 1 - d) false cNeg := by
  intro d
  induction d with
  | zero =>
      intro _
      have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
      let axP : QClause := [⟨n, true⟩, ⟨n + 1 + (n - 1), true⟩]
      let axN : QClause := [⟨n, false⟩, ⟨n + 1 + (n - 1), false⟩]
      have haxP_in : axP ∈ (qparityPCNF n).matrix := by
        dsimp only [qparityPCNF, qparityMatrix]
        simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (by simp [neqGateClauses, axP])
      have haxN_in : axN ∈ (qparityPCNF n).matrix := by
        dsimp only [qparityPCNF, qparityMatrix]
        simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (by simp [neqGateClauses, axN])
      have hntP : isNonTaut axP = true :=
        isNonTaut_of_nodup_vars (by simp [axP, List.nodup_cons, show n ≠ n + 1 + (n - 1) from by omega])
      have hntN : isNonTaut axN = true :=
        isNonTaut_of_nodup_vars (by simp [axN, List.nodup_cons, show n ≠ n + 1 + (n - 1) from by omega])
      refine ⟨[.axiomClause axP, .axiomClause axN], 0, 1,
        normLDClause (ldClauseFromQClause axP), normLDClause (ldClauseFromQClause axN),
        ?_, by simp, rfl, rfl, ?_, ?_⟩
      · simp [ldStepsValid, LDStep.isValid, haxP_in, haxN_in, hntP, hntN]
      · refine ⟨(mem_normLDClause_of_nonTaut hntP _).mpr (by simp [axP, ldClauseFromQClause, ldLitFromQLit]),
          fun l hl => ?_⟩
        rw [mem_normLDClause_of_nonTaut hntP] at hl
        simp only [axP, ldClauseFromQClause, ldLitFromQLit, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      · refine ⟨(mem_normLDClause_of_nonTaut hntN _).mpr (by simp [axN, ldClauseFromQClause, ldLitFromQLit]),
          fun l hl => ?_⟩
        rw [mem_normLDClause_of_nonTaut hntN] at hl
        simp only [axN, ldClauseFromQClause, ldLitFromQLit, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp)
  | succ d ih =>
      intro hd_le
      obtain ⟨prevS, iPos, iNeg, cPos, cNeg, hprevV, hprevLen, hPos, hNeg, hcPos, hcNeg⟩ :=
        ih (by omega)
      have hk_eq : n - 1 - d = (n - 1 - (d + 1)) + 1 := by omega
      let k := n - 1 - (d + 1)
      have hk_lt : k + 1 < n := by omega
      have hstep := qpLDClauseInv_step (n := n) (k := k) hk_lt hPos hNeg
        (by rw [← hk_eq]; exact hcPos) (by rw [← hk_eq]; exact hcNeg)
      let prevT := n + 1 + k
      let curX := k + 1
      let curT := n + 1 + k + 1
      let x0 : QClause := [⟨prevT, true⟩, ⟨curX, true⟩, ⟨curT, false⟩]
      let x1 : QClause := [⟨prevT, true⟩, ⟨curX, false⟩, ⟨curT, true⟩]
      let x2 : QClause := [⟨prevT, false⟩, ⟨curX, true⟩, ⟨curT, true⟩]
      let x3 : QClause := [⟨prevT, false⟩, ⟨curX, false⟩, ⟨curT, false⟩]
      let M := (prevS.map LDStep.clause).length
      let ax0 := normLDClause (ldClauseFromQClause x0)
      let ax1 := normLDClause (ldClauseFromQClause x1)
      let ax2 := normLDClause (ldClauseFromQClause x2)
      let ax3 := normLDClause (ldClauseFromQClause x3)
      let cR0 := ldMergeClauses cPos ax0 curT
      let cR1 := ldMergeClauses cPos ax3 curT
      let cR2 := ldMergeClauses ax1 cNeg curT
      let cR3 := ldMergeClauses ax2 cNeg curT
      let cOutPos := ldMergeClauses cR0 cR2 curX
      let cOutNeg := ldMergeClauses cR3 cR1 curX
      let blk : List LDStep :=
        [ .axiomClause x0, .axiomClause x1, .axiomClause x2, .axiomClause x3,
          .ldResolve curT iPos (M + 0) cR0,
          .ldResolve curT iPos (M + 3) cR1,
          .ldResolve curT (M + 1) iNeg cR2,
          .ldResolve curT (M + 2) iNeg cR3,
          .ldResolve curX (M + 4) (M + 6) cOutPos,
          .ldResolve curX (M + 7) (M + 5) cOutNeg ]
      refine ⟨prevS ++ blk, M + 8, M + 9, cOutPos, cOutNeg, ?_, ?_, ?_, ?_, hstep.2.1, hstep.2.2⟩
      · rw [ldStepsValid_append, Bool.and_eq_true]
        exact ⟨hprevV, by simpa only [List.nil_append] using hstep.1⟩
      · simp only [List.length_append, blk, List.length_cons, List.length_nil]
        omega
      · rw [List.map_append, List.getElem?_append_right (Nat.le_add_right M 8), Nat.add_sub_cancel_left]
        rfl
      · rw [List.map_append, List.getElem?_append_right (Nat.le_add_right M 9), Nat.add_sub_cancel_left]
        rfl

/-- **Explicit `O(n)` `LD-Q-Res` Refutation of `QParity_n` (Beyersdorff–Chew–Janota 2015):**
For every `1 ≤ n`, `qparityPCNF n` admits a constructive `LDQResProof` of size `≤ 10 * n + 2`
(in contrast to the `2^{Ω(n^{1/6})}` lower bound in `Q-Res` and `QU-Res`). -/
theorem ldQRes_qparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2 := by
  obtain ⟨chainS, iPos, iNeg, cPos, cNeg, hchainV, hchainLen, hPos, hNeg, hcPos, hcNeg⟩ :=
    qpLDChain_build hn (n - 1) (Nat.le_refl _)
  have hsub0 : n - 1 - (n - 1) = 0 := Nat.sub_self _
  simp only [qpLDClauseInv, hsub0, Nat.add_zero, ↓reduceIte] at hcPos hcNeg
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  let eqP : QClause := [⟨0, true⟩, ⟨n + 1, false⟩]
  let eqN : QClause := [⟨0, false⟩, ⟨n + 1, true⟩]
  have heqP_in : eqP ∈ (qparityPCNF n).matrix := by
    dsimp only [qparityPCNF, qparityMatrix]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_left _ ?_
    dsimp only [xorChainClauses]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ (by simp [eqGateClauses, eqP])
  have heqN_in : eqN ∈ (qparityPCNF n).matrix := by
    dsimp only [qparityPCNF, qparityMatrix]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_left _ ?_
    dsimp only [xorChainClauses]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ (by simp [eqGateClauses, eqN])
  have hntP : isNonTaut eqP = true :=
    isNonTaut_of_nodup_vars (by simp [eqP, List.nodup_cons])
  have hntN : isNonTaut eqN = true :=
    isNonTaut_of_nodup_vars (by simp [eqN, List.nodup_cons])
  let axP := normLDClause (ldClauseFromQClause eqP)
  let axN := normLDClause (ldClauseFromQClause eqN)
  let M := (chainS.map LDStep.clause).length
  let c0Pos := ldMergeClauses cPos axP (n + 1)
  let c0Neg := ldMergeClauses axN cNeg (n + 1)
  let cUniv := ldMergeClauses c0Pos c0Neg 0
  have haxP_only : ∀ l ∈ axP, l = ⟨0, .pos⟩ ∨ l = ⟨n + 1, .neg⟩ := fun l hl => by
    rw [mem_normLDClause_of_nonTaut hntP] at hl
    simpa [eqP, ldClauseFromQClause, ldLitFromQLit] using hl
  have haxN_only : ∀ l ∈ axN, l = ⟨0, .neg⟩ ∨ l = ⟨n + 1, .pos⟩ := fun l hl => by
    rw [mem_normLDClause_of_nonTaut hntN] at hl
    simpa [eqN, ldClauseFromQClause, ldLitFromQLit] using hl
  have ht_ex : isExistVar (qparityPrefix n) (n + 1) = true := ld_qparity_exist_var (by omega) (by omega)
  have hx0_ex : isExistVar (qparityPrefix n) 0 = true := ld_qparity_exist_var (by omega) (by omega)
  have hun_n : isUnivVar (qparityPrefix n) n = true := ld_qparity_univ_n n
  have hwf_pos : ldExistWellFormed (qparityPrefix n) cPos = true :=
    ldExistWellFormed_of_only_exist (v := n + 1) (p := .pos) (by simp) fun l hl hex => by
      rcases hcPos.2 l hl with hn_eq | rfl
      · exfalso; rw [hn_eq] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hwf_neg : ldExistWellFormed (qparityPrefix n) cNeg = true :=
    ldExistWellFormed_of_only_exist (v := n + 1) (p := .neg) (by simp) fun l hl hex => by
      rcases hcNeg.2 l hl with hn_eq | rfl
      · exfalso; rw [hn_eq] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hwf_axP : ldExistWellFormed (qparityPrefix n) axP = true := by
    dsimp only [ldExistWellFormed]
    rw [List.all_eq_true]
    intro l hl
    rcases haxP_only l hl with rfl | rfl
    · simp only [hx0_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by simp, fun l' hl' => ?_⟩
      rcases haxP_only l' hl' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
    · simp only [ht_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by simp, fun l' hl' => ?_⟩
      rcases haxP_only l' hl' with rfl | rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inr rfl
  have hwf_axN : ldExistWellFormed (qparityPrefix n) axN = true := by
    dsimp only [ldExistWellFormed]
    rw [List.all_eq_true]
    intro l hl
    rcases haxN_only l hl with rfl | rfl
    · simp only [hx0_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by simp, fun l' hl' => ?_⟩
      rcases haxN_only l' hl' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
    · simp only [ht_ex, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨by simp, fun l' hl' => ?_⟩
      rcases haxN_only l' hl' with rfl | rfl
      · exact Or.inl (bne_iff_ne.mpr (by dsimp; omega))
      · exact Or.inr rfl
  have hcomp0P : ldResolveCompat (qparityPrefix n) (n + 1) cPos axP = true :=
    ldResolveCompat_of_agree_or_ge hwf_pos hwf_axP fun l hl l' hl' hveq hnep =>
      False.elim (by
        rcases haxP_only l' hl' with rfl | rfl
        · rcases hcPos.2 l hl with hn | rfl <;> (dsimp at hveq; omega)
        · exact hnep hveq)
  have hcomp0N : ldResolveCompat (qparityPrefix n) (n + 1) axN cNeg = true :=
    ldResolveCompat_of_agree_or_ge hwf_axN hwf_neg fun l hl l' hl' hveq hnep =>
      False.elim (by
        rcases haxN_only l hl with rfl | rfl
        · rcases hcNeg.2 l' hl' with hn | rfl <;> (dsimp at hveq; omega)
        · exact hnep rfl)
  have hc0P_spec : ⟨0, .pos⟩ ∈ c0Pos ∧ ∀ l ∈ c0Pos, l.var = n ∨ l = ⟨0, .pos⟩ := by
    have hagg : ∀ l ∈ cPos ++ axP, l.var = 0 → l.pol = .pos := fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases hcPos.2 l h1 with hn_eq | rfl
        · exfalso; rw [hn_eq] at hlv; omega
        · exfalso; dsimp at hlv; omega
      · rcases haxP_only l h2 with rfl | rfl
        · rfl
        · exfalso; dsimp at hlv; omega
    have hld := ldMerge_only_of_agree (cL := cPos) (cR := axP) (piv := n + 1) (v := 0) (p := .pos)
      (by simp) hagg
    refine ⟨hld.2 (by omega) (Or.inr ((mem_normLDClause_of_nonTaut hntP _).mpr
      (by simp [eqP, ldClauseFromQClause, ldLitFromQLit]))), fun l hl => ?_⟩
    obtain ⟨hne, hor⟩ := mem_ldMerge_var_in hl
    rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
    · rcases hcPos.2 a ha with hn_eq | rfl
      · exact Or.inl (hav.symm.trans hn_eq)
      · exact False.elim (hne (by simpa using hav.symm))
    · rcases haxP_only a ha with rfl | rfl
      · rcases l with ⟨lv, lp⟩; dsimp at hav; subst hav
        exact Or.inr (congrArg (LDLit.mk 0) (hld.1 ⟨0, lp⟩ hl rfl))
      · exact False.elim (hne (by simpa using hav.symm))
  have hc0N_spec : ⟨0, .neg⟩ ∈ c0Neg ∧ ∀ l ∈ c0Neg, l.var = n ∨ l = ⟨0, .neg⟩ := by
    have hagg : ∀ l ∈ axN ++ cNeg, l.var = 0 → l.pol = .neg := fun l hl hlv => by
      rcases List.mem_append.mp hl with h1 | h2
      · rcases haxN_only l h1 with rfl | rfl
        · rfl
        · exfalso; dsimp at hlv; omega
      · rcases hcNeg.2 l h2 with hn_eq | rfl
        · exfalso; rw [hn_eq] at hlv; omega
        · exfalso; dsimp at hlv; omega
    have hld := ldMerge_only_of_agree (cL := axN) (cR := cNeg) (piv := n + 1) (v := 0) (p := .neg)
      (by simp) hagg
    refine ⟨hld.2 (by omega) (Or.inl ((mem_normLDClause_of_nonTaut hntN _).mpr
      (by simp [eqN, ldClauseFromQClause, ldLitFromQLit]))), fun l hl => ?_⟩
    obtain ⟨hne, hor⟩ := mem_ldMerge_var_in hl
    rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
    · rcases haxN_only a ha with rfl | rfl
      · rcases l with ⟨lv, lp⟩; dsimp at hav; subst hav
        exact Or.inr (congrArg (LDLit.mk 0) (hld.1 ⟨0, lp⟩ hl rfl))
      · exact False.elim (hne (by simpa using hav.symm))
    · rcases hcNeg.2 a ha with hn_eq | rfl
      · exact Or.inl (hav.symm.trans hn_eq)
      · exact False.elim (hne (by simpa using hav.symm))
  have hwf0P : ldExistWellFormed (qparityPrefix n) c0Pos = true :=
    ldExistWellFormed_of_only_exist (v := 0) (p := .pos) (by simp) fun l hl hex => by
      rcases hc0P_spec.2 l hl with hn_eq | rfl
      · exfalso; rw [hn_eq] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hwf0N : ldExistWellFormed (qparityPrefix n) c0Neg = true :=
    ldExistWellFormed_of_only_exist (v := 0) (p := .neg) (by simp) fun l hl hex => by
      rcases hc0N_spec.2 l hl with hn_eq | rfl
      · exfalso; rw [hn_eq] at hex; simp [isExistVar, (qparity_quantOf_univ_n n).1] at hex
      · exact ⟨rfl, rfl⟩
  have hcomp_fin : ldResolveCompat (qparityPrefix n) 0 c0Pos c0Neg = true :=
    ldResolveCompat_of_agree_or_ge hwf0P hwf0N fun l hl _ _ _ hnep => by
      rcases hc0P_spec.2 l hl with hn_eq | rfl
      · refine Or.inr ⟨by simp [isExistVar, hn_eq, (qparity_quantOf_univ_n n).1], ?_⟩
        rw [hn_eq, (qparity_quantOf_univ_n n).2, (qparity_quantOf_var (n := n) (v := 0) (by omega)).2]
        omega
      · exact False.elim (hnep rfl)
  have hcUniv_only_n : ∀ l ∈ cUniv, l.var = n := fun l hl => by
    obtain ⟨hne, hor⟩ := mem_ldMerge_var_in hl
    rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
    · rcases hc0P_spec.2 a ha with hn_eq | rfl
      · exact hav.symm.trans hn_eq
      · exact False.elim (hne (by simpa using hav.symm))
    · rcases hc0N_spec.2 a ha with hn_eq | rfl
      · exact hav.symm.trans hn_eq
      · exact False.elim (hne (by simpa using hav.symm))
  have hcUniv_filt : cUniv.filter (fun l => l.var != n) = [] := by
    cases hf : cUniv.filter (fun l => l.var != n) with
    | nil => rfl
    | cons l ls =>
        exfalso
        have hin : l ∈ cUniv.filter (fun l => l.var != n) := by rw [hf]; exact List.mem_cons_self
        obtain ⟨hl_u, hl_ne⟩ := List.mem_filter.mp hin
        exact (bne_iff_ne.mp hl_ne) (hcUniv_only_n l hl_u)
  let endS : List LDStep :=
    [ .axiomClause eqP, .axiomClause eqN,
      .ldResolve (n + 1) iPos (M + 0) c0Pos,
      .ldResolve (n + 1) (M + 1) iNeg c0Neg,
      .ldResolve 0 (M + 2) (M + 3) cUniv,
      .univRed n (M + 4) [] ]
  have hiPos_lt : iPos < M := (List.getElem?_eq_some_iff.mp hPos).1
  have hiNeg_lt : iNeg < M := (List.getElem?_eq_some_iff.mp hNeg).1
  have hoff : ∀ (tl : List LDClause) (j : Nat),
      getElem? (chainS.map LDStep.clause ++ tl) (M + j) = tl[j]? := fun tl j => by
    have h := List.getElem?_append_right (l₁ := chainS.map LDStep.clause) (l₂ := tl) (Nat.le_add_right M j)
    simpa [M, Nat.add_sub_cancel_left] using h
  have hendV : ldStepsValid (qparityPCNF n) (chainS.map LDStep.clause) endS = true := by
    dsimp only [endS, ldStepsValid, LDStep.clause]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨by simp [LDStep.isValid, heqP_in, hntP], by simp [LDStep.isValid, heqN_in, hntN],
      ?_, ?_, ?_, ?_, trivial⟩
    · exact ldMerge_valid_pair
        (by rw [List.getElem?_append_left hiPos_lt, hPos]) (hoff _ 0) ht_ex hcPos.1
        ((mem_normLDClause_of_nonTaut hntP _).mpr (by simp [eqP, ldClauseFromQClause, ldLitFromQLit]))
        (fun l hl hlv => by rcases hcPos.2 l hl with hn_eq | rfl; exfalso; omega; rfl)
        (fun l hl hlv => by
          rcases haxP_only l hl with rfl | rfl
          · exfalso; dsimp at hlv; omega
          · rfl)
        hcomp0P
    · exact ldMerge_valid_pair
        (hoff _ 1) (by rw [List.getElem?_append_left hiNeg_lt, hNeg]) ht_ex
        ((mem_normLDClause_of_nonTaut hntN _).mpr (by simp [eqN, ldClauseFromQClause, ldLitFromQLit]))
        hcNeg.1
        (fun l hl hlv => by
          rcases haxN_only l hl with rfl | rfl
          · exfalso; dsimp at hlv; omega
          · rfl)
        (fun l hl hlv => by rcases hcNeg.2 l hl with hn_eq | rfl; exfalso; omega; rfl)
        hcomp0N
    · exact ldMerge_valid_pair
        (hoff _ 2) (hoff _ 3) hx0_ex hc0P_spec.1 hc0N_spec.1
        (fun l hl hlv => by
          rcases hc0P_spec.2 l hl with hn_eq | rfl
          · exfalso; omega
          · rfl)
        (fun l hl hlv => by
          rcases hc0N_spec.2 l hl with hn_eq | rfl
          · exfalso; omega
          · rfl)
        hcomp_fin
    · exact ldUnivRed_valid (hoff _ 4) hun_n
        (fun l hl => Or.inl (by
          dsimp only [qparityPCNF]
          rw [hcUniv_only_n l hl, isExistVar, (qparity_quantOf_univ_n n).1]; rfl))
        hcUniv_filt.symm
  let fullS := chainS ++ endS
  have hne : fullS ≠ [] := by simp [fullS, endS]
  have hlast : (fullS.getLast hne).clause = [] := by
    simp only [fullS, endS]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  refine ⟨⟨fullS, hne, ?_, hlast⟩, ?_⟩
  · rw [ldStepsValid_append, Bool.and_eq_true]
    exact ⟨hchainV, hendV⟩
  · dsimp only [LDQResProof.size, fullS, endS]
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

/-! ## Section 3: `LQParity_n`, Polynomial `∀Exp+Res` & `IR-calc` Refutations, and `LD-Q-Res` Lower Bound -/

/-- Matrix of `LQParity_n` (Beyersdorff–Chew–Janota 2015): guards every `xorChainClauses`
clause of `QParity_n` with both polarities of the universal bit `z = n`, preventing
soundness-preserving long-distance merging over `z^*`. -/
def lqparityMatrix (n : Nat) : List QClause :=
  if n == 0 then [[⟨0, true⟩], [⟨0, false⟩]]
  else (xorChainClauses (n + 1) n).flatMap (fun c => [⟨n, true⟩ :: c, ⟨n, false⟩ :: c]) ++
    neqGateClauses n (n + 1 + (n - 1))

/-- Closed `PCNF` for `LQParity_n` (`∃ x_0..x_{n-1} ∀ z ∃ t_0..t_{n-1}` over `lqparityMatrix n`). -/
def lqparityPCNF (n : Nat) : PCNF where
  qprefix := qparityPrefix n
  matrix := lqparityMatrix n
  wf_prefix := (qparityPCNF n).wf_prefix
  wf_matrix := by
    intro c hc l hl
    cases n with
    | zero =>
        simp only [lqparityMatrix, beq_self_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          (have hl0 : l.var = 0 := by simp at hl; rcases hl with rfl; rfl
           change l.var ∈ prefixVars (qparityPrefix 0)
           rw [qparityPrefix_vars_eq 0, hl0]
           exact List.mem_range.mpr (by omega))
    | succ m =>
        let N := m + 1
        have hn_mem : N ∈ prefixVars (qparityPrefix N) := by
          rw [qparityPrefix_vars_eq N, List.mem_range]; omega
        dsimp only [lqparityMatrix] at hc
        rcases List.mem_append.mp hc with hflat | hneq
        · obtain ⟨c₀, hc₀, hpair⟩ := List.mem_flatMap.mp hflat
          have hc₀_mat : c₀ ∈ (qparityPCNF N).matrix := by
            simp only [qparityPCNF, qparityMatrix, N, show (m + 1 == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact List.mem_append_left _ hc₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
          rcases hpair with rfl | rfl <;>
            (rcases List.mem_cons.mp hl with rfl | hl₀
             · exact hn_mem
             · exact (qparityPCNF N).wf_matrix c₀ hc₀_mat l hl₀)
        · have hneq_mat : c ∈ (qparityPCNF N).matrix := by
            simp only [qparityPCNF, qparityMatrix, N, show (m + 1 == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact List.mem_append_right _ hneq
          exact (qparityPCNF N).wf_matrix c hneq_mat l hl

/-- Semantic equivalence of `lqparityMatrix n` and `qparityMatrix n` under every assignment. -/
theorem evalMatrix_lqparity_eq_qparity (n : Nat) (α : QAssign) :
    evalMatrix (lqparityMatrix n) α = evalMatrix (qparityMatrix n) α := by
  cases n with
  | zero => rfl
  | succ m =>
      let N := m + 1
      simp only [lqparityMatrix, qparityMatrix, show (m + 1 == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [evalMatrix_append, evalMatrix_append]
      congr 1
      have hflat : ∀ cls : List QClause,
          evalMatrix (cls.flatMap fun c => [⟨N, true⟩ :: c, ⟨N, false⟩ :: c]) α =
            evalMatrix cls α := by
        intro cls
        cases hrhs : evalMatrix cls α
        · rw [Bool.eq_false_iff]; intro htr
          rw [evalMatrix_eq_false_iff] at hrhs
          obtain ⟨c, hc, hcf⟩ := hrhs
          rw [evalMatrix_eq_true_iff] at htr
          have hpick := htr (⟨N, !(α N)⟩ :: c)
            (List.mem_flatMap.mpr ⟨c, hc, by cases α N <;> simp⟩)
          dsimp only [QClause.eval, QLit.eval] at hcf
          simp only [QClause.eval, List.any_cons, QLit.eval] at hpick
          have hf1 : (α N == !(α N)) = false := by cases α N <;> rfl
          rw [hf1, Bool.false_or, hcf] at hpick
          cases hpick
        · rw [evalMatrix_eq_true_iff] at hrhs ⊢
          intro d hd
          obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hd
          have hct := hrhs c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;>
            · simp only [QClause.eval, List.any_cons, Bool.or_eq_true]
              exact Or.inr hct
      exact hflat (xorChainClauses (N + 1) N)

/-- `LQParity_n` is false for every `n : Nat`. -/
theorem lqparity_false (n : Nat) : evalPCNF (lqparityPCNF n) = false := by
  cases hev : evalPCNF (lqparityPCNF n) with
  | false => rfl
  | true =>
      obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy (lqparityPCNF n)).mp hev
      let E' : ExistStrategy (qparityPCNF n) :=
        { resp := E.resp, respects_prefix := E.respects_prefix }
      have hE' : E'.satisfies := fun α => by
        change evalMatrix (qparityPCNF n).matrix (E.playAssign α) = true
        dsimp only [qparityPCNF]
        rw [← evalMatrix_lqparity_eq_qparity n]
        exact hE α
      have hq := (evalPCNF_eq_true_iff_exists_existStrategy (qparityPCNF n)).mpr ⟨E', hE'⟩
      rw [qparity_false n] at hq
      cases hq

/-- **Unique Winning Universal Strategy for `LQParity_n`:**
Every falsifying universal strategy for `lqparityPCNF n` (`1 ≤ n`) computes exact parity
on `n`-bit existential inputs `x ∈ wordsOfLen n`. -/
theorem lqparity_unique_winning_strategy {n : Nat} (hn : 1 ≤ n)
    (S : UnivStrategy (lqparityPCNF n)) (hfals : S.falsifies) :
    ∀ x ∈ wordsOfLen n, S.resp n (wordToQAssign x) = parityWord x := by
  let S' : UnivStrategy (qparityPCNF n) :=
    { resp := S.resp, respects_prefix := S.respects_prefix }
  have hfals' : S'.falsifies := fun e => by
    change evalMatrix (qparityPCNF n).matrix (S.playAssign e) = false
    dsimp only [qparityPCNF]
    rw [← evalMatrix_lqparity_eq_qparity n]
    exact hfals e
  exact qparity_unique_winning_strategy hn S' hfals'

/-- **Polynomial `∀Exp+Res` Refutation of `LQParity_n`:**
Every `1 ≤ n` admits a `ForallExpResProof (lqparityPCNF n)` of size `≤ 18 * n + 4`. -/
theorem forallExpRes_lqparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : ForallExpResProof (lqparityPCNF n), π.size ≤ 18 * n + 4 := by
  obtain ⟨π₀, hsz⟩ := forallExpRes_qparity_poly_refutation hn
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  let mapInst : QClause × List (Nat × Bool) → QClause × List (Nat × Bool) := fun p =>
    if decide (p.1 ∈ xorChainClauses (n + 1) n) then
      (⟨n, !(lookupUAssign p.2 n)⟩ :: p.1, p.2)
    else p
  let inst' := (π₀.instantiations.filter fun p =>
    decide (p.1 ∈ (qparityPCNF n).matrix)).map mapInst
  have huf_head : ∀ (c : QClause) (uMap : List (Nat × Bool)),
      univLitsFalsified (qparityPrefix n) (⟨n, !(lookupUAssign uMap n)⟩ :: c) uMap =
        univLitsFalsified (qparityPrefix n) c uMap := by
    intro c uMap
    dsimp only [univLitsFalsified, List.all_cons]
    have hqn := (qparity_quantOf_univ_n n).1
    simp [hqn]
  have hexp_head : ∀ (c : QClause) (uMap : List (Nat × Bool)),
      expandExistLits (qparityPrefix n) π₀.annVars (⟨n, !(lookupUAssign uMap n)⟩ :: c) uMap =
        expandExistLits (qparityPrefix n) π₀.annVars c uMap := by
    intro c uMap
    dsimp only [expandExistLits]
    have hqn := (qparity_quantOf_univ_n n).1
    simp [hqn]
  have hcnf_eq : expandedCNF (lqparityPCNF n) π₀.annVars inst' =
      expandedCNF (qparityPCNF n) π₀.annVars π₀.instantiations := by
    dsimp only [expandedCNF, inst']
    rw [List.filterMap_map]
    induction π₀.instantiations with
    | nil => rfl
    | cons p ps ih =>
        rcases p with ⟨c, uMap⟩
        by_cases hmat : c ∈ (qparityPCNF n).matrix
        · have hax_eq : expandAxiom (lqparityPCNF n) π₀.annVars (mapInst (c, uMap)) =
              expandAxiom (qparityPCNF n) π₀.annVars (c, uMap) := by
            by_cases hxor : c ∈ xorChainClauses (n + 1) n
            · simp only [mapInst, decide_eq_true hxor, ↓reduceIte]
              have hc'_mat : (⟨n, !(lookupUAssign uMap n)⟩ :: c) ∈ (lqparityPCNF n).matrix := by
                dsimp only [lqparityPCNF, lqparityMatrix]
                simp only [hn0, Bool.false_eq_true, ↓reduceIte]
                exact List.mem_append_left _ (List.mem_flatMap.mpr
                  ⟨c, hxor, by cases lookupUAssign uMap n <;> simp⟩)
              dsimp only [expandAxiom]
              rw [decide_eq_true hc'_mat, decide_eq_true hmat]
              have huf_l := huf_head c uMap
              have hexp_l := hexp_head c uMap
              change (if (true && univLitsFalsified (qparityPrefix n)
                    (⟨n, !(lookupUAssign uMap n)⟩ :: c) uMap) = true then
                  expandExistLits (qparityPrefix n) π₀.annVars (⟨n, !(lookupUAssign uMap n)⟩ :: c) uMap
                else none) =
                if (true && univLitsFalsified (qparityPrefix n) c uMap) = true then
                  expandExistLits (qparityPrefix n) π₀.annVars c uMap
                else none
              rw [huf_l, hexp_l]
            · simp only [mapInst, decide_eq_false hxor, Bool.false_eq_true, ↓reduceIte]
              have hneq : c ∈ neqGateClauses n (n + 1 + (n - 1)) := by
                dsimp only [qparityPCNF, qparityMatrix] at hmat
                simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hmat
                exact (List.mem_append.mp hmat).resolve_left hxor
              have hc'_mat : c ∈ (lqparityPCNF n).matrix := by
                dsimp only [lqparityPCNF, lqparityMatrix]
                simp only [hn0, Bool.false_eq_true, ↓reduceIte]
                exact List.mem_append_right _ hneq
              dsimp only [expandAxiom]
              rw [decide_eq_true hc'_mat, decide_eq_true hmat]
              rfl
          simp only [List.filter_cons, decide_eq_true hmat, ↓reduceIte, List.filterMap_cons,
            Function.comp_def] at ih ⊢
          rw [hax_eq]
          cases expandAxiom (qparityPCNF n) π₀.annVars (c, uMap) <;> simp [ih]
        · simp only [List.filter_cons, decide_eq_false hmat, Bool.false_eq_true, ↓reduceIte,
            List.filterMap_cons, Function.comp_def]
          have hnone : expandAxiom (qparityPCNF n) π₀.annVars (c, uMap) = none := by
            dsimp only [expandAxiom]
            simp [decide_eq_false hmat]
          rw [hnone]
          exact ih
  let dag' := hcnf_eq.symm ▸ π₀.dagProof
  refine ⟨{ annVars := π₀.annVars, instantiations := inst', dagProof := dag' }, ?_⟩
  have hcast_sz : ∀ {m : Nat} {c₁ c₂ : PigeonholeTreeResolution.CNF m} (h : c₁ = c₂)
      (d : DAGResolutionWidthSize.DAGResProof c₁), (h ▸ d).size = d.size := by
    rintro m c₁ _ rfl d; rfl
  rw [ForallExpResProof.size]
  dsimp only [dag']
  rw [hcast_sz hcnf_eq.symm π₀.dagProof]
  exact hsz

/-- **Polynomial `IR-calc` Refutation of `LQParity_n`:**
By `∀Exp+Res ≤_p IR-calc`, every `1 ≤ n` admits an `IRCalcProof (lqparityPCNF n)`
of size `≤ 36 * n + 9`. -/
theorem irCalc_lqparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : IRCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9 := by
  obtain ⟨π₀, hsz⟩ := forallExpRes_lqparity_poly_refutation hn
  obtain ⟨π', hsim⟩ := irCalc_p_simulates_forallExpRes π₀
  exact ⟨π', by omega⟩

private def lqpHasT (n : Nat) (c : LDClause) : Prop :=
  ∃ l ∈ c, n + 1 ≤ l.var

private def lqpHasZStarAndT (n : Nat) (c : LDClause) : Prop :=
  ⟨n, .star⟩ ∈ c ∧ lqpHasT n c

private noncomputable instance decidable_lqpHasT (n : Nat) (c : LDClause) :
    Decidable (lqpHasT n c) :=
  Classical.propDecidable _

private noncomputable instance decidable_lqpHasZStarAndT (n : Nat) (c : LDClause) :
    Decidable (lqpHasZStarAndT n c) :=
  Classical.propDecidable _

private def ldToQClean (c : LDClause) : QClause :=
  c.filterMap fun l =>
    match l.pol with
    | .pos => some ⟨l.var, true⟩
    | .neg => some ⟨l.var, false⟩
    | .star => none

private theorem mem_ldToQClean {c : LDClause} (_hnd : (c.map LDLit.var).Nodup) {ql : QLit} :
    ql ∈ ldToQClean c ↔ ⟨ql.var, if ql.sign then .pos else .neg⟩ ∈ c := by
  constructor
  · intro hmem
    obtain ⟨l, hl, hmap⟩ := List.mem_filterMap.mp hmem
    rcases l with ⟨lv, lp⟩
    cases lp <;> dsimp only at hmap <;> cases hmap
    · exact hl
    · exact hl
  · intro hmem
    refine List.mem_filterMap.mpr ⟨⟨ql.var, if ql.sign then .pos else .neg⟩, hmem, ?_⟩
    rcases ql with ⟨qv, qs⟩; cases qs <;> rfl

private theorem ldToQClean_nodup {c : LDClause} (hnd : (c.map LDLit.var).Nodup) :
    ((ldToQClean c).map QLit.var).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
      obtain ⟨hnin, hnd_ls⟩ := List.nodup_cons.mp hnd
      rcases l with ⟨lv, lp⟩
      have hsub : ∀ x ∈ ldToQClean ls, x.var ∈ ls.map LDLit.var := fun x hx => by
        obtain ⟨y, hy, hmap⟩ := List.mem_filterMap.mp hx
        rcases y with ⟨yv, yp⟩
        cases yp <;> simp only at hmap <;> cases hmap <;> exact List.mem_map.mpr ⟨_, hy, rfl⟩
      cases lp
      · simp only [ldToQClean, List.filterMap_cons, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd_ls⟩
        obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hm
        exact hnin (hxv ▸ hsub x hx)
      · simp only [ldToQClean, List.filterMap_cons, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd_ls⟩
        obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hm
        exact hnin (hxv ▸ hsub x hx)
      · simp only [ldToQClean, List.filterMap_cons]; exact ih hnd_ls

private theorem lqp_isUniv_eq_n {n u : Nat} (hu : isUnivVar (qparityPrefix n) u = true) :
    u = n := by
  by_cases hle : u ≤ 2 * n
  · rw [isUnivVar, (qparity_quantOf_var hle).1] at hu
    by_cases heq : u = n
    · exact heq
    · simp [beq_false_of_ne heq] at hu
  · have hnin : u ∉ prefixVars (qparityPrefix n) := by
      rw [qparityPrefix_vars_eq n, List.mem_range]; omega
    rw [isUnivVar, quantOf_eq_none_iff_not_mem.mpr hnin] at hu
    cases hu

private theorem lqp_isExist_le {n v : Nat} (hv : isExistVar (qparityPrefix n) v = true) :
    v ≤ 2 * n ∧ v ≠ n := by
  by_cases hle : v ≤ 2 * n
  · refine ⟨hle, fun heq => by
      rw [heq, isExistVar, (qparity_quantOf_univ_n n).1] at hv; cases hv⟩
  · have hnin : v ∉ prefixVars (qparityPrefix n) := by
      rw [qparityPrefix_vars_eq n, List.mem_range]; omega
    rw [isExistVar, quantOf_eq_none_iff_not_mem.mpr hnin] at hv
    cases hv

private theorem lqp_axiom_has_n {n : Nat} (hn : 1 ≤ n) {c : QClause}
    (hc : c ∈ (lqparityPCNF n).matrix) :
    (∃ b : Bool, ⟨n, b⟩ ∈ c) ∧ ∀ l ∈ c, l.var ≤ 2 * n := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  refine ⟨?_, fun l hl => ?_⟩
  · dsimp only [lqparityPCNF, lqparityMatrix] at hc
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hc
    rcases List.mem_append.mp hc with hflat | hneq
    · obtain ⟨_, _, hpair⟩ := List.mem_flatMap.mp hflat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact ⟨true, List.mem_cons_self⟩
      · exact ⟨false, List.mem_cons_self⟩
    · simp only [neqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hneq
      rcases hneq with rfl | rfl
      · exact ⟨true, List.mem_cons_self⟩
      · exact ⟨false, List.mem_cons_self⟩
  · have hm := (lqparityPCNF n).wf_matrix c hc l hl
    change l.var ∈ prefixVars (qparityPrefix n) at hm
    rw [qparityPrefix_vars_eq n, List.mem_range] at hm
    omega

private theorem lqp_ldSteps_invs {n : Nat} (hn : 1 ≤ n) {steps : List LDStep}
    (hv : ldStepsValid (lqparityPCNF n) [] steps = true) :
    ∀ k (hk : k < steps.length),
      let c := (steps[k]'hk).clause
      (c.map LDLit.var).Nodup ∧ (∀ l ∈ c, l.var ≤ 2 * n) ∧
      (lqpHasT n c → ∃ p : LDPol, ⟨n, p⟩ ∈ c) := by
  suffices hgen : ∀ (ss : List LDStep) (prev : List LDClause),
      (∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ (∀ l ∈ c, l.var ≤ 2 * n) ∧
        (lqpHasT n c → ∃ p : LDPol, ⟨n, p⟩ ∈ c)) →
      ldStepsValid (lqparityPCNF n) prev ss = true →
      ∀ c ∈ prev ++ ss.map LDStep.clause,
        (c.map LDLit.var).Nodup ∧ (∀ l ∈ c, l.var ≤ 2 * n) ∧
        (lqpHasT n c → ∃ p : LDPol, ⟨n, p⟩ ∈ c) by
    intro k hk
    exact hgen steps [] (fun _ h => by cases h) hv _
      (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hk)))
  intro ss
  induction ss with
  | nil => intro prev hp _; simpa using hp
  | cons s ss ih =>
      intro prev hp hv
      simp only [ldStepsValid, Bool.and_eq_true] at hv
      have hs_inv : (s.clause.map LDLit.var).Nodup ∧ (∀ l ∈ s.clause, l.var ≤ 2 * n) ∧
          (lqpHasT n s.clause → ∃ p : LDPol, ⟨n, p⟩ ∈ s.clause) := by
        have hsv := hv.1
        cases s with
        | axiomClause raw =>
            dsimp only [LDStep.isValid, LDStep.clause] at hsv ⊢
            obtain ⟨hmat, hnt⟩ := Bool.and_eq_true_iff.mp hsv
            obtain ⟨⟨b, hnb⟩, hle⟩ := lqp_axiom_has_n hn (of_decide_eq_true hmat)
            refine ⟨(normLDClause_spec _).1, fun l hl => ?_, fun _ => ?_⟩
            · obtain ⟨⟨a, ha, hav⟩, _, _⟩ := (normLDClause_spec _).2.2 l hl
              obtain ⟨ql, hql, haq⟩ := List.mem_map.mp ha
              rw [← hav, ← haq]
              exact hle ql hql
            · exact ⟨if b then .pos else .neg,
                (mem_normLDClause_of_nonTaut hnt _).mpr
                  (List.mem_map.mpr ⟨⟨n, b⟩, hnb, rfl⟩)⟩
        | univRed u idx c =>
            dsimp only [LDStep.isValid, LDStep.clause] at hsv ⊢
            rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hsv
            · cases hsv
            · obtain ⟨h1, hfc⟩ := Bool.and_eq_true_iff.mp hsv
              obtain ⟨hu_u, hlev⟩ := Bool.and_eq_true_iff.mp h1
              have hu_eq := lqp_isUniv_eq_n hu_u
              subst u
              obtain ⟨hnd₀, hle₀, _⟩ := hp c₀ (List.mem_of_getElem? hget)
              have hceq := of_decide_eq_true hfc
              subst hceq
              refine ⟨(hnd₀.sublist (List.Sublist.map _ (List.filter_sublist))),
                fun l hl => hle₀ l (List.mem_of_mem_filter hl), fun ⟨l, hl, hlt⟩ => ?_⟩
              have hl0 := List.mem_of_mem_filter hl
              have hle_l := hle₀ l hl0
              have hne_l : l.var ≠ n := by omega
              have hex_l : isExistVar (qparityPrefix n) l.var = true := by
                rw [isExistVar, (qparity_quantOf_var hle_l).1, beq_false_of_ne hne_l]
                rfl
              have hcl := List.all_eq_true.mp hlev l hl0
              dsimp only [lqparityPCNF] at hcl
              simp only [hex_l, Bool.not_true, Bool.false_or] at hcl
              have hcl' : levelOf (qparityPrefix n) l.var < levelOf (qparityPrefix n) n :=
                of_decide_eq_true hcl
              rw [(qparity_quantOf_var hle_l).2, (qparity_quantOf_univ_n n).2] at hcl'
              omega
        | ldResolve piv iL iR c =>
            dsimp only [LDStep.isValid, LDStep.clause] at hsv ⊢
            rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hsv
            · cases hsv
            · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hsv
              · cases hsv
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
                obtain ⟨⟨⟨⟨⟨⟨hpiv, _⟩, _⟩, _⟩, _⟩, _⟩, rfl⟩ := hsv
                have ⟨_, hpiv_ne⟩ := lqp_isExist_le hpiv
                obtain ⟨_, hleL, hnL⟩ := hp cL (List.mem_of_getElem? hL)
                obtain ⟨_, hleR, hnR⟩ := hp cR (List.mem_of_getElem? hR)
                refine ⟨(normLDClause_spec _).1, fun l hl => ?_, fun ⟨l, hl, hlt⟩ => ?_⟩
                · obtain ⟨_, hor⟩ := mem_ldMerge_var_in hl
                  rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
                  · rw [← hav]; exact hleL a ha
                  · rw [← hav]; exact hleR a ha
                · obtain ⟨_, hor⟩ := mem_ldMerge_var_in hl
                  have hexN : ∃ p : LDPol, ⟨n, p⟩ ∈ cL ∨ ⟨n, p⟩ ∈ cR := by
                    rcases hor with ⟨a, ha, hav⟩ | ⟨a, ha, hav⟩
                    · obtain ⟨p, hp⟩ := hnL ⟨a, ha, hav ▸ hlt⟩; exact ⟨p, Or.inl hp⟩
                    · obtain ⟨p, hp⟩ := hnR ⟨a, ha, hav ▸ hlt⟩; exact ⟨p, Or.inr hp⟩
                  obtain ⟨p, hp⟩ := hexN
                  have hmc : ⟨n, p⟩ ∈ cL.filter (fun l => l.var != piv) ++
                      cR.filter (fun l => l.var != piv) := by
                    rcases hp with h1 | h2
                    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h1, bne_iff_ne.mpr hpiv_ne.symm⟩)
                    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hpiv_ne.symm⟩)
                  obtain ⟨y, hy_in, hyv, _⟩ := (normLDClause_spec _).2.1 ⟨n, p⟩ hmc
                  rcases y with ⟨yv, yp⟩; dsimp at hyv; subst hyv
                  exact ⟨yp, hy_in⟩
      have hprev' : ∀ c ∈ prev ++ [s.clause], (c.map LDLit.var).Nodup ∧
          (∀ l ∈ c, l.var ≤ 2 * n) ∧ (lqpHasT n c → ∃ p : LDPol, ⟨n, p⟩ ∈ c) := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hp c h1
        · obtain rfl := List.mem_singleton.mp h2; exact hs_inv
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using
        ih (prev ++ [s.clause]) hprev' hv.2

/-- Translates any `LD-Q-Res` refutation of `lqparityPCNF n` (`1 ≤ n`) into a `Q-Res`
refutation of size `≤ 3 * π.size`. -/
theorem ldQRes_lqparity_to_qRes {n : Nat} (hn : 1 ≤ n) (π : LDQResProof (lqparityPCNF n)) :
    ∃ πQ : QResProof (lqparityPCNF n), πQ.size ≤ 3 * π.size := by
  have hinvs := lqp_ldSteps_invs hn π.valid
  have hnodup_step : ∀ {c : LDClause} (hnd : (c.map LDLit.var).Nodup) {v : Nat} {p q : LDPol},
      ⟨v, p⟩ ∈ c → ⟨v, q⟩ ∈ c → p = q := by
    intro c hnd v p q hp hq
    have hinj := eq_of_mem_ld_nodup hnd hp hq rfl
    exact congrArg LDLit.pol hinj
  -- Translate valid prefix `π.steps` to a `QResProof (lqparityPCNF n)` of size `≤ 3 * π.size`.
  have htrans : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      ∃ (qSteps : List QBFResStep) (idxMap : List (Option Nat)),
        qbfStepsValid false (lqparityPCNF n) [] qSteps = true ∧
        qSteps.length ≤ 3 * k ∧
        idxMap.length = k ∧
        ∀ (j : Nat) (hj : j < k),
          let c := (π.steps[j]'(Nat.lt_of_lt_of_le hj hk)).clause
          if lqpHasZStarAndT n c then idxMap[j]? = some none
          else ∃ m < qSteps.length, idxMap[j]? = some (some m) ∧
            let q := (qSteps[m]?).map QBFResStep.clause |>.getD []
            isNonTaut q = true ∧ (∀ ql : QLit, ql ∈ q ↔ ql ∈ ldToQClean c) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[], [], rfl, Nat.zero_le 0, rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k' ih =>
        intro hk
        obtain ⟨qSteps, idxMap, hqv, hqlen, hmlen, him⟩ := ih (Nat.le_of_succ_le hk)
        have hkl : k' < π.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
        let s := π.steps[k']'hkl
        let c := s.clause
        have hv_take := π.valid
        rw [← List.take_append_drop k' π.steps, ldStepsValid_append, Bool.and_eq_true] at hv_take
        have hdrop_cons : π.steps.drop k' = s :: π.steps.drop (k' + 1) :=
          List.drop_eq_getElem_cons hkl
        rw [hdrop_cons, ldStepsValid, Bool.and_eq_true] at hv_take
        have hs_val : s.isValid (lqparityPCNF n) ((π.steps.take k').map LDStep.clause) = true :=
          hv_take.2.1
        by_cases hbad : lqpHasZStarAndT n c
        · refine ⟨qSteps, idxMap ++ [none], hqv, by omega, by simp [hmlen], fun j hj => ?_⟩
          by_cases hjk : j < k'
          · rw [List.getElem?_append_left (by omega)]
            exact him j hjk
          · have hje : j = k' := by omega
            subst hje
            have happ : getElem? (idxMap ++ [none]) j = some none := by
              have h := List.getElem?_append_right (l₁ := idxMap) (l₂ := [none])
                (Nat.le_of_eq hmlen)
              simp only [hmlen, Nat.sub_self, List.getElem?_cons_zero] at h
              exact h
            simp only [s, c] at hbad ⊢
            simp only [hbad, ↓reduceIte, happ]
        · have hs_cases : ∃ (addSteps : List QBFResStep) (outIdx : Nat),
              qbfStepsValid false (lqparityPCNF n) (qSteps.map QBFResStep.clause) addSteps = true ∧
              addSteps.length ≤ 3 ∧
              outIdx < addSteps.length ∧
              isNonTaut (((addSteps[outIdx]?).map QBFResStep.clause).getD []) = true ∧
              ∀ ql : QLit, ql ∈ (((addSteps[outIdx]?).map QBFResStep.clause).getD []) ↔
                ql ∈ ldToQClean c := by
            let prevQ := qSteps.map QBFResStep.clause
            cases hs_def : s with
            | axiomClause raw =>
                rw [hs_def] at hs_val
                dsimp only [LDStep.isValid, LDStep.clause] at hs_val
                obtain ⟨hmat, hnt⟩ := Bool.and_eq_true_iff.mp hs_val
                refine ⟨[.axiomClause raw], 0, ?_, by simp, by simp, hnt, fun ql => ?_⟩
                · simp [qbfStepsValid, QBFResStep.isValid, hmat, hnt]
                · have hc_eq : c = normLDClause (ldClauseFromQClause raw) := by
                    simp only [c, s, hs_def, LDStep.clause]
                  rw [hc_eq, mem_ldToQClean (normLDClause_spec _).1,
                    mem_normLDClause_of_nonTaut hnt]
                  simp only [ldClauseFromQClause, ldLitFromQLit, List.mem_map]
                  exact ⟨fun h => ⟨ql, h, rfl⟩, fun ⟨x, hx, hxq⟩ => by
                    rcases x with ⟨xv, xs⟩; rcases ql with ⟨qv, qs⟩
                    dsimp only [ldLitFromQLit] at hxq
                    have hv : xv = qv := congrArg LDLit.var hxq
                    have hp : (if xs then LDPol.pos else LDPol.neg) =
                        (if qs then LDPol.pos else LDPol.neg) := congrArg LDLit.pol hxq
                    have hs : xs = qs := by cases xs <;> cases qs <;> simp_all
                    subst hv hs; exact hx⟩
            | univRed u idx c₀_out =>
                rw [hs_def] at hs_val
                dsimp only [LDStep.isValid] at hs_val
                rcases hget : getElem? ((π.steps.take k').map LDStep.clause) idx with _ | c₀ <;>
                  rw [hget] at hs_val
                · cases hs_val
                · have hidx_lt : idx < k' := by
                    have := (List.getElem?_eq_some_iff.mp hget).1
                    simp only [List.length_map, List.length_take] at this; omega
                  have hc₀_eq : c₀ = (π.steps[idx]'(Nat.lt_of_lt_of_le (by omega) hk)).clause := by
                    have h := (List.getElem?_eq_some_iff.mp hget).2
                    simpa [List.getElem_take, List.getElem_map] using h.symm
                  obtain ⟨h1, hfilt⟩ := Bool.and_eq_true_iff.mp hs_val
                  obtain ⟨hu_u, hlev⟩ := Bool.and_eq_true_iff.mp h1
                  have hu_eq := lqp_isUniv_eq_n hu_u
                  subst u
                  have hfilt_eq : c₀_out = c₀.filter (fun l => l.var != n) :=
                    of_decide_eq_true hfilt
                  have hnot_bad0 : ¬ lqpHasZStarAndT n c₀ := fun ⟨_, ⟨l, hl, hlt⟩⟩ => by
                    obtain ⟨_, hle0, _⟩ := hinvs idx (by omega)
                    rw [← hc₀_eq] at hle0
                    have hle_l := hle0 l hl
                    have hne_l : l.var ≠ n := by omega
                    have hex_l : isExistVar (qparityPrefix n) l.var = true := by
                      rw [isExistVar, (qparity_quantOf_var hle_l).1, beq_false_of_ne hne_l]; rfl
                    have hcl := List.all_eq_true.mp hlev l hl
                    dsimp only [lqparityPCNF] at hcl
                    simp only [hex_l, Bool.not_true, Bool.false_or] at hcl
                    have hcl' : levelOf (qparityPrefix n) l.var < levelOf (qparityPrefix n) n :=
                      of_decide_eq_true hcl
                    rw [(qparity_quantOf_var hle_l).2, (qparity_quantOf_univ_n n).2] at hcl'
                    omega
                  have him0 := him idx hidx_lt
                  dsimp only at him0
                  rw [← hc₀_eq] at him0
                  simp only [hnot_bad0, ↓reduceIte] at him0
                  obtain ⟨m, hm_lt, _, hq_nt, hq_iff⟩ := him0
                  let q₀ := (qSteps[m]?).map QBFResStep.clause |>.getD []
                  have hm_prev : prevQ[m]? = some q₀ := by
                    dsimp only [prevQ, q₀]
                    rw [List.getElem?_map, List.getElem?_eq_getElem hm_lt]
                    rfl
                  let qOut := q₀.filter (fun l => l.var != n)
                  have hqOut_nt : isNonTaut qOut = true :=
                    isNonTaut_of_subset (fun x hx => List.mem_of_mem_filter hx) hq_nt
                  refine ⟨[.univRed n m qOut], 0, ?_, by simp, by simp, hqOut_nt, fun ql => ?_⟩
                  · simp only [qbfStepsValid, Bool.and_true]
                    dsimp only [QBFResStep.isValid, lqparityPCNF] at hlev ⊢
                    rw [hm_prev]
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      Bool.not_eq_true', decide_eq_true_eq]
                    refine ⟨⟨⟨⟨by simp [(qparity_quantOf_univ_n n).1], fun ql hql => ?_⟩,
                        fun ql hql => by
                          by_cases he : ql.var = n
                          · exact Or.inl he
                          · exact Or.inr (List.mem_filter.mpr ⟨hql, bne_iff_ne.mpr he⟩)⟩,
                        fun ql hql => ⟨List.mem_of_mem_filter hql,
                          bne_iff_ne.mp (List.mem_filter.mp hql).2⟩⟩, hqOut_nt⟩
                    rw [hq_iff, mem_ldToQClean (hc₀_eq ▸ (hinvs idx (by omega)).1)] at hql
                    obtain ⟨_, hle0, _⟩ := hinvs idx (by omega)
                    rw [← hc₀_eq] at hle0
                    have hle_ql := hle0 _ hql
                    by_cases hex : quantOf (qparityPrefix n) ql.var = some .exist
                    · refine Or.inr ?_
                      have hne : ql.var ≠ n := fun he => by
                        rw [he, (qparity_quantOf_univ_n n).1] at hex; cases hex
                      have hcl := List.all_eq_true.mp hlev _ hql
                      have hex_b : isExistVar (qparityPrefix n) ql.var = true := by
                        simp [isExistVar, hex]
                      simp only [hex_b, Bool.not_true, Bool.false_or] at hcl
                      exact of_decide_eq_true hcl
                    · exact Or.inl (by
                        have hnu : quantOf (qparityPrefix n) ql.var = none ∨
                            quantOf (qparityPrefix n) ql.var = some .univ := by
                          cases hq : quantOf (qparityPrefix n) ql.var with
                          | none => exact Or.inl rfl
                          | some q =>
                              cases q with
                              | univ => exact Or.inr rfl
                              | exist => exact absurd hq hex
                        rcases hnu with h | h <;> simp [h])
                  · have hc_eq : c = c₀_out := by simp [c, s, hs_def, LDStep.clause]
                    rw [hc_eq, hfilt_eq]
                    have hnd_f : ((c₀.filter (fun l => l.var != n)).map LDLit.var).Nodup :=
                      ((hc₀_eq ▸ (hinvs idx (by omega)).1).sublist
                        (List.Sublist.map _ List.filter_sublist))
                    rw [mem_ldToQClean hnd_f]
                    dsimp only [List.getElem?_cons_zero, Option.map_some, QBFResStep.clause,
                      Option.getD_some, qOut, q₀]
                    simp only [List.mem_filter, bne_iff_ne, hq_iff,
                      mem_ldToQClean (hc₀_eq ▸ (hinvs idx (by omega)).1)]
            | ldResolve piv iL iR c_out =>
                rw [hs_def] at hs_val
                dsimp only [LDStep.isValid] at hs_val
                rcases hL : getElem? ((π.steps.take k').map LDStep.clause) iL with _ | cL <;>
                  rw [hL] at hs_val
                · cases hs_val
                · rcases hR : getElem? ((π.steps.take k').map LDStep.clause) iR with _ | cR <;>
                    rw [hR] at hs_val
                  · cases hs_val
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    obtain ⟨⟨⟨⟨⟨⟨hpiv, hposL⟩, hnegR⟩, honL⟩, honR⟩, hcomp⟩, hce⟩ := hs_val
                    have hiL_lt : iL < k' := by
                      have := (List.getElem?_eq_some_iff.mp hL).1
                      simp only [List.length_map, List.length_take] at this; omega
                    have hiR_lt : iR < k' := by
                      have := (List.getElem?_eq_some_iff.mp hR).1
                      simp only [List.length_map, List.length_take] at this; omega
                    have hcL_eq : cL = (π.steps[iL]'(by omega)).clause := by
                      have h := (List.getElem?_eq_some_iff.mp hL).2
                      simpa [List.getElem_take, List.getElem_map] using h.symm
                    have hcR_eq : cR = (π.steps[iR]'(by omega)).clause := by
                      have h := (List.getElem?_eq_some_iff.mp hR).2
                      simpa [List.getElem_take, List.getElem_map] using h.symm
                    have hndL : (cL.map LDLit.var).Nodup := hcL_eq ▸ (hinvs iL (by omega)).1
                    have hndR : (cR.map LDLit.var).Nodup := hcR_eq ▸ (hinvs iR (by omega)).1
                    have hleL : ∀ l ∈ cL, l.var ≤ 2 * n := hcL_eq ▸ (hinvs iL (by omega)).2.1
                    have hleR : ∀ l ∈ cR, l.var ≤ 2 * n := hcR_eq ▸ (hinvs iR (by omega)).2.1
                    have hnL : lqpHasT n cL → ∃ p : LDPol, ⟨n, p⟩ ∈ cL :=
                      hcL_eq ▸ (hinvs iL (by omega)).2.2
                    have hnR : lqpHasT n cR → ∃ p : LDPol, ⟨n, p⟩ ∈ cR :=
                      hcR_eq ▸ (hinvs iR (by omega)).2.2
                    have hceq : c = ldMergeClauses cL cR piv := by
                      simpa [c, s, hs_def, LDStep.clause] using hce
                    have hndC : (c.map LDLit.var).Nodup := hceq ▸ (normLDClause_spec _).1
                    obtain ⟨hpiv_le, hpiv_ne⟩ := lqp_isExist_le hpiv
                    have hpiv_q : quantOf (qparityPrefix n) piv = some .exist := by
                      rw [(qparity_quantOf_var hpiv_le).1, beq_false_of_ne hpiv_ne]; rfl
                    have hcompat_ns : ∀ {l l' : LDLit}, l ∈ cL → l' ∈ cR → l.var = l'.var →
                        l.var ≠ piv → l.var ≠ n → l.pol ≠ .star ∧ l'.pol ≠ .star ∧ l.pol = l'.pol := by
                      intro l l' hl hl' hv_eq hnp hnn
                      obtain ⟨hpair, _⟩ := Bool.and_eq_true_iff.mp
                        (Bool.and_eq_true_iff.mp hcomp).1
                      have hll' := List.all_eq_true.mp (List.all_eq_true.mp hpair l hl) l' hl'
                      have hex_l : isExistVar (qparityPrefix n) l.var = true := by
                        rw [isExistVar, (qparity_quantOf_var (hleL l hl)).1, beq_false_of_ne hnn]
                        rfl
                      dsimp only [lqparityPCNF] at hll'
                      have hnp' : l'.var ≠ piv := hv_eq ▸ hnp
                      have hex_l' : isExistVar (qparityPrefix n) l'.var = true := hv_eq ▸ hex_l
                      rw [hv_eq] at hll'
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                        beq_false_of_ne hnp', hex_l', Bool.and_eq_true, bne_iff_ne,
                        beq_iff_eq] at hll'
                      exact ⟨hll'.1.1, hll'.1.2, hll'.2⟩
                    have hcompat_gt : n + 1 ≤ piv →
                        ∀ {pL pR : LDPol}, ⟨n, pL⟩ ∈ cL → ⟨n, pR⟩ ∈ cR →
                          pL ≠ .star ∧ pR ≠ .star ∧ pL = pR := by
                      intro hgt pL pR hpL hpR
                      obtain ⟨hpair, _⟩ := Bool.and_eq_true_iff.mp
                        (Bool.and_eq_true_iff.mp hcomp).1
                      have hll' := List.all_eq_true.mp (List.all_eq_true.mp hpair
                        ⟨n, pL⟩ hpL) ⟨n, pR⟩ hpR
                      have hnu : isExistVar (qparityPrefix n) n = false := by
                        rw [isExistVar, (qparity_quantOf_univ_n n).1]; rfl
                      have hlt_lv : levelOf (qparityPrefix n) n < levelOf (qparityPrefix n) piv := by
                        rw [(qparity_quantOf_univ_n n).2, (qparity_quantOf_var hpiv_le).2]
                        omega
                      dsimp only [lqparityPCNF] at hll'
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                        beq_false_of_ne hpiv_ne.symm, hnu, hlt_lv,
                        Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hll'
                      exact ⟨hll'.1.1, hll'.1.2, hll'.2⟩
                    -- Show neither parent has `HasZStarAndT`.
                    have hnot_badL : ¬ lqpHasZStarAndT n cL := by
                      intro ⟨hzn, htL⟩
                      by_cases hgt : n + 1 ≤ piv
                      · have htR : lqpHasT n cR := ⟨⟨piv, .neg⟩, hnegR, hgt⟩
                        obtain ⟨pR, hpR⟩ := hnR htR
                        exact (hcompat_gt hgt hzn hpR).1 rfl
                      · have hlt_piv : piv < n := by omega
                        obtain ⟨t, ht_in, ht_ge⟩ := htL
                        let comb := cL.filter (fun l => l.var != piv) ++
                          cR.filter (fun l => l.var != piv)
                        have hzn_comb : ⟨n, .star⟩ ∈ comb :=
                          List.mem_append_left _ (List.mem_filter.mpr ⟨hzn, bne_iff_ne.mpr hpiv_ne.symm⟩)
                        have ht_comb : t ∈ comb :=
                          List.mem_append_left _ (List.mem_filter.mpr ⟨ht_in, bne_iff_ne.mpr (by omega)⟩)
                        obtain ⟨y1, hy1_in, hy1v, hy1s⟩ := (normLDClause_spec comb).2.1 ⟨n, .star⟩ hzn_comb
                        obtain ⟨y2, hy2_in, hy2v, _⟩ := (normLDClause_spec comb).2.1 t ht_comb
                        have hy1_st : (⟨n, .star⟩ : LDLit) ∈ c := by
                          rcases y1 with ⟨yv, yp⟩
                          rcases hy1s with h1 | h1
                          · dsimp at hy1v h1; subst hy1v; have hp : yp = .star := h1.symm; subst hp
                            simpa [hceq, ldMergeClauses, comb] using hy1_in
                          · dsimp at hy1v h1; subst hy1v; subst h1
                            simpa [hceq, ldMergeClauses, comb] using hy1_in
                        exact hbad ⟨hy1_st, ⟨y2, by simpa [hceq, ldMergeClauses, comb] using hy2_in, by omega⟩⟩
                    have hnot_badR : ¬ lqpHasZStarAndT n cR := by
                      intro ⟨hzn, htR⟩
                      by_cases hgt : n + 1 ≤ piv
                      · have htL : lqpHasT n cL := ⟨⟨piv, .pos⟩, hposL, hgt⟩
                        obtain ⟨pL, hpL⟩ := hnL htL
                        exact (hcompat_gt hgt hpL hzn).2.1 rfl
                      · have hlt_piv : piv < n := by omega
                        obtain ⟨t, ht_in, ht_ge⟩ := htR
                        let comb := cL.filter (fun l => l.var != piv) ++
                          cR.filter (fun l => l.var != piv)
                        have hzn_comb : ⟨n, .star⟩ ∈ comb :=
                          List.mem_append_right _ (List.mem_filter.mpr ⟨hzn, bne_iff_ne.mpr hpiv_ne.symm⟩)
                        have ht_comb : t ∈ comb :=
                          List.mem_append_right _ (List.mem_filter.mpr ⟨ht_in, bne_iff_ne.mpr (by omega)⟩)
                        obtain ⟨y1, hy1_in, hy1v, hy1s⟩ := (normLDClause_spec comb).2.1 ⟨n, .star⟩ hzn_comb
                        obtain ⟨y2, hy2_in, hy2v, _⟩ := (normLDClause_spec comb).2.1 t ht_comb
                        have hy1_st : (⟨n, .star⟩ : LDLit) ∈ c := by
                          rcases y1 with ⟨yv, yp⟩
                          rcases hy1s with h1 | h1
                          · dsimp at hy1v h1; subst hy1v; have hp : yp = .star := h1.symm; subst hp
                            simpa [hceq, ldMergeClauses, comb] using hy1_in
                          · dsimp at hy1v h1; subst hy1v; subst h1
                            simpa [hceq, ldMergeClauses, comb] using hy1_in
                        exact hbad ⟨hy1_st, ⟨y2, by simpa [hceq, ldMergeClauses, comb] using hy2_in, by omega⟩⟩
                    have himL := him iL hiL_lt
                    have himR := him iR hiR_lt
                    dsimp only at himL himR
                    simp only [← hcL_eq, hnot_badL, ↓reduceIte] at himL
                    simp only [← hcR_eq, hnot_badR, ↓reduceIte] at himR
                    obtain ⟨mL, hmL_lt, _, hqL_nt, hqL_iff⟩ := himL
                    obtain ⟨mR, hmR_lt, _, hqR_nt, hqR_iff⟩ := himR
                    let qL := (qSteps[mL]?).map QBFResStep.clause |>.getD []
                    let qR := (qSteps[mR]?).map QBFResStep.clause |>.getD []
                    have hmL_prev : prevQ[mL]? = some qL := by
                      dsimp only [prevQ, qL]
                      rw [List.getElem?_map, List.getElem?_eq_getElem hmL_lt]; rfl
                    have hmR_prev : prevQ[mR]? = some qR := by
                      dsimp only [prevQ, qR]
                      rw [List.getElem?_map, List.getElem?_eq_getElem hmR_lt]; rfl
                    let qOut := ldToQClean c
                    have hqOut_nt : isNonTaut qOut = true :=
                      isNonTaut_of_nodup_vars (ldToQClean_nodup hndC)
                    have hcomb_ns_keep : ∀ {ql : QLit},
                        ql.var ≠ piv → ql.var ≠ n →
                        (⟨ql.var, if ql.sign then .pos else .neg⟩ ∈ cL ∨
                          ⟨ql.var, if ql.sign then .pos else .neg⟩ ∈ cR) →
                        ql ∈ qOut := by
                      intro ql hnp hnn hor
                      let comb := cL.filter (fun l => l.var != piv) ++
                        cR.filter (fun l => l.var != piv)
                      let a0 : LDLit := ⟨ql.var, if ql.sign then .pos else .neg⟩
                      have ha0 : a0 ∈ comb := by
                        rcases hor with h1 | h2
                        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h1, bne_iff_ne.mpr hnp⟩)
                        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hnp⟩)
                      obtain ⟨y, hy_in, hyv, hys⟩ := (normLDClause_spec comb).2.1 a0 ha0
                      have hy_in_c : y ∈ c := by simpa [hceq, ldMergeClauses, comb] using hy_in
                      rcases hys with hpe | hyst
                      · rw [mem_ldToQClean hndC]
                        rcases y with ⟨yv, yp⟩; dsimp at hyv hpe; subst hyv; subst hpe; exact hy_in_c
                      · exfalso
                        have hnot_ex : ∀ {b : LDLit}, b ∈ comb → b.var = a0.var → b.pol ≠ a0.pol → False := by
                          intro b hb hbv hbp
                          rcases List.mem_append.mp hb with hb1 | hb2 <;>
                            rcases hor with ha1 | ha2
                          · exact hbp (congrArg LDLit.pol
                              (eq_of_mem_ld_nodup hndL (List.mem_filter.mp hb1).1 ha1 hbv))
                          · exact hbp (hcompat_ns (List.mem_filter.mp hb1).1 ha2 hbv
                              (hbv ▸ hnp) (hbv ▸ hnn)).2.2
                          · exact hbp (hcompat_ns ha1 (List.mem_filter.mp hb2).1 hbv.symm
                              hnp hnn).2.2.symm
                          · exact hbp (congrArg LDLit.pol
                              (eq_of_mem_ld_nodup hndR (List.mem_filter.mp hb2).1 ha2 hbv))
                        obtain ⟨_, _, hst⟩ := (normLDClause_spec comb).2.2 y hy_in
                        rcases hst hyst with ⟨b, hb, hbv, hbs⟩ | ⟨a1, ha1, a2, ha2, hv1, hv2, hne⟩
                        · have hbv' : b.var = a0.var := hbv.trans hyv.symm
                          have hne_as : a0.pol ≠ .star := by
                            cases hqs : ql.sign <;> simp [a0, hqs]
                          exact hnot_ex hb hbv' (fun h => hne_as (h.symm.trans hbs))
                        · by_cases hp1 : a1.pol = a0.pol
                          · exact hnot_ex ha2 (hv2.trans hyv.symm) (fun h => hne (hp1.trans h.symm))
                          · exact hnot_ex ha1 (hv1.trans hyv.symm) hp1
                    have hqOut_back : ∀ ql ∈ qOut,
                        (ql ∈ ldToQClean cL ∧ ql ≠ ⟨piv, true⟩) ∨
                        (ql ∈ ldToQClean cR ∧ ql ≠ ⟨piv, false⟩) := by
                      intro ql hql
                      rw [mem_ldToQClean hndC] at hql
                      let comb := cL.filter (fun l => l.var != piv) ++
                        cR.filter (fun l => l.var != piv)
                      have hql_comb : ⟨ql.var, if ql.sign then .pos else .neg⟩ ∈ c := hql
                      rw [hceq] at hql_comb
                      have hns_ql : (if ql.sign then LDPol.pos else LDPol.neg) ≠ .star := by
                        cases ql.sign <;> simp
                      obtain ⟨a, ha, ha_eq⟩ := ((normLDClause_spec comb).2.2 _ hql_comb).2.1 hns_ql
                      subst ha_eq
                      rcases List.mem_append.mp ha with haL | haR
                      · obtain ⟨hl_in, hne_p⟩ := List.mem_filter.mp haL
                        exact Or.inl ⟨(mem_ldToQClean hndL).mpr hl_in,
                          fun h => absurd (congrArg QLit.var h) (bne_iff_ne.mp hne_p)⟩
                      · obtain ⟨hl_in, hne_p⟩ := List.mem_filter.mp haR
                        exact Or.inr ⟨(mem_ldToQClean hndR).mpr hl_in,
                          fun h => absurd (congrArg QLit.var h) (bne_iff_ne.mp hne_p)⟩
                    by_cases hns : ⟨n, .star⟩ ∈ c
                    · -- `⟨n, .star⟩ ∈ c` and `¬ HasZStarAndT n c` forces `¬ HasT n c` and `piv < n`.
                      have hnoT_c : ¬ lqpHasT n c := fun ht => hbad ⟨hns, ht⟩
                      have hlt_piv : piv < n := by
                        by_contra hge
                        have hgt : n + 1 ≤ piv := by omega
                        obtain ⟨pL, hpL⟩ := hnL ⟨⟨piv, .pos⟩, hposL, hgt⟩
                        obtain ⟨pR, hpR⟩ := hnR ⟨⟨piv, .neg⟩, hnegR, hgt⟩
                        obtain ⟨hpL_ns, hpR_ns, heqp⟩ := hcompat_gt hgt hpL hpR
                        let comb := cL.filter (fun l => l.var != piv) ++
                          cR.filter (fun l => l.var != piv)
                        have hc_st : (⟨n, .star⟩ : LDLit) ∈ ldMergeClauses cL cR piv :=
                          hceq ▸ hns
                        obtain ⟨_, _, hst⟩ := (normLDClause_spec comb).2.2 ⟨n, .star⟩ hc_st
                        have hcomb_eq : ∀ b ∈ comb, b.var = n → b.pol = pL := fun b hb hbv => by
                          rcases List.mem_append.mp hb with h1 | h2
                          · have hbL := (List.mem_filter.mp h1).1
                            have hinj := eq_of_mem_ld_nodup hndL hbL hpL (by simpa using hbv)
                            exact congrArg LDLit.pol hinj
                          · have hbR := (List.mem_filter.mp h2).1
                            have hinj := eq_of_mem_ld_nodup hndR hbR hpR (by simpa using hbv)
                            exact (congrArg LDLit.pol hinj).trans heqp.symm
                        rcases hst rfl with ⟨b, hb, hbv, hbs⟩ | ⟨a1, ha1, a2, ha2, hv1, hv2, hne⟩
                        · exact hpL_ns ((hcomb_eq b hb hbv).symm.trans hbs)
                        · exact hne ((hcomb_eq a1 ha1 hv1).trans (hcomb_eq a2 ha2 hv2).symm)
                      have hnoT_L : ¬ lqpHasT n cL := fun ⟨t, ht, htge⟩ => by
                        let comb := cL.filter (fun l => l.var != piv) ++
                          cR.filter (fun l => l.var != piv)
                        have htc : t ∈ comb := List.mem_append_left _
                          (List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr (by omega)⟩)
                        obtain ⟨y, hy, hyv, _⟩ := (normLDClause_spec comb).2.1 t htc
                        exact hnoT_c ⟨y, by simpa [hceq, ldMergeClauses, comb] using hy, by omega⟩
                      have hnoT_R : ¬ lqpHasT n cR := fun ⟨t, ht, htge⟩ => by
                        let comb := cL.filter (fun l => l.var != piv) ++
                          cR.filter (fun l => l.var != piv)
                        have htc : t ∈ comb := List.mem_append_right _
                          (List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr (by omega)⟩)
                        obtain ⟨y, hy, hyv, _⟩ := (normLDClause_spec comb).2.1 t htc
                        exact hnoT_c ⟨y, by simpa [hceq, ldMergeClauses, comb] using hy, by omega⟩
                      let qL' := qL.filter (fun l => l.var != n)
                      let qR' := qR.filter (fun l => l.var != n)
                      have hqL'_nt : isNonTaut qL' = true :=
                        isNonTaut_of_subset (fun x hx => List.mem_of_mem_filter hx) hqL_nt
                      have hqR'_nt : isNonTaut qR' = true :=
                        isNonTaut_of_subset (fun x hx => List.mem_of_mem_filter hx) hqR_nt
                      let M := prevQ.length
                      have hM_eq : M = qSteps.length := by simp [M, prevQ]
                      refine ⟨[.univRed n mL qL', .univRed n mR qR', .resolve piv M (M + 1) qOut],
                        2, ?_, by simp, by simp, hqOut_nt, fun ql => ?_⟩
                      · simp only [qbfStepsValid, Bool.and_true, Bool.and_eq_true, QBFResStep.clause]
                        have hred_ok : ∀ {c₀ : LDClause} {q₀ : QClause} {idx : Nat} {pr : List QClause},
                            pr[idx]? = some q₀ →
                            (c₀.map LDLit.var).Nodup → (∀ l ∈ c₀, l.var ≤ 2 * n) →
                            ¬ lqpHasT n c₀ → isNonTaut q₀ = true →
                            (∀ ql, ql ∈ q₀ ↔ ql ∈ ldToQClean c₀) →
                            (QBFResStep.univRed n idx (q₀.filter (fun l => l.var != n))).isValid
                              false (lqparityPCNF n) pr = true := by
                          intro c₀ q₀ idx pr hidx hnd₀ hle₀ hnoT₀ hnt₀ hiff₀
                          dsimp only [QBFResStep.isValid, lqparityPCNF]
                          rw [hidx]
                          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                            Bool.not_eq_true', decide_eq_true_eq]
                          refine ⟨⟨⟨⟨by simp [(qparity_quantOf_univ_n n).1], fun ql hql => ?_⟩,
                              fun ql hql => by
                                by_cases he : ql.var = n
                                · exact Or.inl he
                                · exact Or.inr (List.mem_filter.mpr ⟨hql, bne_iff_ne.mpr he⟩)⟩,
                              fun ql hql => ⟨List.mem_of_mem_filter hql,
                                bne_iff_ne.mp (List.mem_filter.mp hql).2⟩⟩,
                            isNonTaut_of_subset (fun x hx => List.mem_of_mem_filter hx) hnt₀⟩
                          rw [hiff₀, mem_ldToQClean hnd₀] at hql
                          have hle_ql : ql.var ≤ 2 * n := hle₀ _ hql
                          have hlt_n : ql.var ≤ n := by
                            by_contra hgt
                            exact hnoT₀ ⟨⟨ql.var, if ql.sign then .pos else .neg⟩,
                              hql, by dsimp only; omega⟩
                          by_cases hex : quantOf (qparityPrefix n) ql.var = some .exist
                          · refine Or.inr ?_
                            have hne : ql.var ≠ n := fun he => by
                              rw [he, (qparity_quantOf_univ_n n).1] at hex; cases hex
                            rw [(qparity_quantOf_var hle_ql).2, (qparity_quantOf_univ_n n).2]
                            omega
                          · exact Or.inl (by
                              have hnu : quantOf (qparityPrefix n) ql.var = none ∨
                                  quantOf (qparityPrefix n) ql.var = some .univ := by
                                cases hq : quantOf (qparityPrefix n) ql.var with
                                | none => exact Or.inl rfl
                                | some q =>
                                    cases q with
                                    | univ => exact Or.inr rfl
                                    | exist => exact absurd hq hex
                              rcases hnu with h | h <;> simp [h])
                        have hrL := hred_ok hmL_prev hndL hleL hnoT_L hqL_nt hqL_iff
                        have hmr_prev1 : getElem? (prevQ ++ [qL']) mR = some qR := by
                          rw [List.getElem?_append_left (by omega), hmR_prev]
                        have hrR := hred_ok hmr_prev1 hndR hleR hnoT_R hqR_nt hqR_iff
                        have hoff0 : getElem? (prevQ ++ [qL', qR']) M = some qL' := by
                          rw [List.getElem?_append_right (Nat.le_refl M)]
                          simp [M]
                        have hoff1 : getElem? (prevQ ++ [qL', qR']) (M + 1) = some qR' := by
                          rw [List.getElem?_append_right (Nat.le_add_right M 1)]
                          simp [M]
                        have hres : (QBFResStep.resolve piv M (M + 1) qOut).isValid
                            false (lqparityPCNF n) (prevQ ++ [qL', qR']) = true := by
                          dsimp only [QBFResStep.isValid, lqparityPCNF]
                          rw [hoff0, hoff1]
                          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                            Bool.or_eq_true]
                          refine ⟨⟨⟨⟨⟨⟨by simp [hpiv_q], ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hqOut_nt⟩
                          · exact List.mem_filter.mpr
                              ⟨(hqL_iff _).mpr ((mem_ldToQClean hndL).mpr hposL),
                               bne_iff_ne.mpr hpiv_ne⟩
                          · exact List.mem_filter.mpr
                              ⟨(hqR_iff _).mpr ((mem_ldToQClean hndR).mpr hnegR),
                               bne_iff_ne.mpr hpiv_ne⟩
                          · intro ql hql
                            obtain ⟨hql_in, hne_n⟩ := List.mem_filter.mp hql
                            rw [hqL_iff, mem_ldToQClean hndL] at hql_in
                            by_cases hvp : ql.var = piv
                            · exact Or.inl (by
                                rcases honL _ hql_in with hne_p | hpol
                                · exact absurd hvp (bne_iff_ne.mp hne_p)
                                · rcases ql with ⟨qv, qs⟩; dsimp at hvp hpol
                                  cases qs with
                                  | false => cases hpol
                                  | true => subst hvp; rfl)
                            · exact Or.inr (hcomb_ns_keep hvp (bne_iff_ne.mp hne_n) (Or.inl hql_in))
                          · intro ql hql
                            obtain ⟨hql_in, hne_n⟩ := List.mem_filter.mp hql
                            rw [hqR_iff, mem_ldToQClean hndR] at hql_in
                            by_cases hvp : ql.var = piv
                            · exact Or.inl (by
                                rcases honR _ hql_in with hne_p | hpol
                                · exact absurd hvp (bne_iff_ne.mp hne_p)
                                · rcases ql with ⟨qv, qs⟩; dsimp at hvp hpol
                                  cases qs with
                                  | false => subst hvp; rfl
                                  | true => cases hpol)
                            · exact Or.inr (hcomb_ns_keep hvp (bne_iff_ne.mp hne_n) (Or.inr hql_in))
                          · intro ql hql
                            have hne_n : ql.var ≠ n := fun he => by
                              rw [mem_ldToQClean hndC] at hql
                              have hpol := hnodup_step hndC (he ▸ hql) hns
                              rcases hqs : ql.sign with _ | _ <;> simp [hqs] at hpol
                            rcases hqOut_back ql hql with ⟨h1, h2⟩ | ⟨h1, h2⟩
                            · exact Or.inl ⟨List.mem_filter.mpr
                                ⟨(hqL_iff _).mpr h1, bne_iff_ne.mpr hne_n⟩, h2⟩
                            · exact Or.inr ⟨List.mem_filter.mpr
                                ⟨(hqR_iff _).mpr h1, bne_iff_ne.mpr hne_n⟩, h2⟩
                        refine ⟨hrL, ?_, ?_⟩
                        · exact hrR
                        · rw [List.append_assoc, List.singleton_append]; exact hres
                      · rfl
                    · -- `⟨n, .star⟩ ∉ c`: single `.resolve` step!
                      refine ⟨[.resolve piv mL mR qOut], 0, ?_, by simp, by simp, hqOut_nt,
                        fun ql => Iff.rfl⟩
                      simp only [qbfStepsValid, Bool.and_true]
                      dsimp only [QBFResStep.isValid, lqparityPCNF]
                      rw [hmL_prev, hmR_prev]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                      refine ⟨⟨⟨⟨⟨⟨by simp [hpiv_q], ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hqOut_nt⟩
                      · exact (hqL_iff _).mpr ((mem_ldToQClean hndL).mpr hposL)
                      · exact (hqR_iff _).mpr ((mem_ldToQClean hndR).mpr hnegR)
                      · intro ql hql
                        rw [hqL_iff, mem_ldToQClean hndL] at hql
                        by_cases hvp : ql.var = piv
                        · exact Or.inl (by
                            rcases honL _ hql with hne_p | hpol
                            · exact absurd hvp (bne_iff_ne.mp hne_p)
                            · rcases ql with ⟨qv, qs⟩; dsimp at hvp hpol
                              cases qs with
                              | false => cases hpol
                              | true => subst hvp; rfl)
                        · by_cases hnn : ql.var = n
                          · refine Or.inr ?_
                            rw [mem_ldToQClean hndC]
                            let comb := cL.filter (fun l => l.var != piv) ++
                              cR.filter (fun l => l.var != piv)
                            let a0 : LDLit := ⟨ql.var, if ql.sign then .pos else .neg⟩
                            have ha0 : a0 ∈ comb := List.mem_append_left _
                              (List.mem_filter.mpr ⟨hql, bne_iff_ne.mpr hvp⟩)
                            obtain ⟨y, hy, hyv, hys⟩ := (normLDClause_spec comb).2.1 a0 ha0
                            have hy_c : y ∈ c := by simpa [hceq, ldMergeClauses, comb] using hy
                            rcases hys with hpe | hyst
                            · rcases y with ⟨yv, yp⟩; dsimp only [a0] at hyv hpe
                              rw [← hyv, ← hpe] at hy_c; exact hy_c
                            · exfalso; exact hns (by
                                rcases y with ⟨yv, yp⟩; dsimp only [a0] at hyv hyst
                                rw [← hyv, hnn, hyst] at hy_c; exact hy_c)
                          · exact Or.inr (hcomb_ns_keep hvp hnn (Or.inl hql))
                      · intro ql hql
                        rw [hqR_iff, mem_ldToQClean hndR] at hql
                        by_cases hvp : ql.var = piv
                        · exact Or.inl (by
                            rcases honR _ hql with hne_p | hpol
                            · exact absurd hvp (bne_iff_ne.mp hne_p)
                            · rcases ql with ⟨qv, qs⟩; dsimp at hvp hpol
                              cases qs with
                              | false => subst hvp; rfl
                              | true => cases hpol)
                        · by_cases hnn : ql.var = n
                          · refine Or.inr ?_
                            rw [mem_ldToQClean hndC]
                            let comb := cL.filter (fun l => l.var != piv) ++
                              cR.filter (fun l => l.var != piv)
                            let a0 : LDLit := ⟨ql.var, if ql.sign then .pos else .neg⟩
                            have ha0 : a0 ∈ comb := List.mem_append_right _
                              (List.mem_filter.mpr ⟨hql, bne_iff_ne.mpr hvp⟩)
                            obtain ⟨y, hy, hyv, hys⟩ := (normLDClause_spec comb).2.1 a0 ha0
                            have hy_c : y ∈ c := by simpa [hceq, ldMergeClauses, comb] using hy
                            rcases hys with hpe | hyst
                            · rcases y with ⟨yv, yp⟩; dsimp only [a0] at hyv hpe
                              rw [← hyv, ← hpe] at hy_c; exact hy_c
                            · exfalso; exact hns (by
                                rcases y with ⟨yv, yp⟩; dsimp only [a0] at hyv hyst
                                rw [← hyv, hnn, hyst] at hy_c; exact hy_c)
                          · exact Or.inr (hcomb_ns_keep hvp hnn (Or.inr hql))
                      · intro ql hql
                        rcases hqOut_back ql hql with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl ⟨(hqL_iff _).mpr h1, h2⟩
                        · exact Or.inr ⟨(hqR_iff _).mpr h1, h2⟩
          obtain ⟨addSteps, outIdx, hadd_v, hadd_len, hout_lt, hout_nt, hout_iff⟩ := hs_cases
          let qSteps' := qSteps ++ addSteps
          let mNew := qSteps.length + outIdx
          have hq'len : qSteps'.length ≤ 3 * (k' + 1) := by
            dsimp only [qSteps']; rw [List.length_append]; omega
          refine ⟨qSteps', idxMap ++ [some mNew], ?_, hq'len, by simp [hmlen], fun j hj => ?_⟩
          · rw [qbfStepsValid_append, Bool.and_eq_true]
            exact ⟨hqv, hadd_v⟩
          · by_cases hjk : j < k'
            · rw [List.getElem?_append_left (by omega)]
              have him_j := him j hjk
              dsimp only at him_j ⊢
              by_cases hj_bad : lqpHasZStarAndT n (π.steps[j]'(by omega)).clause
              · simp only [hj_bad, ↓reduceIte] at him_j ⊢
                exact him_j
              · simp only [hj_bad, ↓reduceIte] at him_j ⊢
                obtain ⟨m, hm_lt, hm_eq, hm_nt, hm_iff⟩ := him_j
                refine ⟨m, by dsimp only [qSteps']; rw [List.length_append]; omega, hm_eq, ?_⟩
                have hget_eq : qSteps'[m]? = qSteps[m]? := List.getElem?_append_left hm_lt
                rw [hget_eq]
                exact ⟨hm_nt, hm_iff⟩
            · have hje : j = k' := by omega
              subst hje
              have happ : getElem? (idxMap ++ [some mNew]) j = some (some mNew) := by
                rw [List.getElem?_append_right (Nat.le_of_eq hmlen), hmlen]
                simp
              simp only [s, c] at hbad ⊢
              simp only [hbad, ↓reduceIte]
              have hget_m : qSteps'[mNew]? = addSteps[outIdx]? := by
                dsimp only [qSteps', mNew]
                rw [List.getElem?_append_right (Nat.le_add_right qSteps.length outIdx)]
                simp
              refine ⟨mNew, by dsimp only [qSteps', mNew]; rw [List.length_append]; omega, happ, ?_⟩
              rw [hget_m]
              exact ⟨hout_nt, hout_iff⟩
  obtain ⟨qSteps, idxMap, hqv, hqlen, _, him⟩ := htrans π.steps.length (Nat.le_refl _)
  have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx := π.steps.length - 1
  have hlast_lt : lastIdx < π.steps.length := by omega
  have hlast_eq : (π.steps[lastIdx]'hlast_lt).clause = [] := by
    have := π.concludes_empty
    rwa [List.getLast_eq_getElem] at this
  have hnot_bad_last : ¬ lqpHasZStarAndT n (π.steps[lastIdx]'hlast_lt).clause := by
    rw [hlast_eq]; rintro ⟨h, _⟩; cases h
  have him_last := him lastIdx hlast_lt
  dsimp only at him_last
  simp only [hnot_bad_last, ↓reduceIte] at him_last
  obtain ⟨m, hm_lt, _, _, hm_iff⟩ := him_last
  let qLast := (qSteps[m]?).map QBFResStep.clause |>.getD []
  have hqLast_nil : qLast = [] := List.eq_nil_iff_forall_not_mem.mpr fun ql hql => by
    have h := (hm_iff ql).mp hql
    rw [hlast_eq] at h
    cases h
  let pPrefix := qSteps.take (m + 1)
  have hp_ne : pPrefix ≠ [] := by
    intro h; have := congrArg List.length h
    simp [pPrefix, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hm_lt)] at this
  have hp_val : qbfStepsValid false (lqparityPCNF n) [] pPrefix = true := by
    have hsplit : qSteps = pPrefix ++ qSteps.drop (m + 1) := (List.take_append_drop (m + 1) qSteps).symm
    rw [hsplit, qbfStepsValid_append, Bool.and_eq_true] at hqv
    exact hqv.1
  have hp_last : (pPrefix.getLast hp_ne).clause = [] := by
    have hlen_p : pPrefix.length = m + 1 := by
      simp [pPrefix, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hm_lt)]
    rw [List.getLast_eq_getElem hp_ne]
    have hm_get : pPrefix[pPrefix.length - 1]'(by omega) = qSteps[m]'hm_lt := by
      simp [pPrefix, List.getElem_take, hlen_p]
    rw [hm_get]
    have hq_eq : qLast = (qSteps[m]'hm_lt).clause := by
      dsimp only [qLast]; rw [List.getElem?_eq_getElem hm_lt]; rfl
    rw [← hq_eq, hqLast_nil]
  let πQ : QResProof (lqparityPCNF n) :=
    { steps := pPrefix, valid := hp_val, nonempty := hp_ne, last_nil := hp_last }
  refine ⟨πQ, ?_⟩
  have hlen_p : pPrefix.length = m + 1 := by
    simp [pPrefix, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hm_lt)]
  dsimp only [QResProof.size, πQ, LDQResProof.size]
  omega

/-- **Exponential `LD-Q-Res` Lower Bound on `LQParity_n` (Beyersdorff–Chew–Janota 2015):**
Any `LD-Q-Res` refutation `π` of `lqparityPCNF n` (`1 ≤ n`) translates via
`ldQRes_lqparity_to_qRes` into a `Q-Res` refutation of size `≤ 3 * π.size`, yielding
`3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)` under the AC0 parity depth/degree bound. -/
theorem ldQRes_lqparity_exp_lower_bound {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1)
    (π : LDQResProof (lqparityPCNF n)) :
    3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2) := by
  obtain ⟨πQ, hπQ_sz⟩ := ldQRes_lqparity_to_qRes hn π
  obtain ⟨hfals, hwf, hvc, _, hsize, heval⟩ :=
    qures_extracts_ac0_strategy (Φ := lqparityPCNF n) (n := n) (zVar := n)
      (rest := (List.range n).map fun i => (.exist, n + 1 + i)) rfl πQ.toQURes
  let C := decisionListToAC0 (extractQUResDecisionList n n πQ.toQURes)
  have hcomp : ∀ x ∈ wordsOfLen n, C.eval x = parityWord x := fun x hx => by
    rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
    exact lqparity_unique_winning_strategy hn _ hfals x hx
  have hdegC : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hdepth : C.depth ≤ 3 := (decisionListToAC0_spec _).2.2.1
    have hpow : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ 3 :=
      Nat.pow_le_pow_right (by omega) hdepth
    have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ 3 + 1 := by omega
    have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ 3 + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hlb := AC0ParityLowerBound.parity_ac0_lower_bound n ℓ hℓ C hwf hvc hcomp hdegC
  dsimp only [C] at hlb
  have hqu_sz : πQ.toQURes.size = πQ.size := rfl
  omega

/-- **Super-Polynomial `LD-Q-Res` Lower Bound on `LQParity_n`:**
No family of `LD-Q-Res` refutations of `lqparityPCNF n` has polynomial size `≤ A * (n + 2) ^ k`. -/
theorem ldQRes_lqparity_superpoly_lower_bound (A k : Nat)
    (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)) :
    ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k) := by
  intro hpoly
  let πQ : (n : Nat) → 1 ≤ n → QResProof (lqparityPCNF n) := fun n hn =>
    Classical.choose (ldQRes_lqparity_to_qRes hn (π n hn))
  have hπQ_sz : ∀ n (hn : 1 ≤ n), (πQ n hn).size ≤ 3 * (π n hn).size := fun n hn =>
    Classical.choose_spec (ldQRes_lqparity_to_qRes hn (π n hn))
  let C (n : Nat) : AC0Circuit :=
    match n with
    | 0 => { varCount := 0, gates := [.const false], output := 0 }
    | m + 1 => decisionListToAC0 (extractQUResDecisionList (m + 1) (m + 1) (πQ (m + 1) (Nat.succ_pos m)).toQURes)
  have hwf : ∀ n, (C n).WellFormed := by
    intro n; cases n with
    | zero =>
        refine ⟨Nat.zero_lt_one, fun i => ?_⟩
        rcases i with ⟨iv, hi⟩
        have hiv : iv = 0 := by change iv < 1 at hi; omega
        subst hiv; rfl
    | succ m => exact (decisionListToAC0_spec _).1
  have hvc : ∀ n, (C n).varCount = n := by
    intro n; cases n <;> rfl
  have hdepth : ∀ n, (C n).depth ≤ 3 := by
    intro n; cases n with
    | zero => exact Nat.zero_le 3
    | succ m => exact (decisionListToAC0_spec _).2.2.1
  have hsize : ∀ n, (C n).gates.length ≤ (6 * A + 2) * (n + 2) ^ (k + 1) := by
    intro n; cases n with
    | zero =>
        change 1 ≤ (6 * A + 2) * 2 ^ (k + 1)
        exact Nat.le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
        let N := m + 1
        obtain ⟨_, _, _, _, hsz, _⟩ :=
          qures_extracts_ac0_strategy (Φ := lqparityPCNF N) (n := N) (zVar := N)
            (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl
            (πQ N (Nat.succ_pos m)).toQURes
        have hp := hpoly N (Nat.succ_pos m)
        have hq := hπQ_sz N (Nat.succ_pos m)
        have hqu : (πQ N (Nat.succ_pos m)).toQURes.size = (πQ N (Nat.succ_pos m)).size := rfl
        have h6A : 6 * (π N (Nat.succ_pos m)).size ≤ 6 * A * (N + 2) ^ k := by
          have := Nat.mul_le_mul_left 6 hp; rwa [← Nat.mul_assoc] at this
        have hpow_ge1 : 1 ≤ (N + 2) ^ k := Nat.pow_pos (by omega)
        have hlin : 2 * N + 2 ≤ 2 * (N + 2) := by omega
        calc
          (C N).gates.length ≤ 2 * N + 2 * (πQ N (Nat.succ_pos m)).size + 2 := by
            simpa [hqu] using hsz
          _ ≤ 2 * N + 6 * (π N (Nat.succ_pos m)).size + 2 := by omega
          _ ≤ 2 * (N + 2) * (N + 2) ^ k + 6 * A * (N + 2) ^ (k + 1) := by
                have h1 : 2 * N + 2 ≤ 2 * (N + 2) * (N + 2) ^ k :=
                  Nat.le_trans hlin (Nat.le_mul_of_pos_right _ hpow_ge1)
                have h2 : 6 * A * (N + 2) ^ k ≤ 6 * A * (N + 2) ^ (k + 1) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
                omega
          _ = 2 * (N + 2) ^ (k + 1) + 6 * A * (N + 2) ^ (k + 1) := by
                rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm ((N + 2) ^ k) (N + 2)]
          _ = (6 * A + 2) * (N + 2) ^ (k + 1) := by rw [Nat.add_comm, ← Nat.add_mul]
  apply parity_not_in_AC0 3 (6 * A + 2) (k + 1) C hwf hvc hdepth hsize
  intro n x hx
  cases n with
  | zero =>
      obtain rfl : x = [] := (mem_wordsOfLen_iff 0 x).mp hx |> List.eq_nil_of_length_eq_zero
      rfl
  | succ m =>
      obtain ⟨hfals, _, _, _, _, heval⟩ :=
        qures_extracts_ac0_strategy (Φ := lqparityPCNF (m + 1)) (n := m + 1) (zVar := m + 1)
          (rest := (List.range (m + 1)).map fun i => (.exist, m + 2 + i)) rfl
          (πQ (m + 1) (Nat.succ_pos m)).toQURes
      rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
      exact lqparity_unique_winning_strategy (Nat.succ_pos m) _ hfals x hx

end PNP.QBFExpansionAndLDQResBounds
