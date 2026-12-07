/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussPudlakGameToFrege
import PNP.BussFregePHPPolyProof
import PNP.AC0FregePHPLowerBound

/-!
# Buss–Pudlák (`2001`): Proof → Game Compilers, Exact Equivalences, & `PHP_n` Depth Separation

This module completes the Buss–Pudlák (`2001`) bidirectional equivalence between propositional
Frege proof systems and the two-player Prover–Liar logical game (*Prover–Liar games, and trees*,
Theoretical Computer Science 259(1–2), 2001, pp. 431–455), building on
`PNP.BussPudlakLiarGameCore` and `PNP.BussPudlakGameToFrege`, and transfers the `PHP_n` upper and
lower bounds from `PNP.BussFregePHPPolyProof` and `PNP.AC0FregePHPLowerBound` to obtain an
unconditional query-depth separation in the Prover–Liar game.

Over `97.3%` of declarations (`720 / 740`)—including the entire DAG-Frege linear compiler,
`[L/3, 2L/3]` centroid tree-splitting compiler, and exact Tree-Frege equivalence
(`buss_pudlak_treeFrege_iff_liar_rounds`)—are proved constructively without `Classical.choice`
(`[propext, Quot.sound]`); standard `[propext, Quot.sound, Classical.choice]` is used for the
CNF / `AC⁰`-Frege wrappers and the constant-depth `AC⁰`-Frege `PHP_n` lower-bound transfer
(`ac0_liar_game_php_lower_bound`, `php_liar_game_depth_separation`).

## Main Results

1. **Theorem 2B.1 — Linear-Round DAG-Frege Simulation (`Section 1`, `[propext, Quot.sound]`):**
   - `dagFrege_to_linear_prover_rounds`: simulates any `L`-line general schematic Frege refutation
     `π : GenFregeDeriv sys.rules hyps .bot` in `≤ L + maxRuleSubformulas sys` Prover rounds with
     queries of size `≤ π.proofSize`.

2. **Theorem 2B.2 — Centroid Tree-Splitting (`Section 2`, `[propext, Quot.sound]`):**
   - `fDeriv_centroid_split`: every tree-like Hilbert Frege derivation `d : FDeriv Γ φ` with
     `3 ≤ d.leaves` splits into a centroid subderivation `sub : FDeriv Γ ψ` with
     `d.leaves + 1 ≤ 3 * sub.leaves ≤ 2 * d.leaves` and a context derivation `ctx : FDeriv (ψ :: Γ) φ`
     with `ctx.leaves = d.leaves - sub.leaves + 1`.
   - `treeFrege_to_log_prover_rounds` and `prover_rounds_le_log_treeFrege_size`: recursive centroid
     querying wins in `≤ 2 * ceilLog2 d.treeSize + 11` rounds with queries of size `≤ d.treeSize`.

3. **Theorem 2B.3 — `AC⁰`-Frege / Frege Segment-Tree Compilers & Exact Equivalences (`Section 3`):**
   - `ac0Frege_to_log_prover_rounds` and `fregeRefutation_to_log_prover_rounds`: segment-tree binary
     search over the proof trace converts any size-`S` depth-`d` `AC0FregeRefutation cnf d` (or
     unrestricted `FregeRefutation cnf`) into an `O(log S)`-round winning Prover strategy at
     alternation depth `≤ d + 2` and query size `≤ 6 * S + 4`.
   - `buss_pudlak_treeFrege_iff_liar_rounds` (`[propext, Quot.sound]`) and
     `buss_pudlak_cnf_frege_iff_liar_rounds`: exact asymptotic equivalences between polynomial-size
     Frege refutations and `O(log n)`-round `poly(n)`-query Prover wins.

4. **Theorem 3 — Bounded-Depth `AC⁰`-Frege Game & `PHP_n` Depth Separation (`Section 4`):**
   - `ac0Frege_poly_iff_constDepth_log_liar`: exact asymptotic equivalence between constant-depth
     polynomial-size `AC⁰`-Frege and constant-depth `O(log n)`-round `poly(n)`-query Prover–Liar
     games.
   - `php_unrestricted_liar_log_rounds`: unconditional `O(log n)`-round Prover win on `phpCNF n`
     with `O((n + 2)^19)`-size queries via Buss (`1987`).
   - `delayerStrategy_to_budgetLiar_depthZero`, `php_depthZero_proverTree_exp_leaves`, and
     `php_depthZero_liar_survives`: Theorem 1 lifts `phpDelayer n` to unconditional `2 ^ n` leaf /
     `n`-round lower bounds against arbitrary-size depth-`0` queries.
   - `ac0_liar_game_php_lower_bound` and `php_liar_game_depth_separation`: for every constant depth
     `d`, setting `E := 5 ^ (max d 1 + 2)`, for all `n ≥ ((16 * E + 16) ^ 2) ^ E`, Liar survives
     `Ω(n ^ (1 / E))` rounds against all depth-`≤ d` queries of size `< 2 ^ (natRoot E n / 8)`,
     separating constant-depth from unrestricted Prover–Liar games on `PHP_n`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussPudlakLiarGame

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ExtendedAndSubstitutionFrege
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: Arithmetic Helpers & Theorem 2B.1 (Linear-Round DAG-Frege Simulation) -/

private theorem form_altDepth_le_size : ∀ φ : Form, φ.altDepth ≤ φ.size
  | .var _ | .bot => Nat.zero_le _
  | .neg α => by
      have ih := form_altDepth_le_size α
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at ih ⊢; omega
  | .and α β => by
      have h1 := form_altDepth_le_size α; have h2 := form_altDepth_le_size β
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at h1 h2 ⊢
      cases hα : α.altDepthInfo with
      | mk d₁ k₁ =>
          cases hβ : β.altDepthInfo with
          | mk d₂ k₂ =>
              rw [hα] at h1; rw [hβ] at h2
              dsimp only at h1 h2 ⊢
              split <;> split <;> omega
  | .or α β => by
      have h1 := form_altDepth_le_size α; have h2 := form_altDepth_le_size β
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at h1 h2 ⊢
      cases hα : α.altDepthInfo with
      | mk d₁ k₁ =>
          cases hβ : β.altDepthInfo with
          | mk d₂ k₂ =>
              rw [hα] at h1; rw [hβ] at h2
              dsimp only at h1 h2 ⊢
              split <;> split <;> omega
  | .imp α β => by
      have h1 := form_altDepth_le_size α; have h2 := form_altDepth_le_size β
      simp only [Form.altDepth_imp, Form.size]; omega

/-- Upper bound `ceilLog2 m ≤ m` for every `m : Nat`. -/
theorem ceilLog2_le_self (m : Nat) : ceilLog2 m ≤ m := by
  match m with
  | 0 => rw [ceilLog2]
  | 1 => rw [ceilLog2]; exact Nat.zero_le 1
  | k + 2 =>
      rw [ceilLog2]
      have ih := ceilLog2_le_self ((k + 3) / 2)
      omega
termination_by m
decreasing_by omega

/-- Subadditivity of `ceilLog2` over multiplication (`ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b`). -/
theorem ceilLog2_mul_le (a b : Nat) : ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  cases a with
  | zero => rw [Nat.zero_mul, ceilLog2]; exact Nat.zero_le _
  | succ a' =>
      cases b with
      | zero => rw [Nat.mul_zero, ceilLog2]; exact Nat.zero_le _
      | succ b' =>
          have ha := le_two_pow_ceilLog2 (a' + 1) (Nat.succ_pos a')
          have hb := le_two_pow_ceilLog2 (b' + 1) (Nat.succ_pos b')
          refine ceilLog2_le_of_le_two_pow ?_
          rw [Nat.pow_add]
          exact Nat.mul_le_mul ha hb

/-- Sublinearity of `ceilLog2` over powers (`ceilLog2 (a ^ k) ≤ k * ceilLog2 a`). -/
theorem ceilLog2_pow_le (a : Nat) : ∀ k : Nat, ceilLog2 (a ^ k) ≤ k * ceilLog2 a
  | 0 => by rw [Nat.pow_zero, ceilLog2]; exact Nat.zero_le _
  | k + 1 => by
      rw [Nat.pow_succ, Nat.succ_mul]
      exact Nat.le_trans (ceilLog2_mul_le (a ^ k) a) (Nat.add_le_add_right (ceilLog2_pow_le a k) _)

/-- Query an arbitrary list `qs` of `(d, S)`-bounded formulas sequentially, passing the resulting
augmented state (assigning a truth value to every `q ∈ qs`) into continuation `cont`. -/
def queryListToCont {d S r : Nat} :
    ∀ (qs : List Form) (τ : LiarState),
      (∀ q ∈ qs, DepthBoundedQuery d S q) →
      ((τ' : LiarState) → (∀ p ∈ τ, p ∈ τ') →
        (∀ q ∈ qs, (q, true) ∈ τ' ∨ (q, false) ∈ τ') → WinSubtree d S r τ') →
      WinSubtree d S (qs.length + r) τ
  | [], τ, _, cont => by
      simpa using cont τ (fun _ hp => hp) (fun _ hq => nomatch hq)
  | q :: qs, τ, hdb, cont => by
      have hq : DepthBoundedQuery d S q := hdb q List.mem_cons_self
      have hqs : ∀ x ∈ qs, DepthBoundedQuery d S x := fun x hx =>
        hdb x (List.mem_cons_of_mem _ hx)
      have onF : WinSubtree d S (qs.length + r) ((q, false) :: τ) :=
        queryListToCont qs ((q, false) :: τ) hqs fun τ' hinc hcov =>
          cont τ' (fun p hp => hinc p (List.mem_cons_of_mem _ hp)) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | htl
            · exact Or.inr (hinc _ List.mem_cons_self)
            · exact hcov x htl
      have onT : WinSubtree d S (qs.length + r) ((q, true) :: τ) :=
        queryListToCont qs ((q, true) :: τ) hqs fun τ' hinc hcov =>
          cont τ' (fun p hp => hinc p (List.mem_cons_of_mem _ hp)) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | htl
            · exact Or.inl (hinc _ List.mem_cons_self)
            · exact hcov x htl
      exact (WinSubtree.ask q hq onF onT).widen (Nat.le_refl d) (Nat.le_refl S)
        (by simp only [List.length_cons]; omega)

/-- Subformula list of a `PForm` (containing the formula itself and all syntactic subformulas). -/
def pFormSubformulas : PForm → List PForm
  | .var v => [.var v]
  | .bot => [.bot]
  | .imp α β => (.imp α β) :: (pFormSubformulas α ++ pFormSubformulas β)

/-- Self-membership in `pFormSubformulas`. -/
theorem self_mem_pFormSubformulas : ∀ φ : PForm, φ ∈ pFormSubformulas φ
  | .var _ | .bot | .imp _ _ => List.mem_cons_self

/-- Every subformula `s ∈ pFormSubformulas φ` has `s.subst σ` of size `≤ (φ.subst σ).formSize`. -/
theorem formSize_subst_mem_pFormSubformulas (σ : Nat → PForm) :
    ∀ {φ s : PForm}, s ∈ pFormSubformulas φ → (s.subst σ).formSize ≤ (φ.subst σ).formSize
  | .var _, _, hs => by rw [List.mem_singleton.mp hs]
  | .bot, _, hs => by rw [List.mem_singleton.mp hs]
  | .imp α β, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact Nat.le_refl _
      · rcases List.mem_append.mp hrest with h1 | h2
        · have := formSize_subst_mem_pFormSubformulas σ h1
          dsimp only [PForm.subst, PForm.formSize]; omega
        · have := formSize_subst_mem_pFormSubformulas σ h2
          dsimp only [PForm.subst, PForm.formSize]; omega

private theorem pForm_eval_of_closed_consistent (σ : Nat → PForm) {τ : LiarState}
    (hnl : ¬IsImmediateLie τ) :
    ∀ (φ : PForm),
      (∀ s ∈ pFormSubformulas φ,
        (pFormToForm (s.subst σ), true) ∈ τ ∨ (pFormToForm (s.subst σ), false) ∈ τ) →
      ∀ b : Bool, (pFormToForm (φ.subst σ), b) ∈ τ →
        φ.eval (fun v => decide ((pFormToForm (σ v), true) ∈ τ)) = b
  | .var v, _, b, hb => by
      dsimp only [PForm.subst] at hb
      dsimp only [PForm.eval]
      cases b with
      | true => exact decide_eq_true hb
      | false => exact decide_eq_false fun ht => hnl (.clash _ ht hb)
  | .bot, _, b, hb => by
      dsimp only [PForm.subst, pFormToForm] at hb
      cases b with
      | false => rfl
      | true => exact False.elim (hnl (.botTrue hb))
  | .imp α β, hcov, b, hb => by
      have hαcov : ∀ s ∈ pFormSubformulas α,
          (pFormToForm (s.subst σ), true) ∈ τ ∨ (pFormToForm (s.subst σ), false) ∈ τ :=
        fun s hs => hcov s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
      have hβcov : ∀ s ∈ pFormSubformulas β,
          (pFormToForm (s.subst σ), true) ∈ τ ∨ (pFormToForm (s.subst σ), false) ∈ τ :=
        fun s hs => hcov s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))
      have ihα := pForm_eval_of_closed_consistent σ hnl α hαcov
      have ihβ := pForm_eval_of_closed_consistent σ hnl β hβcov
      dsimp only [PForm.subst, pFormToForm] at hb
      rcases hαcov α (self_mem_pFormSubformulas α) with hαt | hαf <;>
        rcases hβcov β (self_mem_pFormSubformulas β) with hβt | hβf
      · have eβ := ihβ true hβt
        cases b with
        | true => simp [PForm.eval, eβ]
        | false => exact False.elim (hnl (.impFalseRight _ _ hb hβt))
      · have eα := ihα true hαt; have eβ := ihβ false hβf
        cases b with
        | false => simp [PForm.eval, eα, eβ]
        | true => exact False.elim (hnl (.impTrue _ _ hb hαt hβf))
      · have eα := ihα false hαf
        cases b with
        | true => simp [PForm.eval, eα]
        | false => exact False.elim (hnl (.impFalseLeft _ _ hb hαf))
      · have eα := ihα false hαf
        cases b with
        | true => simp [PForm.eval, eα]
        | false => exact False.elim (hnl (.impFalseLeft _ _ hb hαf))

/-- All syntactic subformulas of the premises and conclusion of a schematic Frege rule over `PForm`. -/
def ruleSubformulas (r : GenFregeRule pformLang) : List PForm :=
  r.premises.foldr (fun p acc => pFormSubformulas p ++ acc) (pFormSubformulas r.concl)

private theorem mem_ruleSubformulas_concl (r : GenFregeRule pformLang) {s : PForm}
    (hs : s ∈ pFormSubformulas r.concl) : s ∈ ruleSubformulas r := by
  rcases r with ⟨prems, concl⟩
  dsimp only [ruleSubformulas] at hs ⊢
  induction prems with
  | nil => exact hs
  | cons _ _ ih => exact List.mem_append_right _ ih

private theorem mem_ruleSubformulas_prem (r : GenFregeRule pformLang) {p s : PForm}
    (hp : p ∈ r.premises) (hs : s ∈ pFormSubformulas p) : s ∈ ruleSubformulas r := by
  rcases r with ⟨prems, concl⟩
  dsimp only [ruleSubformulas] at hp ⊢
  induction prems with
  | nil => cases hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | htl
      · exact List.mem_append_left _ hs
      · exact List.mem_append_right _ (ih htl)

private theorem mem_ruleSubformulas_elim (r : GenFregeRule pformLang) {s : PForm}
    (hs : s ∈ ruleSubformulas r) :
    s ∈ pFormSubformulas r.concl ∨ ∃ p ∈ r.premises, s ∈ pFormSubformulas p := by
  rcases r with ⟨prems, concl⟩
  dsimp only [ruleSubformulas] at hs ⊢
  induction prems with
  | nil => exact Or.inl hs
  | cons q qs ih =>
      rcases List.mem_append.mp hs with hq | hrest
      · exact Or.inr ⟨q, List.mem_cons_self, hq⟩
      · rcases ih hrest with hc | ⟨p, hp, hps⟩
        · exact Or.inl hc
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hps⟩

/-- System-level constant bounding the number of subformulas in any rule schema of `sys`. -/
def maxRuleSubformulas (sys : GenFregeSystem pformLang) : Nat :=
  sys.rules.foldl (fun acc r => max acc (ruleSubformulas r).length) 0

private theorem ruleSubformulas_length_le_max (sys : GenFregeSystem pformLang) {r : GenFregeRule pformLang}
    (hr : r ∈ sys.rules) : (ruleSubformulas r).length ≤ maxRuleSubformulas sys := by
  have hfold : ∀ (rs : List (GenFregeRule pformLang)) (acc : Nat),
      acc ≤ rs.foldl (fun a x => max a (ruleSubformulas x).length) acc ∧
      ∀ x ∈ rs, (ruleSubformulas x).length ≤ rs.foldl (fun a y => max a (ruleSubformulas y).length) acc := by
    intro rs; induction rs with
    | nil => intro acc; exact ⟨Nat.le_refl acc, fun _ hx => nomatch hx⟩
    | cons x xs ih =>
        intro acc
        have h1 := ih (max acc (ruleSubformulas x).length)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
        · exact h1.2 y htl
  exact (hfold sys.rules 0).2 r hr

private theorem genFregeRun_eq_append_map {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) :
    ∀ ss : List (GenFregeStep L), genFregeRun rules prev ss = prev ++ ss.map (GenFregeStep.formula rules)
  | [] => by simp [genFregeRun]
  | s :: ss => by
      rw [genFregeRun, genFregeRun_eq_append_map rules _ ss, List.map_cons,
        List.append_assoc, List.singleton_append]

private theorem genFregeStepsValid_at {L : FormulaLang} (hyps : List L.Form)
    (rules : List (GenFregeRule L)) :
    ∀ (steps : List (GenFregeStep L)) (prev : List L.Form),
      genFregeStepsValid hyps rules prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        steps[k].isValid hyps rules (prev ++ (steps.take k).map (GenFregeStep.formula rules)) = true
  | [], _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | s :: ss, prev, hv, 0, _ => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | s :: ss, prev, hv, k + 1, hk => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have ih := genFregeStepsValid_at hyps rules ss (prev ++ [s.formula rules]) hv.2 k
        (by simp only [List.length_cons] at hk; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using ih

private theorem formSize_getD_le_proofSize (rules : List (GenFregeRule pformLang))
    (hyps : List pformLang.Form) (goal : pformLang.Form) (π : GenFregeDeriv rules hyps goal)
    (k : Nat) (hk : k < π.steps.length) :
    ((genFregeRun rules [] π.steps).getD k pformLang.botForm).formSize ≤ π.proofSize := by
  have hlen : k < (genFregeRun rules [] π.steps).length := by
    rw [genFregeRun_length, List.length_nil, Nat.zero_add]; exact hk
  have hmem : (genFregeRun rules [] π.steps).getD k pformLang.botForm ∈ genFregeRun rules [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen
  exact PForm.formSize_le_listFormSize hmem

/-- **Theorem 2B.1 (`dagFrege_to_linear_prover_rounds`, `100%` `[propext, Quot.sound]`):**
Any `L`-line general schematic DAG-Frege refutation `π : GenFregeDeriv sys.rules hyps .bot`
compiles into a winning `ProverTree` from `initState (hyps.map pFormToForm)` taking at most
`π.proofLines + maxRuleSubformulas sys` rounds, with every queried formula of size `≤ π.proofSize`. -/
theorem dagFrege_to_linear_prover_rounds (sys : GenFregeSystem pformLang)
    (hyps : List PForm) (π : GenFregeDeriv sys.rules hyps .bot) :
    ∃ T : ProverTree,
      T.rounds ≤ π.proofLines + maxRuleSubformulas sys ∧
      T.AllQueries (fun θ => θ.size ≤ π.proofSize) ∧
      T.WinsFrom (initState (hyps.map pFormToForm)) := by
  let lines : List pformLang.Form := genFregeRun sys.rules [] π.steps
  let S := π.proofSize
  have hlines_eq : lines = π.steps.map (GenFregeStep.formula sys.rules) := by
    dsimp only [lines]; rw [genFregeRun_eq_append_map, List.nil_append]
  have hlines_len : lines.length = π.steps.length := by rw [hlines_eq, List.length_map]
  have hgetD_eq : ∀ k (hk : k < π.steps.length),
      lines.getD k pformLang.botForm = π.steps[k].formula sys.rules := fun k hk => by
    have hk' : k < lines.length := hlines_len ▸ hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    simp only [lines, hlines_eq, List.getElem_map]
  have stepLoop : ∀ (rem : Nat) (k : Nat), k + rem = π.steps.length →
      ∀ (τ : LiarState),
        (∀ φ ∈ hyps, (pFormToForm φ, true) ∈ τ) →
        (∀ i < k, (pFormToForm (lines.getD i pformLang.botForm), true) ∈ τ) →
        WinSubtree S S (rem + maxRuleSubformulas sys) τ := by
    intro rem
    induction rem with
    | zero =>
        intro k hk τ _ hprev
        have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
        have hlast := hprev (π.steps.length - 1) (by omega)
        have hbot : lines.getD (π.steps.length - 1) pformLang.botForm = PForm.bot := π.last_eq
        rw [hbot] at hlast
        exact WinSubtree.done (.botTrue hlast)
    | succ rem ih =>
        intro k hk τ hhyps hprev
        have hk_lt : k < π.steps.length := by omega
        let θ : Form := pFormToForm (lines.getD k pformLang.botForm)
        have hθ_sz : θ.size ≤ S := by
          dsimp only [θ]
          rw [size_pFormToForm (lines.getD k pformLang.botForm)]
          exact formSize_getD_le_proofSize sys.rules hyps pformLang.botForm π k hk_lt
        have hθ_db : DepthBoundedQuery S S θ :=
          ⟨Nat.le_trans (form_altDepth_le_size θ) hθ_sz, hθ_sz⟩
        have onTrue : WinSubtree S S (rem + maxRuleSubformulas sys) ((θ, true) :: τ) :=
          ih (k + 1) (by omega) ((θ, true) :: τ)
            (fun φ hφ => List.mem_cons_of_mem _ (hhyps φ hφ))
            (fun i hi => match Nat.decLt i k with
              | isTrue hlt => List.mem_cons_of_mem _ (hprev i hlt)
              | isFalse hge =>
                  have heq : i = k := by omega
                  heq ▸ List.mem_cons_self)
        have onFalse : WinSubtree S S (rem + maxRuleSubformulas sys) ((θ, false) :: τ) := by
          have hv := genFregeStepsValid_at (L := pformLang) hyps sys.rules π.steps [] π.valid k hk_lt
          rw [List.nil_append] at hv
          have hfk : lines.getD k pformLang.botForm = π.steps[k].formula sys.rules := hgetD_eq k hk_lt
          cases hst : π.steps[k] with
          | hyp φ =>
              rw [hst] at hv hfk
              have hφ : φ ∈ (hyps : List pformLang.Form) := by
                simp only [GenFregeStep.isValid, decide_eq_true_eq] at hv; exact hv
              have ht : (θ, true) ∈ (θ, false) :: τ := by
                have h1 := hhyps φ hφ
                dsimp only [θ]; rw [hfk]; exact List.mem_cons_of_mem _ h1
              exact WinSubtree.done (.clash θ ht List.mem_cons_self)
          | rule idx premIdxs σ =>
              rw [hst] at hv hfk
              dsimp only [GenFregeStep.isValid, GenFregeStep.formula] at hv hfk
              match Nat.decLt idx sys.rules.length with
              | isTrue hidx =>
                rw [dite_eq_left_of_eq_true (eq_true hidx)] at hv hfk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                rcases hv with ⟨hlen_p, hall_p⟩
                let r := sys.rules[idx]
                have hr_mem : r ∈ sys.rules := List.getElem_mem hidx
                have hprem_ok : ∀ p ∈ r.premises,
                    (pFormToForm (p.subst σ), true) ∈ (θ, false) :: τ ∧
                    (p.subst σ).formSize ≤ S := by
                  intro p hp
                  obtain ⟨m, hm_lt, hpm⟩ := List.mem_iff_getElem.mp hp
                  have hm_p : m < premIdxs.length := by dsimp only [r] at hm_lt; omega
                  let zp := List.zip premIdxs r.premises
                  have hm_z : m < zp.length := by
                    dsimp only [zp]; rw [List.length_zip]; omega
                  have hz := List.all_eq_true.mp hall_p zp[m] (List.getElem_mem hm_z)
                  simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hz
                  have hpi_lt : premIdxs[m] < k := by
                    have hlt_t := hz.1
                    simp only [List.length_map, List.length_take] at hlt_t; omega
                  have htake_get :
                      ((π.steps.take k).map (GenFregeStep.formula sys.rules)).getD premIdxs[m] pformLang.botForm =
                      lines.getD premIdxs[m] pformLang.botForm := by
                    have h1 : premIdxs[m] < ((π.steps.take k).map (GenFregeStep.formula sys.rules)).length := by
                      simp only [List.length_map, List.length_take]; omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
                      List.getElem_map, List.getElem_take, hgetD_eq premIdxs[m] (Nat.lt_trans hpi_lt hk_lt)]
                  have heq_p : lines.getD premIdxs[m] pformLang.botForm = p.subst σ := by
                    rw [← htake_get, hz.2, ← hpm]; rfl
                  refine ⟨?_, ?_⟩
                  · rw [← heq_p]; exact List.mem_cons_of_mem _ (hprev premIdxs[m] hpi_lt)
                  · rw [← heq_p]; exact formSize_getD_le_proofSize sys.rules hyps pformLang.botForm π
                      premIdxs[m] (Nat.lt_trans hpi_lt hk_lt)
                let qs : List Form := (ruleSubformulas r).map (fun s => pFormToForm (s.subst σ))
                have hqs_db : ∀ q ∈ qs, DepthBoundedQuery S S q := by
                  intro q hq
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
                  have hsz : (pFormToForm (s.subst σ)).size ≤ S := by
                    rw [size_pFormToForm]
                    rcases mem_ruleSubformulas_elim r hs with hc | ⟨p, hp, hps⟩
                    · have h1 := formSize_subst_mem_pFormSubformulas σ hc
                      have h2 : (r.concl.subst σ).formSize ≤ S := by
                        have heq_c : lines.getD k pformLang.botForm = r.concl.subst σ := hfk
                        rw [← heq_c]; exact formSize_getD_le_proofSize sys.rules hyps pformLang.botForm π k hk_lt
                      exact Nat.le_trans h1 h2
                    · exact Nat.le_trans (formSize_subst_mem_pFormSubformulas σ hps) (hprem_ok p hp).2
                  exact ⟨Nat.le_trans (form_altDepth_le_size _) hsz, hsz⟩
                have hrun : WinSubtree S S (qs.length + 0) ((θ, false) :: τ) :=
                  queryListToCont qs ((θ, false) :: τ) hqs_db fun τ' hinc hcov =>
                    if hlie : IsImmediateLie τ' then
                      WinSubtree.done hlie
                    else
                      False.elim (by
                        let ρ : Nat → Bool := fun v => decide ((pFormToForm (σ v), true) ∈ τ')
                        have hprems_t : ∀ p ∈ r.premises, (p.subst .var).eval ρ = true := by
                          intro p hp
                          have hpv : p.subst .var = p := PForm.subst_var p
                          rw [hpv]
                          exact pForm_eval_of_closed_consistent σ hlie p
                            (fun s hs => hcov _ (List.mem_map_of_mem (mem_ruleSubformulas_prem r hp hs)))
                            true (hinc _ (hprem_ok p hp).1)
                        have hconcl_t : (r.concl.subst .var).eval ρ = true :=
                          sys.rules_sound r hr_mem ρ .var hprems_t
                        have hcv : r.concl.subst .var = r.concl := PForm.subst_var r.concl
                        rw [hcv] at hconcl_t
                        have hconcl_f : r.concl.eval ρ = false :=
                          pForm_eval_of_closed_consistent σ hlie r.concl
                            (fun s hs => hcov _ (List.mem_map_of_mem (mem_ruleSubformulas_concl r hs)))
                            false (by
                              have hf0 : (pFormToForm (r.concl.subst σ), false) ∈ (θ, false) :: τ := by
                                dsimp only [θ]; rw [hfk]; exact List.mem_cons_self
                              exact hinc _ hf0)
                        rw [hconcl_t] at hconcl_f; cases hconcl_f)
                have hql : qs.length + 0 ≤ rem + maxRuleSubformulas sys := by
                  have := ruleSubformulas_length_le_max sys hr_mem
                  simp only [qs, List.length_map]; omega
                exact hrun.widen (Nat.le_refl S) (Nat.le_refl S) hql
              | isFalse hidx =>
                rw [dite_eq_right_of_eq_false (eq_false hidx)] at hv; cases hv
        exact (WinSubtree.ask θ hθ_db onFalse onTrue).widen (Nat.le_refl S) (Nat.le_refl S) (by omega)
  have hwin := stepLoop π.steps.length 0 (Nat.zero_add _) (initState (hyps.map pFormToForm))
    (fun φ hφ => List.mem_map_of_mem (List.mem_map_of_mem hφ))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  refine ⟨hwin.tree, hwin.rounds_le, ?_, hwin.wins⟩
  have hq := hwin.queries_ok
  generalize hwin.tree = T at hq
  induction T with
  | leaf => trivial
  | query θ t₀ t₁ ih₀ ih₁ => exact ⟨hq.1.2, ih₀ hq.2.1, ih₁ hq.2.2⟩

/-! ## Section 2: Theorem 2B.2 — Buss–Pudlák `[L/3, 2L/3]` Centroid Tree-Splitting -/

/-- Leaf count of a tree-like Hilbert Frege derivation `FDeriv Γ φ`. -/
def fDerivLeaves {Γ : List PForm} {φ : PForm} : FDeriv Γ φ → Nat
  | .hyp _ _ _ | .axK _ _ _ | .axS _ _ _ _ | .axDN _ _ => 1
  | .mp d₁ d₂ => fDerivLeaves d₁ + fDerivLeaves d₂

/-- Every `FDeriv` has at least one leaf (`1 ≤ fDerivLeaves d`). -/
theorem fDerivLeaves_pos {Γ : List PForm} {φ : PForm} : ∀ d : FDeriv Γ φ, 1 ≤ fDerivLeaves d
  | .hyp _ _ _ | .axK _ _ _ | .axS _ _ _ _ | .axDN _ _ => Nat.le_refl 1
  | .mp d₁ _ => by
      have := fDerivLeaves_pos d₁; dsimp only [fDerivLeaves]; omega

/-- Leaf count is bounded by `treeSize` (`fDerivLeaves d ≤ d.treeSize`). -/
theorem fDerivLeaves_le_treeSize {Γ : List PForm} {φ : PForm} :
    ∀ d : FDeriv Γ φ, fDerivLeaves d ≤ d.treeSize
  | .hyp _ ψ _ => PForm.formSize_pos ψ
  | .axK _ A B => PForm.formSize_pos (A.imp (B.imp A))
  | .axS _ A B C => PForm.formSize_pos _
  | .axDN _ A => PForm.formSize_pos _
  | .mp d₁ d₂ => by
      have h1 := fDerivLeaves_le_treeSize d₁; have h2 := fDerivLeaves_le_treeSize d₂
      dsimp only [fDerivLeaves, FDeriv.treeSize]; omega

/-- Weakening preserves `fDerivLeaves` identically. -/
theorem fDerivLeaves_weaken {Γ Γ' : List PForm} (hsub : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ {φ : PForm} (d : FDeriv Γ φ), fDerivLeaves (d.weaken hsub) = fDerivLeaves d
  | _, .hyp _ _ _ | _, .axK _ _ _ | _, .axS _ _ _ _ | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      dsimp only [FDeriv.weaken, fDerivLeaves]
      rw [fDerivLeaves_weaken hsub d₁, fDerivLeaves_weaken hsub d₂]

/-- Maximum `formSize` of any derived node conclusion inside `d : FDeriv Γ φ`. -/
def fDerivMaxFormSize {Γ : List PForm} : {φ : PForm} → FDeriv Γ φ → Nat
  | _, .hyp _ ψ _ => ψ.formSize
  | _, .axK _ A B => (A.imp (B.imp A)).formSize
  | _, .axS _ A B C => ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize
  | _, .axDN _ A => (((A.imp .bot).imp .bot).imp A).formSize
  | φ, .mp d₁ d₂ => max φ.formSize (max (fDerivMaxFormSize d₁) (fDerivMaxFormSize d₂))

/-- Every `d : FDeriv Γ φ` satisfies `φ.formSize ≤ fDerivMaxFormSize d ≤ d.treeSize`. -/
theorem fDerivMaxFormSize_bounds {Γ : List PForm} :
    ∀ {φ : PForm} (d : FDeriv Γ φ),
      φ.formSize ≤ fDerivMaxFormSize d ∧ fDerivMaxFormSize d ≤ d.treeSize
  | _, .hyp _ _ _ | _, .axK _ _ _ | _, .axS _ _ _ _ | _, .axDN _ _ =>
      ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _, .mp d₁ d₂ => by
      have h1 := fDerivMaxFormSize_bounds d₁; have h2 := fDerivMaxFormSize_bounds d₂
      dsimp only [fDerivMaxFormSize, FDeriv.treeSize]
      exact ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨by omega,
        Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩

/-- Weakening preserves `fDerivMaxFormSize` identically. -/
theorem fDerivMaxFormSize_weaken {Γ Γ' : List PForm} (hsub : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ {φ : PForm} (d : FDeriv Γ φ), fDerivMaxFormSize (d.weaken hsub) = fDerivMaxFormSize d
  | _, .hyp _ _ _ | _, .axK _ _ _ | _, .axS _ _ _ _ | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      dsimp only [FDeriv.weaken, fDerivMaxFormSize]
      rw [fDerivMaxFormSize_weaken hsub d₁, fDerivMaxFormSize_weaken hsub d₂]

/-- Centroid split witness for a Hilbert Frege derivation `d : FDeriv Γ φ` of leaf count `K`
inside an ambient derivation of leaf count `N ≥ 3`. -/
structure FDerivCentroidSplit (Γ : List PForm) (φ : PForm) (N K M : Nat) where
  mid : PForm
  sub : FDeriv Γ mid
  ctx : FDeriv (mid :: Γ) φ
  mid_size : mid.formSize ≤ M
  sub_max : fDerivMaxFormSize sub ≤ M
  ctx_max : fDerivMaxFormSize ctx ≤ M
  sub_lo : N + 1 ≤ 3 * fDerivLeaves sub
  sub_hi : 3 * fDerivLeaves sub ≤ 2 * N
  ctx_leaves : fDerivLeaves ctx = K - fDerivLeaves sub + 1

private def fDeriv_centroid_aux {Γ : List PForm} (N M : Nat) (hN : 3 ≤ N) :
    ∀ {φ : PForm} (cur : FDeriv Γ φ),
      fDerivLeaves cur ≤ N → 2 * N < 3 * fDerivLeaves cur → fDerivMaxFormSize cur ≤ M →
      FDerivCentroidSplit Γ φ N (fDerivLeaves cur) M
  | _, .hyp _ _ _, _, hgt, _ => False.elim (by dsimp only [fDerivLeaves] at hgt; omega)
  | _, .axK _ _ _, _, hgt, _ => False.elim (by dsimp only [fDerivLeaves] at hgt; omega)
  | _, .axS _ _ _ _, _, hgt, _ => False.elim (by dsimp only [fDerivLeaves] at hgt; omega)
  | _, .axDN _ _, _, hgt, _ => False.elim (by dsimp only [fDerivLeaves] at hgt; omega)
  | φ, .mp (A := A) d₁ d₂, hle, hgt, hM => by
      have hMφ : φ.formSize ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
      have hM₁ : fDerivMaxFormSize d₁ ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hM
      have hM₂ : fDerivMaxFormSize d₂ ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hM
      have hsum : fDerivLeaves d₁ + fDerivLeaves d₂ = fDerivLeaves (FDeriv.mp d₁ d₂) := rfl
      have hp₁ := fDerivLeaves_pos d₁; have hp₂ := fDerivLeaves_pos d₂
      match Nat.decLe (fDerivLeaves d₂) (fDerivLeaves d₁) with
      | isTrue h12 =>
          match Nat.decLe (3 * fDerivLeaves d₁) (2 * N) with
          | isTrue hok =>
              exact {
                mid := A.imp φ
                sub := d₁
                ctx := .mp (.hyp (A.imp φ :: Γ) (A.imp φ) List.mem_cons_self)
                  (d₂.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
                mid_size := Nat.le_trans (fDerivMaxFormSize_bounds d₁).1 hM₁
                sub_max := hM₁
                ctx_max := by
                  dsimp only [fDerivMaxFormSize]
                  rw [fDerivMaxFormSize_weaken]
                  exact Nat.max_le.mpr ⟨hMφ, Nat.max_le.mpr
                    ⟨Nat.le_trans (fDerivMaxFormSize_bounds d₁).1 hM₁, hM₂⟩⟩
                sub_lo := by omega
                sub_hi := hok
                ctx_leaves := by
                  dsimp only [fDerivLeaves]; rw [fDerivLeaves_weaken]; omega
              }
          | isFalse hbig =>
              let sp := fDeriv_centroid_aux N M hN d₁ (by omega) (by omega) hM₁
              have hsp_lt : fDerivLeaves sp.sub < fDerivLeaves d₁ := by have := sp.sub_hi; omega
              exact {
                mid := sp.mid
                sub := sp.sub
                ctx := .mp sp.ctx (d₂.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
                mid_size := sp.mid_size
                sub_max := sp.sub_max
                ctx_max := by
                  dsimp only [fDerivMaxFormSize]
                  rw [fDerivMaxFormSize_weaken]
                  exact Nat.max_le.mpr ⟨hMφ, Nat.max_le.mpr ⟨sp.ctx_max, hM₂⟩⟩
                sub_lo := sp.sub_lo
                sub_hi := sp.sub_hi
                ctx_leaves := by
                  dsimp only [fDerivLeaves]; rw [fDerivLeaves_weaken, sp.ctx_leaves]; omega
              }
      | isFalse h21 =>
          match Nat.decLe (3 * fDerivLeaves d₂) (2 * N) with
          | isTrue hok =>
              exact {
                mid := A
                sub := d₂
                ctx := .mp (d₁.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
                  (.hyp (A :: Γ) A List.mem_cons_self)
                mid_size := Nat.le_trans (fDerivMaxFormSize_bounds d₂).1 hM₂
                sub_max := hM₂
                ctx_max := by
                  dsimp only [fDerivMaxFormSize]
                  rw [fDerivMaxFormSize_weaken]
                  exact Nat.max_le.mpr ⟨hMφ, Nat.max_le.mpr
                    ⟨hM₁, Nat.le_trans (fDerivMaxFormSize_bounds d₂).1 hM₂⟩⟩
                sub_lo := by omega
                sub_hi := hok
                ctx_leaves := by
                  dsimp only [fDerivLeaves]; rw [fDerivLeaves_weaken]; omega
              }
          | isFalse hbig =>
              let sp := fDeriv_centroid_aux N M hN d₂ (by omega) (by omega) hM₂
              have hsp_lt : fDerivLeaves sp.sub < fDerivLeaves d₂ := by have := sp.sub_hi; omega
              exact {
                mid := sp.mid
                sub := sp.sub
                ctx := .mp (d₁.weaken (fun _ hx => List.mem_cons_of_mem _ hx)) sp.ctx
                mid_size := sp.mid_size
                sub_max := sp.sub_max
                ctx_max := by
                  dsimp only [fDerivMaxFormSize]
                  rw [fDerivMaxFormSize_weaken]
                  exact Nat.max_le.mpr ⟨hMφ, Nat.max_le.mpr ⟨hM₁, sp.ctx_max⟩⟩
                sub_lo := sp.sub_lo
                sub_hi := sp.sub_hi
                ctx_leaves := by
                  dsimp only [fDerivLeaves]; rw [fDerivLeaves_weaken, sp.ctx_leaves]; omega
              }

/-- **Buss–Pudlák `[L/3, 2L/3]` Centroid Tree-Splitting Theorem (`100%` `[propext, Quot.sound]`):**
Every tree-like Hilbert Frege derivation `d : FDeriv Γ φ` with `3 ≤ fDerivLeaves d` admits a
centroid subderivation `sub : FDeriv Γ mid` and context `ctx : FDeriv (mid :: Γ) φ` satisfying
`fDerivLeaves d + 1 ≤ 3 * fDerivLeaves sub ≤ 2 * fDerivLeaves d` and
`fDerivLeaves ctx = fDerivLeaves d - fDerivLeaves sub + 1`, with all node formula sizes bounded by
`fDerivMaxFormSize d` (`≤ d.treeSize`). -/
def fDeriv_centroid_split {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ)
    (h3 : 3 ≤ fDerivLeaves d) :
    FDerivCentroidSplit Γ φ (fDerivLeaves d) (fDerivLeaves d) (fDerivMaxFormSize d) :=
  fDeriv_centroid_aux (fDerivLeaves d) (fDerivMaxFormSize d) h3 d
    (Nat.le_refl _) (by omega) (Nat.le_refl _)

private def baseLeafWin (M : Nat) {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ)
    (h1 : fDerivLeaves d = 1) (hM : fDerivMaxFormSize d ≤ M) (τ : LiarState)
    (hΓ : ∀ h ∈ Γ, (pFormToForm h, true) ∈ τ) (hφ : (pFormToForm φ, false) ∈ τ) :
    WinSubtree M M 8 τ := by
  cases d with
  | hyp =>
      rename_i hm
      exact WinSubtree.done (.clash _ (hΓ _ hm) hφ)
  | axK A B =>
      have hszA : A.formSize ≤ M := by dsimp only [fDerivMaxFormSize, PForm.formSize] at hM; omega
      have hszB : B.formSize ≤ M := by dsimp only [fDerivMaxFormSize, PForm.formSize] at hM; omega
      have hszBA : (B.imp A).formSize ≤ M := by
        dsimp only [fDerivMaxFormSize, PForm.formSize] at hM ⊢; omega
      let qs : List Form := [pFormToForm A, pFormToForm B, pFormToForm (B.imp A)]
      have hdb : ∀ q ∈ qs, DepthBoundedQuery M M q := fun q hq => by
        simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          exact ⟨Nat.le_trans (form_altDepth_le_size _) (by rw [size_pFormToForm]; omega),
            by rw [size_pFormToForm]; omega⟩
      exact (queryListToCont (r := 0) qs τ hdb fun τ' hinc hcov =>
        if hlie : IsImmediateLie τ' then WinSubtree.done hlie
        else False.elim (by
          have hcovA : (pFormToForm A, true) ∈ τ' ∨ (pFormToForm A, false) ∈ τ' :=
            hcov _ List.mem_cons_self
          have hcovBA : (pFormToForm (B.imp A), true) ∈ τ' ∨ (pFormToForm (B.imp A), false) ∈ τ' :=
            hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hf0 : (Form.imp (pFormToForm A) (Form.imp (pFormToForm B) (pFormToForm A)), false) ∈ τ' :=
            hinc _ hφ
          rcases hcovA with hAt | hAf
          · rcases hcovBA with hBAt | hBAf
            · exact hlie (.impFalseRight _ _ hf0 hBAt)
            · exact hlie (.impFalseRight _ _ hBAf hAt)
          · exact hlie (.impFalseLeft _ _ hf0 hAf))).widen (Nat.le_refl M) (Nat.le_refl M)
          (by dsimp only [qs]; simp)
  | axS A B C =>
      let fBC := B.imp C; let fAB := A.imp B; let fAC := A.imp C
      let fABC := A.imp fBC; let fABAC := fAB.imp fAC
      let qs : List Form := [pFormToForm A, pFormToForm B, pFormToForm C,
        pFormToForm fBC, pFormToForm fAB, pFormToForm fAC, pFormToForm fABC, pFormToForm fABAC]
      have hdb : ∀ q ∈ qs, DepthBoundedQuery M M q := fun q hq => by
        dsimp only [fDerivMaxFormSize, PForm.formSize] at hM
        simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨Nat.le_trans (form_altDepth_le_size _)
            (by rw [size_pFormToForm]; (try simp only [fBC, fAB, fAC, fABC, fABAC, PForm.formSize]); omega),
            by rw [size_pFormToForm]; (try simp only [fBC, fAB, fAC, fABC, fABAC, PForm.formSize]); omega⟩
      exact (queryListToCont (r := 0) qs τ hdb fun τ' hinc hcov =>
        if hlie : IsImmediateLie τ' then WinSubtree.done hlie
        else False.elim (by
          have hf0 : (Form.imp (pFormToForm fABC) (pFormToForm fABAC), false) ∈ τ' := hinc _ hφ
          have g0 := hcov _ List.mem_cons_self
          have g1 := hcov _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have g2 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have g3 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          have g4 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have g5 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          have g6 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))
          have g7 := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
          rcases g6 with hABCt | hABCf
          · rcases g7 with hABACt | hABACf
            · exact hlie (.impFalseRight _ _ hf0 hABACt)
            · rcases g4 with hABt | hABf
              · rcases g5 with hACt | hACf
                · exact hlie (.impFalseRight _ _ hABACf hACt)
                · rcases g0 with hAt | hAf
                  · rcases g2 with hCt | hCf
                    · exact hlie (.impFalseRight _ _ hACf hCt)
                    · rcases g1 with hBt | hBf
                      · rcases g3 with hBCt | hBCf
                        · exact hlie (.impTrue _ _ hBCt hBt hCf)
                        · exact hlie (.impTrue _ _ hABCt hAt hBCf)
                      · exact hlie (.impTrue _ _ hABt hAt hBf)
                  · exact hlie (.impFalseLeft _ _ hACf hAf)
              · exact hlie (.impFalseLeft _ _ hABACf hABf)
          · exact hlie (.impFalseLeft _ _ hf0 hABCf))).widen (Nat.le_refl M) (Nat.le_refl M)
          (by dsimp only [qs]; simp)
  | axDN A =>
      let fN := A.imp .bot; let fNN := fN.imp .bot
      let qs : List Form := [pFormToForm A, .bot, pFormToForm fN, pFormToForm fNN]
      have hdb : ∀ q ∈ qs, DepthBoundedQuery M M q := fun q hq => by
        dsimp only [fDerivMaxFormSize, PForm.formSize] at hM
        simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨Nat.le_trans (form_altDepth_le_size _) (by rw [size_pFormToForm]; omega),
            by rw [size_pFormToForm]; omega⟩
        · exact ⟨Nat.zero_le M, by dsimp only [Form.size]; omega⟩
        · exact ⟨Nat.le_trans (form_altDepth_le_size _)
            (by rw [size_pFormToForm]; dsimp only [fN, PForm.formSize]; omega),
            by rw [size_pFormToForm]; dsimp only [fN, PForm.formSize]; omega⟩
        · exact ⟨Nat.le_trans (form_altDepth_le_size _)
            (by rw [size_pFormToForm]; dsimp only [fNN, fN, PForm.formSize]; omega),
            by rw [size_pFormToForm]; dsimp only [fNN, fN, PForm.formSize]; omega⟩
      exact (queryListToCont (r := 0) qs τ hdb fun τ' hinc hcov =>
        if hlie : IsImmediateLie τ' then WinSubtree.done hlie
        else False.elim (by
          have hf0 : (Form.imp (pFormToForm fNN) (pFormToForm A), false) ∈ τ' := hinc _ hφ
          have gA := hcov _ List.mem_cons_self
          have gBot := hcov _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have gN := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have gNN := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          rcases gBot with hBt | hBf
          · exact hlie (.botTrue hBt)
          · rcases gA with hAt | hAf
            · exact hlie (.impFalseRight _ _ hf0 hAt)
            · rcases gNN with hNNt | hNNf
              · rcases gN with hNt | hNf
                · exact hlie (.impTrue _ _ hNNt hNt hBf)
                · exact hlie (.impFalseLeft _ _ hNf hAf)
              · exact hlie (.impFalseLeft _ _ hf0 hNNf))).widen (Nat.le_refl M) (Nat.le_refl M)
          (by dsimp only [qs]; simp)
  | mp d₁ d₂ =>
      exfalso; have := fDerivLeaves_pos d₁; have := fDerivLeaves_pos d₂
      dsimp only [fDerivLeaves] at h1; omega

/-- Round-count recurrence for `[L/3, 2L/3]` centroid tree-splitting (`≤ 2 * ceilLog2 L + 10`). -/
def centroidBudget : Nat → Nat
  | 0 | 1 | 2 => 10
  | k + 3 => 1 + centroidBudget ((2 * (k + 3) + 2) / 3)
termination_by L => L
decreasing_by omega

private theorem centroidBudget_ge_ten (b : Nat) : 10 ≤ centroidBudget b := by
  match b with
  | 0 | 1 | 2 => rw [centroidBudget]
  | k + 3 =>
      rw [centroidBudget]
      have ih := centroidBudget_ge_ten ((2 * (k + 3) + 2) / 3)
      omega
termination_by b
decreasing_by omega

private theorem centroidBudget_mono (a b : Nat) (hab : a ≤ b) :
    centroidBudget a ≤ centroidBudget b := by
  match a, b with
  | 0, b | 1, b | 2, b =>
      rw [centroidBudget]; exact centroidBudget_ge_ten b
  | j + 3, 0 | j + 3, 1 | j + 3, 2 => omega
  | j + 3, k + 3 =>
      rw [centroidBudget, centroidBudget]
      have ih := centroidBudget_mono ((2 * (j + 3) + 2) / 3) ((2 * (k + 3) + 2) / 3) (by omega)
      omega
termination_by a
decreasing_by omega

/-- Exact logarithmic upper bound on the centroid tree-splitting recurrence:
`centroidBudget L ≤ 2 * ceilLog2 L + 10`. -/
theorem centroidBudget_le (L : Nat) : centroidBudget L ≤ 2 * ceilLog2 L + 10 := by
  have hcb2 : centroidBudget 2 = 10 := by rw [centroidBudget]
  have hcb3 : centroidBudget 3 = 11 := by rw [centroidBudget]; simp [hcb2]
  have hcb4 : centroidBudget 4 = 12 := by rw [centroidBudget]; simp [hcb3]
  have hcb5 : centroidBudget 5 = 13 := by rw [centroidBudget]; simp [hcb4]
  have hcb6 : centroidBudget 6 = 13 := by rw [centroidBudget]; simp [hcb4]
  have hcb7 : centroidBudget 7 = 14 := by rw [centroidBudget]; simp [hcb5]
  have hcl2 : ceilLog2 2 = 1 := by rw [ceilLog2, ceilLog2]
  have hcl3 : ceilLog2 3 = 2 := by rw [ceilLog2]; simp [hcl2]
  have hcl4 : ceilLog2 4 = 2 := by rw [ceilLog2]; simp [hcl2]
  have hcl5 : ceilLog2 5 = 3 := by rw [ceilLog2]; simp [hcl3]
  have hcl6 : ceilLog2 6 = 3 := by rw [ceilLog2]; simp [hcl3]
  have hcl7 : ceilLog2 7 = 3 := by rw [ceilLog2]; simp [hcl4]
  have hcl8 : ceilLog2 8 = 3 := by rw [ceilLog2]; simp [hcl4]
  have hcl9 : ceilLog2 9 = 4 := by rw [ceilLog2]; simp [hcl5]
  have hcl10 : ceilLog2 10 = 4 := by rw [ceilLog2]; simp [hcl5]
  match L with
  | 0 | 1 | 2 => rw [centroidBudget]; omega
  | 3 => rw [hcb3, hcl3]; omega
  | 4 => rw [hcb4, hcl4]; omega
  | 5 => rw [hcb5, hcl5]; omega
  | 6 => rw [hcb6, hcl6]; omega
  | 7 => rw [hcb7, hcl7]; omega
  | 8 => rw [centroidBudget, hcl8]; simp [hcb6]
  | 9 => rw [centroidBudget, hcl9]; simp [hcb6]
  | 10 => rw [centroidBudget, hcl10]; simp [hcb7]
  | k + 11 =>
      rw [centroidBudget]
      have hge3 : 3 ≤ (2 * (k + 11) + 2) / 3 := by omega
      let m := (2 * (k + 11) + 2) / 3
      have hm_eq : m = (m - 3) + 3 := by omega
      have hstep2 : centroidBudget m = 1 + centroidBudget ((2 * m + 2) / 3) := by
        conv => lhs; rw [hm_eq, centroidBudget]
        exact congrArg (fun x => 1 + centroidBudget ((2 * x + 2) / 3)) (by omega : m - 3 + 3 = m)
      have hhalf : (2 * m + 2) / 3 ≤ (k + 12) / 2 := by dsimp only [m]; omega
      have hmono := centroidBudget_mono _ _ hhalf
      have ih := centroidBudget_le ((k + 12) / 2)
      have hlog : ceilLog2 (k + 11) = 1 + ceilLog2 ((k + 12) / 2) := by
        change ceilLog2 ((k + 9) + 2) = 1 + ceilLog2 (((k + 9) + 3) / 2)
        rw [ceilLog2]
      rw [hstep2, hlog]; omega
termination_by L
decreasing_by omega

private def treeFregeCentroidWin (M L : Nat) {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ)
    (hL : fDerivLeaves d ≤ L) (hM : fDerivMaxFormSize d ≤ M)
    (τ : LiarState)
    (hΓ : ∀ h ∈ Γ, (pFormToForm h, true) ∈ τ)
    (hφ : (pFormToForm φ, false) ∈ τ) :
    WinSubtree M M (centroidBudget L) τ := by
      match Nat.decLe 3 (fDerivLeaves d) with
      | isTrue h3 =>
          have hL3 : 3 ≤ L := Nat.le_trans h3 hL
          have hsplit := fDeriv_centroid_split d h3
          let θ := pFormToForm hsplit.mid
          have hθ_sz : θ.size ≤ M := by
            rw [size_pFormToForm]; exact Nat.le_trans hsplit.mid_size hM
          have hθ_db : DepthBoundedQuery M M θ :=
            ⟨Nat.le_trans (form_altDepth_le_size θ) hθ_sz, hθ_sz⟩
          have hsub_le : fDerivLeaves hsplit.sub ≤ (2 * L + 2) / 3 := by
            have := hsplit.sub_hi; omega
          have hctx_le : fDerivLeaves hsplit.ctx ≤ (2 * L + 2) / 3 := by
            have := hsplit.sub_lo; have := hsplit.ctx_leaves; omega
          have hltL : (2 * L + 2) / 3 < L := by omega
          have onF := treeFregeCentroidWin M ((2 * L + 2) / 3) hsplit.sub hsub_le
            (Nat.le_trans hsplit.sub_max hM) ((θ, false) :: τ)
            (fun h hm => List.mem_cons_of_mem _ (hΓ h hm)) List.mem_cons_self
          have onT := treeFregeCentroidWin M ((2 * L + 2) / 3) hsplit.ctx hctx_le
            (Nat.le_trans hsplit.ctx_max hM) ((θ, true) :: τ)
            (fun h hm => by
              rcases List.mem_cons.mp hm with rfl | htl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hΓ h htl))
            (List.mem_cons_of_mem _ hφ)
          have hbud : centroidBudget ((2 * L + 2) / 3) + 1 ≤ centroidBudget L := by
            have hEq : L = (L - 3) + 3 := by omega
            conv => rhs; rw [hEq, centroidBudget]
            have : (2 * (L - 3 + 3) + 2) / 3 = (2 * L + 2) / 3 :=
              congrArg (fun x => (2 * x + 2) / 3) (by omega)
            rw [this]; omega
          exact (WinSubtree.ask θ hθ_db onF onT).widen (Nat.le_refl M) (Nat.le_refl M) hbud
      | isFalse hlt3 =>
          have hbud : 10 ≤ centroidBudget L := centroidBudget_ge_ten L
          cases hdl : fDerivLeaves d with
          | zero => exfalso; have := fDerivLeaves_pos d; omega
          | succ k =>
              cases k with
              | zero =>
                  exact (baseLeafWin M d hdl hM τ hΓ hφ).widen
                    (Nat.le_refl M) (Nat.le_refl M) (by omega)
              | succ k' =>
                  cases k' with
                  | zero =>
                      cases d with
                      | mp d₁ d₂ =>
                          rename_i A
                          have hp₁ := fDerivLeaves_pos d₁; have hp₂ := fDerivLeaves_pos d₂
                          dsimp only [fDerivLeaves] at hdl
                          have h1 : fDerivLeaves d₁ = 1 := by omega
                          have h2 : fDerivLeaves d₂ = 1 := by omega
                          have hM₁ : fDerivMaxFormSize d₁ ≤ M :=
                            Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hM
                          have hM₂ : fDerivMaxFormSize d₂ ≤ M :=
                            Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hM
                          let θA := pFormToForm A
                          have hA_sz : θA.size ≤ M := by
                            rw [size_pFormToForm]
                            exact Nat.le_trans (fDerivMaxFormSize_bounds d₂).1 hM₂
                          have hA_db : DepthBoundedQuery M M θA :=
                            ⟨Nat.le_trans (form_altDepth_le_size θA) hA_sz, hA_sz⟩
                          let θAB := pFormToForm (A.imp φ)
                          have hAB_sz : θAB.size ≤ M := by
                            rw [size_pFormToForm]
                            exact Nat.le_trans (fDerivMaxFormSize_bounds d₁).1 hM₁
                          have hAB_db : DepthBoundedQuery M M θAB :=
                            ⟨Nat.le_trans (form_altDepth_le_size θAB) hAB_sz, hAB_sz⟩
                          have onAF : WinSubtree M M 9 ((θA, false) :: τ) :=
                            (baseLeafWin M d₂ h2 hM₂ ((θA, false) :: τ)
                              (fun h hm => List.mem_cons_of_mem _ (hΓ h hm)) List.mem_cons_self).widen
                              (Nat.le_refl M) (Nat.le_refl M) (by omega)
                          have onAT : WinSubtree M M 9 ((θA, true) :: τ) :=
                            WinSubtree.ask θAB hAB_db
                              (baseLeafWin M d₁ h1 hM₁ ((θAB, false) :: (θA, true) :: τ)
                                (fun h hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ h hm)))
                                List.mem_cons_self)
                              (WinSubtree.done (.impTrue θA (pFormToForm φ)
                                List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
                                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))))
                          exact (WinSubtree.ask θA hA_db onAF onAT).widen
                            (Nat.le_refl M) (Nat.le_refl M) hbud
                      | hyp _ _ | axK _ _ | axS _ _ _ | axDN _ =>
                          dsimp only [fDerivLeaves] at hdl; omega
                  | succ _ => exfalso; omega
termination_by L
decreasing_by
  · exact hltL
  · exact hltL

/-- **Theorem 2B.2 (`treeFrege_to_log_prover_rounds`, `100%` `[propext, Quot.sound]`):**
Any tree-like Hilbert Frege refutation `d : FDeriv Γ .bot` compiles via `[L/3, 2L/3]` centroid
tree-splitting into a winning `ProverTree` from `initState (Γ.map pFormToForm)` taking at most
`2 * ceilLog2 d.treeSize + 11` rounds, with every query having AST size `≤ d.treeSize`. -/
theorem treeFrege_to_log_prover_rounds {Γ : List PForm} (d : FDeriv Γ .bot) :
    ∃ T : ProverTree,
      T.rounds ≤ 2 * ceilLog2 d.treeSize + 11 ∧
      T.maxFormSize ≤ d.treeSize ∧
      T.WinsFrom (initState (Γ.map pFormToForm)) := by
  let M := d.treeSize
  have hMpos : 1 ≤ M := d.treeSize_pos
  have hbot_db : DepthBoundedQuery M M .bot := ⟨Nat.zero_le M, hMpos⟩
  have onF := treeFregeCentroidWin M (fDerivLeaves d) d (Nat.le_refl _) (fDerivMaxFormSize_bounds d).2
    ((.bot, false) :: initState (Γ.map pFormToForm))
    (fun h hm => List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hm)))
    List.mem_cons_self
  have onT : WinSubtree M M (centroidBudget (fDerivLeaves d))
      ((.bot, true) :: initState (Γ.map pFormToForm)) :=
    WinSubtree.done (.botTrue List.mem_cons_self)
  have hwin := WinSubtree.ask .bot hbot_db onF onT
  have hlog : centroidBudget (fDerivLeaves d) + 1 ≤ 2 * ceilLog2 d.treeSize + 11 := by
    have h1 := centroidBudget_le (fDerivLeaves d)
    have h2 := ceilLog2_mono (fDerivLeaves d) d.treeSize (fDerivLeaves_le_treeSize d)
    omega
  refine ⟨hwin.tree, Nat.le_trans hwin.rounds_le hlog, ?_, hwin.wins⟩
  have hq := hwin.queries_ok
  generalize hwin.tree = T at hq
  induction T with
  | leaf => exact Nat.zero_le _
  | query θ t₀ t₁ ih₀ ih₁ =>
      dsimp only [ProverTree.maxFormSize]
      exact Nat.max_le.mpr ⟨hq.1.2, Nat.max_le.mpr ⟨ih₀ hq.2.1, ih₁ hq.2.2⟩⟩

/-- **Exact Logarithmic Round Bound (`prover_rounds_le_log_treeFrege_size`, `[propext, Quot.sound]`):**
A tree-like Hilbert Frege refutation `d : FDeriv Γ .bot` certifies
`ProverWinsIn (2 * ceilLog2 d.treeSize + 11) (initState (Γ.map pFormToForm))`. -/
theorem prover_rounds_le_log_treeFrege_size {Γ : List PForm} (d : FDeriv Γ .bot) :
    ProverWinsIn (2 * ceilLog2 d.treeSize + 11) (initState (Γ.map pFormToForm)) := by
  obtain ⟨T, hr, _, hw⟩ := treeFrege_to_log_prover_rounds d
  exact (proverWinsIn_iff_exists_tree _ _).mpr ⟨T, hr, hw⟩

/-! ## Section 3: Theorem 2B.3 — `AC⁰`-Frege / Frege Segment-Tree Compilers & Exact Equivalences -/

/-- Encode an `AC0Sequent n` `⟨Γ, Δ⟩` as a balanced disjunction
`balancedOr (Γ.map (fun f => .neg (ac02ToForm f)) ++ Δ.map ac02ToForm)`. -/
def sequentToForm {n : Nat} (S : AC0Sequent n) : Form :=
  balancedOr (S.lhs.map (fun f => Form.neg (ac02ToForm f)) ++ S.rhs.map ac02ToForm)

private theorem ac02_list_depth_le {n : Nat} :
    ∀ {xs : List (AC02Formula n)} {f : AC02Formula n}, f ∈ xs → f.depth ≤ AC02Formula.depth.maxDepth xs
  | [], _, h => nomatch h
  | x :: xs, f, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ac02_list_depth_le htl) (Nat.le_max_right _ _)

private theorem ac02_list_len_le_sumSize {n : Nat} :
    ∀ xs : List (AC02Formula n), xs.length ≤ AC02Formula.size.sumSize xs
  | [] => Nat.zero_le _
  | x :: xs => by
      have hx : 1 ≤ x.size := by cases x <;> dsimp only [AC02Formula.size] <;> omega
      have htl := ac02_list_len_le_sumSize xs
      dsimp only [List.length_cons, AC02Formula.size.sumSize]; omega

private theorem formListSize_map_neg_ac02_le {n : Nat} :
    ∀ xs : List (AC02Formula n),
      formListSize (xs.map (fun f => Form.neg (ac02ToForm f))) ≤ 4 * AC02Formula.size.sumSize xs
  | [] => Nat.zero_le _
  | x :: xs => by
      have hx := ac02ToForm_size_le x
      have hx1 : 1 ≤ x.size := by cases x <;> dsimp only [AC02Formula.size] <;> omega
      have htl := formListSize_map_neg_ac02_le xs
      simp only [List.map_cons, formListSize, Form.size, AC02Formula.size.sumSize]; omega

private theorem formListSize_map_ac02_le {n : Nat} :
    ∀ xs : List (AC02Formula n),
      formListSize (xs.map ac02ToForm) ≤ 3 * AC02Formula.size.sumSize xs
  | [] => Nat.zero_le _
  | x :: xs => by
      have hx := ac02ToForm_size_le x
      have htl := formListSize_map_ac02_le xs
      simp only [List.map_cons, formListSize, AC02Formula.size.sumSize]; omega

/-- Alternation depth bound `(sequentToForm S).altDepth ≤ S.depth + 1`. -/
theorem sequentToForm_altDepth_le {n : Nat} (S : AC0Sequent n) :
    (sequentToForm S).altDepth ≤ S.depth + 1 := by
  dsimp only [sequentToForm]
  refine Nat.le_trans (altDepth_balancedOr_le (d := S.depth) fun φ hφ => ?_) (by omega)
  rcases List.mem_append.mp hφ with hL | hR
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hL
    have h1 := ac02ToForm_altDepth_le f
    have h2 := ac02_list_depth_le hf
    simp only [Form.altDepth, Form.altDepthInfo, AC0Sequent.depth] at h1 ⊢; omega
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hR
    have h1 := ac02ToForm_altDepth_le g
    have h2 := ac02_list_depth_le hg
    dsimp only [AC0Sequent.depth]; omega

/-- Linear AST size bound `(sequentToForm S).size ≤ 5 * S.size`. -/
theorem sequentToForm_size_le {n : Nat} (S : AC0Sequent n) :
    (sequentToForm S).size ≤ 5 * S.size := by
  dsimp only [sequentToForm]
  have hb := size_balancedOr_le (S.lhs.map (fun f => Form.neg (ac02ToForm f)) ++ S.rhs.map ac02ToForm)
  rw [formListSize_append, List.length_append, List.length_map, List.length_map] at hb
  have h1 := formListSize_map_neg_ac02_le S.lhs
  have h2 := formListSize_map_ac02_le S.rhs
  have h3 := ac02_list_len_le_sumSize S.lhs
  have h4 := ac02_list_len_le_sumSize S.rhs
  dsimp only [AC0Sequent.size]; omega

private theorem ac02ToForm_litToAC02 {n : Nat} (l : Lit n) :
    ac02ToForm (litToAC02 l) = litToForm l := by
  rcases l with ⟨v, (_ | _)⟩
  · simp only [litToAC02, litToForm, Bool.false_eq_true, ↓reduceIte]
    rw [ac02ToForm, ac02ToForm]
  · simp only [litToAC02, litToForm, ↓reduceIte]
    rw [ac02ToForm]

private theorem ac02ToForm_clauseToAC02 {n : Nat} (c : Clause n) :
    ac02ToForm (clauseToAC02 c) = clauseToForm c := by
  dsimp only [clauseToAC02, clauseToForm]
  rw [ac02ToForm_orList, List.map_map]
  refine congrArg balancedOr ?_
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, Function.comp_apply, ac02ToForm_litToAC02, ih]

private theorem foldl_max_depth_mem {n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (acc : Nat),
      acc ≤ xs.foldl (fun a S => max a S.depth) acc ∧
      ∀ S ∈ xs, S.depth ≤ xs.foldl (fun a T => max a T.depth) acc
  | [], acc => ⟨Nat.le_refl acc, fun _ h => nomatch h⟩
  | S :: ss, acc => by
      have ih := foldl_max_depth_mem ss (max acc S.depth)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 T htl

private theorem foldl_sum_sequent_size_bounds {n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (acc : Nat),
      acc + xs.length ≤ xs.foldl (fun a S => a + S.size) acc ∧
      acc + formListSize (xs.map sequentToForm) ≤ 5 * (xs.foldl (fun a S => a + S.size) acc) - 4 * acc ∧
      ∀ S ∈ xs, S.size ≤ xs.foldl (fun a T => a + T.size) acc
  | [], acc =>
      ⟨by simp only [List.foldl_nil, List.length_nil]; omega,
       by simp only [List.foldl_nil, List.map_nil, formListSize]; omega,
       fun _ h => nomatch h⟩
  | S :: ss, acc => by
      have hS1 : 1 ≤ S.size := by dsimp only [AC0Sequent.size]; omega
      have hSf := sequentToForm_size_le S
      have ih := foldl_sum_sequent_size_bounds ss (acc + S.size)
      have h1 := ih.1; have h2 := ih.2.1
      refine ⟨by dsimp only [List.foldl_cons, List.length_cons]; omega,
        by simp only [List.foldl_cons, List.map_cons, formListSize]; omega, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | htl
      · dsimp only [List.foldl_cons]; omega
      · exact ih.2.2 T htl

private theorem ac0FregeStepsValid_at {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      ∀ (j : Nat) (hj : j < steps.length),
        steps[j].isValid cnf (prev ++ (steps.take j).map AC0FregeStep.sequent) = true
  | [], _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | s :: ss, prev, hv, 0, _ => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      simpa only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] using hv.1
  | s :: ss, prev, hv, j + 1, hj => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have ih := ac0FregeStepsValid_at cnf ss (prev ++ [s.sequent]) hv.2 j
        (by simp only [List.length_cons] at hj; omega)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using ih

private def findIdxMem {α : Type} [DecidableEq α] (x : α) :
    (xs : List α) → x ∈ xs → { k : Nat // ∃ hk : k < xs.length, xs[k]'hk = x }
  | [], h => nomatch h
  | y :: ys, h =>
      if heq : x = y then ⟨0, Nat.zero_lt_succ _, heq.symm⟩
      else
        have htl : x ∈ ys := (List.mem_cons.mp h).resolve_left heq
        let ⟨k, hk_ex⟩ := findIdxMem x ys htl
        ⟨k + 1, Nat.succ_lt_succ hk_ex.1, hk_ex.2⟩

private def seqFalseExtractLHS {n d S r : Nat} (seq : AC0Sequent n) (f : AC02Formula n)
    (hf : f ∈ seq.lhs) (τ : LiarState) (hseqF : (sequentToForm seq, false) ∈ τ)
    (hdb : DepthBoundedQuery d S (sequentToForm seq))
    (hf_db : DepthBoundedQuery d S (ac02ToForm f))
    (cont : (τ' : LiarState) → (∀ p ∈ τ, p ∈ τ') → (ac02ToForm f, true) ∈ τ' → WinSubtree d S r τ') :
    WinSubtree d S (ceilLog2 (seq.lhs.length + seq.rhs.length) + 1 + r) τ := by
  let items := seq.lhs.map (fun x => Form.neg (ac02ToForm x)) ++ seq.rhs.map ac02ToForm
  have hitems_len : items.length = seq.lhs.length + seq.rhs.length := by
    simp only [items, List.length_append, List.length_map]
  let ⟨k, hk_ex⟩ := findIdxMem f seq.lhs hf
  have hk : k < seq.lhs.length := hk_ex.1
  have heqf : seq.lhs[k] = f := hk_ex.2
  have hk_it : k < items.length := by rw [hitems_len]; omega
  have hit_eq : items[k] = Form.neg (ac02ToForm f) := by
    dsimp only [items]
    rw [List.getElem_append_left (by rw [List.length_map]; exact hk), List.getElem_map, heqf]
  exact (orFalseExtract items k hk_it τ hseqF hdb fun τ₁ hinc₁ hnegF => by
    rw [hit_eq] at hnegF
    exact WinSubtree.ask (ac02ToForm f) hf_db
      (WinSubtree.done (.negSame _ false (List.mem_cons_of_mem _ hnegF) List.mem_cons_self))
      (cont _ (fun p hp => List.mem_cons_of_mem _ (hinc₁ p hp)) List.mem_cons_self)).widen
    (Nat.le_refl d) (Nat.le_refl S) (by rw [hitems_len]; omega)

private def seqFalseExtractRHS {n d S r : Nat} (seq : AC0Sequent n) (g : AC02Formula n)
    (hg : g ∈ seq.rhs) (τ : LiarState) (hseqF : (sequentToForm seq, false) ∈ τ)
    (hdb : DepthBoundedQuery d S (sequentToForm seq))
    (cont : (τ' : LiarState) → (∀ p ∈ τ, p ∈ τ') → (ac02ToForm g, false) ∈ τ' → WinSubtree d S r τ') :
    WinSubtree d S (ceilLog2 (seq.lhs.length + seq.rhs.length) + r) τ := by
  let items := seq.lhs.map (fun x => Form.neg (ac02ToForm x)) ++ seq.rhs.map ac02ToForm
  have hitems_len : items.length = seq.lhs.length + seq.rhs.length := by
    simp only [items, List.length_append, List.length_map]
  let ⟨k, hk_ex⟩ := findIdxMem g seq.rhs hg
  have hk : k < seq.rhs.length := hk_ex.1
  have heqg : seq.rhs[k] = g := hk_ex.2
  have hk_it : seq.lhs.length + k < items.length := by rw [hitems_len]; omega
  have hit_eq : items[seq.lhs.length + k] = ac02ToForm g := by
    dsimp only [items]
    rw [List.getElem_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, heqg]
  exact (orFalseExtract items (seq.lhs.length + k) hk_it τ hseqF hdb fun τ₁ hinc₁ hgF =>
    cont τ₁ hinc₁ (hit_eq ▸ hgF)).widen (Nat.le_refl d) (Nat.le_refl S) (by rw [hitems_len])

private def contradictSequents {n d S : Nat} (seqT seqF : AC0Sequent n)
    (τ : LiarState)
    (hT : (sequentToForm seqT, true) ∈ τ) (hF : (sequentToForm seqF, false) ∈ τ)
    (hdbT : DepthBoundedQuery d S (sequentToForm seqT))
    (hdbF : DepthBoundedQuery d S (sequentToForm seqF))
    (hsubL : ∀ f ∈ seqT.lhs, DepthBoundedQuery d S (ac02ToForm f) ∧
      (f ∈ seqF.lhs ∨ (ac02ToForm f, true) ∈ τ))
    (hsubR : ∀ g ∈ seqT.rhs, g ∈ seqF.rhs ∨ (ac02ToForm g, false) ∈ τ) :
    WinSubtree d S
      (2 * ceilLog2 (seqT.lhs.length + seqT.rhs.length) +
        ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 2) τ := by
  let itemsT := seqT.lhs.map (fun x => Form.neg (ac02ToForm x)) ++ seqT.rhs.map ac02ToForm
  have hlenT : itemsT.length = seqT.lhs.length + seqT.rhs.length := by
    simp only [itemsT, List.length_append, List.length_map]
  exact (orTrueFind (r := ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 2) itemsT τ hT hdbT fun m hm τ₁ hinc₁ hmT =>
    match Nat.decLt m seqT.lhs.length with
    | isTrue hml =>
        have heq : itemsT[m] = Form.neg (ac02ToForm seqT.lhs[m]) := by
          dsimp only [itemsT]
          rw [List.getElem_append_left (by rw [List.length_map]; exact hml), List.getElem_map]
        have hf_info := hsubL seqT.lhs[m] (List.getElem_mem hml)
        have hnegT : (Form.neg (ac02ToForm seqT.lhs[m]), true) ∈ τ₁ := heq ▸ hmT
        (WinSubtree.ask (r := ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 1)
          (ac02ToForm seqT.lhs[m]) hf_info.1
          (match (inferInstance : Decidable (seqT.lhs[m] ∈ seqF.lhs)) with
          | isTrue hinF =>
              (seqFalseExtractLHS (r := 0) seqF seqT.lhs[m] hinF _ (List.mem_cons_of_mem _ (hinc₁ _ hF))
                hdbF hf_info.1 fun τ₂ hinc₂ ht2 =>
                  WinSubtree.done (r := 0) (.clash _ ht2 (hinc₂ _ List.mem_cons_self))).widen
                (Nat.le_refl d) (Nat.le_refl S) (by omega)
          | isFalse hnot =>
              let ht0 := hf_info.2.resolve_left hnot
              WinSubtree.done (.clash _ (List.mem_cons_of_mem _ (hinc₁ _ ht0)) List.mem_cons_self))
          (WinSubtree.done (.negSame _ true (List.mem_cons_of_mem _ hnegT) List.mem_cons_self))).widen
          (Nat.le_refl d) (Nat.le_refl S) (by omega)
    | isFalse hmge =>
        have hmr : m - seqT.lhs.length < seqT.rhs.length := by rw [hlenT] at hm; omega
        have heq : itemsT[m] = ac02ToForm seqT.rhs[m - seqT.lhs.length] := by
          dsimp only [itemsT]
          rw [List.getElem_append_right (by rw [List.length_map]; omega)]
          simp only [List.length_map, List.getElem_map]
        have hgT : (ac02ToForm seqT.rhs[m - seqT.lhs.length], true) ∈ τ₁ := heq ▸ hmT
        (match (inferInstance : Decidable (seqT.rhs[m - seqT.lhs.length] ∈ seqF.rhs)) with
        | isTrue hinF =>
            (seqFalseExtractRHS (r := 0) seqF seqT.rhs[m - seqT.lhs.length] hinF τ₁ (hinc₁ _ hF) hdbF
              fun τ₂ hinc₂ hf2 => WinSubtree.done (r := 0) (.clash _ (hinc₂ _ hgT) hf2)).widen
              (Nat.le_refl d) (Nat.le_refl S) (by omega : ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 0 ≤
                ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 2)
        | isFalse hnot =>
            let hf0 := (hsubR seqT.rhs[m - seqT.lhs.length] (List.getElem_mem hmr)).resolve_left hnot
            WinSubtree.done (r := ceilLog2 (seqF.lhs.length + seqF.rhs.length) + 2)
              (.clash _ hgT (hinc₁ _ hf0)))).widen
    (Nat.le_refl d) (Nat.le_refl S) (by rw [hlenT]; omega)

/-- **Theorem 2B.3 (`ac0Frege_to_log_prover_rounds`):**
Any depth-`d` pure `AC⁰`-Frege refutation `π : AC0FregeRefutation cnf d` compiles via segment-tree
binary search into a winning Prover strategy in the `(d + 2, 6 * π.symbolSize + 4)`-bounded
Prover–Liar game taking at most `10 * ceilLog2 π.symbolSize + 10` rounds. -/
theorem ac0Frege_to_log_prover_rounds {n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0FregeRefutation cnf d) :
    ProverWinsDepthBounded (d + 2) (6 * π.symbolSize + 4)
      (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf) := by
  let lines := ac0FregeRun [] π.steps
  let D := d + 2
  let S := 6 * π.symbolSize + 4
  let L := π.steps.length
  have hlines_eq : lines = π.steps.map AC0FregeStep.sequent := BussFregePHP.ac0FregeRun_nil_eq_map π.steps
  have hlines_len : lines.length = L := by rw [hlines_eq, List.length_map]
  have hfold := foldl_sum_sequent_size_bounds lines 0
  have hsz_eq : π.symbolSize = lines.foldl (fun a S => a + S.size) 0 + 1 := rfl
  have hL_le_sz : L ≤ π.symbolSize := by
    rw [hsz_eq]; have := hfold.1; omega
  have hlogL : ceilLog2 L ≤ ceilLog2 π.symbolSize := ceilLog2_mono L π.symbolSize hL_le_sz
  have hseq_depth : ∀ seq ∈ lines, seq.depth ≤ d := fun seq hseq =>
    Nat.le_trans ((foldl_max_depth_mem lines 0).2 seq hseq) π.depth_le
  have hseq_size : ∀ seq ∈ lines, seq.size ≤ π.symbolSize := fun seq hseq =>
    Nat.le_trans (hfold.2.2 seq hseq) (by rw [hsz_eq]; omega)
  have hseq_db : ∀ seq ∈ lines, DepthBoundedQuery D S (sequentToForm seq) := fun seq hseq =>
    ⟨Nat.le_trans (sequentToForm_altDepth_le seq) (by have := hseq_depth seq hseq; dsimp only [D]; omega),
     Nat.le_trans (sequentToForm_size_le seq) (by have := hseq_size seq hseq; dsimp only [S]; omega)⟩
  have hseq_len_le : ∀ seq ∈ lines, seq.lhs.length + seq.rhs.length ≤ π.symbolSize := fun seq hseq => by
    have h1 := ac02_list_len_le_sumSize seq.lhs
    have h2 := ac02_list_len_le_sumSize seq.rhs
    have h3 := hseq_size seq hseq
    dsimp only [AC0Sequent.size] at h3; omega
  have hform_db : ∀ seq ∈ lines, ∀ f, f ∈ seq.lhs ∨ f ∈ seq.rhs →
      DepthBoundedQuery D S (ac02ToForm f) := fun seq hseq f hf => by
    have hdp : f.depth ≤ d := by
      have hd := hseq_depth seq hseq
      rcases hf with hL | hR
      · have := ac02_list_depth_le hL; dsimp only [AC0Sequent.depth] at hd; omega
      · have := ac02_list_depth_le hR; dsimp only [AC0Sequent.depth] at hd; omega
    have hsz : f.size ≤ π.symbolSize := by
      have hs := hseq_size seq hseq
      have hmem : ∀ {xs : List (AC02Formula n)}, f ∈ xs → f.size ≤ AC02Formula.size.sumSize xs := by
        intro xs; induction xs with
        | nil => intro h; cases h
        | cons x xs ih =>
            intro h; rcases List.mem_cons.mp h with rfl | htl
            · dsimp only [AC02Formula.size.sumSize]; omega
            · have := ih htl; dsimp only [AC02Formula.size.sumSize]; omega
      rcases hf with hL | hR
      · have := hmem hL; dsimp only [AC0Sequent.size] at hs; omega
      · have := hmem hR; dsimp only [AC0Sequent.size] at hs; omega
    exact ⟨Nat.le_trans (ac02ToForm_altDepth_le f) (by dsimp only [D]; omega),
      Nat.le_trans (ac02ToForm_size_le f) (by dsimp only [S]; omega)⟩
  let traceForms : List Form := lines.map sequentToForm
  have htrace_len : traceForms.length = L := by rw [List.length_map, hlines_len]
  have htrace_db : DepthBoundedQuery D S (balancedAnd traceForms) := by
    refine ⟨Nat.le_trans (altDepth_balancedAnd_le (d := d + 1) fun φ hφ => ?_) (by dsimp only [D]; omega), ?_⟩
    · obtain ⟨seq, hseq, rfl⟩ := List.mem_map.mp hφ
      exact Nat.le_trans (sequentToForm_altDepth_le seq) (by have := hseq_depth seq hseq; omega)
    · have hb := size_balancedAnd_le traceForms
      rw [htrace_len] at hb
      have hf2 := hfold.2.1
      dsimp only [S]
      rw [hsz_eq]; dsimp only [traceForms] at hb ⊢; omega
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hbot_db : DepthBoundedQuery D S .bot := ⟨Nat.zero_le D, hS1⟩
  have hposL : 0 < L := List.length_pos_of_ne_nil π.nonempty
  have onTraceTrue : WinSubtree D S (10 * ceilLog2 π.symbolSize + 9)
      ((balancedAnd traceForms, true) :: cnfInitState cnf) := by
    have hidx : L - 1 < traceForms.length := by rw [htrace_len]; omega
    exact (andTrueExtract traceForms (L - 1) hidx _ List.mem_cons_self htrace_db
      fun τ₁ _ hm => by
        have hlast : traceForms[L - 1] = .bot := by
          have hl : L - 1 < lines.length := hlines_len ▸ (by omega : L - 1 < L)
          have hget : lines[L - 1] = ⟨[], []⟩ := by
            have h1 := π.last_eq
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at h1
            exact h1
          simp only [traceForms, List.getElem_map, hget, sequentToForm, List.map_nil,
            List.append_nil]; rw [balancedOr]
        rw [hlast] at hm
        exact WinSubtree.done (r := 0) (.botTrue hm)).widen
      (Nat.le_refl D) (Nat.le_refl S) (by rw [htrace_len]; omega)
  have onTraceFalse : WinSubtree D S (10 * ceilLog2 π.symbolSize + 9)
      ((balancedAnd traceForms, false) :: cnfInitState cnf) := by
    refine (andFalseFind (r := 8 * ceilLog2 π.symbolSize + 8) traceForms hS1 _ List.mem_cons_self htrace_db
      fun j hj τ₁ hinc₁ hjF extractPrior => ?_).widen
      (Nat.le_refl D) (Nat.le_refl S) (by rw [htrace_len]; omega)
    have hjL : j < L := htrace_len ▸ hj
    have hj_lines : j < lines.length := hlines_len ▸ hjL
    have hj_eq : lines[j] = π.steps[j].sequent := by
      simp only [lines, hlines_eq, List.getElem_map]
    have hseqj_mem : π.steps[j].sequent ∈ lines := hj_eq ▸ List.getElem_mem hj_lines
    have hseqjF : (sequentToForm π.steps[j].sequent, false) ∈ τ₁ := by
      have : traceForms[j] = sequentToForm π.steps[j].sequent := by
        simp only [traceForms, List.getElem_map, hj_eq]
      exact this ▸ hjF
    have hseqj_db := hseq_db _ hseqj_mem
    have hseqj_len := ceilLog2_mono _ _ (hseq_len_le _ hseqj_mem)
    have hvalid := ac0FregeStepsValid_at cnf π.steps [] π.valid j hjL
    rw [List.nil_append] at hvalid
    let pref := (π.steps.take j).map AC0FregeStep.sequent
    have priorLt : ∀ {i : Nat} {S_i : AC0Sequent n}, pref[i]? = some S_i → i < j := by
      intro i S_i hget
      have hilt : i < pref.length := by
        cases Decidable.em (i < pref.length) with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      dsimp only [pref] at hilt; simp only [List.length_map, List.length_take] at hilt; omega
    have priorInfo : ∀ {i : Nat} {S_i : AC0Sequent n} (hget : pref[i]? = some S_i),
        S_i ∈ lines ∧ traceForms[i]'(Nat.lt_trans (priorLt hget) hj) = sequentToForm S_i := by
      intro i S_i hget
      have hij : i < j := priorLt hget
      have hilt : i < pref.length := by
        dsimp only [pref]; simp only [List.length_map, List.length_take]; omega
      have hSi_eq : lines[i]'(Nat.lt_trans hij hj_lines) = S_i := by
        rw [List.getElem?_eq_getElem hilt, Option.some.injEq] at hget
        dsimp only [pref] at hget
        simp only [List.getElem_map, List.getElem_take] at hget
        simp only [lines, hlines_eq, List.getElem_map, hget]
      exact ⟨hSi_eq ▸ List.getElem_mem _, by simp only [traceForms, List.getElem_map, hSi_eq]⟩
    have usePrior : ∀ {i : Nat} {S_i : AC0Sequent n} (hget : pref[i]? = some S_i)
        (τ₂ : LiarState) (hinc₂ : ∀ p ∈ τ₁, p ∈ τ₂)
        (hL : ∀ f ∈ S_i.lhs, f ∈ π.steps[j].sequent.lhs ∨ (ac02ToForm f, true) ∈ τ₂)
        (hR : ∀ g ∈ S_i.rhs, g ∈ π.steps[j].sequent.rhs ∨ (ac02ToForm g, false) ∈ τ₂),
        WinSubtree D S (4 * ceilLog2 π.symbolSize + 2) τ₂ := fun {i S_i} hget τ₂ hinc₂ hL hR => by
      have hij := priorLt hget
      have hinfo := priorInfo hget
      have hSi_mem := hinfo.1
      have htr_eq := hinfo.2
      have hSi_len := ceilLog2_mono _ _ (hseq_len_le _ hSi_mem)
      exact (extractPrior (r₀ := 3 * ceilLog2 π.symbolSize + 2) i hij τ₂ hinc₂ fun τ₃ hinc₃ hSiT =>
        (contradictSequents S_i π.steps[j].sequent τ₃ (htr_eq ▸ hSiT) (hinc₃ _ (hinc₂ _ hseqjF))
          (hseq_db S_i hSi_mem) hseqj_db
          (fun f hf => ⟨hform_db S_i hSi_mem f (Or.inl hf),
            (hL f hf).elim Or.inl (fun ht => Or.inr (hinc₃ _ ht))⟩)
          (fun g hg => (hR g hg).elim Or.inl (fun hf => Or.inr (hinc₃ _ hf)))).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)).widen
        (Nat.le_refl D) (Nat.le_refl S) (by rw [htrace_len]; omega)
    show WinSubtree D S (8 * ceilLog2 π.symbolSize + 8) τ₁
    cases hst : π.steps[j] with
    | ax φ =>
        rw [hst] at hseqjF hseqj_db hseqj_mem hseqj_len
        have hf_db := hform_db _ hseqj_mem φ (Or.inl List.mem_cons_self)
        exact (seqFalseExtractLHS ⟨[φ], [φ]⟩ φ List.mem_cons_self τ₁ hseqjF hseqj_db hf_db
          fun τ₂ hinc₂ hφT =>
            seqFalseExtractRHS ⟨[φ], [φ]⟩ φ List.mem_cons_self τ₂ (hinc₂ _ hseqjF) hseqj_db
              fun τ₃ hinc₃ hφF => WinSubtree.done (r := 0) (.clash _ (hinc₃ _ hφT) hφF)).widen
          (Nat.le_refl D) (Nat.le_refl S) (by dsimp only [AC0FregeStep.sequent] at hseqj_len ⊢; omega)
    | hyp c =>
        rw [hst] at hvalid hseqjF hseqj_db hseqj_len
        have hc : c ∈ cnf := of_decide_eq_true hvalid
        have hcT : (clauseToForm c, true) ∈ τ₁ :=
          hinc₁ _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hc)))
        exact (seqFalseExtractRHS ⟨[], [clauseToAC02 c]⟩ (clauseToAC02 c) List.mem_cons_self
          τ₁ hseqjF hseqj_db fun τ₂ hinc₂ hcF => by
            rw [ac02ToForm_clauseToAC02] at hcF
            exact WinSubtree.done (r := 0) (.clash _ (hinc₂ _ hcT) hcF)).widen
          (Nat.le_refl D) (Nat.le_refl S) (by dsimp only [AC0FregeStep.sequent] at hseqj_len ⊢; omega)
    | constFalseL =>
        rw [hst] at hseqjF hseqj_db hseqj_mem hseqj_len
        have hf_db := hform_db _ hseqj_mem (.const false) (Or.inl List.mem_cons_self)
        exact (seqFalseExtractLHS ⟨[.const false], []⟩ (.const false) List.mem_cons_self
          τ₁ hseqjF hseqj_db hf_db fun τ₂ _ hbt => by
            rw [ac02ToForm] at hbt
            exact WinSubtree.done (r := 0) (.botTrue hbt)).widen
          (Nat.le_refl D) (Nat.le_refl S) (by dsimp only [AC0FregeStep.sequent] at hseqj_len ⊢; omega)
    | constTrueR =>
        rw [hst] at hseqjF hseqj_db hseqj_len
        exact (seqFalseExtractRHS ⟨[], [.const true]⟩ (.const true) List.mem_cons_self
          τ₁ hseqjF hseqj_db fun τ₂ _ htt => by
            rw [ac02ToForm] at htt
            exact WinSubtree.ask (r := 0) .bot hbot_db
              (WinSubtree.done (.negSame .bot false (List.mem_cons_of_mem _ htt) List.mem_cons_self))
              (WinSubtree.done (.botTrue List.mem_cons_self))).widen
          (Nat.le_refl D) (Nat.le_refl S) (by dsimp only [AC0FregeStep.sequent] at hseqj_len ⊢; omega)
    | struct i Γ' Δ' =>
        rw [hst] at hvalid
        dsimp only [AC0FregeStep.isValid] at hvalid
        cases hget : pref[i]? with
        | none => rw [hget] at hvalid; cases hvalid
        | some S_i =>
            rw [hget] at hvalid
            simp only [Bool.and_eq_true] at hvalid
            have hL := (listSubsetBool_ac0_eq_true_iff S_i.lhs Γ').mp hvalid.1.1.1
            have hR := (listSubsetBool_ac0_eq_true_iff S_i.rhs Δ').mp hvalid.1.1.2
            exact (usePrior hget τ₁ (fun _ h => h)
              (fun f hf => Or.inl (by rw [hst]; exact hL f hf))
              (fun g hg => Or.inl (by rw [hst]; exact hR g hg))).widen
              (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | cut i k φ Γ Δ =>
        rw [hst] at hvalid
        simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨hgi, hgk⟩ := hvalid
        have hSi_mem := (priorInfo hgi).1
        have hφ_db := hform_db ⟨Γ, φ :: Δ⟩ hSi_mem φ (Or.inr List.mem_cons_self)
        exact (WinSubtree.ask (ac02ToForm φ) hφ_db
          (usePrior hgi ((ac02ToForm φ, false) :: τ₁) (fun _ h => List.mem_cons_of_mem _ h)
            (fun f hf => Or.inl (by rw [hst]; exact hf))
            (fun g hg => by
              rcases List.mem_cons.mp hg with rfl | htl
              · exact Or.inr List.mem_cons_self
              · exact Or.inl (by rw [hst]; exact htl)))
          (usePrior hgk ((ac02ToForm φ, true) :: τ₁) (fun _ h => List.mem_cons_of_mem _ h)
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | htl
              · exact Or.inr List.mem_cons_self
              · exact Or.inl (by rw [hst]; exact htl))
            (fun g hg => Or.inl (by rw [hst]; exact hg)))).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | negL i φ Γ Δ =>
        rw [hst] at hvalid
        have hgi : pref[i]? = some ⟨Γ, φ :: Δ⟩ :=
          of_decide_eq_true hvalid
        have hSi_mem := (priorInfo hgi).1
        have hφ_db := hform_db ⟨Γ, φ :: Δ⟩ hSi_mem φ (Or.inr List.mem_cons_self)
        have hneg_db := hform_db _ hseqj_mem (.neg φ) (Or.inl (by rw [hst]; exact List.mem_cons_self))
        exact (seqFalseExtractLHS π.steps[j].sequent (.neg φ) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db hneg_db fun τ₂ hinc₂ hnegT => by
            rw [ac02ToForm] at hnegT
            exact WinSubtree.ask (ac02ToForm φ) hφ_db
              (usePrior hgi ((ac02ToForm φ, false) :: τ₂) (fun p hp => List.mem_cons_of_mem _ (hinc₂ p hp))
                (fun f hf => Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ hf))
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | htl
                  · exact Or.inr List.mem_cons_self
                  · exact Or.inl (by rw [hst]; exact htl)))
              (WinSubtree.done (.negSame _ true (List.mem_cons_of_mem _ hnegT) List.mem_cons_self))).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | negR i φ Γ Δ =>
        rw [hst] at hvalid
        have hgi : pref[i]? = some ⟨φ :: Γ, Δ⟩ :=
          of_decide_eq_true hvalid
        have hSi_mem := (priorInfo hgi).1
        have hφ_db := hform_db ⟨φ :: Γ, Δ⟩ hSi_mem φ (Or.inl List.mem_cons_self)
        exact (seqFalseExtractRHS π.steps[j].sequent (.neg φ) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db fun τ₂ hinc₂ hnegF => by
            rw [ac02ToForm] at hnegF
            exact WinSubtree.ask (ac02ToForm φ) hφ_db
              (WinSubtree.done (.negSame _ false (List.mem_cons_of_mem _ hnegF) List.mem_cons_self))
              (usePrior hgi ((ac02ToForm φ, true) :: τ₂) (fun p hp => List.mem_cons_of_mem _ (hinc₂ p hp))
                (fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | htl
                  · exact Or.inr List.mem_cons_self
                  · exact Or.inl (by rw [hst]; exact htl))
                (fun g hg => Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ hg)))).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | andL i k fs Γ Δ =>
        rw [hst] at hvalid
        simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨⟨hk_lt, _⟩, hgi⟩ := hvalid
        have hand_db := hform_db _ hseqj_mem (.andList fs) (Or.inl (by rw [hst]; exact List.mem_cons_self))
        have hfs_len : fs.length ≤ π.symbolSize := by
          have h1 := ac02_list_len_le_sumSize fs
          have h2 := hseq_size _ hseqj_mem
          rw [hst] at h2; dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at h2; omega
        have hlog_fs := ceilLog2_mono fs.length π.symbolSize hfs_len
        exact (seqFalseExtractLHS π.steps[j].sequent (.andList fs) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db hand_db fun τ₂ hinc₂ handT => by
            rw [ac02ToForm_andList] at handT hand_db
            have hk_m : k < (fs.map ac02ToForm).length := by rw [List.length_map]; exact hk_lt
            exact (andTrueExtract (fs.map ac02ToForm) k hk_m τ₂ handT hand_db fun τ₃ hinc₃ hfkT => by
              have hgetk : fs.getD k (.const false) = fs[k] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
              rw [List.getElem_map] at hfkT
              exact usePrior hgi τ₃ (fun p hp => hinc₃ p (hinc₂ p hp))
                (fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | htl
                  · exact Or.inr (hgetk.symm ▸ hfkT)
                  · exact Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ htl))
                (fun g hg => Or.inl (by rw [hst]; exact hg))).widen
              (Nat.le_refl D) (Nat.le_refl S) (by rw [List.length_map])).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | orR i k fs Γ Δ =>
        rw [hst] at hvalid
        simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨⟨hk_lt, _⟩, hgi⟩ := hvalid
        have hor_db := hform_db _ hseqj_mem (.orList fs) (Or.inr (by rw [hst]; exact List.mem_cons_self))
        have hfs_len : fs.length ≤ π.symbolSize := by
          have h1 := ac02_list_len_le_sumSize fs
          have h2 := hseq_size _ hseqj_mem
          rw [hst] at h2; dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at h2; omega
        have hlog_fs := ceilLog2_mono fs.length π.symbolSize hfs_len
        exact (seqFalseExtractRHS π.steps[j].sequent (.orList fs) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db fun τ₂ hinc₂ horF => by
            rw [ac02ToForm_orList] at horF hor_db
            have hk_m : k < (fs.map ac02ToForm).length := by rw [List.length_map]; exact hk_lt
            exact (orFalseExtract (fs.map ac02ToForm) k hk_m τ₂ horF hor_db fun τ₃ hinc₃ hfkF => by
              have hgetk : fs.getD k (.const false) = fs[k] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
              rw [List.getElem_map] at hfkF
              exact usePrior hgi τ₃ (fun p hp => hinc₃ p (hinc₂ p hp))
                (fun f hf => Or.inl (by rw [hst]; exact hf))
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | htl
                  · exact Or.inr (hgetk.symm ▸ hfkF)
                  · exact Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ htl))).widen
              (Nat.le_refl D) (Nat.le_refl S) (by rw [List.length_map])).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | andR idxs fs Γ Δ =>
        rw [hst] at hvalid
        simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨⟨⟨hlen_i, _⟩, _⟩, hall_i⟩ := hvalid
        have hand_db := hform_db _ hseqj_mem (.andList fs) (Or.inr (by rw [hst]; exact List.mem_cons_self))
        have hfs_len : fs.length ≤ π.symbolSize := by
          have h1 := ac02_list_len_le_sumSize fs
          have h2 := hseq_size _ hseqj_mem
          rw [hst] at h2; dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at h2; omega
        have hlog_fs := ceilLog2_mono fs.length π.symbolSize hfs_len
        exact (seqFalseExtractRHS π.steps[j].sequent (.andList fs) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db fun τ₂ hinc₂ handF => by
            rw [ac02ToForm_andList] at handF hand_db
            exact (andFalseFind (fs.map ac02ToForm) hS1 τ₂ handF hand_db fun m hm τ₃ hinc₃ hfmF _ => by
              have hm_fs : m < fs.length := by rw [List.length_map] at hm; exact hm
              rw [List.getElem_map] at hfmF
              let zp := idxs.zip fs
              have hm_z : m < zp.length := by dsimp only [zp]; rw [List.length_zip]; omega
              have hz := List.all_eq_true.mp hall_i zp[m] (List.getElem_mem hm_z)
              simp only [zp, List.getElem_zip, decide_eq_true_eq] at hz
              exact usePrior hz τ₃ (fun p hp => hinc₃ p (hinc₂ p hp))
                (fun f hf => Or.inl (by rw [hst]; exact hf))
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | htl
                  · exact Or.inr hfmF
                  · exact Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ htl))).widen
              (Nat.le_refl D) (Nat.le_refl S) (by rw [List.length_map])).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
    | orL idxs fs Γ Δ =>
        rw [hst] at hvalid
        simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨⟨⟨hlen_i, _⟩, _⟩, hall_i⟩ := hvalid
        have hor_db := hform_db _ hseqj_mem (.orList fs) (Or.inl (by rw [hst]; exact List.mem_cons_self))
        have hfs_len : fs.length ≤ π.symbolSize := by
          have h1 := ac02_list_len_le_sumSize fs
          have h2 := hseq_size _ hseqj_mem
          rw [hst] at h2; dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at h2; omega
        have hlog_fs := ceilLog2_mono fs.length π.symbolSize hfs_len
        exact (seqFalseExtractLHS π.steps[j].sequent (.orList fs) (by rw [hst]; exact List.mem_cons_self)
          τ₁ hseqjF hseqj_db hor_db fun τ₂ hinc₂ horT => by
            rw [ac02ToForm_orList] at horT hor_db
            exact (orTrueFind (fs.map ac02ToForm) τ₂ horT hor_db fun m hm τ₃ hinc₃ hfmT => by
              have hm_fs : m < fs.length := by rw [List.length_map] at hm; exact hm
              rw [List.getElem_map] at hfmT
              let zp := idxs.zip fs
              have hm_z : m < zp.length := by dsimp only [zp]; rw [List.length_zip]; omega
              have hz := List.all_eq_true.mp hall_i zp[m] (List.getElem_mem hm_z)
              simp only [zp, List.getElem_zip, decide_eq_true_eq] at hz
              exact usePrior hz τ₃ (fun p hp => hinc₃ p (hinc₂ p hp))
                (fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | htl
                  · exact Or.inr hfmT
                  · exact Or.inl (by rw [hst]; exact List.mem_cons_of_mem _ htl))
                (fun g hg => Or.inl (by rw [hst]; exact hg))).widen
              (Nat.le_refl D) (Nat.le_refl S) (by rw [List.length_map])).widen
          (Nat.le_refl D) (Nat.le_refl S) (by omega)
  have hroot := WinSubtree.ask (balancedAnd traceForms) htrace_db onTraceFalse onTraceTrue
  exact ⟨hroot.tree, hroot.rounds_le, hroot.queries_ok, hroot.wins⟩

/-- Corollary (`fregeRefutation_to_log_prover_rounds`): every unrestricted
Gentzen `PK` refutation `π : FregeRefutation cnf` compiles into a winning `ProverTree` from
`cnfInitState cnf` taking at most `10 * ceilLog2 π.symbolSize + 10` rounds, with every query of
size `≤ 6 * π.symbolSize + 4`. -/
theorem fregeRefutation_to_log_prover_rounds {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf) :
    ∃ T : ProverTree,
      T.rounds ≤ 10 * ceilLog2 π.symbolSize + 10 ∧
      T.maxFormSize ≤ 6 * π.symbolSize + 4 ∧
      T.WinsFrom (cnfInitState cnf) := by
  obtain ⟨T, hr, hq, hw⟩ := ac0Frege_to_log_prover_rounds π.toAC0Frege
  rw [FregeDerivation.toAC0Frege_symbolSize] at hr hq
  refine ⟨T, hr, ?_, hw⟩
  clear hr hw
  induction T with
  | leaf => exact Nat.zero_le _
  | query θ t₀ t₁ ih₀ ih₁ =>
      dsimp only [ProverTree.maxFormSize]
      exact Nat.max_le.mpr ⟨hq.1.2, Nat.max_le.mpr ⟨ih₀ hq.2.1, ih₁ hq.2.2⟩⟩

private theorem two_pow_linear_log_poly (C_r n : Nat) :
    2 ^ (C_r * ceilLog2 (n + 2) + C_r) ≤ 4 ^ C_r * (n + 2) ^ C_r := by
  rw [Nat.pow_add, Nat.mul_comm C_r, Nat.pow_mul, Nat.mul_comm _ (2 ^ C_r)]
  have h1 := two_pow_ceilLog2_le (n + 2) (by omega)
  have h2 := Nat.pow_le_pow_left h1 C_r
  rw [Nat.mul_pow] at h2
  calc 2 ^ C_r * (2 ^ ceilLog2 (n + 2)) ^ C_r
      ≤ 2 ^ C_r * (2 ^ C_r * (n + 2) ^ C_r) := Nat.mul_le_mul_left _ h2
    _ = (2 * 2) ^ C_r * (n + 2) ^ C_r := by rw [← Nat.mul_assoc, ← Nat.mul_pow]
    _ = 4 ^ C_r * (n + 2) ^ C_r := rfl

private theorem fDeriv_treeSize_cast {Γ₁ Γ₂ : List PForm} {φ : PForm}
    (h : Γ₁ = Γ₂) (d : FDeriv Γ₁ φ) : (h ▸ d : FDeriv Γ₂ φ).treeSize = d.treeSize := by
  subst h; rfl

private theorem listMaxFormSize_map_pFormToForm_le (H : List PForm) (B : Nat)
    (hB : ∀ φ ∈ H, φ.formSize ≤ B) :
    listMaxFormSize (H.map pFormToForm) ≤ B := by
  induction H with
  | nil => exact Nat.zero_le _
  | cons φ H' ih =>
      simp only [List.map_cons, listMaxFormSize, size_pFormToForm]
      exact Nat.max_le.mpr ⟨hB φ List.mem_cons_self, ih (fun ψ hψ => hB ψ (List.mem_cons_of_mem _ hψ))⟩

private theorem maxClauseLen_le_of_forall {n : Nat} (cnf : CNF n) (B : Nat)
    (hB : ∀ c ∈ cnf, c.length ≤ B) : maxClauseLen cnf ≤ B := by
  induction cnf with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
      dsimp only [maxClauseLen]
      exact Nat.max_le.mpr ⟨hB c List.mem_cons_self, ih (fun d hd => hB d (List.mem_cons_of_mem _ hd))⟩

/-- **Buss–Pudlák (`2001`) Exact Asymptotic Equivalence for Tree-Frege (`100%` `[propext, Quot.sound]`):**
A family of hypothesis lists `H : Nat → List PForm` with polynomial max hypothesis size admits
polynomial-size Tree-Frege (`FDeriv`) refutations if and only if Prover wins the unrestricted
Prover–Liar game from `initState ((H n).map pFormToForm)` in `O(log n)` rounds using `poly(n)`-size
queried formulas. -/
theorem buss_pudlak_treeFrege_iff_liar_rounds (H : Nat → List PForm)
    (C_h k_h : Nat) (hH : ∀ n, ∀ φ ∈ H n, φ.formSize ≤ C_h * (n + 2) ^ k_h) :
    (∃ C k : Nat, ∀ n : Nat, ∃ d : FDeriv (H n) .bot, d.treeSize ≤ C * (n + 2) ^ k) ↔
    (∃ C_r C_s k_s : Nat, ∀ n : Nat,
      ∃ T : ProverTree,
        T.rounds ≤ C_r * ceilLog2 (n + 2) + C_r ∧
        T.maxFormSize ≤ C_s * (n + 2) ^ k_s ∧
        T.WinsFrom (initState ((H n).map pFormToForm))) := by
  constructor
  · rintro ⟨C, k, hF⟩
    refine ⟨2 * k + 2 * ceilLog2 C + 11, C, k, fun n => ?_⟩
    obtain ⟨d, hd⟩ := hF n
    obtain ⟨T, hr, hsz, hw⟩ := treeFrege_to_log_prover_rounds d
    have hlog : ceilLog2 d.treeSize ≤ ceilLog2 C + k * ceilLog2 (n + 2) :=
      Nat.le_trans (ceilLog2_mono _ _ hd)
        (Nat.le_trans (ceilLog2_mul_le C ((n + 2) ^ k))
          (Nat.add_le_add_left (ceilLog2_pow_le (n + 2) k) _))
    refine ⟨T, ?_, Nat.le_trans hsz hd, hw⟩
    have h1 : 2 * k * ceilLog2 (n + 2) ≤ (2 * k + 2 * ceilLog2 C + 11) * ceilLog2 (n + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at h1
    omega
  · rintro ⟨C_r, C_s, k_s, hG⟩
    let K := max k_h k_s
    let C_m := C_h + C_s + 1
    let C_out := 51200 * lieHilbertSchemaConst * 4 ^ C_r * (C_r + C_r + 1) ^ 2 * C_m ^ 2
    let k_out := C_r + 2 + 2 * K
    refine ⟨C_out, k_out, fun n => ?_⟩
    obtain ⟨T, hr, hsz, hw⟩ := hG n
    let ⟨d₀, hd₀⟩ := proverTree_to_hilbert_fDeriv ((H n).map pFormToForm) T hw
    have hmap : ((H n).map pFormToForm).map formToPForm = H n := by
      rw [List.map_map]
      induction H n with
      | nil => rfl
      | cons φ xs ih => simp only [List.map_cons, Function.comp_apply, formToPForm_pFormToForm, ih]
    refine ⟨hmap ▸ d₀, ?_⟩
    rw [fDeriv_treeSize_cast hmap d₀]
    have hpos : 1 ≤ n + 2 := by omega
    have hL : T.leaves ≤ 4 ^ C_r * (n + 2) ^ C_r :=
      Nat.le_trans T.leaves_le_two_pow_rounds
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) hr) (two_pow_linear_log_poly C_r n))
    have hR : T.rounds + 1 ≤ (C_r + C_r + 1) * (n + 2) := by
      have hcl := ceilLog2_le_self (n + 2)
      have hm := Nat.mul_le_mul_left C_r hcl
      have hcr : C_r ≤ C_r * (n + 2) := Nat.le_mul_of_pos_right C_r (by omega)
      simp only [Nat.add_mul, Nat.one_mul]; omega
    have hR2 : (T.rounds + 1) ^ 2 ≤ (C_r + C_r + 1) ^ 2 * (n + 2) ^ 2 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hR 2
    have hM : max (listMaxFormSize ((H n).map pFormToForm)) T.maxFormSize + 1 ≤ C_m * (n + 2) ^ K := by
      have h1 : listMaxFormSize ((H n).map pFormToForm) ≤ C_h * (n + 2) ^ K :=
        Nat.le_trans (listMaxFormSize_map_pFormToForm_le (H n) _ (hH n))
          (Nat.mul_le_mul_left C_h (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have h2 : T.maxFormSize ≤ C_s * (n + 2) ^ K :=
        Nat.le_trans hsz (Nat.mul_le_mul_left C_s (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
      have h3 : 1 ≤ (n + 2) ^ K := Nat.pow_pos hpos
      have hm : max (listMaxFormSize ((H n).map pFormToForm)) T.maxFormSize ≤
          (C_h + C_s) * (n + 2) ^ K := by
        apply Nat.max_le.mpr
        constructor
        · rw [Nat.add_mul]; omega
        · rw [Nat.add_mul]; omega
      dsimp only [C_m]; simp only [Nat.add_mul, Nat.one_mul] at hm ⊢; omega
    have hM2 : (max (listMaxFormSize ((H n).map pFormToForm)) T.maxFormSize + 1) ^ 2 ≤
        C_m ^ 2 * (n + 2) ^ (2 * K) := by
      calc _ ≤ (C_m * (n + 2) ^ K) ^ 2 := Nat.pow_le_pow_left hM 2
        _ = C_m ^ 2 * ((n + 2) ^ K) ^ 2 := Nat.mul_pow _ _ 2
        _ = C_m ^ 2 * (n + 2) ^ (2 * K) := by rw [← Nat.pow_mul, Nat.mul_comm K 2]
    have hmul1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left
      (51200 * lieHilbertSchemaConst) hL) hR2) hM2
    refine Nat.le_trans hd₀ (Nat.le_trans hmul1 ?_)
    have hpow : (n + 2) ^ C_r * (n + 2) ^ 2 * (n + 2) ^ (2 * K) = (n + 2) ^ k_out := by
      dsimp only [k_out]; rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.le_of_eq (by
      calc _ = C_out * ((n + 2) ^ C_r * (n + 2) ^ 2 * (n + 2) ^ (2 * K)) := by
              dsimp only [C_out]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = C_out * (n + 2) ^ k_out := by rw [hpow])

/-- **Buss–Pudlák (`2001`) Exact Asymptotic Equivalence for Unrestricted CNF Frege:**
A family of CNFs `F : Nat → Σ m, CNF m` with polynomial clause length admits polynomial-size
unrestricted Gentzen `PK` refutations (`FregeRefutation`) if and only if Prover wins the
unrestricted Prover–Liar game from `cnfInitState (F n).2` in `O(log n)` rounds using `poly(n)`-size
queried formulas. -/
theorem buss_pudlak_cnf_frege_iff_liar_rounds (F : Nat → Σ m : Nat, CNF m)
    (C_cl k_cl : Nat) (hF : ∀ n, ∀ c ∈ (F n).2, c.length ≤ C_cl * (n + 2) ^ k_cl) :
    (∃ C k : Nat, ∀ n : Nat, ∃ π : FregeRefutation (F n).2, π.symbolSize ≤ C * (n + 2) ^ k) ↔
    (∃ C_r C_s k_s : Nat, ∀ n : Nat,
      ∃ T : ProverTree,
        T.rounds ≤ C_r * ceilLog2 (n + 2) + C_r ∧
        T.maxFormSize ≤ C_s * (n + 2) ^ k_s ∧
        T.WinsFrom (cnfInitState (F n).2)) := by
  constructor
  · rintro ⟨C, k, hP⟩
    refine ⟨10 * k + 10 * ceilLog2 C + 10, 6 * C + 4, k, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hP n
    obtain ⟨T, hr, hsz, hw⟩ := fregeRefutation_to_log_prover_rounds π
    have hlog : ceilLog2 π.symbolSize ≤ ceilLog2 C + k * ceilLog2 (n + 2) :=
      Nat.le_trans (ceilLog2_mono _ _ hπ)
        (Nat.le_trans (ceilLog2_mul_le C ((n + 2) ^ k))
          (Nat.add_le_add_left (ceilLog2_pow_le (n + 2) k) _))
    refine ⟨T, ?_, ?_, hw⟩
    · have h1 : 10 * k * ceilLog2 (n + 2) ≤ (10 * k + 10 * ceilLog2 C + 10) * ceilLog2 (n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at h1
      omega
    · have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      simp only [Nat.add_mul, Nat.mul_assoc]; omega
  · rintro ⟨C_r, C_s, k_s, hG⟩
    let K := max k_cl k_s
    let C_m := 3 * C_cl + C_s + 10
    let C_out := 64 * 4 ^ C_r * (C_r + C_r + 4) * C_m ^ 2
    let k_out := C_r + 1 + 2 * K
    refine ⟨C_out, k_out, fun n => ?_⟩
    obtain ⟨T, hr, hsz, hw⟩ := hG n
    obtain ⟨π, hπ⟩ := proverTree_to_cnf_fregeRefutation (F n).2 T hw
    refine ⟨π, Nat.le_trans hπ ?_⟩
    have hpos : 1 ≤ n + 2 := by omega
    have hL : T.leaves ≤ 4 ^ C_r * (n + 2) ^ C_r :=
      Nat.le_trans T.leaves_le_two_pow_rounds
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) hr) (two_pow_linear_log_poly C_r n))
    have hR : T.rounds + 4 ≤ (C_r + C_r + 4) * (n + 2) := by
      have hcl := ceilLog2_le_self (n + 2)
      have hm := Nat.mul_le_mul_left C_r hcl
      have hcr : C_r ≤ C_r * (n + 2) := Nat.le_mul_of_pos_right C_r (by omega)
      simp only [Nat.add_mul]; omega
    have hM : max T.maxFormSize (3 * maxClauseLen (F n).2 + 2) + 8 ≤ C_m * (n + 2) ^ K := by
      have h1 : maxClauseLen (F n).2 ≤ C_cl * (n + 2) ^ K :=
        Nat.le_trans (maxClauseLen_le_of_forall (F n).2 _ (hF n))
          (Nat.mul_le_mul_left C_cl (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have h2 : T.maxFormSize ≤ C_s * (n + 2) ^ K :=
        Nat.le_trans hsz (Nat.mul_le_mul_left C_s (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
      have h3 : 1 ≤ (n + 2) ^ K := Nat.pow_pos hpos
      have hm : max T.maxFormSize (3 * maxClauseLen (F n).2 + 2) ≤
          (3 * C_cl + C_s + 2) * (n + 2) ^ K := by
        apply Nat.max_le.mpr
        constructor
        · simp only [Nat.add_mul]; omega
        · simp only [Nat.add_mul, Nat.mul_assoc]; omega
      dsimp only [C_m]; simp only [Nat.add_mul, Nat.mul_assoc] at hm ⊢; omega
    have hM2 : (max T.maxFormSize (3 * maxClauseLen (F n).2 + 2) + 8) ^ 2 ≤
        C_m ^ 2 * (n + 2) ^ (2 * K) := by
      calc _ ≤ (C_m * (n + 2) ^ K) ^ 2 := Nat.pow_le_pow_left hM 2
        _ = C_m ^ 2 * ((n + 2) ^ K) ^ 2 := Nat.mul_pow _ _ 2
        _ = C_m ^ 2 * (n + 2) ^ (2 * K) := by rw [← Nat.pow_mul, Nat.mul_comm K 2]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hL) hR) hM2
    refine Nat.le_trans hmul ?_
    have hpow : (n + 2) ^ C_r * (n + 2) * (n + 2) ^ (2 * K) = (n + 2) ^ k_out := by
      dsimp only [k_out]
      rw [← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.le_of_eq (by
      calc _ = C_out * ((n + 2) ^ C_r * (n + 2) * (n + 2) ^ (2 * K)) := by
              dsimp only [C_out]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = C_out * (n + 2) ^ k_out := by rw [hpow])

/-! ## Section 4: Theorem 3 — Bounded-Depth `AC⁰`-Frege Game & `PHP_n` Depth Separation -/

/-- **Theorem 3A (`ac0Frege_poly_iff_constDepth_log_liar`):**
A polynomial-clause-length CNF family `F` has constant-depth polynomial-size `AC⁰`-Frege
refutations if and only if Prover wins the constant-depth, polynomial-query-size Prover–Liar game
`DepthBoundedLiarGame d (C_s * (n + 2) ^ k_s)` in `O(log n)` rounds. -/
theorem ac0Frege_poly_iff_constDepth_log_liar (F : Nat → Σ m : Nat, CNF m)
    (C_cl k_cl : Nat) (hF : ∀ n, ∀ c ∈ (F n).2, c.length ≤ C_cl * (n + 2) ^ k_cl) :
    (∃ d C k : Nat, ∀ n : Nat,
      ∃ π : AC0FregeRefutation (F n).2 d, π.symbolSize ≤ C * (n + 2) ^ k) ↔
    (∃ d C_r C_s k_s : Nat, ∀ n : Nat,
      ProverWinsDepthBounded d (C_s * (n + 2) ^ k_s)
        (C_r * ceilLog2 (n + 2) + C_r) (cnfInitState (F n).2)) := by
  constructor
  · rintro ⟨d, C, k, hP⟩
    refine ⟨d + 2, 10 * k + 10 * ceilLog2 C + 10, 6 * C + 4, k, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hP n
    obtain ⟨T, hr, hq, hw⟩ := ac0Frege_to_log_prover_rounds π
    have hlog : ceilLog2 π.symbolSize ≤ ceilLog2 C + k * ceilLog2 (n + 2) :=
      Nat.le_trans (ceilLog2_mono _ _ hπ)
        (Nat.le_trans (ceilLog2_mul_le C ((n + 2) ^ k))
          (Nat.add_le_add_left (ceilLog2_pow_le (n + 2) k) _))
    have hsz : 6 * π.symbolSize + 4 ≤ (6 * C + 4) * (n + 2) ^ k := by
      have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      simp only [Nat.add_mul, Nat.mul_assoc]; omega
    refine ⟨T, ?_, ?_, hw⟩
    · have h1 : 10 * k * ceilLog2 (n + 2) ≤ (10 * k + 10 * ceilLog2 C + 10) * ceilLog2 (n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at h1
      omega
    · clear hr hw
      induction T with
      | leaf => trivial
      | query θ t₀ t₁ ih₀ ih₁ =>
          exact ⟨⟨hq.1.1, Nat.le_trans hq.1.2 hsz⟩, ih₀ hq.2.1, ih₁ hq.2.2⟩
  · rintro ⟨d, C_r, C_s, k_s, hG⟩
    let K := max k_cl k_s
    let C_m := 3 * C_cl + C_s + 10
    let C_out := 64 * 4 ^ C_r * (C_r + C_r + 4) * C_m ^ 2
    let k_out := C_r + 1 + 2 * K
    refine ⟨max d 1, C_out, k_out, fun n => ?_⟩
    obtain ⟨T, hr, hq, hw⟩ := hG n
    obtain ⟨π, hπ⟩ := proverTree_to_ac0Frege_refutation (F n).2 d (C_s * (n + 2) ^ k_s) T hq hw
    refine ⟨π, Nat.le_trans hπ ?_⟩
    have hpos : 1 ≤ n + 2 := by omega
    have hL : T.leaves ≤ 4 ^ C_r * (n + 2) ^ C_r :=
      Nat.le_trans T.leaves_le_two_pow_rounds
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) hr) (two_pow_linear_log_poly C_r n))
    have hR : T.rounds + 4 ≤ (C_r + C_r + 4) * (n + 2) := by
      have hcl := ceilLog2_le_self (n + 2)
      have hm := Nat.mul_le_mul_left C_r hcl
      have hcr : C_r ≤ C_r * (n + 2) := Nat.le_mul_of_pos_right C_r (by omega)
      simp only [Nat.add_mul]; omega
    have hM : max (C_s * (n + 2) ^ k_s) (3 * maxClauseLen (F n).2 + 2) + 8 ≤ C_m * (n + 2) ^ K := by
      have h1 : maxClauseLen (F n).2 ≤ C_cl * (n + 2) ^ K :=
        Nat.le_trans (maxClauseLen_le_of_forall (F n).2 _ (hF n))
          (Nat.mul_le_mul_left C_cl (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have h2 : C_s * (n + 2) ^ k_s ≤ C_s * (n + 2) ^ K :=
        Nat.mul_le_mul_left C_s (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _))
      have h3 : 1 ≤ (n + 2) ^ K := Nat.pow_pos hpos
      have hm : max (C_s * (n + 2) ^ k_s) (3 * maxClauseLen (F n).2 + 2) ≤
          (3 * C_cl + C_s + 2) * (n + 2) ^ K := by
        apply Nat.max_le.mpr
        constructor
        · simp only [Nat.add_mul]; omega
        · simp only [Nat.add_mul, Nat.mul_assoc]; omega
      dsimp only [C_m]; simp only [Nat.add_mul, Nat.mul_assoc] at hm ⊢; omega
    have hM2 : (max (C_s * (n + 2) ^ k_s) (3 * maxClauseLen (F n).2 + 2) + 8) ^ 2 ≤
        C_m ^ 2 * (n + 2) ^ (2 * K) := by
      calc _ ≤ (C_m * (n + 2) ^ K) ^ 2 := Nat.pow_le_pow_left hM 2
        _ = C_m ^ 2 * ((n + 2) ^ K) ^ 2 := Nat.mul_pow _ _ 2
        _ = C_m ^ 2 * (n + 2) ^ (2 * K) := by rw [← Nat.pow_mul, Nat.mul_comm K 2]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hL) hR) hM2
    refine Nat.le_trans hmul ?_
    have hpow : (n + 2) ^ C_r * (n + 2) * (n + 2) ^ (2 * K) = (n + 2) ^ k_out := by
      dsimp only [k_out]
      rw [← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.le_of_eq (by
      calc _ = C_out * ((n + 2) ^ C_r * (n + 2) * (n + 2) ^ (2 * K)) := by
              dsimp only [C_out]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = C_out * (n + 2) ^ k_out := by rw [hpow])

/-- **Theorem 3B (`php_unrestricted_liar_log_rounds`):**
In the unrestricted Prover–Liar game on `phpCNF n`, Prover wins in `O(log n)` rounds
(`≤ 190 * ceilLog2 (n + 2) + 500`) using polynomial-size formulas (`≤ 2 ^ 52 * (n + 2) ^ 19`),
directly via Buss (`1987`) (`BussFregePHP.buss_frege_php_poly_proof`). -/
theorem php_unrestricted_liar_log_rounds (n : Nat) :
    ∃ T : ProverTree,
      T.rounds ≤ 190 * ceilLog2 (n + 2) + 500 ∧
      T.maxFormSize ≤ 2 ^ 52 * (n + 2) ^ 19 ∧
      T.WinsFrom (cnfInitState (phpCNF n)) := by
  obtain ⟨π, hπ⟩ := BussFregePHP.buss_frege_php_poly_proof n
  obtain ⟨T, hr, hsz, hw⟩ := fregeRefutation_to_log_prover_rounds π
  have hlog : ceilLog2 π.symbolSize ≤ 49 + 19 * ceilLog2 (n + 2) := by
    have h1 := ceilLog2_mono _ _ hπ
    have h2 := ceilLog2_mul_le (2 ^ 49) ((n + 2) ^ 19)
    rw [ceilLog2_two_pow] at h2
    have h3 := ceilLog2_pow_le (n + 2) 19
    omega
  refine ⟨T, by omega, ?_, hw⟩
  have hpos : 1 ≤ (n + 2) ^ 19 := Nat.pow_pos (by omega)
  have h52 : 2 ^ 52 = 8 * 2 ^ 49 := by decide
  rw [h52, Nat.mul_assoc]
  omega

/-! ### Theorem 3C: Lifting Pudlák–Impagliazzo `DelayerStrategy` to Depth-`0` Formula Queries -/

private def extPartialAssign {n : Nat} (ρ : PartialAssign n) (v0 : Option (Fin n × Bool))
    (k : Nat) : Bool :=
  if h : k < n then
    match ρ ⟨k, h⟩ with
    | some b => b
    | none =>
        match v0 with
        | some (w, bw) => if k = w.val then bw else false
        | none => false
  else false

private theorem extPartialAssign_agrees {n : Nat} (ρ : PartialAssign n) (v0 : Option (Fin n × Bool))
    (i : Fin n) (b : Bool) (h : ρ i = some b) : extPartialAssign ρ v0 i.val = b := by
  dsimp only [extPartialAssign]
  rw [dite_eq_left_of_eq_true (eq_true i.isLt), h]

private theorem exists_ext_satisfying_clause {n : Nat} (ρ : PartialAssign n) (c : Clause n)
    (hnot : c.falsifiedBy ρ = false) :
    ∃ v0 : Option (Fin n × Bool), (clauseToForm c).eval (extPartialAssign ρ v0) = true := by
  have hnotall : ¬∀ l ∈ c, ρ l.var = some (!l.sign) := fun hall => by
    have ht : c.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c).mpr hall
    rw [ht] at hnot; cases hnot
  have hex : ∃ l ∈ c, ρ l.var ≠ some (!l.sign) := by
    induction c with
    | nil => exact False.elim (hnotall fun _ h => nomatch h)
    | cons l ls ih =>
        rcases Decidable.em (ρ l.var = some (!l.sign)) with heq | hne
        · have hnot' : Clause.falsifiedBy ρ ls = false := by
            cases hls : Clause.falsifiedBy ρ ls with
            | false => rfl
            | true =>
                exfalso; apply hnotall; intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact heq
                · exact (Clause.falsifiedBy_iff ρ ls).mp hls x htl
          obtain ⟨l', hl', hne'⟩ := ih hnot' (fun h => hnotall fun x hx =>
            (List.mem_cons.mp hx).elim (fun e => e ▸ heq) (h x))
          exact ⟨l', List.mem_cons_of_mem _ hl', hne'⟩
        · exact ⟨l, List.mem_cons_self, hne⟩
  obtain ⟨l, hl, hne⟩ := hex
  cases hρ : ρ l.var with
  | some b =>
      have hbs : b = l.sign := by
        cases b <;> cases hls : l.sign
        · rfl
        · rw [hls] at hne; exact False.elim (hne hρ)
        · rw [hls] at hne; exact False.elim (hne hρ)
        · rfl
      refine ⟨none, ?_⟩
      rw [eval_clauseToForm]
      dsimp only [Clause.eval]
      rw [List.any_eq_true]
      refine ⟨l, hl, ?_⟩
      dsimp only [Lit.eval]
      rw [extPartialAssign_agrees ρ none l.var b hρ, hbs, beq_self_eq_true]
  | none =>
      refine ⟨some (l.var, l.sign), ?_⟩
      rw [eval_clauseToForm]
      dsimp only [Clause.eval]
      rw [List.any_eq_true]
      refine ⟨l, hl, ?_⟩
      dsimp only [Lit.eval, extPartialAssign]
      rw [dite_eq_left_of_eq_true (eq_true l.var.isLt), hρ]
      simp only [↓reduceIte, beq_self_eq_true]

private def depthZeroEntryOK {n : Nat} (ρ : PartialAssign n) (ψ : Form) (b : Bool) : Prop :=
  ψ.altDepth = 0 ∧
  match altDepthZeroBase ψ with
  | .inl c0 => b = c0
  | .inr (v, sgn) =>
      if h : v < n then ρ ⟨v, h⟩ = some (b == sgn) else (b == sgn) = false

private theorem depthZeroEntryOK_eval {n : Nat} {ρ : PartialAssign n} {ψ : Form} {b : Bool}
    (hok : depthZeroEntryOK ρ ψ b) (v0 : Option (Fin n × Bool)) :
    ψ.eval (extPartialAssign ρ v0) = b := by
  have hev := eval_of_altDepth_zero hok.1 (extPartialAssign ρ v0)
  have h2 := hok.2
  cases hb : altDepthZeroBase ψ with
  | inl c0 =>
      rw [hb] at hev h2; dsimp only at hev h2; rw [hev, h2]
  | inr vs =>
      rcases vs with ⟨v, sgn⟩
      rw [hb] at hev h2; dsimp only at hev h2
      rcases Decidable.em (v < n) with hv | hv
      · rw [dite_eq_left_of_eq_true (eq_true hv)] at h2
        have hext := extPartialAssign_agrees ρ v0 ⟨v, hv⟩ (b == sgn) h2
        rw [hev, hext]; cases b <;> cases sgn <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false hv)] at h2
        have hext : extPartialAssign ρ v0 v = false := by
          dsimp only [extPartialAssign]; rw [dite_eq_right_of_eq_false (eq_false hv)]
        rw [hev, hext]; cases b <;> cases sgn <;> first | rfl | cases h2

private theorem depthZeroEntryOK_assignSet {n : Nat} {ρ : PartialAssign n} {w : Fin n}
    (hnone : ρ w = none) (bw : Bool) {ψ : Form} {b : Bool}
    (hok : depthZeroEntryOK ρ ψ b) : depthZeroEntryOK (assignSet ρ w bw) ψ b := by
  refine ⟨hok.1, ?_⟩
  have h2 := hok.2
  cases hb : altDepthZeroBase ψ with
  | inl c0 => rw [hb] at h2; exact h2
  | inr vs =>
      rcases vs with ⟨v, sgn⟩
      rw [hb] at h2; dsimp only at h2 ⊢
      rcases Decidable.em (v < n) with hv | hv
      · rw [dite_eq_left_of_eq_true (eq_true hv)] at h2 ⊢
        have hne : (⟨v, hv⟩ : Fin n) ≠ w := fun heq => by rw [heq, hnone] at h2; cases h2
        rw [assignSet_ne _ hne]; exact h2
      · rw [dite_eq_right_of_eq_false (eq_false hv)] at h2 ⊢; exact h2

private theorem clauseToForm_is_or_of_len_ge_two {n : Nat} {c : Clause n} (h2 : 2 ≤ c.length) :
    ∃ α β : Form, clauseToForm c = .or α β := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, rest⟩⟩
  · dsimp only [List.length_nil] at h2; omega
  · dsimp only [List.length_cons, List.length_nil] at h2; omega
  · dsimp only [clauseToForm]
    rw [List.map_cons, List.map_cons, balancedOr]
    exact ⟨_, _, rfl⟩

/-- **Theorem 3C (`delayerStrategy_to_budgetLiar_depthZero`):**
Embeds any Pudlák–Impagliazzo `DelayerStrategy cnf` (on a CNF with clause length `≥ 2`) into a
`RemainingBudgetLiarStrategy` against arbitrary-size alternation-depth-`0` propositional queries
(`fun θ => θ.altDepth = 0`). -/
def delayerStrategy_to_budgetLiar_depthZero {n : Nat} {cnf : CNF n}
    (h2 : ∀ c ∈ cnf, 2 ≤ c.length)
    (D : DelayerStrategy cnf) : RemainingBudgetLiarStrategy (fun θ : Form => θ.altDepth = 0) where
  State := D.State
  rem := D.pot
  Inv s τ := D.Inv s ∧ ∀ p ∈ τ,
    (∃ c ∈ cnf, p = (clauseToForm c, true)) ∨ depthZeroEntryOK (D.assignOf s) p.1 p.2
  no_lie s τ hinv hpos hlie := by
    obtain ⟨hs, hτ⟩ := hinv
    have hnf := D.no_falsified s hs hpos
    have hcl_not_fal : ∀ c ∈ cnf, c.falsifiedBy (D.assignOf s) = false := fun c hc => by
      cases hf : c.falsifiedBy (D.assignOf s) with
      | false => rfl
      | true =>
          have htr : cnf.hasFalsifiedClause (D.assignOf s) = true :=
            List.any_eq_true.mpr ⟨c, hc, hf⟩
          rw [htr] at hnf; cases hnf
    have hclause_or : ∀ c ∈ cnf, ∃ α β : Form, clauseToForm c = .or α β := fun c hc =>
      clauseToForm_is_or_of_len_ge_two (h2 c hc)
    have h_no_clause_false : ∀ {ψ : Form}, (ψ, false) ∈ τ → depthZeroEntryOK (D.assignOf s) ψ false := by
      intro ψ hp
      rcases hτ (ψ, false) hp with ⟨_, _, heq⟩ | hok
      · cases heq
      · exact hok
    have h_dz_of_nonOr : ∀ {ψ : Form} {b : Bool}, (ψ, b) ∈ τ →
        (∀ α β : Form, ψ ≠ .or α β) → depthZeroEntryOK (D.assignOf s) ψ b := by
      intro ψ b hp hno
      rcases hτ (ψ, b) hp with ⟨c, hc, heq⟩ | hok
      · obtain ⟨α, β, hor⟩ := hclause_or c hc
        have h1 : ψ = .or α β := by rw [(Prod.mk.inj heq).1, hor]
        exact False.elim (hno α β h1)
      · exact hok
    have eval_pair : ∀ {ψ : Form} {b : Bool}, (ψ, b) ∈ τ →
        ∃ α : Nat → Bool, ψ.eval α = b ∧
          ∀ {χ : Form} {b' : Bool}, depthZeroEntryOK (D.assignOf s) χ b' → χ.eval α = b' := by
      intro ψ b hp
      rcases hτ (ψ, b) hp with ⟨c, hc, heq⟩ | hok
      · cases heq
        obtain ⟨v0, hv0⟩ := exists_ext_satisfying_clause (D.assignOf s) c (hcl_not_fal c hc)
        exact ⟨extPartialAssign (D.assignOf s) v0, hv0, fun hok' => depthZeroEntryOK_eval hok' v0⟩
      · exact ⟨extPartialAssign (D.assignOf s) none, depthZeroEntryOK_eval hok none,
          fun hok' => depthZeroEntryOK_eval hok' none⟩
    cases hlie with
    | clash ψ ht hf =>
        obtain ⟨α, h1, h2⟩ := eval_pair ht
        have h3 := h2 (h_no_clause_false hf)
        rw [h1] at h3; cases h3
    | botTrue hb =>
        obtain ⟨α, h1, _⟩ := eval_pair hb
        cases h1
    | negSame α b hn ha =>
        have hok_n := h_dz_of_nonOr hn (fun _ _ h => by cases h)
        have hα0 : α.altDepth = 0 := hok_n.1
        have hok_a : depthZeroEntryOK (D.assignOf s) α b :=
          h_dz_of_nonOr ha (fun β γ h => by rw [h] at hα0; have := Form.altDepth_or_pos β γ; omega)
        have h1 := depthZeroEntryOK_eval hok_n none
        have h2 := depthZeroEntryOK_eval hok_a none
        dsimp only [Form.eval] at h1; rw [h2] at h1; cases b <;> cases h1
    | andTrueLeft α β hab _ =>
        have hok := h_dz_of_nonOr hab (fun _ _ h => by cases h)
        have := Form.altDepth_and_pos α β; have := hok.1; omega
    | andTrueRight α β hab _ =>
        have hok := h_dz_of_nonOr hab (fun _ _ h => by cases h)
        have := Form.altDepth_and_pos α β; have := hok.1; omega
    | andFalse α β hab _ _ =>
        have hok := h_no_clause_false hab
        have := Form.altDepth_and_pos α β; have := hok.1; omega
    | orTrue α β hab ha hb =>
        obtain ⟨αv, h1, h2⟩ := eval_pair hab
        have h3 := h2 (h_no_clause_false ha)
        have h4 := h2 (h_no_clause_false hb)
        dsimp only [Form.eval] at h1; rw [h3, h4] at h1; cases h1
    | orFalseLeft α β hab _ =>
        have hok := h_no_clause_false hab
        have := Form.altDepth_or_pos α β; have := hok.1; omega
    | orFalseRight α β hab _ =>
        have hok := h_no_clause_false hab
        have := Form.altDepth_or_pos α β; have := hok.1; omega
    | impTrue α β hab _ _ =>
        have hok := h_dz_of_nonOr hab (fun _ _ h => by cases h)
        have := hok.1; simp only [Form.altDepth_imp] at this; omega
    | impFalseLeft α β hab _ =>
        have hok := h_no_clause_false hab
        have := hok.1; simp only [Form.altDepth_imp] at this; omega
    | impFalseRight α β hab _ =>
        have hok := h_no_clause_false hab
        have := hok.1; simp only [Form.altDepth_imp] at this; omega
  step s τ hinv hpos θ hθ := by
    obtain ⟨hs, hτ⟩ := hinv
    have hkeep : ∀ (s' : D.State), D.Inv s' →
        (∀ p ∈ τ, (∃ c ∈ cnf, p = (clauseToForm c, true)) ∨ depthZeroEntryOK (D.assignOf s') p.1 p.2) →
        ∀ b : Bool, depthZeroEntryOK (D.assignOf s') θ b →
        D.Inv s' ∧ ∀ p ∈ (θ, b) :: τ,
          (∃ c ∈ cnf, p = (clauseToForm c, true)) ∨ depthZeroEntryOK (D.assignOf s') p.1 p.2 :=
      fun s' hs' hτ' b hb => ⟨hs', fun p hp =>
        (List.mem_cons.mp hp).elim (fun e => e ▸ Or.inr hb) (hτ' p)⟩
    cases hbase : altDepthZeroBase θ with
    | inl c0 =>
        have hok : depthZeroEntryOK (D.assignOf s) θ c0 := ⟨hθ, by rw [hbase]⟩
        cases c0 with
        | false => exact Or.inl ⟨s, hkeep s hs hτ false hok, Nat.le_refl _⟩
        | true => exact Or.inr (Or.inl ⟨s, hkeep s hs hτ true hok, Nat.le_refl _⟩)
    | inr vs =>
        rcases vs with ⟨v, sgn⟩
        rcases Decidable.em (v < n) with hv | hv
        · cases hρ : D.assignOf s ⟨v, hv⟩ with
          | some bv =>
              let ans : Bool := bv == sgn
              have hok : depthZeroEntryOK (D.assignOf s) θ ans := by
                refine ⟨hθ, ?_⟩
                rw [hbase]; dsimp only
                rw [dite_eq_left_of_eq_true (eq_true hv), hρ]
                cases bv <;> cases sgn <;> rfl
              cases hans : ans with
              | false => exact Or.inl ⟨s, hkeep s hs hτ false (hans ▸ hok), Nat.le_refl _⟩
              | true => exact Or.inr (Or.inl ⟨s, hkeep s hs hτ true (hans ▸ hok), Nat.le_refl _⟩)
          | none =>
              have liftInv : ∀ (s' : D.State) (bw : Bool), D.Inv s' →
                  D.assignOf s' = assignSet (D.assignOf s) ⟨v, hv⟩ bw →
                  D.Inv s' ∧ ∀ p ∈ (θ, bw == sgn) :: τ,
                    (∃ c ∈ cnf, p = (clauseToForm c, true)) ∨ depthZeroEntryOK (D.assignOf s') p.1 p.2 := by
                intro s' bw hs' ha'
                refine hkeep s' hs' (fun p hp => (hτ p hp).elim Or.inl fun hok =>
                  Or.inr (ha' ▸ depthZeroEntryOK_assignSet hρ bw hok)) (bw == sgn) ⟨hθ, ?_⟩
                rw [hbase]; dsimp only
                rw [dite_eq_left_of_eq_true (eq_true hv), ha', assignSet_self]
                cases bw <;> cases sgn <;> rfl
              rcases D.move s hs hpos ⟨v, hv⟩ hρ with
                ⟨s₀, hs₀, ha₀, hp₀⟩ | ⟨s₁, hs₁, ha₁, hp₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hp₀, hp₁⟩
              · cases sgn with
                | true => exact Or.inl ⟨s₀, liftInv s₀ false hs₀ ha₀, hp₀⟩
                | false => exact Or.inr (Or.inl ⟨s₀, liftInv s₀ false hs₀ ha₀, hp₀⟩)
              · cases sgn with
                | true => exact Or.inr (Or.inl ⟨s₁, liftInv s₁ true hs₁ ha₁, hp₁⟩)
                | false => exact Or.inl ⟨s₁, liftInv s₁ true hs₁ ha₁, hp₁⟩
              · cases sgn with
                | true => exact Or.inr (Or.inr ⟨s₀, s₁, liftInv s₀ false hs₀ ha₀,
                    liftInv s₁ true hs₁ ha₁, hp₀, hp₁⟩)
                | false => exact Or.inr (Or.inr ⟨s₁, s₀, liftInv s₁ true hs₁ ha₁,
                    liftInv s₀ false hs₀ ha₀, hp₁, hp₀⟩)
        · let ans : Bool := !sgn
          have hok : depthZeroEntryOK (D.assignOf s) θ ans := by
            refine ⟨hθ, ?_⟩
            rw [hbase]; dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hv)]
            cases sgn <;> rfl
          cases hans : ans with
          | false => exact Or.inl ⟨s, hkeep s hs hτ false (hans ▸ hok), Nat.le_refl _⟩
          | true => exact Or.inr (Or.inl ⟨s, hkeep s hs hτ true (hans ▸ hok), Nat.le_refl _⟩)

private theorem phpCNF_clause_len_bounds (n : Nat) :
    ∀ c ∈ phpCNF n, c.length ≤ n + 2 ∧ (2 ≤ n → 2 ≤ c.length) := by
  intro c hc
  simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hc
  rcases hc with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨_, _⟩, j, _, rfl⟩
  · simp only [phpTotalityClause, List.length_map, List.length_finRange]
    exact ⟨by omega, fun hn => hn⟩
  · simp only [phpInjectivityClause, List.length_cons, List.length_nil]
    exact ⟨by omega, fun _ => Nat.le_refl 2⟩

/-- **Depth-`0` Exponential Leaf Lower Bound on `PHP_n`:**
For every `n ≥ 2`, every winning `ProverTree` from `cnfInitState (phpCNF n)` restricted to
alternation-depth-`0` queries (of ANY size!) has at least `2 ^ n` leaves (hence `≥ n` rounds). -/
theorem php_depthZero_proverTree_exp_leaves (n : Nat) (hn : 2 ≤ n)
    (T : ProverTree) (hq : T.AllQueries (fun θ => θ.altDepth = 0))
    (hw : T.WinsFrom (cnfInitState (phpCNF n))) :
    2 ^ n ≤ T.leaves ∧ n ≤ T.rounds := by
  let B := delayerStrategy_to_budgetLiar_depthZero (fun c hc => (phpCNF_clause_len_bounds n c hc).2 hn)
    (phpDelayer n)
  let s₀ : PHPState n := ⟨emptyAssign ((n + 1) * n), []⟩
  have hinv : B.Inv s₀ (cnfInitState (phpCNF n)) := by
    refine ⟨⟨fun _ _ _ h _ => (by cases h), fun _ _ _ h _ => (by cases h),
      fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun p hp => ?_⟩
    simp only [cnfInitState, initState, List.mem_map] at hp
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hp
    exact Or.inl ⟨c, hc, rfl⟩
  have hrem : n ≤ B.rem s₀ := by
    simp only [B, delayerStrategy_to_budgetLiar_depthZero, phpDelayer, s₀, List.length_nil]; omega
  have hleaves := B.implies_exp_prover_tree_leaves n s₀ (cnfInitState (phpCNF n)) hinv hrem T hq hw
  refine ⟨hleaves, ?_⟩
  have h2 := Nat.le_trans hleaves T.leaves_le_two_pow_rounds
  match Nat.decLe n T.rounds with
  | isTrue h => exact h
  | isFalse hlt =>
      exfalso
      have hlt2 : 2 ^ T.rounds < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      omega

/-- **Depth-`0` Liar Survival on `PHP_n`:**
For every `n ≥ 2` and every size bound `S`, Liar unconditionally survives `n - 1` rounds of the
depth-`0` Prover–Liar game on `cnfInitState (phpCNF n)`. -/
theorem php_depthZero_liar_survives (n S : Nat) (hn : 2 ≤ n) :
    LiarSurvivesDepthBounded 0 S (n - 1) (cnfInitState (phpCNF n)) := by
  have hnw : ¬ProverWinsDepthBounded 0 S (n - 1) (cnfInitState (phpCNF n)) := by
    rintro ⟨T, hr, hq, hw⟩
    have hq0 : T.AllQueries (fun θ => θ.altDepth = 0) := by
      clear hr hw
      induction T with
      | leaf => trivial
      | query θ t₀ t₁ ih₀ ih₁ =>
          exact ⟨Nat.eq_zero_of_le_zero hq.1.1, ih₀ hq.2.1, ih₁ hq.2.2⟩
    have hge := (php_depthZero_proverTree_exp_leaves n hn T hq0 hw).2
    omega
  cases hb : proverWinsAllowedBool (boundedForms ((n + 1) * n) 0 S) (n - 1)
      (cnfInitState (phpCNF n)) with
  | false =>
      have hsurv := liarSurvivesAllowed_of_bool_false (boundedForms ((n + 1) * n) 0 S)
        (n - 1) (cnfInitState (phpCNF n)) hb
      refine liarSurvivesAllowed_clamp_shadow ((n + 1) * n) 0 S (n - 1) _ ?_
      rw [clampState_eq_self_of_varsBounded (varsBoundedState_cnfInitState (phpCNF n))]
      exact hsurv
  | true =>
      exfalso; apply hnw
      exact (proverWinsDepthBounded_iff_allowed_boundedForms
        (varsBoundedState_cnfInitState (phpCNF n))).mpr
        ⟨extractProverStrategyAllowed _ _ _ hb⟩

/-! ### Theorem 3D: Unconditional Constant-Depth `AC⁰` Prover–Liar Lower Bound & `PHP_n` Separation -/

private theorem two_mul_sq_le_two_pow : ∀ u : Nat, 7 ≤ u → 2 * u ^ 2 ≤ 2 ^ u
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h => by omega
  | 7, _ => by decide
  | u + 8, _ => by
      have ih := two_mul_sq_le_two_pow (u + 7) (by omega)
      have hsq : (u + 8) ^ 2 = (u + 7) ^ 2 + 2 * (u + 7) + 1 := by
        rw [show u + 8 = (u + 7) + 1 by omega, Nat.pow_two, Nat.pow_two,
          Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hdom : 2 * (u + 7) + 1 ≤ (u + 7) ^ 2 := by
        rw [Nat.pow_two]
        have := Nat.mul_le_mul_right (u + 7) (by omega : 4 ≤ u + 7); omega
      rw [Nat.pow_succ 2 (u + 7), hsq]; omega

private theorem mul_ceilLog2_le_of_sq_le (A m : Nat) (hA : 32 ≤ A) (hm : A ^ 2 ≤ m) :
    A * ceilLog2 (m + 1) ≤ m := by
  let t := ceilLog2 (m + 1)
  match Nat.decLe t A with
  | isTrue hle =>
      have h1 : A * t ≤ A * A := Nat.mul_le_mul_left A hle
      rw [← Nat.pow_two] at h1
      exact Nat.le_trans h1 hm
  | isFalse hgt =>
      have ht1 : 1 ≤ t := by omega
      have h2m : 2 ^ (t - 1) ≤ m := by
        have hlt : ¬(m + 1 ≤ 2 ^ (t - 1)) := fun hle => by
          have := ceilLog2_le_of_le_two_pow hle
          dsimp only [t] at this; omega
        omega
      have hsq : 2 * (t - 1) ^ 2 ≤ 2 ^ (t - 1) := two_mul_sq_le_two_pow (t - 1) (by omega)
      have hAt : A * t ≤ 2 * (t - 1) ^ 2 := by
        have h1 : A ≤ t - 1 := by omega
        have h2 : t ≤ 2 * (t - 1) := by omega
        calc A * t ≤ (t - 1) * (2 * (t - 1)) := Nat.mul_le_mul h1 h2
          _ = 2 * ((t - 1) * (t - 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 2 * (t - 1) ^ 2 := by rw [Nat.pow_two]
      exact Nat.le_trans hAt (Nat.le_trans hsq h2m)

/-- **Theorem 3D (`ac0_liar_game_php_lower_bound`):**
For every constant query depth `d`, setting `E := 5 ^ (max d 1 + 2)` and
`N₀ := ((16 * E + 16) ^ 2) ^ E`, for EVERY `n ≥ N₀`, every query size bound
`S < 2 ^ (natRoot E n / 8)`, and every round count `r < natRoot E n / 8`:
- Prover CANNOT win `DepthBoundedLiarGame d S` on `cnfInitState (phpCNF n)` in `r` rounds, and
- Liar unconditionally survives `r` rounds (`LiarSurvivesDepthBounded d S r (cnfInitState (phpCNF n))`),
establishing an `Ω(n ^ (1 / 5 ^ (max d 1 + 2)))` round lower bound against subexponential-size
constant-depth queries. -/
theorem ac0_liar_game_php_lower_bound (d : Nat) :
    let E := 5 ^ (max d 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    ∀ (n S r : Nat), N₀ ≤ n → S < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
      ¬ProverWinsDepthBounded d S r (cnfInitState (phpCNF n)) ∧
      LiarSurvivesDepthBounded d S r (cnfInitState (phpCNF n)) := by
  intro E N₀ n S r hn hS hr
  let d' := max d 1
  have hE1 : 1 ≤ E := Nat.pow_pos (by decide)
  have hE5 : 125 ≤ E := by
    have : 3 ≤ d' + 2 := by dsimp only [d']; omega
    calc 125 = 5 ^ 3 := rfl
      _ ≤ 5 ^ (d' + 2) := Nat.pow_le_pow_right (by decide) this
  let m := natRoot E n
  have hm_ge : (16 * E + 16) ^ 2 ≤ m := natRoot_ge_of_pow_le hE1 hn
  have hm_big : 4096 ≤ m := by
    have : 64 ≤ 16 * E + 16 := by omega
    have hsq : 4096 ≤ (16 * E + 16) ^ 2 := by
      calc 4096 = 64 ^ 2 := rfl
        _ ≤ (16 * E + 16) ^ 2 := Nat.pow_le_pow_left this 2
    exact Nat.le_trans hsq hm_ge
  have hnw : ¬ProverWinsDepthBounded d S r (cnfInitState (phpCNF n)) := by
    rintro ⟨T, hTr, hTq, hTw⟩
    obtain ⟨π, hπ_ub⟩ := proverTree_to_ac0Frege_refutation (phpCNF n) d S T hTq hTw
    have h4E : 4 ^ E ≤ n := by
      have h4 : 4 ≤ (16 * E + 16) ^ 2 := by
        have h4a : 4 ≤ 16 * E + 16 := by omega
        calc 4 ≤ 4 ^ 2 := by decide
          _ ≤ (16 * E + 16) ^ 2 := Nat.pow_le_pow_left h4a 2
      exact Nat.le_trans (Nat.pow_le_pow_left h4 E) hn
    have hπ_lb : 2 ^ m ≤ π.symbolSize :=
      (AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound d' n h4E π).2
    have hclog : (16 * E + 16) * ceilLog2 (m + 1) ≤ m :=
      mul_ceilLog2_le_of_sq_le (16 * E + 16) m (by omega) hm_ge
    have hEt : E * ceilLog2 (m + 1) ≤ m / 16 := by
      have : 16 * (E * ceilLog2 (m + 1)) ≤ m := by
        rw [← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 16 * E ≤ 16 * E + 16)) hclog
      omega
    have hn_ub : n < 2 ^ (m / 16) := by
      have h1 : n < (m + 1) ^ E := lt_succ_natRoot_pow E n hE1
      have h2 : (m + 1) ^ E ≤ (2 ^ ceilLog2 (m + 1)) ^ E :=
        Nat.pow_le_pow_left (le_two_pow_ceilLog2 (m + 1) (Nat.succ_pos m)) E
      rw [← Nat.pow_mul, Nat.mul_comm] at h2
      have h3 : 2 ^ (E * ceilLog2 (m + 1)) ≤ 2 ^ (m / 16) :=
        Nat.pow_le_pow_right (by decide) hEt
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    have hcl_max : maxClauseLen (phpCNF n) ≤ n + 2 :=
      maxClauseLen_le_of_forall (phpCNF n) (n + 2) (fun c hc => (phpCNF_clause_len_bounds n c hc).1)
    have h3cl : 3 * maxClauseLen (phpCNF n) + 2 ≤ 2 ^ (m / 8) := by
      have h16 : 2 ^ (m / 16) * 4 ≤ 2 ^ (m / 8) := by
        rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h8_16 : 8 ≤ 2 ^ (m / 16) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (m / 16) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 3 * n + 8 ≤ 4 * 2 ^ (m / 16) := by omega
      rw [Nat.mul_comm] at h16; omega
    have hM_ub : max S (3 * maxClauseLen (phpCNF n) + 2) + 8 ≤ 2 ^ (m / 8 + 1) := by
      have hmax : max S (3 * maxClauseLen (phpCNF n) + 2) ≤ 2 ^ (m / 8) :=
        Nat.max_le.mpr ⟨Nat.le_of_lt hS, h3cl⟩
      have h8 : 8 ≤ 2 ^ (m / 8) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (m / 8) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ]; omega
    have hM2_ub : (max S (3 * maxClauseLen (phpCNF n) + 2) + 8) ^ 2 ≤ 2 ^ (2 * (m / 8) + 2) := by
      calc _ ≤ (2 ^ (m / 8 + 1)) ^ 2 := Nat.pow_le_pow_left hM_ub 2
        _ = 2 ^ ((m / 8 + 1) * 2) := (Nat.pow_mul 2 _ 2).symm
        _ = 2 ^ (2 * (m / 8) + 2) := congrArg (2 ^ ·) (by omega)
    have hL_ub : T.leaves ≤ 2 ^ (m / 8) :=
      Nat.le_trans T.leaves_le_two_pow_rounds
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans hTr (Nat.le_of_lt hr)))
    have hR_ub : T.rounds + 4 ≤ 2 ^ (m / 8) := by
      have hlt_pow : ∀ k : Nat, 4 ≤ k → k + 4 ≤ 2 ^ k := by
        intro k hk
        match k with
        | 0 | 1 | 2 | 3 => omega
        | 4 => decide
        | j + 5 =>
            have hlin : ∀ u : Nat, u < 2 ^ u := by
              intro u; induction u with
              | zero => decide
              | succ u ihu => rw [Nat.pow_succ]; omega
            have h1 := hlin (j + 4)
            rw [Nat.pow_succ]; omega
      exact Nat.le_trans (by omega : T.rounds + 4 ≤ m / 8 + 4) (hlt_pow (m / 8) (by omega))
    have htot : π.symbolSize ≤ 2 ^ (4 * (m / 8) + 8) := by
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hL_ub) hR_ub) hM2_ub
      refine Nat.le_trans hπ_ub (Nat.le_trans hprod ?_)
      rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt_m : 2 ^ (4 * (m / 8) + 8) < 2 ^ m :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine ⟨hnw, ?_⟩
  cases hb : proverWinsAllowedBool (boundedForms ((n + 1) * n) d S) r (cnfInitState (phpCNF n)) with
  | false =>
      have hsurv := liarSurvivesAllowed_of_bool_false (boundedForms ((n + 1) * n) d S) r
        (cnfInitState (phpCNF n)) hb
      refine liarSurvivesAllowed_clamp_shadow ((n + 1) * n) d S r _ ?_
      rw [clampState_eq_self_of_varsBounded (varsBoundedState_cnfInitState (phpCNF n))]
      exact hsurv
  | true =>
      exfalso; apply hnw
      exact (proverWinsDepthBounded_iff_allowed_boundedForms
        (varsBoundedState_cnfInitState (phpCNF n))).mpr
        ⟨extractProverStrategyAllowed _ _ _ hb⟩

/-- **Theorem 3E (`php_liar_game_depth_separation` — Unconditional `PHP_n` Depth Separation):**
Combines Buss (`1987`) (`php_unrestricted_liar_log_rounds`) with the constant-depth `AC⁰`-Frege
lower bound (`ac0_liar_game_php_lower_bound`):
- For ALL `n`, in the **unrestricted** Prover–Liar game on `phpCNF n`, Prover wins in `O(log n)`
  rounds (`≤ 190 * ceilLog2 (n + 2) + 500`) using `O((n + 2)^19)`-size queries;
- Whereas for EVERY fixed depth `d` (`E := 5 ^ (max d 1 + 2)`), for all
  `n ≥ ((16 * E + 16) ^ 2) ^ E`, Liar unconditionally survives `Ω(n ^ (1 / E))` rounds against
  ALL depth-`≤ d` queries of subexponential size `< 2 ^ (natRoot E n / 8)`. -/
theorem php_liar_game_depth_separation (d : Nat) :
    let E := 5 ^ (max d 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    (∀ n : Nat, ∃ T : ProverTree,
      T.rounds ≤ 190 * ceilLog2 (n + 2) + 500 ∧
      T.maxFormSize ≤ 2 ^ 52 * (n + 2) ^ 19 ∧
      T.WinsFrom (cnfInitState (phpCNF n))) ∧
    (∀ (n S r : Nat), N₀ ≤ n → S < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
      ¬ProverWinsDepthBounded d S r (cnfInitState (phpCNF n)) ∧
      LiarSurvivesDepthBounded d S r (cnfInitState (phpCNF n))) :=
  ⟨php_unrestricted_liar_log_rounds, ac0_liar_game_php_lower_bound d⟩

end PNP.BussPudlakLiarGame

