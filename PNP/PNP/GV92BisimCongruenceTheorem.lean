/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GV92SOSSignatureRuleCore
import PNP.GV92TyftStratifiedModelCore

/-!
# Groote–Vaandrager Congruence Meta-Theorem, CCS Combinators, and Sharpness Counterexamples

This module proves the main congruence meta-theorem and flagship applications of
Jan Friso Groote and Frits Vaandrager, *"Structured operational semantics and bisimulation as a
congruence"*, *Information and Computation* **100**(2):202–260 (October 1992),
`doi:10.1016/0890-5401(92)90013-6` (preliminary version ICALP 1989).

## Context and Prior Art

Building on Plotkin (1981 SOS), De Simone (1985), and Bloom–Istrail–Meyer (1988/1995 GSOS),
Groote and Vaandrager (1992) established that every well-founded Transition System Specification
(`TSS`) in the `tyft`/`tyxt` rule format automatically induces strong bisimilarity as a
congruence for every operator of the signature. Subsequent work by Fokkink (1994/1996) proved
that well-foundedness can be dropped for pure positive `tyft`/`tyxt` via reduction to tree
rules, whereas Groote (1993) showed stratification/well-foundedness is essential once negative
premises (`ntyft`/`ntyxt`) are introduced. See also Aceto–Fokkink–Verhoef (2001) and prior Coq,
Isabelle/HOL, and Lean SOS meta-theory formalizations.

## Flagship Results

1. **Flagship Theorem 1 — Groote–Vaandrager Congruence Meta-Theorem
   (`groote_vaandrager_congruence_theorem`).**
   For every well-founded `tyft`/`tyxt` TSS `T`, strong bisimilarity `Bisim T` is a congruence
   for every operator of `S` (proved by eliminating `tyxt` rules via `elimTyxt` and showing
   `BisimCong` is itself a strong bisimulation via proof-tree induction combined with
   `WellFounded.fix` over the variable-dependency graph `RuleDep r`).
2. **Flagship Theorem 2 — Instant CCS / Process Algebra Combinator Congruence
   (`ccs_isCongruence`, `ccs_combinator_congruence_suite`).**
   Instantiates a concrete process calculus with deadlock (`0`), successful termination (`1`),
   action prefix (`a.P`), nondeterministic choice (`P + Q`), parallel interleaving and
   handshaking synchronization (`P ‖ Q`), and sequential composition (`P ; Q`), certifies every
   rule as well-founded `tyft` via `isTyftRuleB` / `isRankedWellFoundedB` (`rfl`), and derives
   bisimulation congruence for all combinators in a single line from Flagship Theorem 1.
3. **Flagship Theorem 3 — Format-Violation Sharpness Counterexamples & Executable Witnesses.**
   - **(a1) Lookahead / syntactic-pattern violation (`lookaheadTSS_not_congruence`):** a rule
     `isPref(a.x) —b→ 0` inspecting syntactic prefix structure fails `IsTyftTyxtRule` and
     distinguishes bisimilar terms `a.0 ∼ a.0 + a.0`.
   - **(a2) Non-linear conclusion-source violation (`nonLinTSS_not_congruence`):** a rule
     `eqTest(x, x) —b→ 0` testing syntactic equality fails `IsTyftTyxtRule` and distinguishes
     `eqTest(a.0, a.0)` from `eqTest(a.0, a.0 + a.0)`.
   - **(b) Circular / non-well-founded premise sharpness (`cycTSS_not_congruence`,
     `pureCyclicRule_tyft_not_wf`):** a circular 2-cycle rule `x —a→ y, y —a→ x ⊢ cycTest(x) —b→ 0`
     violates both well-foundedness (`¬ WellFoundedRule`) and source/target disjointness, and
     breaks congruence between bisimilar 1-cycle and 3-cycle processes (`loop1 ∼ cyc0`); we also
     exhibit a syntactically pure `tyft` cyclic rule failing `WellFoundedRule` while noting
     Fokkink's (1994/1996) result on pure positive `tyft`/`tyxt`.
   - **Concrete `rfl`/`decide` witnesses:** executable CCS one-step evaluator `ccsStepList`,
     soundness/completeness against `TSSStep ccsTSS`, and `decide`/`rfl` transition and
     bisimulation witnesses.
-/

namespace PNP.GV92BisimCongruenceTheorem

open PNP.GV92SOSSignatureRuleCore
open PNP.GV92TyftStratifiedModelCore

/-! ## Section 1: Flagship Theorem 1 — Groote–Vaandrager Congruence Meta-Theorem -/

section CoreMetaTheorem

attribute [local instance] Classical.propDecidable

/- Helper constructing the matched closed substitution `σ' : V → CTerm S` by well-founded
recursion on the variable dependency graph `RuleDep r` of a well-founded `tyft` rule `r`. -/
private noncomputable def buildMatchedSub {S : Sig} {Act V : Type} {T : TSS S Act V}
    (r : Rule S Act V) (hr_wf : WellFounded (RuleDep r))
    (f : S.Op) (xs : Fin (S.arity f) → V)
    (σ : V → CTerm S) (qs : Fin (S.arity f) → CTerm S)
    (hargs : ∀ i, BisimCong T (σ (xs i)) (qs i))
    (ih : ∀ pf ∈ r.premises, ∀ u, BisimCong T (pf.src.eval σ) u →
      ∃ u', TSSStep T u pf.act u' ∧ BisimCong T (pf.dst.eval σ) u') :
    (v : V) → { t : CTerm S // BisimCong T (σ v) t } :=
  hr_wf.fix (fun v rec =>
    if hj : ∃ j : Fin (S.arity f), xs j = v then
      let j := Classical.choose hj
      have hj_eq : xs j = v := Classical.choose_spec hj
      ⟨qs j, hj_eq ▸ hargs j⟩
    else
      if hi : ∃ i : Fin r.premises.length, r.premises[i].dst = .var v then
        let i := Classical.choose hi
        have hi_eq : r.premises[i].dst = .var v := Classical.choose_spec hi
        let pf := r.premises[i]
        have hpf_mem : pf ∈ r.premises := List.getElem_mem i.isLt
        let τ : V → CTerm S := fun u =>
          if hu : pf.src.HasVar u then
            (rec u ⟨pf, hpf_mem, hu, hi_eq⟩).val
          else
            σ u
        have hτ_cong : ∀ u, pf.src.HasVar u → BisimCong T (σ u) (τ u) := by
          intro u hu
          simp only [τ, hu, ↓reduceDIte]
          exact (rec u ⟨pf, hpf_mem, hu, hi_eq⟩).property
        have hsrc_cong : BisimCong T (pf.src.eval σ) (pf.src.eval τ) :=
          BisimCong.eval_congr pf.src hτ_cong
        have hex : ∃ u', TSSStep T (pf.src.eval τ) pf.act u' ∧ BisimCong T (pf.dst.eval σ) u' :=
          ih pf hpf_mem (pf.src.eval τ) hsrc_cong
        have hdst_eq : pf.dst.eval σ = σ v := by
          change r.premises[i].dst.eval σ = σ v
          rw [hi_eq]; rfl
        ⟨Classical.choose hex, hdst_eq ▸ (Classical.choose_spec hex).2⟩
      else
        ⟨σ v, BisimCong.refl T (σ v)⟩)

/-- Helper: `buildMatchedSub` maps each conclusion-source variable `xs j` to `qs j`. -/
private theorem buildMatchedSub_src {S : Sig} {Act V : Type} {T : TSS S Act V}
    (r : Rule S Act V) (hr_wf : WellFounded (RuleDep r))
    (f : S.Op) (xs : Fin (S.arity f) → V)
    (hxs_inj : ∀ i j, xs i = xs j → i = j)
    (σ : V → CTerm S) (qs : Fin (S.arity f) → CTerm S)
    (hargs : ∀ i, BisimCong T (σ (xs i)) (qs i))
    (ih : ∀ pf ∈ r.premises, ∀ u, BisimCong T (pf.src.eval σ) u →
      ∃ u', TSSStep T u pf.act u' ∧ BisimCong T (pf.dst.eval σ) u')
    (j : Fin (S.arity f)) :
    (buildMatchedSub r hr_wf f xs σ qs hargs ih (xs j)).val = qs j := by
  unfold buildMatchedSub
  rw [WellFounded.fix_eq]
  have hj : ∃ k : Fin (S.arity f), xs k = xs j := ⟨j, rfl⟩
  simp only [hj, ↓reduceDIte]
  have hchoose : Classical.choose hj = j := hxs_inj _ _ (Classical.choose_spec hj)
  rw [hchoose]

/-- Helper: `buildMatchedSub` satisfies every premise of `r` as a derived transition in `T`. -/
private theorem buildMatchedSub_premises {S : Sig} {Act V : Type} {T : TSS S Act V}
    (r : Rule S Act V) (hr_ty : IsTyftRule r) (hr_wf : WellFounded (RuleDep r))
    (f : S.Op) (xs : Fin (S.arity f) → V)
    (hsrc : r.conclusion.src = .app f (fun i => .var (xs i)))
    (σ : V → CTerm S) (qs : Fin (S.arity f) → CTerm S)
    (hargs : ∀ i, BisimCong T (σ (xs i)) (qs i))
    (ih : ∀ pf ∈ r.premises, ∀ u, BisimCong T (pf.src.eval σ) u →
      ∃ u', TSSStep T u pf.act u' ∧ BisimCong T (pf.dst.eval σ) u')
    {pf : TransFormula S Act V} (hpf : pf ∈ r.premises) :
    let σ' : V → CTerm S :=
      fun v => (buildMatchedSub r hr_wf f xs σ qs hargs ih v).val
    TSSStep T (pf.src.eval σ') pf.act (pf.dst.eval σ') := by
  intro σ'
  rcases List.mem_iff_getElem.mp hpf with ⟨idx, hidx, hpf_eq⟩
  let i₀ : Fin r.premises.length := ⟨idx, hidx⟩
  have hpf_i₀ : r.premises[i₀] = pf := hpf_eq
  rcases hr_ty.premises_var_dst pf hpf with ⟨v, hv⟩
  have hv_i₀ : r.premises[i₀].dst = .var v := hpf_i₀.symm ▸ hv
  have hnot_src : ¬ (∃ j : Fin (S.arity f), xs j = v) := by
    rintro ⟨j, hj⟩
    apply hr_ty.premises_dst_disjoint_src pf hpf v hv
    rw [hsrc]
    exact ⟨j, hj⟩
  have hi_ex : ∃ i : Fin r.premises.length, r.premises[i].dst = .var v := ⟨i₀, hv_i₀⟩
  have hchoose_i : Classical.choose hi_ex = i₀ :=
    hr_ty.premises_dst_nodup _ _ v (Classical.choose_spec hi_ex) hv_i₀
  have hdst_eval : pf.dst.eval σ' = σ' v := by rw [hv]; rfl
  rw [hdst_eval]
  dsimp only [σ']
  unfold buildMatchedSub
  rw [WellFounded.fix_eq]
  simp only [hnot_src, hi_ex, ↓reduceDIte]
  let i := Classical.choose hi_ex
  let pf' := r.premises[i]
  have hpf'_mem : pf' ∈ r.premises := List.getElem_mem i.isLt
  let τ : V → CTerm S := fun u =>
    if hu : pf'.src.HasVar u then
      (buildMatchedSub r hr_wf f xs σ qs hargs ih u).val
    else
      σ u
  have hτ_cong : ∀ u, pf'.src.HasVar u → BisimCong T (σ u) (τ u) := by
    intro u hu
    simp only [τ, hu, ↓reduceDIte]
    exact (buildMatchedSub r hr_wf f xs σ qs hargs ih u).property
  have hsrc_cong : BisimCong T (pf'.src.eval σ) (pf'.src.eval τ) :=
    BisimCong.eval_congr pf'.src hτ_cong
  have hspec := (Classical.choose_spec (ih pf' hpf'_mem (pf'.src.eval τ) hsrc_cong)).1
  have hτ_eq : pf'.src.eval τ = pf'.src.eval σ' := by
    apply Term.subst_congr
    intro u hu
    simp only [τ, hu, ↓reduceDIte, σ']
  have hpf'_eq : pf' = pf := by
    change r.premises[Classical.choose hi_ex] = pf
    simpa only [hchoose_i] using hpf_i₀
  have hspec' : TSSStep T (pf'.src.eval σ') pf'.act
      (Classical.choose (ih pf' hpf'_mem (pf'.src.eval τ) hsrc_cong)) :=
    Eq.subst (motive := fun x => TSSStep T x pf'.act _) hτ_eq hspec
  have hstep_pf : TSSStep T (pf.src.eval σ') pf.act
      (Classical.choose (ih pf' hpf'_mem (pf'.src.eval τ) hsrc_cong)) := by
    exact Eq.subst (motive := fun x => TSSStep T (x.src.eval σ') x.act _) hpf'_eq hspec'
  exact hstep_pf

/-- **Key Transfer Lemma for Pure Well-Founded `tyft` TSSs:**
By structural induction on the proof tree `TSSStep T p a p'` and well-founded recursion on
`RuleDep r`, `BisimCong T` satisfies the forward bisimulation transfer property. -/
theorem bisimCong_forth_of_tyft {S : Sig} {Act V : Type} {T : TSS S Act V}
    (hty : IsTyftTSS T) (hwf : WellFoundedTSS T)
    {p : CTerm S} {a : Act} {p' : CTerm S} (hstep : TSSStep T p a p') :
    ∀ q, BisimCong T p q → ∃ q', TSSStep T q a q' ∧ BisimCong T p' q' := by
  induction hstep with
  | rule r hr σ hprem ih =>
    intro q hcong
    generalize heq_src : r.conclusion.src.eval σ = p₀ at hcong
    cases hcong with
    | bisim hbis =>
      rw [← heq_src] at hbis
      rcases (isBisimulation_bisim T).forth hbis (TSSStep.rule r hr σ hprem) with ⟨q', hq', hb'⟩
      exact ⟨q', hq', .bisim hb'⟩
    | @app g ps qs hargs =>
      have hr_ty : IsTyftRule r := hty r hr
      have hr_wf : WellFounded (RuleDep r) := hwf r hr
      rcases hr_ty.conclusion_tyft with ⟨f, xs, hxs_inj, hsrc⟩
      rw [hsrc] at heq_src
      simp only [Term.subst_app, Term.subst_var] at heq_src
      cases heq_src
      let σ' : V → CTerm S :=
        fun v => (buildMatchedSub r hr_wf g xs σ qs hargs ih v).val
      have hσ'_cong : ∀ v, BisimCong T (σ v) (σ' v) :=
        fun v => (buildMatchedSub r hr_wf g xs σ qs hargs ih v).property
      have hprem' : ∀ pf ∈ r.premises, TSSStep T (pf.src.eval σ') pf.act (pf.dst.eval σ') :=
        fun pf hpf => buildMatchedSub_premises r hr_ty hr_wf g xs hsrc σ qs hargs ih hpf
      have hstep_q : TSSStep T (r.conclusion.src.eval σ') r.conclusion.act
          (r.conclusion.dst.eval σ') :=
        TSSStep.rule r hr σ' hprem'
      have hsrc_q : r.conclusion.src.eval σ' = .app g qs := by
        rw [hsrc]
        simp only [Term.subst_app, Term.subst_var]
        apply congrArg (Term.app g)
        funext j
        exact buildMatchedSub_src r hr_wf g xs hxs_inj σ qs hargs ih j
      rw [hsrc_q] at hstep_q
      refine ⟨r.conclusion.dst.eval σ', hstep_q, ?_⟩
      exact BisimCong.eval_congr r.conclusion.dst (fun v _ => hσ'_cong v)

/-- For every well-founded pure `tyft` TSS `T`, the congruence closure `BisimCong T` is itself a
strong bisimulation. -/
theorem isBisimulation_bisimCong_of_tyft {S : Sig} {Act V : Type} {T : TSS S Act V}
    (h : IsWellFoundedTyftTSS T) : IsBisimulation T (BisimCong T) :=
  isBisimulation_of_symm BisimCong.symm (fun hpq hstep => bisimCong_forth_of_tyft h.1 h.2 hstep _ hpq)

/-- Pure `tyft` congruence theorem: for every well-founded pure `tyft` TSS `T`, strong
bisimilarity `Bisim T` is a congruence for every operator of `S`. -/
theorem congruence_of_wellFounded_tyft {S : Sig} {Act V : Type} {T : TSS S Act V}
    (h : IsWellFoundedTyftTSS T) : IsCongruence T :=
  isCongruence_of_bisimCong_bisim (isBisimulation_bisimCong_of_tyft h)

/-- **Flagship Theorem 1 — Groote–Vaandrager Congruence Meta-Theorem (1992 Main Theorem):**
For EVERY well-founded `tyft`/`tyxt` Transition System Specification `T`, strong bisimilarity
`Bisim T` is a congruence for ALL operators of the signature `S`. -/
theorem groote_vaandrager_congruence_theorem {S : Sig} {Act V : Type} {T : TSS S Act V}
    (h : IsWellFoundedTyftTyxtTSS T) : IsCongruence T := by
  have ⟨hwf_elim, hequiv⟩ := tyxt_elimination h
  exact (isCongruence_iff_of_tssEquiv hequiv).mpr (congruence_of_wellFounded_tyft hwf_elim)

/-- Open-term context congruence corollary of Flagship Theorem 1: in any well-founded `tyft`/`tyxt`
TSS `T`, substituting pointwise bisimilar closed terms into any open term context `t` produces
strongly bisimilar closed terms. -/
theorem groote_vaandrager_context_congruence {S : Sig} {Act V W : Type} {T : TSS S Act V}
    (h : IsWellFoundedTyftTyxtTSS T) (t : Term S W) {σ₁ σ₂ : W → CTerm S}
    (hσ : ∀ w, t.HasVar w → Bisim T (σ₁ w) (σ₂ w)) :
    Bisim T (t.eval σ₁) (t.eval σ₂) :=
  (groote_vaandrager_congruence_theorem h).eval_bisim t hσ

end CoreMetaTheorem

/-! ## Section 2: Flagship Theorem 2 — Instant CCS / Process Algebra Combinator Congruence -/

/-- Action labels for the CCS + Sequential Composition process algebra:
internal synchronization (`tau`), successful termination (`done`), channel send (`send ch`), and
channel receive (`recv ch`). -/
inductive CCSAct : Type where
  -- Internal synchronization action `τ`.
  | tau : CCSAct
  -- Successful termination action `√` (used by sequential composition `P ; Q`).
  | done : CCSAct
  -- Output action `ch!` on channel `ch`.
  | send : Nat → CCSAct
  -- Input action `ch?` on channel `ch`.
  | recv : Nat → CCSAct
  deriving DecidableEq, Repr

/-- Operator symbols of the CCS + Sequential Composition signature:
deadlock `0`, termination `1`, prefix `a.P`, choice `P + Q`, parallel composition `P ‖ Q`,
and sequential composition `P ; Q`. -/
inductive CCSOp : Type where
  -- Deadlocked process `0` (arity 0).
  | nil : CCSOp
  -- Successfully terminating process `1` (arity 0).
  | tick : CCSOp
  -- Action prefix `a.P` (arity 1).
  | pref : CCSAct → CCSOp
  -- Nondeterministic choice `P + Q` (arity 2).
  | choice : CCSOp
  -- Parallel composition `P ‖ Q` with interleaving and handshaking synchronization (arity 2).
  | par : CCSOp
  -- Sequential composition `P ; Q` (arity 2).
  | seq : CCSOp
  deriving DecidableEq, Repr

/-- Algebraic signature for CCS with sequential composition. -/
def ccsSig : Sig where
  Op := CCSOp
  arity
    | .nil => 0
    | .tick => 0
    | .pref _ => 1
    | .choice => 2
    | .par => 2
    | .seq => 2

/-- Deadlock process `0` in `Term ccsSig V`. -/
def ccsNil {V : Type} : Term ccsSig V := .app .nil Fin.elim0

/-- Successfully terminating process `1` in `Term ccsSig V`. -/
def ccsTick {V : Type} : Term ccsSig V := .app .tick Fin.elim0

/-- Action prefix `a.P` in `Term ccsSig V`. -/
def ccsPref {V : Type} (a : CCSAct) (p : Term ccsSig V) : Term ccsSig V :=
  .app (.pref a) (fun _ => p)

/-- Nondeterministic choice `P + Q` in `Term ccsSig V`. -/
def ccsChoice {V : Type} (p q : Term ccsSig V) : Term ccsSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Parallel composition `P ‖ Q` in `Term ccsSig V`. -/
def ccsPar {V : Type} (p q : Term ccsSig V) : Term ccsSig V :=
  .app .par (fun i => if i.val = 0 then p else q)

/-- Sequential composition `P ; Q` in `Term ccsSig V`. -/
def ccsSeq {V : Type} (p q : Term ccsSig V) : Term ccsSig V :=
  .app .seq (fun i => if i.val = 0 then p else q)

/-- Termination axiom: `1 —done→ 0`. -/
def ccsRuleTick : Rule ccsSig CCSAct Nat where
  premises := []
  conclusion := ⟨ccsTick, .done, ccsNil⟩

/-- Action-prefix axiom: `a.x₀ —a→ x₀`. -/
def ccsRulePref (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := []
  conclusion := ⟨ccsPref a (.var 0), a, .var 0⟩

/-- Left choice rule: `x₀ —a→ x₂ ⊢ x₀ + x₁ —a→ x₂`. -/
def ccsRuleChoiceL (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, a, .var 2⟩]
  conclusion := ⟨ccsChoice (.var 0) (.var 1), a, .var 2⟩

/-- Right choice rule: `x₁ —a→ x₂ ⊢ x₀ + x₁ —a→ x₂`. -/
def ccsRuleChoiceR (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 1, a, .var 2⟩]
  conclusion := ⟨ccsChoice (.var 0) (.var 1), a, .var 2⟩

/-- Left parallel interleaving rule: `x₀ —a→ x₂ ⊢ x₀ ‖ x₁ —a→ x₂ ‖ x₁`. -/
def ccsRuleParL (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, a, .var 2⟩]
  conclusion := ⟨ccsPar (.var 0) (.var 1), a, ccsPar (.var 2) (.var 1)⟩

/-- Right parallel interleaving rule: `x₁ —a→ x₂ ⊢ x₀ ‖ x₁ —a→ x₀ ‖ x₂`. -/
def ccsRuleParR (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 1, a, .var 2⟩]
  conclusion := ⟨ccsPar (.var 0) (.var 1), a, ccsPar (.var 0) (.var 2)⟩

/-- Parallel synchronization rule (send/recv):
`x₀ —ch!→ x₂, x₁ —ch?→ x₃ ⊢ x₀ ‖ x₁ —τ→ x₂ ‖ x₃`. -/
def ccsRuleSyncLR (ch : Nat) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, .send ch, .var 2⟩, ⟨.var 1, .recv ch, .var 3⟩]
  conclusion := ⟨ccsPar (.var 0) (.var 1), .tau, ccsPar (.var 2) (.var 3)⟩

/-- Parallel synchronization rule (recv/send):
`x₀ —ch?→ x₂, x₁ —ch!→ x₃ ⊢ x₀ ‖ x₁ —τ→ x₂ ‖ x₃`. -/
def ccsRuleSyncRL (ch : Nat) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, .recv ch, .var 2⟩, ⟨.var 1, .send ch, .var 3⟩]
  conclusion := ⟨ccsPar (.var 0) (.var 1), .tau, ccsPar (.var 2) (.var 3)⟩

/-- Sequential composition left-step rule (for `a ≠ done`):
`x₀ —a→ x₂ ⊢ x₀ ; x₁ —a→ x₂ ; x₁`. -/
def ccsRuleSeqL (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, a, .var 2⟩]
  conclusion := ⟨ccsSeq (.var 0) (.var 1), a, ccsSeq (.var 2) (.var 1)⟩

/-- Sequential composition handoff rule:
`x₀ —done→ x₂, x₁ —a→ x₃ ⊢ x₀ ; x₁ —a→ x₃`. -/
def ccsRuleSeqHandoff (a : CCSAct) : Rule ccsSig CCSAct Nat where
  premises := [⟨.var 0, .done, .var 2⟩, ⟨.var 1, a, .var 3⟩]
  conclusion := ⟨ccsSeq (.var 0) (.var 1), a, .var 3⟩

/-- Complete Transition System Specification for CCS with Prefix, Choice, Parallel Interleaving &
Synchronization, and Sequential Composition. -/
def ccsTSS : TSS ccsSig CCSAct Nat where
  rules r :=
    r = ccsRuleTick ∨
    (∃ a, r = ccsRulePref a) ∨
    (∃ a, r = ccsRuleChoiceL a) ∨
    (∃ a, r = ccsRuleChoiceR a) ∨
    (∃ a, r = ccsRuleParL a) ∨
    (∃ a, r = ccsRuleParR a) ∨
    (∃ ch, r = ccsRuleSyncLR ch) ∨
    (∃ ch, r = ccsRuleSyncRL ch) ∨
    (∃ a, a ≠ .done ∧ r = ccsRuleSeqL a) ∨
    (∃ a, r = ccsRuleSeqHandoff a)

/-- Every rule of `ccsTSS` passes both the computable `isTyftRuleB` check and the computable
ranked well-foundedness check `isRankedWellFoundedB id` by `rfl`. -/
theorem ccs_rules_bool_valid (r : Rule ccsSig CCSAct Nat) (hr : ccsTSS.rules r) :
    isTyftRuleB r = true ∧ isRankedWellFoundedB id r = true := by
  rcases hr with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
    ⟨ch, rfl⟩ | ⟨ch, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

/-- `ccsTSS` is a well-founded `tyft`/`tyxt` TSS (certified immediately via the computable
validators). -/
theorem ccs_isWellFoundedTyftTyxt : IsWellFoundedTyftTyxtTSS ccsTSS :=
  ⟨fun r hr => Or.inl (isTyftRule_of_bool (ccs_rules_bool_valid r hr).1),
    fun r hr => wellFoundedRule_of_rankedBool id (ccs_rules_bool_valid r hr).2⟩

/-- **Flagship Theorem 2 — Instant CCS Congruence (One-Line Application of Flagship Theorem 1):**
Strong bisimilarity on `ccsTSS` is a congruence for ALL CCS + Sequential Composition combinators. -/
theorem ccs_isCongruence : IsCongruence ccsTSS :=
  groote_vaandrager_congruence_theorem ccs_isWellFoundedTyftTyxt

/-- Helper lifting pointwise `Bisim` hypotheses for a binary operator. -/
private theorem binary_congr_apply {S : Sig} {Act V : Type} {T : TSS S Act V}
    (hc : IsCongruence T) (op : S.Op) (_hop : S.arity op = 2)
    {p₁ q₁ p₂ q₂ : CTerm S} (h₁ : Bisim T p₁ q₁) (h₂ : Bisim T p₂ q₂) :
    Bisim T (.app op (fun i => if i.val = 0 then p₁ else p₂))
            (.app op (fun i => if i.val = 0 then q₁ else q₂)) := by
  refine hc op _ _ (fun i => ?_)
  by_cases hi : i.val = 0
  · simp [hi, h₁]
  · simp [hi, h₂]

/-- **Per-Combinator CCS Congruence Suite:** Explicit one-line congruence corollaries for Prefix
(`a.P`), Choice (`P + Q`), Parallel Composition (`P ‖ Q`), and Sequential Composition (`P ; Q`). -/
theorem ccs_combinator_congruence_suite :
    (∀ (a : CCSAct) (p q : CTerm ccsSig),
      Bisim ccsTSS p q → Bisim ccsTSS (ccsPref a p) (ccsPref a q)) ∧
    (∀ (p₁ q₁ p₂ q₂ : CTerm ccsSig),
      Bisim ccsTSS p₁ q₁ → Bisim ccsTSS p₂ q₂ →
      Bisim ccsTSS (ccsChoice p₁ p₂) (ccsChoice q₁ q₂)) ∧
    (∀ (p₁ q₁ p₂ q₂ : CTerm ccsSig),
      Bisim ccsTSS p₁ q₁ → Bisim ccsTSS p₂ q₂ →
      Bisim ccsTSS (ccsPar p₁ p₂) (ccsPar q₁ q₂)) ∧
    (∀ (p₁ q₁ p₂ q₂ : CTerm ccsSig),
      Bisim ccsTSS p₁ q₁ → Bisim ccsTSS p₂ q₂ →
      Bisim ccsTSS (ccsSeq p₁ p₂) (ccsSeq q₁ q₂)) :=
  ⟨fun a _ _ hpq => ccs_isCongruence (.pref a) _ _ (fun _ => hpq),
    fun _ _ _ _ h₁ h₂ => binary_congr_apply ccs_isCongruence .choice rfl h₁ h₂,
    fun _ _ _ _ h₁ h₂ => binary_congr_apply ccs_isCongruence .par rfl h₁ h₂,
    fun _ _ _ _ h₁ h₂ => binary_congr_apply ccs_isCongruence .seq rfl h₁ h₂⟩

/-! ## Section 3: Concrete CCS Inversion Lemmas and Executable `rfl`/`decide` Witnesses -/

/-- Decidable equality on closed CCS terms, enabling `decide`/`rfl` transition witnesses. -/
def ccsTermEqB : CTerm ccsSig → CTerm ccsSig → Bool
  | .var e, _ => Empty.elim e
  | _, .var e => Empty.elim e
  | .app .nil _, .app .nil _ => true
  | .app .tick _, .app .tick _ => true
  | .app (.pref a) p, .app (.pref b) q =>
      decide (a = b) && ccsTermEqB (p ⟨0, Nat.zero_lt_one⟩) (q ⟨0, Nat.zero_lt_one⟩)
  | .app .choice p, .app .choice q =>
      ccsTermEqB (p ⟨0, Nat.zero_lt_two⟩) (q ⟨0, Nat.zero_lt_two⟩) &&
      ccsTermEqB (p ⟨1, Nat.one_lt_two⟩) (q ⟨1, Nat.one_lt_two⟩)
  | .app .par p, .app .par q =>
      ccsTermEqB (p ⟨0, Nat.zero_lt_two⟩) (q ⟨0, Nat.zero_lt_two⟩) &&
      ccsTermEqB (p ⟨1, Nat.one_lt_two⟩) (q ⟨1, Nat.one_lt_two⟩)
  | .app .seq p, .app .seq q =>
      ccsTermEqB (p ⟨0, Nat.zero_lt_two⟩) (q ⟨0, Nat.zero_lt_two⟩) &&
      ccsTermEqB (p ⟨1, Nat.one_lt_two⟩) (q ⟨1, Nat.one_lt_two⟩)
  | _, _ => false

/-- Executable one-step transition generator `ccsStepList p` returning all `(a, p')` transitions
derivable from a closed CCS term `p` in `ccsTSS`. -/
def ccsStepList : CTerm ccsSig → List (CCSAct × CTerm ccsSig)
  | .var e => Empty.elim e
  | .app .nil _ => []
  | .app .tick _ => [(.done, ccsNil)]
  | .app (.pref a) args => [(a, args ⟨0, Nat.zero_lt_one⟩)]
  | .app .choice args =>
      ccsStepList (args ⟨0, Nat.zero_lt_two⟩) ++ ccsStepList (args ⟨1, Nat.one_lt_two⟩)
  | .app .par args =>
      let p := args ⟨0, Nat.zero_lt_two⟩
      let q := args ⟨1, Nat.one_lt_two⟩
      let lefts := (ccsStepList p).map (fun (a, p') => (a, ccsPar p' q))
      let rights := (ccsStepList q).map (fun (a, q') => (a, ccsPar p q'))
      let syncs := (ccsStepList p).flatMap (fun (a, p') =>
        (ccsStepList q).filterMap (fun (b, q') =>
          match a, b with
          | .send c₁, .recv c₂ => if c₁ = c₂ then some (.tau, ccsPar p' q') else none
          | .recv c₁, .send c₂ => if c₁ = c₂ then some (.tau, ccsPar p' q') else none
          | _, _ => none))
      lefts ++ rights ++ syncs
  | .app .seq args =>
      let p := args ⟨0, Nat.zero_lt_two⟩
      let q := args ⟨1, Nat.one_lt_two⟩
      let lefts := (ccsStepList p).filterMap (fun (a, p') =>
        if a = .done then none else some (a, ccsSeq p' q))
      let handoffs := (ccsStepList p).flatMap (fun (a, _) =>
        if a = .done then ccsStepList q else [])
      lefts ++ handoffs

/-- Helper: every closed binary-operator term `.app op args` equals `fun i => if i.val = 0 then ...`. -/
private theorem fin2_fun_eta {α : Type} (args : Fin 2 → α) :
    args = (fun i : Fin 2 => if i.val = 0 then args ⟨0, Nat.zero_lt_two⟩ else args ⟨1, Nat.one_lt_two⟩) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Helper: every closed unary-operator term `.app op args` equals `fun _ => args 0`. -/
private theorem fin1_fun_eta {α : Type} (args : Fin 1 → α) :
    args = (fun _ : Fin 1 => args ⟨0, Nat.zero_lt_one⟩) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl

/-- Helper evaluating a binary CCS operator template applied to two open terms. -/
private theorem eval_binary_ccs (op : CCSOp) (_hop : ccsSig.arity op = 2)
    {V : Type} (σ : V → CTerm ccsSig) (t₁ t₂ : Term ccsSig V) :
    Term.eval σ (.app op (fun i => if i.val = 0 then t₁ else t₂)) =
      .app op (fun i => if i.val = 0 then t₁.eval σ else t₂.eval σ) := by
  change Term.app (S := ccsSig) op (fun i => (if i.val = 0 then t₁ else t₂).eval σ) = _
  refine congrArg (Term.app (S := ccsSig) op) ?_
  funext i
  split <;> rfl

/-- Helper rewriting an arbitrary 2-argument function on `Fin (ccsSig.arity op)` (`op` binary). -/
private theorem app_bin_eq (op : CCSOp) (hop : ccsSig.arity op = 2)
    (args : Fin (ccsSig.arity op) → CTerm ccsSig) :
    Term.app op (fun i : Fin (ccsSig.arity op) =>
      if i.val = 0 then args ⟨0, hop ▸ Nat.zero_lt_two⟩ else args ⟨1, hop ▸ Nat.one_lt_two⟩) =
      Term.app op args := by
  refine congrArg (Term.app (S := ccsSig) op) ?_
  funext ⟨i, hi⟩
  have hi2 : i < 2 := hop ▸ hi
  match i, hi2 with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Helper: any nullary CCS constant evaluates to itself under any substitution. -/
private theorem eval_ccs_const_eq (σ : Nat → CTerm ccsSig) :
    Term.eval σ (ccsTick : Term ccsSig Nat) = ccsTick ∧
    Term.eval σ (ccsNil : Term ccsSig Nat) = ccsNil :=
  ⟨congrArg (Term.app (S := ccsSig) .tick) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := ccsSig) .nil) (funext fun i => Fin.elim0 i)⟩

/-- Soundness of the executable CCS transition list: every pair `(a, p') ∈ ccsStepList p` is a
genuine `TSSStep ccsTSS p a p'` derivation. -/
theorem ccsStepList_sound :
    ∀ (p : CTerm ccsSig) (a : CCSAct) (p' : CTerm ccsSig),
      (a, p') ∈ ccsStepList p → TSSStep ccsTSS p a p'
  | .var e, _, _, _ => Empty.elim e
  | .app .nil args, _, _, hmem => by cases hmem
  | .app .tick args, a, p', hmem => by
      simp only [ccsStepList, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have harg : args = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [harg]
      have h := TSSStep.rule (T := ccsTSS) ccsRuleTick (Or.inl rfl) (fun _ => ccsNil)
        (fun _ h => nomatch h)
      have hc := eval_ccs_const_eq (fun _ => ccsNil)
      change TSSStep ccsTSS (Term.eval (fun _ => ccsNil) ccsTick) .done
        (Term.eval (fun _ => ccsNil) ccsNil) at h
      rwa [hc.1, hc.2] at h
  | .app (.pref b) args, a, p', hmem => by
      simp only [ccsStepList, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hstep := TSSStep.rule (T := ccsTSS) (ccsRulePref a) (Or.inr (Or.inl ⟨a, rfl⟩))
        (fun _ => args ⟨0, Nat.zero_lt_one⟩) (fun _ h => nomatch h)
      have hsrc : Term.eval (fun _ => args ⟨0, Nat.zero_lt_one⟩) (ccsRulePref a).conclusion.src =
          .app (.pref a) args := by
        refine congrArg (Term.app (S := ccsSig) (.pref a)) ?_
        exact (fin1_fun_eta args).symm
      rw [hsrc] at hstep
      exact hstep
  | .app .choice args, a, p', hmem => by
      simp only [ccsStepList, List.mem_append] at hmem
      let p := args ⟨0, Nat.zero_lt_two⟩
      let q := args ⟨1, Nat.one_lt_two⟩
      let σ : Nat → CTerm ccsSig := fun
        | 0 => p
        | 1 => q
        | _ => p'
      have hsrc : Term.eval σ (ccsChoice (.var 0) (.var 1)) = .app .choice args := by
        rw [ccsChoice, eval_binary_ccs .choice rfl]
        exact app_bin_eq .choice rfl args
      rcases hmem with hl | hr
      · have hpre := ccsStepList_sound p a p' hl
        have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleChoiceL a)
          (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))) σ (by
          intro f hf
          simp only [ccsRuleChoiceL, List.mem_singleton] at hf
          subst hf
          exact hpre)
        change TSSStep ccsTSS (Term.eval σ (ccsChoice (.var 0) (.var 1))) a p' at hstep
        rwa [hsrc] at hstep
      · have hpre := ccsStepList_sound q a p' hr
        have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleChoiceR a)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) σ (by
          intro f hf
          simp only [ccsRuleChoiceR, List.mem_singleton] at hf
          subst hf
          exact hpre)
        change TSSStep ccsTSS (Term.eval σ (ccsChoice (.var 0) (.var 1))) a p' at hstep
        rwa [hsrc] at hstep
  | .app .par args, a, p', hmem => by
      simp only [ccsStepList, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_filterMap] at hmem
      let p := args ⟨0, Nat.zero_lt_two⟩
      let q := args ⟨1, Nat.one_lt_two⟩
      rcases hmem with (⟨⟨a₁, p₁⟩, hp₁, heq⟩ | ⟨⟨a₂, q₂⟩, hq₂, heq⟩) |
        ⟨⟨a₁, p₁⟩, hp₁, ⟨a₂, q₂⟩, hq₂, hsync⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        let σ : Nat → CTerm ccsSig := fun | 0 => p | 1 => q | _ => p₁
        have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleParL a₁)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, rfl⟩))))) σ (by
          intro f hf
          simp only [ccsRuleParL, List.mem_singleton] at hf
          subst hf
          exact ccsStepList_sound p a₁ p₁ hp₁)
        have hsrc : Term.eval σ (ccsPar (.var 0) (.var 1)) = .app .par args := by
          rw [ccsPar, eval_binary_ccs .par rfl]; exact app_bin_eq .par rfl args
        have hdst : Term.eval σ (ccsPar (.var 2) (.var 1)) = ccsPar p₁ q := by
          rw [ccsPar, eval_binary_ccs .par rfl]; rfl
        change TSSStep ccsTSS (Term.eval σ (ccsPar (.var 0) (.var 1))) a₁
          (Term.eval σ (ccsPar (.var 2) (.var 1))) at hstep
        rwa [hsrc, hdst] at hstep
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        let σ : Nat → CTerm ccsSig := fun | 0 => p | 1 => q | _ => q₂
        have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleParR a₂)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₂, rfl⟩)))))) σ (by
          intro f hf
          simp only [ccsRuleParR, List.mem_singleton] at hf
          subst hf
          exact ccsStepList_sound q a₂ q₂ hq₂)
        have hsrc : Term.eval σ (ccsPar (.var 0) (.var 1)) = .app .par args := by
          rw [ccsPar, eval_binary_ccs .par rfl]; exact app_bin_eq .par rfl args
        have hdst : Term.eval σ (ccsPar (.var 0) (.var 2)) = ccsPar p q₂ := by
          rw [ccsPar, eval_binary_ccs .par rfl]; rfl
        change TSSStep ccsTSS (Term.eval σ (ccsPar (.var 0) (.var 1))) a₂
          (Term.eval σ (ccsPar (.var 0) (.var 2))) at hstep
        rwa [hsrc, hdst] at hstep
      · let σ : Nat → CTerm ccsSig := fun | 0 => p | 1 => q | 2 => p₁ | _ => q₂
        have hsrc : Term.eval σ (ccsPar (.var 0) (.var 1)) = .app .par args := by
          rw [ccsPar, eval_binary_ccs .par rfl]; exact app_bin_eq .par rfl args
        have hdst : Term.eval σ (ccsPar (.var 2) (.var 3)) = ccsPar p₁ q₂ := by
          rw [ccsPar, eval_binary_ccs .par rfl]; rfl
        cases a₁ with
        | tau => cases hsync
        | done => cases hsync
        | send c₁ =>
          cases a₂ with
          | tau => cases hsync
          | done => cases hsync
          | send _ => cases hsync
          | recv c₂ =>
            dsimp only at hsync
            split at hsync
            · rename_i hc
              subst hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hsync
              rcases hsync with ⟨rfl, rfl⟩
              have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleSyncLR c₁)
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, rfl⟩))))))) σ (by
                intro f hf
                simp only [ccsRuleSyncLR, List.mem_cons, List.mem_nil_iff, or_false] at hf
                rcases hf with rfl | rfl
                · exact ccsStepList_sound p (.send c₁) p₁ hp₁
                · exact ccsStepList_sound q (.recv c₁) q₂ hq₂)
              change TSSStep ccsTSS (Term.eval σ (ccsPar (.var 0) (.var 1))) .tau
                (Term.eval σ (ccsPar (.var 2) (.var 3))) at hstep
              rwa [hsrc, hdst] at hstep
            · cases hsync
        | recv c₁ =>
          cases a₂ with
          | tau => cases hsync
          | done => cases hsync
          | recv _ => cases hsync
          | send c₂ =>
            dsimp only at hsync
            split at hsync
            · rename_i hc
              subst hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hsync
              rcases hsync with ⟨rfl, rfl⟩
              have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleSyncRL c₁)
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, rfl⟩))))))))
                σ (by
                intro f hf
                simp only [ccsRuleSyncRL, List.mem_cons, List.mem_nil_iff, or_false] at hf
                rcases hf with rfl | rfl
                · exact ccsStepList_sound p (.recv c₁) p₁ hp₁
                · exact ccsStepList_sound q (.send c₁) q₂ hq₂)
              change TSSStep ccsTSS (Term.eval σ (ccsPar (.var 0) (.var 1))) .tau
                (Term.eval σ (ccsPar (.var 2) (.var 3))) at hstep
              rwa [hsrc, hdst] at hstep
            · cases hsync
  | .app .seq args, a, p', hmem => by
      simp only [ccsStepList, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hmem
      let p := args ⟨0, Nat.zero_lt_two⟩
      let q := args ⟨1, Nat.one_lt_two⟩
      rcases hmem with ⟨⟨a₁, p₁⟩, hp₁, hl⟩ | ⟨⟨a₁, p₁⟩, hp₁, hr⟩
      · dsimp only at hl
        split at hl
        · cases hl
        · rename_i hne
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          rcases hl with ⟨rfl, rfl⟩
          let σ : Nat → CTerm ccsSig := fun | 0 => p | 1 => q | _ => p₁
          have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleSeqL a₁)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, hne, rfl⟩)))))))))
            σ (by
            intro f hf
            simp only [ccsRuleSeqL, List.mem_singleton] at hf
            subst hf
            exact ccsStepList_sound p a₁ p₁ hp₁)
          have hsrc : Term.eval σ (ccsSeq (.var 0) (.var 1)) = .app .seq args := by
            rw [ccsSeq, eval_binary_ccs .seq rfl]; exact app_bin_eq .seq rfl args
          have hdst : Term.eval σ (ccsSeq (.var 2) (.var 1)) = ccsSeq p₁ q := by
            rw [ccsSeq, eval_binary_ccs .seq rfl]; rfl
          change TSSStep ccsTSS (Term.eval σ (ccsSeq (.var 0) (.var 1))) a₁
            (Term.eval σ (ccsSeq (.var 2) (.var 1))) at hstep
          rwa [hsrc, hdst] at hstep
      · dsimp only at hr
        split at hr
        · rename_i hdone
          subst hdone
          let σ : Nat → CTerm ccsSig := fun | 0 => p | 1 => q | 2 => p₁ | _ => p'
          have hstep := TSSStep.rule (T := ccsTSS) (ccsRuleSeqHandoff a)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))))))
            σ (by
            intro f hf
            simp only [ccsRuleSeqHandoff, List.mem_cons, List.mem_nil_iff, or_false] at hf
            rcases hf with rfl | rfl
            · exact ccsStepList_sound p .done p₁ hp₁
            · exact ccsStepList_sound q a p' hr)
          have hsrc : Term.eval σ (ccsSeq (.var 0) (.var 1)) = .app .seq args := by
            rw [ccsSeq, eval_binary_ccs .seq rfl]; exact app_bin_eq .seq rfl args
          change TSSStep ccsTSS (Term.eval σ (ccsSeq (.var 0) (.var 1))) a p' at hstep
          rwa [hsrc] at hstep
        · cases hr

/-- Completeness of `ccsStepList`: every `TSSStep ccsTSS p a p'` derivation is listed in
`ccsStepList p`. -/
theorem ccsStepList_complete {p : CTerm ccsSig} {a : CCSAct} {p' : CTerm ccsSig}
    (h : TSSStep ccsTSS p a p') : (a, p') ∈ ccsStepList p := by
  induction h with
  | rule r hr σ _ ih =>
    rcases hr with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ |
      ⟨ch, rfl⟩ | ⟨ch, rfl⟩ | ⟨b, hne, rfl⟩ | ⟨b, rfl⟩
    · change (.done, Term.eval σ ccsNil) ∈ ccsStepList (Term.eval σ ccsTick)
      have hc := eval_ccs_const_eq σ
      rw [hc.1, hc.2]
      exact List.mem_cons_self ..
    · change (b, σ 0) ∈ ccsStepList (Term.eval σ (ccsPref b (.var 0)))
      exact List.mem_cons_self ..
    · change (b, σ 2) ∈ ccsStepList (Term.eval σ (ccsChoice (.var 0) (.var 1)))
      rw [ccsChoice, eval_binary_ccs .choice rfl]
      simp only [ccsStepList, Term.subst_var, List.mem_append]
      exact Or.inl (ih _ (List.mem_cons_self ..))
    · change (b, σ 2) ∈ ccsStepList (Term.eval σ (ccsChoice (.var 0) (.var 1)))
      rw [ccsChoice, eval_binary_ccs .choice rfl]
      simp only [ccsStepList, Term.subst_var, List.mem_append]
      exact Or.inr (ih _ (List.mem_cons_self ..))
    · change (b, Term.eval σ (ccsPar (.var 2) (.var 1))) ∈
        ccsStepList (Term.eval σ (ccsPar (.var 0) (.var 1)))
      simp only [ccsPar, eval_binary_ccs .par rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨(b, σ 2), ih _ (List.mem_cons_self ..), rfl⟩)
    · change (b, Term.eval σ (ccsPar (.var 0) (.var 2))) ∈
        ccsStepList (Term.eval σ (ccsPar (.var 0) (.var 1)))
      simp only [ccsPar, eval_binary_ccs .par rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(b, σ 2), ih _ (List.mem_cons_self ..), rfl⟩)
    · change (.tau, Term.eval σ (ccsPar (.var 2) (.var 3))) ∈
        ccsStepList (Term.eval σ (ccsPar (.var 0) (.var 1)))
      simp only [ccsPar, eval_binary_ccs .par rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_flatMap, List.mem_filterMap]
      refine Or.inr ⟨(.send ch, σ 2), ih _ (List.mem_cons_self ..),
        (.recv ch, σ 3), ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
      simp
    · change (.tau, Term.eval σ (ccsPar (.var 2) (.var 3))) ∈
        ccsStepList (Term.eval σ (ccsPar (.var 0) (.var 1)))
      simp only [ccsPar, eval_binary_ccs .par rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_flatMap, List.mem_filterMap]
      refine Or.inr ⟨(.recv ch, σ 2), ih _ (List.mem_cons_self ..),
        (.send ch, σ 3), ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
      simp
    · change (b, Term.eval σ (ccsSeq (.var 2) (.var 1))) ∈
        ccsStepList (Term.eval σ (ccsSeq (.var 0) (.var 1)))
      simp only [ccsSeq, eval_binary_ccs .seq rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_filterMap]
      refine Or.inl ⟨(b, σ 2), ih _ (List.mem_cons_self ..), ?_⟩
      simp [hne]
    · change (b, σ 3) ∈ ccsStepList (Term.eval σ (ccsSeq (.var 0) (.var 1)))
      simp only [ccsSeq, eval_binary_ccs .seq rfl, ccsStepList, Term.subst_var,
        List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨(.done, σ 2), ih _ (List.mem_cons_self ..), ?_⟩
      simp only [ite_true]
      exact ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Exact equivalence between `TSSStep ccsTSS` and membership in the executable list `ccsStepList`. -/
theorem tssStep_ccs_iff_mem_stepList (p : CTerm ccsSig) (a : CCSAct) (p' : CTerm ccsSig) :
    TSSStep ccsTSS p a p' ↔ (a, p') ∈ ccsStepList p :=
  ⟨ccsStepList_complete, ccsStepList_sound p a p'⟩

/-- Concrete CCS witness 1 (`rfl`/`decide` executable check): `a.0 ∼ a.0 + a.0` in `ccsTSS`. -/
theorem ccs_choice_idempotent_witness (a : CCSAct) :
    Bisim ccsTSS (ccsPref a ccsNil) (ccsChoice (ccsPref a ccsNil) (ccsPref a ccsNil)) := by
  let p : CTerm ccsSig := ccsPref a ccsNil
  let q : CTerm ccsSig := ccsChoice p p
  refine ⟨fun x y => x = y ∨ (x = p ∧ y = q), ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro x y l x' (rfl | ⟨rfl, rfl⟩) hstep
    · exact ⟨x', hstep, Or.inl rfl⟩
    · rw [tssStep_ccs_iff_mem_stepList] at hstep
      simp only [p, ccsPref, ccsStepList, List.mem_singleton, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine ⟨ccsNil, ?_, Or.inl rfl⟩
      rw [tssStep_ccs_iff_mem_stepList]
      simp [q, p, ccsChoice, ccsPref, ccsStepList]
  · rintro x y l y' (rfl | ⟨rfl, rfl⟩) hstep
    · exact ⟨y', hstep, Or.inl rfl⟩
    · rw [tssStep_ccs_iff_mem_stepList] at hstep
      simp [q, p, ccsChoice, ccsPref, ccsStepList] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine ⟨ccsNil, ?_, Or.inl rfl⟩
      rw [tssStep_ccs_iff_mem_stepList]
      simp [p, ccsPref, ccsStepList]

/-- Concrete CCS witness 2: by one-line congruence (`ccs_combinator_congruence_suite`),
`(a.0) ‖ (b.0) ∼ (a.0 + a.0) ‖ (b.0)` and `(a.0) ; (b.0) ∼ (a.0 + a.0) ; (b.0)`. -/
theorem ccs_congruence_concrete_witness (a b : CCSAct) :
    Bisim ccsTSS
      (ccsPar (ccsPref a ccsNil) (ccsPref b ccsNil))
      (ccsPar (ccsChoice (ccsPref a ccsNil) (ccsPref a ccsNil)) (ccsPref b ccsNil)) ∧
    Bisim ccsTSS
      (ccsSeq (ccsPref a ccsNil) (ccsPref b ccsNil))
      (ccsSeq (ccsChoice (ccsPref a ccsNil) (ccsPref a ccsNil)) (ccsPref b ccsNil)) :=
  ⟨ccs_combinator_congruence_suite.2.2.1 _ _ _ _ (ccs_choice_idempotent_witness a) (Bisim.refl _),
    ccs_combinator_congruence_suite.2.2.2 _ _ _ _ (ccs_choice_idempotent_witness a) (Bisim.refl _)⟩

/-- Concrete executable `rfl`/`decide` CCS synchronization witness:
`(0!.0 ‖ 0?.0)` derives a `τ`-synchronization step to `(0 ‖ 0)` with countably checked step list
length `3` (two interleavings plus one handshake). -/
theorem ccs_sync_witness :
    (ccsStepList (ccsPar (ccsPref (.send 0) ccsNil) (ccsPref (.recv 0) ccsNil))).length = 3 ∧
    TSSStep ccsTSS (ccsPar (ccsPref (.send 0) ccsNil) (ccsPref (.recv 0) ccsNil))
      .tau (ccsPar ccsNil ccsNil) := by
  refine ⟨rfl, ?_⟩
  rw [tssStep_ccs_iff_mem_stepList]
  simp [ccsStepList, ccsPar, ccsPref, ccsNil]

/-- Concrete executable `rfl` CCS sequential-composition handoff witness:
`(1 ; (0!.0))` takes an immediate `0!`-transition to `0` by handing off termination of `1`. -/
theorem ccs_seq_handoff_witness :
    (ccsStepList (ccsSeq ccsTick (ccsPref (.send 0) ccsNil))).length = 1 ∧
    TSSStep ccsTSS (ccsSeq ccsTick (ccsPref (.send 0) ccsNil)) (.send 0) ccsNil := by
  refine ⟨rfl, ?_⟩
  rw [tssStep_ccs_iff_mem_stepList]
  simp [ccsStepList, ccsSeq, ccsTick, ccsPref, ccsNil]

/-! ## Section 4: Flagship Theorem 3 — Format-Violation Sharpness Counterexamples -/

/-- Two-action alphabet `{a, b}` used for compact sharpness counterexamples. -/
inductive TwoAct : Type where
  -- Probe/process action `a`.
  | a : TwoAct
  -- Distinguishing context action `b`.
  | b : TwoAct
  deriving DecidableEq, Repr

/-! ### Counterexample 3(a1): Syntactic-Pattern / Lookahead Violation (`isPref(a.x) —b→ 0`) -/

/-- Operator symbols for the syntactic-pattern counterexample signature. -/
inductive LookaheadOp : Type where
  -- Deadlock constant `0` (arity 0).
  | nil : LookaheadOp
  -- Action-`a` prefix `a.P` (arity 1).
  | prefA : LookaheadOp
  -- Nondeterministic choice `P + Q` (arity 2).
  | choice : LookaheadOp
  -- Non-`tyft` syntactic prefix detector `isPref(P)` (arity 1).
  | isPref : LookaheadOp
  deriving DecidableEq, Repr

/-- Signature for Counterexample 3(a1). -/
def lookaheadSig : Sig where
  Op := LookaheadOp
  arity
    | .nil => 0
    | .prefA => 1
    | .choice => 2
    | .isPref => 1

/-- Constant `0` in `lookaheadSig`. -/
def laNil {V : Type} : Term lookaheadSig V := .app .nil Fin.elim0

/-- Prefix `a.P` in `lookaheadSig`. -/
def laPrefA {V : Type} (p : Term lookaheadSig V) : Term lookaheadSig V :=
  .app .prefA (fun _ => p)

/-- Choice `P + Q` in `lookaheadSig`. -/
def laChoice {V : Type} (p q : Term lookaheadSig V) : Term lookaheadSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Prefix-testing context `isPref(P)` in `lookaheadSig`. -/
def laIsPref {V : Type} (p : Term lookaheadSig V) : Term lookaheadSig V :=
  .app .isPref (fun _ => p)

/-- The non-`tyft` syntactic-pattern rule `isPref(a.x₀) —b→ 0`: its conclusion source is nested
(`isPref(prefA(x₀))`) rather than flat `f(x₁, …, x_k)`. -/
def laBadRule : Rule lookaheadSig TwoAct Nat where
  premises := []
  conclusion := ⟨laIsPref (laPrefA (.var 0)), .b, laNil⟩

/-- Standard `tyft` prefix rule `a.x₀ —a→ x₀`. -/
def laRulePref : Rule lookaheadSig TwoAct Nat where
  premises := []
  conclusion := ⟨laPrefA (.var 0), .a, .var 0⟩

/-- Standard `tyft` left-choice rule `x₀ —l→ x₂ ⊢ x₀ + x₁ —l→ x₂`. -/
def laRuleChoiceL (l : TwoAct) : Rule lookaheadSig TwoAct Nat where
  premises := [⟨.var 0, l, .var 2⟩]
  conclusion := ⟨laChoice (.var 0) (.var 1), l, .var 2⟩

/-- Standard `tyft` right-choice rule `x₁ —l→ x₂ ⊢ x₀ + x₁ —l→ x₂`. -/
def laRuleChoiceR (l : TwoAct) : Rule lookaheadSig TwoAct Nat where
  premises := [⟨.var 1, l, .var 2⟩]
  conclusion := ⟨laChoice (.var 0) (.var 1), l, .var 2⟩

/-- Counterexample TSS 3(a1) combining `prefA`, `choice`, and the non-`tyft` rule `laBadRule`. -/
def lookaheadTSS : TSS lookaheadSig TwoAct Nat where
  rules r :=
    r = laRulePref ∨
    (∃ l, r = laRuleChoiceL l) ∨
    (∃ l, r = laRuleChoiceR l) ∨
    r = laBadRule

/-- `laBadRule` violates the `tyft`/`tyxt` rule format (`¬ IsTyftTyxtRule laBadRule`). -/
theorem laBadRule_not_tyftTyxt : ¬ IsTyftTyxtRule laBadRule := by
  rintro (htyft | htyxt)
  · rcases htyft.conclusion_tyft with ⟨f, xs, _, hsrc⟩
    change Term.app (S := lookaheadSig) .isPref (fun _ => laPrefA (.var 0)) =
      Term.app (S := lookaheadSig) f (fun i => .var (xs i)) at hsrc
    have hf : LookaheadOp.isPref = f := (Term.app.inj hsrc).1
    subst hf
    have hfun := eq_of_heq (Term.app.inj hsrc).2
    have h0 := congrFun hfun ⟨0, Nat.zero_lt_one⟩
    cases h0
  · rcases htyxt.conclusion_tyxt with ⟨x, hsrc⟩
    cases hsrc

/-- Inversion lemma: transitions of `a.0` in `lookaheadTSS` are exclusively `(a, 0)`. -/
private theorem la_step_prefA_nil {l : TwoAct} {q : CTerm lookaheadSig}
    (h : TSSStep lookaheadTSS (laPrefA laNil) l q) : l = .a ∧ q = laNil := by
  generalize hsrc : (laPrefA laNil : CTerm lookaheadSig) = p₀ at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
    · change Term.app (S := lookaheadSig) .prefA (fun _ => laNil) =
        Term.app (S := lookaheadSig) .prefA (fun _ => σ 0) at hsrc
      have h0 : laNil = σ 0 := congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨0, Nat.zero_lt_one⟩
      exact ⟨rfl, h0.symm⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc

/-- Inversion lemma: transitions of `a.0 + a.0` in `lookaheadTSS` are exclusively `(a, 0)`. -/
private theorem la_step_choice_prefA_nil {l : TwoAct} {q : CTerm lookaheadSig}
    (h : TSSStep lookaheadTSS (laChoice (laPrefA laNil) (laPrefA laNil)) l q) :
    l = .a ∧ q = laNil := by
  generalize hsrc : (laChoice (laPrefA laNil) (laPrefA laNil) : CTerm lookaheadSig) = p₀ at h
  cases h with
  | rule r hr σ hprem =>
    rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
    · cases hsrc
    · change Term.app (S := lookaheadSig) .choice
          (fun i => if i.val = 0 then laPrefA laNil else laPrefA laNil) =
        Term.app (S := lookaheadSig) .choice
          (fun i => (if i.val = 0 then Term.var 0 else Term.var 1).eval σ) at hsrc
      have h0 : laPrefA laNil = σ 0 :=
        congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨0, Nat.zero_lt_two⟩
      have hp : TSSStep lookaheadTSS (σ 0) l' (σ 2) := hprem _ (List.mem_cons_self ..)
      rw [← h0] at hp
      exact la_step_prefA_nil hp
    · change Term.app (S := lookaheadSig) .choice
          (fun i => if i.val = 0 then laPrefA laNil else laPrefA laNil) =
        Term.app (S := lookaheadSig) .choice
          (fun i => (if i.val = 0 then Term.var 0 else Term.var 1).eval σ) at hsrc
      have h1 : laPrefA laNil = σ 1 :=
        congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨1, Nat.one_lt_two⟩
      have hp : TSSStep lookaheadTSS (σ 1) l' (σ 2) := hprem _ (List.mem_cons_self ..)
      rw [← h1] at hp
      exact la_step_prefA_nil hp
    · cases hsrc

/-- `a.0` and `a.0 + a.0` are strongly bisimilar in `lookaheadTSS`. -/
theorem lookahead_bisim_pair :
    Bisim lookaheadTSS (laPrefA laNil) (laChoice (laPrefA laNil) (laPrefA laNil)) := by
  let p : CTerm lookaheadSig := laPrefA laNil
  let q : CTerm lookaheadSig := laChoice p p
  have hp_step : TSSStep lookaheadTSS p .a laNil :=
    TSSStep.rule (T := lookaheadTSS) laRulePref (Or.inl rfl) (fun _ => laNil) (fun _ h => nomatch h)
  have hq_step : TSSStep lookaheadTSS q .a laNil := by
    let σ : Nat → CTerm lookaheadSig := fun | 0 => p | 1 => p | _ => laNil
    have hstep := TSSStep.rule (T := lookaheadTSS) (laRuleChoiceL .a) (Or.inr (Or.inl ⟨.a, rfl⟩)) σ (by
      intro f hf
      simp only [laRuleChoiceL, List.mem_singleton] at hf
      subst hf
      exact hp_step)
    have hsrc : Term.eval σ (laChoice (.var 0) (.var 1)) = q := by
      refine congrArg (Term.app (S := lookaheadSig) .choice) ?_
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    change TSSStep lookaheadTSS (Term.eval σ (laChoice (.var 0) (.var 1))) .a laNil at hstep
    rwa [hsrc] at hstep
  refine ⟨fun x y => x = y ∨ (x = p ∧ y = q), ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro x y l x' (rfl | ⟨rfl, rfl⟩) hstep
    · exact ⟨x', hstep, Or.inl rfl⟩
    · rcases la_step_prefA_nil hstep with ⟨rfl, rfl⟩
      exact ⟨laNil, hq_step, Or.inl rfl⟩
  · rintro x y l y' (rfl | ⟨rfl, rfl⟩) hstep
    · exact ⟨y', hstep, Or.inl rfl⟩
    · rcases la_step_choice_prefA_nil hstep with ⟨rfl, rfl⟩
      exact ⟨laNil, hp_step, Or.inl rfl⟩

/-- **Flagship Counterexample 3(a1) — Syntactic-Pattern / Lookahead Sharpness:**
Dropping flat conclusion sources breaks bisimulation congruence: `a.0 ∼ a.0 + a.0`, yet
`isPref(a.0) —b→ 0` while `isPref(a.0 + a.0)` has no `b`-transition, so `¬ IsCongruence lookaheadTSS`. -/
theorem lookaheadTSS_not_congruence :
    ¬ IsTyftTyxtRule laBadRule ∧
    Bisim lookaheadTSS (laPrefA laNil) (laChoice (laPrefA laNil) (laPrefA laNil)) ∧
    ¬ Bisim lookaheadTSS
        (laIsPref (laPrefA laNil))
        (laIsPref (laChoice (laPrefA laNil) (laPrefA laNil))) ∧
    ¬ IsCongruence lookaheadTSS := by
  have hbad_step : TSSStep lookaheadTSS (laIsPref (laPrefA laNil)) .b laNil := by
    have h := TSSStep.rule (T := lookaheadTSS) laBadRule (Or.inr (Or.inr (Or.inr rfl)))
      (fun _ => laNil) (fun _ h => nomatch h)
    have hnil : Term.eval (fun _ => laNil) (laNil : Term lookaheadSig Nat) = laNil :=
      congrArg (Term.app (S := lookaheadSig) .nil) (funext fun i => Fin.elim0 i)
    change TSSStep lookaheadTSS (laIsPref (laPrefA laNil)) .b
      (Term.eval (fun _ => laNil) (laNil : Term lookaheadSig Nat)) at h
    rwa [hnil] at h
  have hno_step : ∀ q', ¬ TSSStep lookaheadTSS
      (laIsPref (laChoice (laPrefA laNil) (laPrefA laNil))) .b q' := by
    intro q' hstep
    generalize hsrc :
      (laIsPref (laChoice (laPrefA laNil) (laPrefA laNil)) : CTerm lookaheadSig) = p₀ at hstep
    generalize hact : TwoAct.b = act at hstep
    cases hstep with
    | rule r hr σ _ =>
      rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
      · cases hsrc
      · cases hsrc
      · cases hsrc
      · change Term.app (S := lookaheadSig) .isPref
            (fun _ => laChoice (laPrefA laNil) (laPrefA laNil)) =
          Term.app (S := lookaheadSig) .isPref (fun _ => laPrefA (σ 0)) at hsrc
        have h0 := congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨0, Nat.zero_lt_one⟩
        cases h0
  have hnot_bisim : ¬ Bisim lookaheadTSS
      (laIsPref (laPrefA laNil)) (laIsPref (laChoice (laPrefA laNil) (laPrefA laNil))) := by
    intro hbis
    rcases (isBisimulation_bisim lookaheadTSS).forth hbis hbad_step with ⟨q', hq', _⟩
    exact hno_step q' hq'
  have hnot_cong : ¬ IsCongruence lookaheadTSS := by
    intro hc
    exact hnot_bisim (hc .isPref _ _ (fun _ => lookahead_bisim_pair))
  exact ⟨laBadRule_not_tyftTyxt, lookahead_bisim_pair, hnot_bisim, hnot_cong⟩

/-! ### Counterexample 3(a2): Non-Linear Conclusion-Source Variable Violation (`eqTest(x, x) —b→ 0`) -/

/-- Operator symbols for the non-linear conclusion-source counterexample signature. -/
inductive NonLinOp : Type where
  -- Deadlock constant `0` (arity 0).
  | nil : NonLinOp
  -- Action-`a` prefix `a.P` (arity 1).
  | prefA : NonLinOp
  -- Nondeterministic choice `P + Q` (arity 2).
  | choice : NonLinOp
  -- Non-linear syntactic equality tester `eqTest(P, Q)` (arity 2).
  | eqTest : NonLinOp
  deriving DecidableEq, Repr

/-- Signature for Counterexample 3(a2). -/
def nonLinSig : Sig where
  Op := NonLinOp
  arity
    | .nil => 0
    | .prefA => 1
    | .choice => 2
    | .eqTest => 2

/-- Constant `0` in `nonLinSig`. -/
def nlNil {V : Type} : Term nonLinSig V := .app .nil Fin.elim0

/-- Prefix `a.P` in `nonLinSig`. -/
def nlPrefA {V : Type} (p : Term nonLinSig V) : Term nonLinSig V :=
  .app .prefA (fun _ => p)

/-- Choice `P + Q` in `nonLinSig`. -/
def nlChoice {V : Type} (p q : Term nonLinSig V) : Term nonLinSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Syntactic-equality tester `eqTest(P, Q)` in `nonLinSig`. -/
def nlEqTest {V : Type} (p q : Term nonLinSig V) : Term nonLinSig V :=
  .app .eqTest (fun i => if i.val = 0 then p else q)

/-- Non-linear rule `eqTest(x₀, x₀) —b→ 0`: repeats variable `0` in the conclusion source,
violating distinctness (`∀ i j, xs i = xs j → i = j`). -/
def nlBadRule : Rule nonLinSig TwoAct Nat where
  premises := []
  conclusion := ⟨nlEqTest (.var 0) (.var 0), .b, nlNil⟩

/-- Standard `tyft` prefix rule in `nonLinSig`. -/
def nlRulePref : Rule nonLinSig TwoAct Nat where
  premises := []
  conclusion := ⟨nlPrefA (.var 0), .a, .var 0⟩

/-- Standard `tyft` left-choice rule in `nonLinSig`. -/
def nlRuleChoiceL (l : TwoAct) : Rule nonLinSig TwoAct Nat where
  premises := [⟨.var 0, l, .var 2⟩]
  conclusion := ⟨nlChoice (.var 0) (.var 1), l, .var 2⟩

/-- Standard `tyft` right-choice rule in `nonLinSig`. -/
def nlRuleChoiceR (l : TwoAct) : Rule nonLinSig TwoAct Nat where
  premises := [⟨.var 1, l, .var 2⟩]
  conclusion := ⟨nlChoice (.var 0) (.var 1), l, .var 2⟩

/-- Counterexample TSS 3(a2) with non-linear syntactic equality rule `nlBadRule`. -/
def nonLinTSS : TSS nonLinSig TwoAct Nat where
  rules r :=
    r = nlRulePref ∨
    (∃ l, r = nlRuleChoiceL l) ∨
    (∃ l, r = nlRuleChoiceR l) ∨
    r = nlBadRule

/-- `nlBadRule` fails `IsTyftTyxtRule` because variable `0` is duplicated in `eqTest(x₀, x₀)`. -/
theorem nlBadRule_not_tyftTyxt : ¬ IsTyftTyxtRule nlBadRule := by
  rintro (htyft | htyxt)
  · rcases htyft.conclusion_tyft with ⟨f, xs, hinj, hsrc⟩
    change Term.app (S := nonLinSig) .eqTest (fun i => if i.val = 0 then .var 0 else .var 0) =
      Term.app (S := nonLinSig) f (fun i => .var (xs i)) at hsrc
    have hf : NonLinOp.eqTest = f := (Term.app.inj hsrc).1
    subst hf
    have hfun := eq_of_heq (Term.app.inj hsrc).2
    have h0 : Term.var (S := nonLinSig) 0 = Term.var (xs ⟨0, Nat.zero_lt_two⟩) :=
      congrFun hfun ⟨0, Nat.zero_lt_two⟩
    have h1 : Term.var (S := nonLinSig) 0 = Term.var (xs ⟨1, Nat.one_lt_two⟩) :=
      congrFun hfun ⟨1, Nat.one_lt_two⟩
    have heq : xs ⟨0, Nat.zero_lt_two⟩ = xs ⟨1, Nat.one_lt_two⟩ :=
      (Term.var.inj h0).symm.trans (Term.var.inj h1)
    have hfin := hinj ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ heq
    cases hfin
  · rcases htyxt.conclusion_tyxt with ⟨x, hsrc⟩
    cases hsrc

/-- Inversion lemma for `a.0` in `nonLinTSS`. -/
private theorem nl_step_prefA_nil {l : TwoAct} {q : CTerm nonLinSig}
    (h : TSSStep nonLinTSS (nlPrefA nlNil) l q) : l = .a ∧ q = nlNil := by
  generalize hsrc : (nlPrefA nlNil : CTerm nonLinSig) = p₀ at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
    · change Term.app (S := nonLinSig) .prefA (fun _ => nlNil) =
        Term.app (S := nonLinSig) .prefA (fun _ => σ 0) at hsrc
      have h0 : nlNil = σ 0 := congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨0, Nat.zero_lt_one⟩
      exact ⟨rfl, h0.symm⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc

/-- Inversion lemma for `a.0 + a.0` in `nonLinTSS`. -/
private theorem nl_step_choice_prefA_nil {l : TwoAct} {q : CTerm nonLinSig}
    (h : TSSStep nonLinTSS (nlChoice (nlPrefA nlNil) (nlPrefA nlNil)) l q) :
    l = .a ∧ q = nlNil := by
  generalize hsrc : (nlChoice (nlPrefA nlNil) (nlPrefA nlNil) : CTerm nonLinSig) = p₀ at h
  cases h with
  | rule r hr σ hprem =>
    rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
    · cases hsrc
    · change Term.app (S := nonLinSig) .choice
          (fun i => if i.val = 0 then nlPrefA nlNil else nlPrefA nlNil) =
        Term.app (S := nonLinSig) .choice
          (fun i => (if i.val = 0 then Term.var 0 else Term.var 1).eval σ) at hsrc
      have h0 : nlPrefA nlNil = σ 0 :=
        congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨0, Nat.zero_lt_two⟩
      have hp : TSSStep nonLinTSS (σ 0) l' (σ 2) := hprem _ (List.mem_cons_self ..)
      rw [← h0] at hp
      exact nl_step_prefA_nil hp
    · change Term.app (S := nonLinSig) .choice
          (fun i => if i.val = 0 then nlPrefA nlNil else nlPrefA nlNil) =
        Term.app (S := nonLinSig) .choice
          (fun i => (if i.val = 0 then Term.var 0 else Term.var 1).eval σ) at hsrc
      have h1 : nlPrefA nlNil = σ 1 :=
        congrFun (eq_of_heq (Term.app.inj hsrc).2) ⟨1, Nat.one_lt_two⟩
      have hp : TSSStep nonLinTSS (σ 1) l' (σ 2) := hprem _ (List.mem_cons_self ..)
      rw [← h1] at hp
      exact nl_step_prefA_nil hp
    · cases hsrc

/-- **Flagship Counterexample 3(a2) — Non-Linear Conclusion-Source Sharpness:**
Dropping linearity of conclusion source variables breaks bisimulation congruence:
`a.0 ∼ a.0 + a.0`, yet `eqTest(a.0, a.0) —b→ 0` while `eqTest(a.0, a.0 + a.0)` is deadlocked. -/
theorem nonLinTSS_not_congruence :
    ¬ IsTyftTyxtRule nlBadRule ∧
    Bisim nonLinTSS (nlPrefA nlNil) (nlChoice (nlPrefA nlNil) (nlPrefA nlNil)) ∧
    ¬ Bisim nonLinTSS
        (nlEqTest (nlPrefA nlNil) (nlPrefA nlNil))
        (nlEqTest (nlPrefA nlNil) (nlChoice (nlPrefA nlNil) (nlPrefA nlNil))) ∧
    ¬ IsCongruence nonLinTSS := by
  let p : CTerm nonLinSig := nlPrefA nlNil
  let q : CTerm nonLinSig := nlChoice p p
  have hp_step : TSSStep nonLinTSS p .a nlNil :=
    TSSStep.rule (T := nonLinTSS) nlRulePref (Or.inl rfl) (fun _ => nlNil) (fun _ h => nomatch h)
  have hq_step : TSSStep nonLinTSS q .a nlNil := by
    let σ : Nat → CTerm nonLinSig := fun | 0 => p | 1 => p | _ => nlNil
    have hstep := TSSStep.rule (T := nonLinTSS) (nlRuleChoiceL .a) (Or.inr (Or.inl ⟨.a, rfl⟩)) σ (by
      intro f hf
      simp only [nlRuleChoiceL, List.mem_singleton] at hf
      subst hf
      exact hp_step)
    have hsrc : Term.eval σ (nlChoice (.var 0) (.var 1)) = q := by
      refine congrArg (Term.app (S := nonLinSig) .choice) ?_
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    change TSSStep nonLinTSS (Term.eval σ (nlChoice (.var 0) (.var 1))) .a nlNil at hstep
    rwa [hsrc] at hstep
  have hbis_pq : Bisim nonLinTSS p q := by
    refine ⟨fun x y => x = y ∨ (x = p ∧ y = q), ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro x y l x' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨x', hstep, Or.inl rfl⟩
      · rcases nl_step_prefA_nil hstep with ⟨rfl, rfl⟩
        exact ⟨nlNil, hq_step, Or.inl rfl⟩
    · rintro x y l y' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨y', hstep, Or.inl rfl⟩
      · rcases nl_step_choice_prefA_nil hstep with ⟨rfl, rfl⟩
        exact ⟨nlNil, hp_step, Or.inl rfl⟩
  have hbad_step : TSSStep nonLinTSS (nlEqTest p p) .b nlNil := by
    have h := TSSStep.rule (T := nonLinTSS) nlBadRule (Or.inr (Or.inr (Or.inr rfl)))
      (fun _ => p) (fun _ h => nomatch h)
    have hsrc : Term.eval (fun _ => p) (nlEqTest (.var 0) (.var 0)) = nlEqTest p p := by
      refine congrArg (Term.app (S := nonLinSig) .eqTest) ?_
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    have hnil : Term.eval (fun _ => p) (nlNil : Term nonLinSig Nat) = nlNil :=
      congrArg (Term.app (S := nonLinSig) .nil) (funext fun i => Fin.elim0 i)
    change TSSStep nonLinTSS (Term.eval (fun _ => p) (nlEqTest (.var 0) (.var 0))) .b
      (Term.eval (fun _ => p) (nlNil : Term nonLinSig Nat)) at h
    rwa [hsrc, hnil] at h
  have hno_step : ∀ r', ¬ TSSStep nonLinTSS (nlEqTest p q) .b r' := by
    intro r' hstep
    generalize hsrc : (nlEqTest p q : CTerm nonLinSig) = p₀ at hstep
    generalize hact : TwoAct.b = act at hstep
    cases hstep with
    | rule r hr σ _ =>
      rcases hr with rfl | ⟨l', rfl⟩ | ⟨l', rfl⟩ | rfl
      · cases hsrc
      · cases hsrc
      · cases hsrc
      · change Term.app (S := nonLinSig) .eqTest (fun i => if i.val = 0 then p else q) =
          Term.app (S := nonLinSig) .eqTest
            (fun i => (if i.val = 0 then Term.var 0 else Term.var 0).eval σ) at hsrc
        have hfun := eq_of_heq (Term.app.inj hsrc).2
        have h0 : p = σ 0 := congrFun hfun ⟨0, Nat.zero_lt_two⟩
        have h1 : q = σ 0 := congrFun hfun ⟨1, Nat.one_lt_two⟩
        have hpq_eq : p = q := h0.trans h1.symm
        have hpq_op : NonLinOp.prefA = NonLinOp.choice := (Term.app.inj hpq_eq).1
        cases hpq_op
  have hnot_bis : ¬ Bisim nonLinTSS (nlEqTest p p) (nlEqTest p q) := by
    intro hb
    rcases (isBisimulation_bisim nonLinTSS).forth hb hbad_step with ⟨r', hr', _⟩
    exact hno_step r' hr'
  have hnot_cong : ¬ IsCongruence nonLinTSS := by
    intro hc
    exact hnot_bis (binary_congr_apply hc .eqTest rfl (Bisim.refl p) hbis_pq)
  exact ⟨nlBadRule_not_tyftTyxt, hbis_pq, hnot_bis, hnot_cong⟩

/-! ### Counterexample 3(b): Circular / Non-Well-Founded Premise Sharpness -/

/-- Operator symbols for the circular-premise sharpness counterexample:
a period-1 `a`-loop (`loop1`), a period-3 `a`-cycle (`cyc0 → cyc1 → cyc2 → cyc0`), deadlock `nil`,
and a 2-cycle detector `cycTest(x)`. -/
inductive CycOp : Type where
  -- Deadlock constant `0` (arity 0).
  | nil : CycOp
  -- Period-1 infinite `a`-loop `loop1 —a→ loop1` (arity 0).
  | loop1 : CycOp
  -- First state of period-3 `a`-cycle `cyc0 —a→ cyc1` (arity 0).
  | cyc0 : CycOp
  -- Second state of period-3 `a`-cycle `cyc1 —a→ cyc2` (arity 0).
  | cyc1 : CycOp
  -- Third state of period-3 `a`-cycle `cyc2 —a→ cyc0` (arity 0).
  | cyc2 : CycOp
  -- Unary operator detecting syntactic 2-cycles `x —a→ y ∧ y —a→ x` (arity 1).
  | cycTest : CycOp
  deriving DecidableEq, Repr

/-- Signature for Counterexample 3(b). -/
def cycSig : Sig where
  Op := CycOp
  arity
    | .nil => 0
    | .loop1 => 0
    | .cyc0 => 0
    | .cyc1 => 0
    | .cyc2 => 0
    | .cycTest => 1

/-- Deadlock constant `0` in `cycSig`. -/
def cycNil {V : Type} : Term cycSig V := .app .nil Fin.elim0

/-- Period-1 `a`-loop constant `loop1` in `cycSig`. -/
def cycLoop1 {V : Type} : Term cycSig V := .app .loop1 Fin.elim0

/-- First state `cyc0` of the period-3 `a`-cycle in `cycSig`. -/
def cycState0 {V : Type} : Term cycSig V := .app .cyc0 Fin.elim0

/-- Second state `cyc1` of the period-3 `a`-cycle in `cycSig`. -/
def cycState1 {V : Type} : Term cycSig V := .app .cyc1 Fin.elim0

/-- Third state `cyc2` of the period-3 `a`-cycle in `cycSig`. -/
def cycState2 {V : Type} : Term cycSig V := .app .cyc2 Fin.elim0

/-- Unary `cycTest(t)` term in `cycSig`. -/
def cycTestTerm {V : Type} (t : Term cycSig V) : Term cycSig V :=
  .app .cycTest (fun _ => t)

/-- Axiom `loop1 —a→ loop1`. -/
def cycRuleLoop1 : Rule cycSig TwoAct Nat where
  premises := []
  conclusion := ⟨cycLoop1, .a, cycLoop1⟩

/-- Axiom `cyc0 —a→ cyc1`. -/
def cycRule01 : Rule cycSig TwoAct Nat where
  premises := []
  conclusion := ⟨cycState0, .a, cycState1⟩

/-- Axiom `cyc1 —a→ cyc2`. -/
def cycRule12 : Rule cycSig TwoAct Nat where
  premises := []
  conclusion := ⟨cycState1, .a, cycState2⟩

/-- Axiom `cyc2 —a→ cyc0`. -/
def cycRule20 : Rule cycSig TwoAct Nat where
  premises := []
  conclusion := ⟨cycState2, .a, cycState0⟩

/-- Circular-premise rule `x₀ —a→ x₁, x₁ —a→ x₀ ⊢ cycTest(x₀) —b→ 0` with a 2-cycle
`0 ≺ 1 ≺ 0` in `RuleDep` (violating both `WellFoundedRule` and premise/source disjointness). -/
def cycBadRule : Rule cycSig TwoAct Nat where
  premises := [⟨.var 0, .a, .var 1⟩, ⟨.var 1, .a, .var 0⟩]
  conclusion := ⟨cycTestTerm (.var 0), .b, cycNil⟩

/-- Counterexample TSS 3(b) with period-1 and period-3 `a`-loops plus the circular 2-cycle rule
`cycBadRule`. -/
def cycTSS : TSS cycSig TwoAct Nat where
  rules r :=
    r = cycRuleLoop1 ∨ r = cycRule01 ∨ r = cycRule12 ∨ r = cycRule20 ∨ r = cycBadRule

/-- `cycBadRule` has a 2-cycle `0 ≺ 1 ≺ 0` in `RuleDep`, hence fails `WellFoundedRule`. -/
theorem cycBadRule_not_wellFounded : ¬ WellFoundedRule cycBadRule :=
  not_wellFoundedRule_of_two_cycle (u := 0) (v := 1)
    ⟨⟨.var 0, .a, .var 1⟩, List.mem_cons_self .., rfl, rfl⟩
    ⟨⟨.var 1, .a, .var 0⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩

/-- Inversion helper for `loop1` in `cycTSS`. -/
private theorem cyc_step_loop1 {l : TwoAct} {q : CTerm cycSig}
    (h : TSSStep cycTSS cycLoop1 l q) : l = .a ∧ q = cycLoop1 := by
  generalize hsrc : (cycLoop1 : CTerm cycSig) = p at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, congrArg (Term.app (S := cycSig) .loop1) (funext fun i => Fin.elim0 i)⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc
    · cases hsrc

private theorem cyc_step_0 {l : TwoAct} {q : CTerm cycSig}
    (h : TSSStep cycTSS cycState0 l q) : l = .a ∧ q = cycState1 := by
  generalize hsrc : (cycState0 : CTerm cycSig) = p at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · cases hsrc
    · exact ⟨rfl, congrArg (Term.app (S := cycSig) .cyc1) (funext fun i => Fin.elim0 i)⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc

private theorem cyc_step_1 {l : TwoAct} {q : CTerm cycSig}
    (h : TSSStep cycTSS cycState1 l q) : l = .a ∧ q = cycState2 := by
  generalize hsrc : (cycState1 : CTerm cycSig) = p at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · cases hsrc
    · cases hsrc
    · exact ⟨rfl, congrArg (Term.app (S := cycSig) .cyc2) (funext fun i => Fin.elim0 i)⟩
    · cases hsrc
    · cases hsrc

private theorem cyc_step_2 {l : TwoAct} {q : CTerm cycSig}
    (h : TSSStep cycTSS cycState2 l q) : l = .a ∧ q = cycState0 := by
  generalize hsrc : (cycState2 : CTerm cycSig) = p at h
  cases h with
  | rule r hr σ _ =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · cases hsrc
    · cases hsrc
    · cases hsrc
    · exact ⟨rfl, congrArg (Term.app (S := cycSig) .cyc0) (funext fun i => Fin.elim0 i)⟩
    · cases hsrc

/-- Helper deriving the four ground constant axioms of `cycTSS`. -/
private theorem cyc_ground_steps :
    TSSStep cycTSS cycLoop1 .a cycLoop1 ∧
    TSSStep cycTSS cycState0 .a cycState1 ∧
    TSSStep cycTSS cycState1 .a cycState2 ∧
    TSSStep cycTSS cycState2 .a cycState0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := TSSStep.rule (T := cycTSS) cycRuleLoop1 (Or.inl rfl) (fun _ => cycLoop1)
      (fun _ h => nomatch h)
    have hs : Term.eval (fun _ => cycLoop1) (cycLoop1 : Term cycSig Nat) = cycLoop1 := by
      refine congrArg (Term.app (S := cycSig) .loop1) ?_; funext i; exact Fin.elim0 i
    simpa only [cycRuleLoop1, hs] using h
  · have h := TSSStep.rule (T := cycTSS) cycRule01 (Or.inr (Or.inl rfl)) (fun _ => cycLoop1)
      (fun _ h => nomatch h)
    have h0 : Term.eval (fun _ => cycLoop1) (cycState0 : Term cycSig Nat) = cycState0 := by
      refine congrArg (Term.app (S := cycSig) .cyc0) ?_; funext i; exact Fin.elim0 i
    have h1 : Term.eval (fun _ => cycLoop1) (cycState1 : Term cycSig Nat) = cycState1 := by
      refine congrArg (Term.app (S := cycSig) .cyc1) ?_; funext i; exact Fin.elim0 i
    simpa only [cycRule01, h0, h1] using h
  · have h := TSSStep.rule (T := cycTSS) cycRule12 (Or.inr (Or.inr (Or.inl rfl))) (fun _ => cycLoop1)
      (fun _ h => nomatch h)
    have h1 : Term.eval (fun _ => cycLoop1) (cycState1 : Term cycSig Nat) = cycState1 := by
      refine congrArg (Term.app (S := cycSig) .cyc1) ?_; funext i; exact Fin.elim0 i
    have h2 : Term.eval (fun _ => cycLoop1) (cycState2 : Term cycSig Nat) = cycState2 := by
      refine congrArg (Term.app (S := cycSig) .cyc2) ?_; funext i; exact Fin.elim0 i
    simpa only [cycRule12, h1, h2] using h
  · have h := TSSStep.rule (T := cycTSS) cycRule20 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun _ => cycLoop1) (fun _ h => nomatch h)
    have h2 : Term.eval (fun _ => cycLoop1) (cycState2 : Term cycSig Nat) = cycState2 := by
      refine congrArg (Term.app (S := cycSig) .cyc2) ?_; funext i; exact Fin.elim0 i
    have h0 : Term.eval (fun _ => cycLoop1) (cycState0 : Term cycSig Nat) = cycState0 := by
      refine congrArg (Term.app (S := cycSig) .cyc0) ?_; funext i; exact Fin.elim0 i
    simpa only [cycRule20, h2, h0] using h

/-- `loop1` (period-1 `a`-loop) and `cyc0` (period-3 `a`-cycle) are strongly bisimilar in `cycTSS`. -/
theorem cyc_loop1_bisim_cyc0 : Bisim cycTSS cycLoop1 cycState0 := by
  let l1 : CTerm cycSig := cycLoop1
  let c0 : CTerm cycSig := cycState0
  let c1 : CTerm cycSig := cycState1
  let c2 : CTerm cycSig := cycState2
  rcases cyc_ground_steps with ⟨hl1, hc0, hc1, hc2⟩
  refine ⟨fun x y => x = l1 ∧ (y = c0 ∨ y = c1 ∨ y = c2), ⟨?_, ?_⟩, ⟨rfl, Or.inl rfl⟩⟩
  · rintro x y act x' ⟨rfl, rfl | rfl | rfl⟩ hstep
    · rcases cyc_step_loop1 hstep with ⟨rfl, rfl⟩
      exact ⟨c1, hc0, ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    · rcases cyc_step_loop1 hstep with ⟨rfl, rfl⟩
      exact ⟨c2, hc1, ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    · rcases cyc_step_loop1 hstep with ⟨rfl, rfl⟩
      exact ⟨c0, hc2, ⟨rfl, Or.inl rfl⟩⟩
  · rintro x y act y' ⟨rfl, rfl | rfl | rfl⟩ hstep
    · rcases cyc_step_0 hstep with ⟨rfl, rfl⟩
      exact ⟨l1, hl1, ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    · rcases cyc_step_1 hstep with ⟨rfl, rfl⟩
      exact ⟨l1, hl1, ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    · rcases cyc_step_2 hstep with ⟨rfl, rfl⟩
      exact ⟨l1, hl1, ⟨rfl, Or.inl rfl⟩⟩

/-- **Flagship Counterexample 3(b) — Circular / Non-Well-Founded Premise Sharpness:**
The circular 2-cycle rule `x₀ —a→ x₁, x₁ —a→ x₀ ⊢ cycTest(x₀) —b→ 0` fails `WellFoundedRule`
(and premise/source disjointness) and breaks bisimulation congruence: `loop1 ∼ cyc0`, yet
`cycTest(loop1) —b→ 0` while `cycTest(cyc0)` has no `b`-transition, so `¬ IsCongruence cycTSS`. -/
theorem cycTSS_not_congruence :
    ¬ WellFoundedRule cycBadRule ∧
    Bisim cycTSS cycLoop1 cycState0 ∧
    ¬ Bisim cycTSS (cycTestTerm cycLoop1) (cycTestTerm cycState0) ∧
    ¬ IsCongruence cycTSS := by
  let l1 : CTerm cycSig := cycLoop1
  let c0 : CTerm cycSig := cycState0
  have hl1 : TSSStep cycTSS l1 .a l1 := cyc_ground_steps.1
  have hbad_step : TSSStep cycTSS (cycTestTerm l1) .b cycNil := by
    have h := TSSStep.rule (T := cycTSS) cycBadRule (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun _ => l1) (by
      intro f hf
      simp only [cycBadRule, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl <;> exact hl1)
    have hnil : Term.eval (fun _ => l1) (cycNil : Term cycSig Nat) = cycNil := by
      refine congrArg (Term.app (S := cycSig) .nil) ?_; funext i; exact Fin.elim0 i
    have hsrc_eval : Term.eval (fun _ => l1) (cycTestTerm (.var 0)) = cycTestTerm l1 := rfl
    change TSSStep cycTSS (Term.eval (fun _ => l1) (cycTestTerm (.var 0))) .b
      (Term.eval (fun _ => l1) (cycNil : Term cycSig Nat)) at h
    rwa [hsrc_eval, hnil] at h
  have hno_step : ∀ q', ¬ TSSStep cycTSS (cycTestTerm c0) .b q' := by
    intro q' hstep
    generalize hsrc : (cycTestTerm c0 : CTerm cycSig) = p at hstep
    generalize hact : TwoAct.b = act at hstep
    cases hstep with
    | rule r hr σ hprem =>
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · cases hsrc
      · cases hsrc
      · cases hsrc
      · cases hsrc
      · change Term.app (S := cycSig) .cycTest (fun _ => c0) =
            Term.app (S := cycSig) .cycTest (fun _ => σ 0) at hsrc
        have h0 : σ 0 = c0 := by
          have hinj := (Term.app.inj hsrc).2
          have hpt : c0 = σ 0 := congrFun (eq_of_heq hinj) ⟨0, Nat.zero_lt_one⟩
          exact hpt.symm
        have hp1 := hprem _ (List.mem_cons_self ..)
        have hp2 := hprem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [Term.subst_var, h0] at hp1 hp2
        rcases cyc_step_0 hp1 with ⟨_, h1⟩
        rw [h1] at hp2
        rcases cyc_step_1 hp2 with ⟨_, h2⟩
        have h2op : CycOp.cyc0 = CycOp.cyc2 := (Term.app.inj h2).1
        cases h2op
  have hnot_bis : ¬ Bisim cycTSS (cycTestTerm l1) (cycTestTerm c0) := by
    intro hb
    rcases (isBisimulation_bisim cycTSS).forth hb hbad_step with ⟨q', hq', _⟩
    exact hno_step q' hq'
  have hnot_cong : ¬ IsCongruence cycTSS := by
    intro hc
    exact hnot_bis (hc .cycTest _ _ (fun _ => cyc_loop1_bisim_cyc0))
  exact ⟨cycBadRule_not_wellFounded, cyc_loop1_bisim_cyc0, hnot_bis, hnot_cong⟩

/-- Syntactically pure `tyft` rule with a cyclic dependency `x₁ —a→ x₂, x₂ —a→ x₁ ⊢ cycTest(x₀) —b→ 0`
(where `x₀, x₁, x₂` are pairwise distinct): certifies that `IsTyftRule` alone does NOT imply
`WellFoundedRule`. Note (Fokkink 1994/1996): for pure positive `tyft`/`tyxt` without negative
premises, well-foundedness can be eliminated via reduction to tree rules; it is required for
Groote–Vaandrager's direct well-founded substitution construction and becomes semantically
necessary once disjointness is dropped (as in `cycBadRule`) or negative premises (`ntyft`) are
added (Groote 1993). -/
def pureCyclicTyftRule : Rule cycSig TwoAct Nat where
  premises := [⟨.var 1, .a, .var 2⟩, ⟨.var 2, .a, .var 1⟩]
  conclusion := ⟨cycTestTerm (.var 0), .b, cycNil⟩

/-- `pureCyclicTyftRule` satisfies `IsTyftRule` (checked via `isTyftRuleB = true` by `rfl`) yet
strictly fails `WellFoundedRule` via the 2-cycle `1 ≺ 2 ≺ 1`. -/
theorem pureCyclicTyftRule_tyft_not_wf :
    IsTyftRule pureCyclicTyftRule ∧ ¬ WellFoundedRule pureCyclicTyftRule :=
  ⟨isTyftRule_of_bool (by rfl : isTyftRuleB pureCyclicTyftRule = true),
    not_wellFoundedRule_of_two_cycle (u := 1) (v := 2)
      ⟨⟨.var 1, .a, .var 2⟩, List.mem_cons_self .., rfl, rfl⟩
      ⟨⟨.var 2, .a, .var 1⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩⟩

end PNP.GV92BisimCongruenceTheorem
