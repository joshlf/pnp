/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Jones83CompositionalProofRulesCore

/-!
# Soundness, Verified Compositional Case Studies, & Sharpness (Jones 1983)

This module proves the three flagship theorems of our Cliff B. Jones (1983, TOPLAS,
`doi:10.1145/69575.69577`) Rely-Guarantee formalization:

1. **Flagship Theorem 1 — Unconditional Soundness (`rgProof_sound`, `rgProof_closed_sound`,
   `jones83_soundness_theorem`):**
   - Every derivable compositional quintuple `RGProof P R G Q c` implies `RGValid P R G Q c`
     over all interleaved Aczel traces, and in particular guarantees `Q σ₀ σ_f` on every
     terminating closed-system execution (`ClosedTrace` / `R = Eq`).
   - The key compositional step (`rgValid_par_prefix_guarantees`) proceeds by snoc induction
     over the projected coupled traces (`ParCoupled`), establishing mutual rely/guarantee
     discharge without circularity.
2. **Flagship Theorem 2 — Verified Compositional Case Studies:**
   - **Monotonic Concurrent Counter (`parInc2_rgProof`, `parIncN_rgProof`):** compositional
     monotonicity `σ₀ x + 1 ≤ σ_f x` for `2`-thread and arbitrary `n`-thread parallel increment
     under `R = G = (x ≤ x')` without inspecting peer code, plus an **exact auxiliary-variable
     parallel counter** (`auxCounter_exact`) proving `σ_f x = σ₀ x + 2`.
   - **Jones's Classic Parallel `FINDP` (`findp_rgProof`, `jones83_findp_exact`):** even/odd
     threads cooperatively search `0 .. N - 1` for the least index satisfying an arbitrary
     decidable predicate `pred : ℕ → Bool`, proved exact compositionally via `RGProof.par`.
   - **Lock-Free CAS Maximum (`casMax_rgProof`, `jones83_casMax_exact`):** two concurrent
     compare-and-swap retry loops computing `x := max x v₁ ‖ x := max x v₂`, proved exact
     `σ_f x = max (σ₀ x) (max v₁ v₂)` under all interleavings.
3. **Flagship Theorem 3 — Sharpness Counterexamples & Concrete Aczel Traces:**
   - **Broken Compatibility (`rg_noCompat_unsound`):** omitting `G₁ ⊆ R₂` breaks parallel
     soundness even when `G₂ ⊆ R₁` holds.
   - **Broken Precondition Stability (`rg_unstablePre_unsound`):** omitting `Stable P R` breaks
     assignment soundness even when `StableRel Q R` holds.
   - **Broken Postcondition Stability (`rg_unstablePost_unsound`):** omitting `StableRight Q R`
     breaks assignment soundness even when `Stable P R` and `StableLeft Q R` hold.
   - **Kernel-Verified Concrete Aczel Traces (`jones83_concrete_traces`):** `rfl`/`decide`
     interleaved executions for parallel increment, parallel `FINDP` (even finds `4`, odd
     tightens to `3`), and lock-free CAS Maximum with a genuine CAS failure and retry.

## Prior Art

Building on Cliff B. Jones (1981 PhD; 1983 TOPLAS, `doi:10.1145/69575.69577`), Xu, de Roever,
and He (1997), Leonor Prensa Nieto's Isabelle/HOL mechanization (`HOL-Rely_Guarantee`, 2003),
and Vafeiadis and Parkinson (2007).
-/

set_option autoImplicit false

namespace PNP.Jones83SoundnessAndLockFreeTheorem

open PNP.Jones83RelyGuaranteeSemCore
open PNP.Jones83CompositionalProofRulesCore

/-! ### Section 1: Flagship Theorem 1 — Unconditional Soundness of Compositional Rely-Guarantee -/

/-- Semantic soundness of the `skip` rule over all Aczel traces. -/
theorem rgValid_skip {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var}
    (hP : Stable P R)
    (hG : ∀ σ, P σ → G σ σ)
    (hQ : ∀ σ, P σ → Q σ σ)
    (hQR : StableRight Q R) :
    RGValid P R G Q .skip := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_split_first_prog htr hEnv with
    ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
  · constructor
    · exact hPG.mono (fun _ _ hf => False.elim hf)
    · intro hnone; rw [hoc] at hnone; cases hnone
  · cases hps with
    | skip =>
      have hP₁ : P σ₁ := hP.reflTransGen hRT₁ hP₀
      rcases rgTrace_none_inv hrest hEnv₂ with ⟨_, hPG₂, hRT₂⟩
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁, hPG₂.mono (fun _ _ hf => False.elim hf)⟩
      · intro _
        exact hQR.reflTransGen (hQ σ₀ hP₀) (hRT₁.trans hRT₂)

/-- Semantic soundness of the atomic `assign` rule over all Aczel traces. -/
theorem rgValid_assign {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var} (x : Var) (e : AExpr Var)
    (hP : Stable P R)
    (hG : ∀ σ, P σ → G σ (updateState σ x (e.eval σ)))
    (hQ : ∀ σ, P σ → Q σ (updateState σ x (e.eval σ)))
    (hQStab : StableRel Q R) :
    RGValid P R G Q (.assign x e) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_split_first_prog htr hEnv with
    ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
  · constructor
    · exact hPG.mono (fun _ _ hf => False.elim hf)
    · intro hnone; rw [hoc] at hnone; cases hnone
  · cases hps with
    | assign =>
      have hP₁ : P σ₁ := hP.reflTransGen hRT₁ hP₀
      rcases rgTrace_none_inv hrest hEnv₂ with ⟨_, hPG₂, hRT₂⟩
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁, hPG₂.mono (fun _ _ hf => False.elim hf)⟩
      · intro _
        have hQmid : Q σ₁ (updateState σ₁ x (e.eval σ₁)) := hQ σ₁ hP₁
        exact hQStab.2.reflTransGen (hQStab.1.reflTransGen hRT₁ hQmid) hRT₂

/-- Semantic soundness of the atomic hardware `cas` rule over all Aczel traces. -/
theorem rgValid_cas {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var}
    (x : Var) (expected desired : AExpr Var) (res : Option Var)
    (hP : Stable P R)
    (hG : ∀ σ, P σ → G σ (casUpdate x expected desired res σ))
    (hQ : ∀ σ, P σ → Q σ (casUpdate x expected desired res σ))
    (hQStab : StableRel Q R) :
    RGValid P R G Q (.cas x expected desired res) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_split_first_prog htr hEnv with
    ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
  · constructor
    · exact hPG.mono (fun _ _ hf => False.elim hf)
    · intro hnone; rw [hoc] at hnone; cases hnone
  · cases hps with
    | cas =>
      have hP₁ : P σ₁ := hP.reflTransGen hRT₁ hP₀
      rcases rgTrace_none_inv hrest hEnv₂ with ⟨_, hPG₂, hRT₂⟩
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁, hPG₂.mono (fun _ _ hf => False.elim hf)⟩
      · intro _
        have hQmid : Q σ₁ (casUpdate x expected desired res σ₁) := hQ σ₁ hP₁
        exact hQStab.2.reflTransGen (hQStab.1.reflTransGen hRT₁ hQmid) hRT₂

/-- Semantic soundness of the blocking guarded atomic `await` rule over all Aczel traces. -/
theorem rgValid_await {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var}
    (b : BExpr Var) (f : State Var → State Var)
    (hP : Stable P R)
    (hG : ∀ σ, P σ → b.eval σ = true → G σ (f σ))
    (hQ : ∀ σ, P σ → b.eval σ = true → Q σ (f σ))
    (hQStab : StableRel Q R) :
    RGValid P R G Q (.await b f) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_split_first_prog htr hEnv with
    ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
  · constructor
    · exact hPG.mono (fun _ _ hf => False.elim hf)
    · intro hnone; rw [hoc] at hnone; cases hnone
  · cases hps with
    | await _ _ _ hb =>
      have hP₁ : P σ₁ := hP.reflTransGen hRT₁ hP₀
      rcases rgTrace_none_inv hrest hEnv₂ with ⟨_, hPG₂, hRT₂⟩
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁ hb, hPG₂.mono (fun _ _ hf => False.elim hf)⟩
      · intro _
        have hQmid : Q σ₁ (f σ₁) := hQ σ₁ hP₁ hb
        exact hQStab.2.reflTransGen (hQStab.1.reflTransGen hRT₁ hQmid) hRT₂

/-- Semantic soundness of sequential composition `seq` with relational composition `RelComp Q₁ Q₂`. -/
theorem rgValid_seq {Var : Type} [DecidableEq Var]
    {P M : Pred Var} {R G Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
    (h₁ : RGValid P R G Q₁ c₁)
    (h₂ : RGValid M R G Q₂ c₂)
    (hMid : ∀ σ₀ σ₁, P σ₀ → Q₁ σ₀ σ₁ → M σ₁) :
    RGValid P R G (RelComp Q₁ Q₂) (.seq c₁ c₂) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_seq_split htr with
    ⟨c₁', hoc, htr₁⟩ | ⟨σ₁, tr₁, tr₂, htrEq, htr₁, htr₂⟩
  · have ⟨hPG₁, _⟩ := h₁ σ₀ σ_f (some c₁') tr hP₀ htr₁ hEnv
    exact ⟨hPG₁, fun hnone => by rw [hoc] at hnone; cases hnone⟩
  · rw [htrEq] at hEnv
    rcases envAssumes_append.mp hEnv with ⟨hEnv₁, hEnv₂⟩
    have ⟨hPG₁, hQ₁⟩ := h₁ σ₀ σ₁ none tr₁ hP₀ htr₁ hEnv₁
    have hq₁ : Q₁ σ₀ σ₁ := hQ₁ rfl
    have hM₁ : M σ₁ := hMid σ₀ σ₁ hP₀ hq₁
    have ⟨hPG₂, hQ₂⟩ := h₂ σ₁ σ_f oc_f tr₂ hM₁ htr₂ hEnv₂
    constructor
    · rw [htrEq]
      exact progGuarantees_append.mpr ⟨hPG₁, hPG₂⟩
    · intro hnone
      exact ⟨σ₁, hq₁, hQ₂ hnone⟩

/-- Semantic soundness of the conditional rule `if_`. -/
theorem rgValid_if {Var : Type} [DecidableEq Var]
    {P P_t P_f : Pred Var} {R G Q : Rel Var} {b : BExpr Var} {c₁ c₂ : Cmd Var}
    (hP : Stable P R)
    (hG : ∀ σ, P σ → G σ σ)
    (hPT : ∀ σ, P σ → b.eval σ = true → P_t σ)
    (hPF : ∀ σ, P σ → b.eval σ = false → P_f σ)
    (hT : RGValid P_t R G Q c₁)
    (hF : RGValid P_f R G Q c₂)
    (hQL : StableLeft Q R) :
    RGValid P R G Q (.if_ b c₁ c₂) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_split_first_prog htr hEnv with
    ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
  · constructor
    · exact hPG.mono (fun _ _ hf => False.elim hf)
    · intro hnone; rw [hoc] at hnone; cases hnone
  · have hP₁ : P σ₁ := hP.reflTransGen hRT₁ hP₀
    cases hps with
    | ifTrue _ _ _ _ hb =>
      have ⟨hPG₂, hQ₂⟩ := hT σ₁ σ_f oc_f tr₂ (hPT σ₁ hP₁ hb) hrest hEnv₂
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁, hPG₂⟩
      · intro hnone
        exact hQL.reflTransGen hRT₁ (hQ₂ hnone)
    | ifFalse _ _ _ _ hb =>
      have ⟨hPG₂, hQ₂⟩ := hF σ₁ σ_f oc_f tr₂ (hPF σ₁ hP₁ hb) hrest hEnv₂
      constructor
      · rw [htrEq]
        refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
        exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hP₁, hPG₂⟩
      · intro hnone
        exact hQL.reflTransGen hRT₁ (hQ₂ hnone)

/-- Semantic soundness of the `while_` loop rule proved by strong induction on trace length. -/
theorem rgValid_while {Var : Type} [DecidableEq Var]
    {I P_body P_exit : Pred Var} {R G Q_body Q_iter : Rel Var}
    {b : BExpr Var} {c : Cmd Var}
    (hI : Stable I R)
    (hG : ∀ σ, I σ → G σ σ)
    (hPB : ∀ σ, I σ → b.eval σ = true → P_body σ)
    (hBody : RGValid P_body R G Q_body c)
    (hPres : ∀ σ σ', P_body σ → Q_body σ σ' → I σ')
    (hQRefl : ReflRel Q_iter)
    (hQTrans : TransRel Q_iter)
    (hQR : SubRel R Q_iter)
    (hQBody : SubRel Q_body Q_iter)
    (hPE : Stable P_exit R)
    (hExit : ∀ σ, I σ → b.eval σ = false → P_exit σ) :
    RGValid I R G (fun σ₀ σ_f => Q_iter σ₀ σ_f ∧ P_exit σ_f) (.while_ b c) := by
  intro σ₀ σ_f oc_f tr
  suffices hlen : ∀ n : ℕ, ∀ (σ₀ σ_f : State Var) (oc_f : Option (Cmd Var))
      (tr : List (TraceEvent Var)),
      tr.length ≤ n →
      I σ₀ →
      RGTrace (some (.while_ b c), σ₀) tr (oc_f, σ_f) →
      EnvAssumes R tr →
      ProgGuarantees G tr ∧ (oc_f = none → Q_iter σ₀ σ_f ∧ P_exit σ_f) by
    exact hlen tr.length σ₀ σ_f oc_f tr (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro σ₀ σ_f oc_f tr hlen hI₀ htr _
    cases tr with
    | nil =>
      cases htr
      exact ⟨progGuarantees_nil _, fun hnone => by cases hnone⟩
    | cons _ _ =>
      simp at hlen
  | succ k ih =>
    intro σ₀ σ_f oc_f tr hlen hI₀ htr hEnv
    rcases rgTrace_split_first_prog htr hEnv with
      ⟨hoc, hPG, _⟩ | ⟨σ₁, σ₂, oc₁, tr₁, tr₂, htrEq, hRT₁, hPG₁, hps, hrest, hEnv₂⟩
    · exact ⟨hPG.mono (fun _ _ hf => False.elim hf),
             fun hnone => by rw [hoc] at hnone; cases hnone⟩
    · have hI₁ : I σ₁ := hI.reflTransGen hRT₁ hI₀
      have hQ₀₁ : Q_iter σ₀ σ₁ := reflTransGen_sub hQRefl hQTrans hQR hRT₁
      have htr₂Len : tr₂.length ≤ k := by
        have : tr₁.length + (tr₂.length + 1) ≤ k + 1 := by
          simpa [htrEq, List.length_append] using hlen
        omega
      cases hps with
      | whileFalse _ _ _ hb =>
        rcases rgTrace_none_inv hrest hEnv₂ with ⟨_, hPG₂, hRT₂⟩
        have hQ₁f : Q_iter σ₁ σ_f := reflTransGen_sub hQRefl hQTrans hQR hRT₂
        constructor
        · rw [htrEq]
          refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
          exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hI₁, hPG₂.mono (fun _ _ hf => False.elim hf)⟩
        · intro _
          exact ⟨hQTrans σ₀ σ₁ σ_f hQ₀₁ hQ₁f, hPE.reflTransGen hRT₂ (hExit σ₁ hI₁ hb)⟩
      | whileTrue _ _ _ hb =>
        have hPB₁ : P_body σ₁ := hPB σ₁ hI₁ hb
        rcases rgTrace_seq_split hrest with
          ⟨c', hoc, htrc⟩ | ⟨σm, trc, trw, htr₂Eq, htrc, htrw⟩
        · have ⟨hPGc, _⟩ := hBody σ₁ σ_f (some c') tr₂ hPB₁ htrc hEnv₂
          constructor
          · rw [htrEq]
            refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
            exact progGuarantees_cons_prog.mpr ⟨hG σ₁ hI₁, hPGc⟩
          · intro hnone; rw [hoc] at hnone; cases hnone
        · rw [htr₂Eq] at hEnv₂
          rcases envAssumes_append.mp hEnv₂ with ⟨hEnvc, hEnvw⟩
          have ⟨hPGc, hQc⟩ := hBody σ₁ σm none trc hPB₁ htrc hEnvc
          have hqbody : Q_body σ₁ σm := hQc rfl
          have hIm : I σm := hPres σ₁ σm hPB₁ hqbody
          have hQ₁m : Q_iter σ₁ σm := hQBody σ₁ σm hqbody
          have htrwLen : trw.length ≤ k := by
            have : trc.length + trw.length ≤ k := by
              simpa [htr₂Eq, List.length_append] using htr₂Len
            omega
          have ⟨hPGw, hQw⟩ := ih σm σ_f oc_f trw htrwLen hIm htrw hEnvw
          constructor
          · rw [htrEq, htr₂Eq]
            refine progGuarantees_append.mpr ⟨hPG₁.mono (fun _ _ hf => False.elim hf), ?_⟩
            exact progGuarantees_cons_prog.mpr
              ⟨hG σ₁ hI₁, progGuarantees_append.mpr ⟨hPGc, hPGw⟩⟩
          · intro hnone
            rcases hQw hnone with ⟨hQmf, hPEf⟩
            exact ⟨hQTrans σ₀ σ₁ σ_f hQ₀₁ (hQTrans σ₁ σm σ_f hQ₁m hQmf), hPEf⟩

/-- **Core Inductive Coupling Lemma for Compositional `Par` (`rgValid_par_prefix_guarantees`):**
By snoc induction (`List.reverseRecOn`) along any coupled pair of traces `(tr₁, tr₂)` projected
from `tr` under `EnvAssumes (R₁ ∩ R₂) tr`, mutual compatibility `G₁ ⊆ R₂` and `G₂ ⊆ R₁`
inductively discharges BOTH components' relies and guarantees simultaneously without circularity. -/
theorem rgValid_par_prefix_guarantees {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
    (h₁ : RGValid P R₁ G₁ Q₁ c₁)
    (h₂ : RGValid P R₂ G₂ Q₂ c₂)
    (hCompat₁ : SubRel G₁ R₂)
    (hCompat₂ : SubRel G₂ R₁)
    {σ₀ : State Var} (hP₀ : P σ₀)
    (tr : List (TraceEvent Var)) :
    ∀ {tr₁ tr₂ : List (TraceEvent Var)} {cfg₁ cfg₂ : Config Var},
      ParCoupled tr tr₁ tr₂ →
      RGTrace (some c₁, σ₀) tr₁ cfg₁ →
      RGTrace (some c₂, σ₀) tr₂ cfg₂ →
      EnvAssumes (RelInter R₁ R₂) tr →
      ProgGuarantees G₁ tr₁ ∧ ProgGuarantees G₂ tr₂ ∧
      EnvAssumes R₁ tr₁ ∧ EnvAssumes R₂ tr₂ := by
  suffices hlen : ∀ n : ℕ, ∀ (tr tr₁ tr₂ : List (TraceEvent Var)) (cfg₁ cfg₂ : Config Var),
      tr.length = n →
      ParCoupled tr tr₁ tr₂ →
      RGTrace (some c₁, σ₀) tr₁ cfg₁ →
      RGTrace (some c₂, σ₀) tr₂ cfg₂ →
      EnvAssumes (RelInter R₁ R₂) tr →
      ProgGuarantees G₁ tr₁ ∧ ProgGuarantees G₂ tr₂ ∧
      EnvAssumes R₁ tr₁ ∧ EnvAssumes R₂ tr₂ by
    intro tr₁ tr₂ cfg₁ cfg₂ hcoup htr₁ htr₂ hEnv
    exact hlen tr.length tr tr₁ tr₂ cfg₁ cfg₂ rfl hcoup htr₁ htr₂ hEnv
  intro n
  induction n with
  | zero =>
    intro tr tr₁ tr₂ cfg₁ cfg₂ hlen hcoup _ _ _
    cases tr with
    | nil =>
      cases hcoup
      exact ⟨progGuarantees_nil _, progGuarantees_nil _, envAssumes_nil _, envAssumes_nil _⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro tr tr₁ tr₂ cfg₁ cfg₂ hlen hcoup htr₁ htr₂ hEnv
    have hne : tr ≠ [] := by intro h; subst h; simp at hlen
    have hsplit : ∃ p ev, p ++ [ev] = tr := ⟨tr.dropLast, tr.getLast hne, List.dropLast_append_getLast hne⟩
    rcases hsplit with ⟨p, ev, rfl⟩
    have hplen : p.length = k := by simpa [List.length_append] using hlen
    rcases ParCoupled.concat_inv hcoup with ⟨p₁, p₂, ev₁, ev₂, rfl, rfl, hcoupP, hlast⟩
    rcases rgTrace_split_append htr₁ with ⟨cfg₁m, htr₁p, _⟩
    rcases rgTrace_split_append htr₂ with ⟨cfg₂m, htr₂p, _⟩
    rcases envAssumes_append.mp hEnv with ⟨hEnvP, hEnvEv⟩
    rcases ih p p₁ p₂ cfg₁m cfg₂m hplen hcoupP htr₁p htr₂p hEnvP with
      ⟨hPG₁p, hPG₂p, hEnv₁p, hEnv₂p⟩
    rcases hlast with
      ⟨σ, σ', rfl, rfl, rfl⟩ | ⟨σ, σ', rfl, rfl, rfl⟩ | ⟨σ, σ', rfl, rfl, rfl⟩
    · -- Composite environment step: both components see an env step in `R₁ ∩ R₂`.
      have hR : RelInter R₁ R₂ σ σ' := hEnvEv σ σ' List.mem_cons_self
      exact ⟨progGuarantees_append.mpr ⟨hPG₁p, progGuarantees_cons_env.mpr (progGuarantees_nil _)⟩,
             progGuarantees_append.mpr ⟨hPG₂p, progGuarantees_cons_env.mpr (progGuarantees_nil _)⟩,
             envAssumes_append.mpr ⟨hEnv₁p, envAssumes_cons_env.mpr ⟨hR.1, envAssumes_nil _⟩⟩,
             envAssumes_append.mpr ⟨hEnv₂p, envAssumes_cons_env.mpr ⟨hR.2, envAssumes_nil _⟩⟩⟩
    · -- Left program step: component 1's env steps are already satisfied (`p₁`), so `h₁` yields `G₁`.
      have hEnv₁ : EnvAssumes R₁ (p₁ ++ [(StepKind.prog, σ, σ')]) :=
        envAssumes_append.mpr ⟨hEnv₁p, envAssumes_cons_prog.mpr (envAssumes_nil _)⟩
      rcases cfg₁ with ⟨oc₁, σ₁⟩
      have hPG₁ : ProgGuarantees G₁ (p₁ ++ [(StepKind.prog, σ, σ')]) :=
        (h₁ σ₀ σ₁ oc₁ (p₁ ++ [(StepKind.prog, σ, σ')]) hP₀ htr₁ hEnv₁).1
      have hG₁ev : G₁ σ σ' :=
        (progGuarantees_append.mp hPG₁).2 σ σ' List.mem_cons_self
      have hR₂ev : R₂ σ σ' := hCompat₁ σ σ' hG₁ev
      exact ⟨hPG₁,
             progGuarantees_append.mpr ⟨hPG₂p, progGuarantees_cons_env.mpr (progGuarantees_nil _)⟩,
             hEnv₁,
             envAssumes_append.mpr ⟨hEnv₂p, envAssumes_cons_env.mpr ⟨hR₂ev, envAssumes_nil _⟩⟩⟩
    · -- Right program step: symmetric discharge via `h₂` and `hCompat₂`.
      have hEnv₂ : EnvAssumes R₂ (p₂ ++ [(StepKind.prog, σ, σ')]) :=
        envAssumes_append.mpr ⟨hEnv₂p, envAssumes_cons_prog.mpr (envAssumes_nil _)⟩
      rcases cfg₂ with ⟨oc₂, σ₂⟩
      have hPG₂ : ProgGuarantees G₂ (p₂ ++ [(StepKind.prog, σ, σ')]) :=
        (h₂ σ₀ σ₂ oc₂ (p₂ ++ [(StepKind.prog, σ, σ')]) hP₀ htr₂ hEnv₂).1
      have hG₂ev : G₂ σ σ' :=
        (progGuarantees_append.mp hPG₂).2 σ σ' List.mem_cons_self
      have hR₁ev : R₁ σ σ' := hCompat₂ σ σ' hG₂ev
      exact ⟨progGuarantees_append.mpr ⟨hPG₁p, progGuarantees_cons_env.mpr (progGuarantees_nil _)⟩,
             hPG₂,
             envAssumes_append.mpr ⟨hEnv₁p, envAssumes_cons_env.mpr ⟨hR₁ev, envAssumes_nil _⟩⟩,
             hEnv₂⟩

/-- Combining component `ProgGuarantees G₁ tr₁` and `ProgGuarantees G₂ tr₂` across `ParCoupled`
yields `ProgGuarantees (G₁ ∪ G₂) tr`. -/
theorem parCoupled_progGuarantees_union {Var : Type}
    {G₁ G₂ : Rel Var} {tr tr₁ tr₂ : List (TraceEvent Var)}
    (hcoup : ParCoupled tr tr₁ tr₂)
    (h₁ : ProgGuarantees G₁ tr₁) (h₂ : ProgGuarantees G₂ tr₂) :
    ProgGuarantees (RelUnion G₁ G₂) tr := by
  induction hcoup with
  | nil => exact progGuarantees_nil _
  | env _ ih =>
    exact progGuarantees_cons_env.mpr
      (ih (progGuarantees_cons_env.mp h₁) (progGuarantees_cons_env.mp h₂))
  | left _ ih =>
    rcases progGuarantees_cons_prog.mp h₁ with ⟨hG₁, h₁'⟩
    exact progGuarantees_cons_prog.mpr ⟨Or.inl hG₁, ih h₁' (progGuarantees_cons_env.mp h₂)⟩
  | right _ ih =>
    rcases progGuarantees_cons_prog.mp h₂ with ⟨hG₂, h₂'⟩
    exact progGuarantees_cons_prog.mpr ⟨Or.inr hG₂, ih (progGuarantees_cons_env.mp h₁) h₂'⟩

/-- Semantic soundness of Jones's **Compositional Parallel Rule (`Par`)**. -/
theorem rgValid_par {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
    (h₁ : RGValid P R₁ G₁ Q₁ c₁)
    (h₂ : RGValid P R₂ G₂ Q₂ c₂)
    (hCompat₁ : SubRel G₁ R₂)
    (hCompat₂ : SubRel G₂ R₁) :
    RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  rcases rgTrace_par_project htr with ⟨oc₁', oc₂', tr₁, tr₂, hocf, htr₁, htr₂, hcoup⟩
  rcases rgValid_par_prefix_guarantees h₁ h₂ hCompat₁ hCompat₂ hP₀ tr hcoup htr₁ htr₂ hEnv with
    ⟨hPG₁, hPG₂, hEnv₁, hEnv₂⟩
  constructor
  · exact parCoupled_progGuarantees_union hcoup hPG₁ hPG₂
  · intro hnone
    rw [hocf] at hnone
    rcases (parCtrl_eq_none_iff oc₁' oc₂').mp hnone with ⟨rfl, rfl⟩
    exact ⟨(h₁ σ₀ σ_f none tr₁ hP₀ htr₁ hEnv₁).2 rfl,
           (h₂ σ₀ σ_f none tr₂ hP₀ htr₂ hEnv₂).2 rfl⟩

/-- Semantic soundness of the Rule of Consequence (`conseq`). -/
theorem rgValid_conseq {Var : Type} [DecidableEq Var]
    {P P' : Pred Var} {R R' G G' Q Q' : Rel Var} {c : Cmd Var}
    (h : RGValid P' R' G' Q' c)
    (hP : SubPred P P')
    (hR : SubRel R R')
    (hG : SubRel G' G)
    (hQ : ∀ σ₀ σ_f, P σ₀ → Q' σ₀ σ_f → Q σ₀ σ_f) :
    RGValid P R G Q c := by
  intro σ₀ σ_f oc_f tr hP₀ htr hEnv
  have ⟨hPG, hPost⟩ := h σ₀ σ_f oc_f tr (hP σ₀ hP₀) htr (hEnv.mono hR)
  exact ⟨hPG.mono hG, fun hnone => hQ σ₀ σ_f hP₀ (hPost hnone)⟩

/-- **Flagship Theorem 1a — Unconditional Soundness of Compositional Rely-Guarantee (`rgProof_sound`):**
Every quintuple derivable in `RGProof` is semantically valid (`RGValid`) over all interleaved
Aczel program/environment traces. -/
theorem rgProof_sound {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
    (h : RGProof P R G Q c) :
    RGValid P R G Q c := by
  induction h with
  | skip hP hG hQ hQR =>
    exact rgValid_skip hP hG hQ hQR
  | assign x e hP hG hQ hQStab =>
    exact rgValid_assign x e hP hG hQ hQStab
  | cas x exp des res hP hG hQ hQStab =>
    exact rgValid_cas x exp des res hP hG hQ hQStab
  | await b f hP hG hQ hQStab =>
    exact rgValid_await b f hP hG hQ hQStab
  | seq _ _ hMid ih₁ ih₂ =>
    exact rgValid_seq ih₁ ih₂ hMid
  | if_ hP hG hPT hPF _ _ hQL ihT ihF =>
    exact rgValid_if hP hG hPT hPF ihT ihF hQL
  | while_ hI hG hPB _ hPres hQRefl hQTrans hQR hQBody hPE hExit ihBody =>
    exact rgValid_while hI hG hPB ihBody hPres hQRefl hQTrans hQR hQBody hPE hExit
  | par _ _ hCompat₁ hCompat₂ ih₁ ih₂ =>
    exact rgValid_par ih₁ ih₂ hCompat₁ hCompat₂
  | conseq _ hP hR hG hQ ih =>
    exact rgValid_conseq ih hP hR hG hQ

/-- **Flagship Theorem 1b — Closed-System Execution Soundness (`rgProof_closed_sound`):**
Every terminating closed-system (zero-interference) execution of a verified command satisfies
its relational postcondition `Q σ₀ σ_f` (independent of `R`, including `R = Eq`). -/
theorem rgProof_closed_sound {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
    (h : RGProof P R G Q c)
    {σ₀ σ_f : State Var} (hP₀ : P σ₀)
    (hClosed : ClosedTrace (some c, σ₀) (none, σ_f)) :
    Q σ₀ σ_f := by
  rcases closedTrace_to_rgTrace hClosed with ⟨tr, htr, hEnvFalse⟩
  exact (rgProof_sound h σ₀ σ_f none tr hP₀ htr (hEnvFalse.mono (fun _ _ hf => False.elim hf))).2 rfl

/-- **Flagship Theorem 1 (Bundled Summary — `jones83_soundness_theorem`):**
Unites full Aczel trace soundness, compositional parallel soundness, and closed-system
termination correctness. -/
theorem jones83_soundness_theorem {Var : Type} [DecidableEq Var] :
    (∀ P R G Q (c : Cmd Var), RGProof P R G Q c → RGValid P R G Q c) ∧
    (∀ P R G Q (c : Cmd Var), RGProof P R G Q c →
      ∀ σ₀ σ_f, P σ₀ → ClosedTrace (some c, σ₀) (none, σ_f) → Q σ₀ σ_f) ∧
    (∀ P R₁ R₂ G₁ G₂ Q₁ Q₂ (c₁ c₂ : Cmd Var),
      RGProof P R₁ G₁ Q₁ c₁ → RGProof P R₂ G₂ Q₂ c₂ →
      SubRel G₁ R₂ → SubRel G₂ R₁ →
      RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)) :=
  ⟨fun _ _ _ _ _ h => rgProof_sound h,
   fun _ _ _ _ _ h _ _ hP hc => rgProof_closed_sound h hP hc,
   fun _ _ _ _ _ _ _ _ _ h₁ h₂ hc₁ hc₂ => rgProof_sound (.par h₁ h₂ hc₁ hc₂)⟩

/-! ### Section 2: Flagship Theorem 2 — Verified Compositional Case Studies -/

/-! #### Case Study 2a: Monotonic Concurrent Counter & Exact Auxiliary-Variable Counter -/

/-- Single shared counter variable for the monotonic parallel increment case study. -/
abbrev CounterVar := Unit

/-- Atomic counter increment `x := x + 1`. -/
def incCmd : Cmd CounterVar :=
  .assign () (.add (.var ()) (.const 1))

/-- Monotonicity rely/guarantee relation `σ x ≤ σ' x`. -/
def monoRel : Rel CounterVar :=
  fun σ σ' => σ () ≤ σ' ()

/-- Single-thread compositional Rely-Guarantee derivation for `x := x + 1` under
`R = G = (x ≤ x')`, proving `σ₀ x + 1 ≤ σ_f x` without knowing anything about peer code. -/
theorem incCmd_rgProof :
    RGProof (fun _ => True) monoRel monoRel (fun σ₀ σ_f => σ₀ () + 1 ≤ σ_f ()) incCmd := by
  refine .assign () (.add (.var ()) (.const 1))
    (fun _ _ _ _ => trivial) ?_ ?_ ⟨?_, ?_⟩
  · intro σ _
    simp [monoRel, AExpr.eval]
  · intro σ _
    simp [AExpr.eval]
  · intro σ₀ σ₁ σ₂ hR hQ
    dsimp [monoRel] at hR
    omega
  · intro σ₀ σ₁ σ₂ hQ hR
    dsimp [monoRel] at hR
    omega

/-- Two-thread parallel increment `x := x + 1 ‖ x := x + 1` verified compositionally via
`rgProof_par_symmetric` without inspecting the peer thread's internal syntax. -/
theorem parInc2_rgProof :
    RGProof (fun _ => True) monoRel monoRel
      (fun σ₀ σ_f => σ₀ () + 1 ≤ σ_f ()) (.par incCmd incCmd) :=
  rgProof_weaken_post
    (rgProof_par_symmetric incCmd_rgProof incCmd_rgProof (fun _ _ h => h))
    (fun _ _ _ h => h.1)

/-- Arbitrary `(n + 1)`-thread parallel increment verified compositionally in `O(1)` proof
effort using `rgProof_parN_pos`. -/
theorem parIncN_rgProof (n : ℕ) :
    RGProof (fun _ => True) monoRel monoRel
      (fun σ₀ σ_f => σ₀ () + 1 ≤ σ_f ()) (parN (n + 1) incCmd) :=
  rgProof_parN_pos (fun _ _ h => h) incCmd_rgProof n

/-- Variable set for the exact two-thread auxiliary-variable parallel counter (`x`, `d1`, `d2`). -/
inductive AuxCounterVar : Type where
  | x : AuxCounterVar
  | d1 : AuxCounterVar
  | d2 : AuxCounterVar
  deriving DecidableEq, Repr

/-- Thread 1 of the exact parallel counter: atomically increments `x` and sets `d1 := 1`. -/
def auxInc1 : Cmd AuxCounterVar :=
  .await (.const true) (fun σ => updateState (updateState σ .x (σ .x + 1)) .d1 1)

/-- Thread 2 of the exact parallel counter: atomically increments `x` and sets `d2 := 1`. -/
def auxInc2 : Cmd AuxCounterVar :=
  .await (.const true) (fun σ => updateState (updateState σ .x (σ .x + 1)) .d2 1)

/-- Rely for Thread 1 (and Guarantee for Thread 2): `d1` is untouched and `x - d2` is invariant
(expressed subtraction-free over `ℕ` as `σ' x + σ d2 = σ x + σ' d2`). -/
def auxRely1 : Rel AuxCounterVar :=
  fun σ σ' => σ' .d1 = σ .d1 ∧ σ' .x + σ .d2 = σ .x + σ' .d2

/-- Guarantee for Thread 1 (and Rely for Thread 2): `d2` is untouched and `x - d1` is invariant. -/
def auxGuar1 : Rel AuxCounterVar :=
  fun σ σ' => σ' .d2 = σ .d2 ∧ σ' .x + σ .d1 = σ .x + σ' .d1

/-- Relational conservation invariant `x_f + d1_0 + d2_0 = x_0 + d1_f + d2_f` paired with `d1_f = 1`. -/
def auxPost1 : Rel AuxCounterVar :=
  fun σ₀ σ_f => σ_f .d1 = 1 ∧ σ_f .x + σ₀ .d1 + σ₀ .d2 = σ₀ .x + σ_f .d1 + σ_f .d2

/-- Symmetric relational postcondition for Thread 2. -/
def auxPost2 : Rel AuxCounterVar :=
  fun σ₀ σ_f => σ_f .d2 = 1 ∧ σ_f .x + σ₀ .d1 + σ₀ .d2 = σ₀ .x + σ_f .d1 + σ_f .d2

/-- Compositional Rely-Guarantee derivation for Thread 1 of the exact parallel counter. -/
theorem auxInc1_rgProof :
    RGProof (fun σ => σ .d1 = 0) auxRely1 auxGuar1 auxPost1 auxInc1 := by
  refine .await (.const true) _ ?_ ?_ ?_ ⟨?_, ?_⟩
  · intro σ σ' hP hR
    rw [hR.1]; exact hP
  · intro σ hP _
    simp [auxGuar1, updateState, hP]
  · intro σ hP _
    simp [auxPost1, updateState, hP]
  · intro σ₀ σ₁ σ₂ hR hQ
    rcases hR with ⟨hd1, hcons⟩
    rcases hQ with ⟨hd1f, hq⟩
    exact ⟨hd1f, by omega⟩
  · intro σ₀ σ₁ σ₂ hQ hR
    rcases hQ with ⟨hd1, hq⟩
    rcases hR with ⟨hd1', hcons⟩
    exact ⟨by rw [hd1', hd1], by omega⟩

/-- Compositional Rely-Guarantee derivation for Thread 2 of the exact parallel counter. -/
theorem auxInc2_rgProof :
    RGProof (fun σ => σ .d2 = 0) auxGuar1 auxRely1 auxPost2 auxInc2 := by
  refine .await (.const true) _ ?_ ?_ ?_ ⟨?_, ?_⟩
  · intro σ σ' hP hR
    rw [hR.1]; exact hP
  · intro σ hP _
    simp [auxRely1, updateState, hP]
  · intro σ hP _
    simp [auxPost2, updateState, hP]
    omega
  · intro σ₀ σ₁ σ₂ hR hQ
    rcases hR with ⟨hd2, hcons⟩
    rcases hQ with ⟨hd2f, hq⟩
    exact ⟨hd2f, by omega⟩
  · intro σ₀ σ₁ σ₂ hQ hR
    rcases hQ with ⟨hd2, hq⟩
    rcases hR with ⟨hd2', hcons⟩
    exact ⟨by rw [hd2', hd2], by omega⟩

/-- **Exact Parallel Counter Composition (`auxCounter_rgProof`):**
Composing `auxInc1` and `auxInc2` via `RGProof.par` proves the exact postcondition
`σ_f x = σ₀ x + 2` from initial state `d1 = 0 ∧ d2 = 0`. -/
theorem auxCounter_rgProof :
    RGProof (fun σ => σ .d1 = 0 ∧ σ .d2 = 0)
      (RelInter auxRely1 auxGuar1) (RelUnion auxGuar1 auxRely1)
      (fun σ₀ σ_f => σ_f .x = σ₀ .x + 2 ∧ σ_f .d1 = 1 ∧ σ_f .d2 = 1)
      (.par auxInc1 auxInc2) := by
  have h1 := rgProof_strengthen_pre (P := fun σ => σ .d1 = 0 ∧ σ .d2 = 0)
    auxInc1_rgProof (fun _ h => h.1)
  have h2 := rgProof_strengthen_pre (P := fun σ => σ .d1 = 0 ∧ σ .d2 = 0)
    auxInc2_rgProof (fun _ h => h.2)
  refine rgProof_weaken_post (.par h1 h2 (fun _ _ h => h) (fun _ _ h => h)) ?_
  intro σ₀ σ_f ⟨hd1, hd2⟩ ⟨⟨hd1f, hq1⟩, ⟨hd2f, _⟩⟩
  exact ⟨by omega, hd1f, hd2f⟩

/-- Closed-system exactness of `par auxInc1 auxInc2`: every terminating interleaving yields
`σ_f x = σ₀ x + 2`. -/
theorem auxCounter_exact {σ₀ σ_f : State AuxCounterVar}
    (hInit : σ₀ .d1 = 0 ∧ σ₀ .d2 = 0)
    (hClosed : ClosedTrace (some (.par auxInc1 auxInc2), σ₀) (none, σ_f)) :
    σ_f .x = σ₀ .x + 2 :=
  (rgProof_closed_sound auxCounter_rgProof hInit hClosed).1

/-! #### Case Study 2b: Jones's (1983) Classic Parallel `FINDP` -/

/-- Shared and local variables for Jones's (1983) parallel `FINDP` algorithm:
`top` is the shared upper bound, `iEven` is the even-thread index, `iOdd` is the odd-thread index. -/
inductive FindPVar : Type where
  | top : FindPVar
  | iEven : FindPVar
  | iOdd : FindPVar
  deriving DecidableEq, Repr

/-- Even-index search thread of Jones's parallel `FINDP`:
`while iEven < top do (if pred(iEven) then top := min(top, iEven) else iEven := iEven + 2)`. -/
def findpEven (pred : ℕ → Bool) : Cmd FindPVar :=
  .while_ (.lt (.var .iEven) (.var .top))
    (.if_ (.pred pred (.var .iEven))
      (.assign .top (.min (.var .top) (.var .iEven)))
      (.assign .iEven (.add (.var .iEven) (.const 2))))

/-- Odd-index search thread of Jones's parallel `FINDP`:
`while iOdd < top do (if pred(iOdd) then top := min(top, iOdd) else iOdd := iOdd + 2)`. -/
def findpOdd (pred : ℕ → Bool) : Cmd FindPVar :=
  .while_ (.lt (.var .iOdd) (.var .top))
    (.if_ (.pred pred (.var .iOdd))
      (.assign .top (.min (.var .top) (.var .iOdd)))
      (.assign .iOdd (.add (.var .iOdd) (.const 2))))

/-- Full parallel `FINDP` program (`findpEven pred ‖ findpOdd pred`). -/
def findpProg (pred : ℕ → Bool) : Cmd FindPVar :=
  .par (findpEven pred) (findpOdd pred)

/-- Rely for the even thread (and Guarantee for the odd thread):
`iEven` is unchanged, `top` only decreases, and any `top < N` satisfies `pred top = true`. -/
def findpRelyEven (N : ℕ) (pred : ℕ → Bool) : Rel FindPVar :=
  fun σ σ' =>
    σ' .iEven = σ .iEven ∧ σ' .top ≤ σ .top ∧ (σ' .top < N → pred (σ' .top) = true)

/-- Guarantee for the even thread (and Rely for the odd thread):
`iOdd` is unchanged, `top` only decreases, and any `top < N` satisfies `pred top = true`. -/
def findpGuarEven (N : ℕ) (pred : ℕ → Bool) : Rel FindPVar :=
  fun σ σ' =>
    σ' .iOdd = σ .iOdd ∧ σ' .top ≤ σ .top ∧ (σ' .top < N → pred (σ' .top) = true)

/-- Loop invariant for the even thread of `FINDP`. -/
def findpInvEven (N : ℕ) (pred : ℕ → Bool) : Pred FindPVar :=
  fun σ =>
    σ .iEven % 2 = 0 ∧
    (∀ k < σ .iEven, k % 2 = 0 → pred k = false) ∧
    σ .top ≤ N ∧
    (σ .top < N → pred (σ .top) = true)

/-- Loop invariant for the odd thread of `FINDP`. -/
def findpInvOdd (N : ℕ) (pred : ℕ → Bool) : Pred FindPVar :=
  fun σ =>
    σ .iOdd % 2 = 1 ∧
    (∀ k < σ .iOdd, k % 2 = 1 → pred k = false) ∧
    σ .top ≤ N ∧
    (σ .top < N → pred (σ .top) = true)

/-- Monotonicity relation `σ' top ≤ σ top` used as `Q_iter` in `FINDP`. -/
def findpTopDec : Rel FindPVar :=
  fun σ σ' => σ' .top ≤ σ .top

/-- Compositional Rely-Guarantee derivation for the even thread `findpEven pred`. -/
theorem findpEven_rgProof (N : ℕ) (pred : ℕ → Bool) :
    RGProof (findpInvEven N pred) (findpRelyEven N pred) (findpGuarEven N pred)
      (fun _ σ_f =>
        σ_f .top ≤ N ∧
        (σ_f .top < N → pred (σ_f .top) = true) ∧
        (∀ k < σ_f .top, k % 2 = 0 → pred k = false))
      (findpEven pred) := by
  let I := findpInvEven N pred
  let R := findpRelyEven N pred
  let G := findpGuarEven N pred
  have hIStab : Stable I R := by
    intro σ σ' ⟨hpar, hall, hle, hpred⟩ ⟨hi, htop, hpred'⟩
    refine ⟨by rw [hi]; exact hpar, ?_, Nat.le_trans htop hle, hpred'⟩
    intro k hk; rw [hi] at hk; exact hall k hk
  have hGRefl : ∀ σ, I σ → G σ σ := fun σ ⟨_, _, _, hpred⟩ => ⟨rfl, Nat.le_refl _, hpred⟩
  have hQBody : RGProof I R G (fun σ₀ σ_f => findpTopDec σ₀ σ_f ∧ I σ_f)
      (.if_ (.pred pred (.var .iEven))
        (.assign .top (.min (.var .top) (.var .iEven)))
        (.assign .iEven (.add (.var .iEven) (.const 2)))) := by
    refine .if_ hIStab hGRefl
      (P_t := fun σ => I σ ∧ pred (σ .iEven) = true)
      (P_f := fun σ => I σ ∧ pred (σ .iEven) = false)
      (fun σ hI hb => ⟨hI, by simpa [BExpr.eval, AExpr.eval] using hb⟩)
      (fun σ hI hb => ⟨hI, by simpa [BExpr.eval, AExpr.eval] using hb⟩)
      ?_ ?_ ?_
    · -- True branch: `top := min(top, iEven)`.
      refine rgProof_assign_inv (P := fun σ => I σ ∧ pred (σ .iEven) = true) (I := I)
        (M := findpTopDec) .top (.min (.var .top) (.var .iEven))
        (hIStab.and (fun σ σ' hp hR => by rw [hR.1]; exact hp))
        hIStab (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) (fun _ _ hR => hR.2.1) ?_ ?_ ?_
      · intro σ ⟨⟨_, _, _, hpred⟩, hpi⟩
        refine ⟨rfl, ?_, ?_⟩
        · simp only [updateState_self, AExpr.eval]
          exact Nat.min_le_left _ _
        · intro hlt
          simp only [updateState_self, AExpr.eval, Nat.min_def] at hlt ⊢
          split
          · rename_i hle'
            simp only [hle', ↓reduceIte] at hlt
            exact hpred hlt
          · exact hpi
      · intro σ _
        simp only [findpTopDec, updateState_self, AExpr.eval]
        exact Nat.min_le_left _ _
      · intro σ ⟨⟨hpar, hall, hle, hpred⟩, hpi⟩
        refine ⟨by simpa using hpar, ?_, ?_, ?_⟩
        · intro k hk hkeven
          exact hall k (by simpa using hk) hkeven
        · simp only [updateState_self, AExpr.eval]
          exact Nat.le_trans (Nat.min_le_left _ _) hle
        · intro hlt
          simp only [updateState_self, AExpr.eval, Nat.min_def] at hlt ⊢
          split
          · rename_i hle'
            simp only [hle', ↓reduceIte] at hlt
            exact hpred hlt
          · exact hpi
    · -- False branch: `iEven := iEven + 2`.
      refine rgProof_assign_inv (P := fun σ => I σ ∧ pred (σ .iEven) = false) (I := I)
        (M := findpTopDec) .iEven (.add (.var .iEven) (.const 2))
        (hIStab.and (fun σ σ' hp hR => by rw [hR.1]; exact hp))
        hIStab (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) (fun _ _ hR => hR.2.1) ?_ ?_ ?_
      · intro σ ⟨⟨_, _, _, hpred⟩, _⟩
        exact ⟨rfl, Nat.le_refl _, hpred⟩
      · intro σ _
        simp [findpTopDec]
      · intro σ ⟨⟨hpar, hall, hle, hpred⟩, hpi⟩
        refine ⟨?_, ?_, by simpa using hle, ?_⟩
        · simp [AExpr.eval]; omega
        · intro k hk hkeven
          simp only [updateState_self, AExpr.eval] at hk
          by_cases hlt : k < σ .iEven
          · exact hall k hlt hkeven
          · have heq : k = σ .iEven := by omega
            subst heq; exact hpi
        · intro hlt
          simpa using hpred (by simpa using hlt)
    · intro σ₀ σ₁ σ₂ hR ⟨hdec, hI₂⟩
      exact ⟨Nat.le_trans hdec hR.2.1, hI₂⟩
  have hWhile : RGProof I R G
      (fun σ₀ σ_f => findpTopDec σ₀ σ_f ∧ (I σ_f ∧ σ_f .top ≤ σ_f .iEven))
      (findpEven pred) :=
    .while_ hIStab hGRefl (fun _ hI _ => hI) hQBody (fun _ _ _ h => h.2)
      (fun _ => Nat.le_refl _) (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁)
      (fun _ _ hR => hR.2.1) (fun _ _ h => h.1)
      (hIStab.and (fun σ σ' hle hR => by rw [hR.1]; exact Nat.le_trans hR.2.1 hle))
      (fun σ hI hb => ⟨hI, by
        simp only [BExpr.eval, AExpr.eval] at hb
        exact Nat.le_of_not_lt (of_decide_eq_false hb)⟩)
  refine rgProof_weaken_post hWhile ?_
  intro _ σ_f _ ⟨_, ⟨_, hall, hle, hpred⟩, htopLe⟩
  exact ⟨hle, hpred, fun k hk hpar => hall k (Nat.lt_of_lt_of_le hk htopLe) hpar⟩

/-- Compositional Rely-Guarantee derivation for the odd thread `findpOdd pred`. -/
theorem findpOdd_rgProof (N : ℕ) (pred : ℕ → Bool) :
    RGProof (findpInvOdd N pred) (findpGuarEven N pred) (findpRelyEven N pred)
      (fun _ σ_f =>
        σ_f .top ≤ N ∧
        (σ_f .top < N → pred (σ_f .top) = true) ∧
        (∀ k < σ_f .top, k % 2 = 1 → pred k = false))
      (findpOdd pred) := by
  let I := findpInvOdd N pred
  let R := findpGuarEven N pred
  let G := findpRelyEven N pred
  have hIStab : Stable I R := by
    intro σ σ' ⟨hpar, hall, hle, hpred⟩ ⟨hi, htop, hpred'⟩
    refine ⟨by rw [hi]; exact hpar, ?_, Nat.le_trans htop hle, hpred'⟩
    intro k hk; rw [hi] at hk; exact hall k hk
  have hGRefl : ∀ σ, I σ → G σ σ := fun σ ⟨_, _, _, hpred⟩ => ⟨rfl, Nat.le_refl _, hpred⟩
  have hQBody : RGProof I R G (fun σ₀ σ_f => findpTopDec σ₀ σ_f ∧ I σ_f)
      (.if_ (.pred pred (.var .iOdd))
        (.assign .top (.min (.var .top) (.var .iOdd)))
        (.assign .iOdd (.add (.var .iOdd) (.const 2)))) := by
    refine .if_ hIStab hGRefl
      (P_t := fun σ => I σ ∧ pred (σ .iOdd) = true)
      (P_f := fun σ => I σ ∧ pred (σ .iOdd) = false)
      (fun σ hI hb => ⟨hI, by simpa [BExpr.eval, AExpr.eval] using hb⟩)
      (fun σ hI hb => ⟨hI, by simpa [BExpr.eval, AExpr.eval] using hb⟩)
      ?_ ?_ ?_
    · refine rgProof_assign_inv (P := fun σ => I σ ∧ pred (σ .iOdd) = true) (I := I)
        (M := findpTopDec) .top (.min (.var .top) (.var .iOdd))
        (hIStab.and (fun σ σ' hp hR => by rw [hR.1]; exact hp))
        hIStab (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) (fun _ _ hR => hR.2.1) ?_ ?_ ?_
      · intro σ ⟨⟨_, _, _, hpred⟩, hpi⟩
        refine ⟨rfl, ?_, ?_⟩
        · simp only [updateState_self, AExpr.eval]
          exact Nat.min_le_left _ _
        · intro hlt
          simp only [updateState_self, AExpr.eval, Nat.min_def] at hlt ⊢
          split
          · rename_i hle'
            simp only [hle', ↓reduceIte] at hlt
            exact hpred hlt
          · exact hpi
      · intro σ _
        simp only [findpTopDec, updateState_self, AExpr.eval]
        exact Nat.min_le_left _ _
      · intro σ ⟨⟨hpar, hall, hle, hpred⟩, hpi⟩
        refine ⟨by simpa using hpar, ?_, ?_, ?_⟩
        · intro k hk hkodd
          exact hall k (by simpa using hk) hkodd
        · simp only [updateState_self, AExpr.eval]
          exact Nat.le_trans (Nat.min_le_left _ _) hle
        · intro hlt
          simp only [updateState_self, AExpr.eval, Nat.min_def] at hlt ⊢
          split
          · rename_i hle'
            simp only [hle', ↓reduceIte] at hlt
            exact hpred hlt
          · exact hpi
    · refine rgProof_assign_inv (P := fun σ => I σ ∧ pred (σ .iOdd) = false) (I := I)
        (M := findpTopDec) .iOdd (.add (.var .iOdd) (.const 2))
        (hIStab.and (fun σ σ' hp hR => by rw [hR.1]; exact hp))
        hIStab (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) (fun _ _ hR => hR.2.1) ?_ ?_ ?_
      · intro σ ⟨⟨_, _, _, hpred⟩, _⟩
        exact ⟨rfl, Nat.le_refl _, hpred⟩
      · intro σ _
        simp [findpTopDec]
      · intro σ ⟨⟨hpar, hall, hle, hpred⟩, hpi⟩
        refine ⟨?_, ?_, by simpa using hle, ?_⟩
        · simp [AExpr.eval]; omega
        · intro k hk hkodd
          simp only [updateState_self, AExpr.eval] at hk
          by_cases hlt : k < σ .iOdd
          · exact hall k hlt hkodd
          · have heq : k = σ .iOdd := by omega
            subst heq; exact hpi
        · intro hlt
          simpa using hpred (by simpa using hlt)
    · intro σ₀ σ₁ σ₂ hR ⟨hdec, hI₂⟩
      exact ⟨Nat.le_trans hdec hR.2.1, hI₂⟩
  have hWhile : RGProof I R G
      (fun σ₀ σ_f => findpTopDec σ₀ σ_f ∧ (I σ_f ∧ σ_f .top ≤ σ_f .iOdd))
      (findpOdd pred) :=
    .while_ hIStab hGRefl (fun _ hI _ => hI) hQBody (fun _ _ _ h => h.2)
      (fun _ => Nat.le_refl _) (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁)
      (fun _ _ hR => hR.2.1) (fun _ _ h => h.1)
      (hIStab.and (fun σ σ' hle hR => by rw [hR.1]; exact Nat.le_trans hR.2.1 hle))
      (fun σ hI hb => ⟨hI, by
        simp only [BExpr.eval, AExpr.eval] at hb
        exact Nat.le_of_not_lt (of_decide_eq_false hb)⟩)
  refine rgProof_weaken_post hWhile ?_
  intro _ σ_f _ ⟨_, ⟨_, hall, hle, hpred⟩, htopLe⟩
  exact ⟨hle, hpred, fun k hk hpar => hall k (Nat.lt_of_lt_of_le hk htopLe) hpar⟩

/-- Initial precondition for Jones's parallel `FINDP`: `top = N`, `iEven = 0`, `iOdd = 1`. -/
def findpInit (N : ℕ) : Pred FindPVar :=
  fun σ => σ .top = N ∧ σ .iEven = 0 ∧ σ .iOdd = 1

/-- Exact least-index postcondition for `FINDP`:
`top ≤ N`, every index `k < top` falsifies `pred`, and if `top < N` then `pred top = true`. -/
def findpExactPost (N : ℕ) (pred : ℕ → Bool) : Rel FindPVar :=
  fun _ σ_f =>
    σ_f .top ≤ N ∧
    (∀ k < σ_f .top, pred k = false) ∧
    (σ_f .top < N → pred (σ_f .top) = true)

/-- **Compositional Rely-Guarantee Derivation for Jones's Parallel `FINDP` (`findp_rgProof`):**
Composes `findpEven_rgProof` and `findpOdd_rgProof` using `RGProof.par` with mutual
compatibility `findpGuarEven ⊆ findpRelyOdd` and `findpGuarOdd ⊆ findpRelyEven`. -/
theorem findp_rgProof (N : ℕ) (pred : ℕ → Bool) :
    RGProof (findpInit N)
      (RelInter (findpRelyEven N pred) (findpGuarEven N pred))
      (RelUnion (findpGuarEven N pred) (findpRelyEven N pred))
      (findpExactPost N pred)
      (findpProg pred) := by
  have hInitEven : SubPred (findpInit N) (findpInvEven N pred) := by
    intro σ ⟨htop, heven, _⟩
    exact ⟨by simp [heven], fun k hk _ => by omega, by omega, fun hlt => by omega⟩
  have hInitOdd : SubPred (findpInit N) (findpInvOdd N pred) := by
    intro σ ⟨htop, _, hodd⟩
    exact ⟨by simp [hodd], fun k hk hpar => by omega, by omega, fun hlt => by omega⟩
  have h1 := rgProof_strengthen_pre (findpEven_rgProof N pred) hInitEven
  have h2 := rgProof_strengthen_pre (findpOdd_rgProof N pred) hInitOdd
  refine rgProof_weaken_post (.par h1 h2 (fun _ _ h => h) (fun _ _ h => h)) ?_
  intro _ σ_f _ ⟨⟨hle, hpred, hEvenNone⟩, ⟨_, _, hOddNone⟩⟩
  refine ⟨hle, ?_, hpred⟩
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · exact hEvenNone k hk h0
  · exact hOddNone k hk h1

/-- **Flagship Theorem 2b — Exactness of Jones's Parallel `FINDP` (`jones83_findp_exact`):**
Every terminating closed-system execution of `findpProg pred` from `top = N, iEven = 0, iOdd = 1`
computes the exact least index `k < N` with `pred k = true` (or `N` if none exists). -/
theorem jones83_findp_exact (N : ℕ) (pred : ℕ → Bool) {σ₀ σ_f : State FindPVar}
    (hInit : findpInit N σ₀)
    (hClosed : ClosedTrace (some (findpProg pred), σ₀) (none, σ_f)) :
    σ_f .top ≤ N ∧
    (∀ k < σ_f .top, pred k = false) ∧
    (σ_f .top < N → pred (σ_f .top) = true) :=
  rgProof_closed_sound (findp_rgProof N pred) hInit hClosed

/-! #### Case Study 2c: Lock-Free CAS Maximum (`casMax`) -/

/-- Shared and thread-local variables for the lock-free CAS Maximum case study. -/
inductive CasMaxVar : Type where
  | x : CasMaxVar
  | old1 : CasMaxVar
  | done1 : CasMaxVar
  | old2 : CasMaxVar
  | done2 : CasMaxVar
  deriving DecidableEq, Repr

/-- Lock-free CAS retry loop for Thread 1 merging value `v₁` into shared `x`:
`done1 := 0; while done1 = 0 do (old1 := x; cas x old1 (max old1 v₁) (some done1))`. -/
def casMaxThread1 (v₁ : ℕ) : Cmd CasMaxVar :=
  .seq (.assign .done1 (.const 0))
    (.while_ (.eq (.var .done1) (.const 0))
      (.seq (.assign .old1 (.var .x))
        (.cas .x (.var .old1) (.max (.var .old1) (.const v₁)) (some .done1))))

/-- Symmetric lock-free CAS retry loop for Thread 2 merging value `v₂` into shared `x`. -/
def casMaxThread2 (v₂ : ℕ) : Cmd CasMaxVar :=
  .seq (.assign .done2 (.const 0))
    (.while_ (.eq (.var .done2) (.const 0))
      (.seq (.assign .old2 (.var .x))
        (.cas .x (.var .old2) (.max (.var .old2) (.const v₂)) (some .done2))))

/-- Rely for Thread 1 (and Guarantee for Thread 2): `old1, done1` are untouched, and `x` only
increases up to `max x v₂`. -/
def casMaxRely1 (v₂ : ℕ) : Rel CasMaxVar :=
  fun σ σ' =>
    σ' .old1 = σ .old1 ∧ σ' .done1 = σ .done1 ∧
    σ .x ≤ σ' .x ∧ σ' .x ≤ Nat.max (σ .x) v₂

/-- Guarantee for Thread 1 (and Rely for Thread 2): `old2, done2` are untouched, and `x` only
increases up to `max x v₁`. -/
def casMaxGuar1 (v₁ : ℕ) : Rel CasMaxVar :=
  fun σ σ' =>
    σ' .old2 = σ .old2 ∧ σ' .done2 = σ .done2 ∧
    σ .x ≤ σ' .x ∧ σ' .x ≤ Nat.max (σ .x) v₁

/-- Transitive bounded-monotonicity relation `σ x ≤ σ' x ≤ max (σ x) M`. -/
def casMaxBound (M : ℕ) : Rel CasMaxVar :=
  fun σ σ' => σ .x ≤ σ' .x ∧ σ' .x ≤ Nat.max (σ .x) M

/-- Reflexivity of `casMaxBound M`. -/
theorem casMaxBound_refl (M : ℕ) : ReflRel (casMaxBound M) :=
  fun _ => ⟨Nat.le_refl _, Nat.le_max_left _ _⟩

/-- Transitivity of `casMaxBound M`. -/
theorem casMaxBound_trans (M : ℕ) : TransRel (casMaxBound M) := by
  intro σ₁ σ₂ σ₃ ⟨h12, h12m⟩ ⟨h23, h23m⟩
  refine ⟨Nat.le_trans h12 h23, ?_⟩
  exact Nat.le_trans h23m (Nat.max_le.mpr ⟨h12m, Nat.le_max_right _ _⟩)

/-- Compositional Rely-Guarantee derivation for Thread 1 of Lock-Free CAS Maximum. -/
theorem casMaxThread1_rgProof (v₁ v₂ : ℕ) :
    RGProof (fun _ => True) (casMaxRely1 v₂) (casMaxGuar1 v₁)
      (fun σ₀ σ_f => casMaxBound (Nat.max v₁ v₂) σ₀ σ_f ∧ v₁ ≤ σ_f .x)
      (casMaxThread1 v₁) := by
  let R := casMaxRely1 v₂
  let G := casMaxGuar1 v₁
  let M := Nat.max v₁ v₂
  let Qm := casMaxBound M
  let I : Pred CasMaxVar := fun σ => σ .done1 = 0 ∨ v₁ ≤ σ .x
  have hRM : SubRel R Qm := by
    intro σ σ' ⟨_, _, hle, hmax⟩
    exact ⟨hle, Nat.le_trans hmax
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)⟩
  have hIStab : Stable I R := by
    intro σ σ' hI ⟨_, hd, hle, _⟩
    rcases hI with h0 | hv
    · exact Or.inl (by rw [hd]; exact h0)
    · exact Or.inr (Nat.le_trans hv hle)
  have hInit : RGProof (fun _ => True) R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.assign .done1 (.const 0)) := by
    refine rgProof_assign_inv (P := fun _ => True) (I := I) (M := Qm) .done1 (.const 0)
      (fun _ _ _ _ => trivial) hIStab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩
    · intro σ _
      exact casMaxBound_refl M σ
    · intro σ _
      exact Or.inl rfl
  have hOld1Stab : Stable (fun σ : State CasMaxVar => σ .old1 ≤ σ .x) R := by
    intro σ σ' hle ⟨ho, _, hx, _⟩
    rw [ho]; exact Nat.le_trans hle hx
  have hRead : RGProof I R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ σ₁ .old1 ≤ σ₁ .x)
      (.assign .old1 (.var .x)) := by
    refine rgProof_assign_inv (P := I) (I := fun σ => σ .old1 ≤ σ .x) (M := Qm)
      .old1 (.var .x) hIStab hOld1Stab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩
    · intro σ _
      exact casMaxBound_refl M σ
    · intro σ _
      simp [AExpr.eval]
  have hCas : RGProof (fun σ => σ .old1 ≤ σ .x) R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.cas .x (.var .old1) (.max (.var .old1) (.const v₁)) (some .done1)) := by
    refine rgProof_cas_inv (P := fun σ => σ .old1 ≤ σ .x) (I := I) (M := Qm)
      .x (.var .old1) (.max (.var .old1) (.const v₁)) (some .done1)
      hOld1Stab hIStab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      by_cases heq : σ .x = σ .old1
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_refl _
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
    · intro σ _
      by_cases heq : σ .x = σ .old1
      · refine ⟨?_, ?_⟩
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩
      · refine ⟨?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
    · intro σ _
      by_cases heq : σ .x = σ .old1
      · right
        simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
        exact Nat.le_max_right _ _
      · left
        simp [casUpdate, updateOpt, AExpr.eval, heq]
  have hBody : RGProof I R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.seq (.assign .old1 (.var .x))
        (.cas .x (.var .old1) (.max (.var .old1) (.const v₁)) (some .done1))) :=
    rgProof_seq_post hRead hCas (fun _ _ _ h => h.2)
      (fun _ _ _ _ h₁ h₂ => ⟨casMaxBound_trans M _ _ _ h₁.1 h₂.1, h₂.2⟩)
  have hLoop : RGProof I R G (fun σ₀ σ_f => Qm σ₀ σ_f ∧ v₁ ≤ σ_f .x)
      (.while_ (.eq (.var .done1) (.const 0))
        (.seq (.assign .old1 (.var .x))
          (.cas .x (.var .old1) (.max (.var .old1) (.const v₁)) (some .done1)))) :=
    .while_ hIStab
      (fun σ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩)
      (fun _ hI _ => hI) hBody (fun _ _ _ h => h.2)
      (casMaxBound_refl M) (casMaxBound_trans M) hRM (fun _ _ h => h.1)
      (fun σ σ' hv ⟨_, _, hle, _⟩ => Nat.le_trans hv hle)
      (fun σ hI hb => by
        simp only [BExpr.eval, AExpr.eval] at hb
        rcases hI with h0 | hv
        · exact absurd h0 (of_decide_eq_false hb)
        · exact hv)
  exact rgProof_seq_post hInit hLoop (fun _ _ _ h => h.2)
    (fun _ _ _ _ h₁ h₂ => ⟨casMaxBound_trans M _ _ _ h₁.1 h₂.1, h₂.2⟩)

/-- Compositional Rely-Guarantee derivation for Thread 2 of Lock-Free CAS Maximum. -/
theorem casMaxThread2_rgProof (v₁ v₂ : ℕ) :
    RGProof (fun _ => True) (casMaxGuar1 v₁) (casMaxRely1 v₂)
      (fun σ₀ σ_f => casMaxBound (Nat.max v₁ v₂) σ₀ σ_f ∧ v₂ ≤ σ_f .x)
      (casMaxThread2 v₂) := by
  let R := casMaxGuar1 v₁
  let G := casMaxRely1 v₂
  let M := Nat.max v₁ v₂
  let Qm := casMaxBound M
  let I : Pred CasMaxVar := fun σ => σ .done2 = 0 ∨ v₂ ≤ σ .x
  have hRM : SubRel R Qm := by
    intro σ σ' ⟨_, _, hle, hmax⟩
    exact ⟨hle, Nat.le_trans hmax
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩)⟩
  have hIStab : Stable I R := by
    intro σ σ' hI ⟨_, hd, hle, _⟩
    rcases hI with h0 | hv
    · exact Or.inl (by rw [hd]; exact h0)
    · exact Or.inr (Nat.le_trans hv hle)
  have hInit : RGProof (fun _ => True) R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.assign .done2 (.const 0)) := by
    refine rgProof_assign_inv (P := fun _ => True) (I := I) (M := Qm) .done2 (.const 0)
      (fun _ _ _ _ => trivial) hIStab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩
    · intro σ _
      exact casMaxBound_refl M σ
    · intro σ _
      exact Or.inl rfl
  have hOld2Stab : Stable (fun σ : State CasMaxVar => σ .old2 ≤ σ .x) R := by
    intro σ σ' hle ⟨ho, _, hx, _⟩
    rw [ho]; exact Nat.le_trans hle hx
  have hRead : RGProof I R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ σ₁ .old2 ≤ σ₁ .x)
      (.assign .old2 (.var .x)) := by
    refine rgProof_assign_inv (P := I) (I := fun σ => σ .old2 ≤ σ .x) (M := Qm)
      .old2 (.var .x) hIStab hOld2Stab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩
    · intro σ _
      exact casMaxBound_refl M σ
    · intro σ _
      simp [AExpr.eval]
  have hCas : RGProof (fun σ => σ .old2 ≤ σ .x) R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.cas .x (.var .old2) (.max (.var .old2) (.const v₂)) (some .done2)) := by
    refine rgProof_cas_inv (P := fun σ => σ .old2 ≤ σ .x) (I := I) (M := Qm)
      .x (.var .old2) (.max (.var .old2) (.const v₂)) (some .done2)
      hOld2Stab hIStab (casMaxBound_trans M) hRM ?_ ?_ ?_
    · intro σ _
      by_cases heq : σ .x = σ .old2
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_refl _
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
    · intro σ _
      by_cases heq : σ .x = σ .old2
      · refine ⟨?_, ?_⟩
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
      · refine ⟨?_, ?_⟩
        · simp [casUpdate, updateOpt, AExpr.eval, heq]
        · simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
          exact Nat.le_max_left _ _
    · intro σ _
      by_cases heq : σ .x = σ .old2
      · right
        simp only [casUpdate, updateOpt, AExpr.eval, heq, ↓reduceIte, updateState]
        exact Nat.le_max_right _ _
      · left
        simp [casUpdate, updateOpt, AExpr.eval, heq]
  have hBody : RGProof I R G (fun σ₀ σ₁ => Qm σ₀ σ₁ ∧ I σ₁)
      (.seq (.assign .old2 (.var .x))
        (.cas .x (.var .old2) (.max (.var .old2) (.const v₂)) (some .done2))) :=
    rgProof_seq_post hRead hCas (fun _ _ _ h => h.2)
      (fun _ _ _ _ h₁ h₂ => ⟨casMaxBound_trans M _ _ _ h₁.1 h₂.1, h₂.2⟩)
  have hLoop : RGProof I R G (fun σ₀ σ_f => Qm σ₀ σ_f ∧ v₂ ≤ σ_f .x)
      (.while_ (.eq (.var .done2) (.const 0))
        (.seq (.assign .old2 (.var .x))
          (.cas .x (.var .old2) (.max (.var .old2) (.const v₂)) (some .done2)))) :=
    .while_ hIStab
      (fun σ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_max_left _ _⟩)
      (fun _ hI _ => hI) hBody (fun _ _ _ h => h.2)
      (casMaxBound_refl M) (casMaxBound_trans M) hRM (fun _ _ h => h.1)
      (fun σ σ' hv ⟨_, _, hle, _⟩ => Nat.le_trans hv hle)
      (fun σ hI hb => by
        simp only [BExpr.eval, AExpr.eval] at hb
        rcases hI with h0 | hv
        · exact absurd h0 (of_decide_eq_false hb)
        · exact hv)
  exact rgProof_seq_post hInit hLoop (fun _ _ _ h => h.2)
    (fun _ _ _ _ h₁ h₂ => ⟨casMaxBound_trans M _ _ _ h₁.1 h₂.1, h₂.2⟩)

/-- **Compositional Rely-Guarantee Derivation for Lock-Free CAS Maximum (`casMax_rgProof`):**
Composes `casMaxThread1 v₁` and `casMaxThread2 v₂` via `RGProof.par` to prove exact final value
`σ_f x = Nat.max (σ₀ x) (Nat.max v₁ v₂)`. -/
theorem casMax_rgProof (v₁ v₂ : ℕ) :
    RGProof (fun _ => True)
      (RelInter (casMaxRely1 v₂) (casMaxGuar1 v₁))
      (RelUnion (casMaxGuar1 v₁) (casMaxRely1 v₂))
      (fun σ₀ σ_f => σ_f .x = Nat.max (σ₀ .x) (Nat.max v₁ v₂))
      (.par (casMaxThread1 v₁) (casMaxThread2 v₂)) := by
  refine rgProof_weaken_post
    (.par (casMaxThread1_rgProof v₁ v₂) (casMaxThread2_rgProof v₁ v₂)
      (fun _ _ h => h) (fun _ _ h => h)) ?_
  intro σ₀ σ_f _ ⟨⟨⟨hge0, hleMax⟩, hge1⟩, ⟨_, hge2⟩⟩
  exact Nat.le_antisymm hleMax (Nat.max_le.mpr ⟨hge0, Nat.max_le.mpr ⟨hge1, hge2⟩⟩)

/-- **Flagship Theorem 2c — Exactness of Lock-Free CAS Maximum (`jones83_casMax_exact`):**
Every terminating closed-system execution of `par (casMaxThread1 v₁) (casMaxThread2 v₂)` yields
`σ_f x = Nat.max (σ₀ x) (Nat.max v₁ v₂)`. -/
theorem jones83_casMax_exact (v₁ v₂ : ℕ) {σ₀ σ_f : State CasMaxVar}
    (hClosed : ClosedTrace (some (.par (casMaxThread1 v₁) (casMaxThread2 v₂)), σ₀) (none, σ_f)) :
    σ_f .x = Nat.max (σ₀ .x) (Nat.max v₁ v₂) :=
  rgProof_closed_sound (casMax_rgProof v₁ v₂) trivial hClosed

/-! ### Section 3: Flagship Theorem 3 — Sharpness Counterexamples & Concrete Aczel Traces -/

/-- Two-variable state for the stability and compatibility sharpness counterexamples. -/
inductive SharpVar : Type where
  | x : SharpVar
  | y : SharpVar
  deriving DecidableEq, Repr

/-- **Sharpness Theorem 3a — Omitting `G₁ ⊆ R₂` Breaks Parallel Soundness (`rg_noCompat_unsound`):**
Even when `G₂ ⊆ R₁` holds and both threads have valid `RGProof` derivations, omitting the single
compatibility side condition `G₁ ⊆ R₂` derives an inconsistent postcondition falsified by a
concrete 2-step interleaved Aczel trace. -/
theorem rg_noCompat_unsound :
    ∃ (P : Pred SharpVar) (R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel SharpVar) (c₁ c₂ : Cmd SharpVar),
      RGProof P R₁ G₁ Q₁ c₁ ∧
      RGProof P R₂ G₂ Q₂ c₂ ∧
      SubRel G₂ R₁ ∧
      RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) ∧
      ¬ RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) := by
  let P : Pred SharpVar := fun σ => σ .x = 0
  let R₁ : Rel SharpVar := Eq
  let R₂ : Rel SharpVar := Eq
  let G₁ : Rel SharpVar := fun _ _ => True
  let G₂ : Rel SharpVar := Eq
  let Q₁ : Rel SharpVar := fun _ σ_f => σ_f .x = 1
  let Q₂ : Rel SharpVar := fun _ σ_f => σ_f .x = 0
  let c₁ : Cmd SharpVar := .assign .x (.const 1)
  let c₂ : Cmd SharpVar := .skip
  have h₁ : RGProof P R₁ G₁ Q₁ c₁ :=
    .assign .x (.const 1) (stable_eq P) (fun _ _ => trivial)
      (fun _ _ => by simp [Q₁, AExpr.eval]) (stableRel_eq Q₁)
  have h₂ : RGProof P R₂ G₂ Q₂ c₂ :=
    .skip (stable_eq P) (fun _ _ => rfl) (fun σ hP => hP) (stableRel_eq Q₂).2
  have hCompat₂ : SubRel G₂ R₁ := fun _ _ h => h
  have hNoCompat : RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂)
      (.par c₁ c₂) :=
    .parNoCompat₁ h₁ h₂ hCompat₂
  refine ⟨P, R₁, R₂, G₁, G₂, Q₁, Q₂, c₁, c₂, h₁, h₂, hCompat₂, hNoCompat, ?_⟩
  intro hValid
  let σ₀ : State SharpVar := fun _ => 0
  let σ₁ : State SharpVar := updateState σ₀ .x 1
  have htr : RGTrace (some (.par c₁ c₂), σ₀)
      [(.prog, σ₀, σ₁), (.prog, σ₁, σ₁)] (none, σ₁) :=
    .cons (.prog (.parLeftDone (.assign .x (.const 1) σ₀)))
      (.cons (.prog (.skip σ₁)) (.nil (none, σ₁)))
  have hEnv : EnvAssumes (RelInter R₁ R₂) [(.prog, σ₀, σ₁), (.prog, σ₁, σ₁)] :=
    envAssumes_cons_prog.mpr (envAssumes_cons_prog.mpr (envAssumes_nil _))
  have hQ := (hValid σ₀ σ₁ none _ rfl htr hEnv).2 rfl
  have hx1 : σ₁ .x = 1 := hQ.1
  have hx0 : σ₁ .x = 0 := hQ.2
  omega

/-- **Sharpness Theorem 3b — Omitting `Stable P R` Breaks Assignment Soundness
(`rg_unstablePre_unsound`):**
Even when `StableRel Q R` and the single-step `G`/`Q` obligations hold, omitting precondition
stability `Stable P R` allows an environment step to invalidate `P` before the assignment runs,
falsifying `RGValid`. -/
theorem rg_unstablePre_unsound :
    ∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
      StableRel Q R ∧
      RGProofUnstablePre P R G Q (.assign v e) ∧
      ¬ RGValid P R G Q (.assign v e) := by
  let P : Pred SharpVar := fun σ => σ .x = 1
  let R : Rel SharpVar := fun σ σ' => σ' .y = σ .y
  let G : Rel SharpVar := fun _ _ => True
  let Q : Rel SharpVar := fun _ σ_f => σ_f .y = 1
  have hQStab : StableRel Q R :=
    ⟨fun _ _ _ _ hq => hq, fun _ _ _ hq hR => by dsimp [Q, R] at *; rw [hR]; exact hq⟩
  have hUnstab : RGProofUnstablePre P R G Q (.assign .y (.var .x)) :=
    .assignNoPreStab .y (.var .x) (fun _ _ => trivial)
      (fun σ hP => by simpa [Q, AExpr.eval] using hP) hQStab
  refine ⟨P, R, G, Q, .y, .var .x, hQStab, hUnstab, ?_⟩
  intro hValid
  let σ₀ : State SharpVar := fun v => match v with | .x => 1 | .y => 0
  let σ₁ : State SharpVar := fun _ => 0
  let σ₂ : State SharpVar := updateState σ₁ .y (AExpr.eval σ₁ (.var .x))
  have htr : RGTrace (some (.assign .y (.var .x)), σ₀)
      [(.env, σ₀, σ₁), (.prog, σ₁, σ₂)] (none, σ₂) :=
    .cons (.env (some (.assign .y (.var .x))) σ₀ σ₁)
      (.cons (.prog (.assign .y (.var .x) σ₁)) (.nil (none, σ₂)))
  have hEnv : EnvAssumes R [(.env, σ₀, σ₁), (.prog, σ₁, σ₂)] :=
    envAssumes_cons_env.mpr ⟨rfl, envAssumes_cons_prog.mpr (envAssumes_nil _)⟩
  have hQ : σ₂ .y = 1 := (hValid σ₀ σ₂ none _ rfl htr hEnv).2 rfl
  simp [σ₂, σ₁, AExpr.eval] at hQ

/-- **Sharpness Theorem 3c — Omitting `StableRight Q R` Breaks Assignment Soundness
(`rg_unstablePost_unsound`):**
Even when `Stable P R`, `StableLeft Q R`, and the single-step `G`/`Q` obligations hold, omitting
right-stability of `Q` allows a post-termination environment step to falsify `Q`. -/
theorem rg_unstablePost_unsound :
    ∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
      Stable P R ∧
      StableLeft Q R ∧
      RGProofUnstablePost P R G Q (.assign v e) ∧
      ¬ RGValid P R G Q (.assign v e) := by
  let P : Pred SharpVar := fun _ => True
  let R : Rel SharpVar := fun _ _ => True
  let G : Rel SharpVar := fun _ _ => True
  let Q : Rel SharpVar := fun _ σ_f => σ_f .x = 1
  have hPStab : Stable P R := fun _ _ _ _ => trivial
  have hQL : StableLeft Q R := fun _ _ _ _ hq => hq
  have hUnstab : RGProofUnstablePost P R G Q (.assign .x (.const 1)) :=
    .assignNoPostStab .x (.const 1) hPStab (fun _ _ => trivial)
      (fun _ _ => by simp [Q, AExpr.eval]) hQL
  refine ⟨P, R, G, Q, .x, .const 1, hPStab, hQL, hUnstab, ?_⟩
  intro hValid
  let σ₀ : State SharpVar := fun _ => 0
  let σ₁ : State SharpVar := updateState σ₀ .x 1
  have htr : RGTrace (some (.assign .x (.const 1)), σ₀)
      [(.prog, σ₀, σ₁), (.env, σ₁, σ₀)] (none, σ₀) :=
    .cons (.prog (.assign .x (.const 1) σ₀))
      (.cons (.env none σ₁ σ₀) (.nil (none, σ₀)))
  have hEnv : EnvAssumes R [(.prog, σ₀, σ₁), (.env, σ₁, σ₀)] :=
    envAssumes_cons_prog.mpr (envAssumes_cons_env.mpr ⟨trivial, envAssumes_nil _⟩)
  have hQ : σ₀ .x = 1 := (hValid σ₀ σ₀ none _ trivial htr hEnv).2 rfl
  simp [σ₀] at hQ

/-! #### Kernel-Verified Concrete Aczel Traces (`rfl` / `decide`) -/

/-- Extracts the final `(terminated?, variable-readout, trace-length)` summary from `execTrace`. -/
def traceSummary {Var : Type} [DecidableEq Var]
    (c : Cmd Var) (σ₀ : State Var) (sched : List (SchedChoice Var))
    (vars : List Var) : Option (Bool × List ℕ × ℕ) :=
  match execTrace (some c, σ₀) sched with
  | none => none
  | some ((oc_f, σ_f), tr) => some (oc_f.isNone, vars.map σ_f, tr.length)

/-- Demo 1: `x := x + 1 ‖ x := x + 1` starting at `x = 0` under `[left, right]` reaches `x = 2`. -/
def demoParIncSummary : Option (Bool × List ℕ × ℕ) :=
  traceSummary (.par incCmd incCmd) (fun _ => 0) [.left, .right] [()]

/-- Demo 2 predicate for `FINDP`: `pred k := (k == 3 || k == 4)` with `N = 6`. -/
def demoFindPPred (k : ℕ) : Bool :=
  (k == 3) || (k == 4)

/-- Demo 2 initial state for `FINDP`: `top = 6, iEven = 0, iOdd = 1`. -/
def demoFindPInit : State FindPVar
  | .top => 6
  | .iEven => 0
  | .iOdd => 1

/-- Demo 2 interleaved schedule for `FINDP`:
even thread advances `0 → 2 → 4` and lowers `top := 4`; odd thread advances `1 → 3` and lowers
`top := 3`; both loop guards then observe `iEven = 4 ≥ 3` and `iOdd = 3 ≥ 3` and exit! -/
def demoFindPSched : List (SchedChoice FindPVar) :=
  [ -- Even iteration 0 (`iEven = 0 < 6`, `pred 0 = false` -> `iEven := 2`)
    .left, .left, .left,
    -- Odd iteration 0 (`iOdd = 1 < 6`, `pred 1 = false` -> `iOdd := 3`)
    .right, .right, .right,
    -- Even iteration 1 (`iEven = 2 < 6`, `pred 2 = false` -> `iEven := 4`)
    .left, .left, .left,
    -- Even iteration 2 (`iEven = 4 < 6`, `pred 4 = true` -> `top := min(6, 4) = 4`)
    .left, .left, .left,
    -- Odd iteration 1 (`iOdd = 3 < 4`, `pred 3 = true` -> `top := min(4, 3) = 3`)
    .right, .right, .right,
    -- Even exits (`4 < 3` is false) and Odd exits (`3 < 3` is false)
    .left, .right ]

/-- Demo 2 summary for `FINDP`: `(terminated, [top, iEven, iOdd], stepCount)`. -/
def demoFindPSummary : Option (Bool × List ℕ × ℕ) :=
  traceSummary (findpProg demoFindPPred) demoFindPInit demoFindPSched [.top, .iEven, .iOdd]

/-- Demo 3 initial state for Lock-Free CAS Maximum: `x = 2`, all locals `0`. -/
def demoCasMaxInit : State CasMaxVar
  | .x => 2
  | _ => 0

/-- Demo 3 interleaved contention-and-retry schedule for Lock-Free CAS Maximum (`v₁ = 7, v₂ = 5`):
1. Both threads initialize `done1 := 0`, `done2 := 0` and enter their loops.
2. Thread 1 reads `old1 := 2`; Thread 2 reads `old2 := 2`.
3. Thread 2 wins the CAS (`x := max 2 5 = 5, done2 := 1`) and exits its loop.
4. Thread 1 loses the CAS (`x = 5 ≠ old1 = 2`, so `done1 := 0`), loops again, reads `old1 := 5`,
   wins the retry CAS (`x := max 5 7 = 7, done1 := 1`), and exits! -/
def demoCasMaxSched : List (SchedChoice CasMaxVar) :=
  [ .left, .right,               -- `done1 := 0`, `done2 := 0`
    .left, .right,               -- both enter `while` (`done = 0`)
    .left, .right,               -- `old1 := 2`, `old2 := 2`
    .right, .right,              -- Thread 2 CAS succeeds (`x := 5, done2 := 1`), exits loop!
    .left,                       -- Thread 1 CAS FAILS (`x = 5 ≠ 2`, `done1 := 0`)!
    .left, .left, .left, .left ] -- Thread 1 retries: guard true, `old1 := 5`, CAS succeeds (`x := 7`), exit!

/-- Demo 3 summary for Lock-Free CAS Maximum: `(terminated, [x, old1, done1, old2, done2], steps)`. -/
def demoCasMaxSummary : Option (Bool × List ℕ × ℕ) :=
  traceSummary (.par (casMaxThread1 7) (casMaxThread2 5)) demoCasMaxInit demoCasMaxSched
    [.x, .old1, .done1, .old2, .done2]

/-- **Flagship Theorem 3 (Sharpness & Kernel-Checked Aczel Trace Witnesses —
`jones83_sharpness_and_traces`):**
Unites all three sharpness counterexamples (`rg_noCompat_unsound`, `rg_unstablePre_unsound`,
`rg_unstablePost_unsound`) with kernel-checked (`rfl`) concrete Aczel trace executions for
parallel increment, parallel `FINDP`, and lock-free CAS Maximum with contention and retry. -/
theorem jones83_sharpness_and_traces :
    (∃ (P : Pred SharpVar) (R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel SharpVar) (c₁ c₂ : Cmd SharpVar),
      RGProof P R₁ G₁ Q₁ c₁ ∧ RGProof P R₂ G₂ Q₂ c₂ ∧ SubRel G₂ R₁ ∧
      RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) ∧
      ¬ RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)) ∧
    (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
      StableRel Q R ∧ RGProofUnstablePre P R G Q (.assign v e) ∧
      ¬ RGValid P R G Q (.assign v e)) ∧
    (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
      Stable P R ∧ StableLeft Q R ∧ RGProofUnstablePost P R G Q (.assign v e) ∧
      ¬ RGValid P R G Q (.assign v e)) ∧
    demoParIncSummary = some (true, [2], 2) ∧
    demoFindPSummary = some (true, [3, 4, 3], 17) ∧
    demoCasMaxSummary = some (true, [7, 5, 1, 2, 1], 13) :=
  ⟨rg_noCompat_unsound, rg_unstablePre_unsound, rg_unstablePost_unsound, rfl, rfl, rfl⟩

/-- Semantic `RGTrace` lift of the concrete `FINDP` witness (`demoFindPSched`) via
`execTrace_sound`, proving the trace is a genuine `RGTrace` terminating at `top = 3`. -/
theorem demoFindP_rgTrace_witness :
    ∃ (σ_f : State FindPVar) (tr : List (TraceEvent FindPVar)),
      RGTrace (some (findpProg demoFindPPred), demoFindPInit) tr (none, σ_f) ∧
      σ_f .top = 3 ∧ tr.length = 17 := by
  cases h : execTrace (some (findpProg demoFindPPred), demoFindPInit) demoFindPSched with
  | none =>
    have hsum : demoFindPSummary = some (true, [3, 4, 3], 17) := rfl
    simp [demoFindPSummary, traceSummary, h] at hsum
  | some p =>
    rcases p with ⟨⟨oc_f, σ_f⟩, tr⟩
    have hsum : demoFindPSummary = some (true, [3, 4, 3], 17) := rfl
    simp only [demoFindPSummary, traceSummary, h, Option.some.injEq, Prod.mk.injEq,
      List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsum
    rcases hsum with ⟨hnone, ⟨htop, _, _⟩, hlen⟩
    cases oc_f with
    | some _ => simp at hnone
    | none =>
      exact ⟨σ_f, tr, execTrace_sound _ _ _ _ h, htop, hlen⟩

/-- Semantic `RGTrace` lift of the concrete Lock-Free CAS Maximum retry witness (`demoCasMaxSched`)
via `execTrace_sound`, proving the contention-and-retry trace terminates at `x = 7`. -/
theorem demoCasMax_rgTrace_witness :
    ∃ (σ_f : State CasMaxVar) (tr : List (TraceEvent CasMaxVar)),
      RGTrace (some (.par (casMaxThread1 7) (casMaxThread2 5)), demoCasMaxInit) tr (none, σ_f) ∧
      σ_f .x = 7 ∧ σ_f .old1 = 5 ∧ σ_f .done1 = 1 ∧ σ_f .done2 = 1 ∧ tr.length = 13 := by
  cases h : execTrace (some (.par (casMaxThread1 7) (casMaxThread2 5)), demoCasMaxInit)
      demoCasMaxSched with
  | none =>
    have hsum : demoCasMaxSummary = some (true, [7, 5, 1, 2, 1], 13) := rfl
    simp [demoCasMaxSummary, traceSummary, h] at hsum
  | some p =>
    rcases p with ⟨⟨oc_f, σ_f⟩, tr⟩
    have hsum : demoCasMaxSummary = some (true, [7, 5, 1, 2, 1], 13) := rfl
    simp only [demoCasMaxSummary, traceSummary, h, Option.some.injEq, Prod.mk.injEq,
      List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsum
    rcases hsum with ⟨hnone, ⟨hx, hold1, hd1, _, hd2⟩, hlen⟩
    cases oc_f with
    | some _ => simp at hnone
    | none =>
      exact ⟨σ_f, tr, execTrace_sound _ _ _ _ h, hx, hold1, hd1, hd2, hlen⟩

end PNP.Jones83SoundnessAndLockFreeTheorem
