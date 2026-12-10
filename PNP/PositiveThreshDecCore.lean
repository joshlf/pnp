/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PositiveThresholdCountingCore

/-!
# Das–Delkos (2025) `§6.3`: Generalised Threshold Decisions & `Proposition 6.8`

This module formalizes Section 6.3 of Anupam Das and Avgerinos Delkos,
*Proof complexity of positive branching programs*, *Logical Methods in Computer Science*
**21(1):23** (published `2025-03-11`, `https://doi.org/10.46298/lmcs-21(1:23)2025`):

1. **Generalised Threshold Decisions (`Definition 6.6`, Eq. 6.10):**
   - `HasThreshDec` with depth-1 size-5 `pdecForm (.ext i₀) q (.ext i₁)` DAG wrappers so each
     threshold-decision extension node adds constant overhead `O(1)` inside the shared DAG.
   - Exact Boolean semantics `hasThreshDec_eval_eq`:
     `eval ρ (.ext iD) = (eval ρ A || (eval ρ B && threshFn ρ p k))`.
   - Compact bottom-up DAG allocator `allocThreshDec` building the complete `(r, j)` table for a
     list `p` and threshold `k` with explicit size bound.
2. **Threshold-Decision Sequent Derivations (`Proposition 6.8 (1)–(4)`):**
   - Explicit `p = []`, `k ≠ 0` (`k ≥ 1` and `k < 0`) base case `posBuf_prop68_nil_ne_zero`
     alongside the `p = []`, `k = 0` base case.
   - Constructive `PosELNDTBuf` derivations `posBuf_prop68` proving all four sequents of
     `Proposition 6.8` with explicit quadratic-in-`|p|` size bound.

## Literature Reference

- A. Das & A. Delkos, *Proof complexity of positive branching programs*, *Logical Methods in
  Computer Science* **21(1):23** (2025), `https://doi.org/10.46298/lmcs-21(1:23)2025`.
-/

set_option autoImplicit false

namespace PNP.PositiveThreshDecCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore
open PNP.PositiveBranchingSequentCore
open PNP.PositiveThresholdCountingCore

/-! ## Section 1: Generalised Threshold Decisions `Definition 6.6` & `Proposition 6.8` (`§6.3`) -/

/-- **Definition 6.6 (Das–Delkos 2025 — Generalised Threshold Decisions `[A t^p_k (A ∨ B)]`):**
Specification of a family of extension variables inside `env` satisfying Eq. (6.10):
- `[A t^ε_0 (A ∨ B)] ↔ A ∨ B`,
- `[A t^ε_k (A ∨ B)] ↔ A` for `k ≠ 0`,
- `[A t^{q::r}_k (A ∨ B)] ↔ [A t^r_k (A ∨ B)] q ([A t^r_k (A ∨ B)] ∨ [A t^r_{k-1} (A ∨ B)])`.
Each inductive definition is a depth-1 size-5 wrapper `pdecForm (.ext i₀) q (.ext i₁)`. -/
structure HasThreshDec (n : Nat) (env : PosENDTExtEnv n) (A B : ENDTForm n) where
  idx : List (Fin n) → Int → Option Nat
  def_nil_zero : ∀ i, idx [] 0 = some i → env.env.defs[i]? = some (.or A B)
  def_nil_ne : ∀ k i, k ≠ 0 → idx [] k = some i → env.env.defs[i]? = some A
  def_cons : ∀ q r k i, idx (q :: r) k = some i →
    ∃ i₀ i₁, idx r k = some i₀ ∧ idx r (k - 1) = some i₁ ∧
      env.env.defs[i]? = some (pdecForm (.ext i₀) q (.ext i₁))

/-- Every allocated threshold-decision index is `< env.env.defs.length`. -/
theorem HasThreshDec.idx_lt {n : Nat} {env : PosENDTExtEnv n} {A B : ENDTForm n}
    (htd : HasThreshDec n env A B) {p : List (Fin n)} {k : Int} {i : Nat}
    (hi : htd.idx p k = some i) : i < env.env.defs.length := by
  cases p with
  | nil =>
      by_cases hk : k = 0
      · subst hk; exact (List.getElem?_eq_some_iff.mp (htd.def_nil_zero i hi)).1
      · exact (List.getElem?_eq_some_iff.mp (htd.def_nil_ne k i hk hi)).1
  | cons q r =>
      obtain ⟨_, _, _, _, hdef⟩ := htd.def_cons q r k i hi
      exact (List.getElem?_eq_some_iff.mp hdef).1

/-- Lifting `HasThreshDec` across `PosENDTExtEnv.Extends`. -/
def HasThreshDec.lift {n : Nat} {e₁ e₂ : PosENDTExtEnv n} {A B : ENDTForm n}
    (he : e₁.Extends e₂) (htd : HasThreshDec n e₁ A B) : HasThreshDec n e₂ A B where
  idx := htd.idx
  def_nil_zero := fun i h => he.getElem?_eq (htd.def_nil_zero i h)
  def_nil_ne := fun k i hk h => he.getElem?_eq (htd.def_nil_ne k i hk h)
  def_cons := fun q r k i h => by
    obtain ⟨i₀, i₁, h0, h1, hd⟩ := htd.def_cons q r k i h
    exact ⟨i₀, i₁, h0, h1, he.getElem?_eq hd⟩

/-- Exact Boolean semantics of `HasThreshDec`: `[A t^p_k (A ∨ B)]` computes
`A ∨ (t^p_k ∧ B)`. -/
theorem hasThreshDec_eval_eq {n : Nat} {env : PosENDTExtEnv n} {A B : ENDTForm n}
    (htd : HasThreshDec n env A B) (α : Assignment n) :
    ∀ (p : List (Fin n)) (k : Int) (i : Nat), htd.idx p k = some i →
      (ENDTForm.ext i).eval env.env α = (A.eval env.env α || (threshFn p k α && B.eval env.env α))
  | [], k, i, hi => by
      by_cases hk : k = 0
      · subst hk
        rw [ENDTForm.eval_ext_eq env.env α (htd.def_nil_zero i hi)]
        simp [ENDTForm.eval, ENDTForm.evalWith, threshFn]
      · rw [ENDTForm.eval_ext_eq env.env α (htd.def_nil_ne k i hk hi)]
        rw [threshFn_nil_ne_zero k hk α]; simp
  | q :: r, k, i, hi => by
      obtain ⟨i₀, i₁, h0, h1, hdef⟩ := htd.def_cons q r k i hi
      rw [ENDTForm.eval_ext_eq env.env α hdef]
      dsimp only [ENDTForm.eval]
      rw [evalWith_pdecForm]
      change ((ENDTForm.ext i₀).eval env.env α || (α q && (ENDTForm.ext i₁).eval env.env α)) =
        (A.eval env.env α || (threshFn (q :: r) k α && B.eval env.env α))
      rw [hasThreshDec_eval_eq htd α r k i₀ h0, hasThreshDec_eval_eq htd α r (k - 1) i₁ h1]
      have htc : threshFn (q :: r) k α =
          (threshFn r k α || (α q && threshFn r (k - 1) α)) := by
        simp only [threshFn, List.countP_cons]
        cases hq : α q
        · simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rfl
        · simp only [Bool.true_and, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.cast_add, Nat.cast_one]
          omega
      rw [htc]
      cases A.eval env.env α <;> cases α q <;> cases threshFn r k α <;>
        cases threshFn r (k - 1) α <;> cases B.eval env.env α <;> rfl

/-- Compact bottom-up DAG allocator for `Definition 6.6`: allocates `[A t^p_k (A ∨ B)]` and its
entire triangular suffix-shift DAG onto `env`, sharing the two base definitions `A ∨ B` (`k = 0`)
and `A` (`k ≠ 0`) across all empty-list thresholds so that `env` grows by at most
`2 * A.size + B.size + 3 + 6 * (p.length + 1) ^ 2` symbols (depth-1 size-5 wrappers). -/
theorem allocThreshDec {n : Nat} (env : PosENDTExtEnv n) (A B : ENDTForm n)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true) (p : List (Fin n)) (k : Int) :
    ∃ (env' : PosENDTExtEnv n) (htd : HasThreshDec n env' A B) (iRoot : Nat),
      env.Extends env' ∧ htd.idx p k = some iRoot ∧
      env'.size ≤ env.size + 2 * A.size + B.size + 3 + 6 * (p.length + 1) ^ 2 := by
  let iZ := env.env.defs.length
  have hABp : isPosENDT (.or A B) = true := by simp [isPosENDT, hAp, hBp]
  have hABe : (ENDTForm.or A B).extVarsLt env.env.defs.length = true := by
    simp [ENDTForm.extVarsLt, hAe, hBe]
  let env1 := env.push (.or A B) hABp hABe
  have he01 : env.Extends env1 := env.push_extends (.or A B) hABp hABe
  let iN := env1.env.defs.length
  have hAe1 : A.extVarsLt env1.env.defs.length = true := A.extVarsLt_mono he01.length_le hAe
  let env2 := env1.push A hAp hAe1
  have he12 : env1.Extends env2 := env1.push_extends A hAp hAe1
  have he02 : env.Extends env2 := he01.trans he12
  have hdefZ : env2.env.defs[iZ]? = some (.or A B) := by
    have h1 : env1.env.defs[iZ]? = some (.or A B) := by simp [env1, iZ, PosENDTExtEnv.push]
    exact he12.getElem?_eq h1
  have hdefN : env2.env.defs[iN]? = some A := by simp [env2, iN, PosENDTExtEnv.push]
  let htd0 : HasThreshDec n env2 A B :=
    { idx := fun l j => match l with
        | [] => if j = 0 then some iZ else some iN
        | _ :: _ => none
      def_nil_zero := fun i hi => by simp at hi; subst hi; exact hdefZ
      def_nil_ne := fun j i hj hi => by simp [hj] at hi; subst hi; exact hdefN
      def_cons := fun _ _ _ _ hi => by cases hi }
  have hrow : ∀ m : Nat, m ≤ p.length →
      ∃ (envM : PosENDTExtEnv n) (htdM : HasThreshDec n envM A B),
        env2.Extends envM ∧
        (∀ off : Nat, off ≤ p.length - m →
          ∃ i, htdM.idx (p.drop (p.length - m)) (k - (off : Int)) = some i) ∧
        envM.size ≤ env2.size + m * (p.length + 1) * 6 := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        refine ⟨env2, htd0, PosENDTExtEnv.Extends.refl env2, fun off _ => ?_, by simp⟩
        rw [hdrop]; dsimp only [htd0]
        split <;> exact ⟨_, rfl⟩
    | succ m' ih =>
        intro hm
        obtain ⟨envP, htdP, hPe, hPcov, hPsz⟩ := ih (Nat.le_of_succ_le hm)
        have hlt : p.length - (m' + 1) < p.length := by omega
        have hidx : p.length - (m' + 1) + 1 = p.length - m' := by
          rw [Nat.sub_add_eq]; exact Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hm))
        set q := p[p.length - (m' + 1)]
        set r := p.drop (p.length - m')
        have hdrop : p.drop (p.length - (m' + 1)) = q :: r := by
          have hstep := List.drop_eq_getElem_cons hlt
          simpa [q, r, hidx] using hstep
        have hloop : ∀ lim : Nat, lim ≤ p.length - (m' + 1) + 1 →
            ∃ (envL : PosENDTExtEnv n) (htdL : HasThreshDec n envL A B),
              envP.Extends envL ∧
              (∀ off : Nat, off ≤ p.length - m' →
                ∃ i, htdL.idx r (k - (off : Int)) = some i) ∧
              (∀ off : Nat, off < lim →
                ∃ i, htdL.idx (q :: r) (k - (off : Int)) = some i) ∧
              envL.size ≤ envP.size + lim * 6 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨envP, htdP, PosENDTExtEnv.Extends.refl envP, hPcov,
                (fun _ h => by omega), by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨envS, htdS, hSe, hScovR, hScovQ, hSsz⟩ := ihs (Nat.le_of_succ_le hs)
              cases hcur : htdS.idx (q :: r) (k - (s : Int)) with
              | some idx0 =>
                  refine ⟨envS, htdS, hSe, hScovR, fun off hoff => ?_, by omega⟩
                  by_cases htop : off = s
                  · subst htop; exact ⟨idx0, hcur⟩
                  · exact hScovQ off (by omega)
              | none =>
                  obtain ⟨i₀, h0⟩ := hScovR s (by omega)
                  obtain ⟨i₁, h1⟩ := hScovR (s + 1) (by omega)
                  have hsub : (k - (s : Int)) - 1 = k - ((s + 1 : Nat) : Int) := by omega
                  let Pform := pdecForm (.ext i₀) q (.ext i₁)
                  have hPp : isPosENDT Pform = true := isPosENDT_pdecForm q rfl rfl
                  have hPe' : Pform.extVarsLt envS.env.defs.length = true :=
                    extVarsLt_pdecForm q (by simp [ENDTForm.extVarsLt, htdS.idx_lt h0])
                      (by simp [ENDTForm.extVarsLt, htdS.idx_lt h1])
                  let newIdx := envS.env.defs.length
                  let envS' := envS.push Pform hPp hPe'
                  have heSS' : envS.Extends envS' := envS.push_extends Pform hPp hPe'
                  have hdefNew : envS'.env.defs[newIdx]? = some Pform := by
                    simp [envS', newIdx, PosENDTExtEnv.push]
                  let htdL0 := htdS.lift heSS'
                  let htdS' : HasThreshDec n envS' A B :=
                    { idx := fun l j =>
                        if l = q :: r ∧ j = k - (s : Int) then some newIdx else htdL0.idx l j
                      def_nil_zero := fun i hi => by simp at hi; exact htdL0.def_nil_zero i hi
                      def_nil_ne := fun j i hj hi => by
                        simp at hi; exact htdL0.def_nil_ne j i hj hi
                      def_cons := fun q' r' j i hi => by
                        split at hi
                        · rename_i heq
                          obtain ⟨hcons, rfl⟩ := heq
                          cases hcons; cases hi
                          have hrne : ¬ (r = q :: r ∧ k - (s : Int) = k - (s : Int)) := by
                            intro hc; have hlen := congrArg List.length hc.1; simp at hlen
                          have hrne1 : ¬ (r = q :: r ∧ k - (s : Int) - 1 = k - (s : Int)) := by
                            intro hc; have hlen := congrArg List.length hc.1; simp at hlen
                          refine ⟨i₀, i₁, ?_, ?_, hdefNew⟩
                          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hrne)]; exact h0
                          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hrne1), hsub]; exact h1
                        · rename_i hne
                          obtain ⟨j₀, j₁, hj0, hj1, hdj⟩ := htdL0.def_cons q' r' j i hi
                          have hneq0 : ¬ (r' = q :: r ∧ j = k - (s : Int)) := by
                            intro hc; obtain ⟨rfl, rfl⟩ := hc
                            rw [show htdL0.idx = htdS.idx from rfl] at hj0
                            rw [hcur] at hj0; cases hj0
                          have hneq1 : ¬ (r' = q :: r ∧ j - 1 = k - (s : Int)) := by
                            intro hc; obtain ⟨rfl, hjeq⟩ := hc
                            rw [show htdL0.idx = htdS.idx from rfl] at hj1
                            rw [hjeq, hcur] at hj1; cases hj1
                          exact ⟨j₀, j₁, by simp [hneq0, hj0], by simp [hneq1, hj1], hdj⟩ }
                  refine ⟨envS', htdS', hSe.trans heSS', ?_, ?_, ?_⟩
                  · intro off hoff
                    obtain ⟨j, hj⟩ := hScovR off hoff
                    have hnr : ¬ (r = q :: r ∧ k - (off : Int) = k - (s : Int)) := by
                      intro hc; have hlen := congrArg List.length hc.1; simp at hlen
                    exact ⟨j, by dsimp only [htdS']; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnr)]; exact hj⟩
                  · intro off hoff
                    by_cases htop : off = s
                    · subst htop; exact ⟨newIdx, by dsimp only [htdS']; simp⟩
                    · obtain ⟨j, hj⟩ := hScovQ off (by omega)
                      have hne : ¬ (q :: r = q :: r ∧ k - (off : Int) = k - (s : Int)) := by omega
                      exact ⟨j, by dsimp only [htdS']; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]; exact hj⟩
                  · have hszP : envS'.size = envS.size + Pform.size + 1 :=
                      envS.push_size Pform hPp hPe'
                    simp only [Pform, pdecForm, ENDTForm.size] at hszP; omega
        obtain ⟨envL, htdL, hLe, _, hLcovQ, hLsz⟩ := hloop (p.length - (m' + 1) + 1) (Nat.le_refl _)
        refine ⟨envL, htdL, hPe.trans hLe, fun off hoff => ?_, ?_⟩
        · rw [hdrop]; exact hLcovQ off (by omega)
        · have hlm : (p.length - (m' + 1) + 1) * 6 ≤ (p.length + 1) * 6 :=
            Nat.mul_le_mul_right 6 (by omega)
          have hstep : m' * (p.length + 1) * 6 + (p.length + 1) * 6 =
              (m' + 1) * (p.length + 1) * 6 := by ring
          omega
  obtain ⟨envM, htdM, h2M, hMcov, hMsz⟩ := hrow p.length (Nat.le_refl _)
  obtain ⟨iRoot, hiRoot⟩ := hMcov 0 (Nat.zero_le _)
  have hiRoot' : htdM.idx p k = some iRoot := by simpa using hiRoot
  refine ⟨envM, htdM, iRoot, he02.trans h2M, hiRoot', ?_⟩
  have h1sz : env1.size = env.size + (ENDTForm.or A B).size + 1 := env.push_size _ hABp hABe
  have h2sz : env2.size = env1.size + A.size + 1 := env1.push_size _ hAp hAe1
  simp only [ENDTForm.size] at h1sz
  have hquad : 6 * (p.length + 1) ^ 2 = p.length * (p.length + 1) * 6 + 6 * (p.length + 1) := by ring
  omega

/-- Explicit `p = []`, `k ≠ 0` base case of `Proposition 6.8 (1)–(4)` (handling both `k ≥ 1`
and `k < 0`, where `t^ε_k ↔ 0` and `[A t^ε_k (A ∨ B)] ↔ A`). -/
theorem posBuf_prop68_nil_ne_zero {n : Nat} {env : PosENDTExtEnv n}
    (ht : HasThresh n env) {A B : ENDTForm n} (htd : HasThreshDec n env A B)
    (b : PosELNDTBuf n env) {iA : Nat}
    (hA : b.seqAt iA = some ⟨[A], [A]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true)
    {k : Int} (hk : k ≠ 0) {iT iD : Nat}
    (hT : ht.idx [] k = some iT) (hD : htd.idx [] k = some iD) :
    ∃ (b' : PosELNDTBuf n env) (j1 j2 j3 j4 : Nat),
      b.Extends b' ∧
      b'.seqAt j1 = some ⟨[.ext iD], [.ext iT, A]⟩ ∧
      b'.seqAt j2 = some ⟨[.ext iD], [A, B]⟩ ∧
      b'.seqAt j3 = some ⟨[A], [.ext iD]⟩ ∧
      b'.seqAt j4 = some ⟨[.ext iT, B], [.ext iD]⟩ ∧
      b'.size ≤ b.size + 20 * (A.size + B.size + 1) := by
  have hdT := ht.def_nil_ne k iT hk hT
  have hdD := htd.def_nil_ne k iD hk hD
  have hiT := ht.idx_lt hT; have hiD := htd.idx_lt hD
  have hwf1 : posSeqWF env ⟨[.ext iD], [.ext iT, A]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hiT, hAp, hAe]
  obtain ⟨b1, j1, h1e, h1s, h1z⟩ := posBuf_push_extL b ⟨[.ext iD], [.ext iT, A]⟩ hA hdD hwf1
    List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf2 : posSeqWF env ⟨[.ext iD], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hAp, hBp, hAe, hBe]
  obtain ⟨b2, j2, h2e, h2s, h2z⟩ := posBuf_push_extL b1 ⟨[.ext iD], [A, B]⟩ (h1e _ _ hA) hdD hwf2
    List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf3 : posSeqWF env ⟨[A], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hAp, hAe]
  obtain ⟨b3, j3, h3e, h3s, h3z⟩ := posBuf_push_extR b2 ⟨[A], [.ext iD]⟩ ((h1e.trans h2e) _ _ hA)
    hdD hwf3 List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf4a : posSeqWF env ⟨[.const false, B], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hBp, hBe]
  obtain ⟨b4, j4a, h4e, h4s, h4z⟩ := posBuf_push_axFalse b3 _ hwf4a List.mem_cons_self
  have hwf4 : posSeqWF env ⟨[.ext iT, B], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiT, hiD, hBp, hBe]
  obtain ⟨b5, j4, h5e, h5s, h5z⟩ := posBuf_push_extL b4 ⟨[.ext iT, B], [.ext iD]⟩ h4s hdT hwf4
    List.mem_cons_self
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => h)
  refine ⟨b5, j1, j2, j3, j4, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))),
    (h2e.trans (h3e.trans (h4e.trans h5e))) _ _ h1s,
    (h3e.trans (h4e.trans h5e)) _ _ h2s, (h4e.trans h5e) _ _ h3s, h5s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h1z h2z h3z h4z h5z
  omega

/-- Helper: `p = []`, `k = 0` base case of `Proposition 6.8 (1)–(4)`. -/
private theorem posBuf_prop68_nil_zero {n : Nat} {env : PosENDTExtEnv n}
    (ht : HasThresh n env) {A B : ENDTForm n} (htd : HasThreshDec n env A B)
    (b : PosELNDTBuf n env) {iA iB : Nat}
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true)
    {iT iD : Nat} (hT : ht.idx [] 0 = some iT) (hD : htd.idx [] 0 = some iD) :
    ∃ (b' : PosELNDTBuf n env) (j1 j2 j3 j4 : Nat),
      b.Extends b' ∧
      b'.seqAt j1 = some ⟨[.ext iD], [.ext iT, A]⟩ ∧
      b'.seqAt j2 = some ⟨[.ext iD], [A, B]⟩ ∧
      b'.seqAt j3 = some ⟨[A], [.ext iD]⟩ ∧
      b'.seqAt j4 = some ⟨[.ext iT, B], [.ext iD]⟩ ∧
      b'.size ≤ b.size + 25 * (A.size + B.size + 1) := by
  have hdT := ht.def_nil_zero iT hT
  have hdD := htd.def_nil_zero iD hD
  have hiT := ht.idx_lt hT; have hiD := htd.idx_lt hD
  have hwf1a : posSeqWF env ⟨[], [.const true]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
  obtain ⟨b1, j1a, h1e, h1s, h1z⟩ := posBuf_push_axTrue b _ hwf1a List.mem_cons_self
  have hwf1 : posSeqWF env ⟨[.ext iD], [.ext iT, A]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hiT, hAp, hAe]
  obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posBuf_push_extR b1 ⟨[.ext iD], [.ext iT, A]⟩ h1s hdT hwf1
    List.mem_cons_self (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf2a : posSeqWF env ⟨[.or A B], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hAp, hBp, hAe, hBe]
  obtain ⟨b3, j2a, h3e, h3s, h3z⟩ := posBuf_push_orL b2 A B ⟨[.or A B], [A, B]⟩
    ((h1e.trans h2e) _ _ hA) ((h1e.trans h2e) _ _ hB) hwf2a List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf2 : posSeqWF env ⟨[.ext iD], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hAp, hBp, hAe, hBe]
  obtain ⟨b4, j2, h4e, h4s, h4z⟩ := posBuf_push_extL b3 ⟨[.ext iD], [A, B]⟩ h3s hdD hwf2
    List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  have hwf3a : posSeqWF env ⟨[A], [.or A B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hAp, hBp, hAe, hBe]
  obtain ⟨b5, j3a, h5e, h5s, h5z⟩ := posBuf_push_orR b4 A B ⟨[A], [.or A B]⟩
    ((h1e.trans (h2e.trans (h3e.trans h4e))) _ _ hA) hwf3a List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf3 : posSeqWF env ⟨[A], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hAp, hAe]
  obtain ⟨b6, j3, h6e, h6s, h6z⟩ := posBuf_push_extR b5 ⟨[A], [.ext iD]⟩ h5s hdD hwf3
    List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf4a : posSeqWF env ⟨[.ext iT, B], [.or A B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiT, hAp, hBp, hAe, hBe]
  obtain ⟨b7, j4a, h7e, h7s, h7z⟩ := posBuf_push_orR b6 A B ⟨[.ext iT, B], [.or A B]⟩
    ((h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e))))) _ _ hB) hwf4a
    List.mem_cons_self
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf4 : posSeqWF env ⟨[.ext iT, B], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiT, hiD, hBp, hBe]
  obtain ⟨b8, j4, h8e, h8s, h8z⟩ := posBuf_push_extR b7 ⟨[.ext iT, B], [.ext iD]⟩ h7s hdD hwf4
    List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  refine ⟨b8, j1, j2, j3, j4,
    h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e)))))),
    (h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e))))) _ _ h2s,
    (h5e.trans (h6e.trans (h7e.trans h8e))) _ _ h4s, (h7e.trans h8e) _ _ h6s, h8s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h1z h2z h3z h4z h5z h6z h7z h8z
  omega

/-- Helper: inductive cell step of `Proposition 6.8 (1)–(4)` from `r` to `q :: r` using
`posBuf_lift_pdec_ext` for (1) and (4) and direct `pdecL`/`pdecR` + `extL`/`extR` for (2) and (3). -/
private theorem posBuf_prop68_cons_cell {n : Nat} {env : PosENDTExtEnv n}
    (ht : HasThresh n env) {A B : ENDTForm n} (htd : HasThreshDec n env A B)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (q : Fin n) (r : List (Fin n)) (j : Int)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true)
    {iT iD : Nat} (hT : ht.idx (q :: r) j = some iT) (hD : htd.idx (q :: r) j = some iD)
    (hprev : ∀ j' : Int, j' = j ∨ j' = j - 1 →
      ∀ t d, ht.idx r j' = some t → htd.idx r j' = some d →
        (∃ idx, b.seqAt idx = some ⟨[.ext d], [.ext t, A]⟩) ∧
        (∃ idx, b.seqAt idx = some ⟨[.ext d], [A, B]⟩) ∧
        (∃ idx, b.seqAt idx = some ⟨[A], [.ext d]⟩) ∧
        (∃ idx, b.seqAt idx = some ⟨[.ext t, B], [.ext d]⟩)) :
    ∃ (b' : PosELNDTBuf n env) (j1 j2 j3 j4 : Nat),
      b.Extends b' ∧
      b'.seqAt j1 = some ⟨[.ext iD], [.ext iT, A]⟩ ∧
      b'.seqAt j2 = some ⟨[.ext iD], [A, B]⟩ ∧
      b'.seqAt j3 = some ⟨[A], [.ext iD]⟩ ∧
      b'.seqAt j4 = some ⟨[.ext iT, B], [.ext iD]⟩ ∧
      b'.size ≤ b.size + 160 * (A.size + B.size + 1) := by
  obtain ⟨t₀, t₁, ht0, ht1, hdT⟩ := ht.def_cons q r j iT hT
  obtain ⟨d₀, d₁, hd0, hd1, hdD⟩ := htd.def_cons q r j iD hD
  obtain ⟨⟨k10, hk10⟩, ⟨k20, hk20⟩, ⟨k30, hk30⟩, ⟨k40, hk40⟩⟩ :=
    hprev j (Or.inl rfl) t₀ d₀ ht0 hd0
  obtain ⟨⟨k11, hk11⟩, ⟨k21, hk21⟩, ⟨k31, hk31⟩, ⟨k41, hk41⟩⟩ :=
    hprev (j - 1) (Or.inr rfl) t₁ d₁ ht1 hd1
  have ht0l := ht.idx_lt ht0; have ht1l := ht.idx_lt ht1
  have hd0l := htd.idx_lt hd0; have hd1l := htd.idx_lt hd1
  have hiD := htd.idx_lt hD
  obtain ⟨b1, j1, h1e, h1s, h1z⟩ := posBuf_lift_pdec_ext b hExt [] [A] q hk10 hk11 hdD hdT
    (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hAp)
    (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hAe)
    hd0l hd1l ht0l ht1l
  let PD := pdecForm (.ext d₀) q (.ext d₁)
  have hPDp : isPosENDT PD = true := isPosENDT_pdecForm q rfl rfl
  have hPDe : PD.extVarsLt env.env.defs.length = true :=
    extVarsLt_pdecForm q (by simp [ENDTForm.extVarsLt, hd0l]) (by simp [ENDTForm.extVarsLt, hd1l])
  have hwf2a : posSeqWF env ⟨[PD], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, hPDp, hPDe, hAp, hBp, hAe, hBe]
  obtain ⟨b2, j2a, h2e, h2s, h2z⟩ := posBuf_push_pdecL b1 (.ext d₀) (.ext d₁) q ⟨[PD], [A, B]⟩
    (h1e _ _ hk20) (h1e _ _ hk21) hwf2a List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  have hwf2 : posSeqWF env ⟨[.ext iD], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiD, hAp, hBp, hAe, hBe]
  obtain ⟨b3, j2, h3e, h3s, h3z⟩ := posBuf_push_extL b2 ⟨[.ext iD], [A, B]⟩ h2s hdD hwf2
    List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  have hwf3a : posSeqWF env ⟨[A], [PD]⟩ = true := posSeqWF_pair hAp hPDp hAe hPDe
  obtain ⟨b4, j3a, h4e, h4s, h4z⟩ := posBuf_push_pdecR b3 (.ext d₀) (.ext d₁) q ⟨[A], [PD]⟩
    ((h1e.trans (h2e.trans h3e)) _ _ hk30) ((h1e.trans (h2e.trans h3e)) _ _ hk31) hwf3a
    List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun _ h => h)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf3 : posSeqWF env ⟨[A], [.ext iD]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hAp, hAe, hiD]
  obtain ⟨b5, j3, h5e, h5s, h5z⟩ := posBuf_push_extR b4 ⟨[A], [.ext iD]⟩ h4s hdD hwf3
    List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have h05 : b.Extends b5 := h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))
  obtain ⟨b6, j4, h6e, h6s, h6z⟩ := posBuf_lift_pdec_ext b5 (hExt.of_extends h05) [B] [] q
    (h05 _ _ hk40) (h05 _ _ hk41) hdT hdD
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hBp)
    (fun _ h => by cases h)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hBe)
    (fun _ h => by cases h)
    ht0l ht1l hd0l hd1l
  refine ⟨b6, j1, j2, j3, j4, h05.trans h6e,
    (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))) _ _ h1s,
    (h4e.trans (h5e.trans h6e)) _ _ h3s, h6e _ _ h5s, h6s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    PD, pdecForm, ENDTForm.size] at h1z h2z h3z h4z h5z h6z
  omega

/-- **Proposition 6.8 (Das–Delkos 2025 — Truth Conditions for Threshold Decisions):**
Given `ht.idx p k = some iT`, `htd.idx p k = some iD`, and identities `A ⊢ A` and `B ⊢ B` in `b`,
derives all four sequents in polynomial DAG size `≤ 180 * (p.length + 1) ^ 2 * (A.size + B.size + 1)`:
(1) `[A t^p_k (A ∨ B)] ⊢ A, t^p_k`,
(2) `[A t^p_k (A ∨ B)] ⊢ A, B`,
(3) `A ⊢ [A t^p_k (A ∨ B)]`,
(4) `t^p_k, B ⊢ [A t^p_k (A ∨ B)]`. -/
theorem posBuf_prop68 {n : Nat} {env : PosENDTExtEnv n}
    (ht : HasThresh n env) {A B : ENDTForm n} (htd : HasThreshDec n env A B)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) {iA iB : Nat}
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true)
    (p : List (Fin n)) (k : Int) {iT iD : Nat}
    (hT : ht.idx p k = some iT) (hD : htd.idx p k = some iD) :
    ∃ (b' : PosELNDTBuf n env) (j1 j2 j3 j4 : Nat),
      b.Extends b' ∧
      b'.seqAt j1 = some ⟨[.ext iD], [A, .ext iT]⟩ ∧
      b'.seqAt j2 = some ⟨[.ext iD], [A, B]⟩ ∧
      b'.seqAt j3 = some ⟨[A], [.ext iD]⟩ ∧
      b'.seqAt j4 = some ⟨[.ext iT, B], [.ext iD]⟩ ∧
      b'.size ≤ b.size + 180 * (p.length + 1) ^ 2 * (A.size + B.size + 1) := by
  let S := A.size + B.size + 1
  have hrow : ∀ m : Nat, m ≤ p.length →
      ∃ b1 : PosELNDTBuf n env,
        b.Extends b1 ∧
        (∀ off : Nat, off ≤ p.length - m →
          ∀ t d, ht.idx (p.drop (p.length - m)) (k - (off : Int)) = some t →
            htd.idx (p.drop (p.length - m)) (k - (off : Int)) = some d →
            (∃ idx, b1.seqAt idx = some ⟨[.ext d], [.ext t, A]⟩) ∧
            (∃ idx, b1.seqAt idx = some ⟨[.ext d], [A, B]⟩) ∧
            (∃ idx, b1.seqAt idx = some ⟨[A], [.ext d]⟩) ∧
            (∃ idx, b1.seqAt idx = some ⟨[.ext t, B], [.ext d]⟩)) ∧
        b1.size ≤ b.size + (m + 1) * (p.length + 1) * (160 * S) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        have hloop : ∀ lim : Nat, lim ≤ p.length + 1 →
            ∃ b1 : PosELNDTBuf n env,
              b.Extends b1 ∧
              (∀ off : Nat, off < lim →
                ∀ t d, ht.idx [] (k - (off : Int)) = some t →
                  htd.idx [] (k - (off : Int)) = some d →
                  (∃ idx, b1.seqAt idx = some ⟨[.ext d], [.ext t, A]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[.ext d], [A, B]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[A], [.ext d]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[.ext t, B], [.ext d]⟩)) ∧
              b1.size ≤ b.size + lim * (160 * S) := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b, PosELNDTBuf.Extends.refl b, (fun _ h => by omega), by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              have hstep_le : b1.size ≤ b.size + (s + 1) * (160 * S) :=
                Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ s)) _)
              cases ht_s : ht.idx [] (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off hoff t d hts hds => ?_, hstep_le⟩
                  by_cases htop : off = s
                  · subst htop; rw [ht_s] at hts; cases hts
                  · exact h1c off (by omega) t d hts hds
              | some t =>
              cases hd_s : htd.idx [] (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off hoff t' d' hts hds => ?_, hstep_le⟩
                  by_cases htop : off = s
                  · subst htop; rw [hd_s] at hds; cases hds
                  · exact h1c off (by omega) t' d' hts hds
              | some d =>
                  by_cases hk0 : k - (s : Int) = 0
                  · rw [hk0] at ht_s hd_s
                    obtain ⟨b2, j1, j2, j3, j4, h2e, hs1, hs2, hs3, hs4, h2z⟩ :=
                      posBuf_prop68_nil_zero ht htd b1 (h1e _ _ hA) (h1e _ _ hB)
                        hAp hBp hAe hBe ht_s hd_s
                    refine ⟨b2, h1e.trans h2e, fun off hoff t' d' hts hds => ?_, ?_⟩
                    · by_cases htop : off = s
                      · subst htop; rw [hk0, ht_s, Option.some.injEq] at hts
                        rw [hk0, hd_s, Option.some.injEq] at hds
                        subst hts; subst hds; exact ⟨⟨j1, hs1⟩, ⟨j2, hs2⟩, ⟨j3, hs3⟩, ⟨j4, hs4⟩⟩
                      · obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ :=
                          h1c off (by omega) t' d' hts hds
                        exact ⟨⟨a1, h2e _ _ ha1⟩, ⟨a2, h2e _ _ ha2⟩,
                          ⟨a3, h2e _ _ ha3⟩, ⟨a4, h2e _ _ ha4⟩⟩
                    · have hadd : (s + 1) * (160 * S) = s * (160 * S) + 160 * S := by ring
                      dsimp only [S] at hadd h1z ⊢; omega
                  · obtain ⟨b2, j1, j2, j3, j4, h2e, hs1, hs2, hs3, hs4, h2z⟩ :=
                      posBuf_prop68_nil_ne_zero ht htd b1 (h1e _ _ hA)
                        hAp hBp hAe hBe hk0 ht_s hd_s
                    refine ⟨b2, h1e.trans h2e, fun off hoff t' d' hts hds => ?_, ?_⟩
                    · by_cases htop : off = s
                      · subst htop; rw [ht_s, Option.some.injEq] at hts
                        rw [hd_s, Option.some.injEq] at hds
                        subst hts; subst hds; exact ⟨⟨j1, hs1⟩, ⟨j2, hs2⟩, ⟨j3, hs3⟩, ⟨j4, hs4⟩⟩
                      · obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ :=
                          h1c off (by omega) t' d' hts hds
                        exact ⟨⟨a1, h2e _ _ ha1⟩, ⟨a2, h2e _ _ ha2⟩,
                          ⟨a3, h2e _ _ ha3⟩, ⟨a4, h2e _ _ ha4⟩⟩
                    · have hadd : (s + 1) * (160 * S) = s * (160 * S) + 160 * S := by ring
                      dsimp only [S] at hadd h1z ⊢; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (p.length + 1) (Nat.le_refl _)
        refine ⟨b1, h1e, fun off hoff t d hts hds => ?_, by simpa using h1z⟩
        rw [hdrop] at hts hds; exact h1c off (by omega) t d hts hds
    | succ m' ih =>
        intro hm
        obtain ⟨b0, h0e, h0c, h0z⟩ := ih (Nat.le_of_succ_le hm)
        have hlt : p.length - (m' + 1) < p.length := by omega
        have hidx : p.length - (m' + 1) + 1 = p.length - m' := by
          rw [Nat.sub_add_eq]; exact Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hm))
        set q := p[p.length - (m' + 1)]
        set r := p.drop (p.length - m')
        have hdrop : p.drop (p.length - (m' + 1)) = q :: r := by
          have hstep := List.drop_eq_getElem_cons hlt
          simpa [q, r, hidx] using hstep
        have hloop : ∀ lim : Nat, lim ≤ p.length - (m' + 1) + 1 →
            ∃ b1 : PosELNDTBuf n env,
              b0.Extends b1 ∧
              (∀ off : Nat, off < lim →
                ∀ t d, ht.idx (q :: r) (k - (off : Int)) = some t →
                  htd.idx (q :: r) (k - (off : Int)) = some d →
                  (∃ idx, b1.seqAt idx = some ⟨[.ext d], [.ext t, A]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[.ext d], [A, B]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[A], [.ext d]⟩) ∧
                  (∃ idx, b1.seqAt idx = some ⟨[.ext t, B], [.ext d]⟩)) ∧
              b1.size ≤ b0.size + lim * (160 * S) := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b0, PosELNDTBuf.Extends.refl b0, (fun _ h => by omega), by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              have hstep_le : b1.size ≤ b0.size + (s + 1) * (160 * S) :=
                Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ s)) _)
              cases ht_s : ht.idx (q :: r) (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off hoff t d hts hds => ?_, hstep_le⟩
                  by_cases htop : off = s
                  · subst htop; rw [ht_s] at hts; cases hts
                  · exact h1c off (by omega) t d hts hds
              | some t =>
              cases hd_s : htd.idx (q :: r) (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off hoff t' d' hts hds => ?_, hstep_le⟩
                  by_cases htop : off = s
                  · subst htop; rw [hd_s] at hds; cases hds
                  · exact h1c off (by omega) t' d' hts hds
              | some d =>
                  have hprev : ∀ j' : Int, j' = k - (s : Int) ∨ j' = k - (s : Int) - 1 →
                      ∀ t' d', ht.idx r j' = some t' → htd.idx r j' = some d' →
                        (∃ idx, b1.seqAt idx = some ⟨[.ext d'], [.ext t', A]⟩) ∧
                        (∃ idx, b1.seqAt idx = some ⟨[.ext d'], [A, B]⟩) ∧
                        (∃ idx, b1.seqAt idx = some ⟨[A], [.ext d']⟩) ∧
                        (∃ idx, b1.seqAt idx = some ⟨[.ext t', B], [.ext d']⟩) := by
                    intro j' hj' t' d' ht' hd'
                    rcases hj' with rfl | rfl
                    · obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ :=
                        h0c s (by omega) t' d' ht' hd'
                      exact ⟨⟨a1, h1e _ _ ha1⟩, ⟨a2, h1e _ _ ha2⟩,
                        ⟨a3, h1e _ _ ha3⟩, ⟨a4, h1e _ _ ha4⟩⟩
                    · have hsub : k - (s : Int) - 1 = k - ((s + 1 : Nat) : Int) := by omega
                      rw [hsub] at ht' hd'
                      obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ :=
                        h0c (s + 1) (by omega) t' d' ht' hd'
                      exact ⟨⟨a1, h1e _ _ ha1⟩, ⟨a2, h1e _ _ ha2⟩,
                        ⟨a3, h1e _ _ ha3⟩, ⟨a4, h1e _ _ ha4⟩⟩
                  obtain ⟨b2, j1, j2, j3, j4, h2e, hs1, hs2, hs3, hs4, h2z⟩ :=
                    posBuf_prop68_cons_cell ht htd b1 (hExt.of_extends (h0e.trans h1e)) q r
                      (k - (s : Int)) hAp hBp hAe hBe ht_s hd_s hprev
                  refine ⟨b2, h1e.trans h2e, fun off hoff t' d' hts hds => ?_, ?_⟩
                  · by_cases htop : off = s
                    · subst htop; rw [ht_s, Option.some.injEq] at hts
                      rw [hd_s, Option.some.injEq] at hds
                      subst hts; subst hds; exact ⟨⟨j1, hs1⟩, ⟨j2, hs2⟩, ⟨j3, hs3⟩, ⟨j4, hs4⟩⟩
                    · obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ :=
                        h1c off (by omega) t' d' hts hds
                      exact ⟨⟨a1, h2e _ _ ha1⟩, ⟨a2, h2e _ _ ha2⟩,
                        ⟨a3, h2e _ _ ha3⟩, ⟨a4, h2e _ _ ha4⟩⟩
                  · have hadd : (s + 1) * (160 * S) = s * (160 * S) + 160 * S := by ring
                    dsimp only [S] at hadd h1z ⊢; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (p.length - (m' + 1) + 1) (Nat.le_refl _)
        refine ⟨b1, h0e.trans h1e, fun off hoff t d hts hds => ?_, ?_⟩
        · rw [hdrop] at hts hds; exact h1c off (by omega) t d hts hds
        · have hlm : (p.length - (m' + 1) + 1) * (160 * S) ≤ (p.length + 1) * (160 * S) :=
            Nat.mul_le_mul_right _ (by omega)
          have hstep : (m' + 1) * (p.length + 1) * (160 * S) + (p.length + 1) * (160 * S) =
              (m' + 1 + 1) * (p.length + 1) * (160 * S) := by ring
          omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hrow p.length (Nat.le_refl _)
  have hT0 : ht.idx (p.drop (p.length - p.length)) (k - ((0 : Nat) : Int)) = some iT := by
    simpa using hT
  have hD0 : htd.idx (p.drop (p.length - p.length)) (k - ((0 : Nat) : Int)) = some iD := by
    simpa using hD
  obtain ⟨⟨j1a, h1a⟩, ⟨j2, h2⟩, ⟨j3, h3⟩, ⟨j4, h4⟩⟩ := h1c 0 (Nat.zero_le _) iT iD hT0 hD0
  have hwf1 : posSeqWF env ⟨[.ext iD], [A, .ext iT]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, htd.idx_lt hD,
      ht.idx_lt hT, hAp, hAe]
  obtain ⟨b2, j1, h2e, hs1, h2z⟩ := posBuf_push_struct b1 ⟨[.ext iD], [A, .ext iT]⟩ h1a hwf1
    (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self)
  refine ⟨b2, j1, j2, j3, j4, h1e.trans h2e, hs1, h2e _ _ h2, h2e _ _ h3, h2e _ _ h4, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h2z
  have hsq : (p.length + 1) * (p.length + 1) * (160 * S) + (A.size + 3) ≤
      180 * (p.length + 1) ^ 2 * S := by
    have h1 : 1 ≤ (p.length + 1) ^ 2 := by
      have hr : (p.length + 1) ^ 2 = p.length ^ 2 + 2 * p.length + 1 := by ring
      omega
    have h2 : A.size + 3 ≤ 20 * S := by simp only [S]; omega
    nlinarith only [h1, h2]
  dsimp only [S] at h1z hsq
  omega


end PNP.PositiveThreshDecCore
