/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23RoundlessCoverAndNPCore

/-!
# Roundless Shared-Memory Complexity Dichotomy (Waldburger 2023, Section 3)

Completes the `Figure 3` roundless complexity dichotomy from:
- Nicolas Waldburger, *"Checking Presence Reachability Properties on Parameterized Shared-Memory
  Systems"*, *48th MFCS 2023*, LIPIcs Vol. 272, Art. 88 (`doi:10.4230/LIPIcs.MFCS.2023.88`);
  extended version `arXiv:2306.17476v2` (Section 3, Appendices A.3.3, A.4, A.5).

This module has zero `Mathlib` imports and imports strictly from
`PNP.Waldburger23RoundlessCoverAndNPCore` (and transitively `PNP.Waldburger23SharedMemoryCore`).

## Main Contents

1. **Proposition 11(c) (`Section 1`):** `CVP -> dim = 1` uninitialized `COVER` (`Figure 5`,
   `pCVP_cover_iff`).
2. **Proposition 12 (`Section 2`):** `Lemma A.3` (`rl_lemma_A3_iff`), repaired `Lemma A.4` for
   non-empty runs (`rl_lemma_A4_nonempty`), repaired `Algorithm 2` (`alg2DNFPRP_iff`), and
   concrete witnesses refuting all three bugs of the published `Algorithm 2`.
3. **Proposition 13 (`Section 3`):** `3-SAT ->` uninitialized `TARGET` (`Figure 6`,
   `pSAT_target_iff`, using an explicit trigger register).
-/

set_option autoImplicit false

namespace PNP.Waldburger23RoundlessDichotomyTheorem

open PNP.Waldburger23SharedMemoryCore
open PNP.Waldburger23RoundlessCoverAndNPCore
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Proposition 11(c) (`CVP -> dim = 1` Uninitialized `COVER`, Figure 5) -/

section Proposition11CVP

/-- Gate kinds of an acyclic Boolean circuit (`CVP`, `Appendix A.3.3`). -/
inductive GateKind (n : Nat) where
  -- Constant Boolean input wire.
  | inp (val : Bool)
  -- Negation gate `¬i`.
  | gNot (i : Fin n)
  -- Conjunction gate `i1 ∧ i2`.
  | gAnd (i1 i2 : Fin n)
  -- Disjunction gate `i1 ∨ i2`.
  | gOr (i1 i2 : Fin n)
  deriving DecidableEq, Repr

/-- Topologically ordered acyclic Boolean circuit (`i.val < g.val` for every gate input). -/
structure BoolCircuit where
  -- Number of gates/wires `|V|`.
  numGates : Nat
  -- Gate definition at each index `g : Fin numGates`.
  gates : Fin numGates → GateKind numGates
  -- Acyclicity: every gate input has strictly smaller index.
  acyclic : ∀ g : Fin numGates, match gates g with
    | .inp _ => True
    | .gNot i => i.val < g.val
    | .gAnd i1 i2 => i1.val < g.val ∧ i2.val < g.val
    | .gOr i1 i2 => i1.val < g.val ∧ i2.val < g.val

/-- Evaluate gate `g` of an acyclic `BoolCircuit` by well-founded recursion on `g.val`. -/
def evalCircuit (C : BoolCircuit) (g : Fin C.numGates) : Bool :=
  match h : C.gates g with
  | .inp b => b
  | .gNot i =>
    have : i.val < g.val := by have := C.acyclic g; simp [h] at this; exact this
    !(evalCircuit C i)
  | .gAnd i1 i2 =>
    have h12 : i1.val < g.val ∧ i2.val < g.val := by have := C.acyclic g; simp [h] at this; exact this
    have : i1.val < g.val := h12.1; have : i2.val < g.val := h12.2
    evalCircuit C i1 && evalCircuit C i2
  | .gOr i1 i2 =>
    have h12 : i1.val < g.val ∧ i2.val < g.val := by have := C.acyclic g; simp [h] at this; exact this
    have : i1.val < g.val := h12.1; have : i2.val < g.val := h12.2
    evalCircuit C i1 || evalCircuit C i2
termination_by g.val

private theorem evalCircuit_inp (C : BoolCircuit) (g : Fin C.numGates) (b : Bool)
    (h : C.gates g = .inp b) : evalCircuit C g = b := by rw [evalCircuit]; split <;> simp_all

private theorem evalCircuit_not (C : BoolCircuit) (g i : Fin C.numGates)
    (h : C.gates g = .gNot i) : evalCircuit C g = !(evalCircuit C i) := by rw [evalCircuit]; split <;> simp_all

private theorem evalCircuit_and (C : BoolCircuit) (g i1 i2 : Fin C.numGates)
    (h : C.gates g = .gAnd i1 i2) : evalCircuit C g = (evalCircuit C i1 && evalCircuit C i2) := by
  rw [evalCircuit]; split <;> simp_all

private theorem evalCircuit_or (C : BoolCircuit) (g i1 i2 : Fin C.numGates)
    (h : C.gates g = .gOr i1 i2) : evalCircuit C g = (evalCircuit C i1 || evalCircuit C i2) := by
  rw [evalCircuit]; split <;> simp_all

/-- Symbol `v = b` in `pCVP` (`1 + 2 * g + (if b then 1 else 0)`). -/
def cvpSym (n : Nat) (g : Fin n) (b : Bool) : Fin (1 + 2 * n) :=
  ⟨1 + 2 * g.val + if b then 1 else 0, by have := g.isLt; split <;> omega⟩

/-- `Figure 5` reduction `P_CVP` from `CVP` to `dim = 1` uninitialized `COVER` (`Prop. 11`). -/
def pCVP (C : BoolCircuit) (out : Fin C.numGates) (want : Bool) : RLProtocol :=
  let n := C.numGates; let nSt := 2 + 3 * n; let r0 : Fin 1 := ⟨0, by omega⟩
  let qI : Fin nSt := ⟨0, by omega⟩; let qF : Fin nSt := ⟨1, by omega⟩
  let qA (g : Fin n) : Fin nSt := ⟨2 + 3 * g.val, by have := g.isLt; omega⟩
  let qB (g : Fin n) : Fin nSt := ⟨2 + 3 * g.val + 1, by have := g.isLt; omega⟩
  let qC (g : Fin n) : Fin nSt := ⟨2 + 3 * g.val + 2, by have := g.isLt; omega⟩
  let gateTrans (g : Fin n) : List (RLTransition nSt 1 (1 + 2 * n)) :=
    match C.gates g with
    | .inp b => [⟨qI, .write r0 (cvpSym n g b), qI⟩]
    | .gNot i => [⟨qI, .read r0 (cvpSym n i false), qA g⟩, ⟨qA g, .write r0 (cvpSym n g true), qI⟩,
        ⟨qI, .read r0 (cvpSym n i true), qB g⟩, ⟨qB g, .write r0 (cvpSym n g false), qI⟩]
    | .gAnd i1 i2 => [⟨qI, .read r0 (cvpSym n i1 false), qB g⟩, ⟨qI, .read r0 (cvpSym n i1 true), qC g⟩,
        ⟨qC g, .read r0 (cvpSym n i2 false), qB g⟩, ⟨qC g, .read r0 (cvpSym n i2 true), qA g⟩,
        ⟨qB g, .write r0 (cvpSym n g false), qI⟩, ⟨qA g, .write r0 (cvpSym n g true), qI⟩]
    | .gOr i1 i2 => [⟨qI, .read r0 (cvpSym n i1 true), qA g⟩, ⟨qI, .read r0 (cvpSym n i1 false), qC g⟩,
        ⟨qC g, .read r0 (cvpSym n i2 true), qA g⟩, ⟨qC g, .read r0 (cvpSym n i2 false), qB g⟩,
        ⟨qA g, .write r0 (cvpSym n g true), qI⟩, ⟨qB g, .write r0 (cvpSym n g false), qI⟩]
  { numStates := nSt, dim := 1, numData := 1 + 2 * n, d0 := ⟨0, by omega⟩
    initState := fun q => decide (q = qI)
    trans := ⟨qI, .read r0 (cvpSym n out want), qF⟩ :: (List.finRange n).flatMap gateTrans }

/-- Target state `qf` of `pCVP`. -/
def pCVP_qf (C : BoolCircuit) (out : Fin C.numGates) (want : Bool) : Fin (pCVP C out want).numStates :=
  ⟨1, by dsimp [pCVP]; omega⟩

/-- `pCVP` is strictly uninitialized (`d_0` is never read). -/
theorem pCVP_uninit (C : BoolCircuit) (out : Fin C.numGates) (want : Bool) :
    (pCVP C out want).Uninitialized := by
  intro δ hδ r hread; dsimp only [pCVP] at hδ
  rcases List.mem_cons.1 hδ with rfl | hmem
  · injection hread with _ hv
    have := congrArg Fin.val hv; simp only [pCVP, cvpSym] at this; split at this <;> omega
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.1 hmem
    cases hgate : C.gates g with
    | inp b =>
      rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
      · cases hread
      · cases hg
    | gNot i =>
      rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
      · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
      · rcases List.mem_cons.1 hg with rfl | hg
        · cases hread
        · rcases List.mem_cons.1 hg with rfl | hg
          · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
          · rcases List.mem_cons.1 hg with rfl | hg
            · cases hread
            · cases hg
    | gAnd i1 i2 =>
      rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
      · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
      · rcases List.mem_cons.1 hg with rfl | hg
        · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
        · rcases List.mem_cons.1 hg with rfl | hg
          · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
          · rcases List.mem_cons.1 hg with rfl | hg
            · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
            · rcases List.mem_cons.1 hg with rfl | hg
              · cases hread
              · rcases List.mem_cons.1 hg with rfl | hg
                · cases hread
                · cases hg
    | gOr i1 i2 =>
      rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
      · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
      · rcases List.mem_cons.1 hg with rfl | hg
        · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
        · rcases List.mem_cons.1 hg with rfl | hg
          · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
          · rcases List.mem_cons.1 hg with rfl | hg
            · injection hread with _ hv; have := congrArg Fin.val hv; simp [pCVP, cvpSym] at this
            · rcases List.mem_cons.1 hg with rfl | hg
              · cases hread
              · rcases List.mem_cons.1 hg with rfl | hg
                · cases hread
                · cases hg

private theorem cvpSym_inj {n : Nat} {g₁ g₂ : Fin n} {b₁ b₂ : Bool}
    (h : cvpSym n g₁ b₁ = cvpSym n g₂ b₂) : g₁ = g₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h; simp only [cvpSym] at hv
  cases b₁ <;> cases b₂ <;> simp at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- **Proposition 11(c) (`CVP -> dim = 1` uninitialized `COVER`, `Figure 5`).** -/
theorem pCVP_cover_iff (C : BoolCircuit) (out : Fin C.numGates) (want : Bool) :
    RLCover (pCVP C out want) (pCVP_qf C out want) ↔ evalCircuit C out = want := by
  let P := pCVP C out want; let n := C.numGates; let r0 : Fin P.dim := ⟨0, by dsimp [P, pCVP]; omega⟩
  let qI : Fin P.numStates := ⟨0, by dsimp [P, pCVP]; omega⟩; let qF : Fin P.numStates := pCVP_qf C out want
  let qA (g : Fin n) : Fin P.numStates := ⟨2 + 3 * g.val, by simp [P, pCVP]; have := g.isLt; omega⟩
  let qB (g : Fin n) : Fin P.numStates := ⟨2 + 3 * g.val + 1, by simp [P, pCVP]; have := g.isLt; omega⟩
  let qC (g : Fin n) : Fin P.numStates := ⟨2 + 3 * g.val + 2, by simp [P, pCVP]; have := g.isLt; omega⟩
  constructor
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, hqf⟩
    let validSym (d : Fin (1 + 2 * n)) : Prop := d = P.d0 ∨ ∃ g : Fin n, d = cvpSym n g (evalCircuit C g)
    let validSt (q : Fin P.numStates) : Prop :=
      q = qI ∨ (q = qF ∧ evalCircuit C out = want) ∨ (∃ g, q = qA g ∧ evalCircuit C g = true) ∨
      (∃ g, q = qB g ∧ evalCircuit C g = false) ∨
      (∃ g, q = qC g ∧ match C.gates g with
        | .gAnd i1 _ => evalCircuit C i1 = true | .gOr i1 _ => evalCircuit C i1 = false | _ => False)
    have hqA_ex : ∀ g, validSt (qA g) → evalCircuit C g = true := fun g hv => by
      rcases hv with h | ⟨h, _⟩ | ⟨g', h, he⟩ | ⟨g', h, _⟩ | ⟨g', h, _⟩ <;>
        (have hv := congrArg Fin.val h; simp only [qI, qF, pCVP_qf, qA, qB, qC] at hv)
      all_goals try omega
      have : g' = g := Fin.ext (by omega); exact this ▸ he
    have hqB_ex : ∀ g, validSt (qB g) → evalCircuit C g = false := fun g hv => by
      rcases hv with h | ⟨h, _⟩ | ⟨g', h, _⟩ | ⟨g', h, he⟩ | ⟨g', h, _⟩ <;>
        (have hv := congrArg Fin.val h; simp only [qI, qF, pCVP_qf, qA, qB, qC] at hv)
      all_goals try omega
      have : g' = g := Fin.ext (by omega); exact this ▸ he
    have hqC_ex : ∀ g, validSt (qC g) → match C.gates g with
        | .gAnd i1 _ => evalCircuit C i1 = true | .gOr i1 _ => evalCircuit C i1 = false | _ => False := fun g hv => by
      rcases hv with h | ⟨h, _⟩ | ⟨g', h, _⟩ | ⟨g', h, _⟩ | ⟨g', h, he⟩ <;>
        (have hv := congrArg Fin.val h; simp only [qI, qF, pCVP_qf, qA, qB, qC] at hv)
      all_goals try omega
      have : g' = g := Fin.ext (by omega); exact this ▸ he
    have hinv : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
        (∀ q, σ.st q = true → validSt q) → validSym (σ.data r0) →
        sysExecValid (rlAllowed P) σ ρ → ∀ q, (sysRunFrom σ ρ).st q = true → validSt q := by
      intro σ ρ; induction ρ generalizing σ with
      | nil => intro hs _ _ q hq; exact hs q hq
      | cons e rest ih =>
        intro hs hds hv; rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
        have hsrcV := hs δ.src (by rw [← hmv] at hsrc; exact hsrc)
        have hrok : ∀ g bv, σ.data r0 = cvpSym n g bv → evalCircuit C g = bv := fun g bv heq => by
          rcases hds with hd0 | ⟨g', hg'⟩
          · rw [hd0] at heq; have := congrArg Fin.val heq; simp only [P, pCVP, cvpSym] at this; split at this <;> omega
          · rw [hg'] at heq; obtain ⟨hgg, hbb⟩ := cvpSym_inj heq; subst hgg; exact hbb
        have hdstV : validSt δ.dst ∧ validSym ((sysApplyStep σ mv b).data r0) := by
          dsimp only [P, pCVP] at hδ
          rcases List.mem_cons.1 hδ with rfl | hmem
          · exact ⟨Or.inr (Or.inl ⟨rfl, hrok out want (by rw [← hmv] at hact; exact hact)⟩),
              by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
          · obtain ⟨g, _, hg⟩ := List.mem_flatMap.1 hmem
            cases hgate : C.gates g with
            | inp bv =>
              rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
              · have hev := evalCircuit_inp C g bv hgate
                exact ⟨Or.inl rfl, Or.inr ⟨g, by
                  rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hev]; exact fnUpdate_same _ _ _⟩⟩
              · cases hg
            | gNot i =>
              have hev := evalCircuit_not C g i hgate
              rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
              · exact ⟨Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                  simp [hev, hrok i false (by rw [← hmv] at hact; exact hact)]⟩)),
                  by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
              · rcases List.mem_cons.1 hg with rfl | hg
                · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                    rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqA_ex g hsrcV]
                    exact fnUpdate_same _ _ _⟩⟩
                · rcases List.mem_cons.1 hg with rfl | hg
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                      simp [hev, hrok i true (by rw [← hmv] at hact; exact hact)]⟩))),
                      by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                  · rcases List.mem_cons.1 hg with rfl | hg
                    · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                        rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqB_ex g hsrcV]
                        exact fnUpdate_same _ _ _⟩⟩
                    · cases hg
            | gAnd i1 i2 =>
              have hev := evalCircuit_and C g i1 i2 hgate
              rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                  simp [hev, hrok i1 false (by rw [← hmv] at hact; exact hact)]⟩))),
                  by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
              · rcases List.mem_cons.1 hg with rfl | hg
                · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨g, rfl, by
                    simp [hgate, hrok i1 true (by rw [← hmv] at hact; exact hact)]⟩))),
                    by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                · rcases List.mem_cons.1 hg with rfl | hg
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                      simp [hev, hrok i2 false (by rw [← hmv] at hact; exact hact)]⟩))),
                      by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                  · rcases List.mem_cons.1 hg with rfl | hg
                    · have hi1 : evalCircuit C i1 = true := by simpa [hgate] using hqC_ex g hsrcV
                      exact ⟨Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                        simp [hev, hi1, hrok i2 true (by rw [← hmv] at hact; exact hact)]⟩)),
                        by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                    · rcases List.mem_cons.1 hg with rfl | hg
                      · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                          rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqB_ex g hsrcV]
                          exact fnUpdate_same _ _ _⟩⟩
                      · rcases List.mem_cons.1 hg with rfl | hg
                        · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                            rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqA_ex g hsrcV]
                            exact fnUpdate_same _ _ _⟩⟩
                        · cases hg
            | gOr i1 i2 =>
              have hev := evalCircuit_or C g i1 i2 hgate
              rw [hgate] at hg; rcases List.mem_cons.1 hg with rfl | hg
              · exact ⟨Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                  simp [hev, hrok i1 true (by rw [← hmv] at hact; exact hact)]⟩)),
                  by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
              · rcases List.mem_cons.1 hg with rfl | hg
                · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨g, rfl, by
                    simp [hgate, hrok i1 false (by rw [← hmv] at hact; exact hact)]⟩))),
                    by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                · rcases List.mem_cons.1 hg with rfl | hg
                  · exact ⟨Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                      simp [hev, hrok i2 true (by rw [← hmv] at hact; exact hact)]⟩)),
                      by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                  · rcases List.mem_cons.1 hg with rfl | hg
                    · have hi1 : evalCircuit C i1 = false := by simpa [hgate] using hqC_ex g hsrcV
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl, by
                        simp [hev, hi1, hrok i2 false (by rw [← hmv] at hact; exact hact)]⟩))),
                        by simpa [sysApplyStep, ← hmv, RLTransition.toMove] using hds⟩
                    · rcases List.mem_cons.1 hg with rfl | hg
                      · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                          rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqA_ex g hsrcV]
                          exact fnUpdate_same _ _ _⟩⟩
                      · rcases List.mem_cons.1 hg with rfl | hg
                        · exact ⟨Or.inl rfl, Or.inr ⟨g, by
                            rw [← hmv]; simp only [sysApplyStep, RLTransition.toMove, hqB_ex g hsrcV]
                            exact fnUpdate_same _ _ _⟩⟩
                        · cases hg
        apply ih (sysApplyStep σ mv b)
        · intro q hq; simp only [sysApplyStep] at hq
          by_cases hqd : q = mv.dst
          · subst hqd; rw [← hmv]; exact hdstV.1
          · simp only [hqd, ↓reduceIte] at hq
            cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hs q hq
        · exact hdstV.2
        · exact hvrest
    have hF := hinv σ₀ ρ (fun q hq => Or.inl (of_decide_eq_true (hinit.2.1 q hq)))
      (Or.inl (hinit.2.2 r0)) hval qF (hrun.symm ▸ hqf)
    rcases hF with h | ⟨_, hr⟩ | ⟨g, h, _⟩ | ⟨g, h, _⟩ | ⟨g, h, _⟩
    · have := congrArg Fin.val h; simp [qF, pCVP_qf, qI] at this
    · exact hr
    · have := congrArg Fin.val h; simp [qF, pCVP_qf, qA] at this; omega
    · have := congrArg Fin.val h; simp [qF, pCVP_qf, qB] at this
    · have := congrArg Fin.val h; simp [qF, pCVP_qf, qC] at this
  · intro hevOut; rw [uninitCoverSat_iff P (pCVP_uninit C out want) qF]
    have hinfl : ∀ S (q : Fin P.numStates), S q = true → uninitStep P S q = true :=
      fun S q hq => by simp [uninitStep, hq]
    have hfix : uninitStep P (uninitCoverSat P) = uninitCoverSat P :=
      boolFun_repeat_fixpoint (uninitStep P) hinfl P.initState
    have hinitS : uninitCoverSat P qI = true :=
      boolFun_repeat_mono_init (uninitStep P) hinfl P.initState P.numStates qI (by simp [P, pCVP, qI])
    have hrc : ∀ q1 q2 d, uninitCoverSat P q1 = true →
        (⟨q1, .read r0 d, q2⟩ : RLTransition P.numStates P.dim P.numData) ∈ P.trans →
        (∃ δw ∈ P.trans, uninitCoverSat P δw.src = true ∧ δw.act = .write r0 d) →
        uninitCoverSat P q2 = true := by
      intro q1 q2 d hq1 hδ ⟨δw, hδw, hsw, hww⟩
      rw [← hfix]; simp only [uninitStep, Bool.or_eq_true, List.any_eq_true]; right
      exact ⟨⟨q1, .read r0 d, q2⟩, hδ, by
        simp only [hq1, decide_true, Bool.true_and, List.any_eq_true]; exact ⟨δw, hδw, by simp [hsw, hww]⟩⟩
    have hmemG : ∀ g (δ : RLTransition P.numStates P.dim P.numData),
        δ ∈ ((match C.gates g with
          | .inp b => [⟨qI, .write r0 (cvpSym n g b), qI⟩]
          | .gNot i => [⟨qI, .read r0 (cvpSym n i false), qA g⟩, ⟨qA g, .write r0 (cvpSym n g true), qI⟩,
              ⟨qI, .read r0 (cvpSym n i true), qB g⟩, ⟨qB g, .write r0 (cvpSym n g false), qI⟩]
          | .gAnd i1 i2 => [⟨qI, .read r0 (cvpSym n i1 false), qB g⟩, ⟨qI, .read r0 (cvpSym n i1 true), qC g⟩,
              ⟨qC g, .read r0 (cvpSym n i2 false), qB g⟩, ⟨qC g, .read r0 (cvpSym n i2 true), qA g⟩,
              ⟨qB g, .write r0 (cvpSym n g false), qI⟩, ⟨qA g, .write r0 (cvpSym n g true), qI⟩]
          | .gOr i1 i2 => [⟨qI, .read r0 (cvpSym n i1 true), qA g⟩, ⟨qI, .read r0 (cvpSym n i1 false), qC g⟩,
              ⟨qC g, .read r0 (cvpSym n i2 true), qA g⟩, ⟨qC g, .read r0 (cvpSym n i2 false), qB g⟩,
              ⟨qA g, .write r0 (cvpSym n g true), qI⟩, ⟨qB g, .write r0 (cvpSym n g false), qI⟩]) :
          List (RLTransition P.numStates P.dim P.numData)) →
        δ ∈ P.trans := fun g δ h => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, h⟩)
    have hgw : ∀ B (g : Fin n), g.val ≤ B →
        ∃ δw ∈ P.trans, uninitCoverSat P δw.src = true ∧ δw.act = .write r0 (cvpSym n g (evalCircuit C g)) := by
      intro B; induction B with
      | zero =>
        intro g hg; have hac := C.acyclic g
        cases hgate : C.gates g with
        | inp b =>
          have hev := evalCircuit_inp C g b hgate
          exact ⟨⟨qI, .write r0 (cvpSym n g b), qI⟩, hmemG g _ (by simp [hgate]), hinitS, by simp [hev]⟩
        | gNot _ => simp [hgate] at hac; omega
        | gAnd _ _ => simp [hgate] at hac; omega
        | gOr _ _ => simp [hgate] at hac; omega
      | succ B ih =>
        intro g hg; have hac := C.acyclic g
        cases hgate : C.gates g with
        | inp b =>
          have hev := evalCircuit_inp C g b hgate
          exact ⟨⟨qI, .write r0 (cvpSym n g b), qI⟩, hmemG g _ (by simp [hgate]), hinitS, by simp [hev]⟩
        | gNot i =>
          simp [hgate] at hac; have hiW := ih i (by omega)
          have hev := evalCircuit_not C g i hgate
          cases hi : evalCircuit C i <;> rw [hi] at hiW
          · exact ⟨⟨qA g, .write r0 (cvpSym n g true), qI⟩, hmemG g _ (by simp [hgate]),
              hrc qI (qA g) _ hinitS (hmemG g _ (by simp [hgate])) hiW, by simp [hev, hi]⟩
          · exact ⟨⟨qB g, .write r0 (cvpSym n g false), qI⟩, hmemG g _ (by simp [hgate]),
              hrc qI (qB g) _ hinitS (hmemG g _ (by simp [hgate])) hiW, by simp [hev, hi]⟩
        | gAnd i1 i2 =>
          simp [hgate] at hac; have h1W := ih i1 (by omega); have h2W := ih i2 (by omega)
          have hev := evalCircuit_and C g i1 i2 hgate
          cases h1 : evalCircuit C i1 <;> rw [h1] at h1W
          · exact ⟨⟨qB g, .write r0 (cvpSym n g false), qI⟩, hmemG g _ (by simp [hgate]),
              hrc qI (qB g) _ hinitS (hmemG g _ (by simp [hgate])) h1W, by simp [hev, h1]⟩
          · have hqC := hrc qI (qC g) _ hinitS (hmemG g _ (by simp [hgate])) h1W
            cases h2 : evalCircuit C i2 <;> rw [h2] at h2W
            · exact ⟨⟨qB g, .write r0 (cvpSym n g false), qI⟩, hmemG g _ (by simp [hgate]),
                hrc (qC g) (qB g) _ hqC (hmemG g _ (by simp [hgate])) h2W, by simp [hev, h1, h2]⟩
            · exact ⟨⟨qA g, .write r0 (cvpSym n g true), qI⟩, hmemG g _ (by simp [hgate]),
                hrc (qC g) (qA g) _ hqC (hmemG g _ (by simp [hgate])) h2W, by simp [hev, h1, h2]⟩
        | gOr i1 i2 =>
          simp [hgate] at hac; have h1W := ih i1 (by omega); have h2W := ih i2 (by omega)
          have hev := evalCircuit_or C g i1 i2 hgate
          cases h1 : evalCircuit C i1 <;> rw [h1] at h1W
          · have hqC := hrc qI (qC g) _ hinitS (hmemG g _ (by simp [hgate])) h1W
            cases h2 : evalCircuit C i2 <;> rw [h2] at h2W
            · exact ⟨⟨qB g, .write r0 (cvpSym n g false), qI⟩, hmemG g _ (by simp [hgate]),
                hrc (qC g) (qB g) _ hqC (hmemG g _ (by simp [hgate])) h2W, by simp [hev, h1, h2]⟩
            · exact ⟨⟨qA g, .write r0 (cvpSym n g true), qI⟩, hmemG g _ (by simp [hgate]),
                hrc (qC g) (qA g) _ hqC (hmemG g _ (by simp [hgate])) h2W, by simp [hev, h1, h2]⟩
          · exact ⟨⟨qA g, .write r0 (cvpSym n g true), qI⟩, hmemG g _ (by simp [hgate]),
              hrc qI (qA g) _ hinitS (hmemG g _ (by simp [hgate])) h1W, by simp [hev, h1]⟩
    have ho := hgw out.val out (Nat.le_refl _); rw [hevOut] at ho
    exact hrc qI qF _ hinitS List.mem_cons_self ho

end Proposition11CVP

/-! ## Section 2: Proposition 12 (`DNF-PRP` for `dim = 1` in `PTIME`, Repaired `Algorithm 2`) -/

section Proposition12

/-- Single step of `read(d_0)`-reachability closure for `dim = 1` (`Lemma A.3`). -/
def readD0Step (P : RLProtocol) (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  fun q => S q || P.trans.any (fun δ => S δ.src && decide (δ.dst = q) &&
    match δ.act with | .read _ v => decide (v = P.d0) | .write _ _ => false)

/-- `read(d_0)`-reachability closure `Q_0'` (`Lemma A.3`). -/
def readD0Reach (P : RLProtocol) : Fin P.numStates → Bool :=
  Nat.repeat (readD0Step P) P.numStates P.initState

/-- **Lemma A.3 Reduction (`dim = 1` initialized -> uninitialized).** -/
def toUninitDim1 (P : RLProtocol) : RLProtocol where
  numStates := P.numStates
  dim := P.dim
  numData := P.numData
  d0 := P.d0
  initState := readD0Reach P
  trans := P.trans.filter (fun δ =>
    match δ.act with | .read _ v => decide (v ≠ P.d0) | .write _ _ => true)

/-- `toUninitDim1 P` is strictly uninitialized. -/
theorem toUninitDim1_uninit (P : RLProtocol) : (toUninitDim1 P).Uninitialized :=
  fun δ hδ r hra => by have h := (List.mem_filter.1 hδ).2; simp [toUninitDim1, hra] at h

/-- `toUninitDim1 P` preserves well-formedness. -/
theorem toUninitDim1_wf (P : RLProtocol) (hwf : P.WellFormed) : (toUninitDim1 P).WellFormed :=
  fun δ hδ => hwf δ (List.mem_filter.1 hδ).1

private theorem readD0Step_infl (P : RLProtocol) (S : Fin P.numStates → Bool) (q : Fin P.numStates)
    (hq : S q = true) : readD0Step P S q = true := by simp [readD0Step, hq]

/-- **Lemma A.3 (`dim = 1` initialized <-> uninitialized `PRP` equivalence).** -/
theorem rl_lemma_A3_iff (P : RLProtocol) (hdim : P.dim = 1) (hwf : P.WellFormed)
    (φ : RLPresenceFormula P.numStates P.dim P.numData) :
    RLPRP P φ ↔ RLPRP (toUninitDim1 P) φ := by
  have hrEq : ∀ r1 r2 : Fin P.dim, r1 = r2 := fun r1 r2 => Fin.ext (by have := r1.isLt; have := r2.isLt; omega)
  have hfix : readD0Step P (readD0Reach P) = readD0Reach P :=
    boolFun_repeat_fixpoint (readD0Step P) (readD0Step_infl P) P.initState
  constructor
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, hsat⟩
    have hsplit : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
        σ.NonEmpty → (∀ q, σ.st q = true → readD0Reach P q = true) → (∀ r, σ.data r = P.d0) →
        sysExecValid (rlAllowed P) σ ρ →
        ∃ σ₁ ρs, RLAbstractInit (toUninitDim1 P) σ₁ ∧
          RLAbstractExec (toUninitDim1 P) σ₁ ρs (sysRunFrom σ ρ) := by
      intro σ ρ; induction ρ generalizing σ with
      | nil => intro hne hs hd _; exact ⟨σ, [], ⟨hne, hs, hd⟩, trivial, rfl⟩
      | cons e rest ih =>
        intro hne hs hd hv; rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
        cases ha : δ.act with
        | read r v =>
          have hv0 : v = P.d0 := by
            rw [← hmv] at hact; simp only [RLTransition.toMove, ha] at hact; exact hact.symm.trans (hd r)
          subst hv0
          have hdstR : readD0Reach P δ.dst = true := by
            rw [← hfix]; simp only [readD0Step, Bool.or_eq_true, List.any_eq_true]; right
            exact ⟨δ, hδ, by simp [hs δ.src (by rw [← hmv] at hsrc; exact hsrc), ha]⟩
          exact ih (sysApplyStep σ mv b) (sysApplyStep_nonEmpty σ mv b)
            (fun q hq => by
              simp only [sysApplyStep] at hq
              by_cases hqd : q = mv.dst
              · subst hqd; rw [← hmv]; exact hdstR
              · simp only [hqd, ↓reduceIte] at hq
                cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hs q hq)
            (fun r' => by simp [sysApplyStep, ← hmv, RLTransition.toMove, ha, hd r']) hvrest
        | write r v =>
          have hrestU : ∀ τ (ρ' : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
              (∀ r', τ.data r' ≠ P.d0) → sysExecValid (rlAllowed P) τ ρ' →
              sysExecValid (rlAllowed (toUninitDim1 P)) τ ρ' := by
            intro τ ρ'; induction ρ' generalizing τ with
            | nil => intro _ _; trivial
            | cons e' r' ih' =>
              intro hneD hv'; obtain ⟨δ', hδ', hmv'⟩ := hv'.1.1
              have hm' : δ' ∈ (toUninitDim1 P).trans := List.mem_filter.2 ⟨hδ', by
                cases ha' : δ'.act with
                | write _ _ => rfl
                | read rr vr =>
                  have h1 := hv'.1.2.2; rw [← hmv'] at h1; simp only [RLTransition.toMove, ha'] at h1
                  exact decide_eq_true (h1 ▸ hneD rr)⟩
              refine ⟨⟨⟨δ', hm', hmv'⟩, hv'.1.2.1, hv'.1.2.2⟩, ih' _ (fun r'' => ?_) hv'.2⟩
              exact wellFormed_never_d0 hwf
                (show sysExecValid (rlAllowed P) τ [e'] from ⟨hv'.1, trivial⟩) r'' (hneD r'')
          have hneA : ∀ r', (sysApplyStep σ mv b).data r' ≠ P.d0 := fun r' => by
            have := hrEq r' r; subst this; simp [sysApplyStep, ← hmv, RLTransition.toMove, ha, hwf δ hδ r' v ha]
          exact ⟨σ, (mv, b) :: rest, ⟨hne, hs, hd⟩,
            ⟨⟨⟨δ, List.mem_filter.2 ⟨hδ, by simp [ha]⟩, hmv⟩, hsrc, hact⟩, hrestU _ rest hneA hvrest⟩, rfl⟩
    obtain ⟨σ₁, ρs, hi1, hr1⟩ := hsplit σ₀ ρ hinit.1
      (fun q hq =>
        boolFun_repeat_mono_init (readD0Step P) (readD0Step_infl P) P.initState P.numStates q (hinit.2.1 q hq))
      hinit.2.2 hval
    exact ⟨σ₁, ρs, σf, hi1, ⟨hr1.1, hr1.2.trans hrun⟩, hsat⟩
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, hsat⟩
    have hsingle : ∀ k q, Nat.repeat (readD0Step P) k P.initState q = true →
        ∃ q0 ρq, P.initState q0 = true ∧
          RLAbstractExec P ⟨fun x => decide (x = q0), fun _ => P.d0⟩ ρq ⟨fun x => decide (x = q), fun _ => P.d0⟩ := by
      intro k; induction k with
      | zero => intro q hq; exact ⟨q, [], hq, trivial, rfl⟩
      | succ k ih =>
        intro q hq; change readD0Step P _ q = true at hq
        simp only [readD0Step, Bool.or_eq_true, List.any_eq_true] at hq
        rcases hq with hs | ⟨δ, hδ, hcond⟩
        · exact ih q hs
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hsrc, rfl⟩, haC⟩
          cases ha : δ.act with
          | write _ _ => rw [ha] at haC; cases haC
          | read r v =>
            rw [ha, decide_eq_true_eq] at haC; subst haC
            obtain ⟨q0, ρq, hq0, hrq⟩ := ih δ.src hsrc
            have hst : RLAbstractExec P ⟨fun x => decide (x = δ.src), fun _ => P.d0⟩ [(δ.toMove, true)]
                ⟨fun x => decide (x = δ.dst), fun _ => P.d0⟩ :=
              ⟨⟨⟨⟨δ, hδ, rfl⟩, by simp [RLTransition.toMove], by simp [RLTransition.toMove, ha]⟩, trivial⟩,
                AbstractCfg.ext (fun x => by
                  simp only [sysRunFrom, sysApplyStep, RLTransition.toMove, Bool.true_and]
                  by_cases hxd : x = δ.dst
                  · simp [hxd]
                  · by_cases hxs : x = δ.src <;> simp [hxd, hxs])
                  (fun _ => by simp [sysRunFrom, sysApplyStep, RLTransition.toMove, ha])⟩
            exact ⟨q0, ρq ++ [(δ.toMove, true)], hq0, hrq.append hst⟩
    have hcombine : ∀ (l : List (Fin P.numStates)), l ≠ [] → (∀ q ∈ l, readD0Reach P q = true) →
        ∃ S0 : Fin P.numStates → Bool, (∃ q0, S0 q0 = true) ∧ (∀ q, S0 q = true → P.initState q = true) ∧
          ∃ ρpre, RLAbstractExec P ⟨S0, fun _ => P.d0⟩ ρpre ⟨fun x => decide (x ∈ l), fun _ => P.d0⟩ := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons x xs ih =>
        intro _ hall; obtain ⟨q0, ρx, hq0, hrx⟩ := hsingle P.numStates x (hall x List.mem_cons_self)
        cases xs with
        | nil =>
          exact ⟨fun q => decide (q = q0), ⟨q0, by simp⟩,
            fun q hq => by rw [decide_eq_true_eq] at hq; exact hq ▸ hq0,
            ρx, hrx.1, hrx.2.trans (AbstractCfg.ext (fun _ => by simp) (fun _ => rfl))⟩
        | cons y ys =>
          obtain ⟨S1, ⟨q1, hq1⟩, hsub1, ρ1, hr1⟩ := ih (by simp) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          let K1 (q : Fin P.numStates) : Bool := decide (q = q0)
          let K2 (q : Fin P.numStates) : Bool := decide (q ∈ y :: ys)
          obtain ⟨hv1', hr1'⟩ := sysMimicKeeping_correct K1 hr1.1
          obtain ⟨hv2', hr2'⟩ := sysMimicKeeping_correct K2 hrx.1
          have hmid : (⟨fun q => decide (q ∈ y :: ys), fun _ => P.d0⟩ :
              RLAbstractCfg P.numStates P.dim P.numData).unionSt K1 =
              (⟨fun q => decide (q = q0), fun _ => P.d0⟩ : RLAbstractCfg P.numStates P.dim P.numData).unionSt K2 :=
            AbstractCfg.ext (fun _ => by simp [AbstractCfg.unionSt, K1, K2, Bool.or_comm]) (fun _ => rfl)
          exact ⟨fun q => S1 q || K1 q, ⟨q1, by simp [hq1]⟩, fun q hq => by
              simp only [Bool.or_eq_true, K1, decide_eq_true_eq] at hq
              rcases hq with h | rfl; exact hsub1 q h; exact hq0,
            sysMimicKeeping K1 ρ1 ++ sysMimicKeeping K2 ρx,
            AbstractExec.append ⟨hv1', hr1'.trans (by rw [hr1.2, hmid])⟩
              ⟨hv2', hr2'.trans (by
                rw [hrx.2]; exact AbstractCfg.ext (fun _ => by simp [AbstractCfg.unionSt, K2]) (fun _ => rfl))⟩⟩
    let qs : List (Fin P.numStates) := (List.finRange P.numStates).filter σ₀.st
    have hqsNe : qs ≠ [] := fun hnil => by
      obtain ⟨q, hq⟩ := hinit.1; have hm : q ∈ qs := List.mem_filter.2 ⟨List.mem_finRange q, hq⟩
      rw [hnil] at hm; cases hm
    obtain ⟨S0, hne0, hsub0, ρpre, hrPre⟩ := hcombine qs hqsNe (fun q hq => hinit.2.1 q (List.mem_filter.1 hq).2)
    have hσ0Eq : (⟨fun x => decide (x ∈ qs), fun _ => P.d0⟩ : RLAbstractCfg P.numStates P.dim P.numData) = σ₀ :=
      AbstractCfg.ext (fun q => by
        cases hq : σ₀.st q
        · simp only [decide_eq_false_iff_not]; intro hm
          have h2 := (List.mem_filter.1 hm).2; rw [hq] at h2; cases h2
        · simp only [decide_eq_true_eq]; exact List.mem_filter.2 ⟨List.mem_finRange q, hq⟩)
        (fun r => (hinit.2.2 r).symm)
    have hliftP : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
        sysExecValid (rlAllowed (toUninitDim1 P)) σ ρ → sysExecValid (rlAllowed P) σ ρ := by
      intro σ ρ; induction ρ generalizing σ with
      | nil => intro _; trivial
      | cons e rest ih =>
        intro hv; obtain ⟨δ, hδ, hmv⟩ := hv.1.1
        exact ⟨⟨⟨δ, (List.mem_filter.1 hδ).1, hmv⟩, hv.1.2.1, hv.1.2.2⟩, ih _ hv.2⟩
    let ρ' : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool) := ρ
    exact ⟨⟨S0, fun _ => P.d0⟩, ρpre ++ ρ', σf, ⟨hne0, hsub0, fun _ => rfl⟩,
      AbstractExec.append ⟨hrPre.1, hrPre.2.trans hσ0Eq⟩ ⟨hliftP _ _ hval, hrun⟩, hsat⟩

/-- **Repaired Lemma A.4 (Non-Empty `dim = 1` Uninitialized Decomposition).** -/
theorem rl_lemma_A4_nonempty (P : RLProtocol) (hdim : P.dim = 1) (hun : P.Uninitialized)
    {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hinit : RLAbstractInit P σ₀) (hrun : RLAbstractExec P σ₀ ρ σf) (hne : ρ ≠ []) :
    ∃ (S : Fin P.numStates → Bool),
      RLAbstractExec P σ₀ (sysNonDesert ρ) ⟨S, σf.data⟩ ∧
      (∀ q, σ₀.st q = true → S q = true) ∧
      (∀ i : Fin ρ.length, S (ρ[i]).1.dst = true) ∧
      (∀ d_any : Fin P.dim → Fin P.numData, RLAbstractExec P ⟨S, d_any⟩ ρ σf) := by
  have hrEq : ∀ r1 r2 : Fin P.dim, r1 = r2 := fun r1 r2 => Fin.ext (by have := r1.isLt; have := r2.isLt; omega)
  obtain ⟨hvnd, _, hkeep0, hdNd⟩ := sysNonDesert_sim (σ₁ := σ₀) (σ₂ := σ₀) (fun _ h => h) rfl hrun.1
  let S := (sysRunFrom σ₀ (sysNonDesert ρ)).st
  have hSdst : ∀ i : Fin ρ.length, S (ρ[i]).1.dst = true := fun i => sysNonDesert_dst_final hrun.1 i
  refine ⟨S, ⟨hvnd, AbstractCfg.ext (fun _ => rfl) (fun r => by rw [hdNd, hrun.2])⟩, hkeep0, hSdst, fun d_any => ?_⟩
  cases ρ with
  | nil => exact absurd rfl hne
  | cons e rest =>
    rcases e with ⟨mv0, b0⟩; rcases hrun.1 with ⟨⟨⟨δ0, hδ0, hmv0⟩, hsrc0, hact0⟩, hvrest⟩
    cases ha0 : δ0.act with
    | read r v =>
      rw [← hmv0] at hact0; simp only [RLTransition.toMove, ha0] at hact0
      exact False.elim (hun δ0 hδ0 r ((hact0.symm.trans (hinit.2.2 r)) ▸ ha0))
    | write r v =>
      have hd1 : (sysApplyStep ⟨S, d_any⟩ mv0 b0).data = (sysApplyStep σ₀ mv0 b0).data := funext fun r' => by
        have := hrEq r' r; subst this; simp [sysApplyStep, ← hmv0, RLTransition.toMove, ha0]
      have hst1 : ∀ q, (sysApplyStep σ₀ mv0 b0).st q = true → (sysApplyStep ⟨S, d_any⟩ mv0 b0).st q = true := by
        intro q hq; simp only [sysApplyStep] at hq ⊢
        by_cases hqd : q = mv0.dst
        · simp [hqd]
        · simp only [hqd, ↓reduceIte] at hq ⊢
          cases hdb : (b0 && decide (q = mv0.src)) <;> simp [hdb] at hq ⊢; exact hkeep0 q hq
      obtain ⟨hvR, hsubR, hdR⟩ := sysExec_mono_same_data hst1 hd1.symm hvrest
      refine ⟨⟨⟨⟨δ0, hδ0, hmv0⟩, hkeep0 _ hsrc0, by simp [← hmv0, RLTransition.toMove, ha0]⟩, hvR⟩,
        AbstractCfg.ext (fun q => ?_)
          (fun r' => (congrArg (fun d => d r') hdR).trans (congrArg (fun c => c.data r') hrun.2))⟩
      cases hfq : σf.st q with
      | true => exact hsubR q (hrun.2.symm ▸ hfq)
      | false =>
        have hstayF : ∀ τ (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
            τ.st q = false → (∀ e' ∈ l, e'.1.dst ≠ q) → (sysRunFrom τ l).st q = false := by
          intro τ l; induction l generalizing τ with
          | nil => intro h _; exact h
          | cons e' r' ih' =>
            intro h hneD; apply ih' _ _ (fun x hx => hneD x (List.mem_cons_of_mem _ hx))
            simp only [sysApplyStep, Ne.symm (hneD e' List.mem_cons_self), ↓reduceIte]
            cases (e'.2 && decide (q = e'.1.src)) <;> simp [h]
        cases hSq : S q with
        | false =>
          apply hstayF ⟨S, d_any⟩ ((mv0, b0) :: rest) hSq
          intro e' he' hdst; obtain ⟨idx, hlt, hidx⟩ := List.getElem_of_mem he'
          have h1 : S ((mv0, b0) :: rest)[idx].1.dst = true := hSdst ⟨idx, hlt⟩
          rw [hidx, hdst, hSq] at h1; cases h1
        | true =>
          have hexPop : ∃ a ≤ ((mv0, b0) :: rest).length, (sysStateAt σ₀ ((mv0, b0) :: rest) a).st q = true := by
            by_cases hq0 : σ₀.st q = true
            · exact ⟨0, Nat.zero_le _, hq0⟩
            · have hfind : ∀ τ (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
                  τ.st q = false → (sysRunFrom τ (sysNonDesert l)).st q = true →
                  ∃ i : Fin l.length, (l[i]).1.dst = q := by
                intro τ l; induction l generalizing τ with
                | nil => intro hf ht; simp [sysNonDesert, sysRunFrom, hf] at ht
                | cons e' r' ih' =>
                  intro hf ht; by_cases hd : e'.1.dst = q
                  · exact ⟨⟨0, by simp⟩, hd⟩
                  · obtain ⟨j, hj⟩ := ih' _ (by simp [sysApplyStep, Ne.symm hd, hf]) ht
                    exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
              obtain ⟨i, hi⟩ := hfind σ₀ _ (by cases h : σ₀.st q <;> simp_all) hSq
              refine ⟨i.val + 1, i.isLt, ?_⟩
              have hi' : ((mv0, b0) :: rest)[i.val].1.dst = q := hi
              unfold sysStateAt; rw [List.take_succ_eq_append_getElem i.isLt, sysRunFrom_append]
              simp [sysRunFrom, sysApplyStep, hi']
          obtain ⟨k, hkb, hks, hkd, hka, _⟩ := sys_last_desert_of_false σ₀ ((mv0, b0) :: rest) q
            hexPop (by simpa [hrun.2] using hfq)
          have hkb' : ((mv0, b0) :: rest)[k.val].2 = true := hkb
          have hks' : ((mv0, b0) :: rest)[k.val].1.src = q := hks
          have hkd' : ((mv0, b0) :: rest)[k.val].1.dst ≠ q := hkd
          conv => lhs; rw [list_split_at ((mv0, b0) :: rest) k]
          rw [sysRunFrom_append, sysRunFrom]
          apply hstayF _ _ (by simp [sysApplyStep, Ne.symm hkd', hkb', hks'])
          intro e' he'; obtain ⟨idx, hlt', hidx⟩ := List.getElem_of_mem he'
          rw [List.length_drop] at hlt'
          have hlt : k.val + 1 + idx < ((mv0, b0) :: rest).length := by omega
          rw [← hidx, List.getElem_drop]
          exact hka ⟨k.val + 1 + idx, hlt⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self k.val) (Nat.le_add_right _ _))

/-- Positive state requirements `Q_+(C)` of a clause `C`. -/
def clauseQPlus {n d m : Nat} (C : RLClause n d m) : Fin n → Bool :=
  fun q => C.any (fun l => l.pos && decide (l.atom = .populated q))

/-- Negative state requirements `Q_-(C)` of a clause `C`. -/
def clauseQMinus {n d m : Nat} (C : RLClause n d m) : Fin n → Bool :=
  fun q => C.any (fun l => !l.pos && decide (l.atom = .populated q))

/-- Allowed register values `D_ok(C)` for `dim = 1`. -/
def clauseDok {n d m : Nat} (hdim : d = 1) (C : RLClause n d m) : Fin m → Bool :=
  let r0 : Fin d := ⟨0, by omega⟩
  fun v => C.all (fun l => match l.atom with
    | .populated _ => true
    | .contains r v' => if r = r0 then if l.pos then decide (v = v') else decide (v ≠ v') else true)

/-- Disjointness check `Q_+(C) ∩ Q_-(C) = ∅` (`[Waldburger23-E2]` Bug 2 fix). -/
def clauseDisjoint {n d m : Nat} (C : RLClause n d m) : Bool :=
  !(List.finRange n).any (fun q => clauseQPlus C q && clauseQMinus C q)

/-- Exact characterization of `evalRLClause` via `Q_+`, `Q_-`, `D_ok`, and disjointness (`dim = 1`). -/
theorem evalRLClause_iff_dim1 {n d m : Nat} (hdim : d = 1)
    (σ : RLAbstractCfg n d m) (C : RLClause n d m) :
    evalRLClause σ C = true ↔
    clauseDisjoint C = true ∧ (∀ q, clauseQPlus C q = true → σ.st q = true) ∧
    (∀ q, clauseQMinus C q = true → σ.st q = false) ∧ clauseDok hdim C (σ.data ⟨0, by omega⟩) = true := by
  have hrEq : ∀ r : Fin d, r = ⟨0, by omega⟩ := fun r => Fin.ext (by have := r.isLt; omega)
  constructor
  · intro hs; have hall := List.all_eq_true.1 hs
    have hqp : ∀ q, clauseQPlus C q = true → σ.st q = true := fun q hq => by
      obtain ⟨l, hl, hc⟩ := List.any_eq_true.1 hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simpa [evalRLLiteral, hc.1, hc.2, evalRLAtom] using hall l hl
    have hqm : ∀ q, clauseQMinus C q = true → σ.st q = false := fun q hq => by
      obtain ⟨l, hl, hc⟩ := List.any_eq_true.1 hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      simpa [evalRLLiteral, hc.1, hc.2, evalRLAtom] using hall l hl
    have hdisj : clauseDisjoint C = true := by
      unfold clauseDisjoint; rw [Bool.not_eq_true', List.any_eq_false]; intro q _
      cases hp : clauseQPlus C q
      · simp
      · cases hm : clauseQMinus C q
        · simp
        · have h1 := hqp q hp; rw [hqm q hm] at h1; cases h1
    refine ⟨hdisj, hqp, hqm, List.all_eq_true.2 fun l hl => ?_⟩
    cases ha : l.atom with
    | populated _ => rfl
    | contains r v' =>
      have hr0 := hrEq r; subst hr0; have h1 := hall l hl
      cases hp : l.pos <;> simp [evalRLLiteral, evalRLAtom, ha, hp] at h1 ⊢ <;> exact h1
  · rintro ⟨_, hqp, hqm, hdok⟩
    refine List.all_eq_true.2 fun l hl => ?_
    cases ha : l.atom with
    | populated q =>
      cases hp : l.pos
      · simp [evalRLLiteral, evalRLAtom, hp, ha, hqm q (List.any_eq_true.2 ⟨l, hl, by simp [hp, ha]⟩)]
      · simp [evalRLLiteral, evalRLAtom, hp, ha, hqp q (List.any_eq_true.2 ⟨l, hl, by simp [hp, ha]⟩)]
    | contains r v' =>
      have hr0 := hrEq r; subst hr0; have h1 := List.all_eq_true.1 hdok l hl
      cases hp : l.pos <;> simp [evalRLLiteral, evalRLAtom, ha, hp] at h1 ⊢ <;> exact h1

/-- Protocol restriction keeping only states in active mask `A : Fin P.numStates → Bool`. -/
def restrictProto (P : RLProtocol) (A : Fin P.numStates → Bool) : RLProtocol where
  numStates := P.numStates
  dim := P.dim
  numData := P.numData
  d0 := P.d0
  initState := fun q => P.initState q && A q
  trans := P.trans.filter (fun δ => A δ.src && A δ.dst)

/-- Backward `read(d)` saturation step on a `dim = 1` protocol (`Algorithm 2`, line 26). -/
def backReadStep (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (T : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  fun q => T q || P.trans.any (fun δ => decide (δ.src = q) && T δ.dst && decide (δ.act = .read ⟨0, by omega⟩ d))

/-- Full backward `read(d)`-closure of `S` (`Algorithm 2`, lines 24–26). -/
def backReadClosure (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  Nat.repeat (backReadStep P hdim d) P.numStates S

/-- Repaired `PreviousSymbol` (`[Waldburger23-E2]` Bug 3 fix): unions ALL writers
`{q | ∃ q' ∈ T_d, (q, write r0 d, q') ∈ Δ}` for each writable symbol `d ∈ syms`. -/
def previousSymbolAll (P : RLProtocol) (hdim : P.dim = 1)
    (S : Fin P.numStates → Bool) (syms : Fin P.numData → Bool) : Option (Fin P.numStates → Bool) :=
  let perSym (d : Fin P.numData) : Option (Fin P.numStates → Bool) :=
    if !syms d then none
    else
      let Td := backReadClosure P hdim d S
      let wr (q : Fin P.numStates) : Bool :=
        P.trans.any (fun δ => decide (δ.src = q) && Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d))
      if (List.finRange P.numStates).any wr then some (fun q => Td q || wr q) else none
  (List.finRange P.numData).foldl (fun acc d =>
    match acc, perSym d with
    | none, res => res | some A, none => some A | some A, some B => some (fun q => A q || B q)) none

/-- Repaired `Compute_BC(P_A, C)` restricted to active mask `A` (`Q(P_A) \ Q_-(C)`). -/
def computeBC (P : RLProtocol) (A : Fin P.numStates → Bool) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) : Fin P.numStates → Bool :=
  let PA := restrictProto P A
  let base0 : Fin PA.numStates → Bool := fun q => A q && !(clauseQMinus C q)
  let dokPos : Fin PA.numData → Bool := fun d => clauseDok hdim C d && !decide (d = PA.d0)
  let nonD0 : Fin PA.numData → Bool := fun d => !decide (d = PA.d0)
  match previousSymbolAll PA hdim base0 dokPos with
  | none => fun _ => false
  | some S1 =>
    Nat.repeat (fun S => match previousSymbolAll PA hdim S nonD0 with
      | none => S | some S' => fun q => S q || S' q) PA.numStates S1

/-- 0-step acceptance check for clause `C` (`[Waldburger23-E2]` Bug 1 & Bug 2 fix). -/
def alg2ZeroStepCheck (P : RLProtocol) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) : Bool :=
  clauseDisjoint C && clauseDok hdim C P.d0 &&
  (List.finRange P.numStates).all (fun q => !clauseQPlus C q || P.initState q) &&
  (List.finRange P.numStates).any (fun q => P.initState q && !clauseQMinus C q)

/-- Iterative pruning loop for `≥ 1`-step runs satisfying clause `C` (`Algorithm 2`, lines 3–6). -/
def alg2PosStepCheck (P : RLProtocol) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) : Bool :=
  let stepA (A : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
    fun q => A q && uninitCoverSat (restrictProto P A) q && computeBC P A hdim C q
  let Afinal := Nat.repeat stepA P.numStates (fun _ => true)
  clauseDisjoint C && (List.finRange P.numStates).any Afinal &&
  (List.finRange P.numStates).all (fun q => !clauseQPlus C q || Afinal q)

/-- **Repaired `Algorithm 2` (`DNF-PRP` for uninitialized `dim = 1` protocols).** -/
def alg2DNFPRP (P : RLProtocol) (hdim : P.dim = 1) (ψ : RLDNF P.numStates P.dim P.numData) : Bool :=
  ψ.any (fun C => alg2ZeroStepCheck P hdim C || alg2PosStepCheck P hdim C)

private theorem backReadStep_infl (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (T : Fin P.numStates → Bool) (q : Fin P.numStates) (hq : T q = true) :
    backReadStep P hdim d T q = true := by simp [backReadStep, hq]

/-- Backward-coverability predicate for `≥ 1`-step runs ending in `Q \ Q_-` and `D_ok(C)`. -/
def IsBCPos (P : RLProtocol) (hdim : P.dim = 1) (C : RLClause P.numStates P.dim P.numData)
    (S : Fin P.numStates → Bool) : Prop :=
  ∀ d_any : Fin P.dim → Fin P.numData, ∃ ρ σf, ρ ≠ [] ∧ RLAbstractExec P ⟨S, d_any⟩ ρ σf ∧
    (∀ q, σf.st q = true → clauseQMinus C q = false) ∧ clauseDok hdim C (σf.data ⟨0, by omega⟩) = true

private theorem isBCPos_union (P : RLProtocol) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) {S₁ S₂ : Fin P.numStates → Bool}
    (h1 : IsBCPos P hdim C S₁) (h2 : IsBCPos P hdim C S₂) :
    IsBCPos P hdim C (fun q => S₁ q || S₂ q) := by
  intro d_any
  obtain ⟨ρ₁, σf₁, hne₁, hr₁, hqm₁, _⟩ := h1 d_any
  obtain ⟨ρ₂, σf₂, _, hr₂, hqm₂, hdok₂⟩ := h2 σf₁.data
  obtain ⟨hv₁, hr₁'⟩ := sysMimicKeeping_correct S₂ hr₁.1
  obtain ⟨hv₂, hr₂'⟩ := sysMimicKeeping_correct σf₁.st hr₂.1
  have hmid : σf₁.unionSt S₂ = (⟨S₂, σf₁.data⟩ : RLAbstractCfg P.numStates P.dim P.numData).unionSt σf₁.st :=
    AbstractCfg.ext (fun _ => by simp [AbstractCfg.unionSt, Bool.or_comm]) (fun _ => rfl)
  refine ⟨sysMimicKeeping S₂ ρ₁ ++ sysMimicKeeping σf₁.st ρ₂, σf₂.unionSt σf₁.st,
    fun h => hne₁ (by simp [sysMimicKeeping] at h; exact h.1),
    AbstractExec.append ⟨hv₁, hr₁'.trans (by rw [hr₁.2, hmid])⟩
      ⟨hv₂, hr₂'.trans (by rw [hr₂.2])⟩,
    fun q hq => by
      simp only [AbstractCfg.unionSt, Bool.or_eq_true] at hq
      rcases hq with h | h; exact hqm₂ q h; exact hqm₁ q h,
    hdok₂⟩

private theorem backReadClosure_step_down (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (S : Fin P.numStates → Bool) : ∀ k, ∃ ρ, RLAbstractExec P
      ⟨Nat.repeat (backReadStep P hdim d) k S, fun _ => d⟩ ρ ⟨S, fun _ => d⟩ := by
  intro k; induction k with
  | zero => exact ⟨[], trivial, rfl⟩
  | succ k ih =>
    obtain ⟨ρk, hrK⟩ := ih
    let Tk := Nat.repeat (backReadStep P hdim d) k S; let Tk1 := backReadStep P hdim d Tk
    let newQs := (List.finRange P.numStates).filter (fun q => Tk1 q && !Tk q)
    have hclear : ∀ (l : List (Fin P.numStates)) (cur : Fin P.numStates → Bool), l.Nodup →
        (∀ q ∈ l, Tk1 q = true ∧ Tk q = false) → (∀ q ∈ l, cur q = true) → (∀ q, Tk q = true → cur q = true) →
        ∃ ρ, RLAbstractExec P ⟨cur, fun _ => d⟩ ρ ⟨fun q => if q ∈ l then false else cur q, fun _ => d⟩ := by
      intro l; induction l with
      | nil => intro cur _ _ _ _; exact ⟨[], trivial, AbstractCfg.ext (fun _ => rfl) (fun _ => rfl)⟩
      | cons x xs ihL =>
        intro cur hnd hmem hcur hTk; rw [List.nodup_cons] at hnd
        obtain ⟨hx1, hx0⟩ := hmem x List.mem_cons_self
        simp only [Tk1, backReadStep, hx0, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx1
        obtain ⟨δ, hδ, ⟨hsrc, hdst⟩, hact⟩ := hx1
        have hne : δ.dst ≠ x := fun h => by rw [h, hx0] at hdst; cases hdst
        let cur' (q : Fin P.numStates) : Bool := if q = x then false else cur q
        have hst : RLAbstractExec P ⟨cur, fun _ => d⟩ [(δ.toMove, true)] ⟨cur', fun _ => d⟩ :=
          ⟨⟨⟨⟨δ, hδ, rfl⟩, by simpa [RLTransition.toMove, hsrc] using hcur x List.mem_cons_self,
            by simp [RLTransition.toMove, hact]⟩, trivial⟩,
            AbstractCfg.ext (fun q => by
              simp only [sysRunFrom, sysApplyStep, RLTransition.toMove, hsrc, Bool.true_and, cur']
              by_cases hqd : q = δ.dst
              · subst hqd; simp [hne, hTk _ hdst]
              · by_cases hqx : q = x <;> simp [hqd, hqx, Ne.symm hne])
              (fun _ => by simp [sysRunFrom, sysApplyStep, RLTransition.toMove, hact])⟩
        obtain ⟨ρr, hrr⟩ := ihL cur' hnd.2 (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
          (fun q hq => by
            have hqnx : q ≠ x := fun h => hnd.1 (h ▸ hq)
            simp [cur', hqnx, hcur q (List.mem_cons_of_mem _ hq)])
          (fun q hq => by have hqnx : q ≠ x := (fun h => by rw [h, hx0] at hq; cases hq); simp [cur', hqnx, hTk q hq])
        exact ⟨(δ.toMove, true) :: ρr, (hst.append hrr).1, (hst.append hrr).2.trans
          (AbstractCfg.ext (fun q => by by_cases hqx : q = x <;> simp [cur', hnd.1, hqx]) (fun _ => rfl))⟩
    obtain ⟨ρ1, hr1⟩ := hclear newQs Tk1 (nodup_filter' _ (List.nodup_finRange P.numStates))
      (fun q hq => by have h := (List.mem_filter.1 hq).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h)
      (fun q hq => ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hq).2).1)
      (fun q hq => backReadStep_infl P hdim d Tk q hq)
    have hEqTk : (⟨fun q => if q ∈ newQs then false else Tk1 q, fun _ => d⟩ :
        RLAbstractCfg P.numStates P.dim P.numData) = ⟨Tk, fun _ => d⟩ :=
      AbstractCfg.ext (fun q => by
        cases hq : Tk q
        · cases hq1 : Tk1 q <;> simp [newQs, List.mem_finRange q, hq, hq1]
        · have hq1 : Tk1 q = true := backReadStep_infl P hdim d Tk q hq
          have hnm : q ∉ newQs := fun h => by have := (List.mem_filter.1 h).2; simp [hq] at this
          simp [hnm, hq1, hq]) (fun _ => rfl)
    exact ⟨ρ1 ++ ρk, AbstractExec.append ⟨hr1.1, hr1.2.trans hEqTk⟩ hrK⟩

private theorem writers_step_down (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (Td : Fin P.numStates → Bool) :
    let wr (q : Fin P.numStates) : Bool :=
      P.trans.any (fun δ => decide (δ.src = q) && Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d))
    (∃ q, wr q = true) → ∀ d_any : Fin P.dim → Fin P.numData,
      ∃ ρ, ρ ≠ [] ∧ RLAbstractExec P ⟨fun q => Td q || wr q, d_any⟩ ρ ⟨Td, fun _ => d⟩ := by
  have hrEq : ∀ r : Fin P.dim, r = ⟨0, by omega⟩ := fun r => Fin.ext (by have := r.isLt; omega)
  intro wr hex d_any
  let ws := (List.finRange P.numStates).filter wr
  have hwsNe : ws ≠ [] := fun hnil => by
    obtain ⟨q, hq⟩ := hex; have hm : q ∈ ws := List.mem_filter.2 ⟨List.mem_finRange q, hq⟩
    rw [hnil] at hm; cases hm
  have hrunW : ∀ (l : List (Fin P.numStates)) (cur : Fin P.numStates → Bool) (da : Fin P.dim → Fin P.numData),
      l ≠ [] → l.Nodup → (∀ q ∈ l, wr q = true) → (∀ q ∈ l, cur q = true) → (∀ q, Td q = true → cur q = true) →
      ∃ ρ, ρ ≠ [] ∧ RLAbstractExec P ⟨cur, da⟩ ρ ⟨fun q => if q ∈ l then Td q else cur q, fun _ => d⟩ := by
    intro l; induction l with
    | nil => intro _ _ h; exact absurd rfl h
    | cons x xs ih =>
      intro cur da _ hnd hmem hcur hTd; rw [List.nodup_cons] at hnd
      obtain ⟨δ, hδ, hcond⟩ := List.any_eq_true.1 (hmem x List.mem_cons_self)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; rcases hcond with ⟨⟨hsrc, hdst⟩, hact⟩
      let b := !(Td x); let cur' (q : Fin P.numStates) : Bool := if q = x then Td x else cur q
      have hst : RLAbstractExec P ⟨cur, da⟩ [(δ.toMove, b)] ⟨cur', fun _ => d⟩ :=
        ⟨⟨⟨⟨δ, hδ, rfl⟩, by simpa [RLTransition.toMove, hsrc] using hcur x List.mem_cons_self,
          by simp [RLTransition.toMove, hact]⟩, trivial⟩,
          AbstractCfg.ext (fun q => by
            simp only [sysRunFrom, sysApplyStep, RLTransition.toMove, hsrc, b, cur']
            by_cases hqd : q = δ.dst
            · subst hqd; by_cases hqx : δ.dst = x
              · simp [hqx, hqx ▸ hdst]
              · simp [hqx, hTd _ hdst]
            · by_cases hqx : q = x
              · subst hqx; cases htx : Td q <;> simp [hqd, hcur q List.mem_cons_self]
              · simp [hqd, hqx])
            (fun r' => by have := hrEq r'; subst this; simp [sysRunFrom, sysApplyStep, RLTransition.toMove, hact])⟩
      cases xs with
      | nil =>
        exact ⟨[(δ.toMove, b)], by simp, hst.1, hst.2.trans
          (AbstractCfg.ext (fun q => by by_cases hqx : q = x <;> simp [cur', hqx]) (fun _ => rfl))⟩
      | cons y ys =>
        obtain ⟨ρr, _, hrr⟩ := ih cur' (fun _ => d) (by simp) hnd.2 (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
          (fun q hq => by
            have hqnx : q ≠ x := fun h => hnd.1 (h ▸ hq)
            simp [cur', hqnx, hcur q (List.mem_cons_of_mem _ hq)])
          (fun q hq => by
            by_cases hqx : q = x
            · subst hqx; simp [cur', hq]
            · simp [cur', hqx, hTd q hq])
        exact ⟨(δ.toMove, b) :: ρr, by simp, (hst.append hrr).1, (hst.append hrr).2.trans
          (AbstractCfg.ext (fun q => by by_cases hqx : q = x <;> simp [cur', hnd.1, hqx]) (fun _ => rfl))⟩
  obtain ⟨ρ, hne, hrun⟩ := hrunW ws (fun q => Td q || wr q) d_any hwsNe
    (nodup_filter' _ (List.nodup_finRange P.numStates))
    (fun q hq => (List.mem_filter.1 hq).2) (fun q hq => by simp [(List.mem_filter.1 hq).2]) (fun _ h => by simp [h])
  refine ⟨ρ, hne, hrun.1, hrun.2.trans (AbstractCfg.ext (fun q => ?_) (fun _ => rfl))⟩
  cases hqw : wr q <;> simp [ws, List.mem_finRange q, hqw]

private theorem previousSymbolAll_sound (P : RLProtocol) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) (S : Fin P.numStates → Bool) (syms : Fin P.numData → Bool)
    (hstepOk : ∀ d : Fin P.numData, syms d = true → ∃ ρ σf, RLAbstractExec P ⟨S, fun _ => d⟩ ρ σf ∧
      (∀ q, σf.st q = true → clauseQMinus C q = false) ∧ clauseDok hdim C (σf.data ⟨0, by omega⟩) = true) :
    ∀ S', previousSymbolAll P hdim S syms = some S' → IsBCPos P hdim C S' := by
  let perSym (d : Fin P.numData) : Option (Fin P.numStates → Bool) :=
    if !syms d then none
    else
      let Td := backReadClosure P hdim d S
      let wr (q : Fin P.numStates) : Bool :=
        P.trans.any (fun δ => decide (δ.src = q) && Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d))
      if (List.finRange P.numStates).any wr then some (fun q => Td q || wr q) else none
  have hpS : ∀ d B, perSym d = some B → IsBCPos P hdim C B := by
    intro d B hB; simp only [perSym] at hB
    cases hsd : syms d with
    | false => simp [hsd] at hB
    | true =>
      simp only [hsd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB
      cases hany : (List.finRange P.numStates).any (fun q =>
          P.trans.any (fun δ => decide (δ.src = q) && backReadClosure P hdim d S δ.dst &&
            decide (δ.act = .write ⟨0, by omega⟩ d))) with
      | false => simp [hany] at hB
      | true =>
        simp only [hany, ↓reduceIte, Option.some.injEq] at hB; subst hB
        obtain ⟨qw, _, hqw⟩ := List.any_eq_true.1 hany
        obtain ⟨ρ_br, hbr⟩ := backReadClosure_step_down P hdim d S P.numStates
        obtain ⟨ρ_end, σf, hrE, hqmE, hdokE⟩ := hstepOk d hsd
        intro d_any
        obtain ⟨ρ_w, hne_w, hrW⟩ := writers_step_down P hdim d (backReadClosure P hdim d S) ⟨qw, hqw⟩ d_any
        exact ⟨(ρ_w ++ ρ_br) ++ ρ_end, σf, fun h => hne_w (by simp at h; exact h.1),
          (hrW.append hbr).append hrE, hqmE, hdokE⟩
  have hfold : ∀ (ds : List (Fin P.numData)) (init : Option (Fin P.numStates → Bool)),
      (∀ A, init = some A → IsBCPos P hdim C A) →
      ∀ S', ds.foldl (fun acc d => match acc, perSym d with
        | none, res => res | some A, none => some A | some A, some B => some (fun q => A q || B q)) init = some S' →
      IsBCPos P hdim C S' := by
    intro ds; induction ds with
    | nil => intro init hi S' hEq; exact hi S' hEq
    | cons d rest ih =>
      intro init hi S' hEq; apply ih _ _ S' hEq; intro A hA
      cases init with
      | none => exact hpS d A hA
      | some I =>
        cases hp : perSym d with
        | none => simp [hp] at hA; exact hi A (hA ▸ rfl)
        | some B => simp [hp] at hA; subst hA; exact isBCPos_union P hdim C (hi I rfl) (hpS d B hp)
  exact hfold (List.finRange P.numData) none (fun _ h => by cases h)

private theorem computeBC_sub_A (P : RLProtocol) (A : Fin P.numStates → Bool) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) :
    ∀ q, computeBC P A hdim C q = true → A q = true := by
  let PA := restrictProto P A
  have hbrA : ∀ d (S : Fin PA.numStates → Bool), (∀ q, S q = true → A q = true) →
      ∀ q, backReadClosure PA hdim d S q = true → A q = true := by
    intro d S hS
    have hi : ∀ k q, Nat.repeat (backReadStep PA hdim d) k S q = true → A q = true := by
      intro k; induction k with
      | zero => exact hS
      | succ k ihk =>
        intro q hq; change backReadStep PA hdim d _ q = true at hq
        simp only [backReadStep, Bool.or_eq_true, List.any_eq_true] at hq
        rcases hq with h | ⟨δ, hδ, hc⟩
        · exact ihk q h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨rfl, _⟩, _⟩; exact ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hδ).2).1
    exact hi PA.numStates
  have hpsA : ∀ (S : Fin PA.numStates → Bool) (syms : Fin PA.numData → Bool) (S' : Fin PA.numStates → Bool),
      (∀ q, S q = true → A q = true) → previousSymbolAll PA hdim S syms = some S' →
      ∀ q, S' q = true → A q = true := by
    intro S syms S' hS hEq
    have hdimPA : PA.dim = 1 := hdim
    let perSym (d : Fin PA.numData) : Option (Fin PA.numStates → Bool) :=
      if !syms d then none else
        let Td := backReadClosure PA hdimPA d S
        let wr (q : Fin PA.numStates) : Bool :=
          PA.trans.any (fun δ => decide (δ.src = q) && Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d))
        if (List.finRange PA.numStates).any wr then some (fun q => Td q || wr q) else none
    have hpA : ∀ d B, perSym d = some B → ∀ q, B q = true → A q = true := by
      intro d B hB q hq; simp only [perSym] at hB
      cases hsd : syms d with
      | false => simp [hsd] at hB
      | true =>
        simp only [hsd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB
        split at hB
        · cases hB; simp only [Bool.or_eq_true] at hq
          rcases hq with h | h
          · exact hbrA d S hS q h
          · obtain ⟨δ, hδ, hc⟩ := List.any_eq_true.1 h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨rfl, _⟩, _⟩; exact ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hδ).2).1
        · cases hB
    have hfold : ∀ (ds : List (Fin PA.numData)) (init : Option (Fin PA.numStates → Bool)),
        (∀ B, init = some B → ∀ q, B q = true → A q = true) →
        ∀ B', ds.foldl (fun acc d => match acc, perSym d with
          | none, res => res | some X, none => some X | some X, some Y => some (fun q => X q || Y q)) init = some B' →
        ∀ q, B' q = true → A q = true := by
      intro ds; induction ds with
      | nil => intro init hi B' h; exact hi B' h
      | cons d rest ih =>
        intro init hi B' h; apply ih _ _ B' h; intro B hB
        cases init with
        | none => exact hpA d B hB
        | some I =>
          cases hp : perSym d with
          | none => simp [hp] at hB; exact hi B (hB ▸ rfl)
          | some Y =>
            simp [hp] at hB; subst hB; intro q hq; simp only [Bool.or_eq_true] at hq
            rcases hq with h1 | h2; exact hi I rfl q h1; exact hpA d Y hp q h2
    exact hfold (List.finRange PA.numData) none (fun _ h => by cases h) S' hEq
  let base0 : Fin PA.numStates → Bool := fun q => A q && !(clauseQMinus C q)
  let dokPos : Fin PA.numData → Bool := fun d => clauseDok hdim C d && !decide (d = PA.d0)
  let nonD0 : Fin PA.numData → Bool := fun d => !decide (d = PA.d0)
  have hcomp : computeBC P A hdim C = match previousSymbolAll PA hdim base0 dokPos with
      | none => fun _ => false
      | some S1 => Nat.repeat (fun S => match previousSymbolAll PA hdim S nonD0 with
          | none => S | some S' => fun q => S q || S' q) PA.numStates S1 := rfl
  rw [hcomp]
  cases h1 : previousSymbolAll PA hdim base0 dokPos with
  | none => intro _ h; cases h
  | some S1 =>
    have hS1 : ∀ q, S1 q = true → A q = true :=
      hpsA base0 dokPos S1 (fun q hq => ((Bool.and_eq_true _ _).mp hq).1) h1
    have hi : ∀ k q, Nat.repeat (fun S => match previousSymbolAll PA hdim S nonD0 with
        | none => S | some S' => fun x => S x || S' x) k S1 q = true → A q = true := by
      intro k; induction k with
      | zero => exact hS1
      | succ k ihk =>
        intro q hq
        change (match previousSymbolAll PA hdim _ nonD0 with | none => _ | some S' => fun x => _ || S' x) q = true at hq
        cases h2 : previousSymbolAll PA hdim (Nat.repeat _ k S1) nonD0 with
        | none => rw [h2] at hq; exact ihk q hq
        | some S' =>
          rw [h2] at hq; simp only [Bool.or_eq_true] at hq
          rcases hq with h | h; exact ihk q h; exact hpsA _ nonD0 S' ihk h2 q h
    exact hi PA.numStates

private theorem computeBC_sound (P : RLProtocol) (A : Fin P.numStates → Bool) (hdim : P.dim = 1)
    (C : RLClause P.numStates P.dim P.numData) (hne : ∃ q, computeBC P A hdim C q = true) :
    IsBCPos (restrictProto P A) hdim C (computeBC P A hdim C) := by
  let PA := restrictProto P A
  let base0 : Fin PA.numStates → Bool := fun q => A q && !(clauseQMinus C q)
  let dokPos : Fin PA.numData → Bool := fun d => clauseDok hdim C d && !decide (d = PA.d0)
  let nonD0 : Fin PA.numData → Bool := fun d => !decide (d = PA.d0)
  have hcomp : computeBC P A hdim C = match previousSymbolAll PA hdim base0 dokPos with
      | none => fun _ => false
      | some S1 => Nat.repeat (fun S => match previousSymbolAll PA hdim S nonD0 with
          | none => S | some S' => fun q => S q || S' q) PA.numStates S1 := rfl
  cases h1 : previousSymbolAll PA hdim base0 dokPos with
  | none => obtain ⟨q, hq⟩ := hne; rw [hcomp, h1] at hq; cases hq
  | some S1 =>
    have hS1 : IsBCPos PA hdim C S1 := previousSymbolAll_sound PA hdim C base0 dokPos
      (fun d hd => by
        simp only [dokPos, Bool.and_eq_true] at hd
        exact ⟨[], ⟨base0, fun _ => d⟩, ⟨trivial, rfl⟩,
          fun q hq => (Bool.not_eq_true' _).mp ((Bool.and_eq_true _ _).mp hq).2, hd.1⟩) S1 h1
    have hiter : ∀ k, IsBCPos PA hdim C (Nat.repeat (fun S =>
        match previousSymbolAll PA hdim S nonD0 with | none => S | some S' => fun q => S q || S' q) k S1) := by
      intro k; induction k with
      | zero => exact hS1
      | succ k ih =>
        change IsBCPos PA hdim C (match previousSymbolAll PA hdim _ nonD0 with | none => _ | some S' => _)
        cases hps : previousSymbolAll PA hdim _ nonD0 with
        | none => exact ih
        | some S' =>
          exact isBCPos_union PA hdim C ih (previousSymbolAll_sound PA hdim C _ nonD0
            (fun d _ => by obtain ⟨ρ, σf, _, hr, hqm, hdok⟩ := ih (fun _ => d); exact ⟨ρ, σf, hr, hqm, hdok⟩) S' hps)
    have hEq : computeBC P A hdim C = Nat.repeat (fun S =>
        match previousSymbolAll PA hdim S nonD0 with
        | none => S | some S' => fun q => S q || S' q) PA.numStates S1 := by
      rw [hcomp, h1]; rfl
    rw [hEq]; exact hiter PA.numStates

private theorem previousSymbolAll_mem (P : RLProtocol) (hdim : P.dim = 1)
    (S : Fin P.numStates → Bool) (syms : Fin P.numData → Bool) (d : Fin P.numData) (hsym : syms d = true)
    (hwr : ∃ q, P.trans.any (fun δ => decide (δ.src = q) && backReadClosure P hdim d S δ.dst &&
      decide (δ.act = .write ⟨0, by omega⟩ d)) = true) :
    ∃ S', previousSymbolAll P hdim S syms = some S' ∧
      (∀ q, backReadClosure P hdim d S q = true → S' q = true) ∧
      (∀ q, P.trans.any (fun δ => decide (δ.src = q) && backReadClosure P hdim d S δ.dst &&
        decide (δ.act = .write ⟨0, by omega⟩ d)) = true → S' q = true) := by
  let perSym (d' : Fin P.numData) : Option (Fin P.numStates → Bool) :=
    if !syms d' then none else
      let Td := backReadClosure P hdim d' S
      let wr (q : Fin P.numStates) : Bool :=
        P.trans.any (fun δ => decide (δ.src = q) && Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d'))
      if (List.finRange P.numStates).any wr then some (fun q => Td q || wr q) else none
  obtain ⟨qw, hqw⟩ := hwr
  have hany : (List.finRange P.numStates).any (fun q =>
      P.trans.any (fun δ => decide (δ.src = q) && backReadClosure P hdim d S δ.dst &&
        decide (δ.act = .write ⟨0, by omega⟩ d))) = true :=
    List.any_eq_true.2 ⟨qw, List.mem_finRange qw, hqw⟩
  have hpd : perSym d = some (fun q => backReadClosure P hdim d S q ||
      P.trans.any (fun δ => decide (δ.src = q) && backReadClosure P hdim d S δ.dst &&
        decide (δ.act = .write ⟨0, by omega⟩ d))) := by
    dsimp only [perSym]; rw [hsym]; simp [hany]
  have hfold : ∀ (ds : List (Fin P.numData)) (init : Option (Fin P.numStates → Bool)) (B : Fin P.numStates → Bool),
      (init = some B ∨ ∃ d' ∈ ds, perSym d' = some B) →
      ∃ S', ds.foldl (fun acc d' => match acc, perSym d' with
        | none, res => res | some A, none => some A | some A, some C => some (fun q => A q || C q)) init = some S' ∧
        ∀ q, B q = true → S' q = true := by
    intro ds; induction ds with
    | nil => intro init B h; rcases h with hi | ⟨_, hm, _⟩; exact ⟨B, hi, fun _ h => h⟩; cases hm
    | cons d' rest ih =>
      intro init B h; rcases h with rfl | ⟨dx, hdx, hpdx⟩
      · cases hp : perSym d' with
        | none => simpa [hp] using ih (some B) B (Or.inl rfl)
        | some C =>
          obtain ⟨S', hEq, hsub⟩ := ih (some (fun q => B q || C q)) (fun q => B q || C q) (Or.inl rfl)
          exact ⟨S', by simpa [hp] using hEq, fun q hq => hsub q (by simp [hq])⟩
      · rcases List.mem_cons.1 hdx with rfl | hm
        · cases init with
          | none => obtain ⟨S', hEq, hsub⟩ := ih (some B) B (Or.inl rfl); exact ⟨S', by simpa [hpdx] using hEq, hsub⟩
          | some I =>
            obtain ⟨S', hEq, hsub⟩ := ih (some (fun q => I q || B q)) (fun q => I q || B q) (Or.inl rfl)
            exact ⟨S', by simpa [hpdx] using hEq, fun q hq => hsub q (by simp [hq])⟩
        · exact ih _ B (Or.inr ⟨dx, hm, hpdx⟩)
  obtain ⟨S', hEq, hsub⟩ := hfold (List.finRange P.numData) none _ (Or.inr ⟨d, List.mem_finRange d, hpd⟩)
  exact ⟨S', hEq, fun q hq => hsub q (by simp [hq]), fun q hq => hsub q (by simp [hq])⟩

private theorem read_only_backward_closure (P : RLProtocol) (hdim : P.dim = 1) (d : Fin P.numData)
    (S : Fin P.numStates → Bool) {σ : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rlAllowed P) σ ρ) (hreads : ∀ e ∈ ρ, ∀ r v, e.1.act ≠ .write r v)
    (hd : σ.data ⟨0, by omega⟩ = d) (hend : ∀ q, (sysRunFrom σ ρ).st q = true → S q = true) :
    ∀ q, σ.st q = true → backReadClosure P hdim d S q = true := by
  have hrEq : ∀ r : Fin P.dim, r = ⟨0, by omega⟩ := fun r => Fin.ext (by have := r.isLt; omega)
  have hfix : backReadStep P hdim d (backReadClosure P hdim d S) = backReadClosure P hdim d S :=
    boolFun_repeat_fixpoint (backReadStep P hdim d) (backReadStep_infl P hdim d) S
  have hstep : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      sysExecValid (rlAllowed P) σ ρ → (∀ e ∈ ρ, ∀ r v, e.1.act ≠ .write r v) → σ.data ⟨0, by omega⟩ = d →
      (∀ q, (sysRunFrom σ ρ).st q = true → backReadClosure P hdim d S q = true) →
      ∀ q, σ.st q = true → backReadClosure P hdim d S q = true := by
    intro σ ρ; induction ρ generalizing σ with
    | nil => intro _ _ _ h q hq; exact h q hq
    | cons e rest ih =>
      intro hv hnr hsd hfin q hq; rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
      cases ha : δ.act with
      | write rw vw =>
        exact False.elim (hnr (mv, b) List.mem_cons_self rw vw (by rw [← hmv]; simp [RLTransition.toMove, ha]))
      | read rr vr =>
        have hr0 := hrEq rr; subst hr0
        have hvr : vr = d := by
          rw [← hmv] at hact; simp only [RLTransition.toMove, ha] at hact; exact hact.symm.trans hsd
        subst hvr
        have hprev := ih (sysApplyStep σ mv b) hvrest (fun e' he' => hnr e' (List.mem_cons_of_mem _ he'))
          (by simpa [sysApplyStep, ← hmv, RLTransition.toMove, ha] using hsd) hfin
        by_cases hqs : q = δ.src
        · subst hqs; rw [← hfix]; simp only [backReadStep, Bool.or_eq_true, List.any_eq_true]; right
          exact ⟨δ, hδ, by simp [hprev δ.dst (by simp [sysApplyStep, ← hmv, RLTransition.toMove]), ha]⟩
        · exact hprev q (by
            simp only [sysApplyStep, ← hmv, RLTransition.toMove]
            by_cases hqd : q = δ.dst <;> simp [hqd, hqs, hq])
  exact hstep σ ρ hv hreads hd (fun q hq =>
    boolFun_repeat_mono_init (backReadStep P hdim d) (backReadStep_infl P hdim d) S P.numStates q (hend q hq))

private theorem computeBC_complete (P : RLProtocol) (A : Fin P.numStates → Bool) (hdim : P.dim = 1)
    (hwf : P.WellFormed) (C : RLClause P.numStates P.dim P.numData)
    {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData}
    {ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)}
    (hrun : RLAbstractExec (restrictProto P A) σ₀ ρ σf) (hne : ρ ≠ [])
    (hstartW : ∃ r v, (ρ[0]'(List.length_pos_iff.2 hne)).1.act = .write r v)
    (hEndA : ∀ q, σf.st q = true → A q = true ∧ clauseQMinus C q = false)
    (hdok : clauseDok hdim C (σf.data ⟨0, by omega⟩) = true) :
    ∀ t ≤ ρ.length, ∀ q, (sysStateAt σ₀ ρ t).st q = true → computeBC P A hdim C q = true := by
  have hrEq : ∀ r : Fin P.dim, r = ⟨0, by omega⟩ := fun r => Fin.ext (by have := r.isLt; omega)
  let PA := restrictProto P A
  have hdimPA : PA.dim = 1 := hdim
  have hPAwf : PA.WellFormed := fun δ hδ => hwf δ (List.mem_filter.1 hδ).1
  let base0 (q : Fin PA.numStates) : Bool := A q && !(clauseQMinus C q)
  let dokPos (d : Fin PA.numData) : Bool := clauseDok hdim C d && !decide (d = PA.d0)
  let nonD0 (d : Fin PA.numData) : Bool := !decide (d = PA.d0)
  let stepF (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
    match previousSymbolAll PA hdim S nonD0 with | none => S | some S' => fun q => S q || S' q
  have hstepF_infl : ∀ S q, S q = true → stepF S q = true := fun S q h => by
    dsimp only [stepF]; cases previousSymbolAll PA hdim S nonD0 <;> simp [h]
  have hlastW : ∀ (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      (∃ e ∈ l, ∃ r v, e.1.act = .write r v) →
      ∃ pre w b post r v, l = pre ++ (w, b) :: post ∧ w.act = .write r v ∧
        ∀ e ∈ post, ∀ r' v', e.1.act ≠ .write r' v' := by
    intro l; refine list_reverse_ind (P := fun l => (∃ e ∈ l, ∃ r v, e.1.act = .write r v) →
      ∃ pre w b post r v, l = pre ++ (w, b) :: post ∧ w.act = .write r v ∧
        ∀ e ∈ post, ∀ r' v', e.1.act ≠ .write r' v') ?_ ?_ l
    · rintro ⟨_, h, _⟩; cases h
    · intro l' x ih ⟨e, he, r, v, hwa⟩
      cases hx : x.1.act with
      | write rx vx => exact ⟨l', x.1, x.2, [], rx, vx, rfl, hx, fun _ h => by cases h⟩
      | read _ _ =>
        have hex' : ∃ e ∈ l', ∃ r v, e.1.act = .write r v := by
          rcases List.mem_append.1 he with h | h
          · exact ⟨e, h, r, v, hwa⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rw [hx] at hwa; cases hwa
        obtain ⟨pre, w, b, post, rw0, vw0, heq, hw0, hnr⟩ := ih hex'
        exact ⟨pre, w, b, post ++ [x], rw0, vw0, by rw [heq]; simp, hw0, fun e' he' r' v' hwa' => by
          rcases List.mem_append.1 he' with h | h
          · exact hnr e' h r' v' hwa'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rw [hx] at hwa'; cases hwa'⟩
      | silent =>
        have hex' : ∃ e ∈ l', ∃ r v, e.1.act = .write r v := by
          rcases List.mem_append.1 he with h | h
          · exact ⟨e, h, r, v, hwa⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rw [hx] at hwa; cases hwa
        obtain ⟨pre, w, b, post, rw0, vw0, heq, hw0, hnr⟩ := ih hex'
        exact ⟨pre, w, b, post ++ [x], rw0, vw0, by rw [heq]; simp, hw0, fun e' he' r' v' hwa' => by
          rcases List.mem_append.1 he' with h | h
          · exact hnr e' h r' v' hwa'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rw [hx] at hwa'; cases hwa'⟩
  have hdataConst : ∀ σ (post : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      (∀ e ∈ post, ∀ r v, e.1.act ≠ .write r v) → (sysRunFrom σ post).data = σ.data := by
    intro σ post; induction post generalizing σ with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hnr
      have h1 : (sysApplyStep σ e.1 e.2).data = σ.data := by
        cases ha : e.1.act with
        | write r v => exact False.elim (hnr e List.mem_cons_self r v ha)
        | read _ _ => simp [sysApplyStep, ha]
        | silent => simp [sysApplyStep, ha]
      rw [sysRunFrom, ih _ (fun x hx => hnr x (List.mem_cons_of_mem _ hx)), h1]
  -- Extract one backward phase from the last write of any write-starting execution.
  have hphase : ∀ (S_end : Fin P.numStates → Bool) (syms : Fin P.numData → Bool)
      (τ : RLAbstractCfg P.numStates P.dim P.numData)
      (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      sysExecValid (rlAllowed PA) τ l → (∃ e ∈ l, ∃ r v, e.1.act = .write r v) →
      (∀ q, (sysRunFrom τ l).st q = true → S_end q = true) →
      syms ((sysRunFrom τ l).data ⟨0, by omega⟩) = true →
      ∃ pre w bw post S', l = pre ++ (w, bw) :: post ∧
        previousSymbolAll PA hdim S_end syms = some S' ∧
        (∀ x, (sysRunFrom τ pre).st x = true → S' x = true) ∧
        (∀ t, pre.length < t → t ≤ l.length → ∀ q, (sysStateAt τ l t).st q = true → S' q = true) := by
    intro S_end syms τ l hv hexW hend hsymEnd
    obtain ⟨pre, w, bw, post, rwL, vwL, hlEq, hwAct, hpostNR⟩ := hlastW l hexW
    have hr0 := hrEq rwL; subst hr0
    have hsp : sysExecValid (rlAllowed PA) τ pre ∧ sysStepEnabled (rlAllowed PA) (sysRunFrom τ pre) w ∧
        sysExecValid (rlAllowed PA) (sysApplyStep (sysRunFrom τ pre) w bw) post := by
      have h1 := hv; rw [hlEq] at h1; have h2 := sysExecValid_append.1 h1; exact ⟨h2.1, h2.2.1, h2.2.2⟩
    obtain ⟨δL, hδL, hmvL⟩ := hsp.2.1.1
    have hδLa : δL.act = .write ⟨0, by omega⟩ vwL := by
      cases ha : δL.act with
      | read _ _ => rw [← hmvL, RLTransition.toMove, ha] at hwAct; cases hwAct
      | write _ _ => rw [← hmvL, RLTransition.toMove, ha] at hwAct; cases hwAct; rfl
    have hdatEnd : (sysRunFrom τ l).data ⟨0, by omega⟩ = vwL := by
      rw [hlEq, sysRunFrom_append, sysRunFrom, hdataConst _ post hpostNR]; simp [sysApplyStep, hwAct]
    have hpostBR : ∀ u ≤ post.length, ∀ q,
        (sysStateAt (sysApplyStep (sysRunFrom τ pre) w bw) post u).st q = true →
        backReadClosure PA hdim vwL S_end q = true := by
      intro u hu q hq
      have htk := (List.take_append_drop u post).symm
      have hvD : sysExecValid (rlAllowed PA)
          (sysStateAt (sysApplyStep (sysRunFrom τ pre) w bw) post u) (post.drop u) := by
        have h1 := hsp.2.2; rw [htk] at h1; exact (sysExecValid_append.1 h1).2
      have hdU : (sysStateAt (sysApplyStep (sysRunFrom τ pre) w bw) post u).data ⟨0, by omega⟩ = vwL := by
        unfold sysStateAt; rw [hdataConst _ (post.take u) (fun x hx => hpostNR x (List.mem_of_mem_take hx))]
        simp [sysApplyStep, hwAct]
      exact read_only_backward_closure PA hdim vwL S_end hvD (fun x hx => hpostNR x (List.mem_of_mem_drop hx)) hdU
        (fun x hx => hend x (by rw [hlEq, sysRunFrom_append, sysRunFrom, htk, sysRunFrom_append]; exact hx)) q hq
    have hdstEq : w.dst = δL.dst := congrArg RegMove.dst hmvL.symm
    have hsrcEq : w.src = δL.src := congrArg RegMove.src hmvL.symm
    have hdstBR := hpostBR 0 (Nat.zero_le _) δL.dst
      (by unfold sysStateAt; rw [List.take_zero, sysRunFrom]; simp [sysApplyStep, hdstEq]; exact Or.inl rfl)
    have hwrL : PA.trans.any (fun δ => decide (δ.src = δL.src) && backReadClosure PA hdim vwL S_end δ.dst &&
        decide (δ.act = .write ⟨0, by omega⟩ vwL)) = true :=
      List.any_eq_true.2 ⟨δL, hδL, by simp [hdstBR, hδLa]⟩
    obtain ⟨S', hS'Eq, hS'BR, hS'Wr⟩ := previousSymbolAll_mem PA hdim S_end syms vwL (hdatEnd ▸ hsymEnd) ⟨δL.src, hwrL⟩
    refine ⟨pre, w, bw, post, S', hlEq, hS'Eq, fun x hx => ?_, fun t hgt hle q hq => ?_⟩
    · by_cases hxs : x = δL.src
      · subst hxs; exact hS'Wr _ hwrL
      · apply hS'BR x (hpostBR 0 (Nat.zero_le _) x ?_)
        unfold sysStateAt; rw [List.take_zero, sysRunFrom]; simp only [sysApplyStep]
        by_cases hxd : x = w.dst
        · simp [hxd]
        · simp [hxd, hsrcEq, hxs, hx]
    · have hstEq : sysStateAt τ l t =
          sysStateAt (sysApplyStep (sysRunFrom τ pre) w bw) post (t - (pre.length + 1)) := by
        unfold sysStateAt; rw [hlEq, List.take_append, List.take_of_length_le (by omega)]
        have hsub : t - pre.length = (t - (pre.length + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, sysRunFrom_append]; rfl
      rw [hstEq] at hq
      have hlenEq := congrArg List.length hlEq; simp at hlenEq
      exact hS'BR q (hpostBR (t - (pre.length + 1)) (by omega) q hq)
  obtain ⟨r0w, v0w, h0w⟩ := hstartW
  have hdatNe0 : ∀ (τ : RLAbstractCfg P.numStates P.dim P.numData)
      (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      sysExecValid (rlAllowed PA) τ l → (∃ e ∈ l, ∃ r v, e.1.act = .write r v) →
      (sysRunFrom τ l).data ⟨0, by omega⟩ ≠ P.d0 := by
    intro τ l hv hexW
    obtain ⟨pre, w, bw, post, rwL, vwL, hlEq, hwAct, hpostNR⟩ := hlastW l hexW
    have hr0 := hrEq rwL; subst hr0
    have hsp := sysExecValid_append.1 (hlEq ▸ hv)
    obtain ⟨δL, hδL, hmvL⟩ := hsp.2.1.1
    have hδLa : δL.act = .write ⟨0, by omega⟩ vwL := by
      cases ha : δL.act with
      | read _ _ => rw [← hmvL, RLTransition.toMove, ha] at hwAct; cases hwAct
      | write _ _ => rw [← hmvL, RLTransition.toMove, ha] at hwAct; cases hwAct; rfl
    rw [hlEq, sysRunFrom_append, sysRunFrom, hdataConst _ post hpostNR]
    simp only [sysApplyStep, hwAct, fnUpdate, ↓reduceIte]
    exact hPAwf δL hδL ⟨0, by omega⟩ vwL hδLa
  have hsym0 : dokPos ((sysRunFrom σ₀ ρ).data ⟨0, by omega⟩) = true := by
    simp only [dokPos, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hrun.2.symm ▸ hdok,
      hdatNe0 σ₀ ρ hrun.1 ⟨ρ[0]'(List.length_pos_iff.2 hne), List.getElem_mem _, r0w, v0w, h0w⟩⟩
  obtain ⟨pre0, w0, bw0, post0, S1, hρEq, hS1Eq, hpre0End, hpost0In⟩ :=
    hphase base0 dokPos σ₀ ρ hrun.1 ⟨ρ[0]'(List.length_pos_iff.2 hne), List.getElem_mem _, r0w, v0w, h0w⟩
      (fun q hq => by obtain ⟨ha, hm⟩ := hEndA q (hrun.2.symm ▸ hq); simp [base0, ha, hm]) hsym0
  have hBCeq : computeBC P A hdim C = Nat.repeat stepF PA.numStates S1 := by
    have hcomp : computeBC P A hdim C = match previousSymbolAll PA hdim base0 dokPos with
        | none => fun _ => false | some S1' => Nat.repeat stepF PA.numStates S1' := rfl
    rw [hcomp, hS1Eq]
  have hBCfix : stepF (computeBC P A hdim C) = computeBC P A hdim C := by
    rw [hBCeq]; exact boolFun_repeat_fixpoint stepF hstepF_infl S1
  have hS1toBC : ∀ q, S1 q = true → computeBC P A hdim C q = true := by
    rw [hBCeq]; exact boolFun_repeat_mono_init stepF hstepF_infl S1 PA.numStates
  have hprefixInBC : ∀ N (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      l.length ≤ N → ∀ (τ : RLAbstractCfg P.numStates P.dim P.numData), sysExecValid (rlAllowed PA) τ l →
      (∀ hne' : l ≠ [], ∃ r v, (l[0]'(List.length_pos_iff.2 hne')).1.act = .write r v) →
      (∀ q, (sysRunFrom τ l).st q = true → computeBC P A hdim C q = true) →
      ∀ t ≤ l.length, ∀ q, (sysStateAt τ l t).st q = true → computeBC P A hdim C q = true := by
    intro N; induction N with
    | zero =>
      intro l hl τ _ _ hend t ht q hq
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl); subst hnil
      have ht0 : t = 0 := by simpa using ht
      subst ht0; exact hend q hq
    | succ N ih =>
      intro l hl τ hv hst hend t ht q hq
      cases l with
      | nil =>
        have ht0 : t = 0 := by simpa using ht
        subst ht0; exact hend q hq
      | cons e0 rest0 =>
        obtain ⟨r, v, hw⟩ := hst (by simp)
        have hexW : ∃ e ∈ e0 :: rest0, ∃ r v, e.1.act = .write r v := ⟨e0, List.mem_cons_self, r, v, hw⟩
        have hnonD0 : nonD0 ((sysRunFrom τ (e0 :: rest0)).data ⟨0, by omega⟩) = true := by
          simp only [nonD0, Bool.not_eq_true', decide_eq_false_iff_not]
          exact hdatNe0 τ (e0 :: rest0) hv hexW
        obtain ⟨pre', w', bw', post', S', hlEq, hS'Eq, hpreEnd, hpostIn⟩ :=
          hphase (computeBC P A hdim C) nonD0 τ (e0 :: rest0) hv hexW hend hnonD0
        have hS'toBC : ∀ x, S' x = true → computeBC P A hdim C x = true := fun x hx => by
          rw [← hBCfix]; dsimp only [stepF]; rw [hS'Eq]; simp [hx]
        by_cases htle : t ≤ pre'.length
        · have hpreLen : pre'.length ≤ N := by
            have hle1 := congrArg List.length hlEq; simp at hle1; simp at hl; omega
          have hpreStart : ∀ hne' : pre' ≠ [], ∃ r v, (pre'[0]'(List.length_pos_iff.2 hne')).1.act = .write r v := by
            intro hne'
            cases pre' with
            | nil => exact absurd rfl hne'
            | cons p0 ps =>
              simp only [List.cons_append, List.cons.injEq] at hlEq
              exact ⟨r, v, hlEq.1 ▸ hw⟩
          have hstEq : sysStateAt τ (e0 :: rest0) t = sysStateAt τ pre' t := by
            unfold sysStateAt; rw [hlEq, List.take_append_of_le_length htle]
          rw [hstEq] at hq
          exact ih pre' hpreLen τ (sysExecValid_append.1 (hlEq ▸ hv)).1 hpreStart
            (fun x hx => hS'toBC x (hpreEnd x hx)) t htle q hq
        · exact hS'toBC q (hpostIn t (by omega) ht q hq)
  intro t ht q hq
  by_cases htle : t ≤ pre0.length
  · have hpreStart : ∀ hne' : pre0 ≠ [], ∃ r v, (pre0[0]'(List.length_pos_iff.2 hne')).1.act = .write r v := by
      intro hne'
      cases pre0 with
      | nil => exact absurd rfl hne'
      | cons p0 ps =>
        have h0eq : ρ[0]'(List.length_pos_iff.2 hne) = p0 := by simp [hρEq]
        exact ⟨r0w, v0w, h0eq ▸ h0w⟩
    have hstEq : sysStateAt σ₀ ρ t = sysStateAt σ₀ pre0 t := by
      unfold sysStateAt; rw [hρEq, List.take_append_of_le_length htle]
    rw [hstEq] at hq
    exact hprefixInBC pre0.length pre0 (Nat.le_refl _) σ₀ (sysExecValid_append.1 (hρEq ▸ hrun.1)).1
      hpreStart (fun x hx => hS1toBC x (hpre0End x hx)) t htle q hq
  · exact hS1toBC q (hpost0In t (by omega) ht q hq)

/-- **Proposition 12 (Repaired `Algorithm 2` Exact Soundness & Completeness).** -/
theorem alg2DNFPRP_iff (P : RLProtocol) (hdim : P.dim = 1) (hwf : P.WellFormed)
    (hun : P.Uninitialized) (ψ : RLDNF P.numStates P.dim P.numData) :
    RLDNFPRP P ψ ↔ alg2DNFPRP P hdim ψ = true := by
  have hclause : ∀ C : RLClause P.numStates P.dim P.numData,
      (∃ σ₀ ρ σf, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σf ∧ evalRLClause σf C = true) ↔
      (alg2ZeroStepCheck P hdim C || alg2PosStepCheck P hdim C) = true := by
    intro C
    let stepA (A : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
      fun q => A q && uninitCoverSat (restrictProto P A) q && computeBC P A hdim C q
    let Afinal := Nat.repeat stepA P.numStates (fun _ => true)
    have hAfix : stepA Afinal = Afinal :=
      boolFun_repeat_defl_fixpoint stepA (fun A q h => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1) _
    constructor
    · rintro ⟨σ₀, ρ, σf, hinit, hrun, hsat⟩
      obtain ⟨hdisj, hqp, hqm, hdok⟩ := (evalRLClause_iff_dim1 hdim σf C).1 hsat
      rw [Bool.or_eq_true]
      cases ρ with
      | nil =>
        left; have hEq : σ₀ = σf := hrun.2; subst hEq; obtain ⟨q0, hq0⟩ := hinit.1
        have hqm0 : clauseQMinus C q0 = false := by
          cases hm : clauseQMinus C q0
          · rfl
          · exact absurd (hqm q0 hm) (by rw [hq0]; decide)
        simp only [alg2ZeroStepCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨⟨⟨hdisj, by simpa [hinit.2.2 ⟨0, by omega⟩] using hdok⟩, fun q _ => ?_⟩,
          q0, List.mem_finRange q0, by simp [hinit.2.1 q0 hq0, hqm0]⟩
        cases hp : clauseQPlus C q
        · simp
        · simp [hinit.2.1 q (hqp q hp)]
      | cons e0 rest0 =>
        right; have hne : e0 :: rest0 ≠ [] := by simp
        obtain ⟨S, hndExec, hkeep0, hSdst, _⟩ := rl_lemma_A4_nonempty P hdim hun hinit hrun hne
        have hstartW : ∃ r v, e0.1.act = .write r v := by
          obtain ⟨δ0, hδ0, hmv0⟩ := hrun.1.1.1
          cases ha : δ0.act with
          | write r v => exact ⟨r, v, by rw [← hmv0]; simp [RLTransition.toMove, ha]⟩
          | read r v =>
            have h1 := hrun.1.1.2.2; rw [← hmv0] at h1; simp only [RLTransition.toMove, ha] at h1
            exact False.elim (hun δ0 hδ0 r ((h1.symm.trans (hinit.2.2 r)) ▸ ha))
        have hallInS : ∀ t ≤ (e0 :: rest0).length, ∀ x, (sysStateAt σ₀ (e0 :: rest0) t).st x = true → S x = true := by
          intro t ht x hx
          have htk := (List.take_append_drop t (e0 :: rest0)).symm
          have hvT := (sysExecValid_append.1 (htk ▸ hrun.1)).1
          have hvD := (sysExecValid_append.1 (htk ▸ hrun.1)).2
          have hndT := sysNonDesert_sim (σ₁ := σ₀) (σ₂ := σ₀) (fun _ h => h) rfl hvT
          have hsub2 := (sysNonDesert_sim hndT.2.1 hndT.2.2.2.symm hvD).2.2.1 x (hndT.2.1 x hx)
          have hndSp : sysNonDesert (e0 :: rest0) =
              sysNonDesert ((e0 :: rest0).take t) ++ sysNonDesert ((e0 :: rest0).drop t) := by
            unfold sysNonDesert; rw [← List.map_append, ← htk]
          have h1 : (sysRunFrom σ₀ (sysNonDesert (e0 :: rest0))).st x = S x := congrArg (fun c => c.st x) hndExec.2
          rw [hndSp, sysRunFrom_append] at h1; exact h1.symm.trans hsub2
        have hSsubA : ∀ k q, S q = true → Nat.repeat stepA k (fun _ => true) q = true := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k ih =>
            intro q hq; let Ak := Nat.repeat stepA k (fun _ => true); let PA := restrictProto P Ak
            have hPAun : PA.Uninitialized := fun δ hδ => hun δ (List.mem_filter.1 hδ).1
            have hinitA : RLAbstractInit PA σ₀ :=
              ⟨hinit.1, fun x hx => by
                have hAkx : Ak x = true := ih x (hkeep0 x hx)
                simp [PA, restrictProto, hinit.2.1 x hx, hAkx], hinit.2.2⟩
            have hliftA : ∀ τ (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
                sysExecValid (rlAllowed P) τ l → (∀ i : Fin l.length, Ak (l[i]).1.src = true ∧ Ak (l[i]).1.dst = true) →
                sysExecValid (rlAllowed PA) τ l := by
              intro τ l; induction l generalizing τ with
              | nil => intro _ _; trivial
              | cons e' r' ihL =>
                intro hv' hsd'; obtain ⟨δ', hδ', hmv'⟩ := hv'.1.1; have h0 := hsd' ⟨0, by simp⟩
                exact ⟨⟨⟨δ', List.mem_filter.2 ⟨hδ', by
                  simp [← hmv', RLTransition.toMove] at h0; simp [h0.1, h0.2]⟩, hmv'⟩,
                  hv'.1.2.1, hv'.1.2.2⟩, ihL _ hv'.2 (fun i => hsd' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)⟩
            have hvPA := hliftA σ₀ (e0 :: rest0) hrun.1 (fun i =>
              ⟨ih _ (hallInS i.val (by omega) _ (sysExecValid_src_true hrun.1 i)), ih _ (hSdst i)⟩)
            have hndPA : RLAbstractExec PA σ₀ (sysNonDesert (e0 :: rest0)) ⟨S, σf.data⟩ := by
              obtain ⟨hv', _, _, hd'⟩ := sysNonDesert_sim (σ₁ := σ₀) (σ₂ := σ₀) (fun _ h => h) rfl hvPA
              exact ⟨hv', AbstractCfg.ext (fun x => congrArg (fun c => c.st x) hndExec.2)
                (fun r => (congrArg (fun d => d r) hd').trans (congrArg (fun c => c.data r) hrun.2))⟩
            have hcA := (uninitCoverSat_iff PA hPAun q).1 ⟨σ₀, _, _, hinitA, hndPA, hq⟩
            have hbcA : computeBC P Ak hdim C q = true := by
              have hEndA : ∀ x, σf.st x = true → Ak x = true ∧ clauseQMinus C x = false := fun x hx =>
                ⟨ih x (hallInS (e0 :: rest0).length (Nat.le_refl _) x (by simpa [sysStateAt, hrun.2] using hx)),
                  by cases hm : clauseQMinus C x; rfl; exact absurd (hqm x hm) (by rw [hx]; decide)⟩
              by_cases hq0 : σ₀.st q = true
              · exact computeBC_complete P Ak hdim hwf C ⟨hvPA, hrun.2⟩ hne hstartW hEndA hdok 0 (Nat.zero_le _) q hq0
              · have hfind : ∀ τ (l : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
                    τ.st q = false → (sysRunFrom τ (sysNonDesert l)).st q = true →
                    ∃ i : Fin l.length, (l[i]).1.dst = q := by
                  intro τ l; induction l generalizing τ with
                  | nil => intro hf ht; simp [sysNonDesert, sysRunFrom, hf] at ht
                  | cons e' r' ihL =>
                    intro hf ht; by_cases hd : e'.1.dst = q
                    · exact ⟨⟨0, by simp⟩, hd⟩
                    · obtain ⟨j, hj⟩ := ihL _ (by simp [sysApplyStep, Ne.symm hd, hf]) ht
                      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
                have hndQ : (sysRunFrom σ₀ (sysNonDesert (e0 :: rest0))).st q = true :=
                  (congrArg (fun c => c.st q) hndExec.2).trans hq
                obtain ⟨i, hi⟩ := hfind σ₀ (e0 :: rest0) (by cases h : σ₀.st q <;> simp_all) hndQ
                have hi' : (e0 :: rest0)[i.val].1.dst = q := hi
                exact computeBC_complete P Ak hdim hwf C ⟨hvPA, hrun.2⟩ hne hstartW hEndA hdok (i.val + 1) i.isLt q (by
                  unfold sysStateAt; rw [List.take_succ_eq_append_getElem i.isLt, sysRunFrom_append]
                  simp [sysRunFrom, sysApplyStep, hi'])
            change stepA Ak q = true; simp [stepA, PA, Ak, ih q hq, hcA, hbcA]
        obtain ⟨q0, hq0⟩ := hinit.1
        simp only [alg2PosStepCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
        refine ⟨⟨hdisj, q0, List.mem_finRange q0, hSsubA P.numStates q0 (hkeep0 q0 hq0)⟩, fun q _ => ?_⟩
        cases hp : clauseQPlus C q
        · simp
        · simp only [Bool.not_true, Bool.false_or]
          exact hSsubA P.numStates q
            (hallInS (e0 :: rest0).length (Nat.le_refl _) q (by simpa [sysStateAt, hrun.2] using hqp q hp))
    · intro hor; rcases (Bool.or_eq_true _ _).mp hor with hzero | hpos
      · simp only [alg2ZeroStepCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hzero
        rcases hzero with ⟨⟨⟨hdisj, hdok0⟩, hqpSub⟩, ⟨q0, _, hq0⟩⟩
        simp only [Bool.not_eq_true'] at hq0
        let σ₀ : RLAbstractCfg P.numStates P.dim P.numData :=
          ⟨fun q => P.initState q && !(clauseQMinus C q), fun _ => P.d0⟩
        refine ⟨σ₀, [], σ₀,
          ⟨⟨q0, by simp [σ₀, hq0.1, hq0.2]⟩, fun q hq => ((Bool.and_eq_true _ _).mp hq).1, fun _ => rfl⟩,
          ⟨trivial, rfl⟩, (evalRLClause_iff_dim1 hdim σ₀ C).2
            ⟨hdisj, fun q hq => ?_, fun q hq => by simp [σ₀, hq], hdok0⟩⟩
        have hpi : P.initState q = true := by simpa [hq] using hqpSub q (List.mem_finRange q)
        have hqmF : clauseQMinus C q = false := by
          unfold clauseDisjoint at hdisj; rw [Bool.not_eq_true', List.any_eq_false] at hdisj
          simpa [hq] using hdisj q (List.mem_finRange q)
        simp [σ₀, hpi, hqmF]
      · simp only [alg2PosStepCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hpos
        rcases hpos with ⟨⟨hdisj, ⟨qA, _, hqA⟩⟩, hqpSub⟩
        let PA := restrictProto P Afinal
        have hPAun : PA.Uninitialized := fun δ hδ => hun δ (List.mem_filter.1 hδ).1
        have hAfixQ : ∀ q, Afinal q = true → uninitCoverSat PA q = true ∧ computeBC P Afinal hdim C q = true := by
          intro q hq; have h1 := congrFun hAfix q; rw [hq] at h1
          simpa [stepA, PA, hq, Bool.and_eq_true] using h1
        have hCsubA : ∀ q, uninitCoverSat PA q = true → Afinal q = true := by
          have hi : ∀ k q, Nat.repeat (uninitStep PA) k PA.initState q = true → Afinal q = true := by
            intro k; induction k with
            | zero => intro q hq; exact ((Bool.and_eq_true _ _).mp hq).2
            | succ k ihk =>
              intro q hq; change uninitStep PA _ q = true at hq
              simp only [uninitStep, Bool.or_eq_true, List.any_eq_true] at hq
              rcases hq with h | ⟨δ, hδ, hc⟩
              · exact ihk q h
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; rcases hc with ⟨⟨_, rfl⟩, _⟩
                exact ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hδ).2).2
          exact hi PA.numStates
        have hAeqC : uninitCoverSat PA = Afinal := funext fun q => by
          cases h1 : uninitCoverSat PA q <;> cases h2 : Afinal q
          · rfl
          · exact absurd (hAfixQ q h2).1 (by rw [h1]; decide)
          · exact absurd (hCsubA q h1) (by rw [h2]; decide)
          · rfl
        have hAeqBC : computeBC P Afinal hdim C = Afinal := funext fun q => by
          cases h1 : computeBC P Afinal hdim C q <;> cases h2 : Afinal q
          · rfl
          · exact absurd (hAfixQ q h2).2 (by rw [h1]; decide)
          · exact absurd (computeBC_sub_A P Afinal hdim C q h1) (by rw [h2]; decide)
          · rfl
        obtain ⟨σ₀, ρ₁, σ₁, hinitA, hrun1, hst1⟩ := uninitCoverSat_simultaneous PA hPAun ⟨qA, hAeqC.symm ▸ hqA⟩
        have hbcSound : IsBCPos PA hdim C (computeBC P Afinal hdim C) :=
          computeBC_sound P Afinal hdim C ⟨qA, hAeqBC.symm ▸ hqA⟩
        rw [hAeqBC] at hbcSound
        obtain ⟨ρ₂, σ₂, _, hrun2, hqm2, hdok2⟩ := hbcSound σ₁.data
        let qpA : Fin PA.numStates → Bool := clauseQPlus C
        obtain ⟨hv2', hr2'⟩ := sysMimicKeeping_correct qpA hrun2.1
        have hσ₁Eq : (⟨Afinal, σ₁.data⟩ : RLAbstractCfg PA.numStates PA.dim PA.numData).unionSt qpA = σ₁ :=
          AbstractCfg.ext (fun q => by
            rw [hst1, hAeqC]; simp only [AbstractCfg.unionSt]
            cases hp : qpA q
            · simp
            · have hqA' : Afinal q = true := by
                have h := hqpSub q (List.mem_finRange q)
                change (!qpA q || Afinal q) = true at h
                rw [hp] at h; simpa using h
              simp [hqA']) (fun _ => rfl)
        have hliftBack : ∀ τ (ρ : List (RegMove (Fin PA.numStates) (Fin PA.dim) (Fin PA.numData) × Bool)),
            sysExecValid (rlAllowed PA) τ ρ → sysExecValid (rlAllowed P) τ ρ := by
          intro τ ρ; induction ρ generalizing τ with
          | nil => intro _; trivial
          | cons e rest ih =>
            intro hv; obtain ⟨δ, hδ, hmv⟩ := hv.1.1
            exact ⟨⟨⟨δ, (List.mem_filter.1 hδ).1, hmv⟩, hv.1.2.1, hv.1.2.2⟩, ih _ hv.2⟩
        have hfullPA : RLAbstractExec PA σ₀ (ρ₁ ++ sysMimicKeeping qpA ρ₂) (σ₂.unionSt qpA) :=
          AbstractExec.append hrun1 ⟨hσ₁Eq ▸ hv2',
            (hσ₁Eq ▸ hr2').trans
              (congrArg (fun c : RLAbstractCfg PA.numStates PA.dim PA.numData => c.unionSt qpA) hrun2.2)⟩
        refine ⟨σ₀, _, σ₂.unionSt qpA,
          ⟨hinitA.1, fun q hq => ((Bool.and_eq_true _ _).mp (hinitA.2.1 q hq)).1, hinitA.2.2⟩,
          ⟨hliftBack _ _ hfullPA.1, hfullPA.2⟩, (evalRLClause_iff_dim1 hdim _ C).2 ⟨hdisj,
            fun q hq => by simp only [AbstractCfg.unionSt, qpA]; exact (Bool.or_eq_true _ _).mpr (Or.inr hq),
            fun q hq => ?_, hdok2⟩⟩
        have hqpF : clauseQPlus C q = false := by
          unfold clauseDisjoint at hdisj; rw [Bool.not_eq_true', List.any_eq_false] at hdisj
          simpa [hq] using hdisj q (List.mem_finRange q)
        cases hs2 : σ₂.st q
        · simp only [AbstractCfg.unionSt, qpA, hs2, Bool.false_or]; exact hqpF
        · have hmF : clauseQMinus C q = false := hqm2 q hs2; rw [hq] at hmF; cases hmF
  constructor
  · rintro ⟨σ₀, ρ, σf, hi, hr, hs⟩
    obtain ⟨C, hC, hsC⟩ := List.any_eq_true.1 hs
    exact List.any_eq_true.2 ⟨C, hC, (hclause C).1 ⟨σ₀, ρ, σf, hi, hr, hsC⟩⟩
  · intro ha; obtain ⟨C, hC, haC⟩ := List.any_eq_true.1 ha
    obtain ⟨σ₀, ρ, σf, hi, hr, hsC⟩ := (hclause C).2 haC
    exact ⟨σ₀, ρ, σf, hi, hr, List.any_eq_true.2 ⟨C, hC, hsC⟩⟩

/-- Literal published `PreviousSymbol` (Bug 3): picks ONLY the first writer `q` in `Δ`. -/
def previousSymbolFirst (P : RLProtocol) (hdim : P.dim = 1)
    (S : Fin P.numStates → Bool) (syms : Fin P.numData → Bool) : Option (Fin P.numStates → Bool) :=
  let perSym (d : Fin P.numData) : Option (Fin P.numStates → Bool) :=
    if !syms d then none else
      let Td := backReadClosure P hdim d S
      match P.trans.find? (fun δ => Td δ.dst && decide (δ.act = .write ⟨0, by omega⟩ d)) with
      | some δ => some (fun q => Td q || decide (q = δ.src))
      | none => none
  (List.finRange P.numData).foldl (fun acc d => match acc, perSym d with
    | none, res => res | some A, none => some A | some A, some B => some (fun q => A q || B q)) none

/-- Buggy `Algorithm 2` variant 1: omits the 0-step acceptance check (`[Waldburger23-E2]` Bug 1). -/
def alg2_buggyNoZero (P : RLProtocol) (hdim : P.dim = 1) (ψ : RLDNF P.numStates P.dim P.numData) : Bool :=
  ψ.any (alg2PosStepCheck P hdim)

/-- Buggy `Algorithm 2` variant 2: omits the `Q_+ ∩ Q_- = ∅` check (`[Waldburger23-E2]` Bug 2). -/
def alg2_buggyNoDisj (P : RLProtocol) (hdim : P.dim = 1) (ψ : RLDNF P.numStates P.dim P.numData) : Bool :=
  ψ.any (fun C =>
    let stepA (A : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
      fun q => A q && uninitCoverSat (restrictProto P A) q && computeBC P A hdim C q
    let Af := Nat.repeat stepA P.numStates (fun _ => true)
    (List.finRange P.numStates).any Af && (List.finRange P.numStates).all (fun q => !clauseQPlus C q || Af q))

/-- Buggy `Algorithm 2` variant 3: uses single-writer `previousSymbolFirst` (`[Waldburger23-E2]` Bug 3). -/
def alg2_buggySingleWriter (P : RLProtocol) (hdim : P.dim = 1) (ψ : RLDNF P.numStates P.dim P.numData) : Bool :=
  ψ.any (fun C =>
    let computeBCBug (A : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
      let PA := restrictProto P A
      match previousSymbolFirst PA hdim (fun q => A q && !(clauseQMinus C q))
          (fun d => clauseDok hdim C d && !decide (d = PA.d0)) with
      | none => fun _ => false
      | some S1 => Nat.repeat (fun S => match previousSymbolFirst PA hdim S (fun d => !decide (d = PA.d0)) with
          | none => S | some S' => fun q => S q || S' q) PA.numStates S1
    let stepA (A : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
      fun q => A q && uninitCoverSat (restrictProto P A) q && computeBCBug A q
    let Af := Nat.repeat stepA P.numStates (fun _ => true)
    clauseDisjoint C && (List.finRange P.numStates).any Af &&
      (List.finRange P.numStates).all (fun q => !clauseQPlus C q || Af q))

/-- **Bug 1 Witness (`[Waldburger23-E2]`):** 0-step positive instance rejected by `alg2_buggyNoZero`
but accepted by repaired `alg2DNFPRP`. -/
theorem alg2_bug1_zero_step_witness :
    let P : RLProtocol := ⟨1, 1, 2, ⟨0, by omega⟩, fun _ => true, []⟩
    let ψ : RLDNF 1 1 2 := [[⟨.populated ⟨0, by omega⟩, true⟩, ⟨.contains ⟨0, by omega⟩ ⟨0, by omega⟩, true⟩]]
    RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = true ∧ alg2_buggyNoZero P rfl ψ = false := by
  intro P ψ
  have hrep : alg2DNFPRP P rfl ψ = true := by decide
  have hbug : alg2_buggyNoZero P rfl ψ = false := by decide
  exact ⟨(alg2DNFPRP_iff P rfl (fun _ h => by cases h) (fun _ h => by cases h) ψ).2 hrep, hrep, hbug⟩

/-- **Bug 2 Witness (`[Waldburger23-E2]`):** Contradictory clause `(q0) ∧ ¬(q0)` falsely accepted by
`alg2_buggyNoDisj` but rejected by repaired `alg2DNFPRP`. -/
theorem alg2_bug2_contradictory_clause_rejected :
    let q0 : Fin 2 := ⟨0, by omega⟩; let q1 : Fin 2 := ⟨1, by omega⟩
    let d0 : Fin 2 := ⟨0, by omega⟩; let d1 : Fin 2 := ⟨1, by omega⟩
    let r0 : Fin 1 := ⟨0, by omega⟩
    let P : RLProtocol := ⟨2, 1, 2, d0, fun q => decide (q = q0), [⟨q0, .write r0 d1, q1⟩, ⟨q1, .write r0 d1, q1⟩]⟩
    let ψ : RLDNF 2 1 2 := [[⟨.populated q0, true⟩, ⟨.populated q0, false⟩]]
    ¬ RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = false ∧ alg2_buggyNoDisj P rfl ψ = true := by
  intro q0 q1 d0 d1 r0 P ψ
  have hrep : alg2DNFPRP P rfl ψ = false := by decide
  have hbug : alg2_buggyNoDisj P rfl ψ = true := by decide
  refine ⟨fun h => ?_, hrep, hbug⟩
  have hwf : P.WellFormed := fun δ hδ r d hwa => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl <;> cases hwa <;> decide
  have hun : P.Uninitialized := fun δ hδ r hra => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl <;> cases hra
  have htrue := (alg2DNFPRP_iff P rfl hwf hun ψ).1 h
  rw [hrep] at htrue; cases htrue

/-- **Bug 3 Witness (`[Waldburger23-E2]`):** 2-writer positive instance falsely rejected by
`alg2_buggySingleWriter` (unreachable writer first in `Δ`) but accepted by repaired `alg2DNFPRP`. -/
theorem alg2_bug3_two_writer_witness :
    let q0 : Fin 3 := ⟨0, by omega⟩; let q1 : Fin 3 := ⟨1, by omega⟩; let q2 : Fin 3 := ⟨2, by omega⟩
    let d0 : Fin 2 := ⟨0, by omega⟩; let d1 : Fin 2 := ⟨1, by omega⟩; let r0 : Fin 1 := ⟨0, by omega⟩
    let P : RLProtocol := ⟨3, 1, 2, d0, fun q => decide (q = q0), [⟨q2, .write r0 d1, q1⟩, ⟨q0, .write r0 d1, q1⟩]⟩
    let ψ : RLDNF 3 1 2 := [[⟨.populated q0, false⟩, ⟨.populated q2, false⟩]]
    RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = true ∧ alg2_buggySingleWriter P rfl ψ = false := by
  intro q0 q1 q2 d0 d1 r0 P ψ
  have hrep : alg2DNFPRP P rfl ψ = true := by decide
  have hbug : alg2_buggySingleWriter P rfl ψ = false := by decide
  have hwf : P.WellFormed := fun δ hδ r d hwa => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl <;> cases hwa <;> decide
  have hun : P.Uninitialized := fun δ hδ r hra => by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl <;> cases hra
  exact ⟨(alg2DNFPRP_iff P rfl hwf hun ψ).2 hrep, hrep, hbug⟩

end Proposition12

/-! ## Section 3: Proposition 13 (Uninitialized `TARGET` `NP`-Hard, Figure 6) -/

section Proposition13

/-- `Figure 6` uninitialized protocol `P_SAT^T(φ)` reducing `3-SAT` to uninitialized `TARGET`
(`Proposition 13`), with explicit trigger register `rg[n]` for `q_0 --write_n(T)--> C_0?`. -/
def pSAT_target (n : Nat) (φ : ThreeCNF n) : RLProtocol :=
  let m := φ.length; let nSt := 1 + (m + 1)
  let q0 : Fin nSt := ⟨0, by omega⟩
  let qCl (i : Fin (m + 1)) : Fin nSt := ⟨1 + i.val, by omega⟩
  let dT : Fin 3 := ⟨1, by omega⟩; let dF : Fin 3 := ⟨2, by omega⟩
  let varLoops := (List.finRange n).flatMap (fun j =>
    let r : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    [⟨q0, .write r dT, q0⟩, ⟨q0, .write r dF, q0⟩])
  let goStep : RLTransition nSt (n + 1) 3 := ⟨q0, .write ⟨n, by omega⟩ dT, qCl ⟨0, by omega⟩⟩
  let clauseReads := (List.finRange m).flatMap (fun i =>
    (List.finRange 3).map (fun k =>
      let lit := clauseLit (φ[i]) k
      ⟨qCl ⟨i.val, by omega⟩, .read ⟨lit.var.val, Nat.lt_succ_of_lt lit.var.isLt⟩
        (if lit.pos then dT else dF), qCl ⟨i.val + 1, by omega⟩⟩))
  { numStates := nSt, dim := n + 1, numData := 3, d0 := ⟨0, by omega⟩
    initState := fun q => decide (q = q0), trans := goStep :: (varLoops ++ clauseReads) }

/-- Target state `qf = C_m?` of `pSAT_target`. -/
def pSAT_target_qf (n : Nat) (φ : ThreeCNF n) : Fin (pSAT_target n φ).numStates :=
  ⟨1 + φ.length, by simp [pSAT_target]⟩

/-- `pSAT_target` is strictly uninitialized (`d_0` is never read). -/
theorem pSAT_target_uninit (n : Nat) (φ : ThreeCNF n) : (pSAT_target n φ).Uninitialized := by
  intro δ hδ r hra; dsimp only [pSAT_target] at hδ
  rcases List.mem_cons.1 hδ with rfl | hmem
  · cases hra
  · rcases List.mem_append.1 hmem with hv | hc
    · obtain ⟨_, _, hj⟩ := List.mem_flatMap.1 hv
      rcases List.mem_cons.1 hj with rfl | hj
      · cases hra
      · rcases List.mem_cons.1 hj with rfl | hj
        · cases hra
        · cases hj
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hc; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hi
      injection hra with _ hdv
      have hv := congrArg Fin.val hdv; dsimp only [pSAT_target] at hv
      split at hv <;> simp at hv

/-- `pSAT_target` is well-formed (never writes `d_0`). -/
theorem pSAT_target_wf (n : Nat) (φ : ThreeCNF n) : (pSAT_target n φ).WellFormed := by
  intro δ hδ r d hwa; dsimp only [pSAT_target] at hδ
  rcases List.mem_cons.1 hδ with rfl | hmem
  · cases hwa; intro h; have hv := congrArg Fin.val h; simp [pSAT_target] at hv
  · rcases List.mem_append.1 hmem with hv | hc
    · obtain ⟨_, _, hj⟩ := List.mem_flatMap.1 hv
      rcases List.mem_cons.1 hj with rfl | hj
      · cases hwa; intro h; have hv := congrArg Fin.val h; simp [pSAT_target] at hv
      · rcases List.mem_cons.1 hj with rfl | hj
        · cases hwa; intro h; have hv := congrArg Fin.val h; simp [pSAT_target] at hv
        · cases hj
    · obtain ⟨_, _, hi⟩ := List.mem_flatMap.1 hc; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi; cases hwa

/-- **Proposition 13 (`3-SAT ->` uninitialized `TARGET`, `Figure 6`).** -/
theorem pSAT_target_iff (n : Nat) (φ : ThreeCNF n) :
    ThreeSAT n φ ↔ RLTarget (pSAT_target n φ) (pSAT_target_qf n φ) := by
  let P := pSAT_target n φ; let m := φ.length
  let q0 : Fin P.numStates := ⟨0, by dsimp [P, pSAT_target]; omega⟩
  let qCl (i : Fin (m + 1)) : Fin P.numStates := ⟨1 + i.val, by dsimp [P, pSAT_target]; omega⟩
  let dT : Fin P.numData := ⟨1, by dsimp [P, pSAT_target]; omega⟩
  let dF : Fin P.numData := ⟨2, by dsimp [P, pSAT_target]; omega⟩
  let regOf (j : Fin n) : Fin P.dim := ⟨j.val, by dsimp [P, pSAT_target]; exact Nat.lt_succ_of_lt j.isLt⟩
  let regGo : Fin P.dim := ⟨n, by dsimp [P, pSAT_target]; omega⟩
  constructor
  · rintro ⟨ν, hsat⟩
    let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨fun q => decide (q = q0), fun _ => P.d0⟩
    have hwr : ∀ (l : List (Fin n)) (σ : RLAbstractCfg P.numStates P.dim P.numData),
        σ.st = (fun q => decide (q = q0)) →
        ∃ ρ σ', RLAbstractExec P σ ρ σ' ∧ σ'.st = (fun q => decide (q = q0)) ∧
          ∀ j : Fin n, σ'.data (regOf j) =
            if j ∈ l then (if ν j then dT else dF) else σ.data (regOf j) := by
      intro l; induction l with
      | nil => intro σ hst; exact ⟨[], σ, ⟨trivial, rfl⟩, hst, fun _ => rfl⟩
      | cons j js ih =>
        intro σ hst
        let dj : Fin P.numData := if ν j then dT else dF
        let δj : RLTransition P.numStates P.dim P.numData := ⟨q0, .write (regOf j) dj, q0⟩
        have hδj : δj ∈ P.trans := List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2
          ⟨j, List.mem_finRange j, by
            dsimp only [δj, dj, q0, regOf, dT, dF]
            cases hν : ν j
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self⟩))
        have hst1 : (sysApplyStep σ δj.toMove false).st = (fun q => decide (q = q0)) := funext fun q => by
          simp only [sysApplyStep, δj, RLTransition.toMove, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hst]
          by_cases hq : q = q0 <;> simp [hq]
        obtain ⟨ρr, σr, hrr, hsr, hdr⟩ := ih (sysApplyStep σ δj.toMove false) hst1
        refine ⟨(δj.toMove, false) :: ρr, σr,
          ⟨⟨⟨⟨δj, hδj, rfl⟩, by simp [hst, δj, RLTransition.toMove], trivial⟩, hrr.1⟩, hrr.2⟩, hsr, fun j' => ?_⟩
        rw [hdr j']; by_cases hm : j' ∈ js
        · simp [hm]
        · by_cases heq : j' = j
          · subst heq; simp [hm, sysApplyStep, δj, RLTransition.toMove, fnUpdate, dj]
          · have hrne : regOf j' ≠ regOf j := fun h =>
              heq (Fin.ext (by have := congrArg Fin.val h; simpa [regOf] using this))
            simp [hm, heq, sysApplyStep, δj, RLTransition.toMove, fnUpdate, hrne]
    obtain ⟨ρw, σw, hrw, hsw, hdw⟩ := hwr (List.finRange n) σ₀ rfl
    let δgo : RLTransition P.numStates P.dim P.numData := ⟨q0, .write regGo dT, qCl ⟨0, by omega⟩⟩
    let σ1 := sysApplyStep σw δgo.toMove true
    have hgo : RLAbstractExec P σw [(δgo.toMove, true)] σ1 :=
      ⟨⟨⟨⟨δgo, List.mem_cons_self, rfl⟩, by simp [hsw, δgo, RLTransition.toMove], trivial⟩, trivial⟩, rfl⟩
    have hσ1st : σ1.st = (fun q => decide (q = qCl ⟨0, by omega⟩)) := funext fun q => by
      simp only [σ1, sysApplyStep, δgo, RLTransition.toMove, Bool.true_and, hsw]
      by_cases hqd : q = qCl ⟨0, by omega⟩
      · simp [hqd]
      · by_cases hq0 : q = q0
        · simp [hq0]
        · simp [hq0]; rfl
    have hσ1d : ∀ j : Fin n, σ1.data (regOf j) = if ν j then dT else dF := fun j => by
      have hne : regOf j ≠ regGo := fun h => by
        have hv : j.val = n := congrArg Fin.val h; have := j.isLt; omega
      simp [σ1, sysApplyStep, δgo, RLTransition.toMove, fnUpdate, hne, hdw j, List.mem_finRange j]
    have hwalk : ∀ c (hc : c ≤ m), ∃ ρc σc, RLAbstractExec P σ1 ρc σc ∧
        σc.st = (fun q => decide (q = qCl ⟨c, by omega⟩)) ∧ σc.data = σ1.data := by
      intro c; induction c with
      | zero => intro _; exact ⟨[], σ1, ⟨trivial, rfl⟩, hσ1st, rfl⟩
      | succ c ih =>
        intro hc; obtain ⟨ρc, σc, hrc, hsc, hdc⟩ := ih (by omega)
        let ci : Fin m := ⟨c, by omega⟩
        have hcs := List.all_eq_true.1 hsat (φ[ci]) (List.getElem_mem ci.isLt)
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, evalThreeLit ν (clauseLit (φ[ci]) k) = true := by
          simp only [evalThreeClause, Bool.or_eq_true] at hcs
          rcases hcs with (h1 | h2) | h3
          · exact ⟨⟨0, by omega⟩, h1⟩
          · exact ⟨⟨1, by omega⟩, h2⟩
          · exact ⟨⟨2, by omega⟩, h3⟩
        let lit := clauseLit (φ[ci]) k
        have hpos : ν lit.var = lit.pos := by
          have hk' : evalThreeLit ν lit = true := hk
          cases hlp : lit.pos
          · simp [evalThreeLit, hlp] at hk'; exact hk'
          · simp [evalThreeLit, hlp] at hk'; exact hk'
        let δc : RLTransition P.numStates P.dim P.numData :=
          ⟨qCl ⟨c, by omega⟩, .read (regOf lit.var)
            (if lit.pos then dT else dF), qCl ⟨c + 1, by omega⟩⟩
        have hδc : δc ∈ P.trans := List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨ci, List.mem_finRange ci, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩))
        have hstep : RLAbstractExec P σc [(δc.toMove, true)] (sysApplyStep σc δc.toMove true) :=
          ⟨⟨⟨⟨δc, hδc, rfl⟩, by simp [hsc, δc, RLTransition.toMove],
            by simp [δc, RLTransition.toMove, hdc, hσ1d lit.var, hpos]⟩, trivial⟩, rfl⟩
        refine ⟨ρc ++ [(δc.toMove, true)], sysApplyStep σc δc.toMove true, hrc.append hstep, funext fun q => ?_,
          by simpa [sysApplyStep, δc, RLTransition.toMove] using hdc⟩
        simp only [sysApplyStep, δc, RLTransition.toMove, Bool.true_and, hsc]
        by_cases hqd : q = qCl ⟨c + 1, by omega⟩
        · simp [hqd]
        · by_cases hqs : q = qCl ⟨c, by omega⟩ <;> simp [hqd, hqs]
    obtain ⟨ρc, σf, hrc, hsf, _⟩ := hwalk m (Nat.le_refl m)
    exact ⟨σ₀, _, σf, ⟨⟨q0, by simp [σ₀]⟩, fun q hq => by dsimp only [P, pSAT_target]; exact hq, fun _ => rfl⟩,
      (hrw.append hgo).append hrc, fun q hne => by
        rw [hsf]; simp only [decide_eq_false_iff_not]; intro hEq; exact hne (hEq.trans rfl)⟩
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, htarget⟩
    have hq0Init : σ₀.st q0 = true := by
      obtain ⟨q, hq⟩ := hinit.1
      have h1 := hinit.2.1 q hq
      have hEq : q = q0 := Fin.ext (congrArg Fin.val (of_decide_eq_true h1))
      exact hEq ▸ hq
    have hq0End : σf.st q0 = false := htarget q0
      (fun h => by have := congrArg Fin.val h; simp [q0, pSAT_target_qf] at this; omega)
    obtain ⟨t, htb, hts, htd, _, htAfter⟩ :=
      sys_last_desert_of_false σ₀ ρ q0 ⟨0, Nat.zero_le _, hq0Init⟩ (hrun.symm ▸ hq0End)
    have hdataStable : ∀ u, t.val + 1 ≤ u → u ≤ ρ.length →
        (sysStateAt σ₀ ρ u).data = (sysStateAt σ₀ ρ (t.val + 1)).data := by
      intro u; induction u with
      | zero => intro h; omega
      | succ u ih =>
        intro h1 h2
        by_cases heq : t.val + 1 = u + 1
        · rw [heq]
        · have hlt : u < ρ.length := by omega
          have hst : sysStateAt σ₀ ρ (u + 1) = sysApplyStep (sysStateAt σ₀ ρ u) (ρ[u]'hlt).1 (ρ[u]'hlt).2 := by
            unfold sysStateAt; rw [List.take_succ_eq_append_getElem hlt, sysRunFrom_append]; rfl
          have hvU : sysStepEnabled (rlAllowed P) (sysStateAt σ₀ ρ u) (ρ[u]'hlt).1 := by
            have h := hval; rw [list_split_at ρ ⟨u, hlt⟩] at h; exact (sysExecValid_append.1 h).2.1
          obtain ⟨δ, hδ, hmv⟩ := hvU.1
          have hnotQ0 : δ.src ≠ q0 := fun hsrc => by
            have hstT := hvU.2.1; rw [← hmv, RLTransition.toMove, hsrc] at hstT
            have hF := htAfter u (by omega) (by omega); rw [hF] at hstT; cases hstT
          have hreadOnly : ∀ r v, (ρ[u]'hlt).1.act ≠ .write r v := by
            intro r v hwa; rw [← hmv] at hwa
            dsimp only [P, pSAT_target] at hδ
            rcases List.mem_cons.1 hδ with rfl | hmem
            · exact hnotQ0 rfl
            · rcases List.mem_append.1 hmem with hv | hc
              · obtain ⟨_, _, hj⟩ := List.mem_flatMap.1 hv
                rcases List.mem_cons.1 hj with rfl | hj
                · exact hnotQ0 rfl
                · rcases List.mem_cons.1 hj with rfl | hj
                  · exact hnotQ0 rfl
                  · cases hj
              · obtain ⟨_, _, hi⟩ := List.mem_flatMap.1 hc; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
                cases hwa
          have hdeq : (sysApplyStep (sysStateAt σ₀ ρ u) (ρ[u]'hlt).1 (ρ[u]'hlt).2).data = (sysStateAt σ₀ ρ u).data := by
            cases ha : (ρ[u]'hlt).1.act with
            | write r v => exact False.elim (hreadOnly r v ha)
            | read _ _ => simp [sysApplyStep, ha]
            | silent => simp [sysApplyStep, ha]
          rw [hst, hdeq, ih (by omega) (by omega)]
    have hqCl0 : (sysStateAt σ₀ ρ (t.val + 1)).st (qCl ⟨0, by omega⟩) = true := by
      have hvT : sysStepEnabled (rlAllowed P) (sysStateAt σ₀ ρ t.val) (ρ[t]).1 := by
        have h := hval; rw [list_split_at ρ t] at h; exact (sysExecValid_append.1 h).2.1
      obtain ⟨δ, hδ, hmv⟩ := hvT.1
      have hst : sysStateAt σ₀ ρ (t.val + 1) = sysApplyStep (sysStateAt σ₀ ρ t.val) (ρ[t.val]).1 (ρ[t.val]).2 := by
        unfold sysStateAt; rw [List.take_succ_eq_append_getElem t.isLt, sysRunFrom_append]; rfl
      have hdst0 : δ.dst = qCl ⟨0, by omega⟩ := by
        dsimp only [P, pSAT_target] at hδ
        rcases List.mem_cons.1 hδ with rfl | hmem
        · rfl
        · rcases List.mem_append.1 hmem with hv | hc
          · obtain ⟨_, _, hj⟩ := List.mem_flatMap.1 hv
            rcases List.mem_cons.1 hj with rfl | hj
            · rw [← hmv] at htd; exact False.elim (htd rfl)
            · rcases List.mem_cons.1 hj with rfl | hj
              · rw [← hmv] at htd; exact False.elim (htd rfl)
              · cases hj
          · obtain ⟨_, _, hi⟩ := List.mem_flatMap.1 hc; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
            rw [← hmv] at hts; have hv := congrArg Fin.val hts; simp [RLTransition.toMove, q0] at hv
      have hmv' : δ.toMove = (ρ[t.val]).1 := hmv
      rw [hst, ← hmv']; simp [sysApplyStep, RLTransition.toMove, hdst0]
    let σmid := sysStateAt σ₀ ρ (t.val + 1)
    let ν : Fin n → Bool := fun j => decide (σmid.data (regOf j) = dT)
    have hstepClause : ∀ c (hc : c ≤ m),
        (∃ s, t.val + 1 ≤ s ∧ s ≤ ρ.length ∧ (sysStateAt σ₀ ρ s).st (qCl ⟨c, by omega⟩) = true) ∧
        (∀ a : Fin m, a.val < c → evalThreeClause ν (φ[a]) = true) := by
      intro c; induction c with
      | zero => intro _; exact ⟨⟨t.val + 1, Nat.le_refl _, t.isLt, hqCl0⟩, fun _ h => by omega⟩
      | succ c ih =>
        intro hc; obtain ⟨⟨s, hs1, hs2, hspop⟩, hprev⟩ := ih (by omega)
        have hEndF : σf.st (qCl ⟨c, by omega⟩) = false := htarget _ (fun h => by
          have := congrArg Fin.val h; simp [qCl, pSAT_target_qf] at this; omega)
        obtain ⟨u, hub, hus, hud, _, huAfter⟩ := sys_last_desert_of_false σ₀ ρ (qCl ⟨c, by omega⟩)
          ⟨s, hs2, hspop⟩ (hrun.symm ▸ hEndF)
        have husGe : t.val + 1 ≤ u.val := by
          apply Classical.byContradiction; intro hlt
          have hF := huAfter s (by omega) hs2; rw [hF] at hspop; cases hspop
        have hvU : sysStepEnabled (rlAllowed P) (sysStateAt σ₀ ρ u.val) (ρ[u]).1 := by
          have h := hval; rw [list_split_at ρ u] at h; exact (sysExecValid_append.1 h).2.1
        obtain ⟨δ, hδ, hmv⟩ := hvU.1
        have hreadSat : evalThreeClause ν (φ[c]'(by omega)) = true ∧ δ.dst = qCl ⟨c + 1, by omega⟩ := by
          dsimp only [P, pSAT_target] at hδ
          rcases List.mem_cons.1 hδ with rfl | hmem
          · rw [← hmv] at hus; have hv := congrArg Fin.val hus; simp [RLTransition.toMove, qCl] at hv; omega
          · rcases List.mem_append.1 hmem with hv | hcr
            · obtain ⟨_, _, hj⟩ := List.mem_flatMap.1 hv
              rcases List.mem_cons.1 hj with rfl | hj
              · rw [← hmv] at hus; have hv := congrArg Fin.val hus; simp [RLTransition.toMove, qCl] at hv; omega
              · rcases List.mem_cons.1 hj with rfl | hj
                · rw [← hmv] at hus; have hv := congrArg Fin.val hus; simp [RLTransition.toMove, qCl] at hv; omega
                · cases hj
            · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hcr; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hi
              rw [← hmv] at hus
              have hiVal : i.val = c := by
                have hv := congrArg Fin.val hus; simp [RLTransition.toMove, qCl] at hv; omega
              have hiEq : i = ⟨c, Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hc⟩ := Fin.ext hiVal
              subst hiEq
              let lit := clauseLit (φ[c]'(by omega)) k
              have hrd : σmid.data (regOf lit.var) = if lit.pos then dT else dF := by
                have h1 := hvU.2.2; rw [← hmv] at h1; simp only [RLTransition.toMove] at h1
                rw [hdataStable u.val husGe (Nat.le_of_lt u.isLt)] at h1; exact h1
              have hlitTrue : evalThreeLit ν lit = true := by
                cases hlp : lit.pos with
                | true => simp [hlp] at hrd; simp [evalThreeLit, hlp, ν, hrd]
                | false =>
                  simp [hlp] at hrd
                  have hne : σmid.data (regOf lit.var) ≠ dT := fun h => by
                    rw [hrd] at h; have hv := congrArg Fin.val h; simp [dF, dT] at hv
                  simp [evalThreeLit, hlp, ν, hne]
              refine ⟨?_, rfl⟩
              have hcl : evalThreeLit ν (clauseLit (φ[c]'(by omega)) k) = true := hlitTrue
              match k, hcl with
              | ⟨0, _⟩, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inl (Or.inl h)
              | ⟨1, _⟩, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inl (Or.inr h)
              | ⟨2, _⟩, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inr h
        have hmv' : δ.toMove = (ρ[u.val]).1 := hmv
        refine ⟨⟨u.val + 1, by omega, u.isLt, ?_⟩, fun a ha => ?_⟩
        · unfold sysStateAt; rw [List.take_succ_eq_append_getElem u.isLt, sysRunFrom_append, sysRunFrom, ← hmv']
          simp [sysRunFrom, sysApplyStep, RLTransition.toMove, hreadSat.2]
        · by_cases haEq : a.val = c
          · have : a = ⟨c, Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hc⟩ := Fin.ext haEq
            subst this; exact hreadSat.1
          · exact hprev a (by omega)
    refine ⟨ν, List.all_eq_true.2 fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (hstepClause m (Nat.le_refl m)).2 ⟨i, hi⟩ hi

end Proposition13

end PNP.Waldburger23RoundlessDichotomyTheorem
