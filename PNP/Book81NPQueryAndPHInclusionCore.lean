/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Book81BoundedQueryPSpaceCore
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Book (1981) Core Simulations: Structured Evaluator, `NP(A) ⊆ NPQUERY(A)`, Savitch Reachability

This module develops machine-level simulations for our development around Ronald V. Book, *"Bounded query machines:
On `NP` and `PSPACE`"*, *Theoretical Computer Science* **15**(1):27–39 (July 1981),
`doi:10.1016/0304-3975(81)90061-x`, entirely inside the concrete `BQMachine` model of
`PNP.Book81BoundedQueryPSpaceCore`:

1. **Verified structured evaluator (`evalSProg_sound`, `EvalSProg`, `EvalWhileN`):**
   every completed `evalSProg` evaluation of a deterministic `SProg` is realized by the compiled flat
   `BQMachine` with the same registers and query transcript and with bounded time and peak space.
2. **Unary polynomial generator and basic inclusions (`polyUnaryProg`, `guessAndRunMachine`):**
   a concrete unary `c * (n + 1) ^ k` bound computation and a guess-and-verify machine yield
   `P(A) ⊆ NP(A)` (`inP_subset_inNP`), `NP(A) ⊆ NPQUERY(A)` (`inNP_subset_inNPBQ`), and
   `co-NP(A) ⊆ co-NPQUERY(A)` (`inCoNP_subset_inCoNPBQ`).
3. **Configuration encoding and short paths (`encodeCfg`, `padWordFront`, `nondetSteps_short`):**
   an injective linear-length configuration encoding and the pigeonhole bound shortening every
   space-`S` path of a well-formed machine below `2 ^ (cfgWidth M S + 1)` steps.
4. **Relativized polynomial-hierarchy levels (`InSigmaK`):** bounded quantifier alternation over a
   concrete `InP A` base predicate, with levels `0` and `1` identified with `P(A)` and `NP(A)`.
5. **Pure Savitch reachability (`savitchReachBool`, `nondetAcceptsSpace_iff_savitch`):**
   midpoint-splitting reachability over padded configurations, sound and complete for
   space-bounded nondeterministic acceptance.
6. **`SProg` building blocks (`unpadProg`, `checkSpaceLeLoop`, `unpackRegsProg`, `packRegsLoop`,
   `dispatchPCGo`):** register-level programs with exact `EvalSProg` specifications.

The deterministic Savitch machine, `NPSPACE(A) = PSPACE(A)`, `PH(A) ⊆ PSPACE(A)`, and the oracle
separations are in `PNP.Book81PositiveRelAndSharpnessTheorem`; both full bidirectional positive
relativizations (`P = PSPACE ↔ ∀ A, P(A) = PQUERY(A)` and `NP = PSPACE ↔ ∀ A, NP(A) = NPQUERY(A)`)
are proved in `PNP.Book81PositiveRelCore` and `PNP.BoundedQueryPSpaceBook81Atlas`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Book81NPQueryAndPHInclusionCore

open PNP.Book81BoundedQueryPSpaceCore

/-! ## Section 1: Verified Structured Evaluator (`evalSProg_sound`, `EvalSProg`) -/

/-- **Master compiler soundness theorem (`evalSProg_sound`):** every completed `evalSProg`
evaluation of a `ValidDet` structured program corresponds to an actual flat `BQMachine`
execution (`DetReach` on `.cont`, or `runDetFuel` on `.halted`) with identical output register
state, identical query transcript, and time/space bounded by `evalSProg`'s accounting. -/
theorem evalSProg_sound {M : BQMachine} {A : Oracle} {fuel off : Nat} {p : SProg} {regs : List Word} {res : EvalRes}
    (hlen : regs.length = M.numRegs)
    (hvalid : ValidDet M.numRegs p)
    (hslice : SliceAt M.code (compile off p) off)
    (heval : evalSProg A fuel p regs = some res) :
    match res with
    | .cont regs' t s tr =>
        regs'.length = M.numRegs ∧
        ∃ t' s', t' ≤ t ∧ s' ≤ s ∧ DetReach M A ⟨off, regs⟩ ⟨off + (compile off p).length, regs'⟩ t' s' tr
    | .halted b t s tr =>
        ∃ fuel' r, runDetFuel M A fuel' ⟨off, regs⟩ = some r ∧
          r.ans = b ∧ r.time ≤ t ∧ r.peakSpace ≤ s ∧ r.transcript = tr := by
  induction fuel generalizing off p regs res with
  | zero => simp [evalSProg] at heval
  | succ fuel ih =>
      cases p with
      | skip =>
          simp only [evalSProg, Option.some.injEq] at heval; subst heval
          exact ⟨hlen, 0, regsSpace regs, le_rfl, le_rfl, detReach_skip regs⟩
      | instr i =>
          rcases hvalid.2 with hs | ⟨b, rfl⟩
          · have hnotHalt : ∀ b, i ≠ .halt b := by intro b hb; subst hb; simp [isStraightLine] at hs
            have heval' : some (EvalRes.cont (execStraight i regs).1 (execStraight i regs).2
                (max (regsSpace regs) (regsSpace (execStraight i regs).1)) []) = some res := by
              cases i <;> simp [isStraightLine, evalSProg] at hs heval ⊢ <;> exact heval
            obtain ⟨rfl⟩ := Option.some.inj heval'
            have hcode : M.code[off]? = some i := hslice.single; have hexec := execInstr_eq_execStraight hs A off regs
            have hreach := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hcode hexec
            have hlen' : (execStraight i regs).1.length = M.numRegs := by
              have hl := execInstr_step1_regs_length hexec; dsimp at hl; omega
            exact ⟨hlen', _, _, le_rfl, le_rfl, by simpa [compile, Cfg.space] using hreach⟩
          · simp only [evalSProg, Option.some.injEq] at heval
            subst heval; have hcode : M.code[off]? = some (.halt b) := hslice.single
            refine ⟨1, ⟨b, 1, regsSpace regs, []⟩, ?_, rfl, le_rfl, le_rfl, rfl⟩
            simp [runDetFuel, BQMachine.step, hcode, execInstr, Cfg.space]
      | seq p1 p2 =>
          simp only [evalSProg] at heval
          cases h1 : evalSProg A fuel p1 regs with
          | none => simp only [h1] at heval; cases heval
          | some r1 =>
              simp only [h1] at heval; have hs1 := ih hlen hvalid.1 (sliceAt_seq_left hslice) h1
              cases r1 with
              | halted b t s tr => simp only [Option.some.injEq] at heval; subst heval; exact hs1
              | cont regs1 t1 s1 tr1 =>
                  obtain ⟨hlen1, t1', s1', ht1, hs1', hreach1⟩ := hs1
                  cases h2 : evalSProg A fuel p2 regs1 with
                  | none => simp only [h2] at heval; cases heval
                  | some r2 =>
                      simp only [h2] at heval; have hs2 := ih hlen1 hvalid.2 (sliceAt_seq_right hslice) h2
                      cases r2 with
                      | halted b t2 s2 tr2 =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨fuel2, r2', hr2', hans2, ht2', hs2', htr2'⟩ := hs2
                          obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hreach1 hr2'
                          refine ⟨fuelAll, _, hrun, hans2, by dsimp; omega,
                            by dsimp; exact max_le (by omega) (by omega),
                            by simp [htr2']⟩
                      | cont regs2 t2 s2 tr2 =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨hlen2, t2', s2', ht2', hs2', hreach2⟩ := hs2
                          exact ⟨hlen2, t1' + t2', max s1' s2', by omega,
                            max_le (by omega) (by omega), detReach_seq hreach1 hreach2⟩
      | ifEmpty r pE pNE =>
          simp only [evalSProg] at heval
          have hSNE : SliceAt M.code (compile (off + 1) pNE) (off + 1) := by
            simpa [compile] using hslice.left.left.right
          have hSE : SliceAt M.code (compile (off + 1 + (compile (off + 1) pNE).length + 1) pE)
              (off + 1 + (compile (off + 1) pNE).length + 1) := by
            have h := hslice.right
            have hidx : off + ([Instr.jz r (off + 1 + (compile (off + 1) pNE).length + 1)] ++ compile (off + 1) pNE ++
                [Instr.jmp (off + 1 + (compile (off + 1) pNE).length + 1 +
                  (compile (off + 1 + (compile (off + 1) pNE).length + 1) pE).length)]).length =
                off + 1 + (compile (off + 1) pNE).length + 1 := by simp; omega
            simpa only [compile, hidx] using h
          split_ifs at heval with hemp
          · have hempty : getReg regs r = [] := List.isEmpty_iff.mp hemp
            cases hE : evalSProg A fuel pE regs with
            | none => simp only [hE] at heval; cases heval
            | some rE =>
                simp only [hE] at heval; have hsE := ih hlen hvalid.2.1 hSE hE
                cases rE with
                | halted b t s tr =>
                    simp only [Option.some.injEq] at heval; subst heval
                    obtain ⟨fuelE, r', hr', hans, ht', hs', htr'⟩ := hsE
                    set eOff := off + 1 + (compile (off + 1) pNE).length + 1
                    have hJ : M.code[off]? = some (.jz r eOff) := by
                      simpa [compile, eOff] using hslice.left.left.left.single
                    have hstep1 : DetReach M A ⟨off, regs⟩ ⟨eOff, regs⟩ 1 (regsSpace regs) [] := by
                      have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                      simpa [Cfg.space, hempty] using hs
                    obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                    exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                      by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                | cont regs' t s tr =>
                    simp only [Option.some.injEq] at heval; subst heval
                    obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsE
                    exact ⟨hlen', _, _, by omega, max_le (by omega) (by omega),
                      detReach_ifEmpty_true hslice hempty hreach⟩
          · have hne : getReg regs r ≠ [] := fun h0 => hemp (by simp [h0])
            cases hNE : evalSProg A fuel pNE regs with
            | none => simp only [hNE] at heval; cases heval
            | some rNE =>
                simp only [hNE] at heval; have hsNE := ih hlen hvalid.2.2 hSNE hNE
                cases rNE with
                | halted b t s tr =>
                    simp only [Option.some.injEq] at heval; subst heval
                    obtain ⟨fuelNE, r', hr', hans, ht', hs', htr'⟩ := hsNE
                    set eOff := off + 1 + (compile (off + 1) pNE).length + 1
                    have hJ : M.code[off]? = some (.jz r eOff) := by
                      simpa [compile, eOff] using hslice.left.left.left.single
                    have hne' : (getReg regs r).isEmpty = false := Bool.eq_false_iff.mpr hemp
                    have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
                      have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                      simpa [Cfg.space, hne'] using hs
                    obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                    exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                      by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                | cont regs' t s tr =>
                    simp only [Option.some.injEq] at heval; subst heval
                    obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsNE
                    exact ⟨hlen', _, _, by omega, max_le (max_le (by omega) (by omega)) (by omega),
                      detReach_ifEmpty_false hslice hne hreach⟩
      | ifHead r pT pF =>
          simp only [evalSProg] at heval
          have hSF : SliceAt M.code (compile (off + 1) pF) (off + 1) := by
            simpa [compile] using hslice.left.left.right
          have hST : SliceAt M.code (compile (off + 1 + (compile (off + 1) pF).length + 1) pT)
              (off + 1 + (compile (off + 1) pF).length + 1) := by
            have h := hslice.right
            have hidx : off + ([Instr.jtrue r (off + 1 + (compile (off + 1) pF).length + 1)] ++
                compile (off + 1) pF ++
                [Instr.jmp (off + 1 + (compile (off + 1) pF).length + 1 +
                  (compile (off + 1 + (compile (off + 1) pF).length + 1) pT).length)]).length =
                off + 1 + (compile (off + 1) pF).length + 1 := by simp; omega
            simpa only [compile, hidx] using h
          cases hget : getReg regs r with
          | cons b rest =>
              cases b with
              | true =>
                  simp only [hget] at heval
                  cases hT : evalSProg A fuel pT regs with
                  | none => simp only [hT] at heval; cases heval
                  | some rT =>
                      simp only [hT] at heval; have hsT := ih hlen hvalid.2.1 hST hT
                      cases rT with
                      | halted ans t s tr =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨fuelT, r', hr', hans, ht', hs', htr'⟩ := hsT
                          set tOff := off + 1 + (compile (off + 1) pF).length + 1
                          have hJ : M.code[off]? = some (.jtrue r tOff) := by
                            simpa [compile, tOff] using hslice.left.left.left.single
                          have hstep1 : DetReach M A ⟨off, regs⟩ ⟨tOff, regs⟩ 1 (regsSpace regs) [] := by
                            have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                            simpa [Cfg.space, hget] using hs
                          obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                          exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                            by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                      | cont regs' t s tr =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsT
                          exact ⟨hlen', _, _, by omega, max_le (by omega) (by omega),
                            detReach_ifHead_true hslice ⟨rest, hget⟩ hreach⟩
              | false =>
                  simp only [hget] at heval
                  cases hF : evalSProg A fuel pF regs with
                  | none => simp only [hF] at heval; cases heval
                  | some rF =>
                      simp only [hF] at heval; have hsF := ih hlen hvalid.2.2 hSF hF
                      cases rF with
                      | halted ans t s tr =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨fuelF, r', hr', hans, ht', hs', htr'⟩ := hsF
                          set tOff := off + 1 + (compile (off + 1) pF).length + 1
                          have hJ : M.code[off]? = some (.jtrue r tOff) := by
                            simpa [compile, tOff] using hslice.left.left.left.single
                          have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
                            have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                            simpa [Cfg.space, hget] using hs
                          obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                          exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                            by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                      | cont regs' t s tr =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsF
                          exact ⟨hlen', _, _, by omega, max_le (max_le (by omega) (by omega)) (by omega),
                            detReach_ifHead_false hslice (Or.inr ⟨rest, hget⟩) hreach⟩
          | nil =>
              simp only [hget] at heval
              cases hF : evalSProg A fuel pF regs with
              | none => simp only [hF] at heval; cases heval
              | some rF =>
                  simp only [hF] at heval; have hsF := ih hlen hvalid.2.2 hSF hF
                  cases rF with
                  | halted ans t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨fuelF, r', hr', hans, ht', hs', htr'⟩ := hsF
                      set tOff := off + 1 + (compile (off + 1) pF).length + 1
                      have hJ : M.code[off]? = some (.jtrue r tOff) := by
                        simpa [compile, tOff] using hslice.left.left.left.single
                      have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
                        have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                        simpa [Cfg.space, hget] using hs
                      obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                      exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                        by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                  | cont regs' t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsF
                      exact ⟨hlen', _, _, by omega, max_le (max_le (by omega) (by omega)) (by omega),
                        detReach_ifHead_false hslice (Or.inl hget) hreach⟩
      | whileNonEmpty r body =>
          simp only [evalSProg] at heval
          have hSB : SliceAt M.code (compile (off + 1) body) (off + 1) := by simpa [compile] using hslice.left.right
          split_ifs at heval with hemp
          · simp only [Option.some.injEq] at heval; subst heval
            exact ⟨hlen, 1, regsSpace regs, le_rfl, le_rfl,
              detReach_whileNonEmpty_exit hslice (List.isEmpty_iff.mp hemp)⟩
          · have hne : getReg regs r ≠ [] := fun h0 => hemp (by simp [h0])
            cases hB : evalSProg A fuel body regs with
            | none => simp only [hB] at heval; cases heval
            | some rB =>
                simp only [hB] at heval; have hsB := ih hlen hvalid.2 hSB hB
                cases rB with
                | halted ans t s tr =>
                    simp only [Option.some.injEq] at heval; subst heval
                    obtain ⟨fuelB, r', hr', hans, ht', hs', htr'⟩ := hsB
                    set endOff := off + 1 + (compile (off + 1) body).length + 1
                    have hJ : M.code[off]? = some (.jz r endOff) := by
                      simpa [compile, endOff] using hslice.left.left.single
                    have hne' : (getReg regs r).isEmpty = false := Bool.eq_false_iff.mpr hemp
                    have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
                      have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
                      simpa [Cfg.space, hne'] using hs
                    obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                    exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                      by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                | cont regs1 t1 s1 tr1 =>
                    obtain ⟨hlen1, t1', s1', ht1', hs1', hreach1⟩ := hsB
                    have hiter := detReach_whileNonEmpty_step hslice hne hreach1
                    cases hW : evalSProg A fuel (.whileNonEmpty r body) regs1 with
                    | none => simp only [hW] at heval; cases heval
                    | some rW =>
                        simp only [hW] at heval; have hsW := ih hlen1 hvalid hslice hW
                        cases rW with
                        | halted ans t2 s2 tr2 =>
                            simp only [Option.some.injEq] at heval; subst heval
                            obtain ⟨fuelW, r', hr', hans, ht2', hs2', htr2'⟩ := hsW
                            obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hiter hr'
                            exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                              by dsimp; exact max_le (max_le (max_le (by omega) (by omega)) (by omega)) (by omega),
                              by simp [htr2']⟩
                        | cont regs2 t2 s2 tr2 =>
                            simp only [Option.some.injEq] at heval; subst heval
                            obtain ⟨hlen2, t2', s2', ht2', hs2', hreach2⟩ := hsW
                            exact ⟨hlen2, _, _, by omega,
                              max_le (max_le (max_le (by omega) (by omega)) (by omega)) (by omega),
                              hiter.trans hreach2⟩
      | whileTrue r body =>
          simp only [evalSProg] at heval
          have hSB : SliceAt M.code (compile (off + 2) body) (off + 2) := by simpa [compile] using hslice.left.right
          cases hget : getReg regs r with
          | nil =>
              simp only [hget, Option.some.injEq] at heval; subst heval
              exact ⟨hlen, 2, regsSpace regs, le_rfl, le_rfl, detReach_whileTrue_exit hslice (Or.inl hget)⟩
          | cons b rest =>
              cases b with
              | false =>
                  simp only [hget, Option.some.injEq] at heval; subst heval
                  exact ⟨hlen, 2, regsSpace regs, le_rfl, le_rfl,
                    detReach_whileTrue_exit hslice (Or.inr ⟨rest, hget⟩)⟩
              | true =>
                  simp only [hget] at heval
                  cases hB : evalSProg A fuel body regs with
                  | none => simp only [hB] at heval; cases heval
                  | some rB =>
                      simp only [hB] at heval; have hsB := ih hlen hvalid.2 hSB hB
                      cases rB with
                      | halted ans t s tr =>
                          simp only [Option.some.injEq] at heval; subst heval
                          obtain ⟨fuelB, r', hr', hans, ht', hs', htr'⟩ := hsB
                          have hJ1 : M.code[off]? = some (.jtrue r (off + 2)) := by
                            have h := hslice.left.left.getElem? (j := 0) (by simp [compile]); simpa [compile] using h
                          have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 2, regs⟩ 1 (regsSpace regs) [] := by
                            have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ1 rfl
                            simpa [Cfg.space, hget] using hs
                          obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                          exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                            by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                      | cont regs1 t1 s1 tr1 =>
                          obtain ⟨hlen1, t1', s1', ht1', hs1', hreach1⟩ := hsB
                          have hiter := detReach_whileTrue_step hslice ⟨rest, hget⟩ hreach1
                          cases hW : evalSProg A fuel (.whileTrue r body) regs1 with
                          | none => simp only [hW] at heval; cases heval
                          | some rW =>
                              simp only [hW] at heval; have hsW := ih hlen1 hvalid hslice hW
                              cases rW with
                              | halted ans t2 s2 tr2 =>
                                  simp only [Option.some.injEq] at heval; subst heval
                                  obtain ⟨fuelW, r', hr', hans, ht2', hs2', htr2'⟩ := hsW
                                  obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hiter hr'
                                  exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                                    by dsimp; exact max_le (max_le (max_le (by omega) (by omega))
                                      (by omega)) (by omega),
                                    by simp [htr2']⟩
                              | cont regs2 t2 s2 tr2 =>
                                  simp only [Option.some.injEq] at heval; subst heval
                                  obtain ⟨hlen2, t2', s2', ht2', hs2', hreach2⟩ := hsW
                                  exact ⟨hlen2, _, _, by omega,
                                    max_le (max_le (max_le (by omega) (by omega)) (by omega)) (by omega),
                                    hiter.trans hreach2⟩
      | queryBranch qReg pT pF =>
          simp only [evalSProg] at heval
          have hSF : SliceAt M.code (compile (off + 1) pF) (off + 1) := by
            simpa [compile] using hslice.left.left.right
          have hST : SliceAt M.code (compile (off + 1 + (compile (off + 1) pF).length + 1) pT)
              (off + 1 + (compile (off + 1) pF).length + 1) := by
            have h := hslice.right
            have hidx : off + ([Instr.query qReg (off + 1 + (compile (off + 1) pF).length + 1)] ++
                compile (off + 1) pF ++
                [Instr.jmp (off + 1 + (compile (off + 1) pF).length + 1 +
                  (compile (off + 1 + (compile (off + 1) pF).length + 1) pT).length)]).length =
                off + 1 + (compile (off + 1) pF).length + 1 := by simp; omega
            simpa only [compile, hidx] using h
          cases hA : A (getReg regs qReg) with
          | true =>
              simp only [hA, ↓reduceIte] at heval
              cases hT : evalSProg A fuel pT regs with
              | none => simp only [hT] at heval; cases heval
              | some rT =>
                  simp only [hT] at heval; have hsT := ih hlen hvalid.2.1 hST hT
                  cases rT with
                  | halted ans t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨fuelT, r', hr', hans, ht', hs', htr'⟩ := hsT
                      set tOff := off + 1 + (compile (off + 1) pF).length + 1
                      have hQ : M.code[off]? = some (.query qReg tOff) := by
                        simpa [compile, tOff] using hslice.left.left.left.single
                      have hstep1 : DetReach M A ⟨off, regs⟩ ⟨tOff, regs⟩ 1 (regsSpace regs)
                          [(getReg regs qReg, true)] := by
                        have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hQ rfl
                        simpa [Cfg.space, hA] using hs
                      obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                      exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                        by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                  | cont regs' t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsT
                      exact ⟨hlen', _, _, by omega, max_le (by omega) (by omega),
                        detReach_queryBranch_true hslice hA hreach⟩
          | false =>
              simp only [hA, Bool.false_eq_true, ↓reduceIte] at heval
              cases hF : evalSProg A fuel pF regs with
              | none => simp only [hF] at heval; cases heval
              | some rF =>
                  simp only [hF] at heval; have hsF := ih hlen hvalid.2.2 hSF hF
                  cases rF with
                  | halted ans t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨fuelF, r', hr', hans, ht', hs', htr'⟩ := hsF
                      set tOff := off + 1 + (compile (off + 1) pF).length + 1
                      have hQ : M.code[off]? = some (.query qReg tOff) := by
                        simpa [compile, tOff] using hslice.left.left.left.single
                      have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs)
                          [(getReg regs qReg, false)] := by
                        have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hQ rfl
                        simpa [Cfg.space, hA] using hs
                      obtain ⟨fuelAll, hrun⟩ := runDetFuel_of_detReach_runDetFuel hstep1 hr'
                      exact ⟨fuelAll, _, hrun, hans, by dsimp; omega,
                        by dsimp; exact max_le (by omega) (by omega), by simp [htr']⟩
                  | cont regs' t s tr =>
                      simp only [Option.some.injEq] at heval; subst heval
                      obtain ⟨hlen', t', s', ht', hs', hreach⟩ := hsF
                      exact ⟨hlen', _, _, by omega, max_le (max_le (by omega) (by omega)) (by omega),
                        detReach_queryBranch_false hslice hA hreach⟩
      | nondetBranch _ _ => exact False.elim hvalid
      | subCall sub baseReg argReg retReg =>
          obtain ⟨_, hwfSub, hfit, harg, hret⟩ := hvalid; simp only [evalSProg] at heval
          cases hsub : runDetFuel sub A fuel (sub.initCfg (getReg regs argReg)) with
          | none => simp only [hsub] at heval; cases heval
          | some r =>
              simp only [hsub, Option.some.injEq] at heval; subst heval
              obtain ⟨regs', hlen', hpres', hclr', hret', _, t', s', ht', hs', hreach⟩ :=
                detReach_subCall hwfSub (by omega) harg hret hslice hsub
              have heq : regs' = setReg (clearRangeRegs regs baseReg sub.numRegs) retReg [r.ans] := by
                apply List.ext_getElem
                · simp [hlen']
                · intro idx h1 h2
                  have hget : ∀ (l : List Word) (i : Nat) (hi : i < l.length), l[i] = getReg l i :=
                    fun l i hi => by simp [getReg, List.getD_eq_getElem?_getD, hi]
                  rw [hget _ idx h1, hget _ idx h2]
                  by_cases hr : idx = retReg
                  · subst hr; rw [hret', getReg_setReg_self (by simp; omega)]
                  · rw [getReg_setReg_ne (Ne.symm hr)]
                    by_cases hin : baseReg ≤ idx ∧ idx < baseReg + sub.numRegs
                    · rw [hclr' idx hin.1 hin.2, getReg_clearRangeRegs_in _ _ _ _ hin.1 hin.2]
                    · have hout : idx < baseReg ∨ baseReg + sub.numRegs ≤ idx := by omega
                      rw [hpres' idx hr hout, getReg_clearRangeRegs_out _ _ _ _ hout]
              dsimp only; rw [← heq]; exact ⟨by omega, t', s', ht', hs', hreach⟩

/-- Top-level corollary: if `evalSProg A fuel p (initRegs R x) = some (.halted b t s tr)` for a
`ValidDet R` program `p`, then `compileMachine R p` halts on `x` with answer `b`, time `≤ t`,
peak space `≤ s`, and transcript `tr`. -/
theorem runDetFuel_compileMachine_of_evalSProg {R : Nat} {p : SProg} {A : Oracle} {x : Word}
    {fuel : Nat} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hvalid : ValidDet R p)
    (heval : evalSProg A fuel p (initRegs R x) = some (.halted b t s tr)) :
    ∃ fuel' r, runDetFuel (compileMachine R p) A fuel' ((compileMachine R p).initCfg x) = some r ∧
      r.ans = b ∧ r.time ≤ t ∧ r.peakSpace ≤ s ∧ r.transcript = tr :=
  evalSProg_sound (M := compileMachine R p) (off := 0) (by simp [compileMachine]) hvalid
    (sliceAt_self (compile 0 p)) heval

/-- Monotonicity of `evalSProg` in `fuel`. -/
theorem evalSProg_mono {A : Oracle} {f₁ f₂ : Nat} {p : SProg} {regs : List Word} {res : EvalRes}
    (hf : f₁ ≤ f₂) (he : evalSProg A f₁ p regs = some res) :
    evalSProg A f₂ p regs = some res := by
  induction f₁ generalizing f₂ p regs res with
  | zero => cases he
  | succ f₁ ih =>
      cases f₂ with
      | zero => omega
      | succ f₂ =>
          have hf' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hf
          cases p with
          | skip => exact he
          | instr i => cases i <;> exact he
          | nondetBranch _ _ => exact he
          | seq p1 p2 =>
              simp only [evalSProg] at he ⊢
              cases h1 : evalSProg A f₁ p1 regs with
              | none => simp only [h1] at he; cases he
              | some r1 =>
                  simp only [h1] at he; simp only [ih hf' h1]
                  cases r1 with
                  | halted _ _ _ _ => exact he
                  | cont regs1 _ _ _ =>
                      cases h2 : evalSProg A f₁ p2 regs1 with
                      | none => simp only [h2] at he; cases he
                      | some r2 => simp only [h2] at he; simp only [ih hf' h2]; exact he
          | ifEmpty r pE pNE =>
              simp only [evalSProg] at he ⊢; split_ifs at he ⊢
              · cases hE : evalSProg A f₁ pE regs with
                | none => simp only [hE] at he; cases he
                | some rE => simp only [hE] at he; simp only [ih hf' hE]; exact he
              · cases hNE : evalSProg A f₁ pNE regs with
                | none => simp only [hNE] at he; cases he
                | some rNE => simp only [hNE] at he; simp only [ih hf' hNE]; exact he
          | ifHead r pT pF =>
              simp only [evalSProg] at he ⊢
              cases hget : getReg regs r with
              | nil =>
                  simp only [hget] at he
                  cases hF : evalSProg A f₁ pF regs with
                  | none => simp only [hF] at he; cases he
                  | some rF => simp only [hF] at he; simp only [ih hf' hF]; exact he
              | cons b rest =>
                  simp only [hget] at he
                  cases b with
                  | true =>
                      cases hT : evalSProg A f₁ pT regs with
                      | none => simp only [hT] at he; cases he
                      | some rT => simp only [hT] at he; simp only [ih hf' hT]; exact he
                  | false =>
                      cases hF : evalSProg A f₁ pF regs with
                      | none => simp only [hF] at he; cases he
                      | some rF => simp only [hF] at he; simp only [ih hf' hF]; exact he
          | whileNonEmpty r body =>
              simp only [evalSProg] at he ⊢; split_ifs at he ⊢
              · exact he
              · cases hB : evalSProg A f₁ body regs with
                | none => simp only [hB] at he; cases he
                | some rB =>
                    simp only [hB] at he; simp only [ih hf' hB]
                    cases rB with
                    | halted _ _ _ _ => exact he
                    | cont regs1 _ _ _ =>
                        cases hW : evalSProg A f₁ (.whileNonEmpty r body) regs1 with
                        | none => simp only [hW] at he; cases he
                        | some rW => simp only [hW] at he; simp only [ih hf' hW]; exact he
          | whileTrue r body =>
              simp only [evalSProg] at he ⊢
              cases hget : getReg regs r with
              | nil => simp only [hget] at he; exact he
              | cons b rest =>
                  simp only [hget] at he
                  cases b with
                  | false => exact he
                  | true =>
                      cases hB : evalSProg A f₁ body regs with
                      | none => simp only [hB] at he; cases he
                      | some rB =>
                          simp only [hB] at he; simp only [ih hf' hB]
                          cases rB with
                          | halted _ _ _ _ => exact he
                          | cont regs1 _ _ _ =>
                              cases hW : evalSProg A f₁ (.whileTrue r body) regs1 with
                              | none => simp only [hW] at he; cases he
                              | some rW => simp only [hW] at he; simp only [ih hf' hW]; exact he
          | queryBranch qReg pT pF =>
              simp only [evalSProg] at he ⊢; split_ifs at he ⊢
              · cases hT : evalSProg A f₁ pT regs with
                | none => simp only [hT] at he; cases he
                | some rT => simp only [hT] at he; simp only [ih hf' hT]; exact he
              · cases hF : evalSProg A f₁ pF regs with
                | none => simp only [hF] at he; cases he
                | some rF => simp only [hF] at he; simp only [ih hf' hF]; exact he
          | subCall sub baseReg argReg retReg =>
              simp only [evalSProg] at he ⊢
              cases hsub : runDetFuel sub A f₁ (sub.initCfg (getReg regs argReg)) with
              | none => simp only [hsub] at he; cases he
              | some r => simp only [hsub] at he; simp only [runDetFuel_mono hf' hsub]; exact he

/-- Fuel-free big-step helper: `EvalSProg A p regs res` asserts `∃ fuel, evalSProg A fuel p regs = some res`. -/
def EvalSProg (A : Oracle) (p : SProg) (regs : List Word) (res : EvalRes) : Prop :=
  ∃ fuel, evalSProg A fuel p regs = some res

/-- Compositional `seq` rule for `EvalSProg` (`.cont` → `.cont`). -/
theorem EvalSProg.seq_cont {A : Oracle} {p1 p2 : SProg} {regs regs1 regs2 : List Word}
    {t1 s1 t2 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (h1 : EvalSProg A p1 regs (.cont regs1 t1 s1 tr1))
    (h2 : EvalSProg A p2 regs1 (.cont regs2 t2 s2 tr2)) :
    EvalSProg A (.seq p1 p2) regs (.cont regs2 (t1 + t2) (max s1 s2) (tr1 ++ tr2)) := by
  obtain ⟨f1, hf1⟩ := h1; obtain ⟨f2, hf2⟩ := h2; refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalSProg, evalSProg_mono (le_max_left f1 f2) hf1, evalSProg_mono (le_max_right f1 f2) hf2]

/-- Compositional `seq` rule for `EvalSProg` (`.cont` → `.halted`). -/
theorem EvalSProg.seq_halt {A : Oracle} {p1 p2 : SProg} {regs regs1 : List Word}
    {b : Bool} {t1 s1 t2 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (h1 : EvalSProg A p1 regs (.cont regs1 t1 s1 tr1))
    (h2 : EvalSProg A p2 regs1 (.halted b t2 s2 tr2)) :
    EvalSProg A (.seq p1 p2) regs (.halted b (t1 + t2) (max s1 s2) (tr1 ++ tr2)) := by
  obtain ⟨f1, hf1⟩ := h1; obtain ⟨f2, hf2⟩ := h2; refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalSProg, evalSProg_mono (le_max_left f1 f2) hf1, evalSProg_mono (le_max_right f1 f2) hf2]

/-- Straight-line single-instruction rule for `EvalSProg`. -/
theorem EvalSProg.straight {A : Oracle} {i : Instr} (hi : isStraightLine i = true) (regs : List Word) :
    EvalSProg A (.instr i) regs
      (.cont (execStraight i regs).1 (execStraight i regs).2
        (max (regsSpace regs) (regsSpace (execStraight i regs).1)) []) := by
  refine ⟨1, ?_⟩; cases i <;> simp [isStraightLine, evalSProg] at hi ⊢

/-- Halt-instruction rule for `EvalSProg`. -/
theorem EvalSProg.halt (A : Oracle) (b : Bool) (regs : List Word) :
    EvalSProg A (.instr (.halt b)) regs (.halted b 1 (regsSpace regs) []) :=
  ⟨1, rfl⟩

/-- `subCall` rule for `EvalSProg`. -/
theorem EvalSProg.subCall {A : Oracle} {sub : BQMachine} {baseReg argReg retReg fuel : Nat}
    {regs : List Word} {r : DetResult}
    (hr : runDetFuel sub A fuel (sub.initCfg (getReg regs argReg)) = some r) :
    EvalSProg A (.subCall sub baseReg argReg retReg) regs
      (.cont (setReg (clearRangeRegs regs baseReg sub.numRegs) retReg [r.ans])
        (r.time + 2 * sub.numRegs + (getReg regs argReg).length + 7)
        (regsSpace regs + r.peakSpace + (getReg regs argReg).length + 1) r.transcript) :=
  ⟨fuel + 1, by simp [evalSProg, hr]⟩

/-- Skip rule for `EvalSProg`. -/
theorem EvalSProg.skip (A : Oracle) (regs : List Word) : EvalSProg A .skip regs (.cont regs 0 (regsSpace regs) []) :=
  ⟨1, rfl⟩

/-- `ifEmpty` rule when `getReg regs r = []` (`.cont`). -/
theorem EvalSProg.ifEmpty_nil_cont {A : Oracle} {r : Nat} {pE pNE : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hempty : getReg regs r = []) (h : EvalSProg A pE regs (.cont regs' t s tr)) :
    EvalSProg A (.ifEmpty r pE pNE) regs
      (.cont regs' (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hempty, hf]⟩

/-- `ifEmpty` rule when `getReg regs r = []` (`.halted`). -/
theorem EvalSProg.ifEmpty_nil_halt {A : Oracle} {r : Nat} {pE pNE : SProg}
    {regs : List Word} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hempty : getReg regs r = []) (h : EvalSProg A pE regs (.halted b t s tr)) :
    EvalSProg A (.ifEmpty r pE pNE) regs
      (.halted b (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hempty, hf]⟩

/-- `ifEmpty` rule when `getReg regs r ≠ []` (`.cont`). -/
theorem EvalSProg.ifEmpty_cons_cont {A : Oracle} {r : Nat} {pE pNE : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hne : getReg regs r ≠ []) (h : EvalSProg A pNE regs (.cont regs' t s tr)) :
    EvalSProg A (.ifEmpty r pE pNE) regs
      (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr) := by
  obtain ⟨f, hf⟩ := h
  have hne' : (getReg regs r).isEmpty = false := by
    cases hx : getReg regs r with
    | nil => exact absurd hx hne
    | cons _ _ => rfl
  exact ⟨f + 1, by simp [evalSProg, hne', hf]⟩

/-- `ifEmpty` rule when `getReg regs r ≠ []` (`.halted`). -/
theorem EvalSProg.ifEmpty_cons_halt {A : Oracle} {r : Nat} {pE pNE : SProg}
    {regs : List Word} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hne : getReg regs r ≠ []) (h : EvalSProg A pNE regs (.halted b t s tr)) :
    EvalSProg A (.ifEmpty r pE pNE) regs
      (.halted b (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h
  have hne' : (getReg regs r).isEmpty = false := by
    cases hx : getReg regs r with
    | nil => exact absurd hx hne
    | cons _ _ => rfl
  exact ⟨f + 1, by simp [evalSProg, hne', hf]⟩

/-- `ifHead` rule when `getReg regs r = true :: rest` (`.cont`). -/
theorem EvalSProg.ifHead_true_cont {A : Oracle} {r : Nat} {pT pF : SProg}
    {regs regs' : List Word} {rest : Word} {t s : Nat} {tr : List (Word × Bool)}
    (ht : getReg regs r = true :: rest) (h : EvalSProg A pT regs (.cont regs' t s tr)) :
    EvalSProg A (.ifHead r pT pF) regs
      (.cont regs' (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, ht, hf]⟩

/-- `ifHead` rule when `getReg regs r = true :: rest` (`.halted`). -/
theorem EvalSProg.ifHead_true_halt {A : Oracle} {r : Nat} {pT pF : SProg}
    {regs : List Word} {rest : Word} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (ht : getReg regs r = true :: rest) (h : EvalSProg A pT regs (.halted b t s tr)) :
    EvalSProg A (.ifHead r pT pF) regs
      (.halted b (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, ht, hf]⟩

/-- `ifHead` rule when `getReg regs r` does not start with `true` (`.cont`). -/
theorem EvalSProg.ifHead_false_cont {A : Oracle} {r : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hf0 : ∀ rest, getReg regs r ≠ true :: rest)
    (h : EvalSProg A pF regs (.cont regs' t s tr)) :
    EvalSProg A (.ifHead r pT pF) regs
      (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr) := by
  obtain ⟨f, hf⟩ := h; refine ⟨f + 1, ?_⟩
  cases hget : getReg regs r with
  | nil => simp [evalSProg, hget, hf]
  | cons b rest =>
      cases b with
      | true => exact absurd hget (hf0 rest)
      | false => simp [evalSProg, hget, hf]

/-- `ifHead` rule when `getReg regs r` does not start with `true` (`.halted`). -/
theorem EvalSProg.ifHead_false_halt {A : Oracle} {r : Nat} {pT pF : SProg}
    {regs : List Word} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hf0 : ∀ rest, getReg regs r ≠ true :: rest)
    (h : EvalSProg A pF regs (.halted b t s tr)) :
    EvalSProg A (.ifHead r pT pF) regs
      (.halted b (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h; refine ⟨f + 1, ?_⟩
  cases hget : getReg regs r with
  | nil => simp [evalSProg, hget, hf]
  | cons b' rest =>
      cases b' with
      | true => exact absurd hget (hf0 rest)
      | false => simp [evalSProg, hget, hf]

/-- `whileNonEmpty` exit rule when `getReg regs r = []`. -/
theorem EvalSProg.whileNonEmpty_nil {A : Oracle} {r : Nat} {body : SProg}
    {regs : List Word} (hempty : getReg regs r = []) :
    EvalSProg A (.whileNonEmpty r body) regs (.cont regs 1 (regsSpace regs) []) :=
  ⟨1, by simp [evalSProg, hempty]⟩

/-- `whileNonEmpty` step rule when `getReg regs r ≠ []`. -/
theorem EvalSProg.whileNonEmpty_step {A : Oracle} {r : Nat} {body : SProg}
    {regs regs1 regs2 : List Word} {t1 s1 t2 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (hne : getReg regs r ≠ [])
    (h1 : EvalSProg A body regs (.cont regs1 t1 s1 tr1))
    (h2 : EvalSProg A (.whileNonEmpty r body) regs1 (.cont regs2 t2 s2 tr2)) :
    EvalSProg A (.whileNonEmpty r body) regs
      (.cont regs2 (1 + t1 + 1 + t2) (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2)) := by
  obtain ⟨f1, hf1⟩ := h1; obtain ⟨f2, hf2⟩ := h2
  have hne' : (getReg regs r).isEmpty = false := by
    cases hx : getReg regs r with
    | nil => exact absurd hx hne
    | cons _ _ => rfl
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalSProg, hne', Bool.false_eq_true, ↓reduceIte,
    evalSProg_mono (le_max_left f1 f2) hf1, evalSProg_mono (le_max_right f1 f2) hf2]

/-- `whileNonEmpty` bounded-step relation: `EvalWhileN A r body n regs regs' t s tr` records
`n` non-empty iterations of `body` with cumulative time `t`, peak space `s`, and transcript `tr`. -/
inductive EvalWhileN (A : Oracle) (r : Nat) (body : SProg) :
    Nat → List Word → List Word → Nat → Nat → List (Word × Bool) → Prop where
  | zero (regs : List Word) : EvalWhileN A r body 0 regs regs 0 (regsSpace regs) []
  | step {n : Nat} {regs regs1 regs2 : List Word} {t1 s1 t2 s2 : Nat}
      {tr1 tr2 : List (Word × Bool)} :
      getReg regs r ≠ [] →
      EvalSProg A body regs (.cont regs1 t1 s1 tr1) →
      EvalWhileN A r body n regs1 regs2 t2 s2 tr2 →
      EvalWhileN A r body (n + 1) regs regs2 (1 + t1 + 1 + t2)
        (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2)

/-- Transitivity of `EvalWhileN` (composing `n1` and `n2` loop iterations). -/
theorem EvalWhileN.trans {A : Oracle} {r : Nat} {body : SProg} {n1 n2 : Nat} {regs0 regs1 regs2 : List Word}
    {t1 s1 t2 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (h1 : EvalWhileN A r body n1 regs0 regs1 t1 s1 tr1)
    (h2 : EvalWhileN A r body n2 regs1 regs2 t2 s2 tr2) :
    ∃ t s, t ≤ t1 + t2 ∧ s ≤ max s1 s2 ∧ EvalWhileN A r body (n1 + n2) regs0 regs2 t s (tr1 ++ tr2) := by
  induction h1 with
  | zero regs => refine ⟨t2, s2, by omega, le_max_right _ _, by simpa using h2⟩
  | @step n regs regsA regsB tA sA tB sB trA trB hne hbody hrest ih =>
      obtain ⟨t', s', ht', hs', htr'⟩ := ih h2
      refine ⟨1 + tA + 1 + t', max (max (max (regsSpace regs) sA) (regsSpace regsA)) s', by omega, ?_, ?_⟩
      · repeat apply max_le
        · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_left _ _) (le_max_left _ _)))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans hs' (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      · have heq : n + 1 + n2 = (n + n2) + 1 := by omega
        rw [heq, List.append_assoc]; exact EvalWhileN.step hne hbody htr'

/-- Converting a terminating `EvalWhileN` (where the guard register becomes empty) to `EvalSProg`. -/
theorem EvalWhileN.toEvalSProg {A : Oracle} {r : Nat} {body : SProg}
    {n : Nat} {regs0 regsEnd : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (h : EvalWhileN A r body n regs0 regsEnd t s tr)
    (hempty : getReg regsEnd r = []) :
    ∃ t' s', t' ≤ t + 1 ∧ s' ≤ s ∧ EvalSProg A (.whileNonEmpty r body) regs0 (.cont regsEnd t' s' tr) := by
  induction h with
  | zero regs => exact ⟨1, regsSpace regs, by omega, le_rfl, EvalSProg.whileNonEmpty_nil hempty⟩
  | @step n regs regs1 regs2 t1 s1 t2 s2 tr1 tr2 hne hbody hrest ih =>
      obtain ⟨t', s', ht', hs', hev⟩ := ih hempty
      refine ⟨1 + t1 + 1 + t', max (max (max (regsSpace regs) s1) (regsSpace regs1)) s',
        by omega, ?_, EvalSProg.whileNonEmpty_step hne hbody hev⟩
      repeat apply max_le
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans hs' (le_max_right _ _)

/-- `queryBranch` rule for `EvalSProg` when `A (getReg regs qReg) = true` (`.cont`). -/
theorem EvalSProg.queryBranch_true_cont {A : Oracle} {qReg : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hA : A (getReg regs qReg) = true) (h : EvalSProg A pT regs (.cont regs' t s tr)) :
    EvalSProg A (.queryBranch qReg pT pF) regs
      (.cont regs' (1 + t) (max (regsSpace regs) s) ((getReg regs qReg, true) :: tr)) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hA, hf]⟩

/-- `queryBranch` rule for `EvalSProg` when `A (getReg regs qReg) = false` (`.cont`). -/
theorem EvalSProg.queryBranch_false_cont {A : Oracle} {qReg : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hA : A (getReg regs qReg) = false) (h : EvalSProg A pF regs (.cont regs' t s tr)) :
    EvalSProg A (.queryBranch qReg pT pF) regs
      (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs'))
        ((getReg regs qReg, false) :: tr)) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hA, hf]⟩

/-! ## Section 2: Unary Polynomial Generator & `P(A) ⊆ NP(A) ⊆ NPQUERY(A)` -/

/-- `P(A) ⊆ NP(A)`: every deterministic polynomial-time decider `M` induces a total
polynomial-time verifier `V` that unpairs `pairWord x w` and runs `M` on `x`. -/
theorem inP_subset_inNP {A : Oracle} {L : Word → Bool} (h : InP A L) : InNP A L := by
  obtain ⟨M, T, hDet, hwf, ⟨cT, kT, hT⟩, hrun⟩ := h; let R := 4 + M.numRegs
  let prog : SProg := .seq (.instr (.unpair 0 1 2 3))
      (.ifHead 3 (.seq (.subCall M 4 1 3) (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))))
        (.instr (.halt false)))
  have hvalid : ValidDet R prog := by
    have h1 : 1 ≤ M.numRegs := hwf.1; simp only [prog, ValidDet, Instr.regsBelow, isStraightLine, R]
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl trivial⟩, by omega,
      ⟨⟨hDet, hwf, by omega, by omega, by omega⟩, by omega,
        ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
      ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩
  let V := compileMachine R prog; have hVdet : V.IsDet := compileMachine_isDet R prog (validDet_isDet hvalid)
  have hVwf : V.WellFormed := compileMachine_wellFormed (by omega) (validDet_wellScoped hvalid)
  let TV : Nat → Nat := fun n => cT * (n + 1) ^ kT + 2 * M.numRegs + 2 * n + 15
  have hTV : PolyBound TV := by
    refine polyBound_add (polyBound_add (polyBound_add ⟨cT, kT, fun _ => le_rfl⟩ (polyBound_const (2 * M.numRegs)))
      (polyBound_mul (polyBound_const 2) polyBound_id)) (polyBound_const 15)
  have hVeval : ∀ u : Word, DetHaltsTime V A u (TV u.length)
        (match unpairWord u with | none => false | some (x, _) => L x) := by
    intro u; let regs0 := initRegs R u; have hlen0 : regs0.length = R := initRegs_length R u
    have hu0 : getReg regs0 0 = u := getReg_initRegs_zero (by omega) u
    cases hunp : unpairWord u with
    | none =>
        have hev : EvalSProg A prog regs0
            (.halted false (u.length + 2 + (1 + 1)) (max (max (regsSpace regs0) (regsSpace (setReg regs0 3 [false])))
                (max (regsSpace (setReg regs0 3 [false])) (regsSpace (setReg regs0 3 [false]))))
              []) := by
          have h1 := EvalSProg.straight (A := A) (i := .unpair 0 1 2 3) rfl regs0
          simp only [execStraight, hu0, hunp] at h1
          have h2 : EvalSProg A
              (.ifHead 3 (.seq (.subCall M 4 1 3) (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))))
                (.instr (.halt false)))
              (setReg regs0 3 [false])
              (.halted false (1 + 1)
                (max (regsSpace (setReg regs0 3 [false])) (regsSpace (setReg regs0 3 [false]))) []) := by
            refine ⟨2, ?_⟩; simp [evalSProg, getReg_setReg_self (by omega : 3 < regs0.length)]
          exact h1.seq_halt h2
        obtain ⟨fuel, hf⟩ := hev
        obtain ⟨fuel', r, hr, hans, htime, _, _⟩ := runDetFuel_compileMachine_of_evalSProg hvalid hf
        exact ⟨fuel', r, hr, hans, by dsimp [TV]; omega⟩
    | some xw =>
        rcases xw with ⟨x, w⟩
        have hxle : x.length ≤ u.length := by have hs := unpairWord_length_sum hunp; omega
        obtain ⟨fuelM, rM, hrM, hansM, htimeM⟩ := hrun x
        have hTM : rM.time ≤ cT * (u.length + 1) ^ kT := le_trans htimeM (le_trans (hT x.length)
            (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) kT)))
        let regs1 := setReg (setReg (setReg regs0 1 x) 2 w) 3 [true]
        have h1 : EvalSProg A (.instr (.unpair 0 1 2 3)) regs0
            (.cont regs1 (u.length + 2) (max (regsSpace regs0) (regsSpace regs1)) []) := by
          have h := EvalSProg.straight (A := A) (i := .unpair 0 1 2 3) rfl regs0
          simpa [execStraight, hu0, hunp, regs1] using h
        have hreg1_1 : getReg regs1 1 = x := by
          simp [regs1, getReg_setReg_ne (by omega : (3 : Nat) ≠ 1), getReg_setReg_ne (by omega : (2 : Nat) ≠ 1),
            getReg_setReg_self (by omega : 1 < regs0.length)]
        have hreg1_3 : getReg regs1 3 = [true] :=
          getReg_setReg_self (by rw [setReg_length, setReg_length, hlen0]; omega) [true]
        have hsub : EvalSProg A (.subCall M 4 1 3) regs1
            (.cont (setReg (clearRangeRegs regs1 4 M.numRegs) 3 [rM.ans]) (rM.time + 2 * M.numRegs + x.length + 7)
              (regsSpace regs1 + rM.peakSpace + x.length + 1) rM.transcript) := by
          have h := EvalSProg.subCall (A := A) (baseReg := 4) (argReg := 1) (retReg := 3)
            (regs := regs1) (by rw [hreg1_1]; exact hrM)
          simpa [hreg1_1] using h
        let regs2 := setReg (clearRangeRegs regs1 4 M.numRegs) 3 [rM.ans]
        have hreg2_3 : getReg regs2 3 = [rM.ans] := getReg_setReg_self (by simp [regs1, hlen0, R]; omega) [rM.ans]
        have hbr : EvalSProg A (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))) regs2
            (.halted rM.ans (1 + 1) (max (regsSpace regs2) (regsSpace regs2)) []) := by
          refine ⟨2, ?_⟩; cases h : rM.ans <;> simp [evalSProg, hreg2_3, h]
        have hthen := hsub.seq_halt hbr
        have hif : EvalSProg A
            (.ifHead 3 (.seq (.subCall M 4 1 3) (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))))
              (.instr (.halt false))) regs1
            (.halted rM.ans (1 + (rM.time + 2 * M.numRegs + x.length + 7 + (1 + 1))) (max (regsSpace regs1)
                (max (regsSpace regs1 + rM.peakSpace + x.length + 1) (max (regsSpace regs2) (regsSpace regs2))))
              (rM.transcript ++ [])) := by
          obtain ⟨f, hf⟩ := hthen; exact ⟨f + 1, by simp [evalSProg, hreg1_3, hf]⟩
        obtain ⟨fuel, hf⟩ := h1.seq_halt hif
        obtain ⟨fuel', r, hr, hans, htime, _, _⟩ := runDetFuel_compileMachine_of_evalSProg hvalid hf
        refine ⟨fuel', r, hr, by rw [hans, hansM], ?_⟩; dsimp [TV]; omega
  refine ⟨V, TV, 0, 0, hVdet, hVwf, hTV, fun u => ⟨_, hVeval u⟩, fun x => ?_⟩; constructor
  · intro hx; refine ⟨[], by simp, ?_⟩; have hv := hVeval (pairWord x []); simpa [hx] using hv
  · intro ⟨w, _, htrue⟩; have hv := hVeval (pairWord x w); simp only [unpairWord_pairWord] at hv
    obtain ⟨f1, r1, hr1, ha1, _⟩ := htrue; obtain ⟨f2, r2, hr2, ha2, _⟩ := hv
    have heq := runDetFuel_unique hr1 hr2; rw [heq] at ha1; exact ha2.symm.trans ha1

/-- Overwriting the same register twice keeps only the second write. -/
theorem setReg_setReg_self (regs : List Word) (r : Nat) (w1 w2 : Word) :
    setReg (setReg regs r w1) r w2 = setReg regs r w2 := by
  simp [setReg, List.set_set]

/-- Build the constant unary word `List.replicate c true` in register `dst`. -/
def constUnaryProg (c dst : Nat) : SProg := match c with
  | 0 => .instr (.clear dst)
  | c + 1 => .seq (constUnaryProg c dst) (.instr (.push dst true))

/-- `constUnaryProg c dst` is `ValidDet R` whenever `dst < R`. -/
theorem validDet_constUnaryProg {R c dst : Nat} (hdst : dst < R) : ValidDet R (constUnaryProg c dst) := by
  induction c with
  | zero => exact ⟨hdst, Or.inl rfl⟩
  | succ c ih => exact ⟨ih, ⟨hdst, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` semantics of `constUnaryProg c dst`. -/
theorem evalSProg_constUnaryProg (A : Oracle) (c dst : Nat) (regs : List Word) (hdst : dst < regs.length) :
    ∃ t s, t ≤ c + 1 ∧ s ≤ regsSpace regs + c ∧ EvalSProg A (constUnaryProg c dst) regs
        (.cont (setReg regs dst (List.replicate c true)) t s []) := by
  induction c with
  | zero =>
      refine ⟨1, max (regsSpace regs) (regsSpace (setReg regs dst [])), le_rfl, ?_, ?_⟩
      · have h0 := regsSpace_setReg_le regs dst []
        simp only [List.length_nil, Nat.add_zero] at h0; exact max_le le_rfl h0
      · simpa [constUnaryProg, execStraight] using EvalSProg.straight (A := A) (i := .clear dst) rfl regs
  | succ c ih =>
      obtain ⟨t, s, ht, hs, hev⟩ := ih; let r1 := setReg regs dst (List.replicate c true)
      have hpush := EvalSProg.straight (A := A) (i := .push dst true) rfl r1
      have hget : getReg r1 dst = List.replicate c true := getReg_setReg_self hdst _
      have hset : setReg r1 dst (true :: List.replicate c true) = setReg regs dst (List.replicate (c + 1) true) := by
        simp [r1, setReg_setReg_self, List.replicate_succ]
      simp only [execStraight, hget, hset] at hpush; have hseq := hev.seq_cont hpush
      refine ⟨t + 1, max s (max (regsSpace r1)
        (regsSpace (setReg regs dst (List.replicate (c + 1) true)))), by omega, ?_, ?_⟩
      · have hsp1 : regsSpace r1 ≤ regsSpace regs + c := by
          simpa [r1, List.length_replicate] using regsSpace_setReg_le regs dst (List.replicate c true)
        have hsp2 := regsSpace_setReg_le regs dst (List.replicate (c + 1) true)
        simp only [List.length_replicate] at hsp2; exact max_le (by omega) (max_le (by omega) (by omega))
      · simpa [constUnaryProg] using hseq

/-- Inner loop of `mulLenProg`: drops every bit of `tmpB`, pushing `true` onto `out`. -/
def addLenLoopProg (tmpB out : Nat) : SProg :=
  .whileNonEmpty tmpB (.seq (.instr (.drop tmpB)) (.instr (.push out true)))

/-- Exact `EvalSProg` semantics of `addLenLoopProg tmpB out` (register-wise form). -/
theorem evalSProg_addLenLoopProg (A : Oracle) (tmpB out : Nat) (hne : tmpB ≠ out)
    (regs : List Word) (hB : tmpB < regs.length) (hO : out < regs.length) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' tmpB = [] ∧
      getReg regs' out = List.replicate (getReg regs tmpB).length true ++ getReg regs out ∧
      (∀ r, r ≠ tmpB → r ≠ out → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs ∧
      t ≤ 4 * (getReg regs tmpB).length + 1 ∧
      s ≤ regsSpace regs ∧
      EvalSProg A (addLenLoopProg tmpB out) regs (.cont regs' t s []) := by
  generalize hw : getReg regs tmpB = w
  induction w generalizing regs with
  | nil =>
      refine ⟨regs, 1, regsSpace regs, rfl, hw, by simp, fun _ _ _ => rfl, le_rfl, by omega, le_rfl, ?_⟩
      exact EvalSProg.whileNonEmpty_nil hw
  | cons b rest ih =>
      let r1 := setReg regs tmpB rest; let r2 := setReg r1 out (true :: getReg regs out)
      have hdrop : EvalSProg A (.instr (.drop tmpB)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
        have h := EvalSProg.straight (A := A) (i := .drop tmpB) rfl regs; simpa [execStraight, hw, r1] using h
      have hgetO1 : getReg r1 out = getReg regs out := getReg_setReg_ne hne _
      have hpush : EvalSProg A (.instr (.push out true)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
        have h := EvalSProg.straight (A := A) (i := .push out true) rfl r1; simpa [execStraight, hgetO1, r2] using h
      have hbody := hdrop.seq_cont hpush
      have hsp1 : regsSpace r1 + 1 = regsSpace regs := regsSpace_pop_drop regs tmpB b rest hw hB
      have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by
        have h := regsSpace_push_le r1 out true; simpa [r2, hgetO1] using h
      have hlen2 : r2.length = regs.length := by simp [r2, r1]
      have hgetB2 : getReg r2 tmpB = rest := by rw [getReg_setReg_ne (Ne.symm hne), getReg_setReg_self hB]
      have hgetO2 : getReg r2 out = true :: getReg regs out := getReg_setReg_self (by simp [r1, hO]) _
      obtain ⟨regs', t', s', hlen', hB', hO', hoth', hsp', ht', hs', hrest⟩ := ih r2 (by omega) (by omega) hgetB2
      have hwhile := EvalSProg.whileNonEmpty_step (by rw [hw]; simp) hbody hrest
      refine ⟨regs', _, _, by omega, hB', ?_, ?_, by omega, ?_, ?_, by simpa [addLenLoopProg] using hwhile⟩
      · rw [hO', hgetO2]; simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      · intro r hrB hrO; rw [hoth' r hrB hrO, getReg_setReg_ne (Ne.symm hrO), getReg_setReg_ne (Ne.symm hrB)]
      · simp only [List.length_cons]; omega
      · repeat apply max_le; all_goals omega

/-- Multiply lengths of registers `a` and `b` into unary `List.replicate (|a| * |b|) true` in `out`,
using scratch registers `tmpA` and `tmpB` (leaving both empty and preserving all other registers). -/
def mulLenProg (a b out tmpA tmpB : Nat) : SProg := .seq (.instr (.clear out))
    (.seq (.instr (.clear tmpB)) (.seq (.instr (.copy a tmpA)) (.whileNonEmpty tmpA (.seq (.instr (.drop tmpA))
            (.seq (.instr (.copy b tmpB)) (addLenLoopProg tmpB out))))))

/-- `mulLenProg` is `ValidDet R` when all five registers are `< R`. -/
theorem validDet_mulLenProg {R a b out tmpA tmpB : Nat}
    (ha : a < R) (hb : b < R) (ho : out < R) (hA : tmpA < R) (hB : tmpB < R) :
    ValidDet R (mulLenProg a b out tmpA tmpB) := by
  refine ⟨⟨ho, Or.inl rfl⟩, ⟨hB, Or.inl rfl⟩, ⟨⟨ha, hA⟩, Or.inl rfl⟩, hA, ⟨hA, Or.inl rfl⟩,
    ⟨⟨hb, hB⟩, Or.inl rfl⟩, hB, ⟨hB, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` semantics of `mulLenProg`. -/
theorem evalSProg_mulLenProg (A : Oracle) (a b out tmpA tmpB : Nat) (regs : List Word) (ho : out < regs.length)
    (hA : tmpA < regs.length) (hB : tmpB < regs.length)
    (hao : a ≠ out) (haB : a ≠ tmpB)
    (hbo : b ≠ out) (hbA : b ≠ tmpA) (hbB : b ≠ tmpB)
    (hoA : out ≠ tmpA) (hoB : out ≠ tmpB) (hAB : tmpA ≠ tmpB) :
    ∃ regs' t s, regs'.length = regs.length ∧
      getReg regs' out = List.replicate ((getReg regs a).length * (getReg regs b).length) true ∧
      getReg regs' tmpA = [] ∧
      getReg regs' tmpB = [] ∧
      (∀ r, r ≠ out → r ≠ tmpA → r ≠ tmpB → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + (getReg regs a).length * (getReg regs b).length ∧
      t ≤ 8 * ((getReg regs a).length + 1) * ((getReg regs b).length + 1) + 6 ∧
      s ≤ regsSpace regs + (getReg regs a).length + (getReg regs b).length +
          (getReg regs a).length * (getReg regs b).length + 1 ∧
      EvalSProg A (mulLenProg a b out tmpA tmpB) regs (.cont regs' t s []) := by
  have hloop : ∀ (u : Word) (rs : List Word), rs.length = regs.length → getReg rs tmpA = u → getReg rs tmpB = [] →
      getReg rs b = getReg regs b →
      ∃ rs' t s, rs'.length = regs.length ∧
        getReg rs' out = List.replicate (u.length * (getReg regs b).length) true ++ getReg rs out ∧
        getReg rs' tmpA = [] ∧
        getReg rs' tmpB = [] ∧
        (∀ r, r ≠ out → r ≠ tmpA → r ≠ tmpB → getReg rs' r = getReg rs r) ∧
        regsSpace rs' + u.length ≤ regsSpace rs + u.length * (getReg regs b).length ∧
        t ≤ 5 * u.length * ((getReg regs b).length + 1) + 2 * u.length + 1 ∧
        s ≤ regsSpace rs + (getReg regs b).length + u.length * (getReg regs b).length ∧
        EvalSProg A
          (.whileNonEmpty tmpA (.seq (.instr (.drop tmpA)) (.seq (.instr (.copy b tmpB)) (addLenLoopProg tmpB out))))
          rs (.cont rs' t s []) := by
    intro u
    induction u with
    | nil =>
        intro rs hlen hu htmpB _
        refine ⟨rs, 1, regsSpace rs, hlen, by simp, hu, htmpB, fun _ _ _ _ => rfl,
          by simp, by simp, by simp, EvalSProg.whileNonEmpty_nil hu⟩
    | cons bit rest ih =>
        intro rs hlen hu htmpB hgb; let r1 := setReg rs tmpA rest; let r2 := setReg r1 tmpB (getReg regs b)
        have hdrop : EvalSProg A (.instr (.drop tmpA)) rs (.cont r1 1 (max (regsSpace rs) (regsSpace r1)) []) := by
          have h := EvalSProg.straight (A := A) (i := .drop tmpA) rfl rs; simpa [execStraight, hu, r1] using h
        have hgb1 : getReg r1 b = getReg regs b := by rw [getReg_setReg_ne (Ne.symm hbA), hgb]
        have hcopy : EvalSProg A (.instr (.copy b tmpB)) r1
            (.cont r2 ((getReg regs b).length + 1) (max (regsSpace r1) (regsSpace r2)) []) := by
          have h := EvalSProg.straight (A := A) (i := .copy b tmpB) rfl r1; simpa [execStraight, hgb1, r2] using h
        have hlen2 : r2.length = regs.length := by simp [r2, r1, hlen]
        have hgetB2 : getReg r2 tmpB = getReg regs b := getReg_setReg_self (by simp [r1, hlen, hB]) _
        obtain ⟨r3, tAdd, sAdd, hlen3, hB3, hO3, hoth3, hsp3, htAdd, hsAdd, hadd⟩ :=
          evalSProg_addLenLoopProg A tmpB out (Ne.symm hoB) r2 (by omega) (by omega)
        rw [hgetB2] at hO3 htAdd; have hbody := hdrop.seq_cont (hcopy.seq_cont hadd)
        have hsp1 : regsSpace r1 + 1 = regsSpace rs := regsSpace_pop_drop rs tmpA bit rest hu (by omega)
        have hsp2 : regsSpace r2 ≤ regsSpace r1 + (getReg regs b).length :=
          regsSpace_setReg_le r1 tmpB (getReg regs b)
        have hgetA3 : getReg r3 tmpA = rest := by
          rw [hoth3 tmpA hAB (Ne.symm hoA), getReg_setReg_ne (Ne.symm hAB), getReg_setReg_self (by omega)]
        have hgb3 : getReg r3 b = getReg regs b := by rw [hoth3 b hbB hbo, getReg_setReg_ne (Ne.symm hbB), hgb1]
        have hgetO2 : getReg r2 out = getReg rs out := by
          rw [getReg_setReg_ne (Ne.symm hoB), getReg_setReg_ne (Ne.symm hoA)]
        rw [hgetO2] at hO3
        obtain ⟨rs', tRec, sRec, hlen', hO', hA', hB', hoth', hsp', htRec, hsRec, hrec⟩ :=
          ih r3 (by omega) hgetA3 hB3 hgb3
        have hwhile := EvalSProg.whileNonEmpty_step (by rw [hu]; simp) hbody hrec
        refine ⟨rs', _, _, hlen', ?_, hA', hB', ?_, ?_, ?_, ?_, by simpa using hwhile⟩
        · rw [hO', hO3, ← List.append_assoc, ← List.replicate_add]
          congr 2; simp only [List.length_cons, Nat.succ_mul]
        · intro r hro hrA hrB
          rw [hoth' r hro hrA hrB, hoth3 r hrB hro, getReg_setReg_ne (Ne.symm hrB), getReg_setReg_ne (Ne.symm hrA)]
        · have hmul : (bit :: rest).length * (getReg regs b).length =
              rest.length * (getReg regs b).length + (getReg regs b).length := by
            simp only [List.length_cons, Nat.succ_mul]
          simp only [List.length_cons] at *
          omega
        · have hmul : 5 * (bit :: rest).length * ((getReg regs b).length + 1) =
              5 * rest.length * ((getReg regs b).length + 1) +
              5 * ((getReg regs b).length + 1) := by
            simp only [List.length_cons]; ring
          simp only [List.length_cons] at *
          omega
        · have hmul : (bit :: rest).length * (getReg regs b).length =
              rest.length * (getReg regs b).length + (getReg regs b).length := by
            simp only [List.length_cons, Nat.succ_mul]
          repeat (first | apply max_le | omega)
  -- Prologue: clear out, clear tmpB, copy a tmpA
  let r1 := setReg regs out []; let r2 := setReg r1 tmpB []; let r3 := setReg r2 tmpA (getReg regs a)
  have hclrO : EvalSProg A (.instr (.clear out)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear out) rfl regs
  have hclrB : EvalSProg A (.instr (.clear tmpB)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear tmpB) rfl r1
  have hga2 : getReg r2 a = getReg regs a := by rw [getReg_setReg_ne (Ne.symm haB), getReg_setReg_ne (Ne.symm hao)]
  have hcpyA : EvalSProg A (.instr (.copy a tmpA)) r2
      (.cont r3 ((getReg regs a).length + 1) (max (regsSpace r2) (regsSpace r3)) []) := by
    have h := EvalSProg.straight (A := A) (i := .copy a tmpA) rfl r2; simpa [execStraight, hga2, r3] using h
  have hlen3 : r3.length = regs.length := by simp [r3, r2, r1]
  have hgA3 : getReg r3 tmpA = getReg regs a := getReg_setReg_self (by simp [r2, r1, hA]) _
  have hgB3 : getReg r3 tmpB = [] := by rw [getReg_setReg_ne hAB, getReg_setReg_self (by simp [r1, hB])]
  have hgb3 : getReg r3 b = getReg regs b := by
    rw [getReg_setReg_ne (Ne.symm hbA), getReg_setReg_ne (Ne.symm hbB), getReg_setReg_ne (Ne.symm hbo)]
  have hgO3 : getReg r3 out = [] := by
    rw [getReg_setReg_ne (Ne.symm hoA), getReg_setReg_ne (Ne.symm hoB), getReg_setReg_self ho]
  have hsp1 : regsSpace r1 ≤ regsSpace regs := by have h := regsSpace_setReg_le regs out []; simpa [r1] using h
  have hsp2 : regsSpace r2 ≤ regsSpace r1 := by have h := regsSpace_setReg_le r1 tmpB []; simpa [r2] using h
  have hsp3 : regsSpace r3 ≤ regsSpace r2 + (getReg regs a).length := regsSpace_setReg_le r2 tmpA (getReg regs a)
  obtain ⟨regs', tL, sL, hlen', hO', hA', hB', hoth', hsp', htL, hsL, hL⟩ :=
    hloop (getReg regs a) r3 hlen3 hgA3 hgB3 hgb3
  have hall := hclrO.seq_cont (hclrB.seq_cont (hcpyA.seq_cont hL))
  refine ⟨regs', _, _, hlen', by simpa [hgO3] using hO', hA', hB', ?_, ?_, ?_, ?_, by simpa [mulLenProg] using hall⟩
  · intro r hro hrA hrB
    rw [hoth' r hro hrA hrB, getReg_setReg_ne (Ne.symm hrA), getReg_setReg_ne (Ne.symm hrB),
      getReg_setReg_ne (Ne.symm hro)]
  · omega
  · have hmul : 8 * ((getReg regs a).length + 1) * ((getReg regs b).length + 1) =
        5 * (getReg regs a).length * ((getReg regs b).length + 1) +
        3 * ((getReg regs a).length * ((getReg regs b).length + 1)) +
        8 * ((getReg regs b).length + 1) := by ring
    have hge : (getReg regs a).length ≤ (getReg regs a).length * ((getReg regs b).length + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · repeat apply max_le; all_goals omega

/-- Compute `List.replicate (|base|^k) true` in register `out`, preserving `base` and leaving
scratch registers `tmp1, tmp2, tmp3` cleared at the end. -/
def powUnaryProg (k base out tmp1 tmp2 tmp3 : Nat) : SProg := match k with
  | 0 => .seq (constUnaryProg 1 out)
      (.seq (.instr (.clear tmp1)) (.seq (.instr (.clear tmp2)) (.instr (.clear tmp3))))
  | k + 1 =>
      .seq (powUnaryProg k base out tmp1 tmp2 tmp3)
        (.seq (.instr (.copy out tmp1)) (.seq (mulLenProg tmp1 base out tmp2 tmp3) (.instr (.clear tmp1))))

/-- `powUnaryProg` is `ValidDet R` whenever all five registers are `< R`. -/
theorem validDet_powUnaryProg {R k base out tmp1 tmp2 tmp3 : Nat}
    (hb : base < R) (ho : out < R) (h1 : tmp1 < R) (h2 : tmp2 < R) (h3 : tmp3 < R) :
    ValidDet R (powUnaryProg k base out tmp1 tmp2 tmp3) := by
  induction k with
  | zero => exact ⟨validDet_constUnaryProg ho, ⟨h1, Or.inl rfl⟩, ⟨h2, Or.inl rfl⟩, ⟨h3, Or.inl rfl⟩⟩
  | succ k ih => exact ⟨ih, ⟨⟨ho, h1⟩, Or.inl rfl⟩, validDet_mulLenProg h1 hb ho h2 h3, ⟨h1, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` semantics of `powUnaryProg`, with explicit polynomial time and space bounds. -/
theorem evalSProg_powUnaryProg (A : Oracle) (k base out tmp1 tmp2 tmp3 : Nat) (regs : List Word)
    (ho : out < regs.length)
    (h1 : tmp1 < regs.length) (h2 : tmp2 < regs.length) (h3 : tmp3 < regs.length)
    (hbo : base ≠ out) (hb1 : base ≠ tmp1) (hb2 : base ≠ tmp2) (hb3 : base ≠ tmp3)
    (ho1 : out ≠ tmp1) (ho2 : out ≠ tmp2) (ho3 : out ≠ tmp3)
    (h12 : tmp1 ≠ tmp2) (h13 : tmp1 ≠ tmp3) (h23 : tmp2 ≠ tmp3) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' out = List.replicate ((getReg regs base).length ^ k) true ∧
      getReg regs' tmp1 = [] ∧ getReg regs' tmp2 = [] ∧ getReg regs' tmp3 = [] ∧
      (∀ r, r ≠ out → r ≠ tmp1 → r ≠ tmp2 → r ≠ tmp3 → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + ((getReg regs base).length + 1) ^ k ∧
      t ≤ (k + 1) * (16 * ((getReg regs base).length + 1) ^ (k + 1) + 16) ∧
      s ≤ regsSpace regs + (4 * k + 4) * ((getReg regs base).length + 1) ^ k + 2 ∧
      EvalSProg A (powUnaryProg k base out tmp1 tmp2 tmp3) regs (.cont regs' t s []) := by
  induction k with
  | zero =>
      obtain ⟨t0, s0, ht0, hs0, hc0⟩ := evalSProg_constUnaryProg A 1 out regs ho
      let r1 := setReg regs out [true]; let r2 := setReg r1 tmp1 []; let r3 := setReg r2 tmp2 []
      let r4 := setReg r3 tmp3 []
      have hc1 : EvalSProg A (.instr (.clear tmp1)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
        simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear tmp1) rfl r1
      have hc2 : EvalSProg A (.instr (.clear tmp2)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
        simpa [execStraight, r3] using EvalSProg.straight (A := A) (i := .clear tmp2) rfl r2
      have hc3 : EvalSProg A (.instr (.clear tmp3)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
        simpa [execStraight, r4] using EvalSProg.straight (A := A) (i := .clear tmp3) rfl r3
      have hsp1 : regsSpace r1 ≤ regsSpace regs + 1 := regsSpace_setReg_le regs out [true]
      have hsp2 : regsSpace r2 ≤ regsSpace r1 := by simpa [r2] using regsSpace_setReg_le r1 tmp1 []
      have hsp3 : regsSpace r3 ≤ regsSpace r2 := by simpa [r3] using regsSpace_setReg_le r2 tmp2 []
      have hsp4 : regsSpace r4 ≤ regsSpace r3 := by simpa [r4] using regsSpace_setReg_le r3 tmp3 []
      have hall := hc0.seq_cont (hc1.seq_cont (hc2.seq_cont hc3))
      refine ⟨r4, _, _, by simp [r4, r3, r2, r1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa [powUnaryProg] using hall⟩
      · rw [getReg_setReg_ne (Ne.symm ho3), getReg_setReg_ne (Ne.symm ho2),
          getReg_setReg_ne (Ne.symm ho1), getReg_setReg_self ho]
        rfl
      · rw [getReg_setReg_ne (Ne.symm h13), getReg_setReg_ne (Ne.symm h12), getReg_setReg_self (by simp [r1, h1])]
      · rw [getReg_setReg_ne (Ne.symm h23), getReg_setReg_self (by simp [r2, r1, h2])]
      · exact getReg_setReg_self (by simp [r3, r2, r1, h3]) []
      · intro r hro hr1 hr2 hr3
        rw [getReg_setReg_ne (Ne.symm hr3), getReg_setReg_ne (Ne.symm hr2),
          getReg_setReg_ne (Ne.symm hr1), getReg_setReg_ne (Ne.symm hro)]
      · simp only [pow_zero]; omega
      · simp only [Nat.zero_add, pow_one]; omega
      · simp only [pow_zero]; repeat (first | apply max_le | omega)
  | succ k ih =>
      set B := (getReg regs base).length with hBdef
      obtain ⟨r1, t1, s1, hlen1, hO1, h11, h21, h31, hoth1, hsp1, ht1, hs1, hp1⟩ := ih
      let r2 := setReg r1 tmp1 (List.replicate (B ^ k) true)
      have hcpy : EvalSProg A (.instr (.copy out tmp1)) r1
          (.cont r2 (B ^ k + 1) (max (regsSpace r1) (regsSpace r2)) []) := by
        have h := EvalSProg.straight (A := A) (i := .copy out tmp1) rfl r1; simpa [execStraight, hO1, r2] using h
      have hlen2 : r2.length = regs.length := by simp [r2, hlen1]
      have hg12 : getReg r2 tmp1 = List.replicate (B ^ k) true := getReg_setReg_self (by omega) _
      have hgb2 : getReg r2 base = getReg regs base := by
        rw [getReg_setReg_ne (Ne.symm hb1), hoth1 base hbo hb1 hb2 hb3]
      obtain ⟨r3, tM, sM, hlen3, hO3, h23', h33', hoth3, hsp3, htM, hsM, hM⟩ :=
        evalSProg_mulLenProg A tmp1 base out tmp2 tmp3 r2
          (by omega) (by omega) (by omega)
          (Ne.symm ho1) h13 hbo hb2 hb3 ho2 ho3 h23
      rw [hg12, hgb2, List.length_replicate, ← hBdef] at hO3 hsp3 htM hsM; let r4 := setReg r3 tmp1 []
      have hclr1 : EvalSProg A (.instr (.clear tmp1)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
        simpa [execStraight, r4] using EvalSProg.straight (A := A) (i := .clear tmp1) rfl r3
      have hall := hp1.seq_cont (hcpy.seq_cont (hM.seq_cont hclr1))
      have hsp2 : regsSpace r2 ≤ regsSpace r1 + B ^ k := by
        simpa [r2, List.length_replicate] using regsSpace_setReg_le r1 tmp1 (List.replicate (B ^ k) true)
      have hsp4 : regsSpace r4 + B ^ k ≤ regsSpace r3 := by
        have hg13 : getReg r3 tmp1 = List.replicate (B ^ k) true := by rw [hoth3 tmp1 (Ne.symm ho1) h12 h13, hg12]
        have hdropAll : ∀ (ls : List Word) (idx : Nat), idx < ls.length →
            regsSpace (setReg ls idx []) + (getReg ls idx).length = regsSpace ls := by
          intro ls
          induction ls with
          | nil => intro _ hi; cases hi
          | cons hd tl iht =>
              intro idx hi
              cases idx with
              | zero => simp [setReg, getReg, regsSpace]; omega
              | succ j =>
                  have := iht j (by simp at hi; omega)
                  simp only [setReg, getReg, List.set_cons_succ, List.getD_cons_succ,
                    regsSpace, List.map_cons, List.sum_cons] at this ⊢
                  omega
        have h := hdropAll r3 tmp1 (by omega); rw [hg13, List.length_replicate] at h; dsimp only [r4]; omega
      have hpow_le : B ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have hpow_succ : B ^ (k + 1) = B ^ k * B := by rw [pow_succ]
      have hpow1_le : (B + 1) ^ k ≤ (B + 1) ^ (k + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hpow2_le : (B + 1) ^ (k + 1) ≤ (B + 1) ^ (k + 2) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hB_le : B ≤ (B + 1) ^ (k + 1) := by
        calc B ≤ B + 1 := by omega
          _ = (B + 1) ^ 1 := (pow_one _).symm
          _ ≤ (B + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hBkB1_le : (B ^ k + 1) * (B + 1) ≤ 2 * (B + 1) ^ (k + 1) := by
        have h1' : B ^ k + 1 ≤ 2 * (B + 1) ^ k := by
          have hpos : 1 ≤ (B + 1) ^ k := Nat.one_le_pow k (B + 1) (by omega); omega
        calc (B ^ k + 1) * (B + 1) ≤ (2 * (B + 1) ^ k) * (B + 1) := Nat.mul_le_mul_right _ h1'
          _ = 2 * ((B + 1) ^ k * (B + 1)) := by ring
          _ = 2 * (B + 1) ^ (k + 1) := by rw [pow_succ]
      refine ⟨r4, _, _, by simp [r4, hlen3, hlen2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by simpa [powUnaryProg] using hall⟩
      · rw [getReg_setReg_ne (Ne.symm ho1), hO3, hpow_succ]
      · exact getReg_setReg_self (by omega) []
      · rw [getReg_setReg_ne h12, h23']
      · rw [getReg_setReg_ne h13, h33']
      · intro r hro hr1 hr2 hr3
        rw [getReg_setReg_ne (Ne.symm hr1), hoth3 r hro hr2 hr3,
          getReg_setReg_ne (Ne.symm hr1), hoth1 r hro hr1 hr2 hr3]
      · have hstep_sp : (B + 1) ^ k + B ^ k * B ≤ (B + 1) ^ (k + 1) := by
          have hm : B ^ k * B ≤ (B + 1) ^ k * B := Nat.mul_le_mul_right B hpow_le
          have hmul : (B + 1) ^ (k + 1) = (B + 1) ^ k * B + (B + 1) ^ k := by rw [pow_succ]; ring
          omega
        change regsSpace r4 ≤ regsSpace regs + (B + 1) ^ (k + 1); omega
      · have hmul8 : 8 * (B ^ k + 1) * (B + 1) ≤ 16 * (B + 1) ^ (k + 1) := by
          rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 8 hBkB1_le) (by omega)
        have h16le : 16 * (B + 1) ^ (k + 1) + B ^ k + 8 ≤ 16 * (B + 1) ^ (k + 2) + 16 := by
          by_cases hB0 : B = 0
          · rw [hB0]
            have h0k : 0 ^ k ≤ 1 := by cases k <;> simp
            simp only [Nat.zero_add, one_pow, Nat.mul_one]; omega
          · have h2 : 2 * (B + 1) ^ (k + 1) ≤ (B + 1) ^ (k + 2) := by
              rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
            omega
        have ht1' : t1 ≤ (k + 1) * (16 * (B + 1) ^ (k + 2) + 16) :=
          le_trans ht1 (Nat.mul_le_mul_left (k + 1) (by omega))
        have hlin : (k + 2) * (16 * (B + 1) ^ (k + 2) + 16) =
            (k + 1) * (16 * (B + 1) ^ (k + 2) + 16) + (16 * (B + 1) ^ (k + 2) + 16) := by ring
        change _ ≤ (k + 2) * (16 * (B + 1) ^ (k + 2) + 16); omega
      · have h4k : (4 * k + 4) * (B + 1) ^ k ≤ (4 * k + 4) * (B + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpow1_le
        have hstep : (4 * (k + 1) + 4) * (B + 1) ^ (k + 1) =
            (4 * k + 4) * (B + 1) ^ (k + 1) + 4 * (B + 1) ^ (k + 1) := by ring
        have hstep_sp : (B + 1) ^ k + 2 * B ^ k + B + B ^ k * B ≤ 4 * (B + 1) ^ (k + 1) := by
          have hm : B ^ k * B ≤ (B + 1) ^ k * B := Nat.mul_le_mul_right B hpow_le
          have hmul : (B + 1) ^ (k + 1) = (B + 1) ^ k * B + (B + 1) ^ k := by rw [pow_succ]; ring
          omega
        change _ ≤ regsSpace regs + (4 * (k + 1) + 4) * (B + 1) ^ (k + 1) + 2; repeat (first | apply max_le | omega)

/-- Compute the polynomial unary word `List.replicate (c * (|src| + 1)^k) true` in register `out`,
preserving `src` and every register outside `{out, tmpBase, tmp1, tmp2, tmp3}`, and clearing all
four scratch registers `tmpBase, tmp1, tmp2, tmp3`. -/
def polyUnaryProg (c k src out tmpBase tmp1 tmp2 tmp3 : Nat) : SProg := .seq (.instr (.copy src tmpBase))
    (.seq (.instr (.push tmpBase true)) (.seq (powUnaryProg k tmpBase tmp1 out tmp2 tmp3)
        (.seq (constUnaryProg c tmp2) (.seq (mulLenProg tmp2 tmp1 out tmpBase tmp3)
            (.seq (.instr (.clear tmp1)) (.instr (.clear tmp2)))))))

/-- `polyUnaryProg` is `ValidDet R` when all six registers are `< R`. -/
theorem validDet_polyUnaryProg {R c k src out tmpBase tmp1 tmp2 tmp3 : Nat}
    (hs : src < R) (ho : out < R) (hB : tmpBase < R)
    (h1 : tmp1 < R) (h2 : tmp2 < R) (h3 : tmp3 < R) :
    ValidDet R (polyUnaryProg c k src out tmpBase tmp1 tmp2 tmp3) :=
  ⟨⟨⟨hs, hB⟩, Or.inl rfl⟩, ⟨hB, Or.inl rfl⟩, validDet_powUnaryProg hB h1 ho h2 h3,
    validDet_constUnaryProg h2, validDet_mulLenProg h2 h1 ho hB h3,
    ⟨⟨h1, Or.inl rfl⟩, ⟨h2, Or.inl rfl⟩⟩⟩

/-- Exact `EvalSProg` semantics of `polyUnaryProg`, with explicit polynomial time and space bounds. -/
theorem evalSProg_polyUnaryProg (A : Oracle) (c k src out tmpBase tmp1 tmp2 tmp3 : Nat) (regs : List Word)
    (ho : out < regs.length) (hB : tmpBase < regs.length)
    (h1 : tmp1 < regs.length) (h2 : tmp2 < regs.length) (h3 : tmp3 < regs.length)
    (hoB : out ≠ tmpBase) (ho1 : out ≠ tmp1) (ho2 : out ≠ tmp2) (ho3 : out ≠ tmp3)
    (hB1 : tmpBase ≠ tmp1) (hB2 : tmpBase ≠ tmp2) (hB3 : tmpBase ≠ tmp3)
    (h12 : tmp1 ≠ tmp2) (h13 : tmp1 ≠ tmp3) (h23 : tmp2 ≠ tmp3) :
    ∃ regs' t s, regs'.length = regs.length ∧
      getReg regs' out = List.replicate (c * ((getReg regs src).length + 1) ^ k) true ∧
      getReg regs' tmpBase = [] ∧ getReg regs' tmp1 = [] ∧
      getReg regs' tmp2 = [] ∧ getReg regs' tmp3 = [] ∧
      (∀ r, r ≠ out → r ≠ tmpBase → r ≠ tmp1 → r ≠ tmp2 → r ≠ tmp3 → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + (getReg regs src).length + 1 +
        (c + 3) * ((getReg regs src).length + 2) ^ k + c ∧
      t ≤ (k + 1) * (16 * ((getReg regs src).length + 2) ^ (k + 1) + 16) +
          8 * (c + 1) * (((getReg regs src).length + 1) ^ k + 1) +
          (getReg regs src).length + c + 14 ∧
      s ≤ regsSpace regs + (4 * k + 6 + c) * ((getReg regs src).length + 2) ^ k +
          2 * (getReg regs src).length + 2 * c + 10 ∧
      EvalSProg A (polyUnaryProg c k src out tmpBase tmp1 tmp2 tmp3) regs (.cont regs' t s []) := by
  set N := (getReg regs src).length with hNdef; let r1 := setReg regs tmpBase (getReg regs src)
  let r2 := setReg r1 tmpBase (true :: getReg regs src)
  have hcpy : EvalSProg A (.instr (.copy src tmpBase)) regs
      (.cont r1 (N + 1) (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1, N] using EvalSProg.straight (A := A) (i := .copy src tmpBase) rfl regs
  have hgB1 : getReg r1 tmpBase = getReg regs src := getReg_setReg_self hB _
  have hpsh : EvalSProg A (.instr (.push tmpBase true)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
    have h := EvalSProg.straight (A := A) (i := .push tmpBase true) rfl r1; simpa [execStraight, hgB1, r2] using h
  have hlen2 : r2.length = regs.length := by simp [r2, r1]
  have hgB2 : getReg r2 tmpBase = true :: getReg regs src := getReg_setReg_self (by simp [r1, hB]) _
  obtain ⟨r3, tP, sP, hlen3, h13', ho3', h23', h33', hoth3, hsp3, htP, hsP, hP⟩ :=
    evalSProg_powUnaryProg A k tmpBase tmp1 out tmp2 tmp3 r2
      (by omega) (by omega) (by omega) (by omega)
      hB1 (Ne.symm hoB) hB2 hB3 (Ne.symm ho1) h12 h13 ho2 ho3 h23
  rw [hgB2, List.length_cons, ← hNdef] at h13' hsp3 htP hsP; have hN2 : N + 1 + 1 = N + 2 := rfl
  rw [hN2] at hsp3 htP hsP; obtain ⟨tC, sC, htC, hsC, hC⟩ := evalSProg_constUnaryProg A c tmp2 r3 (by omega)
  let r4 := setReg r3 tmp2 (List.replicate c true)
  have hlen4 : r4.length = regs.length := by simp [r4, hlen3, hlen2]
  have hg24 : getReg r4 tmp2 = List.replicate c true := getReg_setReg_self (by omega) _
  have hg14 : getReg r4 tmp1 = List.replicate ((N + 1) ^ k) true := by rw [getReg_setReg_ne (Ne.symm h12), h13']
  obtain ⟨r5, tM, sM, hlen5, ho5, hB5, h35, hoth5, hsp5, htM, hsM, hM⟩ :=
    evalSProg_mulLenProg A tmp2 tmp1 out tmpBase tmp3 r4
      (by omega) (by omega) (by omega)
      (Ne.symm ho2) h23 (Ne.symm ho1) (Ne.symm hB1) h13 hoB ho3 hB3
  rw [hg24, hg14, List.length_replicate, List.length_replicate] at ho5 hsp5 htM hsM; let r6 := setReg r5 tmp1 []
  let r7 := setReg r6 tmp2 []
  have hclr1 : EvalSProg A (.instr (.clear tmp1)) r5 (.cont r6 1 (max (regsSpace r5) (regsSpace r6)) []) := by
    simpa [execStraight, r6] using EvalSProg.straight (A := A) (i := .clear tmp1) rfl r5
  have hclr2 : EvalSProg A (.instr (.clear tmp2)) r6 (.cont r7 1 (max (regsSpace r6) (regsSpace r7)) []) := by
    simpa [execStraight, r7] using EvalSProg.straight (A := A) (i := .clear tmp2) rfl r6
  have hsp1 : regsSpace r1 ≤ regsSpace regs + N := regsSpace_setReg_le regs tmpBase _
  have hsp2 : regsSpace r2 ≤ regsSpace regs + (N + 1) := by
    have h := regsSpace_setReg_le regs tmpBase (true :: getReg regs src)
    simpa [r2, r1, setReg_setReg_self, N] using h
  have hsp4 : regsSpace r4 ≤ regsSpace r3 + c := by
    simpa [r4, List.length_replicate] using regsSpace_setReg_le r3 tmp2 (List.replicate c true)
  have hsp6 : regsSpace r6 ≤ regsSpace r5 := by simpa [r6] using regsSpace_setReg_le r5 tmp1 []
  have hsp7 : regsSpace r7 ≤ regsSpace r6 := by simpa [r7] using regsSpace_setReg_le r6 tmp2 []
  have hpow_le : (N + 1) ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hcmul : c * (N + 1) ^ k ≤ c * (N + 2) ^ k := Nat.mul_le_mul_left c hpow_le
  have hall := hcpy.seq_cont (hpsh.seq_cont (hP.seq_cont (hC.seq_cont (hM.seq_cont (hclr1.seq_cont hclr2)))))
  refine ⟨r7, _, _, by simp [r7, r6, hlen5, hlen4], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [polyUnaryProg] using hall⟩
  · rw [getReg_setReg_ne (Ne.symm ho2), getReg_setReg_ne (Ne.symm ho1), ho5]
  · rw [getReg_setReg_ne (Ne.symm hB2), getReg_setReg_ne (Ne.symm hB1), hB5]
  · rw [getReg_setReg_ne (Ne.symm h12), getReg_setReg_self (by rw [hlen5, hlen4]; exact h1)]
  · exact getReg_setReg_self (by simp [r6, hlen5, hlen4, h2]) []
  · rw [getReg_setReg_ne h23, getReg_setReg_ne h13, h35]
  · intro r hro hrB hr1 hr2 hr3
    rw [getReg_setReg_ne (Ne.symm hr2), getReg_setReg_ne (Ne.symm hr1),
      hoth5 r hro hrB hr3, getReg_setReg_ne (Ne.symm hr2),
      hoth3 r hr1 hro hr2 hr3, getReg_setReg_ne (Ne.symm hrB),
      getReg_setReg_ne (Ne.symm hrB)]
  · have hlin : (c + 3) * (N + 2) ^ k = c * (N + 2) ^ k + 3 * (N + 2) ^ k := by ring
    change regsSpace r7 ≤ regsSpace regs + N + 1 + (c + 3) * (N + 2) ^ k + c; omega
  · omega
  · have hlin : (4 * k + 6 + c) * (N + 2) ^ k =
        (4 * k + 4) * (N + 2) ^ k + 2 * (N + 2) ^ k + c * (N + 2) ^ k := by ring
    change _ ≤ regsSpace regs + (4 * k + 6 + c) * (N + 2) ^ k + 2 * N + 2 * c + 10
    repeat (first | apply max_le | omega)

/-- If `runDetFuel M A fuel c = some r`, every `NondetSteps` path from `c` has transcript length
at most `r.transcript.length` (without requiring `M.IsDet` globally). -/
theorem runDetFuel_nondetSteps_transcript_le {M : BQMachine} {A : Oracle} {S n fuel : Nat}
    {c cEnd : Cfg} {tr : List (Word × Bool)} {r : DetResult}
    (hpath : NondetSteps M A S n c cEnd tr)
    (hr : runDetFuel M A fuel c = some r) :
    tr.length ≤ r.transcript.length := by
  induction hpath generalizing fuel r with
  | refl _ => exact Nat.zero_le _
  | @step1 n c c' cEnd dt qOpt tr _ hstep _ ih =>
      cases fuel with
      | zero => cases hr
      | succ fuel =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          have hrec := ih hr'; cases qOpt <;> simp <;> omega
  | branchLeft _ hstep _ _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hstep] at hr; cases hr
  | branchRight _ hstep _ _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hstep] at hr; cases hr

/-- If `runDetFuel M A fuel c = some r`, any halting `NondetSteps` path from `c` agrees with
`r.ans` (without requiring `M.IsDet` globally). -/
theorem runDetFuel_nondetSteps_unique {M : BQMachine} {A : Oracle} {S n fuel : Nat}
    {c cEnd : Cfg} {tr : List (Word × Bool)} {b : Bool} {r : DetResult}
    (hpath : NondetSteps M A S n c cEnd tr)
    (hhalt : M.step A cEnd = .halt b)
    (hr : runDetFuel M A fuel c = some r) :
    b = r.ans := by
  induction hpath generalizing fuel r with
  | refl _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hhalt, Option.some.injEq] at hr; subst hr; rfl
  | @step1 n c c' cEnd dt qOpt tr _ hstep _ ih =>
      cases fuel with
      | zero => cases hr
      | succ fuel =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', heq⟩ := Option.map_eq_some_iff.mp hr
          have ha : r.ans = r'.ans := by rw [← heq]
          rw [ha]; exact ih hhalt hr'
  | branchLeft _ hstep _ _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hstep] at hr; cases hr
  | branchRight _ hstep _ _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hstep] at hr; cases hr

/-- Splitting a `NondetSteps` path across a zero-query `DetReach` prefix: either the path stops
strictly before `c1` (with `tr = []` and non-halting `cEnd`), or it passes through `c1`. -/
theorem detReach_nil_nondetSteps_split {M : BQMachine} {A : Oracle} {S n t s : Nat}
    {c0 c1 cEnd : Cfg} {tr : List (Word × Bool)}
    (hdet : DetReach M A c0 c1 t s [])
    (hpath : NondetSteps M A S n c0 cEnd tr) :
    (tr = [] ∧ ∀ b, M.step A cEnd ≠ .halt b) ∨ ∃ n', n' ≤ n ∧ NondetSteps M A S n' c1 cEnd tr := by
  generalize htr0 : ([] : List (Word × Bool)) = tr0 at hdet
  induction hdet generalizing n tr with
  | refl c => exact Or.inr ⟨n, le_rfl, hpath⟩
  | @step c c' c2 dt t' s' qOpt tr' hstep _ ih =>
      have hqNone : qOpt = none ∧ tr' = [] := by
        cases qOpt with
        | none => exact ⟨rfl, by simpa using htr0.symm⟩
        | some p => simp [optCons] at htr0
      rcases hqNone with ⟨rfl, rfl⟩
      cases hpath with
      | refl _ => exact Or.inl ⟨rfl, fun b hb => by rw [hstep] at hb; cases hb⟩
      | step1 _ hstep' hrest =>
          rw [hstep] at hstep'; obtain ⟨rfl, rfl, rfl⟩ := StepOutcome.step1.inj hstep'
          rcases ih hrest rfl with hL | ⟨n', hn', hR⟩
          · exact Or.inl hL
          · exact Or.inr ⟨n', by omega, hR⟩
      | branchLeft _ hstep' _ => rw [hstep] at hstep'; cases hstep'
      | branchRight _ hstep' _ => rw [hstep] at hstep'; cases hstep'

/-- Ten-instruction zero-query nondeterministic witness-guessing loop placed at offset `off1`.
Decrements unary budget register `1`, nondeterministically stops or pushes bits onto register `2`,
and exits to `off1 + 10`. -/
def guessLoopCode (off1 : Nat) : List Instr :=
  [ .jz 1 (off1 + 10), .nondet (off1 + 4), .clear 1, .jmp (off1 + 10), .drop 1, .nondet (off1 + 8), .push 2 true,
    .jmp off1,
    .push 2 false,
    .jmp off1 ]

/-- Deterministic verification suffix: pairs input `0` with guessed witness `2`, runs `V` in
frame `[6, 6 + V.numRegs)`, and halts with `V`'s answer. -/
def guessVerifyProg (V : BQMachine) : SProg := .seq (.instr (.pair 0 2 3))
    (.seq (.subCall V 6 3 3) (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))))

/-- Nondeterministic machine that generates a unary bound `cW * (|x| + 1)^kW`, guesses any word `w`
of length at most that bound, and runs deterministic verifier `V` on `pairWord x w`. -/
def guessAndRunMachine (cW kW : Nat) (V : BQMachine) : BQMachine :=
  let cPoly := compile 0 (polyUnaryProg cW kW 0 1 2 3 4 5); let off1 := cPoly.length
  let cVerify := compile (off1 + 10) (guessVerifyProg V)
  ⟨6 + V.numRegs, cPoly ++ guessLoopCode off1 ++ cVerify⟩

/-- `guessAndRunMachine` is `WellFormed` whenever `V` is `WellFormed`. -/
theorem guessAndRunMachine_wellFormed (cW kW : Nat) {V : BQMachine} (hVwf : V.WellFormed) :
    (guessAndRunMachine cW kW V).WellFormed := by
  unfold guessAndRunMachine; set cPoly := compile 0 (polyUnaryProg cW kW 0 1 2 3 4 5); set off1 := cPoly.length
  set cVerify := compile (off1 + 10) (guessVerifyProg V)
  have hL : (cPoly ++ guessLoopCode off1 ++ cVerify).length = off1 + 10 + cVerify.length := by
    simp only [List.length_append, guessLoopCode, List.length_cons, List.length_nil, off1]
  have hvPoly : ValidDet (6 + V.numRegs) (polyUnaryProg cW kW 0 1 2 3 4 5) :=
    validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hwsPoly := compile_wellScoped (6 + V.numRegs) 0 _ (validDet_wellScoped hvPoly)
  have hwsVer : (guessVerifyProg V).WellScoped (6 + V.numRegs) := by
    refine ⟨⟨⟨by omega, by omega, by omega⟩, trivial⟩,
      ⟨hVwf, by omega, by omega, by omega⟩, by omega, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  have hwsV := compile_wellScoped (6 + V.numRegs) (off1 + 10) _ hwsVer; refine ⟨by dsimp; omega, ?_, ?_⟩
  · intro i hi; simp only [List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hwsPoly.1 i hi
    · simp only [guessLoopCode, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Instr.regsBelow] <;> omega
    · exact hwsV.1 i hi
  · intro i hi; rw [hL]; simp only [List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact Instr.jumpsLe_mono (by dsimp only [off1, cPoly]; omega) (hwsPoly.2 i hi)
    · simp only [guessLoopCode, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Instr.jumpsLe] <;> omega
    · exact hwsV.2 i hi

/-- Universal witness-guessing simulation: for any deterministic machine `V` that halts on every
input `u` within space `SV u.length` and queries `QV u.length`, `guessAndRunMachine cW kW V`
decides `∃ w, w.length ≤ cW * (|x| + 1)^kW ∧ V accepts (pairWord x w)` in polynomial space and
with every space-bounded path making at most `QV (2 * |x| + cW * (|x| + 1)^kW + 2)` queries. -/
theorem guessAndRunMachine_spec (A : Oracle) (cW kW : Nat) {V : BQMachine} (hVdet : V.IsDet) (hVwf : V.WellFormed)
    (SV QV S_bound : Nat → Nat) (hSVmono : ∀ {a b}, a ≤ b → SV a ≤ SV b)
    (hQVmono : ∀ {a b}, a ≤ b → QV a ≤ QV b)
    (hSbound : ∀ n, (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n + 3 * (cW * (n + 1) ^ kW) + 2 * cW +
        SV (2 * n + cW * (n + 1) ^ kW + 2) + 30 ≤ S_bound n)
    (ansV : Word → Bool)
    (hV : ∀ u : Word, DetHaltsSpaceQ V A u (SV u.length) (QV u.length) (ansV u)) :
    let M := guessAndRunMachine cW kW V; let W := fun n => cW * (n + 1) ^ kW
    (∀ x n cEnd tr, NondetSteps M A (S_bound x.length) n (M.initCfg x) cEnd tr →
      tr.length ≤ QV (2 * x.length + W x.length + 2)) ∧
    (∀ x : Word, (∃ w : Word, w.length ≤ W x.length ∧ ansV (pairWord x w) = true) ↔
        NondetAcceptsSpace M A x (S_bound x.length)) := by
  intro M W; set SM := S_bound; set cPoly := compile 0 (polyUnaryProg cW kW 0 1 2 3 4 5); set off1 := cPoly.length
  set off2 := off1 + 10; set cVerify := compile off2 (guessVerifyProg V)
  have hcode : M.code = cPoly ++ guessLoopCode off1 ++ cVerify := rfl
  have hSlicePoly : SliceAt M.code cPoly 0 := by
    intro j hj; rw [hcode, List.append_assoc, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hSliceGuess : SliceAt M.code (guessLoopCode off1) off1 := by
    intro j hj; rw [hcode, List.append_assoc, List.getElem?_append_right (by omega : cPoly.length ≤ off1 + j)]
    simp only [off1, Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hSliceVerify : SliceAt M.code cVerify off2 := by
    intro j hj
    have hlen : (cPoly ++ guessLoopCode off1).length = off2 := by simp [guessLoopCode, off1, off2]
    rw [hcode, List.getElem?_append_right (by omega : (cPoly ++ guessLoopCode off1).length ≤ off2 + j)]
    simp only [hlen, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  have hvPoly : ValidDet (6 + V.numRegs) (polyUnaryProg cW kW 0 1 2 3 4 5) :=
    validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hvVer : ValidDet (6 + V.numRegs) (guessVerifyProg V) := by
    refine ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨hVdet, hVwf, by omega, by omega, by omega⟩, by omega,
      ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩
  -- Helper: lookup instructions in `guessLoopCode off1`
  have hgAt : ∀ j (hj : j < 10), M.code[off1 + j]? = some ((guessLoopCode off1)[j]'(by
      simp [guessLoopCode]; omega)) := fun j hj => hSliceGuess j (by simp [guessLoopCode]; omega)
  -- Helper: deterministic execution of `guessVerifyProg V` from `off2`
  have hVerRun : ∀ (x : Word) (regs : List Word), regs.length = 6 + V.numRegs → getReg regs 0 = x →
      (getReg regs 2).length ≤ W x.length →
      regsSpace regs ≤ SM x.length →
      ∃ fuel r, runDetFuel M A fuel ⟨off2, regs⟩ = some r ∧ r.ans = ansV (pairWord x (getReg regs 2)) ∧
        r.peakSpace ≤ regsSpace regs + SV (2 * x.length + W x.length + 2) + 4 * x.length + 2 * W x.length + 10 ∧
        r.transcript.length ≤ QV (2 * x.length + W x.length + 2) := by
    intro x regs hlen hx0 hwle _; set w := getReg regs 2; set u := pairWord x w
    have hulen : u.length ≤ 2 * x.length + W x.length + 2 := by simp only [u, pairWord_length]; omega
    obtain ⟨fuelV, rV, hrV, hansV, hspV, hqV⟩ := hV u; let r1 := setReg regs 3 u
    have hpair : EvalSProg A (.instr (.pair 0 2 3)) regs
        (.cont r1 (2 * x.length + w.length + 2) (max (regsSpace regs) (regsSpace r1)) []) := by
      have h := EvalSProg.straight (A := A) (i := .pair 0 2 3) rfl regs; simpa [execStraight, hx0, w, u, r1] using h
    have hget3 : getReg r1 3 = u := getReg_setReg_self (by omega) u
    have hsub : EvalSProg A (.subCall V 6 3 3) r1
        (.cont (setReg (clearRangeRegs r1 6 V.numRegs) 3 [rV.ans]) (rV.time + 2 * V.numRegs + u.length + 7)
          (regsSpace r1 + rV.peakSpace + u.length + 1) rV.transcript) := by
      have h := EvalSProg.subCall (A := A) (baseReg := 6) (argReg := 3) (retReg := 3)
        (regs := r1) (by rw [hget3]; exact hrV)
      simpa [hget3] using h
    let r2 := setReg (clearRangeRegs r1 6 V.numRegs) 3 [rV.ans]
    have hget3_2 : getReg r2 3 = [rV.ans] := getReg_setReg_self (by simp [r1, hlen]; omega) [rV.ans]
    have hbr : EvalSProg A (.ifHead 3 (.instr (.halt true)) (.instr (.halt false))) r2
        (.halted rV.ans (1 + 1) (max (regsSpace r2) (regsSpace r2)) []) := by
      refine ⟨2, ?_⟩; cases h : rV.ans <;> simp [evalSProg, hget3_2, h]
    obtain ⟨f, hf⟩ := hpair.seq_halt (hsub.seq_halt hbr)
    obtain ⟨fuel, r, hr, hans, _, hsp, htr⟩ := evalSProg_sound (M := M) (off := off2) hlen hvVer hSliceVerify hf
    have hsp1 : regsSpace r1 ≤ regsSpace regs + u.length := regsSpace_setReg_le regs 3 u
    have hspClr : regsSpace (clearRangeRegs r1 6 V.numRegs) ≤ regsSpace r1 := by
      have hclr : ∀ (ls : List Word) (b k : Nat), regsSpace (clearRangeRegs ls b k) ≤ regsSpace ls := by
        intro ls b k
        induction k generalizing ls with
        | zero => exact le_rfl
        | succ k ih =>
            simp only [clearRangeRegs]; exact le_trans (ih _) (by simpa using regsSpace_setReg_le ls (b + k) [])
      exact hclr r1 6 V.numRegs
    have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := le_trans (regsSpace_setReg_le _ 3 [rV.ans]) (by simp; omega)
    have hSV' : rV.peakSpace ≤ SV (2 * x.length + W x.length + 2) := le_trans hspV (hSVmono hulen)
    have hQV' : rV.transcript.length ≤ QV (2 * x.length + W x.length + 2) := le_trans hqV (hQVmono hulen)
    refine ⟨fuel, r, hr, by rw [hans, hansV], ?_, ?_⟩
    · refine le_trans hsp ?_; repeat (first | apply max_le | omega)
    · rw [htr]; simp; exact hQV'
  -- Helper: prefix `cPoly` from `M.initCfg x`
  have hPrefix : ∀ x : Word, ∃ regs1 t1 s1, regs1.length = 6 + V.numRegs ∧ getReg regs1 0 = x ∧
        getReg regs1 1 = List.replicate (W x.length) true ∧
        getReg regs1 2 = [] ∧
        regsSpace regs1 ≤ x.length + W x.length ∧
        s1 ≤ (4 * kW + 6 + cW) * (x.length + 2) ^ kW + 3 * x.length + 2 * cW + 10 ∧
        DetReach M A (M.initCfg x) ⟨off1, regs1⟩ t1 s1 [] := by
    intro x; let regs0 := initRegs (6 + V.numRegs) x; have hlen0 : regs0.length = 6 + V.numRegs := initRegs_length _ x
    have hx0 : getReg regs0 0 = x := getReg_initRegs_zero (by omega) x
    obtain ⟨regs1, tP, sP, hlen1, h1_1, h2_1, h3_1, h4_1, h5_1, hoth1, _, _, hsP, hP⟩ :=
      evalSProg_polyUnaryProg A cW kW 0 1 2 3 4 5 regs0
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨fP, hfP⟩ := hP
    obtain ⟨_, t', s', _, hs', hreach⟩ := evalSProg_sound (M := M) (off := 0) hlen0 hvPoly hSlicePoly hfP
    have hx1 : getReg regs1 0 = x := by rw [hoth1 0 (by omega) (by omega) (by omega) (by omega) (by omega), hx0]
    have h1eq : getReg regs1 1 = List.replicate (W x.length) true := by simpa [hx0, W] using h1_1
    have hsp0 : regsSpace regs0 ≤ x.length := regsSpace_initRegs_le _ x
    -- Tight exact space of `regs1`: every register `r ≥ 2` is empty!
    have hsp1_tight : regsSpace regs1 ≤ x.length + W x.length := by
      have hall0 : ∀ r, r ≥ 2 → getReg regs1 r = [] := by
        intro r hr
        by_cases h2 : r = 2; · subst h2; exact h2_1
        by_cases h3 : r = 3; · subst h3; exact h3_1
        by_cases h4 : r = 4; · subst h4; exact h4_1
        by_cases h5 : r = 5; · subst h5; exact h5_1
        rw [hoth1 r (by omega) h2 h3 h4 h5]
        cases r with
        | zero => omega
        | succ r' => exact getReg_initRegs_succ _ x r'
      -- Bound `regsSpace` of any list whose indices ≥ 2 are empty
      have hsum2 : ∀ (ls : List Word), (∀ r, r ≥ 2 → getReg ls r = []) →
          regsSpace ls ≤ (getReg ls 0).length + (getReg ls 1).length := by
        intro ls hge
        rcases ls with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · simp [regsSpace]
        · simp [regsSpace, getReg]
        · have htl : regsSpace tl = 0 := by
            have hz : ∀ (l : List Word), (∀ j, getReg l j = []) → regsSpace l = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons h t ih =>
                  have hh : h = [] := hl 0; have ht : regsSpace t = 0 := ih (fun j => hl (j + 1))
                  simp only [regsSpace, List.map_cons, List.sum_cons, hh, List.length_nil, Nat.zero_add]; exact ht
            exact hz tl (fun j => hge (j + 2) (by omega))
          simp only [regsSpace, getReg, List.map_cons, List.sum_cons, List.getD_cons_zero, List.getD_cons_succ]
          change a.length + (b.length + regsSpace tl) ≤ a.length + b.length; omega
      have h := hsum2 regs1 hall0; rw [hx1, h1eq, List.length_replicate] at h; exact h
    refine ⟨regs1, t', s', hlen1.trans hlen0, hx1, h1eq, h2_1, hsp1_tight, ?_,
      by simpa [BQMachine.initCfg, M, guessAndRunMachine, regs0, off1, cPoly] using hreach⟩
    rw [hx0] at hsP; omega
  -- Helper: `guessLoop` invariant for soundness & query bound
  let GuessInv (x : Word) (c : Cfg) : Prop := c.regs.length = 6 + V.numRegs ∧ getReg c.regs 0 = x ∧
    off1 ≤ c.pc ∧ c.pc < off1 + 10 ∧
    (c.pc = off1 + 1 ∨ c.pc = off1 + 4 → getReg c.regs 1 ≠ []) ∧
    (if c.pc = off1 + 5 ∨ c.pc = off1 + 6 ∨ c.pc = off1 + 8 then
        (getReg c.regs 1).length + (getReg c.regs 2).length + 1 ≤ W x.length
      else (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length)
  have hGuessSplit : ∀ (x : Word) (n : Nat) (c cEnd : Cfg) (tr : List (Word × Bool)), GuessInv x c →
      NondetSteps M A (SM x.length) n c cEnd tr →
      (tr = [] ∧ ∀ b, M.step A cEnd ≠ .halt b) ∨ ∃ n' cMid, cMid.pc = off2 ∧ cMid.regs.length = 6 + V.numRegs ∧
          getReg cMid.regs 0 = x ∧ (getReg cMid.regs 2).length ≤ W x.length ∧
          cMid.space ≤ SM x.length ∧ NondetSteps M A (SM x.length) n' cMid cEnd tr := by
    intro x n c cEnd tr hinv hpath; revert hinv
    induction hpath with
    | @refl c _ =>
        intro hinv; refine Or.inl ⟨rfl, fun b hb => ?_⟩
        rcases hinv with ⟨_, _, hge, hlt, _, _⟩
        have hdiff : c.pc - off1 < 10 := by omega
        interval_cases hd : (c.pc - off1)
        · have hpc : c.pc = off1 + 0 := by omega
          rw [BQMachine.step, hpc, hgAt 0 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 1 := by omega
          rw [BQMachine.step, hpc, hgAt 1 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 2 := by omega
          rw [BQMachine.step, hpc, hgAt 2 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 3 := by omega
          rw [BQMachine.step, hpc, hgAt 3 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 4 := by omega
          rw [BQMachine.step, hpc, hgAt 4 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 5 := by omega
          rw [BQMachine.step, hpc, hgAt 5 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 6 := by omega
          rw [BQMachine.step, hpc, hgAt 6 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 7 := by omega
          rw [BQMachine.step, hpc, hgAt 7 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 8 := by omega
          rw [BQMachine.step, hpc, hgAt 8 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
        · have hpc : c.pc = off1 + 9 := by omega
          rw [BQMachine.step, hpc, hgAt 9 (by omega)] at hb; simp [guessLoopCode, execInstr] at hb
    | @step1 k c c' cEnd dt qOpt tr hc hstep hrest ih =>
        intro hinv
        rcases hinv with ⟨hlen, hx0, hge, hlt, hne1, hbound⟩
        have hdiff : c.pc - off1 < 10 := by omega
        interval_cases hd : (c.pc - off1)
        · -- 0: jz 1 off2
          have hpc : c.pc = off1 + 0 := by omega
          rw [BQMachine.step, hpc, hgAt 0 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_zero, execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          cases hemp : (getReg c.regs 1).isEmpty
          · have hne : getReg c.regs 1 ≠ [] := fun h0 => by simp [h0] at hemp
            refine ih ⟨hlen, hx0, by dsimp; simp [hemp]; omega, by dsimp; simp [hemp]; omega, fun _ => hne, ?_⟩
            dsimp; simp only [hemp, Bool.false_eq_true, ↓reduceIte, hpc]; simp; omega
          · exact Or.inr ⟨k, ⟨if (getReg c.regs 1).isEmpty = true then off1 + 10 else c.pc + 1, c.regs⟩,
              by simp [hemp, off2], hlen, hx0, by dsimp; omega, hc, hrest⟩
        · have hpc : c.pc = off1 + 1 := by omega
          rw [BQMachine.step, hpc, hgAt 1 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · -- 2: clear 1
          have hpc : c.pc = off1 + 2 := by omega
          rw [BQMachine.step, hpc, hgAt 2 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          refine ih ⟨by simp [hlen], by rw [getReg_setReg_ne (by omega), hx0],
            by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, ?_⟩
          dsimp
          rw [ite_eq_right_iff.mpr (fun h => by omega), getReg_setReg_self (by omega), getReg_setReg_ne (by omega)]
          simp; omega
        · -- 3: jmp off2
          have hpc : c.pc = off1 + 3 := by omega
          rw [BQMachine.step, hpc, hgAt 3 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          exact Or.inr ⟨k, ⟨off1 + 10, c.regs⟩, rfl, hlen, hx0, by dsimp; omega, hc, hrest⟩
        · -- 4: drop 1
          have hpc : c.pc = off1 + 4 := by omega
          rw [BQMachine.step, hpc, hgAt 4 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          have hne : getReg c.regs 1 ≠ [] := hne1 (Or.inr hpc)
          have htail : (getReg c.regs 1).tail.length + 1 = (getReg c.regs 1).length := by
            cases h1 : getReg c.regs 1 with
            | nil => exact absurd h1 hne
            | cons _ _ => simp
          refine ih ⟨by simp [hlen], by rw [getReg_setReg_ne (by omega), hx0],
            by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, ?_⟩
          dsimp
          rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by omega)) h),
            getReg_setReg_self (by omega), getReg_setReg_ne (by omega)]
          omega
        · have hpc : c.pc = off1 + 5 := by omega
          rw [BQMachine.step, hpc, hgAt 5 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · -- 6: push 2 true
          have hpc : c.pc = off1 + 6 := by omega
          rw [BQMachine.step, hpc, hgAt 6 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length + 1 ≤ W x.length := by
            simpa [hpc] using hbound
          refine ih ⟨by simp [hlen], by rw [getReg_setReg_ne (by omega), hx0],
            by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, ?_⟩
          dsimp
          rw [ite_eq_right_iff.mpr (fun h => by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
          simp; omega
        · -- 7: jmp off1
          have hpc : c.pc = off1 + 7 := by omega
          rw [BQMachine.step, hpc, hgAt 7 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, by dsimp; simp; omega⟩
        · -- 8: push 2 false
          have hpc : c.pc = off1 + 8 := by omega
          rw [BQMachine.step, hpc, hgAt 8 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length + 1 ≤ W x.length := by
            simpa [hpc] using hbound
          refine ih ⟨by simp [hlen], by rw [getReg_setReg_ne (by omega), hx0],
            by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, ?_⟩
          dsimp
          rw [ite_eq_right_iff.mpr (fun h => by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
          simp; omega
        · -- 9: jmp off1
          have hpc : c.pc = off1 + 9 := by omega
          rw [BQMachine.step, hpc, hgAt 9 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.step1.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega, by dsimp; simp; omega⟩
    | @branchLeft k c c1 c2 cEnd dt tr hc hstep hrest ih =>
        intro hinv
        rcases hinv with ⟨hlen, hx0, hge, hlt, hne1, hbound⟩
        have hdiff : c.pc - off1 < 10 := by omega
        interval_cases hd : (c.pc - off1)
        · have hpc : c.pc = off1 + 0 := by omega
          rw [BQMachine.step, hpc, hgAt 0 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 1 := by omega
          rw [BQMachine.step, hpc, hgAt 1 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.branch.injEq] at hstep
          rcases hstep with ⟨rfl, _, _⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega,
            by dsimp; simp [hpc]; omega⟩
        · have hpc : c.pc = off1 + 2 := by omega
          rw [BQMachine.step, hpc, hgAt 2 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 3 := by omega
          rw [BQMachine.step, hpc, hgAt 3 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 4 := by omega
          rw [BQMachine.step, hpc, hgAt 4 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 5 := by omega
          rw [BQMachine.step, hpc, hgAt 5 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.branch.injEq] at hstep
          rcases hstep with ⟨rfl, _, _⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length + 1 ≤ W x.length := by
            simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega,
            by dsimp; simp [hpc]; omega⟩
        · have hpc : c.pc = off1 + 6 := by omega
          rw [BQMachine.step, hpc, hgAt 6 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 7 := by omega
          rw [BQMachine.step, hpc, hgAt 7 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 8 := by omega
          rw [BQMachine.step, hpc, hgAt 8 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 9 := by omega
          rw [BQMachine.step, hpc, hgAt 9 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
    | @branchRight k c c1 c2 cEnd dt tr hc hstep hrest ih =>
        intro hinv
        rcases hinv with ⟨hlen, hx0, hge, hlt, hne1, hbound⟩
        have hdiff : c.pc - off1 < 10 := by omega
        interval_cases hd : (c.pc - off1)
        · have hpc : c.pc = off1 + 0 := by omega
          rw [BQMachine.step, hpc, hgAt 0 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 1 := by omega
          rw [BQMachine.step, hpc, hgAt 1 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.branch.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length ≤ W x.length := by simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega,
            fun _ => hne1 (Or.inl hpc), by dsimp; simp [hpc]; omega⟩
        · have hpc : c.pc = off1 + 2 := by omega
          rw [BQMachine.step, hpc, hgAt 2 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 3 := by omega
          rw [BQMachine.step, hpc, hgAt 3 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 4 := by omega
          rw [BQMachine.step, hpc, hgAt 4 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 5 := by omega
          rw [BQMachine.step, hpc, hgAt 5 (by omega)] at hstep
          simp only [guessLoopCode, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstr, StepOutcome.branch.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          have hb0 : (getReg c.regs 1).length + (getReg c.regs 2).length + 1 ≤ W x.length := by
            simpa [hpc] using hbound
          exact ih ⟨hlen, hx0, by dsimp; omega, by dsimp; omega, fun h => by dsimp at h; omega,
            by dsimp; simp [hpc]; omega⟩
        · have hpc : c.pc = off1 + 6 := by omega
          rw [BQMachine.step, hpc, hgAt 6 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 7 := by omega
          rw [BQMachine.step, hpc, hgAt 7 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 8 := by omega
          rw [BQMachine.step, hpc, hgAt 8 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
        · have hpc : c.pc = off1 + 9 := by omega
          rw [BQMachine.step, hpc, hgAt 9 (by omega)] at hstep; simp [guessLoopCode, execInstr] at hstep
  -- Helper: completeness of `guessLoopCode` (can construct any `w` with `|w| ≤ |reg 1|`)
  have hGuessBuild : ∀ (x : Word) (w : Word) (regs : List Word), regs.length = 6 + V.numRegs → getReg regs 0 = x →
      w.length ≤ (getReg regs 1).length →
      regsSpace regs ≤ x.length + W x.length →
      ∃ n regsEnd, regsEnd.length = 6 + V.numRegs ∧ getReg regsEnd 0 = x ∧
        getReg regsEnd 2 = w.reverse ++ getReg regs 2 ∧
        regsSpace regsEnd ≤ regsSpace regs ∧
        NondetSteps M A (SM x.length) n ⟨off1, regs⟩ ⟨off2, regsEnd⟩ [] := by
    intro x w
    have hSMx : (4 * kW + 6 + cW) * (x.length + 2) ^ kW + 6 * x.length + 3 * W x.length + 2 * cW +
        SV (2 * x.length + W x.length + 2) + 30 ≤ SM x.length := hSbound x.length
    induction w with
    | nil =>
        intro regs hlen hx0 _ hsp
        cases h1 : getReg regs 1 with
        | nil =>
            have hstep0 : M.step A ⟨off1, regs⟩ = .step1 ⟨off2, regs⟩ 1 none := by
              have h0 := hgAt 0 (by omega); simp only [Nat.add_zero] at h0
              simp [BQMachine.step, h0, guessLoopCode, execInstr, h1, off2]
            refine ⟨1, regs, hlen, hx0, by simp, le_rfl,
              .step1 (by dsimp [Cfg.space]; omega) hstep0 (.refl (by dsimp [Cfg.space]; omega))⟩
        | cons b rest =>
            have hstep0 : M.step A ⟨off1, regs⟩ = .step1 ⟨off1 + 1, regs⟩ 1 none := by
              have h0 := hgAt 0 (by omega); simp only [Nat.add_zero] at h0
              simp [BQMachine.step, h0, guessLoopCode, execInstr, h1]
            have hstep1 : M.step A ⟨off1 + 1, regs⟩ = .branch ⟨off1 + 2, regs⟩ ⟨off1 + 4, regs⟩ 1 := by
              simp [BQMachine.step, hgAt 1 (by omega), guessLoopCode, execInstr]
            let r2 := setReg regs 1 []
            have hstep2 : M.step A ⟨off1 + 2, regs⟩ = .step1 ⟨off1 + 3, r2⟩ 1 none := by
              simp [BQMachine.step, hgAt 2 (by omega), guessLoopCode, execInstr, r2]
            have hstep3 : M.step A ⟨off1 + 3, r2⟩ = .step1 ⟨off2, r2⟩ 1 none := by
              simp [BQMachine.step, hgAt 3 (by omega), guessLoopCode, execInstr, off2]
            have hsp2 : regsSpace r2 ≤ regsSpace regs := by simpa [r2] using regsSpace_setReg_le regs 1 []
            refine ⟨4, r2, by simp [r2, hlen], by rw [getReg_setReg_ne (by omega), hx0],
              by simp only [List.reverse_nil, List.nil_append, r2]; exact getReg_setReg_ne (by omega) [], hsp2,
              .step1 (by dsimp [Cfg.space]; omega) hstep0
                (.branchLeft (by dsimp [Cfg.space]; omega) hstep1 (.step1 (by dsimp [Cfg.space]; omega) hstep2
                    (.step1 (by dsimp [Cfg.space]; omega) hstep3 (.refl (by dsimp [Cfg.space]; omega)))))⟩
    | cons bit ws ih =>
        intro regs hlen hx0 hwle hsp
        cases h1 : getReg regs 1 with
        | nil => simp [h1] at hwle
        | cons _ rest =>
            have hstep0 : M.step A ⟨off1, regs⟩ = .step1 ⟨off1 + 1, regs⟩ 1 none := by
              have h0 := hgAt 0 (by omega); simp only [Nat.add_zero] at h0
              simp [BQMachine.step, h0, guessLoopCode, execInstr, h1]
            have hstep1 : M.step A ⟨off1 + 1, regs⟩ = .branch ⟨off1 + 2, regs⟩ ⟨off1 + 4, regs⟩ 1 := by
              simp [BQMachine.step, hgAt 1 (by omega), guessLoopCode, execInstr]
            let r1 := setReg regs 1 rest
            have hstep4 : M.step A ⟨off1 + 4, regs⟩ = .step1 ⟨off1 + 5, r1⟩ 1 none := by
              simp [BQMachine.step, hgAt 4 (by omega), guessLoopCode, execInstr, h1, r1]
            have hstep5 : M.step A ⟨off1 + 5, r1⟩ = .branch ⟨off1 + 6, r1⟩ ⟨off1 + 8, r1⟩ 1 := by
              simp [BQMachine.step, hgAt 5 (by omega), guessLoopCode, execInstr]
            let r2 := setReg r1 2 (bit :: getReg r1 2)
            have hsp1 : regsSpace r1 + 1 = regsSpace regs := regsSpace_pop_drop regs 1 _ rest h1 (by omega)
            have hsp2 : regsSpace r2 ≤ regsSpace regs := by
              have hp := regsSpace_push_le r1 2 bit; dsimp only [r2]; omega
            have hpushSteps : NondetSteps M A (SM x.length) 3 ⟨off1 + 5, r1⟩ ⟨off1, r2⟩ [] := by
              cases bit with
              | true =>
                  have hs6 : M.step A ⟨off1 + 6, r1⟩ = .step1 ⟨off1 + 7, r2⟩ 1 none := by
                    simp [BQMachine.step, hgAt 6 (by omega), guessLoopCode, execInstr, r2]
                  have hs7 : M.step A ⟨off1 + 7, r2⟩ = .step1 ⟨off1, r2⟩ 1 none := by
                    simp [BQMachine.step, hgAt 7 (by omega), guessLoopCode, execInstr]
                  exact .branchLeft (by dsimp [Cfg.space]; omega) hstep5
                    (.step1 (by dsimp [Cfg.space]; omega) hs6 (.step1 (by dsimp [Cfg.space]; omega) hs7
                        (.refl (by dsimp [Cfg.space]; omega))))
              | false =>
                  have hs8 : M.step A ⟨off1 + 8, r1⟩ = .step1 ⟨off1 + 9, r2⟩ 1 none := by
                    simp [BQMachine.step, hgAt 8 (by omega), guessLoopCode, execInstr, r2]
                  have hs9 : M.step A ⟨off1 + 9, r2⟩ = .step1 ⟨off1, r2⟩ 1 none := by
                    simp [BQMachine.step, hgAt 9 (by omega), guessLoopCode, execInstr]
                  exact .branchRight (by dsimp [Cfg.space]; omega) hstep5
                    (.step1 (by dsimp [Cfg.space]; omega) hs8 (.step1 (by dsimp [Cfg.space]; omega) hs9
                        (.refl (by dsimp [Cfg.space]; omega))))
            have hlen2 : r2.length = 6 + V.numRegs := by simp [r2, r1, hlen]
            have hx2 : getReg r2 0 = x := by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hx0]
            have h1_2 : getReg r2 1 = rest := by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
            have h2_2 : getReg r2 2 = bit :: getReg regs 2 := by
              rw [getReg_setReg_self (by simp [r1, hlen]; omega), getReg_setReg_ne (by omega)]
            obtain ⟨n', regsEnd, hlenE, hxE, h2E, hspE, hrec⟩ :=
              ih r2 hlen2 hx2 (by rw [h1_2]; simp [h1] at hwle; omega) (by omega)
            have hpre : NondetSteps M A (SM x.length) 6 ⟨off1, regs⟩ ⟨off1, r2⟩ [] :=
              .step1 (by dsimp [Cfg.space]; omega) hstep0
                (.branchRight (by dsimp [Cfg.space]; omega) hstep1
                  (.step1 (by dsimp [Cfg.space]; omega) hstep4 hpushSteps))
            refine ⟨6 + n', regsEnd, hlenE, hxE, ?_, by omega, by simpa using hpre.trans hrec⟩
            rw [h2E, h2_2, List.reverse_cons, List.append_assoc, List.singleton_append]
  -- Assemble both parts of `guessAndRunMachine_spec`
  constructor
  · -- Part 1: Every space-bounded path makes `≤ QV (2 * |x| + W |x| + 2)` queries
    intro x n cEnd tr hpath; obtain ⟨regs1, t1, s1, hlen1, hx1, h1_1, h2_1, _, _, hpre⟩ := hPrefix x
    rcases detReach_nil_nondetSteps_split hpre hpath with ⟨rfl, _⟩ | ⟨n1, _, hp1⟩
    · exact Nat.zero_le _
    · have hinv1 : GuessInv x ⟨off1, regs1⟩ :=
        ⟨hlen1, hx1, le_rfl, by dsimp; omega, fun h => by dsimp at h; omega, by simp [h1_1, h2_1]⟩
      rcases hGuessSplit x n1 ⟨off1, regs1⟩ cEnd tr hinv1 hp1 with ⟨rfl, _⟩ |
        ⟨n2, cMid, hpcM, hlenM, hxM, hwM, hspM, hp2⟩
      · exact Nat.zero_le _
      · obtain ⟨fuel, r, hr, _, _, hq⟩ := hVerRun x cMid.regs hlenM hxM hwM hspM
        have hr' : runDetFuel M A fuel cMid = some r := by cases cMid; simp only at hpcM; subst hpcM; exact hr
        exact le_trans (runDetFuel_nondetSteps_transcript_le hp2 hr') hq
  · -- Part 2: Acceptance equivalence
    intro x; obtain ⟨regs1, t1, s1, hlen1, hx1, h1_1, h2_1, hsp1_tight, hs1, hpre⟩ := hPrefix x; constructor
    · -- Completeness
      intro ⟨w, hwle, hans⟩
      have hSMx : (4 * kW + 6 + cW) * (x.length + 2) ^ kW + 6 * x.length + 3 * W x.length + 2 * cW +
          SV (2 * x.length + W x.length + 2) + 30 ≤ SM x.length := hSbound x.length
      obtain ⟨nG, regsEnd, hlenE, hxE, h2E, hspE, hpG⟩ :=
        hGuessBuild x w.reverse regs1 hlen1 hx1 (by simp [h1_1, hwle]) hsp1_tight
      have hwE : getReg regsEnd 2 = w := by simpa [h2_1] using h2E
      obtain ⟨fuel, r, hr, hansR, hspR, _⟩ := hVerRun x regsEnd hlenE hxE (by rw [hwE]; exact hwle) (by omega)
      obtain ⟨nV, cEnd, hpV, hhalt⟩ := nondetSteps_of_runDetFuel hr; obtain ⟨nP, hpreN0⟩ := hpre.toNondetSteps
      have hpreN : NondetSteps M A (SM x.length) nP (M.initCfg x) ⟨off1, regs1⟩ [] := hpreN0.mono_space (by omega)
      have hpV' : NondetSteps M A (SM x.length) nV ⟨off2, regsEnd⟩ cEnd r.transcript := hpV.mono_space (by omega)
      have htot := (hpreN.trans hpG).trans hpV'; exact ⟨_, cEnd, _, htot, by rw [hhalt, hansR, hwE, hans]⟩
    · -- Soundness
      intro ⟨n, cEnd, tr, hpath, hhalt⟩
      rcases detReach_nil_nondetSteps_split hpre hpath with ⟨_, hnh⟩ | ⟨n1, _, hp1⟩
      · exact absurd hhalt (hnh true)
      · have hinv1 : GuessInv x ⟨off1, regs1⟩ :=
          ⟨hlen1, hx1, le_rfl, by dsimp; omega, fun h => by dsimp at h; omega, by simp [h1_1, h2_1]⟩
        rcases hGuessSplit x n1 ⟨off1, regs1⟩ cEnd tr hinv1 hp1 with ⟨_, hnh⟩ |
          ⟨n2, cMid, hpcM, hlenM, hxM, hwM, hspM, hp2⟩
        · exact absurd hhalt (hnh true)
        · obtain ⟨fuel, r, hr, hansR, _, _⟩ := hVerRun x cMid.regs hlenM hxM hwM hspM
          have hr' : runDetFuel M A fuel cMid = some r := by cases cMid; simp only at hpcM; subst hpcM; exact hr
          have heq := runDetFuel_nondetSteps_unique hp2 hhalt hr'
          exact ⟨getReg cMid.regs 2, hwM, by rw [← hansR, ← heq]⟩

/-- **`NP(A) ⊆ NPQUERY(A)`:** every relativized `NP(A)` language is decided by a polynomial-space
nondeterministic oracle machine making polynomially many queries along every path. -/
theorem inNP_subset_inNPBQ {A : Oracle} {L : Word → Bool} (h : InNP A L) : InNPBQ A L := by
  obtain ⟨V, T, cW, kW, hVdet, hVwf, ⟨cT, kT, hT⟩, hVtot, hL⟩ := h
  let ansV : Word → Bool := fun u => Classical.choose (hVtot u); let TB : Nat → Nat := fun m => cT * (m + 1) ^ kT
  have hTBmono : ∀ {a b}, a ≤ b → TB a ≤ TB b := fun hab =>
    Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) kT)
  have hSVmono : ∀ {a b}, a ≤ b → a + TB a ≤ b + TB b := fun hab =>
    Nat.add_le_add hab (hTBmono hab)
  have hVspec : ∀ u : Word, DetHaltsSpaceQ V A u (u.length + TB u.length) (TB u.length) (ansV u) := by
    intro u; obtain ⟨fuel, r, hr, hans, htime⟩ := Classical.choose_spec (hVtot u)
    obtain ⟨_, hsp, htr, _⟩ := runDetFuel_bounds hr
    have hinit := V.initCfg_space_le u; have htu : r.time ≤ TB u.length := le_trans htime (hT u.length)
    exact ⟨fuel, r, hr, hans, le_trans hsp (Nat.add_le_add hinit htu), le_trans htr htu⟩
  let Wpoly : Nat → Nat := fun n => cW * (n + 1) ^ kW
  let SM0 : Nat → Nat := fun n =>
    (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n + 3 * Wpoly n + 2 * cW +
      ((2 * n + Wpoly n + 2) + TB (2 * n + Wpoly n + 2)) + 30
  let QM : Nat → Nat := fun n => TB (2 * n + Wpoly n + 2); have hWpoly : PolyBound Wpoly := ⟨cW, kW, fun _ => le_rfl⟩
  have hArg : PolyBound (fun n => 2 * n + Wpoly n + 2) :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) hWpoly)
      (polyBound_const 2)
  have hQM : PolyBound QM := polyBound_comp ⟨cT, kT, fun _ => le_rfl⟩ hArg
  have hSM0 : PolyBound SM0 := by
    have h1 : PolyBound (fun n => (4 * kW + 6 + cW) * (n + 2) ^ kW) := polyBound_mul (polyBound_const _)
        (polyBound_comp (f := fun m => (m + 1) ^ kW) ⟨1, kW, fun m => by simp⟩
          (polyBound_add polyBound_id (polyBound_const 1)))
    have h12 : PolyBound (fun n => (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n) :=
      polyBound_add h1 (polyBound_mul (polyBound_const 6) polyBound_id)
    have h123 : PolyBound (fun n => (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n + 3 * Wpoly n) :=
      polyBound_add h12 (polyBound_mul (polyBound_const 3) hWpoly)
    have h1234 : PolyBound (fun n => (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n + 3 * Wpoly n + 2 * cW) :=
      polyBound_add h123 (polyBound_const _)
    exact polyBound_add (polyBound_add h1234 (polyBound_add hArg hQM)) (polyBound_const 30)
  obtain ⟨cS, kS, hSM⟩ := hSM0
  have hspec := guessAndRunMachine_spec A cW kW hVdet hVwf (fun m => m + TB m) TB
    (fun n => cS * (n + 1) ^ kS) hSVmono hTBmono hSM ansV hVspec
  refine ⟨guessAndRunMachine cW kW V, cS, kS, QM, guessAndRunMachine_wellFormed cW kW hVwf, hQM, hspec.1, fun x => ?_⟩
  rw [hL x]
  have heq : (∃ w, w.length ≤ cW * (x.length + 1) ^ kW ∧
        DetHaltsTime V A (pairWord x w) (T (pairWord x w).length) true) ↔
      (∃ w, w.length ≤ cW * (x.length + 1) ^ kW ∧ ansV (pairWord x w) = true) := by
    constructor
    · intro ⟨w, hwl, htrue⟩; refine ⟨w, hwl, ?_⟩; obtain ⟨f1, r1, hr1, ha1, _⟩ := htrue
      obtain ⟨f2, r2, hr2, ha2, _⟩ := Classical.choose_spec (hVtot (pairWord x w))
      have := runDetFuel_unique hr1 hr2; rw [this] at ha1; exact ha2.symm.trans ha1
    · intro ⟨w, hwl, hans⟩; refine ⟨w, hwl, ?_⟩
      obtain ⟨f, r, hr, ha, ht⟩ := Classical.choose_spec (hVtot (pairWord x w)); exact ⟨f, r, hr, ha.trans hans, ht⟩
  rw [heq, hspec.2 x]; constructor
  · intro ⟨n, cEnd, tr, hp, hh⟩; exact ⟨n, cEnd, tr, hp, hh, hspec.1 x n cEnd tr hp⟩
  · intro ⟨n, cEnd, tr, hp, hh, _⟩; exact ⟨n, cEnd, tr, hp, hh⟩

/-- **`co-NP(A) ⊆ co-NPQUERY(A)`:** direct complement of `inNP_subset_inNPBQ`. -/
theorem inCoNP_subset_inCoNPBQ {A : Oracle} {L : Word → Bool} (h : InCoNP A L) : InCoNPBQ A L := inNP_subset_inNPBQ h

/-! ## Section 3: Linear-Width Configuration Encoding & Pigeonhole Shortest-Path Bound -/

/-- Linear-width injective binary encoding of a register bank: `pairWord` doubles only the
left component, so `|encodeRegs ws| = 2 * regsSpace ws + 2 * ws.length`. -/
def encodeRegs : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeRegs ws)

/-- Exact bit length of `encodeRegs`. -/
theorem encodeRegs_length (ws : List Word) : (encodeRegs ws).length = 2 * regsSpace ws + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [encodeRegs, pairWord_length, ih, List.length_cons]
      have hsp : regsSpace (w :: ws) = w.length + regsSpace ws := rfl; omega

/-- Injectivity of `encodeRegs`. -/
theorem encodeRegs_injective : Function.Injective encodeRegs := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons w ws => have hlen := congrArg List.length h; simp [encodeRegs, pairWord_length] at hlen
  | cons w1 ws1 ih =>
      intro b h
      cases b with
      | nil => have hlen := congrArg List.length h; simp [encodeRegs, pairWord_length] at hlen
      | cons w2 ws2 => simp only [encodeRegs] at h; obtain ⟨rfl, htail⟩ := pairWord_injective h; rw [ih htail]

/-- Linear-width injective binary encoding of a machine configuration `c`. -/
def encodeCfg (c : Cfg) : Word := pairWord (List.replicate c.pc true) (encodeRegs c.regs)

/-- Exact bit length of `encodeCfg c`. -/
theorem encodeCfg_length (c : Cfg) : (encodeCfg c).length = 2 * c.pc + 2 * c.space + c.regs.length + 1 := by
  simp only [encodeCfg, pairWord_length, List.length_replicate, encodeRegs_length, Cfg.space]; omega

/-- Injectivity of `encodeCfg`. -/
theorem encodeCfg_injective : Function.Injective encodeCfg := by
  intro c1 c2 h
  rcases c1 with ⟨pc1, regs1⟩
  rcases c2 with ⟨pc2, regs2⟩
  simp only [encodeCfg] at h; obtain ⟨hpc, hregs⟩ := pairWord_injective h
  have hpc' : pc1 = pc2 := by have := congrArg List.length hpc; simpa using this
  have hregs' := encodeRegs_injective hregs; subst hpc'; subst hregs'; rfl

/-- Maximum bit length of `encodeCfg c` for any valid configuration of `M` within space `S`. -/
def cfgWidth (M : BQMachine) (S : Nat) : Nat := 2 * M.code.length + 2 * S + M.numRegs + 1

/-- Front-padded fixed-width (`W + 1`-bit) encoding of any word `w` with `w.length ≤ W`:
leading `false` bits followed by a single `true` delimiter and `w`. -/
def padWordFront (W : Nat) (w : Word) : Word := List.replicate (W - w.length) false ++ true :: w

/-- Exact length of `padWordFront W w` when `w.length ≤ W`. -/
theorem padWordFront_length {W : Nat} {w : Word} (h : w.length ≤ W) : (padWordFront W w).length = W + 1 := by
  simp only [padWordFront, List.length_append, List.length_replicate, List.length_cons]; omega

/-- Inverse decoder for `padWordFront`: strips leading `false` bits and the single `true`
delimiter; returns `none` on all-`false` words. -/
def unpadWordFront : Word → Option Word
  | [] => none
  | true :: rest => some rest
  | false :: rest => unpadWordFront rest

/-- `unpadWordFront` is a left inverse to `padWordFront`. -/
@[simp] theorem unpadWordFront_padWordFront (W : Nat) (w : Word) :
    unpadWordFront (padWordFront W w) = some w := by
  unfold padWordFront; generalize W - w.length = k
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, unpadWordFront] using ih

/-- Injectivity of `padWordFront W` on words of length `≤ W`. -/
theorem padWordFront_injective {W : Nat} {w1 w2 : Word} (h : padWordFront W w1 = padWordFront W w2) : w1 = w2 := by
  have h1 := congrArg unpadWordFront h; simp only [unpadWordFront_padWordFront, Option.some.injEq] at h1; exact h1

/-- Invariance of `c.pc ≤ M.code.length` and `c.regs.length = M.numRegs` along `NondetSteps`. -/
theorem nondetSteps_wellFormed_inv {M : BQMachine} {A : Oracle} {S n : Nat} {c0 cEnd : Cfg} {tr : List (Word × Bool)}
    (hwf : M.WellFormed) (hpc0 : c0.pc ≤ M.code.length) (hreg0 : c0.regs.length = M.numRegs)
    (h : NondetSteps M A S n c0 cEnd tr) :
    cEnd.pc ≤ M.code.length ∧ cEnd.regs.length = M.numRegs := by
  induction h with
  | refl _ => exact ⟨hpc0, hreg0⟩
  | @step1 k c c' cEnd dt qOpt tr _ hstep _ ih =>
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep
          have hlt : c.pc < M.code.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi
          have hmem : i ∈ M.code := List.mem_of_getElem? hi
          exact ih (execInstr_step1_pc_le hlt (hwf.2.2 i hmem) hstep)
            ((execInstr_step1_regs_length hstep).trans hreg0)
  | @branchLeft k c c1 c2 cEnd dt tr _ hstep _ ih =>
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep
          have hlt : c.pc < M.code.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi
          cases i <;> simp [execInstr] at hstep
          · split at hstep <;> cases hstep
          · split at hstep <;> cases hstep
          · rcases hstep with ⟨rfl, _, _⟩
            exact ih (by dsimp; omega) hreg0
  | @branchRight k c c1 c2 cEnd dt tr _ hstep _ ih =>
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep; have hmem : i ∈ M.code := List.mem_of_getElem? hi; have hj := hwf.2.2 i hmem
          cases i <;> simp [execInstr, Instr.jumpsLe] at hstep hj
          · split at hstep <;> cases hstep
          · split at hstep <;> cases hstep
          · rcases hstep with ⟨_, rfl, _⟩
            exact ih hj hreg0

/-- Splitting a `NondetSteps` path of length `n` at any intermediate index `k ≤ n`. -/
theorem nondetSteps_splitAt {M : BQMachine} {A : Oracle} {S n : Nat} {c0 cEnd : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M A S n c0 cEnd tr) :
    ∀ k ≤ n, ∃ cMid tr1 tr2, NondetSteps M A S k c0 cMid tr1 ∧ NondetSteps M A S (n - k) cMid cEnd tr2 := by
  induction h with
  | @refl c hc =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨c, [], [], .refl hc, .refl hc⟩
  | @step1 m c c' cEnd dt qOpt tr hc hstep hrest ih =>
      intro k hk
      cases k with
      | zero => exact ⟨c, [], optCons qOpt tr, .refl hc, .step1 hc hstep hrest⟩
      | succ k =>
          obtain ⟨cMid, tr1, tr2, h1, h2⟩ := ih k (by omega)
          exact ⟨cMid, optCons qOpt tr1, tr2, .step1 hc hstep h1, by simpa using h2⟩
  | @branchLeft m c c1 c2 cEnd dt tr hc hstep hrest ih =>
      intro k hk
      cases k with
      | zero => exact ⟨c, [], tr, .refl hc, .branchLeft hc hstep hrest⟩
      | succ k =>
          obtain ⟨cMid, tr1, tr2, h1, h2⟩ := ih k (by omega)
          exact ⟨cMid, tr1, tr2, .branchLeft hc hstep h1, by simpa using h2⟩
  | @branchRight m c c1 c2 cEnd dt tr hc hstep hrest ih =>
      intro k hk
      cases k with
      | zero => exact ⟨c, [], tr, .refl hc, .branchRight hc hstep hrest⟩
      | succ k =>
          obtain ⟨cMid, tr1, tr2, h1, h2⟩ := ih k (by omega)
          exact ⟨cMid, tr1, tr2, .branchRight hc hstep h1, by simpa using h2⟩

/-- **Pigeonhole shortest-path lemma (`nondetSteps_short`):** any space-`S` path of a well-formed
machine `M` can be shortened to strictly fewer than `2 ^ (cfgWidth M S + 1)` steps. -/
theorem nondetSteps_short {M : BQMachine} {A : Oracle} {S n : Nat} {c0 cEnd : Cfg} {tr : List (Word × Bool)}
    (hwf : M.WellFormed) (hpc0 : c0.pc ≤ M.code.length) (hreg0 : c0.regs.length = M.numRegs)
    (h : NondetSteps M A S n c0 cEnd tr) :
    ∃ n' tr', n' < 2 ^ (cfgWidth M S + 1) ∧ NondetSteps M A S n' c0 cEnd tr' := by
  induction n using Nat.strong_induction_on generalizing tr with
  | h n ih =>
      by_cases hlt : n < 2 ^ (cfgWidth M S + 1)
      · exact ⟨n, tr, hlt, h⟩
      · set W := cfgWidth M S
        let nthCfg : Fin (n + 1) → Cfg := fun i => Classical.choose (nondetSteps_splitAt h i.val (by omega))
        have hnth : ∀ i : Fin (n + 1), ∃ tr1 tr2, NondetSteps M A S i.val c0 (nthCfg i) tr1 ∧
              NondetSteps M A S (n - i.val) (nthCfg i) cEnd tr2 :=
          fun i => Classical.choose_spec (nondetSteps_splitAt h i.val (by omega))
        have hlen_enc : ∀ i : Fin (n + 1), (encodeCfg (nthCfg i)).length ≤ W := by
          intro i; obtain ⟨tr1, _, h1, _⟩ := hnth i
          obtain ⟨hpc_i, hreg_i⟩ := nondetSteps_wellFormed_inv hwf hpc0 hreg0 h1
          have hsp_i : (nthCfg i).space ≤ S := h1.end_space_le; rw [encodeCfg_length]; dsimp [W, cfgWidth]; omega
        let f : Fin (n + 1) → Fin (2 ^ (W + 1)) := fun i =>
          ⟨bitsToNat (padWordFront W (encodeCfg (nthCfg i))), by
            have hb := bitsToNat_lt (padWordFront W (encodeCfg (nthCfg i)))
            rwa [padWordFront_length (hlen_enc i)] at hb⟩
        have hcard : Fintype.card (Fin (2 ^ (W + 1))) < Fintype.card (Fin (n + 1)) := by
          simp only [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hcfgEq : nthCfg i = nthCfg j := by
          have hnat : bitsToNat (padWordFront W (encodeCfg (nthCfg i))) =
              bitsToNat (padWordFront W (encodeCfg (nthCfg j))) := congrArg Fin.val hfij
          have hpad : padWordFront W (encodeCfg (nthCfg i)) = padWordFront W (encodeCfg (nthCfg j)) := by
            have h1 := natToBits_bitsToNat (padWordFront W (encodeCfg (nthCfg i)))
            have h2 := natToBits_bitsToNat (padWordFront W (encodeCfg (nthCfg j)))
            rw [padWordFront_length (hlen_enc i)] at h1; rw [padWordFront_length (hlen_enc j)] at h2
            rw [← h1, ← h2, hnat]
          exact encodeCfg_injective (padWordFront_injective hpad)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hltij | hgtij
        · obtain ⟨tr1, _, h1, _⟩ := hnth i; obtain ⟨_, tr2, _, h2⟩ := hnth j; rw [← hcfgEq] at h2
          exact ih (i.val + (n - j.val)) (by omega) (h1.trans h2)
        · obtain ⟨tr1, _, h1, _⟩ := hnth j; obtain ⟨_, tr2, _, h2⟩ := hnth i; rw [hcfgEq] at h2
          exact ih (j.val + (n - i.val)) (by omega) (h1.trans h2)

/-! ## Section 4: Relativized Polynomial-Hierarchy Levels (`InSigmaK`) -/

/-- Relativized `k`-th level of the polynomial hierarchy `Σ_k^P(A)` defined via bounded
alternating polynomial-length quantifiers over a concrete `InP A` base predicate. -/
def InSigmaK (A : Oracle) : Nat → (Word → Bool) → Prop
  | 0, L => InP A L
  | k + 1, L =>
      ∃ (V : Word → Bool) (cW kW : Nat), InSigmaK A k (fun u => !V u) ∧ ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ kW ∧ V (pairWord x w) = true

/-- Level `0` of `InSigmaK` is `InP A`. -/
theorem inSigmaK_zero_iff_inP (A : Oracle) (L : Word → Bool) : InSigmaK A 0 L ↔ InP A L := Iff.rfl

/-- Level `1` of `InSigmaK` coincides with `InNP A`. -/
theorem inSigmaK_one_iff_inNP (A : Oracle) (L : Word → Bool) : InSigmaK A 1 L ↔ InNP A L := by
  constructor
  · intro ⟨V, cW, kW, hVcompl, hL⟩
    have hVP : InP A V := by simpa using inP_compl hVcompl
    obtain ⟨M, T, hDet, hwf, hT, hrun⟩ := hVP
    refine ⟨M, T, cW, kW, hDet, hwf, hT, fun u => ⟨V u, hrun u⟩, fun x => ?_⟩; rw [hL x]; constructor
    · intro ⟨w, hwl, hv⟩; exact ⟨w, hwl, by simpa [hv] using hrun (pairWord x w)⟩
    · intro ⟨w, hwl, htrue⟩; obtain ⟨f1, r1, hr1, ha1, _⟩ := htrue
      obtain ⟨f2, r2, hr2, ha2, _⟩ := hrun (pairWord x w)
      have heq := runDetFuel_unique hr1 hr2; rw [heq] at ha1; exact ⟨w, hwl, ha2.symm.trans ha1⟩
  · intro ⟨V, T, cW, kW, hDet, hwf, hT, hVtot, hL⟩
    let L_V : Word → Bool := fun u => Classical.choose (hVtot u)
    have hLVP : InP A L_V := ⟨V, T, hDet, hwf, hT, fun u => Classical.choose_spec (hVtot u)⟩
    refine ⟨L_V, cW, kW, inP_compl hLVP, fun x => ?_⟩; rw [hL x]; constructor
    · intro ⟨w, hwl, htrue⟩; obtain ⟨f1, r1, hr1, ha1, _⟩ := htrue
      obtain ⟨f2, r2, hr2, ha2, _⟩ := Classical.choose_spec (hVtot (pairWord x w))
      have heq := runDetFuel_unique hr1 hr2; rw [heq] at ha1; exact ⟨w, hwl, ha2.symm.trans ha1⟩
    · intro ⟨w, hwl, hv⟩; obtain ⟨f, r, hr, ha, ht⟩ := Classical.choose_spec (hVtot (pairWord x w))
      exact ⟨w, hwl, f, r, hr, ha.trans hv, ht⟩

/-! ## Section 5: Pure Savitch Configuration Decoding & Reachability Predicate -/

/-- Exact validity predicate for a configuration of `M` within space bound `S`. -/
def ValidCfg (M : BQMachine) (S : Nat) (c : Cfg) : Prop :=
  c.pc ≤ M.code.length ∧ c.regs.length = M.numRegs ∧ c.space ≤ S

/-- Fixed-width (`cfgWidth M S + 1`-bit) padded encoding of configuration `c`. -/
def padCfg (M : BQMachine) (S : Nat) (c : Cfg) : Word := padWordFront (cfgWidth M S) (encodeCfg c)

/-- Every valid configuration's `encodeCfg` fits in `cfgWidth M S` bits. -/
theorem encodeCfg_length_le_cfgWidth {M : BQMachine} {S : Nat} {c : Cfg}
    (hc : ValidCfg M S c) : (encodeCfg c).length ≤ cfgWidth M S := by
  rw [encodeCfg_length]
  rcases hc with ⟨hpc, hreg, hsp⟩
  dsimp [cfgWidth]; omega

/-- `padCfg M S c` has exact length `cfgWidth M S + 1` for every valid configuration `c`. -/
theorem padCfg_length {M : BQMachine} {S : Nat} {c : Cfg} (hc : ValidCfg M S c) :
    (padCfg M S c).length = cfgWidth M S + 1 :=
  padWordFront_length (encodeCfg_length_le_cfgWidth hc)

/-- Decode a list of `k` registers from `encodeRegs ws`. -/
def decodeRegs : Nat → Word → Option (List Word)
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, w =>
      match unpairWord w with
      | none => none
      | some (a, rest) =>
          match decodeRegs k rest with
          | none => none
          | some ws => some (a :: ws)

/-- `decodeRegs` is a left inverse to `encodeRegs`. -/
theorem decodeRegs_encodeRegs (ws : List Word) : decodeRegs ws.length (encodeRegs ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [decodeRegs, encodeRegs, ih]

/-- Exact characterization of `decodeRegs`. -/
theorem decodeRegs_some_iff {k : Nat} {w : Word} {ws : List Word} :
    decodeRegs k w = some ws ↔ ws.length = k ∧ encodeRegs ws = w := by
  induction k generalizing w ws with
  | zero =>
      cases w with
      | nil =>
          cases ws with
          | nil => simp [decodeRegs, encodeRegs]
          | cons _ _ => simp [decodeRegs]
      | cons b rest =>
          constructor
          · intro h; simp [decodeRegs] at h
          · rintro ⟨hl, he⟩
            cases ws with
            | nil => simp [encodeRegs] at he
            | cons _ _ => simp at hl
  | succ k ih =>
      constructor
      · intro h; simp only [decodeRegs] at h
        cases hu : unpairWord w with
        | none => simp [hu] at h
        | some ab =>
            rcases ab with ⟨a, rest⟩
            simp only [hu] at h
            cases hd : decodeRegs k rest with
            | none => simp [hd] at h
            | some ws' =>
                simp only [hd, Option.some.injEq] at h; subst h; obtain ⟨hl, he⟩ := ih.mp hd
                exact ⟨by simp [hl], by simp [encodeRegs, he, (unpairWord_sound hu).symm]⟩
      · rintro ⟨hl, rfl⟩
        cases ws with
        | nil => simp at hl
        | cons a ws' =>
            have h' : ws'.length = k := by simpa using hl
            subst h'; exact decodeRegs_encodeRegs (a :: ws')

/-- Parse an all-`true` unary word of length at most `maxPC`. -/
def decodeUnaryLe : Nat → Word → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | m + 1, true :: rest => (decodeUnaryLe m rest).map (· + 1)
  | _ + 1, false :: _ => none

/-- Exact characterization of `decodeUnaryLe`. -/
theorem decodeUnaryLe_some_iff {maxPC : Nat} {w : Word} {pc : Nat} :
    decodeUnaryLe maxPC w = some pc ↔ pc ≤ maxPC ∧ w = List.replicate pc true := by
  induction maxPC generalizing w pc with
  | zero =>
      cases w with
      | nil =>
          constructor
          · intro h; simp [decodeUnaryLe] at h; subst h; exact ⟨le_rfl, rfl⟩
          · rintro ⟨hle, _⟩; rcases Nat.le_zero.mp hle with rfl; rfl
      | cons _ _ =>
          constructor
          · intro h; cases h
          · rintro ⟨hle, hw⟩; rcases Nat.le_zero.mp hle with rfl; simp at hw
  | succ m ih =>
      cases w with
      | nil =>
          constructor
          · intro h; simp [decodeUnaryLe] at h; subst h; exact ⟨Nat.zero_le _, rfl⟩
          · rintro ⟨_, hw⟩
            cases pc with
            | zero => rfl
            | succ _ => simp at hw
      | cons b rest =>
          cases b with
          | false =>
              constructor
              · intro h; cases h
              · rintro ⟨_, hw⟩
                cases pc with
                | zero => simp at hw
                | succ _ => simp [List.replicate_succ] at hw
          | true =>
              simp only [decodeUnaryLe, Option.map_eq_some_iff]; constructor
              · rintro ⟨pc', hpc', rfl⟩
                obtain ⟨hle, rfl⟩ := ih.mp hpc'; exact ⟨by omega, by simp [List.replicate_succ]⟩
              · rintro ⟨hle, hw⟩
                cases pc with
                | zero => simp at hw
                | succ pc' =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hw
                    exact ⟨pc', ih.mpr ⟨by omega, hw⟩, rfl⟩

/-- Decode an unpadded word `e` into a valid `M`-configuration within space `S`. -/
def decodeValidCfg (M : BQMachine) (S : Nat) (e : Word) : Option Cfg := match unpairWord e with
  | none => none
  | some (pcW, regsW) =>
      match decodeUnaryLe M.code.length pcW, decodeRegs M.numRegs regsW with
      | some pc, some regs => if regsSpace regs ≤ S then some ⟨pc, regs⟩ else none
      | _, _ => none

/-- Exact characterization of `decodeValidCfg`. -/
theorem decodeValidCfg_some_iff {M : BQMachine} {S : Nat} {e : Word} {c : Cfg} :
    decodeValidCfg M S e = some c ↔ ValidCfg M S c ∧ encodeCfg c = e := by
  constructor
  · intro h; unfold decodeValidCfg at h
    cases hu : unpairWord e with
    | none => simp [hu] at h
    | some pr =>
        rcases pr with ⟨pcW, regsW⟩
        simp only [hu] at h
        cases hp : decodeUnaryLe M.code.length pcW with
        | none => simp [hp] at h
        | some pc =>
            cases hr : decodeRegs M.numRegs regsW with
            | none => simp [hp, hr] at h
            | some regs =>
                simp only [hp, hr] at h
                split_ifs at h with hsp
                · obtain ⟨rfl⟩ := Option.some.inj h; obtain ⟨hpc, rfl⟩ := decodeUnaryLe_some_iff.mp hp
                  obtain ⟨hlen, rfl⟩ := decodeRegs_some_iff.mp hr
                  exact ⟨⟨hpc, hlen, hsp⟩, by simp [encodeCfg, (unpairWord_sound hu).symm]⟩
  · rintro ⟨⟨hpc, hlen, hsp⟩, rfl⟩
    unfold decodeValidCfg
    simp only [encodeCfg, unpairWord_pairWord, decodeUnaryLe_some_iff.mpr ⟨hpc, rfl⟩,
      decodeRegs_some_iff.mpr ⟨hlen, rfl⟩]
    have hsp' : regsSpace c.regs ≤ S := hsp; simp [hsp']

/-- Decode a padded word into a valid `M`-configuration within space `S`. -/
def decodePaddedCfg (M : BQMachine) (S : Nat) (u : Word) : Option Cfg := match unpadWordFront u with
  | none => none
  | some e => decodeValidCfg M S e

/-- `decodePaddedCfg` inverts `padCfg` on every valid configuration. -/
theorem decodePaddedCfg_padCfg {M : BQMachine} {S : Nat} {c : Cfg} (hc : ValidCfg M S c) :
    decodePaddedCfg M S (padCfg M S c) = some c := by
  simp only [decodePaddedCfg, padCfg, unpadWordFront_padWordFront]; exact decodeValidCfg_some_iff.mpr ⟨hc, rfl⟩

/-- `decodePaddedCfg` also accepts `true :: encodeCfg c` without leading `false` padding. -/
theorem decodePaddedCfg_cons_true {M : BQMachine} {S : Nat} {c : Cfg} (hc : ValidCfg M S c) :
    decodePaddedCfg M S (true :: encodeCfg c) = some c := by
  simp only [decodePaddedCfg, unpadWordFront]; exact decodeValidCfg_some_iff.mpr ⟨hc, rfl⟩

/-- Boolean predicate checking whether a padded word encodes an accepting configuration of `M`. -/
def isAcceptingPadded (M : BQMachine) (S : Nat) (u : Word) : Bool := match decodePaddedCfg M S u with
  | none => false
  | some c => decide (M.code[c.pc]? = some (.halt true))

/-- `M.step A c = .halt true` iff `M.code[c.pc]? = some (.halt true)`. -/
theorem step_eq_halt_true_iff (M : BQMachine) (A : Oracle) (c : Cfg) :
    M.step A c = .halt true ↔ M.code[c.pc]? = some (.halt true) := by
  unfold BQMachine.step
  cases h : M.code[c.pc]? with
  | none => simp
  | some i =>
      cases i <;> simp [execInstr]
      all_goals try (split <;> simp)

/-- Computable 0-or-1-step Savitch base predicate on two padded words `u, v`. -/
def savitchBaseBool (M : BQMachine) (A : Oracle) (S : Nat) (u v : Word) : Bool :=
  match decodePaddedCfg M S u, decodePaddedCfg M S v with
  | some c1, some c2 =>
      if c1 == c2 then true
      else match M.step A c1 with
        | .step1 c' _ _ => c' == c2
        | .branch cA cB _ => (cA == c2) || (cB == c2)
        | .halt _ => false
  | _, _ => false

/-- Pure Savitch recursive reachability predicate at depth `d`. -/
def savitchReachBool (M : BQMachine) (A : Oracle) (S : Nat) : Nat → Word → Word → Bool
  | 0, u, v => savitchBaseBool M A S u v
  | d + 1, u, v =>
      (List.range (2 ^ (cfgWidth M S + 1))).any fun k =>
        let m := natToBits (cfgWidth M S + 1) k
        savitchReachBool M A S d u m && savitchReachBool M A S d m v

/-- Soundness of `savitchBaseBool`. -/
theorem savitchBaseBool_sound {M : BQMachine} {A : Oracle} {S : Nat} {u v : Word}
    (h : savitchBaseBool M A S u v = true) :
    ∃ c1 c2 n tr, decodePaddedCfg M S u = some c1 ∧ decodePaddedCfg M S v = some c2 ∧
      n ≤ 1 ∧ NondetSteps M A S n c1 c2 tr := by
  unfold savitchBaseBool at h
  cases hu : decodePaddedCfg M S u with
  | none => simp [hu] at h
  | some c1 =>
      cases hv : decodePaddedCfg M S v with
      | none => simp [hu, hv] at h
      | some c2 =>
          simp only [hu, hv] at h
          have hc1 : ValidCfg M S c1 := by
            unfold decodePaddedCfg at hu
            cases h1 : unpadWordFront u with
            | none => simp [h1] at hu
            | some e1 => simp [h1] at hu; exact (decodeValidCfg_some_iff.mp hu).1
          have hc2 : ValidCfg M S c2 := by
            unfold decodePaddedCfg at hv
            cases h2 : unpadWordFront v with
            | none => simp [h2] at hv
            | some e2 => simp [h2] at hv; exact (decodeValidCfg_some_iff.mp hv).1
          split_ifs at h with heq
          · have h12 : c1 = c2 := beq_iff_eq.mp heq
            subst h12; exact ⟨c1, c1, 0, [], rfl, rfl, Nat.zero_le _, .refl hc1.2.2⟩
          · cases hs : M.step A c1 with
            | halt _ => simp [hs] at h
            | step1 c' dt qOpt =>
                simp only [hs, beq_iff_eq] at h; subst h
                exact ⟨c1, c', 1, optCons qOpt [], rfl, rfl, le_rfl, .step1 hc1.2.2 hs (.refl hc2.2.2)⟩
            | branch cA cB dt =>
                simp only [hs, Bool.or_eq_true, beq_iff_eq] at h
                rcases h with rfl | rfl
                · exact ⟨c1, cA, 1, [], rfl, rfl, le_rfl, .branchLeft hc1.2.2 hs (.refl hc2.2.2)⟩
                · exact ⟨c1, cB, 1, [], rfl, rfl, le_rfl, .branchRight hc1.2.2 hs (.refl hc2.2.2)⟩

/-- Soundness of `savitchReachBool`. -/
theorem savitchReachBool_sound {M : BQMachine} {A : Oracle} {S d : Nat} {u v : Word}
    (h : savitchReachBool M A S d u v = true) :
    ∃ c1 c2 n tr, decodePaddedCfg M S u = some c1 ∧ decodePaddedCfg M S v = some c2 ∧
      NondetSteps M A S n c1 c2 tr := by
  induction d generalizing u v with
  | zero => obtain ⟨c1, c2, n, tr, hu, hv, _, hp⟩ := savitchBaseBool_sound h; exact ⟨c1, c2, n, tr, hu, hv, hp⟩
  | succ d ih =>
      simp only [savitchReachBool, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
      obtain ⟨k, _, h1, h2⟩ := h; obtain ⟨c1, cMid1, n1, tr1, hu, hm1, hp1⟩ := ih h1
      obtain ⟨cMid2, c2, n2, tr2, hm2, hv, hp2⟩ := ih h2
      rw [hm1, Option.some.injEq] at hm2; subst hm2; exact ⟨c1, c2, n1 + n2, tr1 ++ tr2, hu, hv, hp1.trans hp2⟩

/-- Completeness of `savitchReachBool` for any encodings `u, v` decoding to `c1, c2`. -/
theorem savitchReachBool_complete {M : BQMachine} {A : Oracle} {S d n : Nat}
    {c1 c2 : Cfg} {u v : Word} {tr : List (Word × Bool)}
    (hwf : M.WellFormed) (hc1 : ValidCfg M S c1)
    (hu : decodePaddedCfg M S u = some c1) (hv : decodePaddedCfg M S v = some c2)
    (hp : NondetSteps M A S n c1 c2 tr) (hn : n ≤ 2 ^ d) :
    savitchReachBool M A S d u v = true := by
  induction d generalizing n c1 c2 u v tr with
  | zero =>
      have hn1 : n ≤ 1 := by simpa using hn
      simp only [savitchReachBool, savitchBaseBool, hu, hv]
      cases hp with
      | refl _ => simp
      | step1 _ hstep hrest =>
          cases hrest with
          | refl _ =>
              by_cases heq : c1 == c2
              · simp [heq]
              · simp [heq, hstep]
          | step1 _ _ _ => omega
          | branchLeft _ _ _ => omega
          | branchRight _ _ _ => omega
      | branchLeft _ hstep hrest =>
          cases hrest with
          | refl _ =>
              by_cases heq : c1 == c2
              · simp [heq]
              · simp [heq, hstep]
          | step1 _ _ _ => omega
          | branchLeft _ _ _ => omega
          | branchRight _ _ _ => omega
      | branchRight _ hstep hrest =>
          cases hrest with
          | refl _ =>
              by_cases heq : c1 == c2
              · simp [heq]
              · simp [heq, hstep]
          | step1 _ _ _ => omega
          | branchLeft _ _ _ => omega
          | branchRight _ _ _ => omega
  | succ d ih =>
      set k := min n (2 ^ d); obtain ⟨cMid, tr1, tr2, h1, h2⟩ := nondetSteps_splitAt hp k (Nat.min_le_left _ _)
      obtain ⟨hpcM, hregM⟩ := nondetSteps_wellFormed_inv hwf hc1.1 hc1.2.1 h1
      have hcMid : ValidCfg M S cMid := ⟨hpcM, hregM, h1.end_space_le⟩
      have hmid_len : (padCfg M S cMid).length = cfgWidth M S + 1 := padCfg_length hcMid
      have hmid_lt : bitsToNat (padCfg M S cMid) < 2 ^ (cfgWidth M S + 1) := by
        have h := bitsToNat_lt (padCfg M S cMid); rwa [hmid_len] at h
      have hmid_eq : natToBits (cfgWidth M S + 1) (bitsToNat (padCfg M S cMid)) = padCfg M S cMid := by
        rw [← hmid_len]; exact natToBits_bitsToNat _
      have hk1 : k ≤ 2 ^ d := Nat.min_le_right _ _
      have hk2 : n - k ≤ 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        dsimp [k]; omega
      simp only [savitchReachBool, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact ⟨bitsToNat (padCfg M S cMid), hmid_lt,
        by rw [hmid_eq]; exact ih hc1 hu (decodePaddedCfg_padCfg hcMid) h1 hk1,
        by rw [hmid_eq]; exact ih hcMid (decodePaddedCfg_padCfg hcMid) hv h2 hk2⟩

/-- Exact pure Savitch characterization of `NondetAcceptsSpace` starting from `true :: encodeCfg (M.initCfg x)`. -/
theorem nondetAcceptsSpace_iff_savitch {M : BQMachine} {A : Oracle} {x : Word} {S : Nat} (hwf : M.WellFormed) :
    NondetAcceptsSpace M A x S ↔ x.length ≤ S ∧ ∃ k < 2 ^ (cfgWidth M S + 1), let v := natToBits (cfgWidth M S + 1) k
        isAcceptingPadded M S v = true ∧
        savitchReachBool M A S (cfgWidth M S + 1) (true :: encodeCfg (M.initCfg x)) v = true := by
  have hinitSp : (M.initCfg x).space = x.length := by simp [BQMachine.initCfg, Cfg.space, regsSpace_initRegs_eq hwf.1]
  constructor
  · rintro ⟨n, cEnd, tr, hp, hhalt⟩
    have hsp0 : (M.initCfg x).space ≤ S := nondetSteps_start_space_le hp
    have hxle : x.length ≤ S := by omega
    have hc0 : ValidCfg M S (M.initCfg x) := ⟨Nat.zero_le _, by simp [BQMachine.initCfg], hsp0⟩
    obtain ⟨n', tr', hlt, hp'⟩ := nondetSteps_short hwf hc0.1 hc0.2.1 hp
    obtain ⟨hpcE, hregE⟩ := nondetSteps_wellFormed_inv hwf hc0.1 hc0.2.1 hp'
    have hcE : ValidCfg M S cEnd := ⟨hpcE, hregE, hp'.end_space_le⟩
    have hlenE : (padCfg M S cEnd).length = cfgWidth M S + 1 := padCfg_length hcE
    have hltE : bitsToNat (padCfg M S cEnd) < 2 ^ (cfgWidth M S + 1) := by
      have h := bitsToNat_lt (padCfg M S cEnd); rwa [hlenE] at h
    have heqE : natToBits (cfgWidth M S + 1) (bitsToNat (padCfg M S cEnd)) = padCfg M S cEnd := by
      rw [← hlenE]; exact natToBits_bitsToNat _
    refine ⟨hxle, bitsToNat (padCfg M S cEnd), hltE, ?_, ?_⟩
    · show isAcceptingPadded M S (natToBits (cfgWidth M S + 1) (bitsToNat (padCfg M S cEnd))) = true
      rw [heqE]; simp [isAcceptingPadded, decodePaddedCfg_padCfg hcE, (step_eq_halt_true_iff M A cEnd).mp hhalt]
    · show savitchReachBool M A S (cfgWidth M S + 1) (true :: encodeCfg (M.initCfg x))
          (natToBits (cfgWidth M S + 1) (bitsToNat (padCfg M S cEnd))) = true
      rw [heqE]
      exact savitchReachBool_complete hwf hc0 (decodePaddedCfg_cons_true hc0)
        (decodePaddedCfg_padCfg hcE) hp' (Nat.le_of_lt hlt)
  · rintro ⟨hxle, k, _, hacc, hreach⟩
    have hc0 : ValidCfg M S (M.initCfg x) := ⟨Nat.zero_le _, by simp [BQMachine.initCfg], by omega⟩
    obtain ⟨c1, c2, n, tr, hu, hv, hp⟩ := savitchReachBool_sound hreach
    have hc1eq : c1 = M.initCfg x := by rw [decodePaddedCfg_cons_true hc0, Option.some.injEq] at hu; exact hu.symm
    subst hc1eq
    have hhalt : M.step A c2 = .halt true := by
      simp only [isAcceptingPadded, hv, decide_eq_true_eq] at hacc; exact (step_eq_halt_true_iff M A c2).mpr hacc
    exact ⟨n, c2, tr, hp, hhalt⟩

/-! ## Section 6: Structured `SProg` Building Blocks for the Savitch Machine -/

/-- Sequence a list of structured subprograms. -/
def seqList : List SProg → SProg
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- `ValidDet` for `seqList`. -/
theorem validDet_seqList {R : Nat} {ps : List SProg} (h : ∀ p ∈ ps, ValidDet R p) : ValidDet R (seqList ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
      cases ps with
      | nil => exact h p (by simp)
      | cons q qs => exact ⟨h p (by simp), ih (fun r hr => h r (List.mem_cons_of_mem p hr))⟩

/-- Clear `count` consecutive registers starting at `lo`. -/
def clearFromProg (lo : Nat) : Nat → SProg
  | 0 => .skip
  | k + 1 => .seq (.instr (.clear lo)) (clearFromProg (lo + 1) k)

/-- `ValidDet` for `clearFromProg`. -/
theorem validDet_clearFromProg {R lo count : Nat} : lo + count ≤ R → ValidDet R (clearFromProg lo count) := by
  induction count generalizing lo with
  | zero => intro _; trivial
  | succ k ih => intro h; exact ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ih (by omega)⟩

/-- Exact `EvalSProg` semantics of `clearFromProg`. -/
theorem evalSProg_clearFromProg (A : Oracle) (lo count : Nat) (regs : List Word) (hfit : lo + count ≤ regs.length) :
    ∃ regs' t, regs'.length = regs.length ∧ (∀ r, lo ≤ r → r < lo + count → getReg regs' r = []) ∧
      (∀ r, r < lo ∨ lo + count ≤ r → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs ∧ t ≤ count ∧
      EvalSProg A (clearFromProg lo count) regs (.cont regs' t (regsSpace regs) []) := by
  induction count generalizing lo regs with
  | zero => exact ⟨regs, 0, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl, le_rfl, le_rfl, EvalSProg.skip A regs⟩
  | succ k ih =>
      let r1 := setReg regs lo []
      have h1 : EvalSProg A (.instr (.clear lo)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear lo) rfl regs
      have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs lo [] (by simp)
      rw [max_eq_left hsp1] at h1
      obtain ⟨r2, t2, hlen2, hclr2, hpres2, hsp2, ht2, hev2⟩ := ih (lo + 1) r1 (by simp [r1]; omega)
      have hcomb := h1.seq_cont hev2; rw [max_eq_left hsp1] at hcomb
      refine ⟨r2, 1 + t2, by simpa [r1] using hlen2, ?_, ?_, le_trans hsp2 hsp1, by omega,
        by simpa [clearFromProg] using hcomb⟩
      · intro r hr1 hr2
        by_cases heq : r = lo
        · subst heq; rw [hpres2 r (Or.inl (by omega))]; exact getReg_setReg_self (by omega) []
        · exact hclr2 r (by omega) (by omega)
      · intro r hout; rw [hpres2 r (by omega), getReg_setReg_ne (by omega)]

/-- Construct `List.replicate (get lenReg).length false` into `dstReg`, clearing `tmpReg`. -/
def makeZeroWordProg (lenReg dstReg tmpReg : Nat) : SProg :=
  seqList [ .instr (.copy lenReg tmpReg), .instr (.clear dstReg),
    .whileNonEmpty tmpReg (.seq (.instr (.drop tmpReg)) (.instr (.push dstReg false)))
  ]

/-- `ValidDet` for `makeZeroWordProg`. -/
theorem validDet_makeZeroWordProg {R lenReg dstReg tmpReg : Nat}
    (hl : lenReg < R) (hd : dstReg < R) (ht : tmpReg < R) :
    ValidDet R (makeZeroWordProg lenReg dstReg tmpReg) :=
  ⟨⟨⟨hl, ht⟩, Or.inl rfl⟩, ⟨hd, Or.inl rfl⟩, ht, ⟨ht, Or.inl rfl⟩, ⟨hd, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `makeZeroWordProg`. -/
theorem evalSProg_makeZeroWordProg (A : Oracle) (lenReg dstReg tmpReg : Nat) (regs : List Word)
    (hd : dstReg < regs.length) (ht : tmpReg < regs.length) (hdt : dstReg ≠ tmpReg) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' dstReg = List.replicate (getReg regs lenReg).length false ∧
      getReg regs' tmpReg = [] ∧
      (∀ r, r ≠ dstReg → r ≠ tmpReg → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + (getReg regs lenReg).length ∧
      s ≤ regsSpace regs + 2 * (getReg regs lenReg).length ∧
      EvalSProg A (makeZeroWordProg lenReg dstReg tmpReg) regs (.cont regs' t s []) := by
  have hloop : ∀ (w : Word) (r : List Word), r.length = regs.length → getReg r tmpReg = w →
      ∃ r' t s, r'.length = regs.length ∧ getReg r' tmpReg = [] ∧
        getReg r' dstReg = List.replicate w.length false ++ getReg r dstReg ∧
        (∀ idx, idx ≠ dstReg → idx ≠ tmpReg → getReg r' idx = getReg r idx) ∧
        regsSpace r' ≤ regsSpace r + w.length ∧ s ≤ regsSpace r + w.length ∧
        EvalSProg A (.whileNonEmpty tmpReg (.seq (.instr (.drop tmpReg)) (.instr (.push dstReg false))))
          r (.cont r' t s []) := by
    intro w
    induction w with
    | nil =>
        intro r hlen hw
        exact ⟨r, 1, regsSpace r, hlen, hw, by simp, fun _ _ _ => rfl,
          by omega, by omega, EvalSProg.whileNonEmpty_nil hw⟩
    | cons b rest ih =>
        intro r hlen hw; let r1 := setReg r tmpReg rest; let r2 := setReg r1 dstReg (false :: getReg r dstReg)
        have h1 : EvalSProg A (.instr (.drop tmpReg)) r (.cont r1 1 (max (regsSpace r) (regsSpace r1)) []) := by
          simpa [execStraight, hw, r1] using EvalSProg.straight (A := A) (i := .drop tmpReg) rfl r
        have h2 : EvalSProg A (.instr (.push dstReg false)) r1
            (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
          have hg : getReg r1 dstReg = getReg r dstReg := getReg_setReg_ne hdt.symm _
          simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .push dstReg false) rfl r1
        have hsp1 : regsSpace r1 ≤ regsSpace r := regsSpace_setReg_le_of_le r tmpReg rest (by rw [hw]; simp)
        have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by
          have h := regsSpace_push_le r1 dstReg false; rwa [getReg_setReg_ne hdt.symm] at h
        obtain ⟨r', t', s', hlen', ht', hd', hoth', hsp', hs', hev'⟩ :=
          ih r2 (by simp [r2, r1, hlen]) (by rw [getReg_setReg_ne hdt, getReg_setReg_self (by omega)])
        have hall := EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont h2) hev'
        refine ⟨r', _, _, hlen', ht', ?_, ?_, by simp only [List.length_cons]; omega, ?_, hall⟩
        · rw [hd', getReg_setReg_self (by simp [r1, hlen]; omega), List.length_cons,
            List.replicate_succ', List.append_assoc, List.singleton_append]
        · intro idx h1' h2'; rw [hoth' idx h1' h2', getReg_setReg_ne h1'.symm, getReg_setReg_ne h2'.symm]
        · simp only [List.length_cons]; repeat (first | apply max_le | omega)
  let r1 := setReg regs tmpReg (getReg regs lenReg); let r2 := setReg r1 dstReg []
  have hp1 : EvalSProg A (.instr (.copy lenReg tmpReg)) regs
      (.cont r1 ((getReg regs lenReg).length + 1) (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .copy lenReg tmpReg) rfl regs
  have hp2 : EvalSProg A (.instr (.clear dstReg)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear dstReg) rfl r1
  have hsp1 : regsSpace r1 ≤ regsSpace regs + (getReg regs lenReg).length := regsSpace_setReg_le _ _ _
  have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 dstReg [] (by simp)
  obtain ⟨r', tL, sL, hlen', ht', hd', hoth', hsp', hs', hevL⟩ := hloop (getReg regs lenReg) r2 (by simp [r2, r1])
      (by rw [getReg_setReg_ne hdt, getReg_setReg_self ht])
  have hdst2 : getReg r2 dstReg = [] := getReg_setReg_self (by simp [r1]; omega) []
  have hd_eq : getReg r' dstReg = List.replicate (getReg regs lenReg).length false := by
    rw [hd', hdst2, List.append_nil]
  have hoth_all : ∀ r, r ≠ dstReg → r ≠ tmpReg → getReg r' r = getReg regs r := fun r h1 h2 => by
    rw [hoth' r h1 h2, getReg_setReg_ne h1.symm, getReg_setReg_ne h2.symm]
  have hsp_tight : regsSpace r' ≤ regsSpace regs + (getReg regs lenReg).length :=
    regsSpace_le_of_pointwise_one hlen' (by rw [hd_eq, List.length_replicate]; omega) (fun i _ hi => by
      by_cases ht_i : i = tmpReg
      · subst ht_i; rw [ht']; simp
      · rw [hoth_all i hi ht_i])
  refine ⟨r', _, _, hlen', hd_eq, ht', hoth_all, hsp_tight, ?_,
    by simpa [makeZeroWordProg, seqList] using hp1.seq_cont (hp2.seq_cont hevL)⟩
  repeat (first | apply max_le | omega)

/-! ### Padding, Length Comparison, Register Packing, and Program-Counter Dispatch -/

/-- `SProg` inverting `padWordFront`: stores `unpadWordFront (get src)` in `dst` and
`[(unpadWordFront (get src)).isSome]` in `ok`, clearing scratch register `done`. -/
def unpadProg (src dst done ok : Nat) : SProg :=
  seqList [ .instr (.copy src dst), .instr (.clear ok), .instr (.push ok false), .instr (.clear done),
    .instr (.push done true),
    .whileNonEmpty done
      (.ifEmpty dst (.instr (.clear done)) (.ifHead dst
          (seqList [.instr (.drop dst), .instr (.clear ok), .instr (.push ok true), .instr (.clear done)])
          (.instr (.drop dst))))
  ]

/-- `ValidDet` for `unpadProg`. -/
theorem validDet_unpadProg {R src dst done ok : Nat} (hs : src < R) (hd : dst < R) (hdo : done < R) (ho : ok < R) :
    ValidDet R (unpadProg src dst done ok) :=
  ⟨⟨⟨hs, hd⟩, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩, ⟨hdo, Or.inl rfl⟩,
    ⟨hdo, Or.inl rfl⟩, hdo, hd, ⟨hdo, Or.inl rfl⟩, hd,
    ⟨⟨hd, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩, ⟨hdo, Or.inl rfl⟩⟩, ⟨hd, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `unpadProg`. -/
theorem evalSProg_unpadProg (A : Oracle) (src dst done ok : Nat) (regs : List Word)
    (hd : dst < regs.length) (hdo : done < regs.length) (ho : ok < regs.length)
    (hddo : dst ≠ done) (hdo_ok : done ≠ ok) (hd_ok : dst ≠ ok) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' dst = (unpadWordFront (getReg regs src)).getD [] ∧
      getReg regs' ok = [(unpadWordFront (getReg regs src)).isSome] ∧
      getReg regs' done = [] ∧
      (∀ r, r ≠ dst → r ≠ done → r ≠ ok → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + (getReg regs src).length + 2 ∧
      s ≤ regsSpace regs + (getReg regs src).length + 2 ∧
      EvalSProg A (unpadProg src dst done ok) regs (.cont regs' t s []) := by
  let body := SProg.ifEmpty dst (.instr (.clear done))
    (.ifHead dst (seqList [.instr (.drop dst), .instr (.clear ok), .instr (.push ok true), .instr (.clear done)])
      (.instr (.drop dst)))
  have hloop : ∀ (w : Word) (r : List Word),
      r.length = regs.length → getReg r dst = w → getReg r done = [true] → getReg r ok = [false] →
      ∃ r' t s, r'.length = regs.length ∧ getReg r' dst = (unpadWordFront w).getD [] ∧
        getReg r' ok = [(unpadWordFront w).isSome] ∧ getReg r' done = [] ∧
        (∀ idx, idx ≠ dst → idx ≠ done → idx ≠ ok → getReg r' idx = getReg r idx) ∧
        regsSpace r' ≤ regsSpace r ∧ s ≤ regsSpace r ∧
        EvalSProg A (.whileNonEmpty done body) r (.cont r' t s []) := by
    intro w
    induction w with
    | nil =>
        intro r hlen hdst hdone hok; let r1 := setReg r done []
        have hclr : EvalSProg A (.instr (.clear done)) r (.cont r1 1 (max (regsSpace r) (regsSpace r1)) []) := by
          simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear done) rfl r
        have hsp1 : regsSpace r1 ≤ regsSpace r := regsSpace_setReg_le_of_le r done [] (by simp)
        have hbody : EvalSProg A body r
            (.cont r1 (1 + 1) (max (regsSpace r) (max (regsSpace r) (regsSpace r1))) []) :=
          EvalSProg.ifEmpty_nil_cont (pNE := .ifHead dst
            (seqList [.instr (.drop dst), .instr (.clear ok), .instr (.push ok true),
              .instr (.clear done)]) (.instr (.drop dst))) hdst hclr
        have hexit := EvalSProg.whileNonEmpty_nil (A := A) (r := done) (body := body)
          (getReg_setReg_self (regs := r) (by omega) [])
        have hall := EvalSProg.whileNonEmpty_step (by rw [hdone]; simp) hbody hexit
        refine ⟨r1, _, _, by simp [r1, hlen], ?_, ?_, getReg_setReg_self (by omega) [],
          fun idx _ h2 _ => getReg_setReg_ne h2.symm [], hsp1, ?_, hall⟩
        · rw [getReg_setReg_ne hddo.symm, hdst]; rfl
        · rw [getReg_setReg_ne hdo_ok, hok]; rfl
        · repeat apply max_le; all_goals omega
    | cons b rest ih =>
        intro r hlen hdst hdone hok
        cases b with
        | true =>
            let r1 := setReg r dst rest; let r2 := setReg r1 ok []; let r3 := setReg r2 ok [true]
            let r4 := setReg r3 done []
            have h1 : EvalSProg A (.instr (.drop dst)) r (.cont r1 1 (max (regsSpace r) (regsSpace r1)) []) := by
              simpa [execStraight, hdst, r1] using EvalSProg.straight (A := A) (i := .drop dst) rfl r
            have h2 : EvalSProg A (.instr (.clear ok)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
              simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear ok) rfl r1
            have h3 : EvalSProg A (.instr (.push ok true)) r2
                (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
              have hg : getReg r2 ok = [] := getReg_setReg_self (by simp [r1, hlen]; omega) []
              simpa [execStraight, hg, r3] using EvalSProg.straight (A := A) (i := .push ok true) rfl r2
            have h4 : EvalSProg A (.instr (.clear done)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
              simpa [execStraight, r4] using EvalSProg.straight (A := A) (i := .clear done) rfl r3
            have hsp1 : regsSpace r1 ≤ regsSpace r := regsSpace_setReg_le_of_le r dst rest (by rw [hdst]; simp)
            have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 ok [] (by simp)
            have hsp3 : regsSpace r3 ≤ regsSpace r1 := by
              have h := regsSpace_setReg_le_of_le r1 ok [true]
                (by rw [getReg_setReg_ne hd_ok, hok]; simp)
              simpa [r3, r2, setReg_setReg_self] using h
            have hsp4 : regsSpace r4 ≤ regsSpace r3 := regsSpace_setReg_le_of_le r3 done [] (by simp)
            have hbody : EvalSProg A body r _ :=
              EvalSProg.ifEmpty_cons_cont (pE := .instr (.clear done)) (by rw [hdst]; simp)
                (EvalSProg.ifHead_true_cont (pF := .instr (.drop dst)) hdst
                  (h1.seq_cont (h2.seq_cont (h3.seq_cont h4))))
            have hdone4 : getReg r4 done = [] := getReg_setReg_self (by simp [r3, r2, r1, hlen]; omega) []
            have hexit := EvalSProg.whileNonEmpty_nil (A := A) (r := done) (body := body) hdone4
            have hall := EvalSProg.whileNonEmpty_step (by rw [hdone]; simp) hbody hexit
            refine ⟨r4, _, _, by simp [r4, r3, r2, r1, hlen], ?_, ?_, hdone4, ?_, by omega, ?_, hall⟩
            · rw [getReg_setReg_ne hddo.symm, getReg_setReg_ne hd_ok.symm, getReg_setReg_ne hd_ok.symm,
                getReg_setReg_self (by omega)]; rfl
            · rw [getReg_setReg_ne hdo_ok, getReg_setReg_self (by simp [r2, r1, hlen]; omega)]; rfl
            · intro idx h1' h2' h3'
              rw [getReg_setReg_ne h2'.symm, getReg_setReg_ne h3'.symm,
                getReg_setReg_ne h3'.symm, getReg_setReg_ne h1'.symm]
            · repeat apply max_le; all_goals omega
        | false =>
            let r1 := setReg r dst rest
            have h1 : EvalSProg A (.instr (.drop dst)) r (.cont r1 1 (max (regsSpace r) (regsSpace r1)) []) := by
              simpa [execStraight, hdst, r1] using EvalSProg.straight (A := A) (i := .drop dst) rfl r
            have hsp1 : regsSpace r1 ≤ regsSpace r := regsSpace_setReg_le_of_le r dst rest (by rw [hdst]; simp)
            have hbody := EvalSProg.ifEmpty_cons_cont (pE := .instr (.clear done)) (by rw [hdst]; simp)
              (EvalSProg.ifHead_false_cont
                (pT := seqList [.instr (.drop dst), .instr (.clear ok), .instr (.push ok true), .instr (.clear done)])
                (fun _ h => by rw [hdst] at h; cases h) h1)
            obtain ⟨r', t', s', hlen', hdst', hok', hdone', hoth', hsp', hs', hev'⟩ :=
              ih r1 (by simp [r1, hlen]) (getReg_setReg_self (by omega) rest)
                (by rw [getReg_setReg_ne hddo, hdone]) (by rw [getReg_setReg_ne hd_ok, hok])
            have hall := EvalSProg.whileNonEmpty_step (by rw [hdone]; simp) hbody hev'
            refine ⟨r', _, _, hlen', hdst', hok', hdone', ?_, by omega, ?_, hall⟩
            · intro idx h1' h2' h3'; rw [hoth' idx h1' h2' h3', getReg_setReg_ne h1'.symm]
            · repeat apply max_le; all_goals omega
  let r1 := setReg regs dst (getReg regs src); let r2 := setReg r1 ok []; let r3 := setReg r2 ok [false]
  let r4 := setReg r3 done []; let r5 := setReg r4 done [true]
  have hp1 : EvalSProg A (.instr (.copy src dst)) regs
      (.cont r1 ((getReg regs src).length + 1) (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .copy src dst) rfl regs
  have hp2 : EvalSProg A (.instr (.clear ok)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear ok) rfl r1
  have hp3 : EvalSProg A (.instr (.push ok false)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
    have hg : getReg r2 ok = [] := getReg_setReg_self (by simp [r1]; omega) []
    simpa [execStraight, hg, r3] using EvalSProg.straight (A := A) (i := .push ok false) rfl r2
  have hp4 : EvalSProg A (.instr (.clear done)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, r4] using EvalSProg.straight (A := A) (i := .clear done) rfl r3
  have hp5 : EvalSProg A (.instr (.push done true)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
    have hg : getReg r4 done = [] := getReg_setReg_self (by simp [r3, r2, r1]; omega) []
    simpa [execStraight, hg, r5] using EvalSProg.straight (A := A) (i := .push done true) rfl r4
  have hsp1 : regsSpace r1 ≤ regsSpace regs + (getReg regs src).length := regsSpace_setReg_le _ _ _
  have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 ok [] (by simp)
  have hsp3 : regsSpace r3 ≤ regsSpace r2 + 1 := by simpa [r3] using regsSpace_setReg_le r2 ok [false]
  have hsp4 : regsSpace r4 ≤ regsSpace r3 := regsSpace_setReg_le_of_le r3 done [] (by simp)
  have hsp5 : regsSpace r5 ≤ regsSpace r4 + 1 := by simpa [r5] using regsSpace_setReg_le r4 done [true]
  obtain ⟨r', tL, sL, hlen', hdst', hok', hdone', hoth', hsp', hs', hevL⟩ :=
    hloop (getReg regs src) r5 (by simp [r5, r4, r3, r2, r1])
      (by rw [getReg_setReg_ne hddo.symm, getReg_setReg_ne hddo.symm, getReg_setReg_ne hd_ok.symm,
        getReg_setReg_ne hd_ok.symm, getReg_setReg_self hd])
      (getReg_setReg_self (by simp [r4, r3, r2, r1]; omega) [true])
      (by rw [getReg_setReg_ne hdo_ok, getReg_setReg_ne hdo_ok, getReg_setReg_self (by simp [r2, r1]; omega)])
  have hall := hp1.seq_cont (hp2.seq_cont (hp3.seq_cont (hp4.seq_cont (hp5.seq_cont hevL))))
  refine ⟨r', _, _, hlen', hdst', hok', hdone', ?_, by omega, ?_, by simpa [unpadProg, seqList, body] using hall⟩
  · intro r h1 h2 h3
    rw [hoth' r h1 h2 h3, getReg_setReg_ne h2.symm, getReg_setReg_ne h2.symm,
      getReg_setReg_ne h3.symm, getReg_setReg_ne h3.symm, getReg_setReg_ne h1.symm]
  · repeat apply max_le; all_goals omega

/-- Inner subtraction loop: drops `|get tmpA|` bits from `tmpB`, setting `okReg := [false]` if
`tmpB` underflows, leaving `tmpA = []` and `|tmpB'| = |tmpB| - |tmpA|`. -/
def subLenLoopProg (tmpA tmpB okReg : Nat) : SProg := .whileNonEmpty tmpA
    (.seq (.instr (.drop tmpA)) (.ifEmpty tmpB (.seq (.instr (.clear okReg)) (.instr (.push okReg false)))
        (.instr (.drop tmpB))))

/-- `ValidDet` for `subLenLoopProg`. -/
theorem validDet_subLenLoopProg {R tmpA tmpB okReg : Nat} (hta : tmpA < R) (htb : tmpB < R) (ho : okReg < R) :
    ValidDet R (subLenLoopProg tmpA tmpB okReg) :=
  ⟨hta, ⟨hta, Or.inl rfl⟩, htb, ⟨⟨ho, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩⟩, ⟨htb, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `subLenLoopProg`. -/
theorem evalSProg_subLenLoopProg (A : Oracle) (tmpA tmpB okReg : Nat) (regs : List Word)
    (hta : tmpA < regs.length) (htb : tmpB < regs.length) (ho : okReg < regs.length)
    (hab : tmpA ≠ tmpB) (hao : tmpA ≠ okReg) (hbo : tmpB ≠ okReg)
    (b0 : Bool) (hok0 : getReg regs okReg = [b0]) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' tmpA = [] ∧
      (getReg regs' tmpB).length = (getReg regs tmpB).length - (getReg regs tmpA).length ∧
      getReg regs' okReg = [b0 && decide ((getReg regs tmpA).length ≤ (getReg regs tmpB).length)] ∧
      (∀ r, r ≠ tmpA → r ≠ tmpB → r ≠ okReg → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs ∧ s ≤ regsSpace regs ∧
      EvalSProg A (subLenLoopProg tmpA tmpB okReg) regs (.cont regs' t s []) := by
  generalize hw : getReg regs tmpA = wa
  induction wa generalizing regs b0 with
  | nil =>
      refine ⟨regs, 1, regsSpace regs, rfl, hw, by simp, by simp [hok0], fun _ _ _ _ => rfl,
        le_rfl, le_rfl, EvalSProg.whileNonEmpty_nil hw⟩
  | cons a rest ih =>
      let r1 := setReg regs tmpA rest
      have h1 : EvalSProg A (.instr (.drop tmpA)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, hw, r1] using EvalSProg.straight (A := A) (i := .drop tmpA) rfl regs
      have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs tmpA rest (by rw [hw]; simp)
      cases hwb : getReg regs tmpB with
      | nil =>
          let r2 := setReg r1 okReg []; let r3 := setReg r2 okReg [false]
          have h2 : EvalSProg A (.instr (.clear okReg)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear okReg) rfl r1
          have h3 : EvalSProg A (.instr (.push okReg false)) r2
              (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
            have hg : getReg r2 okReg = [] := getReg_setReg_self (by simp [r1]; omega) []
            simpa [execStraight, hg, r3] using EvalSProg.straight (A := A) (i := .push okReg false) rfl r2
          have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 okReg [] (by simp)
          have hsp3 : regsSpace r3 ≤ regsSpace r1 := by
            have h := regsSpace_setReg_le_of_le r1 okReg [false]
              (by rw [getReg_setReg_ne hao, hok0]; simp)
            simpa [r3, r2, setReg_setReg_self] using h
          have hif := EvalSProg.ifEmpty_nil_cont (pNE := .instr (.drop tmpB))
            (by rw [getReg_setReg_ne hab, hwb]) (h2.seq_cont h3)
          obtain ⟨r', t', s', hlen', ha', hb', ho', hoth', hsp', hs', hev'⟩ :=
            ih r3 (by simp [r3, r2, r1]; omega) (by simp [r3, r2, r1]; omega)
              (by simp [r3, r2, r1]; omega) false
              (getReg_setReg_self (by simp [r2, r1]; omega) [false])
              (by rw [getReg_setReg_ne hao.symm, getReg_setReg_ne hao.symm, getReg_setReg_self hta])
          have htb3 : getReg r3 tmpB = [] := by
            rw [getReg_setReg_ne hbo.symm, getReg_setReg_ne hbo.symm, getReg_setReg_ne hab, hwb]
          refine ⟨r', _, _, by simpa [r3, r2, r1] using hlen', ha',
            by rw [hb', htb3]; simp, by rw [ho']; simp, ?_, by omega, ?_,
            EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont hif) hev'⟩
          · intro r h1' h2' h3'
            rw [hoth' r h1' h2' h3', getReg_setReg_ne h3'.symm, getReg_setReg_ne h3'.symm, getReg_setReg_ne h1'.symm]
          · repeat apply max_le; all_goals omega
      | cons b brest =>
          let r2 := setReg r1 tmpB brest
          have h2 : EvalSProg A (.instr (.drop tmpB)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            have hg : getReg r1 tmpB = b :: brest := by rw [getReg_setReg_ne hab, hwb]
            simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .drop tmpB) rfl r1
          have hsp2 : regsSpace r2 ≤ regsSpace r1 :=
            regsSpace_setReg_le_of_le r1 tmpB brest (by rw [getReg_setReg_ne hab, hwb]; simp)
          have hif := EvalSProg.ifEmpty_cons_cont
            (pE := .seq (.instr (.clear okReg)) (.instr (.push okReg false)))
            (by rw [getReg_setReg_ne hab, hwb]; simp) h2
          obtain ⟨r', t', s', hlen', ha', hb', ho', hoth', hsp', hs', hev'⟩ :=
            ih r2 (by simp [r2, r1]; omega) (by simp [r2, r1]; omega)
              (by simp [r2, r1]; omega) b0
              (by rw [getReg_setReg_ne hbo, getReg_setReg_ne hao, hok0])
              (by rw [getReg_setReg_ne hab.symm, getReg_setReg_self hta])
          have htb2 : getReg r2 tmpB = brest := getReg_setReg_self (by simp [r1]; omega) brest
          refine ⟨r', _, _, by simpa [r2, r1] using hlen', ha',
            by rw [hb', htb2]; simp, by rw [ho', htb2]; simp, ?_, by omega, ?_,
            EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont hif) hev'⟩
          · intro r h1' h2' h3'; rw [hoth' r h1' h2' h3', getReg_setReg_ne h2'.symm, getReg_setReg_ne h1'.symm]
          · repeat apply max_le; all_goals omega

/-- Loop subtracting lengths of registers `regBase .. regBase + k - 1` from `tmpCnt`, setting
`okReg := [false]` if `tmpCnt` ever underflows. -/
def checkSpaceLeLoop (regBase : Nat) : Nat → Nat → Nat → Nat → SProg
  | 0, _, _, _ => .skip
  | k + 1, tmpCnt, tmpReg, okReg =>
      seqList [ .instr (.copy regBase tmpReg), subLenLoopProg tmpReg tmpCnt okReg,
        checkSpaceLeLoop (regBase + 1) k tmpCnt tmpReg okReg
      ]

/-- `ValidDet` for `checkSpaceLeLoop`. -/
theorem validDet_checkSpaceLeLoop {R regBase k tmpCnt tmpReg okReg : Nat}
    (hrb : regBase + k ≤ R) (hc : tmpCnt < R) (ht : tmpReg < R) (ho : okReg < R) :
    ValidDet R (checkSpaceLeLoop regBase k tmpCnt tmpReg okReg) := by
  induction k generalizing regBase with
  | zero => trivial
  | succ k ih => exact ⟨⟨⟨by omega, ht⟩, Or.inl rfl⟩, validDet_subLenLoopProg ht hc ho, ih (by omega)⟩

/-- Exact `EvalSProg` specification of `checkSpaceLeLoop`. -/
theorem evalSProg_checkSpaceLeLoop (A : Oracle) (regBase k tmpCnt tmpReg okReg : Nat) (regs : List Word)
    (hrb : regBase + k ≤ regs.length)
    (hc : tmpCnt < regs.length) (ht : tmpReg < regs.length) (ho : okReg < regs.length)
    (hct : tmpCnt ≠ tmpReg) (hco : tmpCnt ≠ okReg) (hto : tmpReg ≠ okReg)
    (hdisj : tmpCnt < regBase ∧ tmpReg < regBase ∧ okReg < regBase)
    (ht0 : getReg regs tmpReg = []) (b0 : Bool) (hok0 : getReg regs okReg = [b0]) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' tmpReg = [] ∧
      (getReg regs' tmpCnt).length = (getReg regs tmpCnt).length -
        ((List.range k).map (fun j => (getReg regs (regBase + j)).length)).sum ∧
      getReg regs' okReg = [b0 && decide (((List.range k).map (fun j => (getReg regs (regBase + j)).length)).sum ≤
          (getReg regs tmpCnt).length)] ∧
      (∀ r, r ≠ tmpCnt → r ≠ tmpReg → r ≠ okReg → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs ∧
      s ≤ 2 * regsSpace regs ∧
      EvalSProg A (checkSpaceLeLoop regBase k tmpCnt tmpReg okReg) regs (.cont regs' t s []) := by
  induction k generalizing regBase regs b0 with
  | zero =>
      exact ⟨regs, 0, regsSpace regs, rfl, ht0, by simp, by simp [hok0], fun _ _ _ _ => rfl,
        le_rfl, by omega, EvalSProg.skip A regs⟩
  | succ k ih =>
      let r1 := setReg regs tmpReg (getReg regs regBase)
      have h1 : EvalSProg A (.instr (.copy regBase tmpReg)) regs
          (.cont r1 ((getReg regs regBase).length + 1) (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .copy regBase tmpReg) rfl regs
      have hsp1 : regsSpace r1 ≤ regsSpace regs + (getReg regs regBase).length := regsSpace_setReg_le regs tmpReg _
      have hrb_le : (getReg regs regBase).length ≤ regsSpace regs := getReg_length_le_regsSpace regs regBase
      obtain ⟨r2, t2, s2, hlen2, ht2, hc2, ho2, hoth2, hsp2, hs2, hev2⟩ :=
        evalSProg_subLenLoopProg A tmpReg tmpCnt okReg r1
          (by simp [r1, ht]) (by simp [r1, hc]) (by simp [r1, ho])
          hct.symm hto hco b0 (by rw [getReg_setReg_ne hto, hok0])
      have htr1 : getReg r1 tmpReg = getReg regs regBase := getReg_setReg_self ht _
      have htc1 : getReg r1 tmpCnt = getReg regs tmpCnt := getReg_setReg_ne hct.symm _; rw [htr1, htc1] at hc2 ho2
      have hsp2_tight : regsSpace r2 ≤ regsSpace regs :=
        regsSpace_le_of_pointwise (by simpa [r1] using hlen2) (fun i _ => by
          by_cases h1' : i = tmpReg
          · subst h1'; rw [ht2]; simp
          · by_cases h2' : i = tmpCnt
            · subst h2'; rw [hc2]; omega
            · by_cases h3' : i = okReg
              · subst h3'; rw [ho2, hok0]; simp
              · rw [hoth2 i h1' h2' h3', getReg_setReg_ne (Ne.symm h1')])
      set b1 := b0 && decide ((getReg regs regBase).length ≤ (getReg regs tmpCnt).length)
      obtain ⟨r3, t3, s3, hlen3, ht3, hc3, ho3, hoth3, hsp3, hs3, hev3⟩ :=
        ih (regBase + 1) r2 (by rw [hlen2]; simp [r1]; omega) (by rw [hlen2]; simp [r1]; omega)
          (by rw [hlen2]; simp [r1]; omega) (by rw [hlen2]; simp [r1]; omega)
          ⟨by omega, by omega, by omega⟩ ht2 b1 ho2
      have hrange : ((List.range (k + 1)).map (fun j => (getReg regs (regBase + j)).length)).sum =
          (getReg regs regBase).length +
          ((List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
        have htl : (List.range k).map ((fun j => (getReg regs (regBase + j)).length) ∘ Nat.succ) =
            (List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length) := by
          apply List.map_congr_left; intro j _; dsimp only [Function.comp_apply]
          rw [hoth2 _ (by omega) (by omega) (by omega), getReg_setReg_ne (by omega)]; congr 2; omega
        rw [htl, Nat.add_zero]
      refine ⟨r3, _, _, by simpa [r1] using hlen3.trans hlen2, ht3, by rw [hc3, hc2, hrange]; omega,
        ?_, ?_, le_trans hsp3 hsp2_tight, ?_,
        by simpa [checkSpaceLeLoop, seqList] using h1.seq_cont (hev2.seq_cont hev3)⟩
      · rw [ho3, hc2, hrange]; dsimp only [b1]; congr 1
        cases b0 with
        | false => simp
        | true =>
            simp only [Bool.true_and]
            by_cases hA : (getReg regs regBase).length ≤ (getReg regs tmpCnt).length
            · by_cases hB : ((List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length)).sum ≤
                  (getReg regs tmpCnt).length - (getReg regs regBase).length
              · have hAB : (getReg regs regBase).length +
                    ((List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length)).sum ≤
                    (getReg regs tmpCnt).length := by omega
                simp [hA, hB, hAB]
              · have hAB : ¬ ((getReg regs regBase).length +
                    ((List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length)).sum ≤
                    (getReg regs tmpCnt).length) := by omega
                simp [hA, hB, hAB]
            · have hAB : ¬ ((getReg regs regBase).length +
                  ((List.range k).map (fun j => (getReg r2 (regBase + 1 + j)).length)).sum ≤
                  (getReg regs tmpCnt).length) := by omega
              simp [hA, hAB]
      · intro r h1' h2' h3'; rw [hoth3 r h1' h2' h3', hoth2 r h2' h1' h3', getReg_setReg_ne h2'.symm]
      · repeat apply max_le; all_goals omega

/-- Unpack `encodeRegs [w_0, ..., w_{k-1}]` from `srcReg` into `regBase .. regBase + k - 1`,
setting `okReg := [true]` on exact match and `[false]` otherwise. -/
def unpackRegsProg (regBase : Nat) : Nat → Nat → Nat → SProg
  | 0, srcReg, okReg =>
      .ifEmpty srcReg
        (.seq (.instr (.clear okReg)) (.instr (.push okReg true)))
        (.seq (.instr (.clear okReg)) (.instr (.push okReg false)))
  | k + 1, srcReg, okReg =>
      .seq (.instr (.unpair srcReg regBase srcReg okReg))
        (.ifHead okReg (unpackRegsProg (regBase + 1) k srcReg okReg) .skip)

/-- `ValidDet` for `unpackRegsProg`. -/
theorem validDet_unpackRegsProg {R regBase k srcReg okReg : Nat}
    (hrb : regBase + k ≤ R) (hs : srcReg < R) (ho : okReg < R) :
    ValidDet R (unpackRegsProg regBase k srcReg okReg) := by
  induction k generalizing regBase with
  | zero => exact ⟨hs, ⟨⟨ho, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩⟩, ⟨⟨ho, Or.inl rfl⟩, ⟨ho, Or.inl rfl⟩⟩⟩
  | succ k ih => exact ⟨⟨⟨hs, by omega, hs, ho⟩, Or.inl rfl⟩, ho, ih (by omega), trivial⟩

/-- Exact `EvalSProg` specification of `unpackRegsProg`. -/
theorem evalSProg_unpackRegsProg (A : Oracle) (regBase k srcReg okReg : Nat) (regs : List Word)
    (hrb : regBase + k ≤ regs.length) (hs : srcReg < regs.length) (ho : okReg < regs.length)
    (hso : srcReg ≠ okReg) (hdisj : srcReg < regBase ∧ okReg < regBase) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' okReg = [(decodeRegs k (getReg regs srcReg)).isSome] ∧
      (∀ ws, decodeRegs k (getReg regs srcReg) = some ws → getReg regs' srcReg = [] ∧
        ∀ j, j < k → getReg regs' (regBase + j) = ws.getD j []) ∧
      (∀ r, r ≠ srcReg → r ≠ okReg → (r < regBase ∨ regBase + k ≤ r) → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + (getReg regs srcReg).length + 1 ∧
      s ≤ regsSpace regs + (getReg regs srcReg).length + 2 ∧
      EvalSProg A (unpackRegsProg regBase k srcReg okReg) regs (.cont regs' t s []) := by
  induction k generalizing regBase regs with
  | zero =>
      cases hw : getReg regs srcReg with
      | nil =>
          let r1 := setReg regs okReg []; let r2 := setReg r1 okReg [true]
          have h1 : EvalSProg A (.instr (.clear okReg)) regs
              (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
            simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear okReg) rfl regs
          have h2 : EvalSProg A (.instr (.push okReg true)) r1
              (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            have hg : getReg r1 okReg = [] := getReg_setReg_self ho []
            simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .push okReg true) rfl r1
          have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs okReg [] (by simp)
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by simpa [r2] using regsSpace_setReg_le r1 okReg [true]
          have hif := EvalSProg.ifEmpty_nil_cont
            (pNE := .seq (.instr (.clear okReg)) (.instr (.push okReg false))) hw (h1.seq_cont h2)
          refine ⟨r2, _, _, by simp [r2, r1], getReg_setReg_self (by simp [r1]; omega) [true],
            ?_, fun r _ h2' _ => by rw [getReg_setReg_ne h2'.symm, getReg_setReg_ne h2'.symm],
            by omega, ?_, by simpa [unpackRegsProg] using hif⟩
          · intro ws _; exact ⟨by rw [getReg_setReg_ne hso.symm, getReg_setReg_ne hso.symm, hw], fun _ hj => by omega⟩
          · repeat apply max_le; all_goals omega
      | cons b rest =>
          let r1 := setReg regs okReg []; let r2 := setReg r1 okReg [false]
          have h1 : EvalSProg A (.instr (.clear okReg)) regs
              (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
            simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear okReg) rfl regs
          have h2 : EvalSProg A (.instr (.push okReg false)) r1
              (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
            have hg : getReg r1 okReg = [] := getReg_setReg_self ho []
            simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .push okReg false) rfl r1
          have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs okReg [] (by simp)
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by simpa [r2] using regsSpace_setReg_le r1 okReg [false]
          have hif := EvalSProg.ifEmpty_cons_cont
            (pE := .seq (.instr (.clear okReg)) (.instr (.push okReg true))) (by rw [hw]; simp) (h1.seq_cont h2)
          refine ⟨r2, _, _, by simp [r2, r1], getReg_setReg_self (by simp [r1]; omega) [false],
            fun _ hws => by simp [decodeRegs] at hws,
            fun r _ h2' _ => by rw [getReg_setReg_ne h2'.symm, getReg_setReg_ne h2'.symm],
            by omega, ?_, by simpa [unpackRegsProg] using hif⟩
          · repeat apply max_le; all_goals omega
  | succ k ih =>
      have h1 := EvalSProg.straight (A := A) (i := .unpair srcReg regBase srcReg okReg) rfl regs
      cases hu : unpairWord (getReg regs srcReg) with
      | none =>
          let r1 := setReg regs okReg [false]
          have heq1 : (execStraight (.unpair srcReg regBase srcReg okReg) regs).1 = r1 := by
            simp [execStraight, hu, r1]
          rw [heq1] at h1
          have hsp1 : regsSpace r1 ≤ regsSpace regs + 1 := by simpa [r1] using regsSpace_setReg_le regs okReg [false]
          have hif := EvalSProg.ifHead_false_cont
            (pT := unpackRegsProg (regBase + 1) k srcReg okReg)
            (fun _ h => by rw [getReg_setReg_self ho] at h; cases h) (EvalSProg.skip A r1)
          refine ⟨r1, _, _, by simp [r1], by rw [decodeRegs, hu]; exact getReg_setReg_self ho [false],
            fun _ hws => by simp [decodeRegs, hu] at hws,
            fun r _ h2' _ => getReg_setReg_ne h2'.symm [false], by omega, ?_,
            by simpa [unpackRegsProg] using h1.seq_cont hif⟩
          · repeat apply max_le; all_goals omega
      | some ab =>
          rcases ab with ⟨a, rest⟩
          have hlen_ab : 2 * a.length + rest.length + 1 = (getReg regs srcReg).length := unpairWord_length_sum hu
          let r1 := setReg (setReg (setReg regs regBase a) srcReg rest) okReg [true]
          have heq1 : (execStraight (.unpair srcReg regBase srcReg okReg) regs).1 = r1 := by
            simp [execStraight, hu, r1]
          rw [heq1] at h1
          have hsp1 : regsSpace r1 ≤ regsSpace regs + a.length + 1 := by
            have hmid := regsSpace_setReg_le regs regBase a
            have hle1 : regsSpace (setReg (setReg regs regBase a) srcReg rest) ≤
                regsSpace (setReg regs regBase a) := by
              apply regsSpace_setReg_le_of_le; rw [getReg_setReg_ne (by omega)]; omega
            have h3 := regsSpace_setReg_le (setReg (setReg regs regBase a) srcReg rest) okReg [true]
            dsimp [r1]; simp at h3; omega
          obtain ⟨r2, t2, s2, hlen2, ho2, hws2, hoth2, hsp2, hs2, hev2⟩ :=
            ih (regBase + 1) r1 (by simp [r1]; omega) (by simp [r1]; omega)
              (by simp [r1]; omega) ⟨by omega, by omega⟩
          have hsrc1 : getReg r1 srcReg = rest := by
            rw [getReg_setReg_ne hso.symm, getReg_setReg_self (by simp; omega)]
          have hif := EvalSProg.ifHead_true_cont (pF := .skip)
            (getReg_setReg_self (by simp; omega) [true]) hev2
          rw [hsrc1] at ho2 hws2 hsp2 hs2
          refine ⟨r2, _, _, by simpa [r1] using hlen2, ?_, ?_, ?_, by omega, ?_,
            by simpa [unpackRegsProg] using h1.seq_cont hif⟩
          · simp only [decodeRegs, hu]; cases hd : decodeRegs k rest <;> simpa [hd] using ho2
          · intro ws hws; simp only [decodeRegs, hu] at hws
            cases hd : decodeRegs k rest with
            | none => simp [hd] at hws
            | some ws' =>
                simp only [hd, Option.some.injEq] at hws; subst hws; obtain ⟨hsrc2, hget2⟩ := hws2 ws' hd
                refine ⟨hsrc2, fun j hj => ?_⟩
                cases j with
                | zero =>
                    rw [Nat.add_zero, hoth2 regBase (by omega) (by omega) (Or.inl (by omega)),
                      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                      getReg_setReg_self (by omega)]; rfl
                | succ j =>
                    have := hget2 j (by omega); rwa [show regBase + 1 + j = regBase + (j + 1) by omega] at this
          · intro r h1' h2' h3'
            rw [hoth2 r h1' h2' (by omega), getReg_setReg_ne h2'.symm,
              getReg_setReg_ne h1'.symm, getReg_setReg_ne (by omega)]
          · dsimp only [r1] at hsp1 hsp2 hs2 ⊢; repeat (first | apply max_le | omega)

/-- Pack registers `regBase .. regBase + k - 1` into `dstReg` as `encodeRegs [w_0, ..., w_{k-1}]`. -/
def packRegsLoop (regBase : Nat) : Nat → Nat → SProg
  | 0, dstReg => .instr (.clear dstReg)
  | k + 1, dstReg => .seq (packRegsLoop (regBase + 1) k dstReg) (.instr (.pair regBase dstReg dstReg))

/-- `ValidDet` for `packRegsLoop`. -/
theorem validDet_packRegsLoop {R regBase k dstReg : Nat}
    (hrb : regBase + k ≤ R) (hd : dstReg < R) : ValidDet R (packRegsLoop regBase k dstReg) := by
  induction k generalizing regBase with
  | zero => exact ⟨hd, Or.inl rfl⟩
  | succ k ih => exact ⟨ih (by omega), ⟨by omega, hd, hd⟩, Or.inl rfl⟩

/-- Exact `EvalSProg` specification of `packRegsLoop`. -/
theorem evalSProg_packRegsLoop (A : Oracle) (regBase k dstReg : Nat) (regs : List Word)
    (hrb : regBase + k ≤ regs.length) (hd : dstReg < regs.length) (hdisj : dstReg < regBase) :
    ∃ t s, s ≤ 3 * regsSpace regs + k ∧ EvalSProg A (packRegsLoop regBase k dstReg) regs
        (.cont (setReg regs dstReg (encodeRegs ((List.range k).map (fun j => getReg regs (regBase + j)))))
          t s []) := by
  have hsub_le : ∀ (lo m : Nat), lo + m ≤ regs.length →
      regsSpace ((List.range m).map (fun j => getReg regs (lo + j))) ≤ regsSpace regs := by
    intro lo m hlm; rw [regsSpace_eq_foldl regs]
    have h1 : regsSpace ((List.range m).map (fun j => getReg regs (lo + j))) ≤
        (List.range (lo + m)).foldl (fun acc i => acc + (getReg regs i).length) 0 := by
      induction m with
      | zero => simp [regsSpace]
      | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, regsSpace,
            List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
            show lo + (m + 1) = (lo + m) + 1 by omega, List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]; have hprev := ihm (by omega); dsimp [regsSpace] at hprev; omega
    have hsplit : regs.length = (lo + m) + (regs.length - (lo + m)) := by omega
    rw [hsplit, foldl_range_add]; omega
  induction k generalizing regBase with
  | zero =>
      have h1 := EvalSProg.straight (A := A) (i := .clear dstReg) rfl regs
      have hsp := regsSpace_setReg_le_of_le regs dstReg [] (by simp)
      exact ⟨1, max (regsSpace regs) (regsSpace (setReg regs dstReg [])), by omega,
        by simpa [packRegsLoop, execStraight, encodeRegs] using h1⟩
  | succ k ih =>
      obtain ⟨t1, s1, hs1, hev1⟩ := ih (regBase + 1) (by omega) (by omega)
      set wsTail := (List.range k).map (fun j => getReg regs (regBase + 1 + j))
      let r1 := setReg regs dstReg (encodeRegs wsTail)
      have h2 := EvalSProg.straight (A := A) (i := .pair regBase dstReg dstReg) rfl r1
      have hrb1 : getReg r1 regBase = getReg regs regBase := getReg_setReg_ne (by omega) _
      have hdst1 : getReg r1 dstReg = encodeRegs wsTail := getReg_setReg_self hd _
      have heq_list : (List.range (k + 1)).map (fun j => getReg regs (regBase + j)) =
          getReg regs regBase :: wsTail := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        exact List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun j _ => by
          dsimp only [Function.comp_apply]; congr 1; omega⟩
      have hr2_eq : setReg r1 dstReg (pairWord (getReg r1 regBase) (getReg r1 dstReg)) =
          setReg regs dstReg (encodeRegs ((List.range (k + 1)).map (fun j => getReg regs (regBase + j)))) := by
        rw [hrb1, hdst1, heq_list]; simp [r1, setReg_setReg_self, encodeRegs]
      have hsp_end : regsSpace (setReg r1 dstReg (pairWord (getReg r1 regBase) (getReg r1 dstReg))) ≤
          3 * regsSpace regs + (k + 1) := by
        rw [hr2_eq]
        have h1' := regsSpace_setReg_le regs dstReg
          (encodeRegs ((List.range (k + 1)).map (fun j => getReg regs (regBase + j))))
        rw [encodeRegs_length, List.length_map, List.length_range] at h1'; have := hsub_le regBase (k + 1) hrb; omega
      have hsp_r1 : regsSpace r1 ≤ 3 * regsSpace regs + k := by
        have h1' := regsSpace_setReg_le regs dstReg (encodeRegs wsTail); rw [encodeRegs_length] at h1'
        have htl : wsTail.length = k := by simp [wsTail]
        have hsub' : regsSpace wsTail ≤ regsSpace regs := hsub_le (regBase + 1) k (by omega); dsimp [r1]; omega
      have hall := hev1.seq_cont h2; dsimp only [execStraight] at hall; rw [hr2_eq] at hall
      refine ⟨_, _, ?_, by simpa [packRegsLoop] using hall⟩
      have hsp_r2 : regsSpace (setReg regs dstReg
          (encodeRegs ((List.range (k + 1)).map (fun j => getReg regs (regBase + j))))) ≤
          3 * regsSpace regs + (k + 1) := by rwa [← hr2_eq]
      repeat (first | apply max_le | omega)

/-- Static unary PC dispatcher: checks `pcReg = List.replicate pc true` with `pc < rem` and runs
`onPC (cur + pc)`, otherwise runs `onBad`. -/
def dispatchPCGo (pcReg : Nat) (onPC : Nat → SProg) (onBad : SProg) (cur : Nat) : Nat → SProg
  | 0 => onBad
  | rem + 1 =>
      .ifEmpty pcReg (onPC cur)
        (.ifHead pcReg (.seq (.instr (.drop pcReg)) (dispatchPCGo pcReg onPC onBad (cur + 1) rem)) onBad)

/-- `ValidDet` for `dispatchPCGo`. -/
theorem validDet_dispatchPCGo {R pcReg : Nat} {onPC : Nat → SProg} {onBad : SProg}
    (hpc : pcReg < R) (hBad : ValidDet R onBad) (cur rem : Nat)
    (hPC : ∀ k, cur ≤ k → k < cur + rem → ValidDet R (onPC k)) :
    ValidDet R (dispatchPCGo pcReg onPC onBad cur rem) := by
  induction rem generalizing cur with
  | zero => exact hBad
  | succ rem ih =>
      exact ⟨hpc, hPC cur le_rfl (by omega), hpc,
        ⟨⟨hpc, Or.inl rfl⟩, ih (cur + 1) (fun k h1 h2 => hPC k (by omega) (by omega))⟩, hBad⟩

/-- Exact `EvalSProg` specification of `dispatchPCGo` on a valid unary `pc < rem`. -/
theorem evalSProg_dispatchPCGo_valid {A : Oracle} {pcReg : Nat} {onPC : Nat → SProg} {onBad : SProg}
    {cur rem pc : Nat} {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hpc : pcReg < regs.length) (hlt : pc < rem)
    (hw : getReg regs pcReg = List.replicate pc true)
    (hOn : EvalSProg A (onPC (cur + pc)) (setReg regs pcReg []) (.cont regs' t s tr)) :
    ∃ t' s', s' ≤ max (max (regsSpace regs) s) (regsSpace regs') ∧
      EvalSProg A (dispatchPCGo pcReg onPC onBad cur rem) regs (.cont regs' t' s' tr) := by
  induction pc generalizing cur rem regs with
  | zero =>
      cases rem with
      | zero => omega
      | succ rem =>
          have hset : setReg regs pcReg [] = regs := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              by_cases hi : i = pcReg
              · subst hi
                have hg : regs[i]'(by simpa using h2) = [] := by
                  have := hw; simp [getReg, List.getD_eq_getElem?_getD, hpc] at this; exact this
                simp [setReg, hg]
              · simp [setReg, List.getElem_set_ne (Ne.symm hi)]
          rw [Nat.add_zero, hset] at hOn
          exact ⟨1 + t, max (regsSpace regs) s, le_max_left _ _, EvalSProg.ifEmpty_nil_cont hw hOn⟩
  | succ pc ih =>
      cases rem with
      | zero => omega
      | succ rem =>
          let r1 := setReg regs pcReg (List.replicate pc true)
          have hdrop : EvalSProg A (.instr (.drop pcReg)) regs
              (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
            simpa [execStraight, hw, List.replicate_succ, r1] using
              EvalSProg.straight (A := A) (i := .drop pcReg) rfl regs
          have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs pcReg _ (by rw [hw]; simp)
          have hOn' : EvalSProg A (onPC (cur + 1 + pc)) (setReg r1 pcReg []) (.cont regs' t s tr) := by
            have hset : setReg r1 pcReg [] = setReg regs pcReg [] := by simp [r1, setReg_setReg_self]
            rw [hset, show cur + 1 + pc = cur + (pc + 1) by omega]; exact hOn
          obtain ⟨t', s', hs', hev'⟩ := ih (cur := cur + 1) (rem := rem) (regs := r1)
            (by simp [r1, hpc]) (by omega) (getReg_setReg_self hpc _) hOn'
          have hne := EvalSProg.ifEmpty_cons_cont (pE := onPC cur) (by rw [hw]; simp)
            (EvalSProg.ifHead_true_cont (pF := onBad) (by rw [hw, List.replicate_succ]) (hdrop.seq_cont hev'))
          refine ⟨_, _, ?_, hne⟩; repeat (first | apply max_le | omega)

/-- Exact `EvalSProg` specification of `dispatchPCGo` on an invalid PC word. -/
theorem evalSProg_dispatchPCGo_invalid {A : Oracle} {pcReg : Nat} {onPC : Nat → SProg}
    {onBad : SProg} {cur rem : Nat} {regs : List Word} {P : List Word → Prop} {S' : Nat}
    (hpc : pcReg < regs.length)
    (hNone : ∀ pc, pc < rem → getReg regs pcReg ≠ List.replicate pc true)
    (hBad : ∀ r, r.length = regs.length →
      (∀ i, i ≠ pcReg → getReg r i = getReg regs i) → regsSpace r ≤ regsSpace regs →
      ∃ r' t s, r'.length = regs.length ∧ P r' ∧ regsSpace r' ≤ S' ∧ s ≤ S' ∧ EvalSProg A onBad r (.cont r' t s [])) :
    ∃ r' t s, r'.length = regs.length ∧ P r' ∧ regsSpace r' ≤ S' ∧ s ≤ max (regsSpace regs) S' ∧
      EvalSProg A (dispatchPCGo pcReg onPC onBad cur rem) regs (.cont r' t s []) := by
  induction rem generalizing cur regs with
  | zero =>
      obtain ⟨r', t, s, hlen, hP, hsp, hs, hev⟩ := hBad regs rfl (fun _ _ => rfl) le_rfl
      exact ⟨r', t, s, hlen, hP, hsp, le_trans hs (le_max_right _ _), hev⟩
  | succ rem ih =>
      cases hw : getReg regs pcReg with
      | nil => exact absurd hw (hNone 0 (Nat.zero_lt_succ rem))
      | cons b rest =>
          cases b with
          | false =>
              obtain ⟨r', t, s, hlen, hP, hsp, hs, hev⟩ := hBad regs rfl (fun _ _ => rfl) le_rfl
              have hne := EvalSProg.ifEmpty_cons_cont (pE := onPC cur) (by rw [hw]; simp)
                (EvalSProg.ifHead_false_cont
                  (pT := .seq (.instr (.drop pcReg)) (dispatchPCGo pcReg onPC onBad (cur + 1) rem))
                  (fun _ h => by rw [hw] at h; cases h) hev)
              refine ⟨r', _, _, hlen, hP, hsp, ?_, hne⟩; repeat (first | apply max_le | omega)
          | true =>
              let r1 := setReg regs pcReg rest
              have hdrop : EvalSProg A (.instr (.drop pcReg)) regs
                  (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
                simpa [execStraight, hw, r1] using EvalSProg.straight (A := A) (i := .drop pcReg) rfl regs
              have hsp1 : regsSpace r1 ≤ regsSpace regs :=
                regsSpace_setReg_le_of_le regs pcReg rest (by rw [hw]; simp)
              have hNone1 : ∀ pc, pc < rem → getReg r1 pcReg ≠ List.replicate pc true := by
                intro pc hlt heq; rw [getReg_setReg_self hpc] at heq
                exact hNone (pc + 1) (by omega) (by rw [hw, heq, List.replicate_succ])
              have hBad1 : ∀ r, r.length = r1.length →
                  (∀ i, i ≠ pcReg → getReg r i = getReg r1 i) → regsSpace r ≤ regsSpace r1 →
                  ∃ r' t s, r'.length = r1.length ∧ P r' ∧ regsSpace r' ≤ S' ∧ s ≤ S' ∧
                    EvalSProg A onBad r (.cont r' t s []) := by
                intro r hlenr hagr hspr
                obtain ⟨r', t, s, hlen', hP', hsp', hs', hev'⟩ := hBad r (by simpa [r1] using hlenr)
                    (fun i hi => (hagr i hi).trans (getReg_setReg_ne hi.symm _))
                    (le_trans hspr hsp1)
                exact ⟨r', t, s, by simpa [r1] using hlen', hP', hsp', hs', hev'⟩
              obtain ⟨r', t', s', hlen', hP', hsp', hs', hev'⟩ :=
                ih (cur := cur + 1) (regs := r1) (by simp [r1, hpc]) hNone1 hBad1
              have hne := EvalSProg.ifEmpty_cons_cont (pE := onPC cur) (by rw [hw]; simp)
                (EvalSProg.ifHead_true_cont (pF := onBad) hw (hdrop.seq_cont hev'))
              refine ⟨r', _, _, by simpa [r1] using hlen', hP', hsp', ?_, hne⟩; repeat (first | apply max_le | omega)

/-! ### Boolean Register Writer -/

/-- Write `[b]` into register `r`. -/
def setBoolProg (r : Nat) (b : Bool) : SProg := .seq (.instr (.clear r)) (.instr (.push r b))

/-- `ValidDet` for `setBoolProg`. -/
theorem validDet_setBoolProg {R r : Nat} (hr : r < R) (b : Bool) : ValidDet R (setBoolProg r b) :=
  ⟨⟨hr, Or.inl rfl⟩, ⟨hr, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `setBoolProg`. -/
theorem evalSProg_setBoolProg (A : Oracle) (r : Nat) (b : Bool) (regs : List Word) (hr : r < regs.length) :
    EvalSProg A (setBoolProg r b) regs
      (.cont (setReg regs r [b]) 2 (max (max (regsSpace regs) (regsSpace (setReg regs r [])))
        (max (regsSpace (setReg regs r [])) (regsSpace (setReg regs r [b])))) []) := by
  let r1 := setReg regs r []
  have h1 : EvalSProg A (.instr (.clear r)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear r) rfl regs
  have h2 : EvalSProg A (.instr (.push r b)) r1
      (.cont (setReg regs r [b]) 1 (max (regsSpace r1) (regsSpace (setReg regs r [b]))) []) := by
    have hg : getReg r1 r = [] := getReg_setReg_self hr []
    simpa [execStraight, hg, r1, setReg_setReg_self] using EvalSProg.straight (A := A) (i := .push r b) rfl r1
  simpa [setBoolProg] using h1.seq_cont h2


/-! ### Halting Combinators for `EvalSProg` and `dispatchPCGo` -/

/-- `EvalSProg` rule: `.seq p1 p2` propagates an early `.halted` from `p1`. -/
theorem evalSProg_seq_earlyHalt {A : Oracle} {p1 p2 : SProg} {regs : List Word}
    {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (h1 : EvalSProg A p1 regs (.halted b t s tr)) : EvalSProg A (.seq p1 p2) regs (.halted b t s tr) := by
  obtain ⟨f, hf⟩ := h1; exact ⟨f + 1, by simp [evalSProg, hf]⟩

/-- `EvalSProg` rule: `.whileNonEmpty r body` halts immediately when `body` halts. -/
theorem evalSProg_whileNonEmpty_bodyHalt {A : Oracle} {r : Nat} {body : SProg} {regs : List Word}
    {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hne : getReg regs r ≠ []) (h : EvalSProg A body regs (.halted b t s tr)) :
    EvalSProg A (.whileNonEmpty r body) regs (.halted b (1 + t) (max (regsSpace regs) s) tr) := by
  obtain ⟨f, hf⟩ := h
  have hne' : (getReg regs r).isEmpty = false := by
    cases hx : getReg regs r with | nil => exact absurd hx hne | cons _ _ => rfl
  exact ⟨f + 1, by simp [evalSProg, hne', hf]⟩

/-- `EvalSProg` rule: `.whileNonEmpty r body` steps and then halts in a subsequent iteration. -/
theorem evalSProg_whileNonEmpty_stepHalt {A : Oracle} {r : Nat} {body : SProg}
    {regs regs1 : List Word} {b : Bool} {t1 s1 t2 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (hne : getReg regs r ≠ []) (h1 : EvalSProg A body regs (.cont regs1 t1 s1 tr1))
    (h2 : EvalSProg A (.whileNonEmpty r body) regs1 (.halted b t2 s2 tr2)) :
    EvalSProg A (.whileNonEmpty r body) regs
      (.halted b (1 + t1 + 1 + t2) (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2)) := by
  obtain ⟨f1, hf1⟩ := h1; obtain ⟨f2, hf2⟩ := h2
  have hne' : (getReg regs r).isEmpty = false := by
    cases hx : getReg regs r with | nil => exact absurd hx hne | cons _ _ => rfl
  exact ⟨max f1 f2 + 1, by simp only [evalSProg, hne', Bool.false_eq_true, ↓reduceIte,
    evalSProg_mono (le_max_left f1 f2) hf1, evalSProg_mono (le_max_right f1 f2) hf2]⟩

/-- `queryBranch` halting rule when `A (getReg regs qReg) = true`. -/
theorem evalSProg_queryBranch_true_halt {A : Oracle} {qReg : Nat} {pT pF : SProg} {regs : List Word}
    {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hA : A (getReg regs qReg) = true) (h : EvalSProg A pT regs (.halted b t s tr)) :
    EvalSProg A (.queryBranch qReg pT pF) regs
      (.halted b (1 + t) (max (regsSpace regs) s) ((getReg regs qReg, true) :: tr)) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hA, hf]⟩

/-- `queryBranch` halting rule when `A (getReg regs qReg) = false`. -/
theorem evalSProg_queryBranch_false_halt {A : Oracle} {qReg : Nat} {pT pF : SProg} {regs : List Word}
    {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hA : A (getReg regs qReg) = false) (h : EvalSProg A pF regs (.halted b t s tr)) :
    EvalSProg A (.queryBranch qReg pT pF) regs
      (.halted b (1 + t) (max (regsSpace regs) s) ((getReg regs qReg, false) :: tr)) := by
  obtain ⟨f, hf⟩ := h; exact ⟨f + 1, by simp [evalSProg, hA, hf]⟩

/-- `EvalSProg` specification of `dispatchPCGo` when `onPC (cur + pc)` halts. -/
theorem evalSProg_dispatchPCGo_valid_halt {A : Oracle} {pcReg : Nat} {onPC : Nat → SProg}
    {onBad : SProg} {cur rem pc : Nat} {regs : List Word} {b : Bool} {t s : Nat} {tr : List (Word × Bool)}
    (hpc : pcReg < regs.length) (hlt : pc < rem) (hw : getReg regs pcReg = List.replicate pc true)
    (hOn : EvalSProg A (onPC (cur + pc)) (setReg regs pcReg []) (.halted b t s tr)) :
    ∃ t' s', s' ≤ max (regsSpace regs) s ∧
      EvalSProg A (dispatchPCGo pcReg onPC onBad cur rem) regs (.halted b t' s' tr) := by
  induction pc generalizing cur rem regs with
  | zero =>
      cases rem with
      | zero => omega
      | succ rem =>
          have hset : setReg regs pcReg [] = regs := by
            apply List.ext_getElem (by simp); intro i h1 h2
            by_cases hi : i = pcReg
            · subst hi; have hg : regs[i]'(by simpa using h2) = [] := by
                have := hw; simp [getReg, List.getD_eq_getElem?_getD, hpc] at this; exact this
              simp [setReg, hg]
            · simp [setReg, List.getElem_set_ne (Ne.symm hi)]
          rw [Nat.add_zero, hset] at hOn
          exact ⟨1 + t, max (regsSpace regs) s, le_rfl, EvalSProg.ifEmpty_nil_halt hw hOn⟩
  | succ pc ih =>
      cases rem with
      | zero => omega
      | succ rem =>
          let r1 := setReg regs pcReg (List.replicate pc true)
          have hdrop : EvalSProg A (.instr (.drop pcReg)) regs
              (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
            simpa [execStraight, hw, List.replicate_succ, r1] using
              EvalSProg.straight (A := A) (i := .drop pcReg) rfl regs
          have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs pcReg _ (by rw [hw]; simp)
          have hOn' : EvalSProg A (onPC (cur + 1 + pc)) (setReg r1 pcReg []) (.halted b t s tr) := by
            have hset : setReg r1 pcReg [] = setReg regs pcReg [] := by simp [r1, setReg_setReg_self]
            rw [hset, show cur + 1 + pc = cur + (pc + 1) by omega]; exact hOn
          obtain ⟨t', s', hs', hev'⟩ := ih (cur := cur + 1) (rem := rem) (regs := r1)
            (by simp [r1, hpc]) (by omega) (getReg_setReg_self hpc _) hOn'
          have hne := EvalSProg.ifEmpty_cons_halt (pE := onPC cur) (by rw [hw]; simp)
            (EvalSProg.ifHead_true_halt (pF := onBad) (by rw [hw, List.replicate_succ]) (hdrop.seq_halt hev'))
          refine ⟨_, _, ?_, hne⟩; repeat (first | apply max_le | omega)

/-- `EvalSProg` specification of `dispatchPCGo` when `rem ≤ pc` and `onBad = .instr (.halt false)`. -/
theorem evalSProg_dispatchPCGo_ge_halt {A : Oracle} {pcReg : Nat} {onPC : Nat → SProg}
    {cur rem pc : Nat} {regs : List Word} (hpc : pcReg < regs.length) (hge : rem ≤ pc)
    (hw : getReg regs pcReg = List.replicate pc true) :
    ∃ t' s', s' ≤ regsSpace regs ∧
      EvalSProg A (dispatchPCGo pcReg onPC (.instr (.halt false)) cur rem) regs (.halted false t' s' []) := by
  induction rem generalizing cur pc regs with
  | zero => exact ⟨1, regsSpace regs, le_rfl, EvalSProg.halt A false regs⟩
  | succ rem ih =>
      cases pc with
      | zero => omega
      | succ pc =>
          let r1 := setReg regs pcReg (List.replicate pc true)
          have hdrop : EvalSProg A (.instr (.drop pcReg)) regs
              (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
            simpa [execStraight, hw, List.replicate_succ, r1] using
              EvalSProg.straight (A := A) (i := .drop pcReg) rfl regs
          have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs pcReg _ (by rw [hw]; simp)
          obtain ⟨t', s', hs', hev'⟩ := ih (cur := cur + 1) (pc := pc) (regs := r1)
            (by simp [r1, hpc]) (by omega) (getReg_setReg_self hpc _)
          have hne := EvalSProg.ifEmpty_cons_halt (pE := onPC cur) (by rw [hw]; simp)
            (EvalSProg.ifHead_true_halt (pF := .instr (.halt false))
              (by rw [hw, List.replicate_succ]) (hdrop.seq_halt hev'))
          refine ⟨_, _, ?_, hne⟩; repeat (first | apply max_le | omega)

end PNP.Book81NPQueryAndPHInclusionCore
