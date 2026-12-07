/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Schoning85ClosureEquivalencesAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Schöning (1985) Robust Helping Atlas: Universal `NP` Helper, Sharpness, & `PNP` Bridges

This module completes the formalization of Uwe Schöning,
*"Robust algorithms: A different approach to oracles"*, *Theoretical Computer Science*,
Vol. 40, pp. 57–66 (1985), `doi:10.1016/0304-3975(85)90158-6`, and connects it to five
existing modules in `PNP`:

1. **Universal `NP` Helper Oracle (`U_NP ∈ InNP`):**
   - `u_np_in_np`: concrete query-free universal interpreter `univVerifMachine` proving
     `InNP U_NP`.
   - `inNP_red_u_np`: `∀ H, InNP H → TuringPolyRed H U_NP`.
   - `schoning85_phelp_universal_np_eq_np_inter_conp`: `InPHelp U_NP L ↔ InNP L ∧ InCoNP L`.
   - `schoning85_p1help_universal_np_eq_np`: `InP1Help U_NP L ↔ InNP L`.
   - `schoning85_np_eq_conp_iff_help_eq_1help`:
     `(∀ L, InNP L ↔ InCoNP L) ↔ (∀ L, InPHelp U_NP L ↔ InP1Help U_NP L)`.

2. **Five Live `PNP` Bridges & Grand Atlas Theorem:**
   - Bridges to `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
     `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, and
     `PNP.GrandBarrierSynthesis`, plus `schoning85_robust_helping_grand_atlas` uniting the
     universal-oracle characterizations, closure laws, collapse equivalences, liar-oracle
     sharpness (`lying_oracle_forces_fallback_steps` from
     `Schoning85NPInterCoNPCharacterizationCore`), exhaustive 128-oracle `decide` witnesses
     (`wit3_robust_all_128`, `wit3_fast_under_truthful`, `wit3_slow_under_liar`,
     `wit3_fallback_succeeds_under_liar` from
     `Schoning85ClosureEquivalencesAndSharpnessTheorem`), and all five live `PNP` bridges.

## Scope Notes
All complexity classes (`InP`, `InNP`, `InCoNP`, `InPOracle`, `InPHelp`, `InP1Help`) in the
`Schoning85` namespace are defined over the concrete deterministic multi-stack `OracleMachine`
model with explicit step budgets `polyBound c d n = c * (n + 1)^d + c` and query traces.
Schöning's robust helping framework anticipates Blum–Kannan program checking: an untrusted
oracle accelerates computation without ever being trusted for soundness.
-/

namespace Schoning85

private theorem getD_set_self' {l : List Word} {r : Nat} {w : Word} (hr : r < l.length) :
    (l.set r w).getD r [] = w := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem getD_set_ne' {l : List Word} {r₁ r₂ : Nat} {w : Word} (hne : r₁ ≠ r₂) :
    (l.set r₁ w).getD r₂ [] = l.getD r₂ [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem regs_eq_of_getD' {l₁ l₂ : List Word} (hlen : l₁.length = l₂.length)
    (hget : ∀ i, l₁.getD i [] = l₂.getD i []) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

private theorem getD_set_ite (l : List Word) (r i : Nat) (w : Word) :
    (l.set r w).getD i [] = if i = r ∧ r < l.length then w else l.getD i [] := by
  by_cases hir : i = r
  · subst hir
    by_cases hr : i < l.length
    · rw [getD_set_self' hr]; simp [hr]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)]; simp [hr]
  · rw [getD_set_ne' (Ne.symm hir)]; simp [hir]

/-! ### Section 1: Universal `NP` Helper Oracle `U_NP ∈ InNP` & Universal Characterizations -/

section
open Classical

/-- Universal bounded-time `NP` acceptance oracle `U_NP`: on `encPair codeEnc (encPair tUnary x)`,
    returns `true` iff there exists a witness `w` with `|w| ≤ |tUnary|` such that the query-free
    machine `decMachine codeEnc` accepts `encPair x w` within `|tUnary|` steps. -/
noncomputable def U_NP (z : Word) : Bool :=
  match decPair z with
  | some (codeEnc, rest) =>
    match decPair rest with
    | some (tUnary, x) =>
      decide (∃ w : Word, w.length ≤ tUnary.length ∧
        AcceptsIn (decMachine codeEnc) (fun _ => false) (encPair x w) tUnary.length true)
    | none => false
  | none => false

end

private def totalBits' (regs : List Word) : Nat :=
  (regs.map List.length).sum

private theorem encWordList_length (ws : List Word) :
    (encWordList ws).length = 2 * totalBits' ws + 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [encWordList, encPair_length, totalBits', List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

private theorem progExec_reg_length_le {A : Word → Bool} {p : Prog} {r₀ r₁ : List Word}
    {t : Nat} {tr : Trace} (h : ProgExec A p r₀ r₁ t tr) (k : Nat) :
    (r₁.getD k []).length ≤ (r₀.getD k []).length + t := by
  induction h with
  | skip _ => omega
  | push r b regs =>
    by_cases hkr : k = r
    · subst hkr; rw [getD_set_ite]; split <;> simp
    · rw [getD_set_ne' (Ne.symm hkr)]; omega
  | popEmpty _ _ ih => omega
  | popFalse hget _ ih =>
    rename_i r _ _ _ regs _ _ _ _ _
    by_cases hkr : k = r
    · subst hkr
      have h1 := ih
      by_cases hr : k < regs.length
      · rw [getD_set_self' hr] at h1; rw [hget]; simp at h1 ⊢; omega
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)] at h1; omega
    · rw [getD_set_ne' (Ne.symm hkr)] at ih; omega
  | popTrue hget _ ih =>
    rename_i r _ _ _ regs _ _ _ _ _
    by_cases hkr : k = r
    · subst hkr
      have h1 := ih
      by_cases hr : k < regs.length
      · rw [getD_set_self' hr] at h1; rw [hget]; simp at h1 ⊢; omega
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)] at h1; omega
    · rw [getD_set_ne' (Ne.symm hkr)] at ih; omega
  | query _ ih => omega
  | seq _ _ ih1 ih2 => omega
  | whileEmpty _ => omega
  | whileStep _ _ _ _ ih1 ih2 => omega

private theorem decWordList_some {z hd tl : Word} (h : decPair z = some (hd, tl)) :
    decWordList z = hd :: decWordList tl := by
  rw [decWordList]; split
  · next hd' tl' h' => rw [h] at h'; cases h'; rfl
  · next h' => rw [h] at h'; cases h'

private theorem decWordList_none {z : Word} (h : decPair z = none) :
    decWordList z = [] := by
  rw [decWordList]; split
  · next hd' tl' h' => rw [h] at h'; cases h'
  · rfl

private theorem decWordList_mem_length_le {z w : Word} (h : w ∈ decWordList z) :
    w.length ≤ z.length := by
  match hdp : decPair z with
  | none => rw [decWordList_none hdp] at h; cases h
  | some (hd, tl) =>
    have hlen : z.length = 2 * hd.length + 2 + tl.length := by
      have heq := (decPair_eq_some_iff z hd tl).mp hdp
      rw [heq, encPair_length]
    rw [decWordList_some hdp, List.mem_cons] at h
    rcases h with rfl | hmem
    · omega
    · have ih := decWordList_mem_length_le hmem
      omega
termination_by z.length
decreasing_by
  have heq := (decPair_eq_some_iff z hd tl).mp hdp
  rw [heq, encPair_length]; omega

private def nthWordProg (rIdx rList rOut rOk rT1 rT2 : Nat) : Prog :=
  .seq (.whileNonEmpty rIdx
    (.seq (.popBranch rIdx .skip .skip .skip)
      (.seq (decWordProg rList rOut rOk rT1 rT2)
        (.seq (clearReg rOut) (.popBranch rOk (clearReg rList) .skip .skip)))))
    (decWordProg rList rOut rOk rT1 rT2)

private theorem nthWordProg_queryFree (rIdx rList rOut rOk rT1 rT2 : Nat) :
    (nthWordProg rIdx rList rOut rOk rT1 rT2).IsQueryFree := by
  refine ⟨⟨⟨trivial, trivial, trivial⟩, decWordProg_queryFree .., clearReg_queryFree ..,
    clearReg_queryFree .., trivial, trivial⟩, decWordProg_queryFree ..⟩

private theorem nthWordProg_exec (A : Word → Bool) (rIdx rList rOut rOk rT1 rT2 : Nat)
    (h1 : rIdx ≠ rList) (h2 : rIdx ≠ rOut) (h3 : rIdx ≠ rOk) (h4 : rIdx ≠ rT1) (h5 : rIdx ≠ rT2)
    (h6 : rList ≠ rOut) (h7 : rList ≠ rOk) (h8 : rList ≠ rT1) (h9 : rList ≠ rT2)
    (h10 : rOut ≠ rOk) (h11 : rOut ≠ rT1) (h12 : rOut ≠ rT2)
    (h13 : rOk ≠ rT1) (h14 : rOk ≠ rT2) (h15 : rT1 ≠ rT2) :
    ∀ (k : Nat) (z : Word) (regs : List Word),
      rIdx < regs.length → rList < regs.length → rOut < regs.length →
      rOk < regs.length → rT1 < regs.length → rT2 < regs.length →
      (regs.getD rIdx []).length = k → regs.getD rList [] = z →
      regs.getD rOut [] = [] → regs.getD rOk [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t rFin, t ≤ 90 * z.length + 160 * k + 20 ∧ rFin.length = regs.length ∧
        rFin.getD rIdx [] = [] ∧ rFin.getD rT1 [] = [] ∧ rFin.getD rT2 [] = [] ∧
        (rFin.getD rList []).length ≤ 9 * z.length + 16 ∧
        (rFin.getD rOut []).length ≤ 8 * z.length + 16 ∧
        (match getElem? (decWordList z) k with
         | some w => rFin.getD rOk [] = [true] ∧ rFin.getD rOut [] = w
         | none => rFin.getD rOk [] = []) ∧
        (∀ i, i ≠ rIdx → i ≠ rList → i ≠ rOut → i ≠ rOk → i ≠ rT1 → i ≠ rT2 →
          rFin.getD i [] = regs.getD i []) ∧
        ProgExec A (nthWordProg rIdx rList rOut rOk rT1 rT2) regs rFin t [] := by
  have hloop : ∀ (k : Nat) (z : Word) (regs : List Word),
      rIdx < regs.length → rList < regs.length → rOut < regs.length →
      rOk < regs.length → rT1 < regs.length → rT2 < regs.length →
      (regs.getD rIdx []).length = k → regs.getD rList [] = z →
      regs.getD rOut [] = [] → regs.getD rOk [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t rFin z', t ≤ 80 * z.length + 160 * k + 1 ∧ rFin.length = regs.length ∧
        z'.length ≤ z.length ∧ decWordList z' = (decWordList z).drop k ∧
        rFin.getD rIdx [] = [] ∧ rFin.getD rList [] = z' ∧
        rFin.getD rOut [] = [] ∧ rFin.getD rOk [] = [] ∧
        rFin.getD rT1 [] = [] ∧ rFin.getD rT2 [] = [] ∧
        (∀ i, i ≠ rIdx → i ≠ rList → i ≠ rOut → i ≠ rOk → i ≠ rT1 → i ≠ rT2 →
          rFin.getD i [] = regs.getD i []) ∧
        ProgExec A (.whileNonEmpty rIdx (.seq (.popBranch rIdx .skip .skip .skip)
          (.seq (decWordProg rList rOut rOk rT1 rT2)
            (.seq (clearReg rOut) (.popBranch rOk (clearReg rList) .skip .skip)))))
          regs rFin t [] := by
    intro k; induction k with
    | zero =>
      intro z regs _ _ _ _ _ _ hI hL hO hOk hT1 hT2
      have hIn : regs.getD rIdx [] = [] := List.eq_nil_of_length_eq_zero hI
      exact ⟨1, regs, z, by omega, rfl, le_refl _, by simp, hIn, hL, hO, hOk, hT1, hT2,
        fun _ _ _ _ _ _ _ => rfl, ProgExec.whileEmpty hIn⟩
    | succ k ih =>
      intro z regs hltI hltL hltO hltOk hltT1 hltT2 hI hL hO hOk hT1 hT2
      cases hIc : regs.getD rIdx [] with
      | nil => rw [hIc] at hI; simp at hI
      | cons bi ti =>
        have hti : ti.length = k := by rw [hIc] at hI; simp at hI; omega
        let r1 := regs.set rIdx ti
        have hpI : ProgExec A (.popBranch rIdx .skip .skip .skip) regs r1 2 [] := by
          cases bi
          · exact ProgExec.popFalse hIc (ProgExec.skip _)
          · exact ProgExec.popTrue hIc (ProgExec.skip _)
        have hDec := decWordProg_exec A rList rOut rOk rT1 rT2 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          r1 (by simp [r1, hltL]) (by simp [r1, hltO]) (by simp [r1, hltOk])
          (by simp [r1, hltT1]) (by simp [r1, hltT2])
          (by dsimp only [r1]; rw [getD_set_ne' h2, hO])
          (by dsimp only [r1]; rw [getD_set_ne' h3, hOk])
          (by dsimp only [r1]; rw [getD_set_ne' h4, hT1])
          (by dsimp only [r1]; rw [getD_set_ne' h5, hT2])
        rw [show r1.getD rList [] = z by dsimp only [r1]; rw [getD_set_ne' h1, hL]] at hDec
        cases hdp : decPair z with
        | none =>
          simp only [hdp] at hDec
          obtain ⟨tD, r2, htD, hr2len, hr2Ok, hr2T1, hr2T2, hr2oth, hexD⟩ := hDec
          have hOlen : (r2.getD rOut []).length ≤ tD := by
            have h := progExec_reg_length_le hexD rOut
            rw [show r1.getD rOut [] = [] by dsimp only [r1]; rw [getD_set_ne' h2, hO]] at h
            simpa using h
          have hLlen : (r2.getD rList []).length ≤ z.length + tD := by
            have h := progExec_reg_length_le hexD rList
            rwa [show r1.getD rList [] = z by dsimp only [r1]; rw [getD_set_ne' h1, hL]] at h
          have hclrO := clearReg_exec A rOut r2 (by rw [hr2len]; simp [r1, hltO])
          let r3 := r2.set rOut []
          have hclrL := clearReg_exec A rList r3 (by simp [r3, hr2len, r1, hltL])
          have hpopOk : ProgExec A (.popBranch rOk (clearReg rList) .skip .skip) r3 (r3.set rList [])
              (4 * (r3.getD rList []).length + 1 + 1) [] :=
            ProgExec.popEmpty (by dsimp only [r3]; rw [getD_set_ne' h10, hr2Ok]) hclrL
          let r4 := r3.set rList []
          have hr3L : r3.getD rList [] = r2.getD rList [] := by dsimp only [r3]; rw [getD_set_ne' h6.symm]
          obtain ⟨tR, rFin, z', htR, hrFlen, hz'len, hz'dec, hFI, hFL, hFO, hFOk, hFT1, hFT2, hFoth, hexR⟩ :=
            ih [] r4 (by simp [r4, r3, hr2len, r1, hltI]) (by simp [r4, r3, hr2len, r1, hltL])
              (by simp [r4, r3, hr2len, r1, hltO]) (by simp [r4, r3, hr2len, r1, hltOk])
              (by simp [r4, r3, hr2len, r1, hltT1]) (by simp [r4, r3, hr2len, r1, hltT2])
              (by
                dsimp only [r4, r3]; rw [getD_set_ne' h1.symm, getD_set_ne' h2.symm,
                  hr2oth rIdx h1 h2 h3 h4 h5]; dsimp only [r1]; rw [getD_set_self' hltI]; exact hti)
              (by dsimp only [r4]; rw [getD_set_self' (by simp [r3, hr2len, r1, hltL])])
              (by dsimp only [r4, r3]; rw [getD_set_ne' h6, getD_set_self' (by rw [hr2len]; simp [r1, hltO])])
              (by dsimp only [r4, r3]; rw [getD_set_ne' h7, getD_set_ne' h10, hr2Ok])
              (by dsimp only [r4, r3]; rw [getD_set_ne' h8, getD_set_ne' h11, hr2T1])
              (by dsimp only [r4, r3]; rw [getD_set_ne' h9, getD_set_ne' h12, hr2T2])
          refine ⟨_, rFin, z', by rw [hr3L]; simp only [List.length_nil] at htR; omega,
            by rw [hrFlen]; simp [r4, r3, hr2len, r1],
            by simp only [List.length_nil] at hz'len; omega,
            by
              rw [decWordList_none hdp]; rw [decWordList_none (z := []) rfl] at hz'dec
              simpa using hz'dec,
            hFI, hFL, hFO, hFOk, hFT1, hFT2, fun i hi1 hi2 hi3 hi4 hi5 hi6 => ?_,
            ProgExec.whileStep hltI hIc (ProgExec.seq hpI (ProgExec.seq hexD (ProgExec.seq hclrO hpopOk))) hexR⟩
          rw [hFoth i hi1 hi2 hi3 hi4 hi5 hi6]
          dsimp only [r4, r3]; rw [getD_set_ne' hi2.symm, getD_set_ne' hi3.symm,
            hr2oth i hi2 hi3 hi4 hi5 hi6]; dsimp only [r1]; rw [getD_set_ne' hi1.symm]
        | some p =>
          rcases p with ⟨hd, tl⟩
          simp only [hdp] at hDec
          obtain ⟨tD, htD, hexD⟩ := hDec
          have hzlen : z.length = 2 * hd.length + 2 + tl.length := by
            have heq := (decPair_eq_some_iff z hd tl).mp hdp
            rw [heq, encPair_length]
          let r2 := ((r1.set rList tl).set rOut hd).set rOk [true]
          have hclrO := clearReg_exec A rOut r2 (by simp [r2, r1, hltO])
          have hr2O : r2.getD rOut [] = hd := by
            dsimp only [r2]; rw [getD_set_ne' h10.symm, getD_set_self' (by simp [r1, hltO])]
          let r3 := r2.set rOut []
          have hr3Ok : r3.getD rOk [] = [true] := by
            dsimp only [r3, r2]; rw [getD_set_ne' h10, getD_set_self' (by simp [r1, hltOk])]
          have hpopOk : ProgExec A (.popBranch rOk (clearReg rList) .skip .skip) r3 (r3.set rOk []) 2 [] :=
            ProgExec.popTrue hr3Ok (ProgExec.skip _)
          let r4 := r3.set rOk []
          obtain ⟨tR, rFin, z', htR, hrFlen, hz'len, hz'dec, hFI, hFL, hFO, hFOk, hFT1, hFT2, hFoth, hexR⟩ :=
            ih tl r4 (by simp [r4, r3, r2, r1, hltI]) (by simp [r4, r3, r2, r1, hltL])
              (by simp [r4, r3, r2, r1, hltO]) (by simp [r4, r3, r2, r1, hltOk])
              (by simp [r4, r3, r2, r1, hltT1]) (by simp [r4, r3, r2, r1, hltT2])
              (by
                dsimp only [r4, r3, r2, r1]
                rw [getD_set_ne' h3.symm, getD_set_ne' h2.symm, getD_set_ne' h3.symm,
                  getD_set_ne' h2.symm, getD_set_ne' h1.symm, getD_set_self' hltI]; exact hti)
              (by
                dsimp only [r4, r3, r2]
                rw [getD_set_ne' h7.symm, getD_set_ne' h6.symm, getD_set_ne' h7.symm,
                  getD_set_ne' h6.symm, getD_set_self' (by simp [r1, hltL])])
              (by dsimp only [r4, r3]; rw [getD_set_ne' h10.symm, getD_set_self' (by simp [r2, r1, hltO])])
              (by dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hltOk])])
              (by
                dsimp only [r4, r3, r2, r1]
                rw [getD_set_ne' h13, getD_set_ne' h11, getD_set_ne' h13, getD_set_ne' h11,
                  getD_set_ne' h8, getD_set_ne' h4, hT1])
              (by
                dsimp only [r4, r3, r2, r1]
                rw [getD_set_ne' h14, getD_set_ne' h12, getD_set_ne' h14, getD_set_ne' h12,
                  getD_set_ne' h9, getD_set_ne' h5, hT2])
          refine ⟨_, rFin, z', by rw [hr2O]; omega,
            by rw [hrFlen]; simp [r4, r3, r2, r1], by omega,
            by rw [decWordList_some hdp]; simpa using hz'dec,
            hFI, hFL, hFO, hFOk, hFT1, hFT2, fun i hi1 hi2 hi3 hi4 hi5 hi6 => ?_,
            ProgExec.whileStep hltI hIc (ProgExec.seq hpI (ProgExec.seq hexD (ProgExec.seq hclrO hpopOk))) hexR⟩
          rw [hFoth i hi1 hi2 hi3 hi4 hi5 hi6]
          dsimp only [r4, r3, r2, r1]
          rw [getD_set_ne' hi4.symm, getD_set_ne' hi3.symm, getD_set_ne' hi4.symm,
            getD_set_ne' hi3.symm, getD_set_ne' hi2.symm, getD_set_ne' hi1.symm]
  intro k z regs hltI hltL hltO hltOk hltT1 hltT2 hI hL hO hOk hT1 hT2
  obtain ⟨t1, r1, z', ht1, hr1len, hz'len, hz'dec, h1I, h1L, h1O, h1Ok, h1T1, h1T2, h1oth, hex1⟩ :=
    hloop k z regs hltI hltL hltO hltOk hltT1 hltT2 hI hL hO hOk hT1 hT2
  have hDec := decWordProg_exec A rList rOut rOk rT1 rT2 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    r1 (by omega) (by omega) (by omega) (by omega) (by omega) h1O h1Ok h1T1 h1T2
  rw [h1L] at hDec
  have hget : getElem? (decWordList z) k = getElem? (decWordList z') 0 := by
    rw [hz'dec, List.getElem?_drop, Nat.add_zero]
  rw [hget]
  cases hdp : decPair z' with
  | none =>
    simp only [hdp] at hDec
    obtain ⟨tD, rFin, htD, hrFlen, hFOk, hFT1, hFT2, hFoth, hexD⟩ := hDec
    have hLlen : (rFin.getD rList []).length ≤ z'.length + tD := by
      have h := progExec_reg_length_le hexD rList; rwa [h1L] at h
    have hOlen : (rFin.getD rOut []).length ≤ tD := by
      have h := progExec_reg_length_le hexD rOut; rw [h1O] at h; simpa using h
    refine ⟨t1 + tD, rFin, by omega, by omega,
      by rw [hFoth rIdx h1 h2 h3 h4 h5, h1I], hFT1, hFT2, by omega, by omega, ?_,
      fun i hi1 hi2 hi3 hi4 hi5 hi6 => by rw [hFoth i hi2 hi3 hi4 hi5 hi6, h1oth i hi1 hi2 hi3 hi4 hi5 hi6],
      ProgExec.seq hex1 hexD⟩
    rw [decWordList_none hdp]; exact hFOk
  | some p =>
    rcases p with ⟨hd, tl⟩
    simp only [hdp] at hDec
    obtain ⟨tD, htD, hexD⟩ := hDec
    have hz'eq : z'.length = 2 * hd.length + 2 + tl.length := by
      have heq := (decPair_eq_some_iff z' hd tl).mp hdp; rw [heq, encPair_length]
    let rFin := ((r1.set rList tl).set rOut hd).set rOk [true]
    refine ⟨t1 + tD, rFin, by omega, by simp [rFin, hr1len],
      by
        dsimp only [rFin]; rw [getD_set_ne' h3.symm, getD_set_ne' h2.symm, getD_set_ne' h1.symm, h1I],
      by
        dsimp only [rFin]; rw [getD_set_ne' h13, getD_set_ne' h11, getD_set_ne' h8, h1T1],
      by
        dsimp only [rFin]; rw [getD_set_ne' h14, getD_set_ne' h12, getD_set_ne' h9, h1T2],
      by
        dsimp only [rFin]; rw [getD_set_ne' h7.symm, getD_set_ne' h6.symm, getD_set_self' (by omega)]; omega,
      by
        dsimp only [rFin]; rw [getD_set_ne' h10.symm, getD_set_self' (by simp [hr1len, hltO])]; omega,
      ?_, fun i hi1 hi2 hi3 hi4 hi5 hi6 => ?_, ProgExec.seq hex1 hexD⟩
    · rw [decWordList_some hdp]
      refine ⟨by dsimp only [rFin]; rw [getD_set_self' (by simp [hr1len, hltOk])],
        by dsimp only [rFin]; rw [getD_set_ne' h10.symm, getD_set_self' (by simp [hr1len, hltO])]⟩
    · dsimp only [rFin]
      rw [getD_set_ne' hi4.symm, getD_set_ne' hi3.symm, getD_set_ne' hi2.symm,
        h1oth i hi1 hi2 hi3 hi4 hi5 hi6]

private def splitBankProg (rIdx rBank rPfx rCur rOk rT1 rT2 : Nat) : Prog :=
  .seq (.whileNonEmpty rIdx
    (.seq (.popBranch rIdx .skip .skip .skip)
      (.seq (decWordProg rBank rCur rOk rT1 rT2)
        (.popBranch rOk
          (.seq (clearReg rCur) (clearReg rBank))
          (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))
          (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))))))
    (.seq (decWordProg rBank rCur rOk rT1 rT2)
      (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
        (.push rOk true) (.push rOk true)))

private theorem splitBankProg_queryFree (rIdx rBank rPfx rCur rOk rT1 rT2 : Nat) :
    (splitBankProg rIdx rBank rPfx rCur rOk rT1 rT2).IsQueryFree := by
  refine ⟨⟨⟨trivial, trivial, trivial⟩, decWordProg_queryFree ..,
    ⟨clearReg_queryFree .., clearReg_queryFree ..⟩,
    ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩,
    ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩⟩,
    decWordProg_queryFree .., ⟨clearReg_queryFree .., clearReg_queryFree ..⟩, trivial, trivial⟩

private theorem encWordList_cons (w : Word) (ws : List Word) :
    encWordList (w :: ws) = encWord w ++ encWordList ws := rfl

private theorem splitBankProg_exec (A : Word → Bool) (rIdx rBank rPfx rCur rOk rT1 rT2 : Nat)
    (hIB : rIdx ≠ rBank) (hIP : rIdx ≠ rPfx) (hIC : rIdx ≠ rCur) (hIOk : rIdx ≠ rOk)
    (hIT1 : rIdx ≠ rT1) (hIT2 : rIdx ≠ rT2)
    (hBP : rBank ≠ rPfx) (hBC : rBank ≠ rCur) (hBOk : rBank ≠ rOk)
    (hBT1 : rBank ≠ rT1) (hBT2 : rBank ≠ rT2)
    (hPC : rPfx ≠ rCur) (hPOk : rPfx ≠ rOk) (hPT1 : rPfx ≠ rT1) (hPT2 : rPfx ≠ rT2)
    (hCOk : rCur ≠ rOk) (hCT1 : rCur ≠ rT1) (hCT2 : rCur ≠ rT2)
    (hOkT1 : rOk ≠ rT1) (hOkT2 : rOk ≠ rT2) (hT1T2 : rT1 ≠ rT2) :
    ∀ (k : Nat) (bank : List Word) (regs : List Word),
      rIdx < regs.length → rBank < regs.length → rPfx < regs.length → rCur < regs.length →
      rOk < regs.length → rT1 < regs.length → rT2 < regs.length →
      (regs.getD rIdx []).length = k → regs.getD rBank [] = encWordList bank →
      regs.getD rPfx [] = [] → regs.getD rCur [] = [] → regs.getD rOk [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t rFin, t ≤ 100 * (encWordList bank).length + 180 * k + 180 ∧ rFin.length = regs.length ∧
        rFin.getD rIdx [] = [] ∧ rFin.getD rT1 [] = [] ∧ rFin.getD rT2 [] = [] ∧
        (if h : k < bank.length then
          rFin.getD rOk [] = [true] ∧
          rFin.getD rPfx [] = encWordList (bank.take k).reverse ∧
          rFin.getD rCur [] = bank[k] ∧
          rFin.getD rBank [] = encWordList (bank.drop (k + 1))
        else
          rFin.getD rOk [] = [] ∧
          rFin.getD rPfx [] = encWordList bank.reverse ∧
          rFin.getD rCur [] = [] ∧
          rFin.getD rBank [] = []) ∧
        (∀ i, i ≠ rIdx → i ≠ rBank → i ≠ rPfx → i ≠ rCur → i ≠ rOk → i ≠ rT1 → i ≠ rT2 →
          rFin.getD i [] = regs.getD i []) ∧
        ProgExec A (splitBankProg rIdx rBank rPfx rCur rOk rT1 rT2) regs rFin t [] := by
  have hloop : ∀ (k : Nat) (pfx bank : List Word) (regs : List Word),
      rIdx < regs.length → rBank < regs.length → rPfx < regs.length → rCur < regs.length →
      rOk < regs.length → rT1 < regs.length → rT2 < regs.length →
      (regs.getD rIdx []).length = k → regs.getD rBank [] = encWordList bank →
      regs.getD rPfx [] = encWordList pfx → regs.getD rCur [] = [] → regs.getD rOk [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t rFin, t ≤ 80 * (encWordList bank).length + 180 * k + 1 ∧ rFin.length = regs.length ∧
        rFin.getD rIdx [] = [] ∧ rFin.getD rCur [] = [] ∧ rFin.getD rOk [] = [] ∧
        rFin.getD rT1 [] = [] ∧ rFin.getD rT2 [] = [] ∧
        rFin.getD rPfx [] = encWordList ((bank.take k).reverse ++ pfx) ∧
        rFin.getD rBank [] = encWordList (bank.drop k) ∧
        (∀ i, i ≠ rIdx → i ≠ rBank → i ≠ rPfx → i ≠ rCur → i ≠ rOk → i ≠ rT1 → i ≠ rT2 →
          rFin.getD i [] = regs.getD i []) ∧
        ProgExec A (.whileNonEmpty rIdx (.seq (.popBranch rIdx .skip .skip .skip)
          (.seq (decWordProg rBank rCur rOk rT1 rT2)
            (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur)))))) regs rFin t [] := by
    intro k; induction k with
    | zero =>
      intro pfx bank regs _ _ _ _ _ _ _ hI hB hP hC hOk hT1 hT2
      have hIn : regs.getD rIdx [] = [] := List.eq_nil_of_length_eq_zero hI
      exact ⟨1, regs, by omega, rfl, hIn, hC, hOk, hT1, hT2,
        by simpa [List.take] using hP, by simpa [List.drop] using hB,
        fun _ _ _ _ _ _ _ _ => rfl, ProgExec.whileEmpty hIn⟩
    | succ k ih =>
      intro pfx bank regs hltI hltB hltP hltC hltOk hltT1 hltT2 hI hB hP hC hOk hT1 hT2
      cases hIc : regs.getD rIdx [] with
      | nil => rw [hIc] at hI; simp at hI
      | cons bi ti =>
        have hti : ti.length = k := by rw [hIc] at hI; simp at hI; omega
        let r1 := regs.set rIdx ti
        have hpI : ProgExec A (.popBranch rIdx .skip .skip .skip) regs r1 2 [] := by
          cases bi
          · exact ProgExec.popFalse hIc (ProgExec.skip _)
          · exact ProgExec.popTrue hIc (ProgExec.skip _)
        have hDec := decWordProg_exec A rBank rCur rOk rT1 rT2 hBC hBOk hBT1 hBT2
          hCOk hCT1 hCT2 hOkT1 hOkT2 hT1T2 r1 (by simp [r1, hltB]) (by simp [r1, hltC])
          (by simp [r1, hltOk]) (by simp [r1, hltT1]) (by simp [r1, hltT2])
          (by dsimp only [r1]; rw [getD_set_ne' hIC, hC])
          (by dsimp only [r1]; rw [getD_set_ne' hIOk, hOk])
          (by dsimp only [r1]; rw [getD_set_ne' hIT1, hT1])
          (by dsimp only [r1]; rw [getD_set_ne' hIT2, hT2])
        rw [show r1.getD rBank [] = encWordList bank by dsimp only [r1]; rw [getD_set_ne' hIB, hB]] at hDec
        cases bank with
        | nil =>
          have hdp : decPair (encWordList []) = none := rfl
          simp only [hdp] at hDec
          obtain ⟨tD, r2, htD, hr2len, hr2Ok, hr2T1, hr2T2, hr2oth, hexD⟩ := hDec
          have hClen : (r2.getD rCur []).length ≤ tD := by
            have h := progExec_reg_length_le hexD rCur
            rw [show r1.getD rCur [] = [] by dsimp only [r1]; rw [getD_set_ne' hIC, hC]] at h
            simpa using h
          have hBlen : (r2.getD rBank []).length ≤ tD := by
            have h := progExec_reg_length_le hexD rBank
            rw [show r1.getD rBank [] = [] by dsimp only [r1]; rw [getD_set_ne' hIB, hB]; rfl] at h
            simpa using h
          have hclrC := clearReg_exec A rCur r2 (by rw [hr2len]; simp [r1, hltC])
          let r3 := r2.set rCur []
          have hclrB := clearReg_exec A rBank r3 (by simp [r3, hr2len, r1, hltB])
          have hr3B : r3.getD rBank [] = r2.getD rBank [] := by dsimp only [r3]; rw [getD_set_ne' hBC.symm]
          let r4 := r3.set rBank []
          have hpopOk : ProgExec A (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))) r2 r4
              ((4 * (r2.getD rCur []).length + 1) + (4 * (r3.getD rBank []).length + 1) + 1) [] :=
            ProgExec.popEmpty hr2Ok (ProgExec.seq hclrC hclrB)
          obtain ⟨tR, rFin, htR, hrFlen, hFI, hFC, hFOk, hFT1, hFT2, hFP, hFB, hFoth, hexR⟩ :=
            ih pfx [] r4 (by simp [r4, r3, hr2len, r1, hltI]) (by simp [r4, r3, hr2len, r1, hltB])
              (by simp [r4, r3, hr2len, r1, hltP]) (by simp [r4, r3, hr2len, r1, hltC])
              (by simp [r4, r3, hr2len, r1, hltOk]) (by simp [r4, r3, hr2len, r1, hltT1])
              (by simp [r4, r3, hr2len, r1, hltT2])
              (by
                dsimp only [r4, r3]; rw [getD_set_ne' hIB.symm, getD_set_ne' hIC.symm,
                  hr2oth rIdx hIB hIC hIOk hIT1 hIT2]; dsimp only [r1]; rw [getD_set_self' hltI]; exact hti)
              (by dsimp only [r4]; rw [getD_set_self' (by simp [r3, hr2len, r1, hltB])]; rfl)
              (by
                dsimp only [r4, r3]; rw [getD_set_ne' hBP, getD_set_ne' hPC.symm,
                  hr2oth rPfx hBP.symm hPC hPOk hPT1 hPT2]; dsimp only [r1]; rw [getD_set_ne' hIP, hP])
              (by dsimp only [r4, r3]; rw [getD_set_ne' hBC, getD_set_self' (by rw [hr2len]; simp [r1, hltC])])
              (by dsimp only [r4, r3]; rw [getD_set_ne' hBOk, getD_set_ne' hCOk, hr2Ok])
              (by dsimp only [r4, r3]; rw [getD_set_ne' hBT1, getD_set_ne' hCT1, hr2T1])
              (by dsimp only [r4, r3]; rw [getD_set_ne' hBT2, getD_set_ne' hCT2, hr2T2])
          refine ⟨_, rFin, by rw [hr3B]; simp only [encWordList, List.length_nil] at htD htR ⊢; omega,
            by rw [hrFlen]; simp [r4, r3, hr2len, r1], hFI, hFC, hFOk, hFT1, hFT2,
            by simpa using hFP, by simpa using hFB, fun i hi1 hi2 hi3 hi4 hi5 hi6 hi7 => ?_,
            ProgExec.whileStep hltI hIc (ProgExec.seq hpI (ProgExec.seq hexD hpopOk)) hexR⟩
          rw [hFoth i hi1 hi2 hi3 hi4 hi5 hi6 hi7]
          dsimp only [r4, r3]; rw [getD_set_ne' hi2.symm, getD_set_ne' hi4.symm,
            hr2oth i hi2 hi4 hi5 hi6 hi7]; dsimp only [r1]; rw [getD_set_ne' hi1.symm]
        | cons hd tl =>
          have hdp : decPair (encWordList (hd :: tl)) = some (hd, encWordList tl) := decPair_encPair _ _
          simp only [hdp] at hDec
          obtain ⟨tD, htD, hexD⟩ := hDec
          have hlenB : (encWordList (hd :: tl)).length = 2 * hd.length + 2 + (encWordList tl).length :=
            encPair_length hd (encWordList tl)
          let r2 := ((r1.set rBank (encWordList tl)).set rCur hd).set rOk [true]
          have hr2Ok : r2.getD rOk [] = [true] := by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hltOk])]
          let r3 := r2.set rOk []
          have henc := encWordProg_exec A rCur rPfx rT1 hPC.symm hCT1 hPT1 r3
            (by simp [r3, r2, r1, hltC]) (by simp [r3, r2, r1, hltP]) (by simp [r3, r2, r1, hltT1])
            (by
              dsimp only [r3, r2, r1]
              rw [getD_set_ne' hOkT1, getD_set_ne' hOkT1, getD_set_ne' hCT1, getD_set_ne' hBT1,
                getD_set_ne' hIT1, hT1])
          have hr3C : r3.getD rCur [] = hd := by
            dsimp only [r3, r2]; rw [getD_set_ne' hCOk.symm, getD_set_ne' hCOk.symm,
              getD_set_self' (by simp [r1, hltC])]
          have hr3P : r3.getD rPfx [] = encWordList pfx := by
            dsimp only [r3, r2, r1]; rw [getD_set_ne' hPOk.symm, getD_set_ne' hPOk.symm,
              getD_set_ne' hPC.symm, getD_set_ne' hBP, getD_set_ne' hIP, hP]
          rw [hr3C, hr3P, ← encWordList_cons] at henc
          let r4 := r3.set rPfx (encWordList (hd :: pfx))
          have hclrC := clearReg_exec A rCur r4 (by simp [r4, r3, r2, r1, hltC])
          have hr4C : r4.getD rCur [] = hd := by dsimp only [r4]; rw [getD_set_ne' hPC, hr3C]
          let r5 := r4.set rCur []
          have hpopOk : ProgExec A (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))
              (.seq (encWordProg rCur rPfx rT1) (clearReg rCur))) r2 r5
              ((10 * hd.length + 4) + (4 * (r4.getD rCur []).length + 1) + 1) [] :=
            ProgExec.popTrue hr2Ok (ProgExec.seq henc hclrC)
          obtain ⟨tR, rFin, htR, hrFlen, hFI, hFC, hFOk, hFT1, hFT2, hFP, hFB, hFoth, hexR⟩ :=
            ih (hd :: pfx) tl r5 (by simp [r5, r4, r3, r2, r1, hltI]) (by simp [r5, r4, r3, r2, r1, hltB])
              (by simp [r5, r4, r3, r2, r1, hltP]) (by simp [r5, r4, r3, r2, r1, hltC])
              (by simp [r5, r4, r3, r2, r1, hltOk]) (by simp [r5, r4, r3, r2, r1, hltT1])
              (by simp [r5, r4, r3, r2, r1, hltT2])
              (by
                dsimp only [r5, r4, r3, r2, r1]
                rw [getD_set_ne' hIC.symm, getD_set_ne' hIP.symm, getD_set_ne' hIOk.symm,
                  getD_set_ne' hIOk.symm, getD_set_ne' hIC.symm, getD_set_ne' hIB.symm,
                  getD_set_self' hltI]; exact hti)
              (by
                dsimp only [r5, r4, r3, r2]
                rw [getD_set_ne' hBC.symm, getD_set_ne' hBP.symm, getD_set_ne' hBOk.symm,
                  getD_set_ne' hBOk.symm, getD_set_ne' hBC.symm, getD_set_self' (by simp [r1, hltB])])
              (by dsimp only [r5, r4]; rw [getD_set_ne' hPC.symm, getD_set_self' (by simp [r3, r2, r1, hltP])])
              (by dsimp only [r5]; rw [getD_set_self' (by simp [r4, r3, r2, r1, hltC])])
              (by
                dsimp only [r5, r4, r3]; rw [getD_set_ne' hCOk, getD_set_ne' hPOk,
                  getD_set_self' (by simp [r2, r1, hltOk])])
              (by
                dsimp only [r5, r4, r3, r2, r1]
                rw [getD_set_ne' hCT1, getD_set_ne' hPT1, getD_set_ne' hOkT1, getD_set_ne' hOkT1,
                  getD_set_ne' hCT1, getD_set_ne' hBT1, getD_set_ne' hIT1, hT1])
              (by
                dsimp only [r5, r4, r3, r2, r1]
                rw [getD_set_ne' hCT2, getD_set_ne' hPT2, getD_set_ne' hOkT2, getD_set_ne' hOkT2,
                  getD_set_ne' hCT2, getD_set_ne' hBT2, getD_set_ne' hIT2, hT2])
          have htk : (List.take (k + 1) (hd :: tl)).reverse ++ pfx = (List.take k tl).reverse ++ hd :: pfx := by
            simp [List.take_succ_cons]
          refine ⟨_, rFin, by rw [hr4C]; omega, by rw [hrFlen]; simp [r5, r4, r3, r2, r1],
            hFI, hFC, hFOk, hFT1, hFT2, by rw [htk]; exact hFP, by simpa using hFB,
            fun i hi1 hi2 hi3 hi4 hi5 hi6 hi7 => ?_,
            ProgExec.whileStep hltI hIc (ProgExec.seq hpI (ProgExec.seq hexD hpopOk)) hexR⟩
          rw [hFoth i hi1 hi2 hi3 hi4 hi5 hi6 hi7]
          dsimp only [r5, r4, r3, r2, r1]
          rw [getD_set_ne' hi4.symm, getD_set_ne' hi3.symm, getD_set_ne' hi5.symm,
            getD_set_ne' hi5.symm, getD_set_ne' hi4.symm, getD_set_ne' hi2.symm, getD_set_ne' hi1.symm]
  intro k bank regs hltI hltB hltP hltC hltOk hltT1 hltT2 hI hB hP hC hOk hT1 hT2
  obtain ⟨t1, r1, ht1, hr1len, h1I, h1C, h1Ok, h1T1, h1T2, h1P, h1B, h1oth, hex1⟩ :=
    hloop k [] bank regs hltI hltB hltP hltC hltOk hltT1 hltT2 hI hB hP hC hOk hT1 hT2
  rw [List.append_nil] at h1P
  have hDec := decWordProg_exec A rBank rCur rOk rT1 rT2 hBC hBOk hBT1 hBT2
    hCOk hCT1 hCT2 hOkT1 hOkT2 hT1T2 r1 (by omega) (by omega) (by omega) (by omega) (by omega)
    h1C h1Ok h1T1 h1T2
  rw [h1B] at hDec
  by_cases hk : k < bank.length
  · have hdrop : bank.drop k = bank[k] :: bank.drop (k + 1) := List.drop_eq_getElem_cons hk
    have hdp : decPair (encWordList (bank.drop k)) = some (bank[k], encWordList (bank.drop (k + 1))) := by
      rw [hdrop]; exact decPair_encPair _ _
    simp only [hdp] at hDec
    obtain ⟨tD, htD, hexD⟩ := hDec
    have hbklen : bank[k].length ≤ (encWordList bank).length := by
      have h1 : bank[k] ∈ decWordList (encWordList bank) := by rw [decWordList_encWordList]; exact List.getElem_mem hk
      exact decWordList_mem_length_le h1
    let r2 := ((r1.set rBank (encWordList (bank.drop (k + 1)))).set rCur bank[k]).set rOk [true]
    have hr2Ok : r2.getD rOk [] = [true] := by dsimp only [r2]; rw [getD_set_self' (by simp [hr1len, hltOk])]
    let rFin := (r2.set rOk []).set rOk [true]
    have hpop : ProgExec A (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
        (.push rOk true) (.push rOk true)) r2 rFin 2 [] := by
      refine ProgExec.popTrue hr2Ok ?_
      have hp := ProgExec.push (A := A) rOk true (r2.set rOk [])
      rwa [getD_set_self' (by simp [r2, hr1len, hltOk])] at hp
    refine ⟨t1 + (tD + 2), rFin, by omega, by simp [rFin, r2, hr1len],
      by
        dsimp only [rFin, r2]; rw [getD_set_ne' hIOk.symm, getD_set_ne' hIOk.symm, getD_set_ne' hIOk.symm,
          getD_set_ne' hIC.symm, getD_set_ne' hIB.symm, h1I],
      by
        dsimp only [rFin, r2]; rw [getD_set_ne' hOkT1, getD_set_ne' hOkT1, getD_set_ne' hOkT1,
          getD_set_ne' hCT1, getD_set_ne' hBT1, h1T1],
      by
        dsimp only [rFin, r2]; rw [getD_set_ne' hOkT2, getD_set_ne' hOkT2, getD_set_ne' hOkT2,
          getD_set_ne' hCT2, getD_set_ne' hBT2, h1T2],
      ?_, fun i hi1 hi2 hi3 hi4 hi5 hi6 hi7 => ?_, ProgExec.seq hex1 (ProgExec.seq hexD hpop)⟩
    · simp only [hk, ↓reduceDIte]
      refine ⟨by dsimp only [rFin]; rw [getD_set_self' (by simp [r2, hr1len, hltOk])],
        by
          dsimp only [rFin, r2]; rw [getD_set_ne' hPOk.symm, getD_set_ne' hPOk.symm, getD_set_ne' hPOk.symm,
            getD_set_ne' hPC.symm, getD_set_ne' hBP, h1P],
        by
          dsimp only [rFin, r2]; rw [getD_set_ne' hCOk.symm, getD_set_ne' hCOk.symm, getD_set_ne' hCOk.symm,
            getD_set_self' (by simp [hr1len, hltC])],
        by
          dsimp only [rFin, r2]; rw [getD_set_ne' hBOk.symm, getD_set_ne' hBOk.symm, getD_set_ne' hBOk.symm,
            getD_set_ne' hBC.symm, getD_set_self' (by omega)]⟩
    · dsimp only [rFin, r2]
      rw [getD_set_ne' hi5.symm, getD_set_ne' hi5.symm, getD_set_ne' hi5.symm,
        getD_set_ne' hi4.symm, getD_set_ne' hi2.symm, h1oth i hi1 hi2 hi3 hi4 hi5 hi6 hi7]
  · have hdrop : bank.drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hk)
    have htake : bank.take k = bank := List.take_of_length_le (Nat.le_of_not_lt hk)
    have hdp : decPair (encWordList (bank.drop k)) = none := by rw [hdrop]; rfl
    simp only [hdp] at hDec
    obtain ⟨tD, r2, htD, hr2len, h2Ok, h2T1, h2T2, h2oth, hexD⟩ := hDec
    have hClen : (r2.getD rCur []).length ≤ tD := by
      have h := progExec_reg_length_le hexD rCur; rw [h1C] at h; simpa using h
    have hBlen : (r2.getD rBank []).length ≤ tD := by
      have h := progExec_reg_length_le hexD rBank; rw [h1B, hdrop] at h; simpa [encWordList] using h
    have hclrC := clearReg_exec A rCur r2 (by omega)
    let r3 := r2.set rCur []
    have hclrB := clearReg_exec A rBank r3 (by simp [r3]; omega)
    have hr3B : r3.getD rBank [] = r2.getD rBank [] := by dsimp only [r3]; rw [getD_set_ne' hBC.symm]
    let rFin := r3.set rBank []
    have hpop : ProgExec A (.popBranch rOk (.seq (clearReg rCur) (clearReg rBank))
        (.push rOk true) (.push rOk true)) r2 rFin
        ((4 * (r2.getD rCur []).length + 1) + (4 * (r3.getD rBank []).length + 1) + 1) [] :=
      ProgExec.popEmpty h2Ok (ProgExec.seq hclrC hclrB)
    refine ⟨_, rFin, by rw [hr3B]; simp only [hdrop, encWordList, List.length_nil] at htD; omega,
      by simp [rFin, r3, hr2len, hr1len],
      by
        dsimp only [rFin, r3]; rw [getD_set_ne' hIB.symm, getD_set_ne' hIC.symm,
          h2oth rIdx hIB hIC hIOk hIT1 hIT2, h1I],
      by dsimp only [rFin, r3]; rw [getD_set_ne' hBT1, getD_set_ne' hCT1, h2T1],
      by dsimp only [rFin, r3]; rw [getD_set_ne' hBT2, getD_set_ne' hCT2, h2T2],
      ?_, fun i hi1 hi2 hi3 hi4 hi5 hi6 hi7 => ?_, ProgExec.seq hex1 (ProgExec.seq hexD hpop)⟩
    · simp only [hk, ↓reduceDIte]
      refine ⟨by dsimp only [rFin, r3]; rw [getD_set_ne' hBOk, getD_set_ne' hCOk, h2Ok],
        by
          dsimp only [rFin, r3]; rw [getD_set_ne' hBP, getD_set_ne' hPC.symm,
            h2oth rPfx hBP.symm hPC hPOk hPT1 hPT2, h1P, htake],
        by dsimp only [rFin, r3]; rw [getD_set_ne' hBC, getD_set_self' (by omega)],
        by dsimp only [rFin]; rw [getD_set_self' (by simp [r3]; omega)]⟩
    · dsimp only [rFin, r3]
      rw [getD_set_ne' hi2.symm, getD_set_ne' hi4.symm, h2oth i hi2 hi4 hi5 hi6 hi7,
        h1oth i hi1 hi2 hi3 hi4 hi5 hi6 hi7]

private def joinBankProg (rPfx rCur rOk rBank rT1 rT2 : Nat) : Prog :=
  .seq (.popBranch rOk (clearReg rCur)
      (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
      (.seq (encWordProg rCur rBank rT1) (clearReg rCur)))
    (.whileNonEmpty rPfx
      (.seq (decWordProg rPfx rCur rOk rT1 rT2)
        (.popBranch rOk (.seq (clearReg rPfx) (clearReg rCur))
          (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
          (.seq (encWordProg rCur rBank rT1) (clearReg rCur)))))

private theorem joinBankProg_queryFree (rPfx rCur rOk rBank rT1 rT2 : Nat) :
    (joinBankProg rPfx rCur rOk rBank rT1 rT2).IsQueryFree := by
  refine ⟨⟨clearReg_queryFree .., ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩,
    ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩⟩,
    decWordProg_queryFree .., ⟨clearReg_queryFree .., clearReg_queryFree ..⟩,
    ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩,
    ⟨encWordProg_queryFree .., clearReg_queryFree ..⟩⟩

private theorem joinBankProg_exec (A : Word → Bool) (rPfx rCur rOk rBank rT1 rT2 : Nat)
    (hPC : rPfx ≠ rCur) (hPOk : rPfx ≠ rOk) (hPB : rPfx ≠ rBank) (hPT1 : rPfx ≠ rT1) (hPT2 : rPfx ≠ rT2)
    (hCOk : rCur ≠ rOk) (hCB : rCur ≠ rBank) (hCT1 : rCur ≠ rT1) (hCT2 : rCur ≠ rT2)
    (hOkB : rOk ≠ rBank) (hOkT1 : rOk ≠ rT1) (hOkT2 : rOk ≠ rT2)
    (hBT1 : rBank ≠ rT1) (hBT2 : rBank ≠ rT2) (hT1T2 : rT1 ≠ rT2) :
    ∀ (pfx sfx : List Word) (cur : Word) (hasCur : Bool) (regs : List Word),
      rPfx < regs.length → rCur < regs.length → rOk < regs.length →
      rBank < regs.length → rT1 < regs.length → rT2 < regs.length →
      regs.getD rPfx [] = encWordList pfx → regs.getD rCur [] = cur →
      regs.getD rOk [] = (if hasCur then [true] else []) →
      regs.getD rBank [] = encWordList sfx →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t, t ≤ 20 * (encWordList pfx).length + 14 * cur.length + 10 ∧
        ProgExec A (joinBankProg rPfx rCur rOk rBank rT1 rT2) regs
          ((((regs.set rPfx []).set rCur []).set rOk []).set rBank
            (encWordList (pfx.reverse ++ (if hasCur then cur :: sfx else sfx)))) t [] := by
  have hloop : ∀ (pfx sfx : List Word) (regs : List Word),
      rPfx < regs.length → rCur < regs.length → rOk < regs.length →
      rBank < regs.length → rT1 < regs.length → rT2 < regs.length →
      regs.getD rPfx [] = encWordList pfx → regs.getD rCur [] = [] →
      regs.getD rOk [] = [] → regs.getD rBank [] = encWordList sfx →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] →
      ∃ t, t ≤ 20 * (encWordList pfx).length + 1 ∧
        ProgExec A (.whileNonEmpty rPfx
          (.seq (decWordProg rPfx rCur rOk rT1 rT2)
            (.popBranch rOk (.seq (clearReg rPfx) (clearReg rCur))
              (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
              (.seq (encWordProg rCur rBank rT1) (clearReg rCur))))) regs
          ((regs.set rPfx []).set rBank (encWordList (pfx.reverse ++ sfx))) t [] := by
    intro pfx; induction pfx with
    | nil =>
      intro sfx regs hltP _ _ hltB _ _ hP _ _ hB _ _
      have hPn : regs.getD rPfx [] = [] := hP
      have heq : (regs.set rPfx []).set rBank (encWordList ([].reverse ++ sfx)) = regs := by
        refine regs_eq_of_getD' (by simp) fun i => ?_
        simp only [List.reverse_nil, List.nil_append, getD_set_ite, List.length_set]
        by_cases hiB : i = rBank
        · subst hiB; simp only [hltB, and_self, ↓reduceIte]; exact hB.symm
        · by_cases hiP : i = rPfx
          · subst hiP; simp only [hiB, false_and, ↓reduceIte, hltP, and_self]; exact hPn.symm
          · simp [hiB, hiP]
      exact ⟨1, by omega, by rw [heq]; exact ProgExec.whileEmpty hPn⟩
    | cons hd tl ih =>
      intro sfx regs hltP hltC hltOk hltB hltT1 hltT2 hP hC hOk hB hT1 hT2
      have hlenP : (encWordList (hd :: tl)).length = 2 * hd.length + 2 + (encWordList tl).length :=
        encPair_length hd (encWordList tl)
      have hPne : regs.getD rPfx [] ≠ [] := by
        intro h0; rw [h0] at hP
        have := congrArg List.length hP; simp only [List.length_nil] at this; omega
      cases hPc : regs.getD rPfx [] with
      | nil => exact absurd hPc hPne
      | cons bp tp =>
      have hDec := decWordProg_exec A rPfx rCur rOk rT1 rT2 hPC hPOk hPT1 hPT2
        hCOk hCT1 hCT2 hOkT1 hOkT2 hT1T2 regs hltP hltC hltOk hltT1 hltT2 hC hOk hT1 hT2
      rw [hP, show decPair (encWordList (hd :: tl)) = some (hd, encWordList tl) from decPair_encPair _ _] at hDec
      obtain ⟨tD, htD, hexD⟩ := hDec
      let r1 := ((regs.set rPfx (encWordList tl)).set rCur hd).set rOk [true]
      have hr1Ok : r1.getD rOk [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hltOk])]
      let r2 := r1.set rOk []
      have henc := encWordProg_exec A rCur rBank rT1 hCB hCT1 hBT1 r2
        (by simp [r2, r1, hltC]) (by simp [r2, r1, hltB]) (by simp [r2, r1, hltT1])
        (by
          dsimp only [r2, r1]; rw [getD_set_ne' hOkT1, getD_set_ne' hOkT1, getD_set_ne' hCT1,
            getD_set_ne' hPT1, hT1])
      have hr2C : r2.getD rCur [] = hd := by
        dsimp only [r2, r1]; rw [getD_set_ne' hCOk.symm, getD_set_ne' hCOk.symm,
          getD_set_self' (by simp [hltC])]
      have hr2B : r2.getD rBank [] = encWordList sfx := by
        dsimp only [r2, r1]; rw [getD_set_ne' hOkB, getD_set_ne' hOkB, getD_set_ne' hCB,
          getD_set_ne' hPB, hB]
      rw [hr2C, hr2B, ← encWordList_cons] at henc
      let r3 := r2.set rBank (encWordList (hd :: sfx))
      have hclrC := clearReg_exec A rCur r3 (by simp [r3, r2, r1, hltC])
      have hr3C : r3.getD rCur [] = hd := by dsimp only [r3]; rw [getD_set_ne' hCB.symm, hr2C]
      let r4 := r3.set rCur []
      have hpop : ProgExec A (.popBranch rOk (.seq (clearReg rPfx) (clearReg rCur))
          (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
          (.seq (encWordProg rCur rBank rT1) (clearReg rCur))) r1 r4
          ((10 * hd.length + 4) + (4 * (r3.getD rCur []).length + 1) + 1) [] :=
        ProgExec.popTrue hr1Ok (ProgExec.seq henc hclrC)
      obtain ⟨tR, htR, hexR⟩ := ih (hd :: sfx) r4
        (by simp [r4, r3, r2, r1, hltP]) (by simp [r4, r3, r2, r1, hltC])
        (by simp [r4, r3, r2, r1, hltOk]) (by simp [r4, r3, r2, r1, hltB])
        (by simp [r4, r3, r2, r1, hltT1]) (by simp [r4, r3, r2, r1, hltT2])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hPC.symm, getD_set_ne' hPB.symm,
            getD_set_ne' hPOk.symm, getD_set_ne' hPOk.symm, getD_set_ne' hPC.symm, getD_set_self' hltP])
        (by dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hltC])])
        (by dsimp only [r4, r3]; rw [getD_set_ne' hCOk, getD_set_ne' hOkB.symm, getD_set_self' (by simp [r1, hltOk])])
        (by dsimp only [r4]; rw [getD_set_ne' hCB, getD_set_self' (by simp [r2, r1, hltB])])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hCT1, getD_set_ne' hBT1, getD_set_ne' hOkT1,
            getD_set_ne' hOkT1, getD_set_ne' hCT1, getD_set_ne' hPT1, hT1])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hCT2, getD_set_ne' hBT2, getD_set_ne' hOkT2,
            getD_set_ne' hOkT2, getD_set_ne' hCT2, getD_set_ne' hPT2, hT2])
      have hfin : (r4.set rPfx []).set rBank (encWordList (tl.reverse ++ hd :: sfx)) =
          (regs.set rPfx []).set rBank (encWordList ((hd :: tl).reverse ++ sfx)) := by
        refine regs_eq_of_getD' (by simp [r4, r3, r2, r1]) fun i => ?_
        simp only [r4, r3, r2, r1, List.reverse_cons, List.append_assoc, List.singleton_append,
          getD_set_ite, List.length_set]
        by_cases hiB : i = rBank
        · subst hiB; simp [hltB]
        · by_cases hiP : i = rPfx
          · subst hiP; simp [hiB, hltP]
          · by_cases hiC : i = rCur
            · subst hiC; simp only [hiB, hiP, false_and, ↓reduceIte, hltC, and_self]; exact hC.symm
            · by_cases hiOk : i = rOk
              · subst hiOk; simp only [hiB, hiP, hiC, false_and, ↓reduceIte, hltOk, and_self]; exact hOk.symm
              · simp [hiB, hiP, hiC, hiOk]
      rw [hfin] at hexR
      exact ⟨_, by rw [hr3C]; omega,
        ProgExec.whileStep hltP hPc (ProgExec.seq hexD hpop) hexR⟩
  intro pfx sfx cur hasCur regs hltP hltC hltOk hltB hltT1 hltT2 hP hC hOk hB hT1 hT2
  cases hasCur with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    have hclrC := clearReg_exec A rCur regs hltC
    let r1 := regs.set rCur []
    have hpop : ProgExec A (.popBranch rOk (clearReg rCur)
        (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
        (.seq (encWordProg rCur rBank rT1) (clearReg rCur))) regs r1 (4 * cur.length + 1 + 1) [] := by
      rw [← hC]; exact ProgExec.popEmpty hOk hclrC
    obtain ⟨tL, htL, hexL⟩ := hloop pfx sfx r1 (by simp [r1, hltP]) (by simp [r1, hltC])
      (by simp [r1, hltOk]) (by simp [r1, hltB]) (by simp [r1, hltT1]) (by simp [r1, hltT2])
      (by dsimp only [r1]; rw [getD_set_ne' hPC.symm, hP])
      (by dsimp only [r1]; rw [getD_set_self' hltC])
      (by dsimp only [r1]; rw [getD_set_ne' hCOk, hOk])
      (by dsimp only [r1]; rw [getD_set_ne' hCB, hB])
      (by dsimp only [r1]; rw [getD_set_ne' hCT1, hT1])
      (by dsimp only [r1]; rw [getD_set_ne' hCT2, hT2])
    have hfin : (r1.set rPfx []).set rBank (encWordList (pfx.reverse ++ sfx)) =
        (((regs.set rPfx []).set rCur []).set rOk []).set rBank (encWordList (pfx.reverse ++ sfx)) := by
      refine regs_eq_of_getD' (by simp [r1]) fun i => ?_
      simp only [r1, getD_set_ite, List.length_set]
      by_cases hiB : i = rBank
      · subst hiB; simp [hltB]
      · by_cases hiOk : i = rOk
        · subst hiOk; simp only [hiB, false_and, ↓reduceIte, hltOk, and_self, hPOk.symm, hCOk.symm]; exact hOk
        · by_cases hiC : i = rCur
          · subst hiC; simp [hiB, hiOk, hltC, hPC.symm]
          · by_cases hiP : i = rPfx
            · subst hiP; simp [hiB, hiOk, hiC, hltP]
            · simp [hiB, hiOk, hiC, hiP]
    rw [hfin] at hexL
    exact ⟨_, by omega, ProgExec.seq hpop hexL⟩
  | true =>
    simp only [↓reduceIte] at hOk ⊢
    let r1 := regs.set rOk []
    have henc := encWordProg_exec A rCur rBank rT1 hCB hCT1 hBT1 r1
      (by simp [r1, hltC]) (by simp [r1, hltB]) (by simp [r1, hltT1])
      (by dsimp only [r1]; rw [getD_set_ne' hOkT1, hT1])
    have hr1C : r1.getD rCur [] = cur := by dsimp only [r1]; rw [getD_set_ne' hCOk.symm, hC]
    have hr1B : r1.getD rBank [] = encWordList sfx := by dsimp only [r1]; rw [getD_set_ne' hOkB, hB]
    rw [hr1C, hr1B, ← encWordList_cons] at henc
    let r2 := r1.set rBank (encWordList (cur :: sfx))
    have hclrC := clearReg_exec A rCur r2 (by simp [r2, r1, hltC])
    have hr2C : r2.getD rCur [] = cur := by dsimp only [r2]; rw [getD_set_ne' hCB.symm, hr1C]
    let r3 := r2.set rCur []
    have hpop : ProgExec A (.popBranch rOk (clearReg rCur)
        (.seq (encWordProg rCur rBank rT1) (clearReg rCur))
        (.seq (encWordProg rCur rBank rT1) (clearReg rCur))) regs r3
        ((10 * cur.length + 4) + (4 * (r2.getD rCur []).length + 1) + 1) [] :=
      ProgExec.popTrue hOk (ProgExec.seq henc hclrC)
    obtain ⟨tL, htL, hexL⟩ := hloop pfx (cur :: sfx) r3
      (by simp [r3, r2, r1, hltP]) (by simp [r3, r2, r1, hltC])
      (by simp [r3, r2, r1, hltOk]) (by simp [r3, r2, r1, hltB])
      (by simp [r3, r2, r1, hltT1]) (by simp [r3, r2, r1, hltT2])
      (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hPC.symm, getD_set_ne' hPB.symm, getD_set_ne' hPOk.symm, hP])
      (by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hltC])])
      (by dsimp only [r3, r2]; rw [getD_set_ne' hCOk, getD_set_ne' hOkB.symm, getD_set_self' hltOk])
      (by dsimp only [r3]; rw [getD_set_ne' hCB, getD_set_self' (by simp [r1, hltB])])
      (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hCT1, getD_set_ne' hBT1, getD_set_ne' hOkT1, hT1])
      (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hCT2, getD_set_ne' hBT2, getD_set_ne' hOkT2, hT2])
    have hfin : (r3.set rPfx []).set rBank (encWordList (pfx.reverse ++ cur :: sfx)) =
        (((regs.set rPfx []).set rCur []).set rOk []).set rBank (encWordList (pfx.reverse ++ cur :: sfx)) := by
      refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
      simp only [r3, r2, r1, getD_set_ite, List.length_set]
      by_cases hiB : i = rBank
      · subst hiB; simp [hltB]
      · by_cases hiOk : i = rOk
        · subst hiOk; simp [hiB, hltOk, hPOk.symm, hCOk.symm]
        · by_cases hiC : i = rCur
          · subst hiC; simp [hiB, hiOk, hltC, hPC.symm]
          · by_cases hiP : i = rPfx
            · subst hiP; simp [hiB, hiOk, hiC, hltP]
            · simp [hiB, hiOk, hiC, hiP]
    rw [hfin] at hexL
    exact ⟨_, by rw [hr2C]; omega, ProgExec.seq hpop hexL⟩

private theorem take_append_cons_drop_eq_set {α : Type} (l : List α) (k : Nat) (x : α)
    (hk : k < l.length) : l.take k ++ x :: l.drop (k + 1) = l.set k x := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (ih k (by omega))

private theorem encWordList_reverse_length (ws : List Word) :
    (encWordList ws.reverse).length = (encWordList ws).length := by
  simp only [encWordList_length, totalBits', List.map_reverse, List.sum_reverse, List.length_reverse]

private theorem encWordList_take_length_le (ws : List Word) (k : Nat) :
    (encWordList (ws.take k)).length ≤ (encWordList ws).length := by
  induction ws generalizing k with
  | nil => simp
  | cons w tl ih =>
    cases k with
    | zero => simp [encWordList]
    | succ k =>
      simp only [List.take_succ_cons, encWordList, encPair_length]
      have h := ih k; omega

private theorem totalBits'_set_cons_le (regs : List Word) (r : Nat) (b : Bool) :
    totalBits' (regs.set r (b :: regs.getD r [])) ≤ totalBits' regs + 1 := by
  induction regs generalizing r with
  | nil => simp [totalBits']
  | cons a tl ih =>
    cases r with
    | zero => simp [totalBits']; omega
    | succ r =>
      have h := ih r
      simp only [List.set_cons_succ, List.getD_cons_succ, totalBits', List.map_cons,
        List.sum_cons] at h ⊢
      omega

private theorem totalBits'_set_tail_le (regs : List Word) (r : Nat) (b : Bool) (rest : Word)
    (hget : regs.getD r [] = b :: rest) :
    totalBits' (regs.set r rest) ≤ totalBits' regs := by
  induction regs generalizing r with
  | nil => simp [totalBits']
  | cons a tl ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at hget
      subst hget; simp [totalBits']
    | succ r =>
      simp only [List.getD_cons_succ] at hget
      have h := ih r hget
      simp only [List.set_cons_succ, totalBits', List.map_cons, List.sum_cons] at h ⊢
      omega

private def ifOk (rOk : Nat) (onErr onOk : Prog) : Prog :=
  .popBranch rOk onErr onOk onOk

private def univPushStepProg (b : Bool) : Prog :=
  .seq (decWordProg 7 8 11 12 13)
    (ifOk 11
      (.seq (clearReg 7) (.seq (clearReg 8) (.push 16 true)))
      (.seq (clearReg 3) (.seq (revMove 7 3)
        (.seq (splitBankProg 8 2 9 10 11 12 13)
          (.seq (ifOk 11 .skip (.seq (.push 10 b) (.push 11 true)))
            (joinBankProg 9 10 11 2 12 13))))))

private theorem univPushStepProg_queryFree (b : Bool) : (univPushStepProg b).IsQueryFree := by
  refine ⟨decWordProg_queryFree .., ⟨clearReg_queryFree .., clearReg_queryFree .., trivial⟩,
    ⟨clearReg_queryFree .., revMove_queryFree .., splitBankProg_queryFree ..,
      ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, joinBankProg_queryFree ..⟩,
    ⟨clearReg_queryFree .., revMove_queryFree .., splitBankProg_queryFree ..,
      ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, joinBankProg_queryFree ..⟩⟩

private def univPopBodyProg : Prog :=
  .seq (clearReg 3) (.seq (splitBankProg 8 2 9 10 11 12 13)
    (ifOk 11
      (.seq (revMove 14 3) (.seq (clearReg 15) (.seq (clearReg 7)
        (joinBankProg 9 10 11 2 12 13))))
      (.seq (.popBranch 10
        (.seq (revMove 14 3) (.seq (clearReg 15) (clearReg 7)))
        (.seq (revMove 15 3) (.seq (clearReg 14) (clearReg 7)))
        (.seq (revMove 7 3) (.seq (clearReg 14) (clearReg 15))))
        (.seq (.push 11 true) (joinBankProg 9 10 11 2 12 13)))))

private theorem univPopBodyProg_queryFree : univPopBodyProg.IsQueryFree := by
  refine ⟨clearReg_queryFree .., splitBankProg_queryFree ..,
    ⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree .., joinBankProg_queryFree ..⟩,
    ⟨⟨⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩,
      ⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩,
      ⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩⟩,
      trivial, joinBankProg_queryFree ..⟩,
    ⟨⟨⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩,
      ⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩,
      ⟨revMove_queryFree .., clearReg_queryFree .., clearReg_queryFree ..⟩⟩,
      trivial, joinBankProg_queryFree ..⟩⟩

private def univPopStepProg : Prog :=
  .seq (decWordProg 7 8 11 12 13)
    (ifOk 11
      (.seq (clearReg 7) (.seq (clearReg 8) (.push 16 true)))
      (.seq (decWordProg 7 14 11 12 13)
        (ifOk 11
          (.seq (clearReg 7) (.seq (clearReg 8) (.seq (clearReg 14) (.push 16 true))))
          (.seq (decWordProg 7 15 11 12 13)
            (ifOk 11
              (.seq (clearReg 7) (.seq (clearReg 8) (.seq (clearReg 14)
                (.seq (clearReg 15) (.push 16 true)))))
              univPopBodyProg)))))

private theorem univPopStepProg_queryFree : univPopStepProg.IsQueryFree := by
  have h3 : (ifOk 11 (.seq (clearReg 7) (.seq (clearReg 8) (.seq (clearReg 14)
      (.seq (clearReg 15) (.push 16 true))))) univPopBodyProg).IsQueryFree :=
    ⟨⟨clearReg_queryFree .., clearReg_queryFree .., clearReg_queryFree .., clearReg_queryFree .., trivial⟩,
      univPopBodyProg_queryFree, univPopBodyProg_queryFree⟩
  have h2 : (ifOk 11 (.seq (clearReg 7) (.seq (clearReg 8) (.seq (clearReg 14) (.push 16 true))))
      (.seq (decWordProg 7 15 11 12 13) _)).IsQueryFree :=
    ⟨⟨clearReg_queryFree .., clearReg_queryFree .., clearReg_queryFree .., trivial⟩,
      ⟨decWordProg_queryFree .., h3⟩, ⟨decWordProg_queryFree .., h3⟩⟩
  exact ⟨decWordProg_queryFree .., ⟨clearReg_queryFree .., clearReg_queryFree .., trivial⟩,
    ⟨decWordProg_queryFree .., h2⟩, ⟨decWordProg_queryFree .., h2⟩⟩

private def univDispatchProg : Prog :=
  .popBranch 7 (.push 16 true)
    (.popBranch 7 (.push 16 true)
      (.seq (clearReg 7) (.push 16 true))
      (.seq (clearReg 7) (.seq (.push 16 true) (.push 5 true))))
    (.popBranch 7 (.push 16 true)
      (.seq (clearReg 3) (revMove 7 3))
      (.popBranch 7 (.push 16 true)
        (.popBranch 7 (.push 16 true) (univPushStepProg false) (univPushStepProg true))
        univPopStepProg))

private theorem univDispatchProg_queryFree : univDispatchProg.IsQueryFree := by
  refine ⟨trivial,
    ⟨trivial, ⟨clearReg_queryFree .., trivial⟩, ⟨clearReg_queryFree .., trivial, trivial⟩⟩,
    ⟨trivial, ⟨clearReg_queryFree .., revMove_queryFree ..⟩,
      ⟨trivial, ⟨trivial, univPushStepProg_queryFree false, univPushStepProg_queryFree true⟩,
        univPopStepProg_queryFree⟩⟩⟩

private def univStepProg : Prog :=
  .seq (copyAppend 1 6 12)
    (.seq (copyAppend 3 8 12)
      (.seq (nthWordProg 8 6 7 11 12 13)
        (.seq (clearReg 6)
          (ifOk 11 (.seq (clearReg 7) (.push 16 true)) univDispatchProg))))

private theorem univStepProg_queryFree : univStepProg.IsQueryFree := by
  exact ⟨copyAppend_queryFree .., copyAppend_queryFree .., nthWordProg_queryFree ..,
    clearReg_queryFree .., ⟨clearReg_queryFree .., trivial⟩, univDispatchProg_queryFree,
    univDispatchProg_queryFree⟩

private def UnivClean (regs : List Word) : Prop :=
  regs.length = 17 ∧
  regs.getD 6 [] = [] ∧ regs.getD 7 [] = [] ∧ regs.getD 8 [] = [] ∧
  regs.getD 9 [] = [] ∧ regs.getD 10 [] = [] ∧ regs.getD 11 [] = [] ∧
  regs.getD 12 [] = [] ∧ regs.getD 13 [] = [] ∧ regs.getD 14 [] = [] ∧ regs.getD 15 [] = []

private theorem univPushStepProg_exec (A : Word → Bool) (b : Bool) (rest : Word)
    (bank : List Word) (regs : List Word) (hL : regs.length = 17)
    (h2 : regs.getD 2 [] = encWordList bank) (h5 : regs.getD 5 [] = [])
    (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = rest) (h8 : regs.getD 8 [] = [])
    (h9 : regs.getD 9 [] = []) (h10 : regs.getD 10 [] = []) (h11 : regs.getD 11 [] = [])
    (h12 : regs.getD 12 [] = []) (h13 : regs.getD 13 [] = []) (h14 : regs.getD 14 [] = [])
    (h15 : regs.getD 15 [] = []) (h16 : regs.getD 16 [] = []) :
    match decPair rest with
    | none =>
      ∃ t rFin, t ≤ 80 * rest.length + 160 ∧ UnivClean rFin ∧
        rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [true] ∧
        ProgExec A (univPushStepProg b) regs rFin t []
    | some (rw, nw) =>
      ∃ t rFin, t ≤ 200 * rest.length + 140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 250 ∧
        UnivClean rFin ∧
        rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 2 [] = encWordList (bank.set rw.length (b :: bank.getD rw.length [])) ∧
        (rFin.getD 3 []).length = nw.length ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
        ProgExec A (univPushStepProg b) regs rFin t [] := by
  have hDec := decWordProg_exec A 7 8 11 12 13 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) regs
    (by omega) (by omega) (by omega) (by omega) (by omega) h8 h11 h12 h13
  rw [h7] at hDec
  cases hdp : decPair rest with
  | none =>
    simp only [hdp] at hDec
    obtain ⟨tD, r1, htD, hr1len, h1Ok, h1T1, h1T2, h1oth, hexD⟩ := hDec
    have h7len : (r1.getD 7 []).length ≤ rest.length + tD := by
      have h := progExec_reg_length_le hexD 7; rwa [h7] at h
    have h8len : (r1.getD 8 []).length ≤ tD := by
      have h := progExec_reg_length_le hexD 8; rw [h8] at h; simpa using h
    have hclr7 := clearReg_exec A 7 r1 (by omega)
    let r2 := r1.set 7 []
    have hclr8 := clearReg_exec A 8 r2 (by simp [r2]; omega)
    have hr2_8 : r2.getD 8 [] = r1.getD 8 [] := by dsimp only [r2]; rw [getD_set_ne' (by omega)]
    let r3 := r2.set 8 []
    have hpu := ProgExec.push (A := A) 16 true r3
    have hr3_16 : r3.getD 16 [] = [] := by
      dsimp only [r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 16 (by omega) (by omega) (by omega) (by omega) (by omega), h16]
    rw [hr3_16] at hpu
    let rFin := r3.set 16 [true]
    refine ⟨_, rFin, by rw [hr2_8]; omega, ⟨by simp [rFin, r3, r2, hr1len, hL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ProgExec.seq hexD (ProgExec.popEmpty h1Ok (ProgExec.seq hclr7 (ProgExec.seq hclr8 hpu)))⟩
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 6 (by omega) (by omega) (by omega) (by omega) (by omega), h6]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by omega)]
    · dsimp only [rFin, r3]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r2]; omega)]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 9 (by omega) (by omega) (by omega) (by omega) (by omega), h9]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), h1Ok]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), h1T1]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), h1T2]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 14 (by omega) (by omega) (by omega) (by omega) (by omega), h14]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 15 (by omega) (by omega) (by omega) (by omega) (by omega), h15]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 4 (by omega) (by omega) (by omega) (by omega) (by omega)]
    · dsimp only [rFin, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), h5]
    · dsimp only [rFin]; rw [getD_set_self' (by simp [r3, r2]; omega)]
  | some p =>
    rcases p with ⟨rw, nw⟩
    simp only [hdp] at hDec
    obtain ⟨tD, htD, hexD⟩ := hDec
    have hrest : rest.length = 2 * rw.length + 2 + nw.length := by
      have heq := (decPair_eq_some_iff rest rw nw).mp hdp; rw [heq, encPair_length]
    let r1 := ((regs.set 7 nw).set 8 rw).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hL])]
    let r2 := r1.set 11 []
    have hclr3 := clearReg_exec A 3 r2 (by simp [r2, r1, hL])
    have hr2_3 : r2.getD 3 [] = regs.getD 3 [] := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega)]
    let r3 := r2.set 3 []
    have hmv := revMove_exec A 7 3 (by omega) r3 (by simp [r3, r2, r1, hL]) (by simp [r3, r2, r1, hL])
    have hr3_7 : r3.getD 7 [] = nw := by
      dsimp only [r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by omega)]
    have hr3_3 : r3.getD 3 [] = [] := by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hL])]
    rw [hr3_7, hr3_3, List.append_nil] at hmv
    let r4 := (r3.set 7 []).set 3 nw.reverse
    obtain ⟨tS, r5, htS, hr5len, h5_8, h5_12, h5_13, h5cond, h5oth, hexS⟩ :=
      splitBankProg_exec A 8 2 9 10 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rw.length bank r4
        (by simp [r4, r3, r2, r1, hL]) (by simp [r4, r3, r2, r1, hL]) (by simp [r4, r3, r2, r1, hL])
        (by simp [r4, r3, r2, r1, hL]) (by simp [r4, r3, r2, r1, hL]) (by simp [r4, r3, r2, r1, hL])
        (by simp [r4, r3, r2, r1, hL])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_self' (by simp [hL])])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), h2])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), h9])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), h10])
        (by
          dsimp only [r4, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_self' (by simp [r1, hL])])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), h12])
        (by
          dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), h13])
    have hr4len : r4.length = 17 := by simp [r4, r3, r2, r1, hL]
    have hr5_17 : r5.length = 17 := hr5len.trans hr4len
    by_cases hlt : rw.length < bank.length
    · simp only [hlt, ↓reduceDIte] at h5cond
      obtain ⟨h5Ok, h5Pfx, h5Cur, h5B⟩ := h5cond
      let r6 := r5.set 11 []
      let r7 := r6.set 10 (b :: bank[rw.length])
      have hpu10 : ProgExec A (.push 10 b) r6 r7 1 [] := by
        have h := ProgExec.push (A := A) 10 b r6
        have hr6_10 : r6.getD 10 [] = bank[rw.length] := by
          dsimp only [r6]; rw [getD_set_ne' (by omega), h5Cur]
        rwa [hr6_10] at h
      let r8 := r7.set 11 [true]
      have hpu11 : ProgExec A (.push 11 true) r7 r8 1 [] := by
        have h := ProgExec.push (A := A) 11 true r7
        have hr7_11 : r7.getD 11 [] = [] := by
          dsimp only [r7, r6]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]
        rwa [hr7_11] at h
      have hpushB : ProgExec A (ifOk 11 .skip (.seq (.push 10 b) (.push 11 true))) r5 r8 3 [] :=
        ProgExec.popTrue h5Ok (ProgExec.seq hpu10 hpu11)
      have hr8o : ∀ j, j ≠ 10 → j ≠ 11 → r8.getD j [] = r5.getD j [] := by
        intro j h10' h11'; dsimp only [r8, r7, r6]
        rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega)]
      obtain ⟨tJ, htJ, hexJ⟩ := joinBankProg_exec A 9 10 11 2 12 13 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (bank.take rw.length).reverse
        (bank.drop (rw.length + 1)) (b :: bank[rw.length]) true r8
        (by simp [r8, r7, r6, hr5_17]) (by simp [r8, r7, r6, hr5_17])
        (by simp [r8, r7, r6, hr5_17]) (by simp [r8, r7, r6, hr5_17])
        (by simp [r8, r7, r6, hr5_17]) (by simp [r8, r7, r6, hr5_17])
        (by rw [hr8o 9 (by omega) (by omega), h5Pfx])
        (by dsimp only [r8, r7]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r6, hr5_17])])
        (by dsimp only [r8]; rw [getD_set_self' (by simp [r7, r6, hr5_17])]; rfl)
        (by rw [hr8o 2 (by omega) (by omega), h5B])
        (by rw [hr8o 12 (by omega) (by omega), h5_12])
        (by rw [hr8o 13 (by omega) (by omega), h5_13])
      have hpfxLen : (encWordList (bank.take rw.length).reverse).length ≤ (encWordList bank).length := by
        rw [encWordList_reverse_length]; exact encWordList_take_length_le bank rw.length
      have hcurLen : bank[rw.length].length ≤ (encWordList bank).length := by
        have hm : bank[rw.length] ∈ decWordList (encWordList bank) := by
          rw [decWordList_encWordList]; exact List.getElem_mem hlt
        exact decWordList_mem_length_le hm
      let rFin := (((r8.set 9 []).set 10 []).set 11 []).set 2
        (encWordList ((bank.take rw.length).reverse.reverse ++
          (b :: bank[rw.length]) :: bank.drop (rw.length + 1)))
      have hbankEq : (bank.take rw.length).reverse.reverse ++
          (b :: bank[rw.length]) :: bank.drop (rw.length + 1) =
          bank.set rw.length (b :: bank.getD rw.length []) := by
        have hbg : bank.getD rw.length [] = bank[rw.length] := by
          simp [List.getD_eq_getElem?_getD, hlt]
        rw [List.reverse_reverse, hbg]
        exact take_append_cons_drop_eq_set bank rw.length (b :: bank[rw.length]) hlt
      have hrFo : ∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → rFin.getD j [] = r5.getD j [] := by
        intro j h2' h9' h10' h11'; dsimp only [rFin]
        rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
          getD_set_ne' (by omega), hr8o j h10' h11']
      have hr4o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 8 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
          r4.getD j [] = regs.getD j [] := by
        intro j h3' h7' h8' h11' h12' h13'; dsimp only [r4, r3, r2, r1]
        simp only [getD_set_ite, List.length_set, hL, h3', h7', h8', h11', false_and, ↓reduceIte]
      have hrFoth : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
          j ≠ 13 → rFin.getD j [] = regs.getD j [] := by
        intro j h2' h3' h7' h8' h9' h10' h11' h12' h13'
        rw [hrFo j h2' h9' h10' h11', h5oth j h8' h2' h9' h10' h11' h12' h13',
          hr4o j h3' h7' h8' h11' h12' h13']
      refine ⟨_, rFin, by rw [hr2_3]; simp only [List.length_cons] at htJ; omega,
        ⟨by simp [rFin, r8, r7, r6, hr5_17],
          by rw [hrFoth 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h6],
          by rw [hrFo 7 (by omega) (by omega) (by omega) (by omega),
              h5oth 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
             dsimp only [r4]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r3, r2, r1, hL])],
          by rw [hrFo 8 (by omega) (by omega) (by omega) (by omega), h5_8],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, r8, r7, r6, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, r8, r7, r6, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, r8, r7, r6, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega), h5_12],
          by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega), h5_13],
          by rw [hrFoth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h14],
          by rw [hrFoth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h15]⟩,
        by exact hrFoth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega),
        by exact hrFoth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega),
        by dsimp only [rFin]; rw [getD_set_self' (by simp [r8, r7, r6, hr5_17]), hbankEq],
        by rw [hrFo 3 (by omega) (by omega) (by omega) (by omega),
            h5oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
           dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hL]), List.length_reverse],
        by rw [hrFoth 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega), h5],
        by rw [hrFoth 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega), h16],
        ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hclr3 (ProgExec.seq hmv
          (ProgExec.seq hexS (ProgExec.seq hpushB hexJ)))))⟩
    · simp only [hlt, ↓reduceDIte] at h5cond
      obtain ⟨h5Ok, h5Pfx, h5Cur, h5B⟩ := h5cond
      have hpushB : ProgExec A (ifOk 11 .skip (.seq (.push 10 b) (.push 11 true))) r5 r5 2 [] :=
        ProgExec.popEmpty h5Ok (ProgExec.skip r5)
      obtain ⟨tJ, htJ, hexJ⟩ := joinBankProg_exec A 9 10 11 2 12 13 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) bank.reverse [] [] false r5
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h5Pfx h5Cur (by exact h5Ok) (by exact h5B) h5_12 h5_13
      have hbankEq : bank.reverse.reverse ++ [] = bank.set rw.length (b :: bank.getD rw.length []) := by
        rw [List.reverse_reverse, List.append_nil, List.set_eq_of_length_le (Nat.le_of_not_lt hlt)]
      let rFin := (((r5.set 9 []).set 10 []).set 11 []).set 2 (encWordList (bank.reverse.reverse ++ []))
      have hrFo : ∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → rFin.getD j [] = r5.getD j [] := by
        intro j h2' h9' h10' h11'; dsimp only [rFin]
        rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
          getD_set_ne' (by omega)]
      have hr4o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 8 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
          r4.getD j [] = regs.getD j [] := by
        intro j h3' h7' h8' h11' h12' h13'; dsimp only [r4, r3, r2, r1]
        simp only [getD_set_ite, List.length_set, hL, h3', h7', h8', h11', false_and, ↓reduceIte]
      have hrFoth : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
          j ≠ 13 → rFin.getD j [] = regs.getD j [] := by
        intro j h2' h3' h7' h8' h9' h10' h11' h12' h13'
        rw [hrFo j h2' h9' h10' h11', h5oth j h8' h2' h9' h10' h11' h12' h13',
          hr4o j h3' h7' h8' h11' h12' h13']
      refine ⟨_, rFin,
        by rw [hr2_3]; rw [encWordList_reverse_length] at htJ; simp only [List.length_nil] at htJ; omega,
        ⟨by simp [rFin, hr5_17],
          by rw [hrFoth 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h6],
          by rw [hrFo 7 (by omega) (by omega) (by omega) (by omega),
              h5oth 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
             dsimp only [r4]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r3, r2, r1, hL])],
          by rw [hrFo 8 (by omega) (by omega) (by omega) (by omega), h5_8],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by dsimp only [rFin]; simp only [getD_set_ite, List.length_set, hr5_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte],
          by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega), h5_12],
          by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega), h5_13],
          by rw [hrFoth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h14],
          by rw [hrFoth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega), h15]⟩,
        by exact hrFoth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega),
        by exact hrFoth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega),
        by dsimp only [rFin]; rw [getD_set_self' (by simp [hr5_17]), hbankEq],
        by rw [hrFo 3 (by omega) (by omega) (by omega) (by omega),
            h5oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
           dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hL]), List.length_reverse],
        by rw [hrFoth 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega), h5],
        by rw [hrFoth 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega), h16],
        ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hclr3 (ProgExec.seq hmv
          (ProgExec.seq hexS (ProgExec.seq hpushB hexJ)))))⟩

private theorem univPopBodyProg_exec (A : Word → Bool) (rw ew fw tw : Word) (bank : List Word)
    (regs : List Word) (hL : regs.length = 17)
    (h2 : regs.getD 2 [] = encWordList bank) (h5 : regs.getD 5 [] = [])
    (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = tw) (h8 : regs.getD 8 [] = rw)
    (h9 : regs.getD 9 [] = []) (h10 : regs.getD 10 [] = []) (h11 : regs.getD 11 [] = [])
    (h12 : regs.getD 12 [] = []) (h13 : regs.getD 13 [] = []) (h14 : regs.getD 14 [] = ew)
    (h15 : regs.getD 15 [] = fw) (h16 : regs.getD 16 [] = []) :
    ∃ t rFin pc' bank',
      t ≤ 200 * (rw.length + ew.length + fw.length + tw.length) +
        140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 250 ∧
      UnivClean rFin ∧
      rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
      rFin.getD 2 [] = encWordList bank' ∧ (rFin.getD 3 []).length = pc' ∧
      rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
      (match bank.getD rw.length [] with
       | [] => pc' = ew.length ∧ bank' = bank
       | false :: rest => pc' = fw.length ∧ bank' = bank.set rw.length rest
       | true :: rest => pc' = tw.length ∧ bank' = bank.set rw.length rest) ∧
      ProgExec A univPopBodyProg regs rFin t [] := by
  have hclr3 := clearReg_exec A 3 regs (by omega)
  let r1 := regs.set 3 []
  obtain ⟨tS, r2, htS, hr2len, h2_8, h2_12, h2_13, h2cond, h2oth, hexS⟩ :=
    splitBankProg_exec A 8 2 9 10 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rw.length bank r1
      (by simp [r1, hL]) (by simp [r1, hL]) (by simp [r1, hL]) (by simp [r1, hL])
      (by simp [r1, hL]) (by simp [r1, hL]) (by simp [r1, hL])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h8])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h2])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h9])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h10])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h11])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h12])
      (by dsimp only [r1]; rw [getD_set_ne' (by omega), h13])
  have hr2_17 : r2.length = 17 := by simp [hr2len, r1, hL]
  have hr2_3 : r2.getD 3 [] = [] := by
    rw [h2oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_self' (by omega)]
  have hr2_7 : r2.getD 7 [] = tw := by
    rw [h2oth 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h7]
  have hr2_14 : r2.getD 14 [] = ew := by
    rw [h2oth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h14]
  have hr2_15 : r2.getD 15 [] = fw := by
    rw [h2oth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h15]
  have hr2_1 : r2.getD 1 [] = regs.getD 1 [] := by
    rw [h2oth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega)]
  have hr2_4 : r2.getD 4 [] = regs.getD 4 [] := by
    rw [h2oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega)]
  have hr2_5 : r2.getD 5 [] = [] := by
    rw [h2oth 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h5]
  have hr2_6 : r2.getD 6 [] = [] := by
    rw [h2oth 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h6]
  have hr2_16 : r2.getD 16 [] = [] := by
    rw [h2oth 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [r1]; rw [getD_set_ne' (by omega), h16]
  by_cases hlt : rw.length < bank.length
  · simp only [hlt, ↓reduceDIte] at h2cond
    obtain ⟨h2Ok, h2Pfx, h2Cur, h2B⟩ := h2cond
    have hcurLen : bank[rw.length].length ≤ (encWordList bank).length := by
      have hm : bank[rw.length] ∈ decWordList (encWordList bank) := by
        rw [decWordList_encWordList]; exact List.getElem_mem hlt
      exact decWordList_mem_length_le hm
    have hpfxLen : (encWordList (bank.take rw.length).reverse).length ≤ (encWordList bank).length := by
      rw [encWordList_reverse_length]; exact encWordList_take_length_le bank rw.length
    have hgetB : bank.getD rw.length [] = bank[rw.length] := by simp [List.getD_eq_getElem?_getD, hlt]
    let r3 := r2.set 11 []
    have hpop10 : ∃ (tP : Nat) (r4 : List Word) (pc' : Nat) (cur' : Word),
        tP ≤ 4 * (ew.length + fw.length + tw.length) + 10 ∧ r4.length = 17 ∧
        cur'.length ≤ bank[rw.length].length ∧
        r4.getD 1 [] = regs.getD 1 [] ∧ r4.getD 2 [] = encWordList (bank.drop (rw.length + 1)) ∧
        (r4.getD 3 []).length = pc' ∧ r4.getD 4 [] = regs.getD 4 [] ∧ r4.getD 5 [] = [] ∧
        r4.getD 6 [] = [] ∧ r4.getD 7 [] = [] ∧ r4.getD 8 [] = [] ∧
        r4.getD 9 [] = encWordList (bank.take rw.length).reverse ∧ r4.getD 10 [] = cur' ∧
        r4.getD 11 [] = [] ∧ r4.getD 12 [] = [] ∧ r4.getD 13 [] = [] ∧
        r4.getD 14 [] = [] ∧ r4.getD 15 [] = [] ∧ r4.getD 16 [] = [] ∧
        (match bank[rw.length] with
         | [] => pc' = ew.length ∧ cur' = []
         | false :: rest => pc' = fw.length ∧ cur' = rest
         | true :: rest => pc' = tw.length ∧ cur' = rest) ∧
        ProgExec A (.popBranch 10
          (.seq (revMove 14 3) (.seq (clearReg 15) (clearReg 7)))
          (.seq (revMove 15 3) (.seq (clearReg 14) (clearReg 7)))
          (.seq (revMove 7 3) (.seq (clearReg 14) (clearReg 15)))) r3 r4 tP [] := by
      have hr3_10 : r3.getD 10 [] = bank[rw.length] := by
        dsimp only [r3]; rw [getD_set_ne' (by omega), h2Cur]
      cases hbk : bank[rw.length] with
      | nil =>
        rw [hbk] at hr3_10
        have hmv := revMove_exec A 14 3 (by omega) r3 (by simp [r3, hr2_17]) (by simp [r3, hr2_17])
        rw [show r3.getD 14 [] = ew by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_14],
          show r3.getD 3 [] = [] by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_3],
          List.append_nil] at hmv
        let rA := (r3.set 14 []).set 3 ew.reverse
        have hclr15 := clearReg_exec A 15 rA (by simp [rA, r3, hr2_17])
        have hrA15 : rA.getD 15 [] = fw := by
          dsimp only [rA, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
            Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_15
        let rB := rA.set 15 []
        have hclr7 := clearReg_exec A 7 rB (by simp [rB, rA, r3, hr2_17])
        have hrB7 : rB.getD 7 [] = tw := by
          dsimp only [rB, rA, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
            Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_7
        let r4 := rB.set 7 []
        have hr4o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 11 → j ≠ 14 → j ≠ 15 → r4.getD j [] = r2.getD j [] := by
          intro j h3' h7' h11' h14' h15'; dsimp only [r4, rB, rA, r3]
          simp only [getD_set_ite, List.length_set, hr2_17, h3', h7', h11', h14', h15',
            false_and, ↓reduceIte]
        have hr4z : r4.getD 7 [] = [] ∧ r4.getD 11 [] = [] ∧ r4.getD 14 [] = [] ∧
            r4.getD 15 [] = [] := by
          dsimp only [r4, rB, rA, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
            Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
        refine ⟨_, r4, ew.length, [], by rw [hrA15, hrB7]; omega, by simp [r4, rB, rA, r3, hr2_17],
          by simp,
          by rw [hr4o 1 (by omega) (by omega) (by omega) (by omega) (by omega), hr2_1],
          by rw [hr4o 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2B],
          by dsimp only [r4, rB, rA, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte, List.length_reverse],
          by rw [hr4o 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr2_4],
          by rw [hr4o 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr2_5],
          by rw [hr4o 6 (by omega) (by omega) (by omega) (by omega) (by omega), hr2_6],
          hr4z.1,
          by rw [hr4o 8 (by omega) (by omega) (by omega) (by omega) (by omega), h2_8],
          by rw [hr4o 9 (by omega) (by omega) (by omega) (by omega) (by omega), h2Pfx],
          by rw [hr4o 10 (by omega) (by omega) (by omega) (by omega) (by omega), h2Cur, hbk],
          hr4z.2.1,
          by rw [hr4o 12 (by omega) (by omega) (by omega) (by omega) (by omega), h2_12],
          by rw [hr4o 13 (by omega) (by omega) (by omega) (by omega) (by omega), h2_13],
          hr4z.2.2.1, hr4z.2.2.2,
          by rw [hr4o 16 (by omega) (by omega) (by omega) (by omega) (by omega), hr2_16],
          ⟨rfl, rfl⟩,
          ProgExec.popEmpty hr3_10 (ProgExec.seq hmv (ProgExec.seq hclr15 hclr7))⟩
      | cons bb rest =>
        rw [hbk] at hr3_10
        let r3' := r3.set 10 rest
        cases bb with
        | false =>
          have hmv := revMove_exec A 15 3 (by omega) r3'
            (by simp [r3', r3, hr2_17]) (by simp [r3', r3, hr2_17])
          rw [show r3'.getD 15 [] = fw by dsimp only [r3', r3]; simp only [getD_set_ite,
                List.length_set, hr2_17, Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_15,
            show r3'.getD 3 [] = [] by dsimp only [r3', r3]; simp only [getD_set_ite,
                List.length_set, hr2_17, Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_3,
            List.append_nil] at hmv
          let rA := (r3'.set 15 []).set 3 fw.reverse
          have hclr14 := clearReg_exec A 14 rA (by simp [rA, r3', r3, hr2_17])
          have hrA14 : rA.getD 14 [] = ew := by
            dsimp only [rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_14
          let rB := rA.set 14 []
          have hclr7 := clearReg_exec A 7 rB (by simp [rB, rA, r3', r3, hr2_17])
          have hrB7 : rB.getD 7 [] = tw := by
            dsimp only [rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_7
          let r4 := rB.set 7 []
          have hr4o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 10 → j ≠ 11 → j ≠ 14 → j ≠ 15 →
              r4.getD j [] = r2.getD j [] := by
            intro j h3' h7' h10' h11' h14' h15'; dsimp only [r4, rB, rA, r3', r3]
            simp only [getD_set_ite, List.length_set, hr2_17, h3', h7', h10', h11', h14', h15',
              false_and, ↓reduceIte]
          have hr4z : r4.getD 7 [] = [] ∧ r4.getD 10 [] = rest ∧ r4.getD 11 [] = [] ∧
              r4.getD 14 [] = [] ∧ r4.getD 15 [] = [] := by
            dsimp only [r4, rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
          refine ⟨_, r4, fw.length, rest, by rw [hrA14, hrB7]; omega,
            by simp [r4, rB, rA, r3', r3, hr2_17], by simp,
            by rw [hr4o 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_1],
            by rw [hr4o 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2B],
            by dsimp only [r4, rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
                Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte, List.length_reverse],
            by rw [hr4o 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_4],
            by rw [hr4o 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_5],
            by rw [hr4o 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_6],
            hr4z.1,
            by rw [hr4o 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_8],
            by rw [hr4o 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2Pfx],
            hr4z.2.1, hr4z.2.2.1,
            by rw [hr4o 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_12],
            by rw [hr4o 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_13],
            hr4z.2.2.2.1, hr4z.2.2.2.2,
            by rw [hr4o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_16],
            ⟨rfl, rfl⟩,
            ProgExec.popFalse hr3_10 (ProgExec.seq hmv (ProgExec.seq hclr14 hclr7))⟩
        | true =>
          have hmv := revMove_exec A 7 3 (by omega) r3'
            (by simp [r3', r3, hr2_17]) (by simp [r3', r3, hr2_17])
          rw [show r3'.getD 7 [] = tw by dsimp only [r3', r3]; simp only [getD_set_ite,
                List.length_set, hr2_17, Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_7,
            show r3'.getD 3 [] = [] by dsimp only [r3', r3]; simp only [getD_set_ite,
                List.length_set, hr2_17, Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_3,
            List.append_nil] at hmv
          let rA := (r3'.set 7 []).set 3 tw.reverse
          have hclr14 := clearReg_exec A 14 rA (by simp [rA, r3', r3, hr2_17])
          have hrA14 : rA.getD 14 [] = ew := by
            dsimp only [rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_14
          let rB := rA.set 14 []
          have hclr15 := clearReg_exec A 15 rB (by simp [rB, rA, r3', r3, hr2_17])
          have hrB15 : rB.getD 15 [] = fw := by
            dsimp only [rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_15
          let r4 := rB.set 15 []
          have hr4o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 10 → j ≠ 11 → j ≠ 14 → j ≠ 15 →
              r4.getD j [] = r2.getD j [] := by
            intro j h3' h7' h10' h11' h14' h15'; dsimp only [r4, rB, rA, r3', r3]
            simp only [getD_set_ite, List.length_set, hr2_17, h3', h7', h10', h11', h14', h15',
              false_and, ↓reduceIte]
          have hr4z : r4.getD 7 [] = [] ∧ r4.getD 10 [] = rest ∧ r4.getD 11 [] = [] ∧
              r4.getD 14 [] = [] ∧ r4.getD 15 [] = [] := by
            dsimp only [r4, rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
              Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
          refine ⟨_, r4, tw.length, rest, by rw [hrA14, hrB15]; omega,
            by simp [r4, rB, rA, r3', r3, hr2_17], by simp,
            by rw [hr4o 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_1],
            by rw [hr4o 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2B],
            by dsimp only [r4, rB, rA, r3', r3]; simp only [getD_set_ite, List.length_set, hr2_17,
                Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte, List.length_reverse],
            by rw [hr4o 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_4],
            by rw [hr4o 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_5],
            by rw [hr4o 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_6],
            hr4z.1,
            by rw [hr4o 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_8],
            by rw [hr4o 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2Pfx],
            hr4z.2.1, hr4z.2.2.1,
            by rw [hr4o 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_12],
            by rw [hr4o 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_13],
            hr4z.2.2.2.1, hr4z.2.2.2.2,
            by rw [hr4o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hr2_16],
            ⟨rfl, rfl⟩,
            ProgExec.popTrue hr3_10 (ProgExec.seq hmv (ProgExec.seq hclr14 hclr15))⟩
    obtain ⟨tP, r4, pc', cur', htP, hr4_17, hcur'le, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8,
      h4_9, h4_10, h4_11, h4_12, h4_13, h4_14, h4_15, h4_16, hmatch, hexP⟩ := hpop10
    let r5 := r4.set 11 [true]
    have hpu11 : ProgExec A (.push 11 true) r4 r5 1 [] := by
      have h := ProgExec.push (A := A) 11 true r4; rwa [h4_11] at h
    obtain ⟨tJ, htJ, hexJ⟩ := joinBankProg_exec A 9 10 11 2 12 13 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (bank.take rw.length).reverse
      (bank.drop (rw.length + 1)) cur' true r5
      (by simp [r5, hr4_17]) (by simp [r5, hr4_17]) (by simp [r5, hr4_17])
      (by simp [r5, hr4_17]) (by simp [r5, hr4_17]) (by simp [r5, hr4_17])
      (by dsimp only [r5]; rw [getD_set_ne' (by omega), h4_9])
      (by dsimp only [r5]; rw [getD_set_ne' (by omega), h4_10])
      (by dsimp only [r5]; rw [getD_set_self' (by omega)]; rfl)
      (by dsimp only [r5]; rw [getD_set_ne' (by omega), h4_2])
      (by dsimp only [r5]; rw [getD_set_ne' (by omega), h4_12])
      (by dsimp only [r5]; rw [getD_set_ne' (by omega), h4_13])
    let rFin := (((r5.set 9 []).set 10 []).set 11 []).set 2
      (encWordList ((bank.take rw.length).reverse.reverse ++ cur' :: bank.drop (rw.length + 1)))
    have hbankEq : (bank.take rw.length).reverse.reverse ++ cur' :: bank.drop (rw.length + 1) =
        bank.set rw.length cur' := by
      rw [List.reverse_reverse]; exact take_append_cons_drop_eq_set bank rw.length cur' hlt
    have hrFo : ∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → rFin.getD j [] = r4.getD j [] := by
      intro j h2' h9' h10' h11'; dsimp only [rFin, r5]
      simp only [getD_set_ite, List.length_set, hr4_17, h2', h9', h10', h11', false_and, ↓reduceIte]
    have hrFz : rFin.getD 9 [] = [] ∧ rFin.getD 10 [] = [] ∧ rFin.getD 11 [] = [] := by
      dsimp only [rFin, r5]; simp only [getD_set_ite, List.length_set, hr4_17,
        Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    refine ⟨_, rFin, pc', bank.set rw.length cur', by omega,
      ⟨by simp [rFin, r5, hr4_17],
        by rw [hrFo 6 (by omega) (by omega) (by omega) (by omega), h4_6],
        by rw [hrFo 7 (by omega) (by omega) (by omega) (by omega), h4_7],
        by rw [hrFo 8 (by omega) (by omega) (by omega) (by omega), h4_8],
        hrFz.1, hrFz.2.1, hrFz.2.2,
        by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega), h4_12],
        by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega), h4_13],
        by rw [hrFo 14 (by omega) (by omega) (by omega) (by omega), h4_14],
        by rw [hrFo 15 (by omega) (by omega) (by omega) (by omega), h4_15]⟩,
      by rw [hrFo 1 (by omega) (by omega) (by omega) (by omega), h4_1],
      by rw [hrFo 4 (by omega) (by omega) (by omega) (by omega), h4_4],
      by dsimp only [rFin]; rw [getD_set_self' (by simp [r5, hr4_17]), hbankEq],
      by rw [hrFo 3 (by omega) (by omega) (by omega) (by omega), h4_3],
      by rw [hrFo 5 (by omega) (by omega) (by omega) (by omega), h4_5],
      by rw [hrFo 16 (by omega) (by omega) (by omega) (by omega), h4_16],
      ?_,
      ProgExec.seq hclr3 (ProgExec.seq hexS (ProgExec.popTrue h2Ok
        (ProgExec.seq hexP (ProgExec.seq hpu11 hexJ))))⟩
    · rw [hgetB]; cases hbk : bank[rw.length] with
      | nil =>
        rw [hbk] at hmatch; obtain ⟨hpc, hcur⟩ := hmatch
        refine ⟨hpc, ?_⟩
        rw [hcur]; refine regs_eq_of_getD' (by simp) fun i => ?_
        rw [getD_set_ite]; by_cases hi : i = rw.length
        · subst hi; simp [hlt, hbk]
        · simp [hi]
      | cons bb rest =>
        rw [hbk] at hmatch; cases bb <;> exact ⟨hmatch.1, congrArg (bank.set rw.length) hmatch.2⟩
  · simp only [hlt, ↓reduceDIte] at h2cond
    obtain ⟨h2Ok, h2Pfx, h2Cur, h2B⟩ := h2cond
    have hgetB : bank.getD rw.length [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl
    have hmv := revMove_exec A 14 3 (by omega) r2 (by omega) (by omega)
    rw [hr2_14, hr2_3, List.append_nil] at hmv
    let r3 := (r2.set 14 []).set 3 ew.reverse
    have hclr15 := clearReg_exec A 15 r3 (by simp [r3, hr2_17])
    have hr3_15 : r3.getD 15 [] = fw := by
      dsimp only [r3]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr2_15]
    let r4 := r3.set 15 []
    have hclr7 := clearReg_exec A 7 r4 (by simp [r4, r3, hr2_17])
    have hr4_7 : r4.getD 7 [] = tw := by
      dsimp only [r4, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
        Nat.reduceEqDiff, false_and, ↓reduceIte]; exact hr2_7
    let r5 := r4.set 7 []
    have hr5o : ∀ j, j ≠ 3 → j ≠ 7 → j ≠ 14 → j ≠ 15 → r5.getD j [] = r2.getD j [] := by
      intro j h3' h7' h14' h15'; dsimp only [r5, r4, r3]
      simp only [getD_set_ite, List.length_set, hr2_17, h3', h7', h14', h15', false_and, ↓reduceIte]
    obtain ⟨tJ, htJ, hexJ⟩ := joinBankProg_exec A 9 10 11 2 12 13 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) bank.reverse [] [] false r5
      (by simp [r5, r4, r3, hr2_17]) (by simp [r5, r4, r3, hr2_17]) (by simp [r5, r4, r3, hr2_17])
      (by simp [r5, r4, r3, hr2_17]) (by simp [r5, r4, r3, hr2_17]) (by simp [r5, r4, r3, hr2_17])
      (by rw [hr5o 9 (by omega) (by omega) (by omega) (by omega), h2Pfx])
      (by rw [hr5o 10 (by omega) (by omega) (by omega) (by omega), h2Cur])
      (by rw [hr5o 11 (by omega) (by omega) (by omega) (by omega), h2Ok]; rfl)
      (by rw [hr5o 2 (by omega) (by omega) (by omega) (by omega), h2B]; rfl)
      (by rw [hr5o 12 (by omega) (by omega) (by omega) (by omega), h2_12])
      (by rw [hr5o 13 (by omega) (by omega) (by omega) (by omega), h2_13])
    let rFin := (((r5.set 9 []).set 10 []).set 11 []).set 2 (encWordList (bank.reverse.reverse ++ []))
    have hrFo : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 7 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 14 → j ≠ 15 →
        rFin.getD j [] = r2.getD j [] := by
      intro j h2' h3' h7' h9' h10' h11' h14' h15'; dsimp only [rFin, r5, r4, r3]
      simp only [getD_set_ite, List.length_set, hr2_17, h2', h3', h7', h9', h10', h11', h14', h15',
        false_and, ↓reduceIte]
    have hrFz : rFin.getD 7 [] = [] ∧ rFin.getD 9 [] = [] ∧ rFin.getD 10 [] = [] ∧
        rFin.getD 11 [] = [] ∧ rFin.getD 14 [] = [] ∧ rFin.getD 15 [] = [] := by
      dsimp only [rFin, r5, r4, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
        Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    refine ⟨_, rFin, ew.length, bank,
      by rw [hr3_15, hr4_7]; rw [encWordList_reverse_length] at htJ
         simp only [List.length_nil] at htJ; omega,
      ⟨by simp [rFin, r5, r4, r3, hr2_17],
        by rw [hrFo 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), hr2_6],
        hrFz.1,
        by rw [hrFo 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), h2_8],
        hrFz.2.1, hrFz.2.2.1, hrFz.2.2.2.1,
        by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), h2_12],
        by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), h2_13],
        hrFz.2.2.2.2.1, hrFz.2.2.2.2.2⟩,
      by rw [hrFo 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), hr2_1],
      by rw [hrFo 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), hr2_4],
      by dsimp only [rFin]; rw [getD_set_self' (by simp [r5, r4, r3, hr2_17]),
          List.reverse_reverse, List.append_nil],
      by dsimp only [rFin, r5, r4, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
          Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte, List.length_reverse],
      by rw [hrFo 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), hr2_5],
      by rw [hrFo 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), hr2_16],
      by rw [hgetB]; exact ⟨rfl, rfl⟩,
      ProgExec.seq hclr3 (ProgExec.seq hexS (ProgExec.popEmpty h2Ok
        (ProgExec.seq hmv (ProgExec.seq hclr15 (ProgExec.seq hclr7 hexJ)))))⟩

private theorem univPopStepProg_exec (A : Word → Bool) (rest : Word) (bank : List Word)
    (regs : List Word) (hL : regs.length = 17)
    (h2 : regs.getD 2 [] = encWordList bank) (h5 : regs.getD 5 [] = [])
    (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = rest) (h8 : regs.getD 8 [] = [])
    (h9 : regs.getD 9 [] = []) (h10 : regs.getD 10 [] = []) (h11 : regs.getD 11 [] = [])
    (h12 : regs.getD 12 [] = []) (h13 : regs.getD 13 [] = []) (h14 : regs.getD 14 [] = [])
    (h15 : regs.getD 15 [] = []) (h16 : regs.getD 16 [] = []) :
    ∃ t rFin,
      t ≤ 220 * rest.length + 140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 320 ∧
      UnivClean rFin ∧ rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
      rFin.getD 5 [] = [] ∧ ProgExec A univPopStepProg regs rFin t [] ∧
      match decInstr (true :: true :: true :: rest) with
      | .popBranch r e f t =>
        ∃ pc' bank', rFin.getD 2 [] = encWordList bank' ∧ (rFin.getD 3 []).length = pc' ∧
          rFin.getD 16 [] = [] ∧ pc' ≤ rest.length ∧
          (match bank.getD r [] with
           | [] => pc' = e ∧ bank' = bank
           | false :: bs => pc' = f ∧ bank' = bank.set r bs
           | true :: bs => pc' = t ∧ bank' = bank.set r bs)
      | _ => rFin.getD 16 [] = [true] := by
  have hDec1 := decWordProg_exec A 7 8 11 12 13 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) regs
    (by omega) (by omega) (by omega) (by omega) (by omega) h8 h11 h12 h13
  rw [h7] at hDec1
  cases hdp1 : decPair rest with
  | none =>
    simp only [hdp1] at hDec1
    obtain ⟨tD, r1, htD, hr1len, h1Ok, h1T1, h1T2, h1oth, hexD⟩ := hDec1
    have h7l : (r1.getD 7 []).length ≤ rest.length + tD := by
      have h := progExec_reg_length_le hexD 7; rwa [h7] at h
    have h8l : (r1.getD 8 []).length ≤ tD := by
      have h := progExec_reg_length_le hexD 8; rw [h8] at h; simpa using h
    have hc7 := clearReg_exec A 7 r1 (by omega)
    let r2 := r1.set 7 []
    have hc8 := clearReg_exec A 8 r2 (by simp [r2]; omega)
    have hr2_8 : r2.getD 8 [] = r1.getD 8 [] := by dsimp only [r2]; rw [getD_set_ne' (by omega)]
    let r3 := r2.set 8 []
    have hpu := ProgExec.push (A := A) 16 true r3
    have hr3_16 : r3.getD 16 [] = [] := by
      dsimp only [r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        h1oth 16 (by omega) (by omega) (by omega) (by omega) (by omega), h16]
    rw [hr3_16] at hpu
    let rFin := r3.set 16 [true]
    have hrFo : ∀ j, j ≠ 7 → j ≠ 8 → j ≠ 16 → rFin.getD j [] = r1.getD j [] := by
      intro j h7' h8' h16'; dsimp only [rFin, r3, r2]
      simp only [getD_set_ite, List.length_set, hr1len, hL, h7', h8', h16', false_and, ↓reduceIte]
    have hrFz : rFin.getD 7 [] = [] ∧ rFin.getD 8 [] = [] ∧ rFin.getD 16 [] = [true] := by
      dsimp only [rFin, r3, r2]; simp only [getD_set_ite, List.length_set, hr1len, hL,
        Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    refine ⟨_, rFin, by rw [hr2_8]; omega,
      ⟨by simp [rFin, r3, r2, hr1len, hL],
        by rw [hrFo 6 (by omega) (by omega) (by omega),
            h1oth 6 (by omega) (by omega) (by omega) (by omega) (by omega), h6],
        hrFz.1, hrFz.2.1,
        by rw [hrFo 9 (by omega) (by omega) (by omega),
            h1oth 9 (by omega) (by omega) (by omega) (by omega) (by omega), h9],
        by rw [hrFo 10 (by omega) (by omega) (by omega),
            h1oth 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10],
        by rw [hrFo 11 (by omega) (by omega) (by omega), h1Ok],
        by rw [hrFo 12 (by omega) (by omega) (by omega), h1T1],
        by rw [hrFo 13 (by omega) (by omega) (by omega), h1T2],
        by rw [hrFo 14 (by omega) (by omega) (by omega),
            h1oth 14 (by omega) (by omega) (by omega) (by omega) (by omega), h14],
        by rw [hrFo 15 (by omega) (by omega) (by omega),
            h1oth 15 (by omega) (by omega) (by omega) (by omega) (by omega), h15]⟩,
      by rw [hrFo 1 (by omega) (by omega) (by omega)]
         exact h1oth 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [hrFo 4 (by omega) (by omega) (by omega)]
         exact h1oth 4 (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [hrFo 5 (by omega) (by omega) (by omega),
          h1oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), h5],
      ProgExec.seq hexD (ProgExec.popEmpty h1Ok (ProgExec.seq hc7 (ProgExec.seq hc8 hpu))),
      by simp only [decInstr, hdp1]; exact hrFz.2.2⟩
  | some p1 =>
    rcases p1 with ⟨rw, rest1⟩
    simp only [hdp1] at hDec1
    obtain ⟨tD1, htD1, hexD1⟩ := hDec1
    have hlen1 : rest.length = 2 * rw.length + 2 + rest1.length := by
      rw [(decPair_eq_some_iff rest rw rest1).mp hdp1, encPair_length]
    let r1 := ((regs.set 7 rest1).set 8 rw).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hL])]
    let r1' := r1.set 11 []
    have hr1'get : ∀ i, r1'.getD i [] =
        if i = 11 then [] else if i = 8 then rw else if i = 7 then rest1 else regs.getD i [] := by
      intro i; dsimp only [r1', r1]
      simp only [getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
      by_cases h11i : i = 11
      · simp [h11i]
      · by_cases h8i : i = 8
        · simp [h8i]
        · by_cases h7i : i = 7 <;> simp [h11i, h8i, h7i]
    have hDec2 := decWordProg_exec A 7 14 11 12 13 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) r1'
      (by simp [r1', r1, hL]) (by simp [r1', r1, hL]) (by simp [r1', r1, hL])
      (by simp [r1', r1, hL]) (by simp [r1', r1, hL])
      (by rw [hr1'get]; exact h14) (by rw [hr1'get]; rfl)
      (by rw [hr1'get]; exact h12) (by rw [hr1'get]; exact h13)
    rw [show r1'.getD 7 [] = rest1 by rw [hr1'get]; rfl] at hDec2
    cases hdp2 : decPair rest1 with
    | none =>
      simp only [hdp2] at hDec2
      obtain ⟨tD2, r2, htD2, hr2len, h2Ok, h2T1, h2T2, h2oth, hexD2⟩ := hDec2
      have hr2_17 : r2.length = 17 := by simp [hr2len, r1', r1, hL]
      have h7l : (r2.getD 7 []).length ≤ rest1.length + tD2 := by
        have h := progExec_reg_length_le hexD2 7; rwa [show r1'.getD 7 [] = rest1 by rw [hr1'get]; rfl] at h
      have h14l : (r2.getD 14 []).length ≤ tD2 := by
        have h := progExec_reg_length_le hexD2 14
        rw [show r1'.getD 14 [] = [] by rw [hr1'get]; exact h14] at h; simpa using h
      have h8eq : r2.getD 8 [] = rw := by
        rw [h2oth 8 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; rfl
      have hc7 := clearReg_exec A 7 r2 (by omega)
      let r3 := r2.set 7 []
      have hc8 := clearReg_exec A 8 r3 (by simp [r3, hr2_17])
      have hr3_8 : r3.getD 8 [] = rw := by dsimp only [r3]; rw [getD_set_ne' (by omega), h8eq]
      let r4 := r3.set 8 []
      have hc14 := clearReg_exec A 14 r4 (by simp [r4, r3, hr2_17])
      have hr4_14 : r4.getD 14 [] = r2.getD 14 [] := by
        dsimp only [r4, r3]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]
      let r5 := r4.set 14 []
      have hpu := ProgExec.push (A := A) 16 true r5
      have hr5_16 : r5.getD 16 [] = [] := by
        dsimp only [r5, r4, r3]
        simp only [getD_set_ite, List.length_set, hr2_17, Nat.reduceEqDiff, Nat.reduceLT, false_and, ↓reduceIte]
        rw [h2oth 16 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h16
      rw [hr5_16] at hpu
      let rFin := r5.set 16 [true]
      have hrFo : ∀ j, j ≠ 7 → j ≠ 8 → j ≠ 14 → j ≠ 16 → rFin.getD j [] = r2.getD j [] := by
        intro j h7' h8' h14' h16'; dsimp only [rFin, r5, r4, r3]
        simp only [getD_set_ite, List.length_set, hr2_17, h7', h8', h14', h16', false_and, ↓reduceIte]
      have hrFz : rFin.getD 7 [] = [] ∧ rFin.getD 8 [] = [] ∧ rFin.getD 14 [] = [] ∧
          rFin.getD 16 [] = [true] := by
        dsimp only [rFin, r5, r4, r3]; simp only [getD_set_ite, List.length_set, hr2_17,
          Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
      refine ⟨_, rFin, by rw [hr3_8, hr4_14]; omega,
        ⟨by simp [rFin, r5, r4, r3, hr2_17],
          by rw [hrFo 6 (by omega) (by omega) (by omega) (by omega),
              h2oth 6 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h6,
          hrFz.1, hrFz.2.1,
          by rw [hrFo 9 (by omega) (by omega) (by omega) (by omega),
              h2oth 9 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h9,
          by rw [hrFo 10 (by omega) (by omega) (by omega) (by omega),
              h2oth 10 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h10,
          by rw [hrFo 11 (by omega) (by omega) (by omega) (by omega), h2Ok],
          by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega), h2T1],
          by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega), h2T2],
          hrFz.2.2.1,
          by rw [hrFo 15 (by omega) (by omega) (by omega) (by omega),
              h2oth 15 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h15⟩,
        by rw [hrFo 1 (by omega) (by omega) (by omega) (by omega),
            h2oth 1 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; rfl,
        by rw [hrFo 4 (by omega) (by omega) (by omega) (by omega),
            h2oth 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; rfl,
        by rw [hrFo 5 (by omega) (by omega) (by omega) (by omega),
            h2oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; exact h5,
        ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.seq hexD2
          (ProgExec.popEmpty h2Ok (ProgExec.seq hc7 (ProgExec.seq hc8 (ProgExec.seq hc14 hpu)))))),
        by simp only [decInstr, hdp1, hdp2]; exact hrFz.2.2.2⟩
    | some p2 =>
      rcases p2 with ⟨ew, rest2⟩
      simp only [hdp2] at hDec2
      obtain ⟨tD2, htD2, hexD2⟩ := hDec2
      have hlen2 : rest1.length = 2 * ew.length + 2 + rest2.length := by
        rw [(decPair_eq_some_iff rest1 ew rest2).mp hdp2, encPair_length]
      let r2 := ((r1'.set 7 rest2).set 14 ew).set 11 [true]
      have hr2_11 : r2.getD 11 [] = [true] := by dsimp only [r2]; rw [getD_set_self' (by simp [r1', r1, hL])]
      let r2' := r2.set 11 []
      have hr2'get : ∀ i, r2'.getD i [] =
          if i = 11 then [] else if i = 14 then ew else if i = 7 then rest2 else r1'.getD i [] := by
        intro i; dsimp only [r2', r2]
        simp only [getD_set_ite, List.length_set, r1', r1, hL, Nat.reduceLT, and_true]
        by_cases h11i : i = 11
        · simp [h11i]
        · by_cases h14i : i = 14
          · simp [h14i]
          · by_cases h7i : i = 7 <;> simp [h11i, h14i, h7i]
      have hDec3 := decWordProg_exec A 7 15 11 12 13 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) r2'
        (by simp [r2', r2, r1', r1, hL]) (by simp [r2', r2, r1', r1, hL]) (by simp [r2', r2, r1', r1, hL])
        (by simp [r2', r2, r1', r1, hL]) (by simp [r2', r2, r1', r1, hL])
        (by rw [hr2'get, hr1'get]; exact h15) (by rw [hr2'get]; rfl)
        (by rw [hr2'get, hr1'get]; exact h12) (by rw [hr2'get, hr1'get]; exact h13)
      rw [show r2'.getD 7 [] = rest2 by rw [hr2'get]; rfl] at hDec3
      cases hdp3 : decPair rest2 with
      | none =>
        simp only [hdp3] at hDec3
        obtain ⟨tD3, r3, htD3, hr3len, h3Ok, h3T1, h3T2, h3oth, hexD3⟩ := hDec3
        have hr3_17 : r3.length = 17 := by simp [hr3len, r2', r2, r1', r1, hL]
        have h7l : (r3.getD 7 []).length ≤ rest2.length + tD3 := by
          have h := progExec_reg_length_le hexD3 7; rwa [show r2'.getD 7 [] = rest2 by rw [hr2'get]; rfl] at h
        have h15l : (r3.getD 15 []).length ≤ tD3 := by
          have h := progExec_reg_length_le hexD3 15
          rw [show r2'.getD 15 [] = [] by rw [hr2'get, hr1'get]; exact h15] at h; simpa using h
        have h8eq : r3.getD 8 [] = rw := by
          rw [h3oth 8 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]; rfl
        have h14eq : r3.getD 14 [] = ew := by
          rw [h3oth 14 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get]; rfl
        have hc7 := clearReg_exec A 7 r3 (by omega)
        let r4 := r3.set 7 []
        have hc8 := clearReg_exec A 8 r4 (by simp [r4, hr3_17])
        have hr4_8 : r4.getD 8 [] = rw := by dsimp only [r4]; rw [getD_set_ne' (by omega), h8eq]
        let r5 := r4.set 8 []
        have hc14 := clearReg_exec A 14 r5 (by simp [r5, r4, hr3_17])
        have hr5_14 : r5.getD 14 [] = ew := by
          dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h14eq]
        let r6 := r5.set 14 []
        have hc15 := clearReg_exec A 15 r6 (by simp [r6, r5, r4, hr3_17])
        have hr6_15 : r6.getD 15 [] = r3.getD 15 [] := by
          dsimp only [r6, r5, r4]
          simp only [getD_set_ite, List.length_set, hr3_17, Nat.reduceEqDiff, false_and, ↓reduceIte]
        let r7 := r6.set 15 []
        have hpu := ProgExec.push (A := A) 16 true r7
        have hr7_16 : r7.getD 16 [] = [] := by
          dsimp only [r7, r6, r5, r4]
          simp only [getD_set_ite, List.length_set, hr3_17, Nat.reduceEqDiff, false_and, ↓reduceIte]
          rw [h3oth 16 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]; exact h16
        rw [hr7_16] at hpu
        let rFin := r7.set 16 [true]
        have hrFo : ∀ j, j ≠ 7 → j ≠ 8 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
            rFin.getD j [] = r3.getD j [] := by
          intro j h7' h8' h14' h15' h16'; dsimp only [rFin, r7, r6, r5, r4]
          simp only [getD_set_ite, List.length_set, hr3_17, h7', h8', h14', h15', h16',
            false_and, ↓reduceIte]
        have hrFz : rFin.getD 7 [] = [] ∧ rFin.getD 8 [] = [] ∧ rFin.getD 14 [] = [] ∧
            rFin.getD 15 [] = [] ∧ rFin.getD 16 [] = [true] := by
          dsimp only [rFin, r7, r6, r5, r4]; simp only [getD_set_ite, List.length_set, hr3_17,
            Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
        refine ⟨_, rFin, by rw [hr4_8, hr5_14, hr6_15]; omega,
          ⟨by simp [rFin, r7, r6, r5, r4, hr3_17],
            by rw [hrFo 6 (by omega) (by omega) (by omega) (by omega) (by omega),
                h3oth 6 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]
               exact h6,
            hrFz.1, hrFz.2.1,
            by rw [hrFo 9 (by omega) (by omega) (by omega) (by omega) (by omega),
                h3oth 9 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]
               exact h9,
            by rw [hrFo 10 (by omega) (by omega) (by omega) (by omega) (by omega),
                h3oth 10 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]
               exact h10,
            by rw [hrFo 11 (by omega) (by omega) (by omega) (by omega) (by omega), h3Ok],
            by rw [hrFo 12 (by omega) (by omega) (by omega) (by omega) (by omega), h3T1],
            by rw [hrFo 13 (by omega) (by omega) (by omega) (by omega) (by omega), h3T2],
            hrFz.2.2.1, hrFz.2.2.2.1⟩,
          by rw [hrFo 1 (by omega) (by omega) (by omega) (by omega) (by omega),
              h3oth 1 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]; rfl,
          by rw [hrFo 4 (by omega) (by omega) (by omega) (by omega) (by omega),
              h3oth 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]; rfl,
          by rw [hrFo 5 (by omega) (by omega) (by omega) (by omega) (by omega),
              h3oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get, hr1'get]
             exact h5,
          ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.seq hexD2
            (ProgExec.popTrue hr2_11 (ProgExec.seq hexD3 (ProgExec.popEmpty h3Ok
              (ProgExec.seq hc7 (ProgExec.seq hc8 (ProgExec.seq hc14 (ProgExec.seq hc15 hpu))))))))),
          by simp only [decInstr, hdp1, hdp2, hdp3]; exact hrFz.2.2.2.2⟩
      | some p3 =>
        rcases p3 with ⟨fw, tw⟩
        simp only [hdp3] at hDec3
        obtain ⟨tD3, htD3, hexD3⟩ := hDec3
        have hlen3 : rest2.length = 2 * fw.length + 2 + tw.length := by
          rw [(decPair_eq_some_iff rest2 fw tw).mp hdp3, encPair_length]
        let r3 := ((r2'.set 7 tw).set 15 fw).set 11 [true]
        have hr3_11 : r3.getD 11 [] = [true] := by
          dsimp only [r3]; rw [getD_set_self' (by simp [r2', r2, r1', r1, hL])]
        let r3' := r3.set 11 []
        have hr3'get : ∀ i, r3'.getD i [] =
            if i = 11 then [] else if i = 15 then fw else if i = 7 then tw else r2'.getD i [] := by
          intro i; dsimp only [r3', r3]
          simp only [getD_set_ite, List.length_set, r2', r2, r1', r1, hL, Nat.reduceLT, and_true]
          by_cases h11i : i = 11
          · simp [h11i]
          · by_cases h15i : i = 15
            · simp [h15i]
            · by_cases h7i : i = 7 <;> simp [h11i, h15i, h7i]
        obtain ⟨tB, rFin, pc', bank', htB, hcl, hF1, hF4, hF2, hF3, hF5, hF16, hmatch, hexB⟩ :=
          univPopBodyProg_exec A rw ew fw tw bank r3' (by simp [r3', r3, r2', r2, r1', r1, hL])
            (by rw [hr3'get, hr2'get, hr1'get]; exact h2) (by rw [hr3'get, hr2'get, hr1'get]; exact h5)
            (by rw [hr3'get, hr2'get, hr1'get]; exact h6) (by rw [hr3'get]; rfl)
            (by rw [hr3'get, hr2'get, hr1'get]; rfl) (by rw [hr3'get, hr2'get, hr1'get]; exact h9)
            (by rw [hr3'get, hr2'get, hr1'get]; exact h10) (by rw [hr3'get]; rfl)
            (by rw [hr3'get, hr2'get, hr1'get]; exact h12) (by rw [hr3'get, hr2'get, hr1'get]; exact h13)
            (by rw [hr3'get, hr2'get]; rfl) (by rw [hr3'get]; rfl)
            (by rw [hr3'get, hr2'get, hr1'get]; exact h16)
        have hr3'1 : r3'.getD 1 [] = regs.getD 1 [] := by rw [hr3'get, hr2'get, hr1'get]; rfl
        have hr3'3 : r3'.getD 3 [] = regs.getD 3 [] := by rw [hr3'get, hr2'get, hr1'get]; rfl
        have hr3'4 : r3'.getD 4 [] = regs.getD 4 [] := by rw [hr3'get, hr2'get, hr1'get]; rfl
        have hpc'le : pc' ≤ rest.length := by
          cases hgb : bank.getD rw.length [] with
          | nil => rw [hgb] at hmatch; omega
          | cons bb bs => rw [hgb] at hmatch; cases bb <;> omega
        refine ⟨_, rFin, by rw [hr3'3] at htB; omega, hcl,
          by rw [hF1, hr3'1], by rw [hF4, hr3'4], hF5,
          ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.seq hexD2
            (ProgExec.popTrue hr2_11 (ProgExec.seq hexD3 (ProgExec.popTrue hr3_11 hexB))))), ?_⟩
        simp only [decInstr, hdp1, hdp2, hdp3]
        exact ⟨pc', bank', hF2, hF3, hF16, hpc'le, hmatch⟩

private theorem set7_set7 (regs : List Word) (w1 w2 : Word) :
    (regs.set 7 w1).set 7 w2 = regs.set 7 w2 := by
  refine regs_eq_of_getD' (by simp) fun i => ?_
  simp only [getD_set_ite, List.length_set]
  by_cases h : i = 7 <;> by_cases hlt : 7 < regs.length <;> simp [h, hlt]

private theorem univDispatchProg_exec (A : Word → Bool) (iw : Word) (bank : List Word)
    (regs : List Word) (hL : regs.length = 17)
    (h2 : regs.getD 2 [] = encWordList bank) (h5 : regs.getD 5 [] = [])
    (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = iw) (h8 : regs.getD 8 [] = [])
    (h9 : regs.getD 9 [] = []) (h10 : regs.getD 10 [] = []) (h11 : regs.getD 11 [] = [])
    (h12 : regs.getD 12 [] = []) (h13 : regs.getD 13 [] = []) (h14 : regs.getD 14 [] = [])
    (h15 : regs.getD 15 [] = []) (h16 : regs.getD 16 [] = []) :
    match decInstr iw with
    | .halt ans =>
      ∃ t rFin, t ≤ 220 * iw.length + 140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 340 ∧
        UnivClean rFin ∧ rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 5 [] = (if ans then [true] else []) ∧ rFin.getD 16 [] = [true] ∧
        ProgExec A univDispatchProg regs rFin t []
    | .jump n =>
      ∃ t rFin, t ≤ 10 * iw.length + 4 * (regs.getD 3 []).length + 20 ∧ UnivClean rFin ∧
        rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 2 [] = encWordList bank ∧ (rFin.getD 3 []).length = n ∧ n ≤ iw.length ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
        ProgExec A univDispatchProg regs rFin t []
    | .push r b n =>
      ∃ t rFin, t ≤ 200 * iw.length + 140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 260 ∧
        UnivClean rFin ∧ rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 2 [] = encWordList (bank.set r (b :: bank.getD r [])) ∧
        (rFin.getD 3 []).length = n ∧ n ≤ iw.length ∧ rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
        ProgExec A univDispatchProg regs rFin t []
    | .popBranch r e f t =>
      ∃ tS rFin pc' bank',
        tS ≤ 220 * iw.length + 140 * (encWordList bank).length + 4 * (regs.getD 3 []).length + 340 ∧
        UnivClean rFin ∧ rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 2 [] = encWordList bank' ∧ (rFin.getD 3 []).length = pc' ∧ pc' ≤ iw.length ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
        (match bank.getD r [] with
         | [] => pc' = e ∧ bank' = bank
         | false :: bs => pc' = f ∧ bank' = bank.set r bs
         | true :: bs => pc' = t ∧ bank' = bank.set r bs) ∧
        ProgExec A univDispatchProg regs rFin tS []
    | .query _ _ _ => True := by
  have hhaltF : ∀ (r : List Word), r = regs.set 7 [] →
      ∃ rFin, UnivClean rFin ∧ rFin.getD 1 [] = regs.getD 1 [] ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [true] ∧
        ProgExec A (.push 16 true) r rFin 1 [] := by
    rintro _ rfl
    refine ⟨(regs.set 7 []).set 16 [true], ⟨by simp [hL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (simp only [getD_set_ite, List.length_set, hL, Nat.reduceEqDiff, Nat.reduceLT,
      and_self, false_and, ↓reduceIte]; assumption)
    · simp only [getD_set_ite, List.length_set, hL, Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    · simp only [getD_set_ite, List.length_set, hL, Nat.reduceEqDiff, false_and, ↓reduceIte]
    · simp only [getD_set_ite, List.length_set, hL, Nat.reduceEqDiff, false_and, ↓reduceIte]
    · simp only [getD_set_ite, List.length_set, hL, Nat.reduceLT, and_self, ↓reduceIte]
    · have h := ProgExec.push (A := A) 16 true (regs.set 7 [])
      rwa [getD_set_ne' (by omega), h16] at h
  have hset7 : ∀ (w : Word), (regs.set 7 w).getD 7 [] = w := fun w => getD_set_self' (by omega)
  match iw with
  | [] =>
    have heq : regs = regs.set 7 [] := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      by_cases hi : i = 7
      · subst hi; rw [getD_set_self' (by omega), h7]
      · rw [getD_set_ne' (Ne.symm hi)]
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF regs heq
    exact ⟨2, rFin, by omega, hcl, hF1, hF4, hF5, hF16, ProgExec.popEmpty h7 hex⟩
  | [false] =>
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF (regs.set 7 []) rfl
    exact ⟨3, rFin, by omega, hcl, hF1, hF4, hF5, hF16,
      ProgExec.popFalse h7 (ProgExec.popEmpty (hset7 []) hex)⟩
  | [true] =>
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF (regs.set 7 []) rfl
    exact ⟨3, rFin, by omega, hcl, hF1, hF4, hF5, hF16,
      ProgExec.popTrue h7 (ProgExec.popEmpty (hset7 []) hex)⟩
  | false :: false :: rest =>
    have hc7 := clearReg_exec A 7 (regs.set 7 rest) (by simp [hL])
    rw [hset7 rest, set7_set7] at hc7
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF (regs.set 7 []) rfl
    exact ⟨4 * rest.length + 1 + 1 + 1 + 1, rFin, by simp; omega, hcl, hF1, hF4, hF5, hF16,
      ProgExec.popFalse h7 (ProgExec.popFalse (hset7 (false :: rest))
        (by rw [set7_set7]; exact ProgExec.seq hc7 hex))⟩
  | false :: true :: rest =>
    have hc7 := clearReg_exec A 7 (regs.set 7 rest) (by simp [hL])
    rw [hset7 rest, set7_set7] at hc7
    let r3 := regs.set 7 []
    let r4 := r3.set 16 [true]
    have hpu16 : ProgExec A (.push 16 true) r3 r4 1 [] := by
      have h := ProgExec.push (A := A) 16 true r3
      rwa [show r3.getD 16 [] = [] by dsimp only [r3]; rw [getD_set_ne' (by omega), h16]] at h
    let rFin := r4.set 5 [true]
    have hpu5 : ProgExec A (.push 5 true) r4 rFin 1 [] := by
      have h := ProgExec.push (A := A) 5 true r4
      have hr4_5 : r4.getD 5 [] = [] := by
        dsimp only [r4, r3]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h5]
      rwa [hr4_5] at h
    refine ⟨4 * rest.length + 1 + (1 + 1) + 1 + 1, rFin, by simp; omega,
      ⟨by simp [rFin, r4, r3, hL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_,
      ProgExec.popFalse h7 (ProgExec.popTrue (hset7 (true :: rest))
        (by rw [set7_set7]; exact ProgExec.seq hc7 (ProgExec.seq hpu16 hpu5)))⟩
    all_goals simp only [rFin, r4, r3, getD_set_ite, List.length_set, hL,
      Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    all_goals try assumption
  | true :: false :: rest =>
    let r2 := regs.set 7 rest
    have hc3 := clearReg_exec A 3 r2 (by simp [r2, hL])
    have hr2_3 : r2.getD 3 [] = regs.getD 3 [] := getD_set_ne' (by omega)
    rw [hr2_3] at hc3
    let r3 := r2.set 3 []
    have hmv := revMove_exec A 7 3 (by omega) r3 (by simp [r3, r2, hL]) (by simp [r3, r2, hL])
    rw [show r3.getD 7 [] = rest by dsimp only [r3, r2]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)],
      show r3.getD 3 [] = [] by dsimp only [r3]; rw [getD_set_self' (by simp [r2, hL])], List.append_nil] at hmv
    let rFin := (r3.set 7 []).set 3 rest.reverse
    refine ⟨4 * (regs.getD 3 []).length + 1 + (4 * rest.length + 1) + 1 + 1, rFin, by simp; omega,
      ⟨by simp [rFin, r3, r2, hL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, by simp; omega, ?_, ?_,
      ProgExec.popTrue h7 (ProgExec.popFalse (hset7 (false :: rest))
        (by rw [set7_set7]; exact ProgExec.seq hc3 hmv))⟩
    all_goals simp only [rFin, r3, r2, getD_set_ite, List.length_set, hL,
      Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte, List.length_reverse]
    all_goals try assumption
  | [true, true] =>
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF (regs.set 7 []) rfl
    exact ⟨4, rFin, by omega, hcl, hF1, hF4, hF5, hF16,
      ProgExec.popTrue h7 (ProgExec.popTrue (hset7 [true])
        (by rw [set7_set7]; exact ProgExec.popEmpty (hset7 []) hex))⟩
  | [true, true, false] =>
    obtain ⟨rFin, hcl, hF1, hF4, hF5, hF16, hex⟩ := hhaltF (regs.set 7 []) rfl
    exact ⟨5, rFin, by omega, hcl, hF1, hF4, hF5, hF16,
      ProgExec.popTrue h7 (ProgExec.popTrue (hset7 [true, false]) (by
        rw [set7_set7]
        exact ProgExec.popFalse (hset7 [false])
          (by rw [set7_set7]; exact ProgExec.popEmpty (hset7 []) hex)))⟩
  | true :: true :: false :: b :: rest =>
    let r4 := regs.set 7 rest
    have hP := univPushStepProg_exec A b rest bank r4 (by simp [r4, hL])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h2])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h5])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h6]) (hset7 rest)
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h8])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h9])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h10])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h11])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h12])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h13])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h14])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h15])
      (by dsimp only [r4]; rw [getD_set_ne' (by omega), h16])
    have hr4_1 : r4.getD 1 [] = regs.getD 1 [] := getD_set_ne' (by omega)
    have hr4_3 : r4.getD 3 [] = regs.getD 3 [] := getD_set_ne' (by omega)
    have hr4_4 : r4.getD 4 [] = regs.getD 4 [] := getD_set_ne' (by omega)
    have hwrap : ∀ rFin t', ProgExec A (univPushStepProg b) r4 rFin t' [] →
        ProgExec A univDispatchProg regs rFin (t' + 4) [] := by
      intro rFin t' hx
      have hp4 : ProgExec A (.popBranch 7 (.push 16 true) (univPushStepProg false) (univPushStepProg true))
          (regs.set 7 (b :: rest)) rFin (t' + 1) [] := by
        cases b
        · exact ProgExec.popFalse (hset7 (false :: rest)) (by rw [set7_set7]; exact hx)
        · exact ProgExec.popTrue (hset7 (true :: rest)) (by rw [set7_set7]; exact hx)
      exact ProgExec.popTrue h7 (ProgExec.popTrue (hset7 (true :: false :: b :: rest)) (by
        rw [set7_set7]
        exact ProgExec.popFalse (hset7 (false :: b :: rest)) (by rw [set7_set7]; exact hp4)))
    dsimp only [decInstr]
    cases hdp : decPair rest with
    | none =>
      simp only [hdp] at hP ⊢
      obtain ⟨t', rFin, ht', hcl, hF1, hF4, hF5, hF16, hex⟩ := hP
      exact ⟨t' + 4, rFin, by simp; omega, hcl, by rw [hF1, hr4_1], by rw [hF4, hr4_4],
        hF5, hF16, hwrap rFin t' hex⟩
    | some p =>
      rcases p with ⟨rw, nw⟩
      simp only [hdp] at hP ⊢
      have hrest : rest.length = 2 * rw.length + 2 + nw.length := by
        rw [(decPair_eq_some_iff rest rw nw).mp hdp, encPair_length]
      obtain ⟨t', rFin, ht', hcl, hF1, hF4, hF2, hF3, hF5, hF16, hex⟩ := hP
      exact ⟨t' + 4, rFin, by rw [hr4_3] at ht'; simp only [List.length_cons]; omega, hcl,
        by rw [hF1, hr4_1], by rw [hF4, hr4_4], hF2, hF3, by simp only [List.length_cons]; omega,
        hF5, hF16, hwrap rFin t' hex⟩
  | true :: true :: true :: rest =>
    let r3 := regs.set 7 rest
    have hP := univPopStepProg_exec A rest bank r3 (by simp [r3, hL])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h2])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h5])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h6]) (hset7 rest)
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h8])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h9])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h10])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h11])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h12])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h13])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h14])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h15])
      (by dsimp only [r3]; rw [getD_set_ne' (by omega), h16])
    have hr3_1 : r3.getD 1 [] = regs.getD 1 [] := getD_set_ne' (by omega)
    have hr3_3 : r3.getD 3 [] = regs.getD 3 [] := getD_set_ne' (by omega)
    have hr3_4 : r3.getD 4 [] = regs.getD 4 [] := getD_set_ne' (by omega)
    have hwrap : ∀ rFin t', ProgExec A univPopStepProg r3 rFin t' [] →
        ProgExec A univDispatchProg regs rFin (t' + 3) [] := fun _ _ hx =>
      ProgExec.popTrue h7 (ProgExec.popTrue (hset7 (true :: true :: rest)) (by
        rw [set7_set7]
        exact ProgExec.popTrue (hset7 (true :: rest)) (by rw [set7_set7]; exact hx)))
    have hdecCases : ∀ i, decInstr (true :: true :: true :: rest) = i →
        (i = .halt false) ∨ (∃ r e f t, i = .popBranch r e f t) := by
      intro i hi; dsimp only [decInstr] at hi
      cases h1 : decPair rest with
      | none => simp [h1] at hi; exact Or.inl hi.symm
      | some p1 =>
        cases h2' : decPair p1.2 with
        | none => simp [h1, h2'] at hi; exact Or.inl hi.symm
        | some p2 =>
          cases h3' : decPair p2.2 with
          | none => simp [h1, h2', h3'] at hi; exact Or.inl hi.symm
          | some p3 => simp [h1, h2', h3'] at hi; exact Or.inr ⟨_, _, _, _, hi.symm⟩
    cases hdi : decInstr (true :: true :: true :: rest) with
    | halt b =>
      cases b with
      | false =>
        obtain ⟨t', rFin, ht', hcl, hF1, hF4, hF5, hex, hres⟩ := hP
        rw [hdi] at hres
        exact ⟨t' + 3, rFin, by rw [hr3_3] at ht'; simp only [List.length_cons]; omega, hcl,
          by rw [hF1, hr3_1], by rw [hF4, hr3_4], hF5, hres, hwrap rFin t' hex⟩
      | true => rcases hdecCases _ hdi with h | ⟨_, _, _, _, h⟩ <;> cases h
    | popBranch r e f t =>
      obtain ⟨t', rFin, ht', hcl, hF1, hF4, hF5, hex, hres⟩ := hP
      rw [hdi] at hres
      obtain ⟨pc', bank', hF2, hF3, hF16, hpc'le, hmatch⟩ := hres
      exact ⟨t' + 3, rFin, pc', bank', by rw [hr3_3] at ht'; simp only [List.length_cons]; omega,
        hcl, by rw [hF1, hr3_1], by rw [hF4, hr3_4], hF2, hF3, by simp only [List.length_cons]; omega,
        hF5, hF16, hmatch, hwrap rFin t' hex⟩
    | jump _ => rcases hdecCases _ hdi with h | ⟨_, _, _, _, h⟩ <;> cases h
    | push _ _ _ => rcases hdecCases _ hdi with h | ⟨_, _, _, _, h⟩ <;> cases h
    | query _ _ _ => trivial

private theorem univStepProg_exec (A : Word → Bool) (nr : Nat) (codeW : Word) (bank : List Word)
    (pc : Nat) (regs : List Word) (hcl : UnivClean regs)
    (h1 : regs.getD 1 [] = codeW) (h2 : regs.getD 2 [] = encWordList bank)
    (h3 : (regs.getD 3 []).length = pc) (h5 : regs.getD 5 [] = []) (h16 : regs.getD 16 [] = []) :
    let M : OracleMachine := ⟨nr, (decWordList codeW).map decInstr⟩
    match stepConfig M (fun _ => false) ⟨pc, bank, []⟩ with
    | .halted ans _ =>
      ∃ t rFin, t ≤ 420 * codeW.length + 140 * (encWordList bank).length + 180 * pc + 500 ∧
        UnivClean rFin ∧ rFin.getD 1 [] = codeW ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 5 [] = (if ans then [true] else []) ∧ rFin.getD 16 [] = [true] ∧
        ProgExec A univStepProg regs rFin t []
    | .running cfg' =>
      ∃ t rFin, t ≤ 420 * codeW.length + 140 * (encWordList bank).length + 180 * pc + 500 ∧
        UnivClean rFin ∧ rFin.getD 1 [] = codeW ∧ rFin.getD 4 [] = regs.getD 4 [] ∧
        rFin.getD 2 [] = encWordList cfg'.regs ∧ (rFin.getD 3 []).length = cfg'.pc ∧
        cfg'.pc ≤ codeW.length ∧ cfg'.regs.length = bank.length ∧
        totalBits' cfg'.regs ≤ totalBits' bank + 1 ∧ cfg'.traceRev = [] ∧
        rFin.getD 5 [] = [] ∧ rFin.getD 16 [] = [] ∧
        ProgExec A univStepProg regs rFin t [] := by
  rcases hcl with ⟨hL, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hcp1 := copyAppend_exec A 1 6 12 (by omega) (by omega) (by omega) regs
    (by omega) (by omega) (by omega) h12
  rw [h1, h6, List.append_nil] at hcp1
  let r1 := regs.set 6 codeW
  have hcp2 := copyAppend_exec A 3 8 12 (by omega) (by omega) (by omega) r1
    (by simp [r1, hL]) (by simp [r1, hL]) (by simp [r1, hL])
    (by dsimp only [r1]; rw [getD_set_ne' (by omega), h12])
  have hr1_3 : r1.getD 3 [] = regs.getD 3 [] := getD_set_ne' (by omega)
  have hr1_8 : r1.getD 8 [] = [] := by dsimp only [r1]; rw [getD_set_ne' (by omega), h8]
  rw [hr1_3, hr1_8, List.append_nil] at hcp2
  let r2 := r1.set 8 (regs.getD 3 [])
  obtain ⟨tN, r3, htN, hr3len, h3_8, h3_12, h3_13, h3_6len, h3_7len, h3match, h3oth, hexN⟩ :=
    nthWordProg_exec A 8 6 7 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) pc codeW r2 (by simp [r2, r1, hL]) (by simp [r2, r1, hL])
      (by simp [r2, r1, hL]) (by simp [r2, r1, hL]) (by simp [r2, r1, hL]) (by simp [r2, r1, hL])
      (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hL])]; exact h3)
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)])
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h7])
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h11])
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h12])
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h13])
  have hr3_17 : r3.length = 17 := by simp [hr3len, r2, r1, hL]
  have hc6 := clearReg_exec A 6 r3 (by omega)
  let r4 := r3.set 6 []
  have hr4oth : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 11 → i ≠ 12 → i ≠ 13 →
      r4.getD i [] = regs.getD i [] := by
    intro i hi6 hi7 hi8 hi11 hi12 hi13
    dsimp only [r4]; rw [getD_set_ne' hi6.symm, h3oth i hi8 hi6 hi7 hi11 hi12 hi13]
    dsimp only [r2, r1]; rw [getD_set_ne' hi8.symm, getD_set_ne' hi6.symm]
  dsimp only [stepConfig]
  rw [List.getElem?_map]
  cases hget : getElem? (decWordList codeW) pc with
  | none =>
    simp only [hget] at h3match ⊢
    have h4_11 : r4.getD 11 [] = [] := by dsimp only [r4]; rw [getD_set_ne' (by omega), h3match]
    have hc7 := clearReg_exec A 7 r4 (by simp [r4, hr3_17])
    have hr4_7 : r4.getD 7 [] = r3.getD 7 [] := by dsimp only [r4]; rw [getD_set_ne' (by omega)]
    let r5 := r4.set 7 []
    have hpu := ProgExec.push (A := A) 16 true r5
    have hr5_16 : r5.getD 16 [] = [] := by
      dsimp only [r5]
      rw [getD_set_ne' (by omega),
        hr4oth 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h16]
    rw [hr5_16] at hpu
    let rFin := r5.set 16 [true]
    have hrFo : ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 16 → rFin.getD j [] = r3.getD j [] := by
      intro j h6' h7' h16'; dsimp only [rFin, r5, r4]
      simp only [getD_set_ite, List.length_set, hr3_17, h6', h7', h16', false_and, ↓reduceIte]
    have hrFoth : ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 →
        rFin.getD j [] = regs.getD j [] := by
      intro j h6' h7' h8' h11' h12' h13' h16'
      rw [hrFo j h6' h7' h16']
      have h34 : r3.getD j [] = r4.getD j [] := (getD_set_ne' (by omega)).symm
      rw [h34]; exact hr4oth j h6' h7' h8' h11' h12' h13'
    have hrFz : rFin.getD 6 [] = [] ∧ rFin.getD 7 [] = [] ∧ rFin.getD 16 [] = [true] := by
      dsimp only [rFin, r5, r4]; simp only [getD_set_ite, List.length_set, hr3_17,
        Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, ↓reduceIte]
    refine ⟨_, rFin, by rw [hr4_7]; omega,
      ⟨by simp [rFin, r5, r4, hr3_17],
        hrFz.1, hrFz.2.1,
        by rw [hrFo 8 (by omega) (by omega) (by omega), h3_8],
        by rw [hrFoth 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            h9],
        by rw [hrFoth 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            h10],
        by rw [hrFo 11 (by omega) (by omega) (by omega), h3match],
        by rw [hrFo 12 (by omega) (by omega) (by omega), h3_12],
        by rw [hrFo 13 (by omega) (by omega) (by omega), h3_13],
        by rw [hrFoth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            h14],
        by rw [hrFoth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            h15]⟩,
      by rw [hrFoth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          h1],
      by exact hrFoth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [hrFoth 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          h5]; rfl,
      hrFz.2.2,
      ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6
        (ProgExec.popEmpty h4_11 (ProgExec.seq hc7 hpu)))))⟩
  | some iw =>
    simp only [hget, Option.map_some] at h3match ⊢
    obtain ⟨h3Ok, h3Out⟩ := h3match
    have hiwle : iw.length ≤ codeW.length :=
      decWordList_mem_length_le (List.mem_of_getElem? hget)
    have h4_11 : r4.getD 11 [] = [true] := by dsimp only [r4]; rw [getD_set_ne' (by omega), h3Ok]
    let r5 := r4.set 11 []
    have hr5o : ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
        r5.getD j [] = regs.getD j [] := by
      intro j h6' h7' h8' h11' h12' h13'; dsimp only [r5]
      rw [getD_set_ne' (by omega)]; exact hr4oth j h6' h7' h8' h11' h12' h13'
    have hD := univDispatchProg_exec A iw bank r5 (by simp [r5, r4, hr3_17])
      (by rw [hr5o 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2])
      (by rw [hr5o 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5])
      (by dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)])
      (by dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3Out])
      (by dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3_8])
      (by rw [hr5o 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h9])
      (by rw [hr5o 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h10])
      (by dsimp only [r5]; rw [getD_set_self' (by simp [r4, hr3_17])])
      (by dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3_12])
      (by dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3_13])
      (by rw [hr5o 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h14])
      (by rw [hr5o 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h15])
      (by rw [hr5o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h16])
    have hr5_1 : r5.getD 1 [] = codeW := by
      rw [hr5o 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1]
    have hr5_3 : r5.getD 3 [] = regs.getD 3 [] :=
      hr5o 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hr5_4 : r5.getD 4 [] = regs.getD 4 [] :=
      hr5o 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hqf := decInstr_queryFree iw
    cases hdi : decInstr iw with
    | halt ans =>
      simp only [hdi] at hD ⊢; obtain ⟨tD, rFin, htD, hclF, hF1, hF4, hF5, hF16, hexD⟩ := hD
      exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4], hF5, hF16,
        ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
    | jump n =>
      simp only [hdi] at hD ⊢; obtain ⟨tD, rFin, htD, hclF, hF1, hF4, hF2, hF3, hnle, hF5, hF16, hexD⟩ := hD
      exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4],
        hF2, hF3, by omega, trivial, Nat.le_succ _, trivial, hF5, hF16,
        ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
    | push r b n =>
      simp only [hdi] at hD ⊢; obtain ⟨tD, rFin, htD, hclF, hF1, hF4, hF2, hF3, hnle, hF5, hF16, hexD⟩ := hD
      exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4],
        hF2, hF3, by omega, by simp, totalBits'_set_cons_le bank r b, trivial, hF5, hF16,
        ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
    | popBranch r e f t =>
      simp only [hdi] at hD ⊢
      obtain ⟨tD, rFin, pc', bank', htD, hclF, hF1, hF4, hF2, hF3, hpc'le, hF5, hF16, hmatch, hexD⟩ := hD
      cases hgb : bank.getD r [] with
      | nil =>
        simp only [hgb] at hmatch ⊢; obtain ⟨rfl, rfl⟩ := hmatch
        exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4],
          hF2, hF3, by omega, trivial, Nat.le_succ _, trivial, hF5, hF16,
          ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
      | cons bb bs =>
        simp only [hgb] at hmatch ⊢
        have htb : totalBits' (bank.set r bs) ≤ totalBits' bank + 1 :=
          Nat.le_trans (totalBits'_set_tail_le bank r bb bs hgb) (Nat.le_succ _)
        cases bb with
        | false =>
          obtain ⟨rfl, rfl⟩ := hmatch
          exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4],
            hF2, hF3, by dsimp only; omega, by simp, htb, rfl, hF5, hF16,
            ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
        | true =>
          obtain ⟨rfl, rfl⟩ := hmatch
          exact ⟨_, rFin, by rw [hr5_3] at htD; omega, hclF, by rw [hF1, hr5_1], by rw [hF4, hr5_4],
            hF2, hF3, by dsimp only; omega, by simp, htb, rfl, hF5, hF16,
            ProgExec.seq hcp1 (ProgExec.seq hcp2 (ProgExec.seq hexN (ProgExec.seq hc6 (ProgExec.popTrue h4_11 hexD))))⟩
    | query _ _ _ => rw [hdi] at hqf; exact False.elim hqf

private def univLoopProg : Prog :=
  .whileNonEmpty 4
    (.seq (.popBranch 4 .skip .skip .skip)
      (.popBranch 16 univStepProg (.push 16 true) (.push 16 true)))

private theorem univLoopProg_queryFree : univLoopProg.IsQueryFree :=
  ⟨⟨trivial, trivial, trivial⟩, univStepProg_queryFree, trivial, trivial⟩

private theorem univLoopProg_halted_exec (A : Word → Bool) :
    ∀ (k : Nat) (regs : List Word), regs.length = 17 →
      (regs.getD 4 []).length = k → regs.getD 16 [] = [true] →
      ∃ t rFin, t ≤ 6 * k + 1 ∧ rFin.length = 17 ∧
        rFin.getD 5 [] = regs.getD 5 [] ∧ ProgExec A univLoopProg regs rFin t [] := by
  intro k; induction k with
  | zero =>
    intro regs hL h4 _
    exact ⟨1, regs, by omega, hL, rfl, ProgExec.whileEmpty (List.eq_nil_of_length_eq_zero h4)⟩
  | succ k ih =>
    intro regs hL h4 h16
    cases h4c : regs.getD 4 [] with
    | nil => rw [h4c] at h4; simp at h4
    | cons b4 t4 =>
      have ht4 : t4.length = k := by rw [h4c] at h4; simp at h4; omega
      let r1 := regs.set 4 t4
      have hp4 : ProgExec A (.popBranch 4 .skip .skip .skip) regs r1 2 [] := by
        cases b4
        · exact ProgExec.popFalse h4c (ProgExec.skip _)
        · exact ProgExec.popTrue h4c (ProgExec.skip _)
      have hr1_16 : r1.getD 16 [] = [true] := by dsimp only [r1]; rw [getD_set_ne' (by omega), h16]
      let r2 := (r1.set 16 []).set 16 [true]
      have hp16 : ProgExec A (.popBranch 16 univStepProg (.push 16 true) (.push 16 true)) r1 r2 2 [] := by
        refine ProgExec.popTrue hr1_16 ?_
        have h := ProgExec.push (A := A) 16 true (r1.set 16 [])
        rwa [getD_set_self' (by simp [r1, hL])] at h
      obtain ⟨tR, rFin, htR, hrFL, hF5, hexR⟩ := ih r2 (by simp [r2, r1, hL])
        (by
          dsimp only [r2, r1]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by omega)]; exact ht4)
        (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hL])])
      refine ⟨(2 + 2) + tR + 2, rFin, by omega, hrFL, ?_,
        ProgExec.whileStep (by omega) h4c (ProgExec.seq hp4 hp16) hexR⟩
      rw [hF5]; dsimp only [r2, r1]
      rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega)]

private theorem univLoopProg_exec (A : Word → Bool) (nr : Nat) (codeW : Word) (bLen : Nat) :
    ∀ (k bBits pc : Nat) (bank regs : List Word),
      UnivClean regs → regs.getD 1 [] = codeW → regs.getD 2 [] = encWordList bank →
      (regs.getD 3 []).length = pc → (regs.getD 4 []).length = k →
      regs.getD 5 [] = [] → regs.getD 16 [] = [] →
      pc ≤ codeW.length → bank.length ≤ bLen → totalBits' bank ≤ bBits →
      ∃ t rFin,
        t ≤ k * (600 * codeW.length + 280 * (bBits + k) + 280 * bLen + 520) + 1 ∧
        rFin.length = 17 ∧
        ((!(rFin.getD 5 []).isEmpty) = true ↔
          ∃ tr, runFrom ⟨nr, (decWordList codeW).map decInstr⟩ (fun _ => false) k ⟨pc, bank, []⟩ =
            some (true, tr)) ∧
        ProgExec A univLoopProg regs rFin t [] := by
  intro k; induction k with
  | zero =>
    intro bBits pc bank regs hcl _ _ _ h4 h5 _ _ _ _
    refine ⟨1, regs, by omega, hcl.1, ?_, ProgExec.whileEmpty (List.eq_nil_of_length_eq_zero h4)⟩
    rw [h5]; simp [runFrom]
  | succ k ih =>
    intro bBits pc bank regs hcl h1 h2 h3 h4 h5 h16 hpcle hblen hbbits
    cases h4c : regs.getD 4 [] with
    | nil => rw [h4c] at h4; simp at h4
    | cons b4 t4 =>
      have ht4 : t4.length = k := by rw [h4c] at h4; simp at h4; omega
      let r1 := regs.set 4 t4
      have hp4 : ProgExec A (.popBranch 4 .skip .skip .skip) regs r1 2 [] := by
        cases b4
        · exact ProgExec.popFalse h4c (ProgExec.skip _)
        · exact ProgExec.popTrue h4c (ProgExec.skip _)
      have hcl1 : UnivClean r1 := by
        rcases hcl with ⟨hL, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
        refine ⟨by simp [r1, hL], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals dsimp only [r1]; rwa [getD_set_ne' (by omega)]
      have hr1_16 : r1.getD 16 [] = [] := by dsimp only [r1]; rw [getD_set_ne' (by omega), h16]
      have hStep := univStepProg_exec A nr codeW bank pc r1 hcl1
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h1])
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h2])
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h3])
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h5]) hr1_16
      have hbankLen : (encWordList bank).length ≤ 2 * bBits + 2 * bLen := by
        rw [encWordList_length]; omega
      cases hsc : stepConfig ⟨nr, (decWordList codeW).map decInstr⟩ (fun _ => false) ⟨pc, bank, []⟩ with
      | halted ans trRev =>
        simp only [hsc] at hStep
        obtain ⟨tS, r2, htS, hcl2, _, h2_4, h2_5, h2_16, hexS⟩ := hStep
        obtain ⟨tH, rFin, htH, hrFL, hF5, hexH⟩ := univLoopProg_halted_exec A k r2 hcl2.1
          (by rw [h2_4]; dsimp only [r1]; rw [getD_set_self' (by have := hcl.1; omega)]; exact ht4) h2_16
        refine ⟨_, rFin, ?_, hrFL, ?_,
          ProgExec.whileStep (by have := hcl.1; omega) h4c
            (ProgExec.seq hp4 (ProgExec.popEmpty hr1_16 hexS)) hexH⟩
        · have hmul : (k + 1) * (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) =
              k * (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) +
              (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) := Nat.succ_mul _ _
          have h5k : 6 * k ≤ k * (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) := by
            rw [Nat.mul_comm 6 k]
            exact Nat.mul_le_mul_left k (show 6 ≤ _ by omega)
          omega
        · rw [runFrom, hsc, hF5, h2_5]; cases ans <;> simp
      | running cfg' =>
        simp only [hsc] at hStep
        obtain ⟨tS, r2, htS, hcl2, h2_1, h2_4, h2_2, h2_3, hpc'le, hblen', hbbits', htr', h2_5, h2_16, hexS⟩ := hStep
        obtain ⟨tR, rFin, htR, hrFL, hFiff, hexR⟩ := ih (bBits + 1) cfg'.pc cfg'.regs r2 hcl2 h2_1 h2_2 h2_3
          (by rw [h2_4]; dsimp only [r1]; rw [getD_set_self' (by have := hcl.1; omega)]; exact ht4)
          h2_5 h2_16 hpc'le (by omega) (by omega)
        have hcfgEq : cfg' = ⟨cfg'.pc, cfg'.regs, []⟩ := by cases cfg'; simp only at htr'; subst htr'; rfl
        refine ⟨_, rFin, ?_, hrFL, ?_,
          ProgExec.whileStep (by have := hcl.1; omega) h4c
            (ProgExec.seq hp4 (ProgExec.popEmpty hr1_16 hexS)) hexR⟩
        · have hEq : bBits + 1 + k = bBits + (k + 1) := by omega
          rw [hEq] at htR
          have hmul : (k + 1) * (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) =
              k * (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) +
              (600 * codeW.length + 280 * (bBits + (k + 1)) + 280 * bLen + 520) := Nat.succ_mul _ _
          omega
        · rw [runFrom, hsc, hcfgEq]; exact hFiff

private def univInitBankProg : Prog :=
  .seq (revMove 8 6)
    (.seq (encWordProg 7 6 12)
      (.seq (.whileNonEmpty 9 (.seq (.popBranch 9 .skip .skip .skip) (.seq (.push 2 false) (.push 2 true))))
        (.seq (encWordProg 6 2 12) (.seq (clearReg 6) (.seq (clearReg 7) univLoopProg)))))

private theorem univInitBankProg_queryFree : univInitBankProg.IsQueryFree :=
  ⟨revMove_queryFree .., encWordProg_queryFree .., ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩,
    encWordProg_queryFree .., clearReg_queryFree .., clearReg_queryFree .., univLoopProg_queryFree⟩

private def univVerifProg : Prog :=
  .seq (decWordProg 0 7 11 12 13)
    (ifOk 11 .skip
      (.seq (decWordProg 7 6 11 12 13)
        (ifOk 11 .skip
          (.seq (decWordProg 6 9 11 12 13)
            (ifOk 11 .skip
              (.seq (copyAppend 6 1 12) (.seq (clearReg 6)
                (.seq (decWordProg 7 4 11 12 13)
                  (ifOk 11 .skip
                    (.seq (copyAppend 4 10 12)
                      (.seq (.whileNonEmpty 10
                        (.seq (.popBranch 10 .skip .skip .skip)
                          (.popBranch 0 .skip (.push 8 false) (.push 8 true))))
                        (.seq (.popBranch 0 (.push 11 true) .skip .skip)
                          (ifOk 11 .skip univInitBankProg)))))))))))))

private theorem univVerifProg_queryFree : univVerifProg.IsQueryFree := by
  unfold univVerifProg ifOk
  refine ⟨decWordProg_queryFree .., trivial, ?_, ?_⟩
  all_goals
    refine ⟨decWordProg_queryFree .., trivial, ?_, ?_⟩
    all_goals
      refine ⟨decWordProg_queryFree .., trivial, ?_, ?_⟩
      all_goals
        refine ⟨copyAppend_queryFree .., clearReg_queryFree .., decWordProg_queryFree .., trivial, ?_, ?_⟩
        all_goals
          refine ⟨copyAppend_queryFree .., ⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩,
            ⟨trivial, trivial, trivial⟩, trivial, univInitBankProg_queryFree, univInitBankProg_queryFree⟩

private theorem univBoundedCopy_exec (A : Word → Bool) :
    ∀ (k : Nat) (w acc : Word) (regs : List Word), regs.length = 17 →
      regs.getD 0 [] = w → regs.getD 8 [] = acc → (regs.getD 10 []).length = k →
      ∃ t, t ≤ 6 * k + 1 ∧
        ProgExec A (.whileNonEmpty 10
          (.seq (.popBranch 10 .skip .skip .skip) (.popBranch 0 .skip (.push 8 false) (.push 8 true))))
          regs (((regs.set 10 []).set 0 (w.drop k)).set 8 ((w.take k).reverse ++ acc)) t [] := by
  intro k; induction k with
  | zero =>
    intro w acc regs hL h0 h8 h10
    have h10e : regs.getD 10 [] = [] := List.eq_nil_of_length_eq_zero h10
    have heq : ((regs.set 10 []).set 0 (w.drop 0)).set 8 ((w.take 0).reverse ++ acc) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append,
        getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
      by_cases h8i : i = 8
      · subst h8i; simp only [↓reduceIte]; exact h8.symm
      · by_cases h0i : i = 0
        · subst h0i; simp only [h8i, ↓reduceIte]; exact h0.symm
        · by_cases h10i : i = 10
          · subst h10i; simp only [h8i, h0i, ↓reduceIte]; exact h10e.symm
          · simp [h8i, h0i, h10i]
    exact ⟨1, by omega, by rw [heq]; exact ProgExec.whileEmpty h10e⟩
  | succ k ih =>
    intro w acc regs hL h0 h8 h10
    cases h10c : regs.getD 10 [] with
    | nil => rw [h10c] at h10; simp at h10
    | cons b10 t10 =>
      have ht10 : t10.length = k := by rw [h10c] at h10; simp at h10; omega
      let r1 := regs.set 10 t10
      have hp10 : ProgExec A (.popBranch 10 .skip .skip .skip) regs r1 2 [] := by
        cases b10
        · exact ProgExec.popFalse h10c (ProgExec.skip _)
        · exact ProgExec.popTrue h10c (ProgExec.skip _)
      have hr1_0 : r1.getD 0 [] = w := by dsimp only [r1]; rw [getD_set_ne' (by omega), h0]
      have hr1_8 : r1.getD 8 [] = acc := by dsimp only [r1]; rw [getD_set_ne' (by omega), h8]
      cases w with
      | nil =>
        have hp0 : ProgExec A (.popBranch 0 .skip (.push 8 false) (.push 8 true)) r1 r1 2 [] :=
          ProgExec.popEmpty hr1_0 (ProgExec.skip r1)
        obtain ⟨tR, htR, hexR⟩ := ih [] acc r1 (by simp [r1, hL]) hr1_0 hr1_8
          (by dsimp only [r1]; rw [getD_set_self' (by omega)]; exact ht10)
        have hfin : ((r1.set 10 []).set 0 ([].drop k)).set 8 (([].take k).reverse ++ acc) =
            ((regs.set 10 []).set 0 ([].drop (k + 1))).set 8 (([].take (k + 1)).reverse ++ acc) := by
          refine regs_eq_of_getD' (by simp [r1]) fun i => ?_
          simp only [r1, List.drop_nil, List.take_nil, getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
          by_cases h8i : i = 8 <;> by_cases h0i : i = 0 <;> by_cases h10i : i = 10 <;> simp [h8i, h0i, h10i]
        rw [hfin] at hexR
        exact ⟨(2 + 2) + tR + 2, by omega, ProgExec.whileStep (by omega) h10c (ProgExec.seq hp10 hp0) hexR⟩
      | cons bw tw =>
        let r2 := (r1.set 0 tw).set 8 (bw :: acc)
        have hp0 : ProgExec A (.popBranch 0 .skip (.push 8 false) (.push 8 true)) r1 r2 2 [] := by
          have hpu : ProgExec A (.push 8 bw) (r1.set 0 tw) r2 1 [] := by
            have h := ProgExec.push (A := A) 8 bw (r1.set 0 tw)
            rwa [getD_set_ne' (by omega), hr1_8] at h
          cases bw
          · exact ProgExec.popFalse hr1_0 hpu
          · exact ProgExec.popTrue hr1_0 hpu
        obtain ⟨tR, htR, hexR⟩ := ih tw (bw :: acc) r2 (by simp [r2, r1, hL])
          (by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r1, hL])])
          (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hL])])
          (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
                getD_set_self' (by omega)]; exact ht10)
        have hfin : ((r2.set 10 []).set 0 (tw.drop k)).set 8 ((tw.take k).reverse ++ bw :: acc) =
            ((regs.set 10 []).set 0 ((bw :: tw).drop (k + 1))).set 8
              (((bw :: tw).take (k + 1)).reverse ++ acc) := by
          refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
          simp only [r2, r1, List.drop_succ_cons, List.take_succ_cons, List.reverse_cons,
            List.append_assoc, List.singleton_append, getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
          by_cases h8i : i = 8 <;> by_cases h0i : i = 0 <;> by_cases h10i : i = 10 <;> simp [h8i, h0i, h10i]
        rw [hfin] at hexR
        exact ⟨(2 + 2) + tR + 2, by omega, ProgExec.whileStep (by omega) h10c (ProgExec.seq hp10 hp0) hexR⟩

private theorem initEmptyRegs_exec (A : Word → Bool) :
    ∀ (k : Nat) (acc : List Word) (regs : List Word), regs.length = 17 →
      (regs.getD 9 []).length = k → regs.getD 2 [] = encWordList acc →
      ∃ t, t ≤ 6 * k + 1 ∧
        ProgExec A (.whileNonEmpty 9
          (.seq (.popBranch 9 .skip .skip .skip) (.seq (.push 2 false) (.push 2 true))))
          regs ((regs.set 9 []).set 2 (encWordList (List.replicate k [] ++ acc))) t [] := by
  intro k; induction k with
  | zero =>
    intro acc regs hL h9 h2
    have h9e : regs.getD 9 [] = [] := List.eq_nil_of_length_eq_zero h9
    have heq : (regs.set 9 []).set 2 (encWordList (List.replicate 0 [] ++ acc)) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [List.replicate_zero, List.nil_append, getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
      by_cases h2i : i = 2
      · subst h2i; simp only [↓reduceIte]; exact h2.symm
      · by_cases h9i : i = 9
        · subst h9i; simp only [h2i, ↓reduceIte]; exact h9e.symm
        · simp [h2i, h9i]
    exact ⟨1, by omega, by rw [heq]; exact ProgExec.whileEmpty h9e⟩
  | succ k ih =>
    intro acc regs hL h9 h2
    cases h9c : regs.getD 9 [] with
    | nil => rw [h9c] at h9; simp at h9
    | cons b9 t9 =>
      have ht9 : t9.length = k := by rw [h9c] at h9; simp at h9; omega
      let r1 := regs.set 9 t9
      have hp9 : ProgExec A (.popBranch 9 .skip .skip .skip) regs r1 2 [] := by
        cases b9
        · exact ProgExec.popFalse h9c (ProgExec.skip _)
        · exact ProgExec.popTrue h9c (ProgExec.skip _)
      let r2 := r1.set 2 (false :: encWordList acc)
      have hpF : ProgExec A (.push 2 false) r1 r2 1 [] := by
        have h := ProgExec.push (A := A) 2 false r1
        rwa [show r1.getD 2 [] = encWordList acc by dsimp only [r1]; rw [getD_set_ne' (by omega), h2]] at h
      let r3 := r2.set 2 (encWordList ([] :: acc))
      have hpT : ProgExec A (.push 2 true) r2 r3 1 [] := by
        have h := ProgExec.push (A := A) 2 true r2
        have hr2_2 : r2.getD 2 [] = false :: encWordList acc := by
          dsimp only [r2]; rw [getD_set_self' (by simp [r1, hL])]
        rwa [hr2_2] at h
      obtain ⟨tR, htR, hexR⟩ := ih ([] :: acc) r3 (by simp [r3, r2, r1, hL])
        (by dsimp only [r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_self' (by omega)]; exact ht9)
        (by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hL])])
      have hfin : (r3.set 9 []).set 2 (encWordList (List.replicate k [] ++ [] :: acc)) =
          (regs.set 9 []).set 2 (encWordList (List.replicate (k + 1) [] ++ acc)) := by
        have hrep : List.replicate k [] ++ [] :: acc = List.replicate (k + 1) [] ++ acc := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [hrep]
        refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
        simp only [r3, r2, r1, getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
        by_cases h2i : i = 2 <;> by_cases h9i : i = 9 <;> simp [h2i, h9i]
      rw [hfin] at hexR
      exact ⟨(2 + (1 + 1)) + tR + 2, by omega,
        ProgExec.whileStep (by omega) h9c (ProgExec.seq hp9 (ProgExec.seq hpF hpT)) hexR⟩

private theorem univInitBankProg_exec (nrW codeW tUnary x w : Word) (N : Nat) (regs : List Word)
    (hL : regs.length = 17) (h1 : regs.getD 1 [] = codeW) (h2 : regs.getD 2 [] = [])
    (h3 : regs.getD 3 [] = []) (h4 : regs.getD 4 [] = tUnary) (h5 : regs.getD 5 [] = [])
    (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = x) (h8 : regs.getD 8 [] = w.reverse)
    (h9 : regs.getD 9 [] = nrW) (h10 : regs.getD 10 [] = []) (h11 : regs.getD 11 [] = [])
    (h12 : regs.getD 12 [] = []) (h13 : regs.getD 13 [] = []) (h14 : regs.getD 14 [] = [])
    (h15 : regs.getD 15 [] = []) (h16 : regs.getD 16 [] = [])
    (hN1 : codeW.length ≤ N) (hN2 : nrW.length ≤ N) (hN3 : tUnary.length ≤ N)
    (hN4 : x.length ≤ N) (hN5 : w.length ≤ N) :
    ∃ t rFin, t ≤ 2500 * (N + 1) ^ 2 + 2500 ∧
      ProgExec (fun _ => false) univInitBankProg regs rFin t [] ∧
      ((!(rFin.getD 5 []).isEmpty) = true ↔
        AcceptsIn ⟨nrW.length, (decWordList codeW).map decInstr⟩ (fun _ => false)
          (encPair x w) tUnary.length true) := by
  have hmv := revMove_exec (fun _ => false) 8 6 (by omega) regs (by omega) (by omega)
  rw [h8, h6, List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
  let r1 := (regs.set 8 []).set 6 w
  have hr1L : r1.length = 17 := by simp [r1, hL]
  have hr1get : ∀ i, r1.getD i [] = if i = 6 then w else if i = 8 then [] else regs.getD i [] := by
    intro i; dsimp only [r1]; simp only [getD_set_ite, List.length_set, hL, Nat.reduceLT, and_true]
  have henc1 := encWordProg_exec (fun _ => false) 7 6 12 (by omega) (by omega) (by omega) r1
    (by omega) (by omega) (by omega) (by rw [hr1get]; exact h12)
  rw [show r1.getD 7 [] = x by rw [hr1get]; exact h7, show r1.getD 6 [] = w by rw [hr1get]; rfl] at henc1
  let r2 := r1.set 6 (encPair x w)
  have hr2L : r2.length = 17 := by simp [r2, hr1L]
  obtain ⟨tIR, htIR, hexIR⟩ := initEmptyRegs_exec (fun _ => false) nrW.length [] r2 hr2L
    (by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1get]; simp only [Nat.reduceEqDiff, ↓reduceIte, h9])
    (by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1get]; exact h2)
  rw [List.append_nil] at hexIR
  let r3 := (r2.set 9 []).set 2 (encWordList (List.replicate nrW.length []))
  have hr3L : r3.length = 17 := by simp [r3, hr2L]
  have hr3get : ∀ i, r3.getD i [] =
      if i = 2 then encWordList (List.replicate nrW.length []) else if i = 9 then []
      else if i = 6 then encPair x w else r1.getD i [] := by
    intro i; dsimp only [r3, r2]
    simp only [getD_set_ite, List.length_set, hr1L, Nat.reduceLT, and_true]
  have henc2 := encWordProg_exec (fun _ => false) 6 2 12 (by omega) (by omega) (by omega) r3
    (by omega) (by omega) (by omega) (by rw [hr3get, hr1get]; exact h12)
  rw [show r3.getD 6 [] = encPair x w by rw [hr3get]; rfl,
    show r3.getD 2 [] = encWordList (List.replicate nrW.length []) by rw [hr3get]; rfl,
    ← encWordList_cons] at henc2
  let initBank : List Word := encPair x w :: List.replicate nrW.length []
  let r4 := r3.set 2 (encWordList initBank)
  have hr4L : r4.length = 17 := by simp [r4, hr3L]
  have hc6 := clearReg_exec (fun _ => false) 6 r4 (by omega)
  rw [show r4.getD 6 [] = encPair x w by dsimp only [r4]; rw [getD_set_ne' (by omega), hr3get]; rfl] at hc6
  let r5 := r4.set 6 []
  have hr5L : r5.length = 17 := by simp [r5, hr4L]
  have hc7 := clearReg_exec (fun _ => false) 7 r5 (by omega)
  have hr5_7 : r5.getD 7 [] = x := by
    dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr3get, hr1get]; exact h7
  rw [hr5_7] at hc7
  let r6 := r5.set 7 []
  have hr6L : r6.length = 17 := by simp [r6, hr5L]
  have hr6get : ∀ i, r6.getD i [] =
      if i = 7 then [] else if i = 6 then [] else if i = 2 then encWordList initBank else r3.getD i [] := by
    intro i; dsimp only [r6, r5, r4]
    simp only [getD_set_ite, List.length_set, hr3L, Nat.reduceLT, and_true]
  have hcl6 : UnivClean r6 :=
    ⟨hr6L,
      by rw [hr6get]; rfl, by rw [hr6get]; rfl, by rw [hr6get, hr3get, hr1get]; rfl,
      by rw [hr6get, hr3get]; rfl, by rw [hr6get, hr3get, hr1get]; exact h10,
      by rw [hr6get, hr3get, hr1get]; exact h11, by rw [hr6get, hr3get, hr1get]; exact h12,
      by rw [hr6get, hr3get, hr1get]; exact h13, by rw [hr6get, hr3get, hr1get]; exact h14,
      by rw [hr6get, hr3get, hr1get]; exact h15⟩
  have htbInit : totalBits' initBank = (encPair x w).length := by
    have hrep0 : (List.map List.length (List.replicate nrW.length ([] : Word))).sum = 0 := by
      induction nrW.length with | zero => rfl | succ n _ => simp [List.replicate_succ]
    simp only [initBank, totalBits', List.map_cons, List.sum_cons, hrep0, Nat.add_zero]
  have heplen : (encPair x w).length ≤ 3 * N + 2 := by rw [encPair_length]; omega
  obtain ⟨tL, rFin, htL, _, hFiff, hexL⟩ := univLoopProg_exec (fun _ => false) nrW.length codeW
    (N + 1) tUnary.length (3 * N + 2) 0 initBank r6 hcl6
    (by rw [hr6get, hr3get, hr1get]; exact h1) (by rw [hr6get]; rfl)
    (by rw [hr6get, hr3get, hr1get]; simp only [Nat.reduceEqDiff, ↓reduceIte, h3, List.length_nil])
    (by rw [hr6get, hr3get, hr1get]; simp only [Nat.reduceEqDiff, ↓reduceIte, h4])
    (by rw [hr6get, hr3get, hr1get]; exact h5) (by rw [hr6get, hr3get, hr1get]; exact h16)
    (Nat.zero_le _) (by simp [initBank]; omega) (by omega)
  refine ⟨_, rFin, ?_, ProgExec.seq hmv (ProgExec.seq henc1 (ProgExec.seq hexIR
    (ProgExec.seq henc2 (ProgExec.seq hc6 (ProgExec.seq hc7 hexL))))), hFiff⟩
  have hmul : tUnary.length * (600 * codeW.length + 280 * (3 * N + 2 + tUnary.length) +
      280 * (N + 1) + 520) ≤ N * (2000 * N + 1360) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

private theorem decMachine_none_no_accept {codeEnc inp : Word} {t : Nat}
    (hnone : decPair codeEnc = none) :
    ¬ AcceptsIn (decMachine codeEnc) (fun _ => false) inp t true := by
  rintro ⟨tr, hr⟩
  cases t with
  | zero => simp [runWithTrace, runFrom] at hr
  | succ k => simp [decMachine, hnone, runWithTrace, runFrom, stepConfig] at hr

/-- **Universal `NP` Helper Verification (`U_NP ∈ InNP`):**
    The universal bounded-time acceptance oracle `U_NP` belongs to `InNP`, witnessed by the
    concrete query-free universal interpreter `progToMachine 16 5 univVerifProg`. -/
theorem u_np_in_np : InNP U_NP := by
  let V := progToMachine 16 5 univVerifProg
  have hqfV : QueryFree V := progToMachine_queryFree univVerifProg_queryFree
  have hexec : ∀ z w, ∃ t rFin, t ≤ polyBound 4000 2 z.length ∧
      ProgExec (fun _ => false) univVerifProg (encPair z w :: List.replicate 16 []) rFin t [] ∧
      ((!(rFin.getD 5 []).isEmpty) = true ↔
        match decPair z with
        | some (codeEnc, rest) =>
          match decPair rest with
          | some (tUnary, x) =>
            w.length ≤ tUnary.length ∧
            AcceptsIn (decMachine codeEnc) (fun _ => false) (encPair x w) tUnary.length true
          | none => False
        | none => False) := by
    intro z w
    let r0 : List Word := encPair z w :: List.replicate 16 []
    have hr0L : r0.length = 17 := rfl
    have hpb : 4000 * (z.length + 1) ^ 2 + 4000 = polyBound 4000 2 z.length := rfl
    have hD0 := decWordProg_exec (fun _ => false) 0 7 11 12 13
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) r0 (by omega) (by omega) (by omega) (by omega) (by omega)
      rfl rfl rfl rfl
    rw [show r0.getD 0 [] = encPair z w from rfl, decPair_encPair] at hD0
    obtain ⟨t0, ht0, hex0⟩ := hD0
    let r1 := ((r0.set 0 w).set 7 z).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hr0L])]
    let r1' := r1.set 11 []
    have hr1'L : r1'.length = 17 := by simp [r1', r1, hr0L]
    have hr1'get : ∀ i, r1'.getD i [] = if i = 0 then w else if i = 7 then z else [] := by
      intro i; dsimp only [r1', r1]
      simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceLT, and_true]
      by_cases h11i : i = 11
      · subst h11i; simp
      · by_cases h7i : i = 7
        · subst h7i; simp
        · by_cases h0i : i = 0
          · subst h0i; simp
          · simp only [h11i, h7i, h0i, ↓reduceIte]
            cases i with
            | zero => contradiction
            | succ j =>
              have hrep : (List.replicate 16 ([] : Word)).getD j [] = [] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
              dsimp only [r0]; rw [List.getD_cons_succ]; exact hrep
    have hphase2 : ∀ (r5 : List Word) (nrW codeW rest : Word), r5.length = 17 →
        (∀ i, r5.getD i [] =
          if i = 0 then w else if i = 1 then codeW else if i = 7 then rest
          else if i = 9 then nrW else []) →
        nrW.length ≤ z.length → codeW.length ≤ z.length → rest.length ≤ z.length →
        ∃ t rFin, t ≤ 3000 * (z.length + 1) ^ 2 + 3000 ∧
          ProgExec (fun _ => false)
            (.seq (decWordProg 7 4 11 12 13)
              (ifOk 11 .skip
                (.seq (copyAppend 4 10 12)
                  (.seq (.whileNonEmpty 10
                    (.seq (.popBranch 10 .skip .skip .skip)
                      (.popBranch 0 .skip (.push 8 false) (.push 8 true))))
                    (.seq (.popBranch 0 (.push 11 true) .skip .skip)
                      (ifOk 11 .skip univInitBankProg)))))) r5 rFin t [] ∧
          ((!(rFin.getD 5 []).isEmpty) = true ↔
            match decPair rest with
            | some (tUnary, x) =>
              w.length ≤ tUnary.length ∧
              AcceptsIn ⟨nrW.length, (decWordList codeW).map decInstr⟩ (fun _ => false)
                (encPair x w) tUnary.length true
            | none => False) := by
      intro r5 nrW codeW rest hr5L hr5get hnrle hcwle hrtle
      have hD3 := decWordProg_exec (fun _ => false) 7 4 11 12 13
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) r5 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hr5get]; rfl) (by rw [hr5get]; rfl) (by rw [hr5get]; rfl) (by rw [hr5get]; rfl)
      rw [show r5.getD 7 [] = rest by rw [hr5get]; rfl] at hD3
      cases hdpR : decPair rest with
      | none =>
        simp only [hdpR] at hD3 ⊢
        obtain ⟨t3, r6, ht3, _, h6Ok, _, _, h6oth, hex3⟩ := hD3
        refine ⟨t3 + 2, r6, by nlinarith only [ht3, hrtle],
          ProgExec.seq hex3 (ProgExec.popEmpty h6Ok (ProgExec.skip r6)), ?_⟩
        rw [h6oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr5get]; simp
      | some pr =>
        rcases pr with ⟨tUnary, x⟩
        simp only [hdpR] at hD3 ⊢
        obtain ⟨t3, ht3, hex3⟩ := hD3
        have hrlen : rest.length = 2 * tUnary.length + 2 + x.length := by
          rw [(decPair_eq_some_iff rest tUnary x).mp hdpR, encPair_length]
        let r6 := ((r5.set 7 x).set 4 tUnary).set 11 [true]
        have hr6_11 : r6.getD 11 [] = [true] := by dsimp only [r6]; rw [getD_set_self' (by simp [hr5L])]
        let r6' := r6.set 11 []
        have hr6'L : r6'.length = 17 := by simp [r6', r6, hr5L]
        have hr6'get : ∀ i, r6'.getD i [] =
            if i = 0 then w else if i = 1 then codeW else if i = 4 then tUnary
            else if i = 7 then x else if i = 9 then nrW else [] := by
          intro i; dsimp only [r6', r6]
          simp only [getD_set_ite, List.length_set, hr5L, Nat.reduceLT, and_true]
          by_cases h11i : i = 11
          · subst h11i; simp
          · by_cases h4i : i = 4
            · subst h4i; simp
            · by_cases h7i : i = 7
              · subst h7i; simp
              · simp only [h11i, h4i, h7i, ↓reduceIte]; rw [hr5get]
                by_cases h0i : i = 0 <;> by_cases h1i : i = 1 <;> by_cases h9i : i = 9 <;> simp [h0i, h1i, h7i, h9i]
        have hcp4 := copyAppend_exec (fun _ => false) 4 10 12 (by omega) (by omega) (by omega) r6'
          (by omega) (by omega) (by omega) (by rw [hr6'get]; rfl)
        rw [show r6'.getD 4 [] = tUnary by rw [hr6'get]; rfl, show r6'.getD 10 [] = [] by rw [hr6'get]; rfl,
          List.append_nil] at hcp4
        let r7 := r6'.set 10 tUnary
        have hr7L : r7.length = 17 := by simp [r7, hr6'L]
        obtain ⟨tBC, htBC, hexBC⟩ := univBoundedCopy_exec (fun _ => false) tUnary.length w [] r7 hr7L
          (by dsimp only [r7]; rw [getD_set_ne' (by omega), hr6'get]; rfl)
          (by dsimp only [r7]; rw [getD_set_ne' (by omega), hr6'get]; rfl)
          (by dsimp only [r7]; rw [getD_set_self' (by omega)])
        let r8 := ((r7.set 10 []).set 0 (w.drop tUnary.length)).set 8 ((w.take tUnary.length).reverse ++ [])
        have hr8L : r8.length = 17 := by simp [r8, hr7L]
        have hr8get : ∀ i, r8.getD i [] =
            if i = 0 then w.drop tUnary.length else if i = 1 then codeW else if i = 4 then tUnary
            else if i = 7 then x else if i = 8 then (w.take tUnary.length).reverse
            else if i = 9 then nrW else [] := by
          intro i; dsimp only [r8, r7]
          simp only [getD_set_ite, List.length_set, hr6'L, Nat.reduceLT, and_true, List.append_nil]
          by_cases h8i : i = 8
          · subst h8i; simp
          · by_cases h0i : i = 0
            · subst h0i; simp
            · by_cases h10i : i = 10
              · subst h10i; simp
              · simp only [h8i, h0i, h10i, ↓reduceIte]; rw [hr6'get]
                by_cases h1i : i = 1 <;> by_cases h4i : i = 4 <;> by_cases h7i : i = 7 <;>
                  by_cases h9i : i = 9 <;> simp [h0i, h1i, h4i, h7i, h9i]
        by_cases hwle : w.length ≤ tUnary.length
        · have hdrop : w.drop tUnary.length = [] := List.drop_eq_nil_of_le hwle
          have htake : w.take tUnary.length = w := List.take_of_length_le hwle
          have hr8_0 : r8.getD 0 [] = [] := by rw [hr8get]; exact hdrop
          let r9 := r8.set 11 [true]
          have hp0 : ProgExec (fun _ => false) (.popBranch 0 (.push 11 true) .skip .skip) r8 r9 2 [] := by
            refine ProgExec.popEmpty hr8_0 ?_
            have h := ProgExec.push (A := fun _ => false) 11 true r8
            rwa [show r8.getD 11 [] = [] by rw [hr8get]; rfl] at h
          have hr9_11 : r9.getD 11 [] = [true] := by dsimp only [r9]; rw [getD_set_self' (by omega)]
          let r9' := r9.set 11 []
          have hr9'get : ∀ i, r9'.getD i [] = r8.getD i [] := by
            intro i; dsimp only [r9', r9]
            simp only [getD_set_ite, List.length_set, hr8L, Nat.reduceLT, and_true]
            by_cases h11i : i = 11
            · subst h11i; simp only [↓reduceIte]; rw [hr8get]; rfl
            · simp [h11i]
          obtain ⟨tB, rFin, htB, hexB, hFiff⟩ := univInitBankProg_exec nrW codeW tUnary x w z.length r9'
            (by simp [r9', r9, hr8L]) (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; exact congrArg List.reverse htake) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl) (by rw [hr9'get, hr8get]; rfl)
            (by rw [hr9'get, hr8get]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
          refine ⟨t3 + (9 * tUnary.length + 2 + (tBC + (2 + (tB + 1))) + 1), rFin,
            by nlinarith only [ht3, htBC, htB, hrlen, hrtle],
            ProgExec.seq hex3 (ProgExec.popTrue hr6_11 (ProgExec.seq hcp4 (ProgExec.seq hexBC
              (ProgExec.seq hp0 (ProgExec.popTrue hr9_11 hexB))))), ?_⟩
          rw [hFiff]; exact ⟨fun h => ⟨hwle, h⟩, fun h => h.2⟩
        · have hdropNe : w.drop tUnary.length ≠ [] := by
            intro h; have := List.length_drop (l := w) (i := tUnary.length); rw [h] at this; simp at this; omega
          cases hdc : w.drop tUnary.length with
          | nil => exact absurd hdc hdropNe
          | cons bd td =>
            have hr8_0 : r8.getD 0 [] = bd :: td := by rw [hr8get]; exact hdc
            let r9 := r8.set 0 td
            have hp0 : ProgExec (fun _ => false) (.popBranch 0 (.push 11 true) .skip .skip) r8 r9 2 [] := by
              cases bd
              · exact ProgExec.popFalse hr8_0 (ProgExec.skip _)
              · exact ProgExec.popTrue hr8_0 (ProgExec.skip _)
            have hr9_11 : r9.getD 11 [] = [] := by dsimp only [r9]; rw [getD_set_ne' (by omega), hr8get]; rfl
            refine ⟨t3 + (9 * tUnary.length + 2 + (tBC + (2 + (1 + 1))) + 1), r9,
              by nlinarith only [ht3, htBC, hrlen, hrtle],
              ProgExec.seq hex3 (ProgExec.popTrue hr6_11 (ProgExec.seq hcp4 (ProgExec.seq hexBC
                (ProgExec.seq hp0 (ProgExec.popEmpty hr9_11 (ProgExec.skip r9)))))), ?_⟩
            have hr9_5 : r9.getD 5 [] = [] := by dsimp only [r9]; rw [getD_set_ne' (by omega), hr8get]; rfl
            rw [hr9_5]; simp [hwle]
    have hD1 := decWordProg_exec (fun _ => false) 7 6 11 12 13
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) r1' (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hr1'get]; rfl) (by rw [hr1'get]; rfl) (by rw [hr1'get]; rfl) (by rw [hr1'get]; rfl)
    rw [show r1'.getD 7 [] = z by rw [hr1'get]; rfl] at hD1
    cases hdpZ : decPair z with
    | none =>
      simp only [hdpZ] at hD1 ⊢
      obtain ⟨t1, r2, ht1, _, h2Ok, _, _, h2oth, hex1⟩ := hD1
      refine ⟨t0 + (t1 + (1 + 1) + 1), r2, by rw [← hpb]; nlinarith only [ht0, ht1],
        ProgExec.seq hex0 (ProgExec.popTrue hr1_11 (ProgExec.seq hex1 (ProgExec.popEmpty h2Ok (ProgExec.skip r2)))), ?_⟩
      rw [h2oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr1'get]; simp
    | some pz =>
      rcases pz with ⟨codeEnc, rest⟩
      simp only [hdpZ] at hD1 ⊢
      obtain ⟨t1, ht1, hex1⟩ := hD1
      have hzlen : z.length = 2 * codeEnc.length + 2 + rest.length := by
        rw [(decPair_eq_some_iff z codeEnc rest).mp hdpZ, encPair_length]
      let r2 := ((r1'.set 7 rest).set 6 codeEnc).set 11 [true]
      have hr2_11 : r2.getD 11 [] = [true] := by dsimp only [r2]; rw [getD_set_self' (by simp [hr1'L])]
      let r2' := r2.set 11 []
      have hr2'L : r2'.length = 17 := by simp [r2', r2, hr1'L]
      have hr2'get : ∀ i, r2'.getD i [] =
          if i = 0 then w else if i = 6 then codeEnc else if i = 7 then rest else [] := by
        intro i; dsimp only [r2', r2]
        simp only [getD_set_ite, List.length_set, hr1'L, Nat.reduceLT, and_true]
        by_cases h11i : i = 11
        · subst h11i; simp
        · by_cases h6i : i = 6
          · subst h6i; simp
          · by_cases h7i : i = 7
            · subst h7i; simp
            · simp only [h11i, h6i, h7i, ↓reduceIte]; rw [hr1'get]; by_cases h0i : i = 0 <;> simp [h0i, h7i]
      have hD2 := decWordProg_exec (fun _ => false) 6 9 11 12 13
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) r2' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hr2'get]; rfl) (by rw [hr2'get]; rfl) (by rw [hr2'get]; rfl) (by rw [hr2'get]; rfl)
      rw [show r2'.getD 6 [] = codeEnc by rw [hr2'get]; rfl] at hD2
      cases hdpC : decPair codeEnc with
      | none =>
        simp only [hdpC] at hD2
        obtain ⟨t2, r3, ht2, _, h3Ok, _, _, h3oth, hex2⟩ := hD2
        refine ⟨t0 + (t1 + (t2 + (1 + 1) + 1) + 1), r3, by rw [← hpb]; nlinarith only [ht0, ht1, ht2, hzlen],
          ProgExec.seq hex0 (ProgExec.popTrue hr1_11 (ProgExec.seq hex1 (ProgExec.popTrue hr2_11
            (ProgExec.seq hex2 (ProgExec.popEmpty h3Ok (ProgExec.skip r3)))))), ?_⟩
        rw [h3oth 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr2'get]
        simp only [Nat.reduceEqDiff, ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]
        cases decPair rest with
        | none => exact id
        | some pr => exact fun h => decMachine_none_no_accept hdpC h.2
      | some pc =>
        rcases pc with ⟨nrW, codeW⟩
        simp only [hdpC] at hD2
        obtain ⟨t2, ht2, hex2⟩ := hD2
        have hclen : codeEnc.length = 2 * nrW.length + 2 + codeW.length := by
          rw [(decPair_eq_some_iff codeEnc nrW codeW).mp hdpC, encPair_length]
        let r3 := ((r2'.set 6 codeW).set 9 nrW).set 11 [true]
        have hr3_11 : r3.getD 11 [] = [true] := by dsimp only [r3]; rw [getD_set_self' (by simp [hr2'L])]
        let r3' := r3.set 11 []
        have hr3'L : r3'.length = 17 := by simp [r3', r3, hr2'L]
        have hr3'get : ∀ i, r3'.getD i [] =
            if i = 0 then w else if i = 6 then codeW else if i = 7 then rest else if i = 9 then nrW else [] := by
          intro i; dsimp only [r3', r3]
          simp only [getD_set_ite, List.length_set, hr2'L, Nat.reduceLT, and_true]
          by_cases h11i : i = 11
          · subst h11i; simp
          · by_cases h9i : i = 9
            · subst h9i; simp
            · by_cases h6i : i = 6
              · subst h6i; simp
              · simp only [h11i, h9i, h6i, ↓reduceIte]; rw [hr2'get]
                by_cases h0i : i = 0 <;> by_cases h7i : i = 7 <;> simp [h0i, h6i, h7i]
        have hcp1 := copyAppend_exec (fun _ => false) 6 1 12 (by omega) (by omega) (by omega) r3'
          (by omega) (by omega) (by omega) (by rw [hr3'get]; rfl)
        rw [show r3'.getD 6 [] = codeW by rw [hr3'get]; rfl, show r3'.getD 1 [] = [] by rw [hr3'get]; rfl,
          List.append_nil] at hcp1
        let r4 := r3'.set 1 codeW
        have hr4L : r4.length = 17 := by simp [r4, hr3'L]
        have hc6 := clearReg_exec (fun _ => false) 6 r4 (by omega)
        rw [show r4.getD 6 [] = codeW by dsimp only [r4]; rw [getD_set_ne' (by omega), hr3'get]; rfl] at hc6
        let r5 := r4.set 6 []
        have hr5L : r5.length = 17 := by simp [r5, hr4L]
        have hr5get : ∀ i, r5.getD i [] =
            if i = 0 then w else if i = 1 then codeW else if i = 7 then rest else if i = 9 then nrW else [] := by
          intro i; dsimp only [r5, r4]
          simp only [getD_set_ite, List.length_set, hr3'L, Nat.reduceLT, and_true]
          by_cases h6i : i = 6
          · subst h6i; simp
          · by_cases h1i : i = 1
            · subst h1i; simp
            · simp only [h6i, h1i, ↓reduceIte]; rw [hr3'get]
              by_cases h0i : i = 0 <;> by_cases h7i : i = 7 <;> by_cases h9i : i = 9 <;> simp [h0i, h6i, h7i, h9i]
        obtain ⟨tP2, rFin, htP2, hexP2, hFiff⟩ := hphase2 r5 nrW codeW rest hr5L hr5get (by omega) (by omega) (by omega)
        have hdecM : decMachine codeEnc = ⟨nrW.length, (decWordList codeW).map decInstr⟩ := by
          simp [decMachine, hdpC]
        refine ⟨t0 + (t1 + (t2 + (9 * codeW.length + 2 + (4 * codeW.length + 1 + tP2) + 1) + 1) + 1), rFin,
          by rw [← hpb]; nlinarith only [ht0, ht1, ht2, htP2, hzlen, hclen],
          ProgExec.seq hex0 (ProgExec.popTrue hr1_11 (ProgExec.seq hex1 (ProgExec.popTrue hr2_11
            (ProgExec.seq hex2 (ProgExec.popTrue hr3_11 (ProgExec.seq hcp1 (ProgExec.seq hc6 hexP2))))))), ?_⟩
        rw [hFiff, hdecM]
  refine ⟨V, 4002, 2, hqfV, ?_, ?_⟩
  · intro z w _
    obtain ⟨t, rFin, ht, hex, _⟩ := hexec z w
    have htm : t + 2 ≤ polyBound 4002 2 z.length := by unfold polyBound at ht ⊢; nlinarith
    exact ⟨!(rFin.getD 5 []).isEmpty, [], runWithTrace_mono V (fun _ => false) (encPair z w) htm
      (progToMachine_runWithTrace (numRegs := 16) (outReg := 5) (p := univVerifProg) hex)⟩
  · intro z
    constructor
    · intro hU
      unfold U_NP at hU
      cases hdpZ : decPair z with
      | none => simp [hdpZ] at hU
      | some pz =>
        rcases pz with ⟨codeEnc, rest⟩
        simp only [hdpZ] at hU
        cases hdpR : decPair rest with
        | none => simp [hdpR] at hU
        | some pr =>
          rcases pr with ⟨tUnary, x⟩
          simp only [hdpR, decide_eq_true_eq] at hU
          obtain ⟨w, hwle, hacc⟩ := hU
          have hzlen : z.length = 2 * codeEnc.length + 2 + rest.length := by
            rw [(decPair_eq_some_iff z codeEnc rest).mp hdpZ, encPair_length]
          have hrlen : rest.length = 2 * tUnary.length + 2 + x.length := by
            rw [(decPair_eq_some_iff rest tUnary x).mp hdpR, encPair_length]
          have hwPB : w.length ≤ polyBound 4002 2 z.length := by unfold polyBound; nlinarith
          obtain ⟨t, rFin, ht, hex, hiff⟩ := hexec z w
          simp only [hdpZ, hdpR] at hiff
          have htrue : (!(rFin.getD 5 []).isEmpty) = true := hiff.mpr ⟨hwle, hacc⟩
          have htm : t + 2 ≤ polyBound 4002 2 z.length := by unfold polyBound at ht ⊢; nlinarith
          refine ⟨w, hwPB, [], runWithTrace_mono V (fun _ => false) (encPair z w) htm ?_⟩
          have hrun := progToMachine_runWithTrace (numRegs := 16) (outReg := 5) (p := univVerifProg) hex
          rw [htrue, List.reverse_nil] at hrun; exact hrun
    · rintro ⟨w, _, tr, hrun⟩
      obtain ⟨t, rFin, ht, hex, hiff⟩ := hexec z w
      have hrun2 := progToMachine_runWithTrace (numRegs := 16) (outReg := 5) (p := univVerifProg) hex
      have h1 := runWithTrace_mono V (fun _ => false) (encPair z w)
        (le_max_left (polyBound 4002 2 z.length) (t + 2)) hrun
      have h2 := runWithTrace_mono V (fun _ => false) (encPair z w)
        (le_max_right (polyBound 4002 2 z.length) (t + 2)) hrun2
      have hdet := Option.some.inj (h1.symm.trans h2)
      have htrue : (!(rFin.getD 5 []).isEmpty) = true := (Prod.mk.inj hdet).1.symm
      have hspec := hiff.mp htrue
      unfold U_NP
      cases hdpZ : decPair z with
      | none => simp [hdpZ] at hspec
      | some pz =>
        rcases pz with ⟨codeEnc, rest⟩
        simp only [hdpZ] at hspec ⊢
        cases hdpR : decPair rest with
        | none => simp [hdpR] at hspec
        | some pr =>
          rcases pr with ⟨tUnary, x⟩
          simp only [hdpR] at hspec ⊢
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨w, hspec.1, hspec.2⟩

private def pushWordProg (r : Nat) : Word → Prog
  | [] => .skip
  | b :: tl => .seq (pushWordProg r tl) (.push r b)

private theorem pushWordProg_exec (A : Word → Bool) (r : Nat) (w : Word) :
    ∀ (regs : List Word), r < regs.length →
      ProgExec A (pushWordProg r w) regs (regs.set r (w ++ regs.getD r [])) (w.length + 1) [] := by
  induction w with
  | nil =>
    intro regs hr
    have heq : regs.set r ([] ++ regs.getD r []) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      rw [getD_set_ite]; by_cases hi : i = r <;> simp [hi, hr]
    rw [heq]; exact ProgExec.skip regs
  | cons b tl ih =>
    intro regs hr
    have h1 := ih regs hr
    have h2 := ProgExec.push (A := A) r b (regs.set r (tl ++ regs.getD r []))
    rw [getD_set_self' hr] at h2
    have heq : (regs.set r (tl ++ regs.getD r [])).set r (b :: (tl ++ regs.getD r [])) =
        regs.set r ((b :: tl) ++ regs.getD r []) := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [getD_set_ite, List.length_set, List.cons_append]
      by_cases hi : i = r <;> simp [hi, hr]
    rw [heq] at h2
    have htm : tl.length + 1 + 1 = (b :: tl).length + 1 := by simp
    rw [← htm]
    exact ProgExec.seq h1 h2

/-- Every language `H ∈ InNP` polynomial-time Turing-reduces to the universal `NP` helper `U_NP`. -/
theorem inNP_red_u_np {H : Word → Bool} (hH : InNP H) : TuringPolyRed H U_NP := by
  obtain ⟨V, c, d, hqfV, _, hIff⟩ := hH
  let codeEnc := encMachine V
  let p : Prog :=
    .seq (polyUnaryProg c d 0 1 2 3 4 5 6)
      (.seq (copyAppend 0 7 4)
        (.seq (encWordProg 1 7 4)
          (.seq (pushWordProg 8 codeEnc)
            (.seq (encWordProg 8 7 4)
              (.query 7 .skip (.push 9 true))))))
  let M := progToMachine 9 9 p
  obtain ⟨cp, dp, hpolyExec⟩ := polyUnaryProg_exec U_NP c d 0 1 2 3 4 5 6
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let c2 := 10 * c + 20 * codeEnc.length + 40
  let cT := cp + c2
  let dT := max dp (d + 1)
  refine ⟨M, cT, dT, fun x => ?_⟩
  let r0 : List Word := x :: List.replicate 9 []
  have hr0L : r0.length = 10 := rfl
  obtain ⟨u, tP, hulen, htP, hexP⟩ := hpolyExec r0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl rfl rfl rfl rfl rfl
  rw [show r0.getD 0 [] = x from rfl] at htP hulen
  let r1 := r0.set 1 u
  have hcp0 := copyAppend_exec U_NP 0 7 4 (by omega) (by omega) (by omega) r1
    (by simp [r1, hr0L]) (by simp [r1, hr0L]) (by simp [r1, hr0L])
    (by dsimp only [r1]; rw [getD_set_ne' (by omega)]; rfl)
  rw [show r1.getD 0 [] = x by dsimp only [r1]; rw [getD_set_ne' (by omega)]; rfl,
    show r1.getD 7 [] = [] by dsimp only [r1]; rw [getD_set_ne' (by omega)]; rfl, List.append_nil] at hcp0
  let r2 := r1.set 7 x
  have henc1 := encWordProg_exec U_NP 1 7 4 (by omega) (by omega) (by omega) r2
    (by simp [r2, r1, hr0L]) (by simp [r2, r1, hr0L]) (by simp [r2, r1, hr0L])
    (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]; rfl)
  rw [show r2.getD 1 [] = u by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)],
    show r2.getD 7 [] = x by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hr0L])]] at henc1
  let r3 := r2.set 7 (encPair u x)
  have hpu8 := pushWordProg_exec U_NP 8 codeEnc r3 (by simp [r3, r2, r1, hr0L])
  have hr3_8 : r3.getD 8 [] = [] := by
    dsimp only [r3, r2, r1]
    rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega)]; rfl
  rw [hr3_8, List.append_nil] at hpu8
  let r4 := r3.set 8 codeEnc
  have henc2 := encWordProg_exec U_NP 8 7 4 (by omega) (by omega) (by omega) r4
    (by simp [r4, r3, r2, r1, hr0L]) (by simp [r4, r3, r2, r1, hr0L]) (by simp [r4, r3, r2, r1, hr0L])
    (by dsimp only [r4, r3, r2, r1]; simp only [getD_set_ite, List.length_set, hr0L,
          Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl)
  have hr4_8 : r4.getD 8 [] = codeEnc := by
    dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hr0L])]
  have hr4_7 : r4.getD 7 [] = encPair u x := by
    dsimp only [r4]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r2, r1, hr0L])]
  rw [hr4_8, hr4_7] at henc2
  let q := encPair codeEnc (encPair u x)
  let r5 := r4.set 7 q
  have hUq : U_NP q = H x := by
    unfold U_NP; simp only [q, decPair_encPair]
    cases hHx : H x
    · rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]; intro hex
      rw [decMachine_encMachine hqfV, hulen] at hex
      have htrue := (hIff x).mpr hex; rw [hHx] at htrue; cases htrue
    · rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      rw [decMachine_encMachine hqfV, hulen]; exact (hIff x).mp hHx
  have hr5_7 : r5.getD 7 [] = q := by dsimp only [r5]; rw [getD_set_self' (by simp [r4, r3, r2, r1, hr0L])]
  have hr5_9 : r5.getD 9 [] = [] := by
    dsimp only [r5, r4, r3, r2, r1]
    simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl
  let rFin := if H x then r5.set 9 [true] else r5
  have hqExec : ProgExec U_NP (.query 7 .skip (.push 9 true)) r5 rFin 2 [(q, H x)] := by
    have hbr : ProgExec U_NP (if U_NP (r5.getD 7 []) then .push 9 true else .skip) r5 rFin 1 [] := by
      rw [hr5_7, hUq]; dsimp only [rFin]; cases H x
      · exact ProgExec.skip r5
      · have h := ProgExec.push (A := U_NP) 9 true r5; rwa [hr5_9] at h
    have hq := ProgExec.query (A := U_NP) (r := 7) (f := .skip) (t := .push 9 true) (regs := r5) hbr
    rwa [hr5_7, hUq] at hq
  have hexAll := ProgExec.seq hexP (ProgExec.seq hcp0 (ProgExec.seq henc1
    (ProgExec.seq hpu8 (ProgExec.seq henc2 hqExec))))
  have hout : (!(rFin.getD 9 []).isEmpty) = H x := by
    dsimp only [rFin]; cases H x
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hr5_9]; rfl
    · simp only [↓reduceIte]; rw [getD_set_self' (by simp [r5, r4, r3, r2, r1, hr0L])]; rfl
  have hrun := progToMachine_runWithTrace (numRegs := 9) (outReg := 9) (p := p) hexAll
  rw [hout] at hrun
  have htm : tP + (9 * x.length + 2 + (10 * u.length + 4 + (codeEnc.length + 1 +
      (10 * codeEnc.length + 4 + 2)))) + 2 ≤ polyBound cT dT x.length := by
    have hpow : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    have hlin : x.length ≤ (x.length + 1) ^ (d + 1) :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (Nat.succ_ne_zero d) _)
    have hpb1 : polyBound c d x.length ≤ c * (x.length + 1) ^ (d + 1) + c := by
      unfold polyBound; exact Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c
    have hpb2 : 10 * polyBound c d x.length + 10 * x.length + 11 * codeEnc.length + 15 ≤
        polyBound c2 (d + 1) x.length := by
      unfold polyBound; dsimp only [c2]
      have hge1 : 1 ≤ (x.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith only [hpow, hlin, hge1]
    have hT : polyBound cp dp x.length + polyBound c2 (d + 1) x.length ≤ polyBound cT dT x.length := by
      unfold polyBound; dsimp only [cT, dT]
      have hp1 : (x.length + 1) ^ dp ≤ (x.length + 1) ^ max dp (d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hp2 : (x.length + 1) ^ (d + 1) ≤ (x.length + 1) ^ max dp (d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      nlinarith only [hp1, hp2]
    omega
  exact ⟨_, runWithTrace_mono M U_NP x htm hrun⟩

/-- **Schöning (1985), Theorem 1 (Universal Oracle Form):**
    Two-sided robust helping with the single universal `NP` helper `U_NP` captures `NP ∩ co-NP`
    exactly. -/
theorem schoning85_phelp_universal_np_eq_np_inter_conp (L : Word → Bool) :
    InPHelp U_NP L ↔ InNP L ∧ InCoNP L := by
  constructor
  · exact schoning85_phelp_subset_np_inter_conp
  · intro h
    obtain ⟨H, hH_np, hHelp⟩ := schoning85_np_inter_conp_subset_phelp h
    exact inPHelp_mono_turing (inNP_red_u_np hH_np) hHelp

/-- **Schöning (1985), Theorem 2 (Universal Oracle Form):**
    One-sided robust helping with the single universal `NP` helper `U_NP` captures `NP` exactly. -/
theorem schoning85_p1help_universal_np_eq_np (L : Word → Bool) :
    InP1Help U_NP L ↔ InNP L := by
  constructor
  · exact schoning85_p1help_subset_np
  · intro h
    obtain ⟨H, hH_np, hHelp⟩ := schoning85_np_subset_p1help h
    exact inP1Help_mono_turing (inNP_red_u_np hH_np) hHelp

/-- **Schöning (1985), Structural Equivalence 3:**
    `NP = co-NP` holds if and only if two-sided and one-sided robust helping coincide for `U_NP`. -/
theorem schoning85_np_eq_conp_iff_help_eq_1help :
    (∀ L, InNP L ↔ InCoNP L) ↔ (∀ L, InPHelp U_NP L ↔ InP1Help U_NP L) := by
  constructor
  · intro hEq L
    rw [schoning85_phelp_universal_np_eq_np_inter_conp, schoning85_p1help_universal_np_eq_np]
    exact ⟨fun h => h.1, fun h => ⟨h, (hEq L).mp h⟩⟩
  · intro hHelp L
    constructor
    · intro hNP
      have h1 : InP1Help U_NP L := (schoning85_p1help_universal_np_eq_np L).mpr hNP
      exact ((schoning85_phelp_universal_np_eq_np_inter_conp L).mp ((hHelp L).mpr h1)).2
    · intro hCoNP
      have hNP' : InNP (fun x => !L x) := hCoNP
      have h1 : InP1Help U_NP (fun x => !L x) :=
        (schoning85_p1help_universal_np_eq_np (fun x => !L x)).mpr hNP'
      have hCoCo : InCoNP (fun x => !L x) :=
        ((schoning85_phelp_universal_np_eq_np_inter_conp _).mp ((hHelp _).mpr h1)).2
      simpa [InCoNP, Bool.not_not] using hCoCo

/-! ### Section 2: Five Live `PNP` Bridges & Grand Atlas Theorem -/

section PNPBridges

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
    Finite-list and finite-diagonal regular-language deciders in `PNP.FiniteAutomata` alongside
    Schöning's baseline robust helping containment (`InP ⊆ InPHelp H`) and exact union theorem
    `⋃_H InPHelp H = InNP ∩ InCoNP`. -/
theorem bridge_finite_automata_robust_helping :
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) ∧
    (∀ (H L : Word → Bool), InP L → InPHelp H L) ∧
    (∀ L : Word → Bool, (∃ H, InPHelp H L) ↔ InNP L ∧ InCoNP L) :=
  ⟨fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
   fun H _ hP => inP_subset_inPHelp H hP,
   schoning85_union_phelp_eq_np_inter_conp⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
    Primitive-recursive proof verification (`primrecRel_proof_peano`, `primrecPred_badCode`)
    in `PNP.ComputablePeanoProof` paired with Schöning's one-sided robust helping union and
    universal-oracle characterizations of `InNP`. -/
theorem bridge_computable_peano_proof_helping :
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ L : Word → Bool, (∃ H, InP1Help H L) ↔ InNP L) ∧
    (∀ L : Word → Bool, InP1Help U_NP L ↔ InNP L) :=
  ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   schoning85_union_p1help_eq_np,
   schoning85_p1help_universal_np_eq_np⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
    Alternation-to-space simulation (`sigma_in_dspace`) in `PNP.CKSAPTimeEqPSPACETheorem`
    contrasted with Schöning's polynomial-time Turing closure of `InPHelp H` and its universal
    `NP ∩ co-NP` collapse at `U_NP`. -/
theorem bridge_cks_alternation_vs_helping :
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ {H K L : Word → Bool}, InPHelp H K → TuringPolyRed L K → InPHelp H L) ∧
    (∀ L : Word → Bool, InPHelp U_NP L ↔ InNP L ∧ InCoNP L) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   fun hK hRed => schoning85_phelp_closed_turing hK hRed,
   schoning85_phelp_universal_np_eq_np_inter_conp⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
    Non-uniformity of QBF-collapsing oracles (`bstarQBF_collapsing`,
    `no_uniform_qbf_collapsing_solver`) in `PNP.SelfReduciblePSPACE` contrasted with Schöning's
    sharp separation between unrestricted oracle power (`InPOracle`) and robust helping
    (`InPHelp ⊆ InNP ∩ InCoNP`). -/
theorem bridge_self_reducible_pspace_vs_robust_helping :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∃ H : Word → Bool,
      ¬ InNP H ∧ InPOracle H H ∧ (∀ L, InPHelp H L → InNP L ∧ InCoNP L)) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   nonrobust_escapes_while_robust_bounded⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
    Relativization (`InPA`, `¬RelativizedQ1`–`¬RelativizedQ4`), white-box non-extensionality, and
    Razborov–Rudich natural-proofs anti-largeness from `PNP.GrandBarrierSynthesis` alongside
    Schöning's three unrelativized collapse equivalences for robust helping. -/
theorem bridge_grand_barrier_synthesis_robust_helping [Entailment.Consistent Peano] :
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    ((∀ L, InNP L ∧ InCoNP L → InP L) ↔ (∀ H L, InPHelp H L → InP L)) ∧
    ((∀ L, InNP L → InP L) ↔ (∀ H L, InP1Help H L → InP L)) ∧
    ((∀ L, InNP L ↔ InCoNP L) ↔ (∀ L, InPHelp U_NP L ↔ InP1Help U_NP L)) :=
  let hBar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨hBar.1, hBar.2.1,
   schoning85_p_eq_np_inter_conp_iff_no_helping,
   schoning85_p_eq_np_iff_no_1helping,
   schoning85_np_eq_conp_iff_help_eq_1help⟩

/-- **Schöning (1985) Robust Helping Grand Atlas Theorem:**
    Unified end-to-end packaging of the universal `NP` helper `U_NP`, two-sided and one-sided
    robust helping characterizations, closure and transitivity laws, the three structural
    collapse equivalences, non-robust oracle escape, liar-oracle exponential fallback sharpness,
    exhaustive 128-oracle `decide` witnesses, and all five live `PNP` bridges. -/
theorem schoning85_robust_helping_grand_atlas [Entailment.Consistent Peano] :
    InNP U_NP ∧
    (∀ {H : Word → Bool}, InNP H → TuringPolyRed H U_NP) ∧
    (∀ L : Word → Bool, (∃ H, InPHelp H L) ↔ InNP L ∧ InCoNP L) ∧
    (∀ L : Word → Bool, InPHelp U_NP L ↔ InNP L ∧ InCoNP L) ∧
    (∀ L : Word → Bool, (∃ H, InP1Help H L) ↔ InNP L) ∧
    (∀ L : Word → Bool, InP1Help U_NP L ↔ InNP L) ∧
    (∀ {H K L : Word → Bool}, InPHelp H K → TuringPolyRed L K → InPHelp H L) ∧
    (∀ {H K L : Word → Bool}, InPHelp H K → InPHelp K L → InPHelp H L) ∧
    (∀ (H L : Word → Bool), InPHelp H L ↔ InPHelp H (fun x => !L x)) ∧
    ((∀ L, InNP L ∧ InCoNP L → InP L) ↔ (∀ H L, InPHelp H L → InP L)) ∧
    ((∀ L, InNP L → InP L) ↔ (∀ H L, InP1Help H L → InP L)) ∧
    ((∀ L, InNP L ↔ InCoNP L) ↔ (∀ L, InPHelp U_NP L ↔ InP1Help U_NP L)) ∧
    (∃ H : Word → Bool,
      ¬ InNP H ∧ InPOracle H H ∧ (∀ L, InPHelp H L → InNP L ∧ InCoNP L)) ∧
    (IsRobust fallbackSharpMachine (fun _ => true) ∧
      (∀ x, AcceptsIn fallbackSharpMachine (fun w => w.all id) x (34 * x.length + 20) true) ∧
      (∀ x t, t < 2 ^ x.length →
        runWithTrace fallbackSharpMachine (fun _ => false) x t = none)) ∧
    ((∀ c : Fin 128,
        (runWithTrace wit3Machine (oracleOfFin128 c) [] 50).map Prod.fst = some true) ∧
      (runWithTrace wit3Machine H_wit3_true [] 15).map Prod.fst = some true ∧
      runWithTrace wit3Machine (fun _ => false) [] 25 = none ∧
      (runWithTrace wit3Machine (fun _ => false) [] 50).map Prod.fst = some true) ∧
    (PrimrecRel (Proof (V := Nat) Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ words : List (List Bool),
        Language.IsRegular ({input | input ∈ words} : Language Bool))) :=
  ⟨u_np_in_np,
   fun hH => inNP_red_u_np hH,
   schoning85_union_phelp_eq_np_inter_conp,
   schoning85_phelp_universal_np_eq_np_inter_conp,
   schoning85_union_p1help_eq_np,
   schoning85_p1help_universal_np_eq_np,
   fun hK hRed => schoning85_phelp_closed_turing hK hRed,
   fun hK hL => inPHelp_trans hK hL,
   inPHelp_compl,
   schoning85_p_eq_np_inter_conp_iff_no_helping,
   schoning85_p_eq_np_iff_no_1helping,
   schoning85_np_eq_conp_iff_help_eq_1help,
   nonrobust_escapes_while_robust_bounded,
   lying_oracle_forces_fallback_steps,
   ⟨wit3_robust_all_128, wit3_fast_under_truthful, wit3_slow_under_liar,
     wit3_fallback_succeeds_under_liar⟩,
   ⟨bridge_computable_peano_proof_helping.1,
    bridge_computable_peano_proof_helping.2.1,
    bridge_self_reducible_pspace_vs_robust_helping.1,
    bridge_grand_barrier_synthesis_robust_helping.1.1.1,
    bridge_finite_automata_robust_helping.2.1⟩⟩

end PNPBridges

end Schoning85
