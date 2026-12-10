/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PositiveThresholdCountingCore
import PNP.MonotoneSequentMLKCore

/-!
# Das–Delkos (2025): Threshold Merging/Splitting & Polynomial `eLNDT+` Proofs of `PHP_n` (`§5`)

This module formalizes Section 5 of Anupam Das and Avgerinos Delkos, *Proof complexity of positive
branching programs*, *Logical Methods in Computer Science* **21(1):23** (2025, pp. 23:1–23:35,
`https://doi.org/10.46298/lmcs-21(1:23)2025`), proving polynomial-size `eLNDT+` derivations of the
propositional pigeonhole principle directly onto live `MonotoneSequentMLKCore.phpMonotoneSequent`
with zero sorting networks and zero expanders:

- Threshold merging and splitting (`Lemma 5.4` (1)–(2)), singleton equivalence (`Eq. 5.1`),
  membership implication (`Lemma 5.5`), row-sum derivation (`Proposition 5.6`), collision
  extraction (`Lemmas 5.7–5.8`), column-collision derivation (`Proposition 5.9`), faithful bridge
  `monoFormToPosENDT` / `monoSeqToPosENDT` onto live `MonotoneSequentMLKCore.phpMonotoneSequent`,
  and **`Theorem 5.2`** (explicit polynomial-size `eLNDT+` proofs of both
  `monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)` and the single-disjunction
  `Definition 5.1` encoding `phpDef51Seq n`).

## References

- Anupam Das and Avgerinos Delkos (2025), *Proof complexity of positive branching programs*,
  *Logical Methods in Computer Science* **21(1):23**, pp. 23:1–23:35,
  `https://doi.org/10.46298/lmcs-21(1:23)2025`.
- Albert Atserias, Nicola Galesi, and Ricard Gavaldà (2001), *Monotone proofs of the pigeon hole
  principle*, *Math. Log. Q.* **47(4)**:461–474.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PositiveThresholdCountingAndPHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore
open PNP.PositiveBranchingSequentCore
open PNP.PositiveThresholdCountingCore
open PNP.MonotoneSequentMLK

/-! ## Section 3: Merging, Splitting, & Polynomial `eLNDT+` Proofs of `PHP_n` (`§5`) -/

/-- **Lemma 5.4(1) (Das–Delkos 2025 — Merging Thresholds):**
Derives `t^p_k, t^q_l ⊢ t^{p ++ q}_{k + l}` for all `k l : Nat` in polynomial DAG size
`≤ 80 * (p.length + 1) * (k + 1) + 20 * (p.length + 1) ^ 2`. -/
theorem posBuf_lemma54_1 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p q : List (Fin n)) (k l : Nat)
    (_hcovP : ∀ j : Int, -1 ≤ j → j ≤ (k : Int) → ∃ i, ht.idx p j = some i)
    (_hcovPQ : ∀ j : Int, (l : Int) - 1 ≤ j → j ≤ ((k + l : Nat) : Int) →
      ∃ i, ht.idx (p ++ q) j = some i)
    {iP iQ iPQ : Nat}
    (hP : ht.idx p (k : Int) = some iP) (hQ : ht.idx q (l : Int) = some iQ)
    (hPQ : ht.idx (p ++ q) ((k + l : Nat) : Int) = some iPQ) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.ext iP, .ext iQ], [.ext iPQ]⟩ ∧
      b'.size ≤ b.size + 80 * (p.length + 1) * (k + 1) + 20 * (p.length + 1) ^ 2 := by
  have hiQlt := ht.idx_lt hQ
  obtain ⟨b0, h0e, h0neg, h0z⟩ := posBuf_thresh_neg_refute_suffixes ht b p (-1) (by omega)
  have hmain : ∀ m : Nat, m ≤ p.length →
      ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
        (∀ j : Nat, j ≤ k →
          ∀ xP xPQ,
            ht.idx (p.drop (p.length - m)) (j : Int) = some xP →
            ht.idx (p.drop (p.length - m) ++ q) ((j + l : Nat) : Int) = some xPQ →
            ∃ idx, b1.seqAt idx = some ⟨[.ext xP, .ext iQ], [.ext xPQ]⟩) ∧
        b1.size ≤ b0.size + (m + 1) * (80 * (k + 1)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        have hloop : ∀ lim : Nat, lim ≤ k + 1 →
            ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
              (∀ j : Nat, j < lim →
                ∀ xP xPQ, ht.idx [] (j : Int) = some xP →
                  ht.idx q ((j + l : Nat) : Int) = some xPQ →
                  ∃ idx, b1.seqAt idx = some ⟨[.ext xP, .ext iQ], [.ext xPQ]⟩) ∧
              b1.size ≤ b0.size + lim * 80 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b0, PosELNDTBuf.Extends.refl b0, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              cases hxP : ht.idx [] (s : Int) with
              | none =>
                  refine ⟨b1, h1e, fun j hj xP' xPQ' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxP] at h1'; cases h1'
                  · exact h1c j (by omega) xP' xPQ' h1' h2'
              | some xP =>
              cases hxPQ : ht.idx q ((s + l : Nat) : Int) with
              | none =>
                  refine ⟨b1, h1e, fun j hj xP' xPQ' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxPQ] at h2'; cases h2'
                  · exact h1c j (by omega) xP' xPQ' h1' h2'
              | some xPQ =>
                  cases s with
                  | zero =>
                      have hxPQ_eq : xPQ = iQ := by
                        simp only [Nat.zero_add] at hxPQ; rw [hQ, Option.some.injEq] at hxPQ
                        exact hxPQ.symm
                      subst xPQ
                      obtain ⟨idQ, hidQ⟩ := (hExt.of_extends (h0e.trans h1e)) iQ hiQlt
                      have hwf : posSeqWF env ⟨[.ext xP, .ext iQ], [.ext iQ]⟩ = true := by
                        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
                          ht.idx_lt hxP, hiQlt]
                      obtain ⟨b2, idx, h2e, h2s, h2z⟩ := posBuf_push_struct b1
                        ⟨[.ext xP, .ext iQ], [.ext iQ]⟩ hidQ hwf
                        (fun X hX => by
                          obtain rfl := List.mem_singleton.mp hX
                          exact List.mem_cons_of_mem _ List.mem_cons_self)
                        (fun _ h => h)
                      refine ⟨b2, h1e.trans h2e, fun j hj xP' xPQ' h1' h2' => ?_, ?_⟩
                      · have : j = 0 := by omega
                        subst this; rw [hxP, Option.some.injEq] at h1'
                        rw [hxPQ, Option.some.injEq] at h2'
                        subst h1'; subst h2'; exact ⟨idx, h2s⟩
                      · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                          List.sum_nil, Nat.add_zero, ENDTForm.size] at h2z; omega
                  | succ s' =>
                      have hdef := ht.def_nil_ne ((s' + 1 : Nat) : Int) xP (by omega) hxP
                      have hwf0 : posSeqWF env ⟨[.const false, .ext iQ], [.ext xPQ]⟩ = true := by
                        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hiQlt,
                          ht.idx_lt hxPQ]
                      obtain ⟨b2, i0, h2e, h2s, h2z⟩ :=
                        posBuf_push_axFalse b1 _ hwf0 List.mem_cons_self
                      have hwf1 : posSeqWF env ⟨[.ext xP, .ext iQ], [.ext xPQ]⟩ = true := by
                        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
                          ht.idx_lt hxP, hiQlt, ht.idx_lt hxPQ]
                      obtain ⟨b3, i1, h3e, h3s, h3z⟩ := posBuf_push_extL b2 _ h2s hdef hwf1
                        List.mem_cons_self
                        (fun X hX => by
                          rcases List.mem_cons.mp hX with rfl | hX'
                          · exact List.mem_cons_self
                          · obtain rfl := List.mem_singleton.mp hX'
                            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                        (fun _ h => h)
                      refine ⟨b3, h1e.trans (h2e.trans h3e), fun j hj xP' xPQ' h1' h2' => ?_, ?_⟩
                      · by_cases htop : j = s' + 1
                        · subst htop; rw [hxP, Option.some.injEq] at h1'
                          rw [hxPQ, Option.some.injEq] at h2'; subst h1'; subst h2'; exact ⟨i1, h3s⟩
                        · obtain ⟨idx, hidx⟩ := h1c j (by omega) xP' xPQ' h1' h2'
                          exact ⟨idx, (h2e.trans h3e) _ _ hidx⟩
                      · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                          List.sum_nil, Nat.add_zero, ENDTForm.size] at h2z h3z; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (k + 1) (Nat.le_refl _)
        refine ⟨b1, h1e, fun j hj xP xPQ h1' h2' => ?_, by omega⟩
        rw [hdrop] at h1'; rw [hdrop, List.nil_append] at h2'; exact h1c j (by omega) xP xPQ h1' h2'
    | succ m' ihm =>
        intro hm
        obtain ⟨b1, h1e, h1c, h1z⟩ := ihm (Nat.le_of_succ_le hm)
        set d := p.length - (m' + 1)
        have hdlt : d < p.length := by omega
        have hd1 : d + 1 = p.length - m' := by omega
        have hdrop : p.drop d = p[d] :: p.drop (p.length - m') := by
          rw [← hd1]; exact List.drop_eq_getElem_cons hdlt
        have hloop : ∀ lim : Nat, lim ≤ k + 1 →
            ∃ b2 : PosELNDTBuf n env, b1.Extends b2 ∧
              (∀ j : Nat, j < lim →
                ∀ xP xPQ, ht.idx (p.drop d) (j : Int) = some xP →
                  ht.idx (p.drop d ++ q) ((j + l : Nat) : Int) = some xPQ →
                  ∃ idx, b2.seqAt idx = some ⟨[.ext xP, .ext iQ], [.ext xPQ]⟩) ∧
              b2.size ≤ b1.size + lim * 80 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b1, PosELNDTBuf.Extends.refl b1, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b2, h2e, h2c, h2z⟩ := ihs (Nat.le_of_succ_le hs)
              cases hxP : ht.idx (p.drop d) (s : Int) with
              | none =>
                  refine ⟨b2, h2e, fun j hj xP' xPQ' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxP] at h1'; cases h1'
                  · exact h2c j (by omega) xP' xPQ' h1' h2'
              | some xP =>
              cases hxPQ : ht.idx (p.drop d ++ q) ((s + l : Nat) : Int) with
              | none =>
                  refine ⟨b2, h2e, fun j hj xP' xPQ' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxPQ] at h2'; cases h2'
                  · exact h2c j (by omega) xP' xPQ' h1' h2'
              | some xPQ =>
                  rw [hdrop] at hxP; rw [hdrop, List.cons_append] at hxPQ
                  obtain ⟨a0, a1, ha0, ha1, hdefP⟩ := ht.def_cons p[d] _ _ xP hxP
                  obtain ⟨c0, c1, hc0, hc1, hdefPQ⟩ := ht.def_cons p[d] _ _ xPQ hxPQ
                  obtain ⟨jA, hjA⟩ := h1c s (by omega) a0 c0 ha0 hc0
                  have hpremB : ∃ (b2' : PosELNDTBuf n env) (jB : Nat), b2.Extends b2' ∧
                      b2'.seqAt jB = some ⟨[.ext a1, .ext iQ], [.ext c1]⟩ ∧
                      b2'.size ≤ b2.size + 4 := by
                    cases s with
                    | zero =>
                        have hsub0 : ((0 : Nat) : Int) - 1 = (-1 : Int) := by omega
                        rw [hsub0] at ha1
                        obtain ⟨jNeg, hjNeg⟩ := h0neg (p.length - m') (by omega) a1 ha1
                        have hwfB : posSeqWF env ⟨[.ext a1, .ext iQ], [.ext c1]⟩ = true := by
                          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
                            ht.idx_lt ha1, hiQlt, ht.idx_lt hc1]
                        obtain ⟨b2', jB, h2'e, h2's, h2'z⟩ := posBuf_push_struct b2 _
                          ((h1e.trans h2e) _ _ hjNeg) hwfB
                          (fun X hX => by
                            obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                          (fun _ h => by cases h)
                        refine ⟨b2', jB, h2'e, h2's, ?_⟩
                        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                          List.sum_nil, Nat.add_zero, ENDTForm.size] at h2'z; omega
                    | succ s' =>
                        have hsubA : ((s' + 1 : Nat) : Int) - 1 = (s' : Int) := by omega
                        have hsubC : (((s' + 1) + l : Nat) : Int) - 1 = ((s' + l : Nat) : Int) := by
                          omega
                        rw [hsubA] at ha1; rw [hsubC] at hc1
                        obtain ⟨jB, hjB⟩ := h1c s' (by omega) a1 c1 ha1 hc1
                        exact ⟨b2, jB, PosELNDTBuf.Extends.refl b2, h2e _ _ hjB, by omega⟩
                  obtain ⟨b2', jB, h2'e, h2's, h2'z⟩ := hpremB
                  obtain ⟨b3, jR, h3e, h3s, h3z⟩ := posBuf_lift_pdec_ext b2'
                    (hExt.of_extends (h0e.trans (h1e.trans (h2e.trans h2'e)))) [.ext iQ] [] p[d]
                    ((h2e.trans h2'e) _ _ hjA) h2's hdefP hdefPQ
                    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; rfl)
                    (fun _ h => by cases h)
                    (fun X hX => by
                      obtain rfl := List.mem_singleton.mp hX; simp [ENDTForm.extVarsLt, hiQlt])
                    (fun _ h => by cases h)
                    (ht.idx_lt ha0) (ht.idx_lt ha1) (ht.idx_lt hc0) (ht.idx_lt hc1)
                  refine ⟨b3, h2e.trans (h2'e.trans h3e), fun j hj xP' xPQ' h1' h2' => ?_, ?_⟩
                  · by_cases htop : j = s
                    · subst htop; rw [hdrop, hxP, Option.some.injEq] at h1'
                      rw [hdrop, List.cons_append, hxPQ, Option.some.injEq] at h2'
                      subst h1'; subst h2'; exact ⟨jR, h3s⟩
                    · obtain ⟨idx, hidx⟩ := h2c j (by omega) xP' xPQ' h1' h2'
                      exact ⟨idx, (h2'e.trans h3e) _ _ hidx⟩
                  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      Nat.add_zero, ENDTForm.size] at h3z; omega
        obtain ⟨b2, h2e, h2c, h2z⟩ := hloop (k + 1) (Nat.le_refl _)
        refine ⟨b2, h1e.trans h2e, fun j hj => h2c j (by omega), ?_⟩
        have hstep : (m' + 1) * (80 * (k + 1)) + (k + 1) * 80 =
            (m' + 1 + 1) * (80 * (k + 1)) := by ring
        omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hmain p.length (Nat.le_refl _)
  have hsub0 : p.length - p.length = 0 := Nat.sub_self _
  rw [hsub0, List.drop_zero] at h1c
  obtain ⟨idx, hidx⟩ := h1c k (Nat.le_refl k) iP iPQ hP hPQ
  exact ⟨b1, idx, h0e.trans h1e, hidx, by nlinarith only [h0z, h1z]⟩

/-- **Lemma 5.4(2) (Das–Delkos 2025 — Splitting Thresholds):**
Derives `t^{p ++ q}_{k + l} ⊢ t^p_{k + 1}, t^q_l` for all `k l : Nat` in polynomial DAG size
`≤ 80 * (p.length + 1) * (k + 1) + 90 * (q.length + 1) * (k + l + 1) + 55 * (p.length + q.length + 1) ^ 2`. -/
theorem posBuf_lemma54_2 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p q : List (Fin n)) (k l : Nat)
    (hcovQ : ∀ j : Nat, j ≤ k + l → ∃ i, ht.idx q j = some i)
    {iPQ iP iQ : Nat}
    (hPQ : ht.idx (p ++ q) ((k + l : Nat) : Int) = some iPQ)
    (hP : ht.idx p ((k + 1 : Nat) : Int) = some iP)
    (hQ : ht.idx q (l : Int) = some iQ) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.ext iPQ], [.ext iP, .ext iQ]⟩ ∧
      b'.size ≤ b.size + 80 * (p.length + 1) * (k + 1) +
        90 * (q.length + 1) * (k + l + 1) + 55 * (p.length + q.length + 1) ^ 2 := by
  have hiQlt := ht.idx_lt hQ
  have hbaseQ : ∃ b0 : PosELNDTBuf n env, b.Extends b0 ∧
      (∀ j : Nat, j ≤ k → ∀ xQ, ht.idx q ((j + l : Nat) : Int) = some xQ →
        ∃ idx, b0.seqAt idx = some ⟨[.ext xQ], [.ext iQ]⟩) ∧
      b0.size ≤ b.size + 90 * (q.length + 1) * (k + l + 1) + 25 * (q.length + 1) ^ 2 := by
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨idQ, hidQ⟩ := hExt iQ hiQlt
      refine ⟨b, PosELNDTBuf.Extends.refl b, fun j hj xQ hxQ => ?_, by omega⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.zero_add] at hxQ; rw [hQ, Option.some.injEq] at hxQ; subst hxQ
      exact ⟨idQ, hidQ⟩
    · obtain ⟨b1, h1e, h1c, h1z⟩ := posBuf_prop46_2 ht b hExt q (k + l - 1)
        (fun j hj => hcovQ j (by omega))
      have hchain : ∀ s : Nat, s ≤ k →
          ∃ b2 : PosELNDTBuf n env, b1.Extends b2 ∧
          (∀ j : Nat, j ≤ s → ∀ xQ, ht.idx q ((j + l : Nat) : Int) = some xQ →
            ∃ idx, b2.seqAt idx = some ⟨[.ext xQ], [.ext iQ]⟩) ∧
          b2.size ≤ b1.size + 4 * s := by
        intro s
        induction s with
        | zero =>
            intro _
            obtain ⟨idQ, hidQ⟩ := (hExt.of_extends h1e) iQ hiQlt
            refine ⟨b1, PosELNDTBuf.Extends.refl b1, fun j hj xQ hxQ => ?_, by omega⟩
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.zero_add] at hxQ; rw [hQ, Option.some.injEq] at hxQ; subst hxQ
            exact ⟨idQ, hidQ⟩
        | succ s' ihs =>
            intro hs
            obtain ⟨b2, h2e, h2c, h2z⟩ := ihs (Nat.le_of_succ_le hs)
            obtain ⟨xS, hxS⟩ := hcovQ (s' + 1 + l) (by omega)
            obtain ⟨xM, hxM⟩ := hcovQ (s' + l) (by omega)
            obtain ⟨jM, hjM⟩ := h2c s' (Nat.le_refl _) xM hxM
            have hstep_eq : ((s' + l + 1 : Nat) : Int) = ((s' + 1 + l : Nat) : Int) := by omega
            obtain ⟨jStep, hjStep⟩ := h1c 0 (s' + l) (Nat.zero_le _) (by omega) xS xM
              (by simpa [hstep_eq] using hxS) (by simpa using hxM)
            have hwf : posSeqWF env ⟨[.ext xS], [.ext iQ]⟩ = true :=
              posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hxS])
                (by simp [ENDTForm.extVarsLt, hiQlt])
            obtain ⟨b3, jF, h3e, h3s, h3z⟩ := posBuf_push_cut b2 (.ext xM) ⟨[.ext xS], [.ext iQ]⟩
              (h2e _ _ hjStep) hjM rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hxM]) hwf
              (fun _ h => h)
              (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (fun _ h => h)
            refine ⟨b3, h2e.trans h3e, fun j hj xQ hxQ => ?_, ?_⟩
            · by_cases htop : j = s' + 1
              · subst htop; rw [hxS, Option.some.injEq] at hxQ; subst hxQ; exact ⟨jF, h3s⟩
              · obtain ⟨idx, hidx⟩ := h2c j (by omega) xQ hxQ; exact ⟨idx, h3e _ _ hidx⟩
            · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, ENDTForm.size] at h3z; omega
      obtain ⟨b2, h2e, h2c, h2z⟩ := hchain k (Nat.le_refl k)
      refine ⟨b2, h1e.trans h2e, h2c, ?_⟩
      have hkl : 1 ≤ k + l := by omega
      have hsub : k + l - 1 + 1 = k + l := by omega
      have hbd : 80 * (q.length + 1) * (k + l - 1 + 1) + 4 * k ≤
          90 * (q.length + 1) * (k + l + 1) := by rw [hsub]; nlinarith only [hkl]
      omega
  obtain ⟨b0, h0e, h0Q, h0z⟩ := hbaseQ
  have hmain : ∀ m : Nat, m ≤ p.length →
      ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
        (∀ j : Nat, j ≤ k →
          ∀ xPQ xP,
            ht.idx (p.drop (p.length - m) ++ q) ((j + l : Nat) : Int) = some xPQ →
            ht.idx (p.drop (p.length - m)) ((j + 1 : Nat) : Int) = some xP →
            ∃ idx, b1.seqAt idx = some ⟨[.ext xPQ], [.ext xP, .ext iQ]⟩) ∧
        b1.size ≤ b0.size + (m + 1) * (80 * (k + 1) + 25 * (p.length + 1)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        have hloop : ∀ lim : Nat, lim ≤ k + 1 →
            ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
              (∀ j : Nat, j < lim →
                ∀ xPQ xP, ht.idx q ((j + l : Nat) : Int) = some xPQ →
                  ht.idx [] ((j + 1 : Nat) : Int) = some xP →
                  ∃ idx, b1.seqAt idx = some ⟨[.ext xPQ], [.ext xP, .ext iQ]⟩) ∧
              b1.size ≤ b0.size + lim * 10 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b0, PosELNDTBuf.Extends.refl b0, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              cases hxPQ : ht.idx q ((s + l : Nat) : Int) with
              | none =>
                  refine ⟨b1, h1e, fun j hj xPQ' xP' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxPQ] at h1'; cases h1'
                  · exact h1c j (by omega) xPQ' xP' h1' h2'
              | some xPQ =>
              cases hxP : ht.idx [] ((s + 1 : Nat) : Int) with
              | none =>
                  refine ⟨b1, h1e, fun j hj xPQ' xP' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxP] at h2'; cases h2'
                  · exact h1c j (by omega) xPQ' xP' h1' h2'
              | some xP =>
                  obtain ⟨jQ, hjQ⟩ := h0Q s (by omega) xPQ hxPQ
                  have hwf : posSeqWF env ⟨[.ext xPQ], [.ext xP, .ext iQ]⟩ = true := by
                    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hxPQ,
                      ht.idx_lt hxP, hiQlt]
                  obtain ⟨b2, idx, h2e, h2s, h2z⟩ := posBuf_push_struct b1 _ (h1e _ _ hjQ) hwf
                    (fun _ h => h)
                    (fun Y hY => by
                      obtain rfl := List.mem_singleton.mp hY
                      exact List.mem_cons_of_mem _ List.mem_cons_self)
                  refine ⟨b2, h1e.trans h2e, fun j hj xPQ' xP' h1' h2' => ?_, ?_⟩
                  · by_cases htop : j = s
                    · subst htop; rw [hxPQ, Option.some.injEq] at h1'
                      rw [hxP, Option.some.injEq] at h2'; subst h1'; subst h2'; exact ⟨idx, h2s⟩
                    · obtain ⟨i', hi'⟩ := h1c j (by omega) xPQ' xP' h1' h2'
                      exact ⟨i', h2e _ _ hi'⟩
                  · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      Nat.add_zero, ENDTForm.size] at h2z; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (k + 1) (Nat.le_refl _)
        refine ⟨b1, h1e, fun j hj xPQ xP h1' h2' => ?_, by omega⟩
        rw [hdrop, List.nil_append] at h1'; rw [hdrop] at h2'; exact h1c j (by omega) xPQ xP h1' h2'
    | succ m' ihm =>
        intro hm
        obtain ⟨b1, h1e, h1c, h1z⟩ := ihm (Nat.le_of_succ_le hm)
        set d := p.length - (m' + 1)
        have hdlt : d < p.length := by omega
        have hd1 : d + 1 = p.length - m' := by omega
        have hdrop : p.drop d = p[d] :: p.drop (p.length - m') := by
          rw [← hd1]; exact List.drop_eq_getElem_cons hdlt
        have h0row : ∃ b1' : PosELNDTBuf n env, b1.Extends b1' ∧
            (∀ x0, ht.idx (p.drop (p.length - m')) 0 = some x0 →
              ∃ idx, b1'.seqAt idx = some ⟨[], [.ext x0]⟩) ∧
            b1'.size ≤ b1.size + 25 * (p.length + 1) := by
          cases hx0 : ht.idx (p.drop (p.length - m')) 0 with
          | none =>
              exact ⟨b1, PosELNDTBuf.Extends.refl b1, (fun _ h => by cases h), by omega⟩
          | some x0 =>
              obtain ⟨b1', idx, h1'e, h1's, h1'z⟩ := posBuf_prop46_1 ht b1
                (hExt.of_extends (h0e.trans h1e)) (p.drop (p.length - m')) x0 hx0
              have hdl : (p.drop (p.length - m')).length ≤ p.length := by simp
              refine ⟨b1', h1'e, fun x0' hx0' => ?_, by omega⟩
              cases hx0'; exact ⟨idx, h1's⟩
        obtain ⟨b1', h1'e, h1'c, h1'z⟩ := h0row
        have hloop : ∀ lim : Nat, lim ≤ k + 1 →
            ∃ b2 : PosELNDTBuf n env, b1'.Extends b2 ∧
              (∀ j : Nat, j < lim →
                ∀ xPQ xP, ht.idx (p.drop d ++ q) ((j + l : Nat) : Int) = some xPQ →
                  ht.idx (p.drop d) ((j + 1 : Nat) : Int) = some xP →
                  ∃ idx, b2.seqAt idx = some ⟨[.ext xPQ], [.ext xP, .ext iQ]⟩) ∧
              b2.size ≤ b1'.size + lim * 80 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b1', PosELNDTBuf.Extends.refl b1', fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b2, h2e, h2c, h2z⟩ := ihs (Nat.le_of_succ_le hs)
              cases hxPQ : ht.idx (p.drop d ++ q) ((s + l : Nat) : Int) with
              | none =>
                  refine ⟨b2, h2e, fun j hj xPQ' xP' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxPQ] at h1'; cases h1'
                  · exact h2c j (by omega) xPQ' xP' h1' h2'
              | some xPQ =>
              cases hxP : ht.idx (p.drop d) ((s + 1 : Nat) : Int) with
              | none =>
                  refine ⟨b2, h2e, fun j hj xPQ' xP' h1' h2' => ?_, by omega⟩
                  by_cases htop : j = s
                  · subst htop; rw [hxP] at h2'; cases h2'
                  · exact h2c j (by omega) xPQ' xP' h1' h2'
              | some xP =>
                  rw [hdrop, List.cons_append] at hxPQ; rw [hdrop] at hxP
                  obtain ⟨a0, a1, ha0, ha1, hdefPQ⟩ := ht.def_cons p[d] _ _ xPQ hxPQ
                  obtain ⟨c0, c1, hc0, hc1, hdefP⟩ := ht.def_cons p[d] _ _ xP hxP
                  obtain ⟨jA, hjA⟩ := h1c s (by omega) a0 c0 ha0 hc0
                  have hpremB : ∃ (b2' : PosELNDTBuf n env) (jB : Nat), b2.Extends b2' ∧
                      b2'.seqAt jB = some ⟨[.ext a1], [.ext c1, .ext iQ]⟩ ∧
                      b2'.size ≤ b2.size + 4 := by
                    cases s with
                    | zero =>
                        have hsub0 : ((0 + 1 : Nat) : Int) - 1 = (0 : Int) := by omega
                        rw [hsub0] at hc1
                        obtain ⟨jT0, hjT0⟩ := h1'c c1 hc1
                        have hwfB : posSeqWF env ⟨[.ext a1], [.ext c1, .ext iQ]⟩ = true := by
                          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
                            ht.idx_lt ha1, ht.idx_lt hc1, hiQlt]
                        obtain ⟨b2', jB, h2'e, h2's, h2'z⟩ := posBuf_push_struct b2 _
                          (h2e _ _ hjT0) hwfB (fun _ h => by cases h)
                          (fun Y hY => by
                            obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                        refine ⟨b2', jB, h2'e, h2's, ?_⟩
                        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                          List.sum_nil, Nat.add_zero, ENDTForm.size] at h2'z; omega
                    | succ s' =>
                        have hsubA : (((s' + 1) + l : Nat) : Int) - 1 = ((s' + l : Nat) : Int) := by
                          omega
                        have hsubC : (((s' + 1) + 1 : Nat) : Int) - 1 = ((s' + 1 : Nat) : Int) := by
                          omega
                        rw [hsubA] at ha1; rw [hsubC] at hc1
                        obtain ⟨jB, hjB⟩ := h1c s' (by omega) a1 c1 ha1 hc1
                        exact ⟨b2, jB, PosELNDTBuf.Extends.refl b2, (h1'e.trans h2e) _ _ hjB,
                          by omega⟩
                  obtain ⟨b2', jB, h2'e, h2's, h2'z⟩ := hpremB
                  obtain ⟨b3, jR, h3e, h3s, h3z⟩ := posBuf_lift_pdec_ext b2'
                    (hExt.of_extends (h0e.trans (h1e.trans (h1'e.trans (h2e.trans h2'e)))))
                    [] [.ext iQ] p[d] ((h1'e.trans (h2e.trans h2'e)) _ _ hjA) h2's hdefPQ hdefP
                    (fun _ h => by cases h)
                    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; rfl)
                    (fun _ h => by cases h)
                    (fun Y hY => by
                      obtain rfl := List.mem_singleton.mp hY; simp [ENDTForm.extVarsLt, hiQlt])
                    (ht.idx_lt ha0) (ht.idx_lt ha1) (ht.idx_lt hc0) (ht.idx_lt hc1)
                  refine ⟨b3, h2e.trans (h2'e.trans h3e), fun j hj xPQ' xP' h1' h2' => ?_, ?_⟩
                  · by_cases htop : j = s
                    · subst htop; rw [hdrop, List.cons_append, hxPQ, Option.some.injEq] at h1'
                      rw [hdrop, hxP, Option.some.injEq] at h2'
                      subst h1'; subst h2'; exact ⟨jR, h3s⟩
                    · obtain ⟨idx, hidx⟩ := h2c j (by omega) xPQ' xP' h1' h2'
                      exact ⟨idx, (h2'e.trans h3e) _ _ hidx⟩
                  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      Nat.add_zero, ENDTForm.size] at h3z; omega
        obtain ⟨b2, h2e, h2c, h2z⟩ := hloop (k + 1) (Nat.le_refl _)
        refine ⟨b2, h1e.trans (h1'e.trans h2e), fun j hj => h2c j (by omega), ?_⟩
        have hstep : (m' + 1) * (80 * (k + 1) + 25 * (p.length + 1)) +
            (25 * (p.length + 1) + (k + 1) * 80) =
            (m' + 1 + 1) * (80 * (k + 1) + 25 * (p.length + 1)) := by ring
        omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hmain p.length (Nat.le_refl _)
  have hsub0 : p.length - p.length = 0 := Nat.sub_self _
  rw [hsub0, List.drop_zero] at h1c
  obtain ⟨idx, hidx⟩ := h1c k (Nat.le_refl k) iPQ iP hPQ hP
  refine ⟨b1, idx, h0e.trans h1e, hidx, ?_⟩
  have hquad : (p.length + 1) * (80 * (k + 1) + 25 * (p.length + 1)) +
      25 * (q.length + 1) ^ 2 ≤
      80 * (p.length + 1) * (k + 1) + 55 * (p.length + q.length + 1) ^ 2 := by nlinarith
  omega

/-- **Equation (5.1) (Das–Delkos 2025):** Constant-size equivalence `v ↔ t^{[v]}_1` (`size ≤ 50`). -/
theorem posBuf_eq51 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (v : Fin n) {i : Nat} (hi : ht.idx [v] 1 = some i) :
    ∃ (b' : PosELNDTBuf n env) (jFwd jBwd : Nat),
      b.Extends b' ∧
      b'.seqAt jFwd = some ⟨[.atom (posLit v)], [.ext i]⟩ ∧
      b'.seqAt jBwd = some ⟨[.ext i], [.atom (posLit v)]⟩ ∧
      b'.size ≤ b.size + 50 := by
  obtain ⟨i0, i1, h0, h1, hdef⟩ := ht.def_cons v [] 1 i hi
  have hdef0 := ht.def_nil_ne 1 i0 (by omega) h0
  have hdef1 := ht.def_nil_zero i1 (by simpa using h1)
  have hilt := ht.idx_lt hi; have hi0lt := ht.idx_lt h0; have hi1lt := ht.idx_lt h1
  -- Forward: `v ⊢ t^{[v]}_1`
  have hwf1 : posSeqWF env ⟨[.atom (posLit v)], [.atom (posLit v)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b1, jV, h1e, h1s, h1z⟩ := posBuf_push_axId b v _ hwf1 List.mem_cons_self List.mem_cons_self
  have hwfT : posSeqWF env ⟨[], [.const true]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
  obtain ⟨b2, jT, h2e, h2s, h2z⟩ := posBuf_push_axTrue b1 _ hwfT List.mem_cons_self
  have hwfI1 : posSeqWF env ⟨[], [.ext i1]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hi1lt]
  obtain ⟨b3, jI1, h3e, h3s, h3z⟩ := posBuf_push_extR b2 _ h2s hdef1 hwfI1 List.mem_cons_self
    (fun _ h => h) (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  let P := pdecForm (.ext i0) v (.ext i1)
  have hwfP : posSeqWF env ⟨[.atom (posLit v)], [P]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, P, pdecForm, isPosENDT, ENDTForm.extVarsLt, posLit, hi0lt,
      hi1lt]
  obtain ⟨b4, jP, h4e, h4s, h4z⟩ := posBuf_push_pdecR b3 (.ext i0) (.ext i1) v
    ⟨[.atom (posLit v)], [P]⟩ ((h2e.trans h3e) _ _ h1s) h3s hwfP List.mem_cons_self
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwfFwd : posSeqWF env ⟨[.atom (posLit v)], [.ext i]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, hilt]
  obtain ⟨b5, jFwd, h5e, h5s, h5z⟩ := posBuf_push_extR b4 _ h4s hdef hwfFwd List.mem_cons_self
    (fun _ h => h) (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  -- Backward: `t^{[v]}_1 ⊢ v`
  have hwfF : posSeqWF env ⟨[.const false], [.atom (posLit v)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b6, jF, h6e, h6s, h6z⟩ := posBuf_push_axFalse b5 _ hwfF List.mem_cons_self
  have hwfI0 : posSeqWF env ⟨[.ext i0], [.atom (posLit v)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, hi0lt]
  obtain ⟨b7, jI0, h7e, h7s, h7z⟩ := posBuf_push_extL b6 _ h6s hdef0 hwfI0 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
  have hwfPB : posSeqWF env ⟨[P], [.atom (posLit v)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, P, pdecForm, isPosENDT, ENDTForm.extVarsLt, posLit, hi0lt,
      hi1lt]
  obtain ⟨b8, jPB, h8e, h8s, h8z⟩ := posBuf_push_pdecL b7 (.ext i0) (.ext i1) v
    ⟨[P], [.atom (posLit v)]⟩ h7s
    ((h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans h7e))))) _ _ h1s)
    hwfPB List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
  have hwfBwd : posSeqWF env ⟨[.ext i], [.atom (posLit v)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, hilt]
  obtain ⟨b9, jBwd, h9e, h9s, h9z⟩ := posBuf_push_extL b8 _ h8s hdef hwfBwd List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
  refine ⟨b9, jFwd, jBwd,
    h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans (h8e.trans h9e))))))),
    (h6e.trans (h7e.trans (h8e.trans h9e))) _ _ h5s, h9s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    P, pdecForm, ENDTForm.size] at h1z h2z h3z h4z h5z h6z h7z h8z h9z
  omega

/-- **Lemma 5.5 (Das–Delkos 2025):** For any `q = pre ++ a :: suf`, derives `a ⊢ t^q_1` in
polynomial size `≤ 350 * (q.length + 1) ^ 2`. -/
theorem posBuf_lemma55 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (pre suf : List (Fin n)) (a : Fin n)
    (hcovPre : ∀ j : Int, -1 ≤ j → j ≤ 0 → ∃ i, ht.idx pre j = some i)
    (hcovQ : ∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx (pre ++ a :: suf) j = some i)
    (hcovS : ∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx (a :: suf) j = some i)
    {iA iSuf0 iQ : Nat}
    (hA : ht.idx [a] 1 = some iA)
    (hSuf0 : ht.idx suf 0 = some iSuf0)
    (hQ : ht.idx (pre ++ a :: suf) 1 = some iQ) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.atom (posLit a)], [.ext iQ]⟩ ∧
      b'.size ≤ b.size + 350 * ((pre ++ a :: suf).length + 1) ^ 2 := by
  obtain ⟨iPre0, hPre0⟩ := hcovPre 0 (by omega) (le_refl _)
  obtain ⟨iAS1, hAS1⟩ := hcovS 1 (by omega) (le_refl _)
  -- 1. `a ⊢ t^{[a]}_1` (`Eq 5.1`)
  obtain ⟨b1, j1, _, h1e, h1s, _, h1z⟩ := posBuf_eq51 ht b a hA
  -- 2. `⊢ t^{suf}_0` and `⊢ t^{pre}_0` (`Prop 4.6(1)`)
  obtain ⟨b2, jS0, h2e, h2s, h2z⟩ := posBuf_prop46_1 ht b1 (hExt.of_extends h1e) suf iSuf0 hSuf0
  obtain ⟨b3, jP0, h3e, h3s, h3z⟩ :=
    posBuf_prop46_1 ht b2 (hExt.of_extends (h1e.trans h2e)) pre iPre0 hPre0
  -- Direct 4-step proof of `a, t^{suf}_0 ⊢ t^{a :: suf}_1` using `Prop 3.21(4)` + `extR`!
  obtain ⟨iSuf1, iSuf0', hSuf1, hSuf0', hdefAS⟩ := ht.def_cons a suf 1 iAS1 hAS1
  have hSufEq : iSuf0' = iSuf0 := by
    have : (1 : Int) - 1 = 0 := by omega
    rw [this, hSuf0, Option.some.injEq] at hSuf0'; exact hSuf0'.symm
  subst iSuf0'
  obtain ⟨idS0, hidS0⟩ := (hExt.of_extends (h1e.trans (h2e.trans h3e))) iSuf0 (ht.idx_lt hSuf0)
  obtain ⟨b4, jP4, h4e, h4s, h4z⟩ := posBuf_prop321_4 b3 (.ext iSuf1) (.ext iSuf0) a hidS0
    rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hSuf1])
    (by simp [ENDTForm.extVarsLt, ht.idx_lt hSuf0])
  have hwfAS : posSeqWF env ⟨[.atom (posLit a), .ext iSuf0], [.ext iAS1]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hSuf0,
      ht.idx_lt hAS1]
  obtain ⟨b5, jAS, h5e, h5s, h5z⟩ := posBuf_push_extR b4 _ h4s hdefAS hwfAS List.mem_cons_self
    (fun _ h => h) (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwfA_AS : posSeqWF env ⟨[.atom (posLit a)], [.ext iAS1]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hAS1]
  obtain ⟨b6, jA_AS, h6e, h6s, h6z⟩ := posBuf_push_cut b5 (.ext iSuf0) _
    ((h3e.trans (h4e.trans h5e)) _ _ h2s) h5s rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hSuf0])
    hwfA_AS (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
    (fun _ h => h)
  -- 4. `t^{pre}_0, t^{a :: suf}_1 ⊢ t^{pre ++ a :: suf}_1` (`Lemma 5.4(1)` with `k = 0, l = 1`)
  have h06 : b.Extends b6 := h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e))))
  obtain ⟨b7, jM, h7e, h7s, h7z⟩ := posBuf_lemma54_1 ht b6 (hExt.of_extends h06) pre (a :: suf) 0 1
    hcovPre (fun j hj1 hj2 => hcovQ j (by omega) (by omega)) hPre0 hAS1 (by simpa using hQ)
  -- 5. Cut `⊢ t^{pre}_0` and `a ⊢ t^{a :: suf}_1` into `jM` -> `a ⊢ t^{pre ++ a :: suf}_1`!
  have hwfC1 : posSeqWF env ⟨[.ext iAS1], [.ext iQ]⟩ = true :=
    posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hAS1])
      (by simp [ENDTForm.extVarsLt, ht.idx_lt hQ])
  obtain ⟨b8, jC1, h8e, h8s, h8z⟩ := posBuf_push_cut b7 (.ext iPre0) ⟨[.ext iAS1], [.ext iQ]⟩
    ((h4e.trans (h5e.trans (h6e.trans h7e))) _ _ h3s) h7s rfl
    (by simp [ENDTForm.extVarsLt, ht.idx_lt hPre0]) hwfC1 (fun _ h => by cases h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  have hwfFin : posSeqWF env ⟨[.atom (posLit a)], [.ext iQ]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hQ]
  obtain ⟨b9, jFin, h9e, h9s, h9z⟩ := posBuf_push_cut b8 (.ext iAS1) _
    ((h7e.trans h8e) _ _ h6s) h8s rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hAS1]) hwfFin
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  refine ⟨b9, jFin, h06.trans (h7e.trans (h8e.trans h9e)), h9s, ?_⟩
  have hlen_pre : pre.length + 1 ≤ (pre ++ a :: suf).length + 1 := by simp
  have hlen_suf : suf.length + 1 ≤ (pre ++ a :: suf).length + 1 := by simp; omega
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h4z h5z h6z h8z h9z
  nlinarith only [h1z, h2z, h3z, h4z, h5z, h6z, h7z, h8z, h9z, hlen_pre, hlen_suf]

/-- **Lemma 5.7 (Das–Delkos 2025):** For any variable `a : Fin n` and list `q : List (Fin n)`,
derives `a, t^q_1 ⊢ {0 a (0 ∨ x) | x ∈ q}` in polynomial size `≤ 25 * (q.length + 1) ^ 2`. -/
theorem posBuf_lemma57 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (a : Fin n) :
    ∀ (q : List (Fin n)) (iQ : Nat), ht.idx q 1 = some iQ →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧
        b'.seqAt idx = some ⟨[.atom (posLit a), .ext iQ],
          q.map (fun x => posConjForm a (.atom (posLit x)))⟩ ∧
        b'.size ≤ b.size + 30 * (q.length + 1) ^ 2 := by
  intro q
  induction q with
  | nil =>
      intro iQ hiQ
      have hdef := ht.def_nil_ne 1 iQ (by omega) hiQ
      have hwf0 : posSeqWF env ⟨[.atom (posLit a), .const false], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
      obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posBuf_push_axFalse b _ hwf0
        (List.mem_cons_of_mem _ List.mem_cons_self)
      have hwf1 : posSeqWF env ⟨[.atom (posLit a), .ext iQ], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hiQ]
      obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posBuf_push_extL b1 _ h1s hdef hwf1
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b2, j1, h1e.trans h2e, h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        ENDTForm.size, List.length_nil] at h1z h2z ⊢; omega
  | cons x r ih =>
      intro iQ hiQ
      obtain ⟨iR1, iR0, hR1, hR0, hdef⟩ := ht.def_cons x r 1 iQ hiQ
      obtain ⟨b1, jR, h1e, h1s, h1z⟩ := ih iR1 hR1
      -- Derive `a, x ⊢ posConjForm a x` in 2 steps (`axId a`, `axId x`, `pdecR`)!
      have hwfA : posSeqWF env ⟨[.atom (posLit a)], [.atom (posLit a)]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
      obtain ⟨b2, jA, h2e, h2s, h2z⟩ := posBuf_push_axId b1 a _ hwfA List.mem_cons_self List.mem_cons_self
      have hwfX : posSeqWF env ⟨[.atom (posLit x)], [.atom (posLit x)]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
      obtain ⟨b3, jX, h3e, h3s, h3z⟩ := posBuf_push_axId b2 x _ hwfX List.mem_cons_self List.mem_cons_self
      let rhs := (x :: r).map (fun y => posConjForm a (.atom (posLit y)))
      have hrhs_wf : (∀ Y ∈ rhs, isPosENDT Y = true) ∧
          (∀ Y ∈ rhs, Y.extVarsLt env.env.defs.length = true) := by
        constructor
        · intro Y hY; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hY; exact isPosENDT_posConjForm a rfl
        · intro Y hY; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hY; exact extVarsLt_posConjForm a rfl
      have hrhs_sz : (rhs.map ENDTForm.size).sum = 5 * (r.length + 1) := by
        have hgen : ∀ xs : List (Fin n),
            ((xs.map (fun y => posConjForm a (.atom (posLit y)))).map ENDTForm.size).sum =
              5 * xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, size_posConjForm, ENDTForm.size,
                List.length_cons] at ihz ⊢; omega
        exact hgen (x :: r)
      have hwfAX : posSeqWF env ⟨[.atom (posLit a), .atom (posLit x)], rhs⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'; rfl
        · exact hrhs_wf.1
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'; rfl
        · exact hrhs_wf.2
      obtain ⟨b4, jAX, h4e, h4s, h4z⟩ := posBuf_push_pdecR b3 (.const false) (.atom (posLit x)) a
        ⟨[.atom (posLit a), .atom (posLit x)], rhs⟩ (h3e _ _ h2s) h3s hwfAX List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
      -- Combine `a, t^r_1 ⊢ rhs` and `a, x ⊢ rhs` via `pdecL` -> `a, pdec t^r_1 x t^r_0 ⊢ rhs`,
      -- then `extL` -> `a, t^{x :: r}_1 ⊢ rhs`!
      let P := pdecForm (.ext iR1) x (.ext iR0)
      have hwfP : posSeqWF env ⟨[.atom (posLit a), P], rhs⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'; exact isPosENDT_pdecForm x rfl rfl
        · exact hrhs_wf.1
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'
            exact extVarsLt_pdecForm x (by simp [ENDTForm.extVarsLt, ht.idx_lt hR1])
              (by simp [ENDTForm.extVarsLt, ht.idx_lt hR0])
        · exact hrhs_wf.2
      obtain ⟨b5, jP, h5e, h5s, h5z⟩ := posBuf_push_pdecL b4 (.ext iR1) (.ext iR0) x
        ⟨[.atom (posLit a), P], rhs⟩ ((h2e.trans (h3e.trans h4e)) _ _ h1s) h4s hwfP
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (fun Y hY => List.mem_cons_of_mem _ hY)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (fun _ h => h)
      have hwfF : posSeqWF env ⟨[.atom (posLit a), .ext iQ], rhs⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'; rfl
        · exact hrhs_wf.1
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · rfl
          · obtain rfl := List.mem_singleton.mp hX'; simp [ENDTForm.extVarsLt, ht.idx_lt hiQ]
        · exact hrhs_wf.2
      obtain ⟨b6, jF, h6e, h6s, h6z⟩ := posBuf_push_extL b5 _ h5s hdef hwfF
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b6, jF, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))), h6s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        P, pdecForm, ENDTForm.size, hrhs_sz, List.length_cons] at h2z h3z h4z h5z h6z ⊢
      nlinarith only [h1z, h2z, h3z, h4z, h5z, h6z]

/-- All ordered collision pairs `0 q_i (0 ∨ q_j)` (`i < j`) for a variable list `q`. -/
def pairCollisions {n : Nat} : List (Fin n) → List (ENDTForm n)
  | [] => []
  | x :: r => r.map (fun y => posConjForm x (.atom (posLit y))) ++ pairCollisions r

/-- Size and well-formedness of `pairCollisions q`. -/
theorem pairCollisions_spec {n : Nat} (env : PosENDTExtEnv n) :
    ∀ q : List (Fin n),
      (∀ Y ∈ pairCollisions q, isPosENDT Y = true ∧ Y.extVarsLt env.env.defs.length = true) ∧
      ((pairCollisions q).map ENDTForm.size).sum ≤ 5 * q.length ^ 2 := by
  intro q
  induction q with
  | nil => exact ⟨(fun _ h => by cases h), Nat.zero_le _⟩
  | cons x r ih =>
      refine ⟨fun Y hY => ?_, ?_⟩
      · simp only [pairCollisions, List.mem_append] at hY
        rcases hY with h1 | h2
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1
          exact ⟨isPosENDT_posConjForm x rfl, extVarsLt_posConjForm x rfl⟩
        · exact ih.1 Y h2
      · have hmap : ((r.map (fun y => posConjForm x (.atom (posLit y)))).map ENDTForm.size).sum =
            5 * r.length := by
          clear ih; induction r with
          | nil => rfl
          | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, size_posConjForm, ENDTForm.size,
                List.length_cons] at ihz ⊢; omega
        simp only [pairCollisions, List.map_append, List.sum_append, hmap, List.length_cons]
        nlinarith only [ih.2]

/-- **Lemma 5.8 (Das–Delkos 2025):** For any variable list `q`, derives
`t^q_2 ⊢ pairCollisions q` in polynomial size `≤ 80 * (q.length + 1) ^ 3`. -/
theorem posBuf_lemma58 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) :
    ∀ (q : List (Fin n)) (iQ : Nat), ht.idx q 2 = some iQ →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧
        b'.seqAt idx = some ⟨[.ext iQ], pairCollisions q⟩ ∧
        b'.size ≤ b.size + 80 * (q.length + 1) ^ 3 := by
  intro q
  induction q with
  | nil =>
      intro iQ hiQ
      have hdef := ht.def_nil_ne 2 iQ (by omega) hiQ
      have hwf0 : posSeqWF env ⟨[.const false], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
      obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posBuf_push_axFalse b _ hwf0 List.mem_cons_self
      have hwf1 : posSeqWF env ⟨[.ext iQ], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hiQ]
      obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posBuf_push_extL b1 _ h1s hdef hwf1 List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b2, j1, h1e.trans h2e, h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        ENDTForm.size, List.length_nil] at h1z h2z ⊢; omega
  | cons x r ih =>
      intro iQ hiQ
      obtain ⟨iR2, iR1, hR2, hR1, hdef⟩ := ht.def_cons x r 2 iQ hiQ
      have hsub1 : (2 : Int) - 1 = 1 := by omega
      rw [hsub1] at hR1
      -- Directly from IH `t^r_2 ⊢ pairCollisions r` and `Lemma 5.7` `x, t^r_1 ⊢ {x ∧ y}_{y ∈ r}`,
      -- ONE `pdecL` + ONE `extL` yields `t^{x :: r}_2 ⊢ pairCollisions (x :: r)`!
      obtain ⟨b1, jR2, h1e, h1s, h1z⟩ := ih iR2 hR2
      obtain ⟨b2, jL57, h2e, h2s, h2z⟩ := posBuf_lemma57 ht b1 x r iR1 hR1
      have hpc := pairCollisions_spec env (x :: r)
      let P := pdecForm (.ext iR2) x (.ext iR1)
      have hwfP : posSeqWF env ⟨[P], pairCollisions (x :: r)⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact isPosENDT_pdecForm x rfl rfl
        · exact fun Y hY => (hpc.1 Y hY).1
        · intro X hX; obtain rfl := List.mem_singleton.mp hX
          exact extVarsLt_pdecForm x (by simp [ENDTForm.extVarsLt, ht.idx_lt hR2])
            (by simp [ENDTForm.extVarsLt, ht.idx_lt hR1])
        · exact fun Y hY => (hpc.1 Y hY).2
      obtain ⟨b3, jP, h3e, h3s, h3z⟩ := posBuf_push_pdecL b2 (.ext iR2) (.ext iR1) x
        ⟨[P], pairCollisions (x :: r)⟩ (h2e _ _ h1s) h2s hwfP List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => List.mem_append_right _ hY)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun Y hY => List.mem_append_left _ hY)
      have hwfF : posSeqWF env ⟨[.ext iQ], pairCollisions (x :: r)⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; rfl
        · exact fun Y hY => (hpc.1 Y hY).1
        · intro X hX; obtain rfl := List.mem_singleton.mp hX
          simp [ENDTForm.extVarsLt, ht.idx_lt hiQ]
        · exact fun Y hY => (hpc.1 Y hY).2
      obtain ⟨b4, jF, h4e, h4s, h4z⟩ := posBuf_push_extL b3 _ h3s hdef hwfF List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b4, jF, h1e.trans (h2e.trans (h3e.trans h4e)), h4s, ?_⟩
      have hpc2 := hpc.2
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        P, pdecForm, ENDTForm.size, List.length_cons] at h3z h4z hpc2 ⊢
      have hcube : (r.length + 1 + 1) ^ 3 =
          (r.length + 1) ^ 3 + 3 * (r.length + 1) ^ 2 + 3 * (r.length + 1) + 1 := by ring
      nlinarith only [h1z, h2z, h3z, h4z, hpc2, hcube]

/-! ### Live `MonotoneSequentMLKCore.phpMonotoneSequent` Bridge & `Theorem 5.2` -/

/-- Right-associated positive disjunction of a list of `ENDTForm n` (`[] ↦ 0`). -/
def posOrList {n : Nat} : List (ENDTForm n) → ENDTForm n
  | [] => .const false
  | [A] => A
  | A :: rest => .or A (posOrList rest)

/-- `posOrList` preserves positivity and `extVarsLt`. -/
theorem posOrList_wf {n : Nat} (bound : Nat) :
    ∀ As : List (ENDTForm n),
      (∀ A ∈ As, isPosENDT A = true ∧ A.extVarsLt bound = true) →
      isPosENDT (posOrList As) = true ∧ (posOrList As).extVarsLt bound = true
  | [], _ => ⟨rfl, rfl⟩
  | [A], h => h A List.mem_cons_self
  | A :: B :: rest, h => by
      have h1 := h A List.mem_cons_self
      have h2 := posOrList_wf bound (B :: rest) (fun X hX => h X (List.mem_cons_of_mem _ hX))
      exact ⟨by simp [posOrList, isPosENDT, h1.1, h2.1],
        by simp [posOrList, ENDTForm.extVarsLt, h1.2, h2.2]⟩

/-- Semantics of `posOrList`. -/
theorem eval_posOrList {n : Nat} (env : ENDTExtEnv n) (α : Assignment n) :
    ∀ As : List (ENDTForm n), (posOrList As).eval env α = As.any (fun A => A.eval env α)
  | [] => rfl
  | [_] => by simp [posOrList]
  | A :: B :: rest => by
      have ih := eval_posOrList env α (B :: rest)
      simp only [posOrList, ENDTForm.eval, ENDTForm.evalWith, List.any_cons] at ih ⊢
      rw [ih]

/-- Syntactic size bound for `posOrList`: `(posOrList As).size ≤ (As.map ENDTForm.size).sum + As.length + 1`. -/
theorem size_posOrList_le {n : Nat} :
    ∀ As : List (ENDTForm n), (posOrList As).size ≤ (As.map ENDTForm.size).sum + As.length + 1
  | [] => by simp [posOrList, ENDTForm.size]
  | [_] => by simp [posOrList]; omega
  | A :: B :: rest => by
      have ih := size_posOrList_le (B :: rest)
      simp only [posOrList, ENDTForm.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Direct translation from `MonotoneSequentMLK.MonoForm` (with variables `< N` and variable-headed
conjunctions, covering `phpMonotoneSequent` verbatim) to a positive extension-free `ENDTForm N`. -/
def monoFormToPosENDT (N : Nat) : MonoForm → ENDTForm N
  | .var v => if h : v < N then .atom (posLit ⟨v, h⟩) else .const false
  | .bot => .const false
  | .top => .const true
  | .or φ ψ => .or (monoFormToPosENDT N φ) (monoFormToPosENDT N ψ)
  | .and (.var v) ψ =>
      if h : v < N then posConjForm ⟨v, h⟩ (monoFormToPosENDT N ψ) else .const false
  | .and _ _ => .const false

/-- Lift `monoFormToPosENDT` to a `MonoSequent`. -/
def monoSeqToPosENDT (N : Nat) (S : MonoSequent) : BDKSeq (ENDTForm N) where
  ant := S.lhs.map (monoFormToPosENDT N)
  suc := S.rhs.map (monoFormToPosENDT N)

/-- `monoFormToPosENDT` always produces a positive extension-free formula. -/
theorem monoFormToPosENDT_wf (N : Nat) :
    ∀ φ : MonoForm, isPosENDT (monoFormToPosENDT N φ) = true ∧
      (monoFormToPosENDT N φ).extVarsLt 0 = true
  | .var v => by dsimp only [monoFormToPosENDT]; split <;> exact ⟨rfl, rfl⟩
  | .bot => ⟨rfl, rfl⟩
  | .top => ⟨rfl, rfl⟩
  | .or φ ψ =>
      let ⟨h1p, h1e⟩ := monoFormToPosENDT_wf N φ
      let ⟨h2p, h2e⟩ := monoFormToPosENDT_wf N ψ
      ⟨by simp [monoFormToPosENDT, isPosENDT, h1p, h2p],
       by simp [monoFormToPosENDT, ENDTForm.extVarsLt, h1e, h2e]⟩
  | .and (.var v) ψ => by
      dsimp only [monoFormToPosENDT]
      split
      · let ⟨hp, he⟩ := monoFormToPosENDT_wf N ψ
        exact ⟨isPosENDT_posConjForm _ hp, extVarsLt_posConjForm _ he⟩
      · exact ⟨rfl, rfl⟩
  | .and .bot _ | .and .top _ | .and (.and _ _) _ | .and (.or _ _) _ => ⟨rfl, rfl⟩

/-- `monoFormToPosENDT` commutes with `MonoForm.bigOr` and `posOrList`. -/
theorem monoFormToPosENDT_bigOr (N : Nat) :
    ∀ fs : List MonoForm,
      monoFormToPosENDT N (MonoForm.bigOr fs) = posOrList (fs.map (monoFormToPosENDT N))
  | [] => rfl
  | [_] => rfl
  | φ :: ψ :: rest => by
      simp only [MonoForm.bigOr, monoFormToPosENDT, List.map_cons, posOrList]
      congr 1
      exact monoFormToPosENDT_bigOr N (ψ :: rest)

/-- Exact semantic preservation of `monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)` against
live `MonotoneSequentMLKCore.phpMonotoneSequent n`. -/
theorem eval_monoSeqToPosENDT_php (n : Nat) (env : ENDTExtEnv ((n + 1) * n))
    (α : Assignment ((n + 1) * n)) :
    (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)).eval (ENDTForm.eval env α) =
      (phpMonotoneSequent n).eval (fun v => if h : v < (n + 1) * n then α ⟨v, h⟩ else false) := by
  let αN : Nat → Bool := fun v => if h : v < (n + 1) * n then α ⟨v, h⟩ else false
  have hrow : ∀ i : Fin (n + 1),
      (monoFormToPosENDT ((n + 1) * n) (phpRowMono n i)).eval env α = (phpRowMono n i).eval αN := by
    intro i
    dsimp only [phpRowMono]
    rw [monoFormToPosENDT_bigOr, eval_posOrList, MonoForm.eval_bigOr]
    induction (List.finRange n) with
    | nil => rfl
    | cons j js ih =>
        simp only [List.map_cons, List.any_cons, ih]
        congr 1
        simp only [monoFormToPosENDT, (phpVar n i j).isLt, ↓reduceDIte, ENDTForm.eval,
          ENDTForm.evalWith, eval_posLit, MonoForm.eval, αN, Fin.eta]
  have hcol : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n,
      (monoFormToPosENDT ((n + 1) * n) (phpHoleCollisionMono n i₁ i₂ j)).eval env α =
        (phpHoleCollisionMono n i₁ i₂ j).eval αN := by
    intro i₁ i₂ j
    simp only [phpHoleCollisionMono, monoFormToPosENDT, (phpVar n i₁ j).isLt,
      (phpVar n i₂ j).isLt, ↓reduceDIte, ENDTForm.eval, evalWith_posConjForm, ENDTForm.evalWith,
      eval_posLit, MonoForm.eval, αN, Fin.eta]
  dsimp only [monoSeqToPosENDT, BDKSeq.eval, MonoSequent.eval]
  congr 1
  · simp only [phpMonotoneSequent, List.any_map, List.all_map, Function.comp_def]
    induction (List.finRange (n + 1)) with
    | nil => rfl
    | cons i is ih =>
        simp only [List.any_cons, List.all_cons, Bool.not_and, hrow i, ih]; rfl
  · simp only [phpMonotoneSequent, List.any_map, Function.comp_def]
    have hgen : ∀ fs : List MonoForm,
        (∀ φ ∈ fs, (monoFormToPosENDT ((n + 1) * n) φ).eval env α = φ.eval αN) →
        fs.any (fun x => (monoFormToPosENDT ((n + 1) * n) x).eval env α) = fs.any (MonoForm.eval αN) := by
      intro fs hfs; induction fs with
      | nil => rfl
      | cons f rest ih =>
          simp only [List.any_cons, hfs f List.mem_cons_self,
            ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]
    apply hgen
    intro φ hφ
    obtain ⟨i₁, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨i₂, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
    exact hcol i₁ i₂ j

/-- Pigeon row variable list `p_i = [p_{i,0}, ..., p_{i,n-1}]` (`Notation 5.3`). -/
def phpRowVars (n : Nat) (i : Fin (n + 1)) : List (Fin ((n + 1) * n)) :=
  (List.finRange n).map (phpVar n i)

/-- Full row-major variable list `p = p_0 ++ ... ++ p_n` (`Notation 5.3`). -/
def phpAllRowVars (n : Nat) : List (Fin ((n + 1) * n)) :=
  (List.finRange (n + 1)).flatMap (phpRowVars n)

/-- Hole column variable list `pᵀ_j = [p_{0,j}, ..., p_{n,j}]` (`Notation 5.3`). -/
def phpColVars (n : Nat) (j : Fin n) : List (Fin ((n + 1) * n)) :=
  (List.finRange (n + 1)).map (fun i => phpVar n i j)

/-- Full column-major transpose variable list `pᵀ = pᵀ_0 ++ ... ++ pᵀ_{n-1}` (`Notation 5.3`). -/
def phpAllColVars (n : Nat) : List (Fin ((n + 1) * n)) :=
  (List.finRange n).flatMap (phpColVars n)

/-- Injectivity of `phpVar n`. -/
theorem phpVar_inj (n : Nat) {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpVar n i₁ j₁ = phpVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have hnpos : 0 < n := by omega
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; omega)⟩

/-- `phpAllRowVars n` and `phpAllColVars n` have length `(n + 1) * n` and are permutations of
each other (`Notation 5.3`). -/
theorem phpAllRowVars_perm_col (n : Nat) :
    (phpAllRowVars n).length = (n + 1) * n ∧
    (phpAllColVars n).length = (n + 1) * n ∧
    (phpAllRowVars n).Perm (phpAllColVars n) := by
  have hrowLen : (phpAllRowVars n).length = (n + 1) * n := by
    have hgen : ∀ is : List (Fin (n + 1)), (is.flatMap (phpRowVars n)).length = is.length * n := by
      intro is; induction is with
      | nil => simp
      | cons i rest ih =>
          simp only [List.flatMap_cons, List.length_append, ih, phpRowVars, List.length_map,
            List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    simpa [phpAllRowVars, List.length_finRange] using hgen (List.finRange (n + 1))
  have hcolLen : (phpAllColVars n).length = (n + 1) * n := by
    have hgen : ∀ js : List (Fin n), (js.flatMap (phpColVars n)).length = js.length * (n + 1) := by
      intro js; induction js with
      | nil => simp
      | cons j rest ih =>
          simp only [List.flatMap_cons, List.length_append, ih, phpColVars, List.length_map,
            List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have h := hgen (List.finRange n)
    simp only [List.length_finRange] at h
    simpa [phpAllColVars, Nat.mul_comm] using h
  have hmemRow : ∀ v : Fin ((n + 1) * n), v ∈ phpAllRowVars n := by
    intro v
    have hnpos : 0 < n := by
      have := v.isLt; cases n with | zero => simp at this | succ _ => omega
    let i : Fin (n + 1) := ⟨v.val / n, (Nat.div_lt_iff_lt_mul hnpos).mpr v.isLt⟩
    let j : Fin n := ⟨v.val % n, Nat.mod_lt v.val hnpos⟩
    have heq : phpVar n i j = v := Fin.ext (by
      dsimp only [phpVar, i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val n)
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, heq⟩
  have hmemCol : ∀ v : Fin ((n + 1) * n), v ∈ phpAllColVars n := by
    intro v
    have hnpos : 0 < n := by
      have := v.isLt; cases n with | zero => simp at this | succ _ => omega
    let i : Fin (n + 1) := ⟨v.val / n, (Nat.div_lt_iff_lt_mul hnpos).mpr v.isLt⟩
    let j : Fin n := ⟨v.val % n, Nat.mod_lt v.val hnpos⟩
    have heq : phpVar n i j = v := Fin.ext (by
      dsimp only [phpVar, i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val n)
    refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩
  have hndRow : (phpAllRowVars n).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (List.nodup_finRange n).map (fun _ _ h => (phpVar_inj n h).2), ?_⟩
    apply (List.nodup_finRange (n + 1)).imp
    intro i₁ i₂ hne v hv1 hv2
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hv1
    obtain ⟨j₂, _, hEq⟩ := List.mem_map.mp hv2
    exact hne (phpVar_inj n hEq.symm).1
  have hndCol : (phpAllColVars n).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun j _ => (List.nodup_finRange (n + 1)).map (fun _ _ h => (phpVar_inj n h).1), ?_⟩
    apply (List.nodup_finRange n).imp
    intro j₁ j₂ hne v hv1 hv2
    obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hv1
    obtain ⟨i₂, _, hEq⟩ := List.mem_map.mp hv2
    exact hne (phpVar_inj n hEq.symm).2
  refine ⟨hrowLen, hcolLen, (List.perm_ext_iff_of_nodup hndRow hndCol).mpr fun v => ?_⟩
  exact ⟨fun _ => hmemCol v, fun _ => hmemRow v⟩

/-- Helper deriving `posOrList (qs.map (fun v => .atom (posLit v))) ⊢ t^qs_1` by `orL` over
`Lemma 5.5` (`Eq. 5.3` inside `Proposition 5.6`). -/
private theorem posBuf_row_disj_to_thresh1 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (qs : List (Fin n)) (iQ : Nat)
    (hQ : ht.idx qs 1 = some iQ)
    (hcov : ∀ pre suf : List (Fin n), ∀ a : Fin n, qs = pre ++ a :: suf →
      (∀ j : Int, -1 ≤ j → j ≤ 0 → ∃ i, ht.idx pre j = some i) ∧
      (∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx (a :: suf) j = some i) ∧
      (∃ i, ht.idx [a] 1 = some i) ∧ (∃ i, ht.idx suf 0 = some i))
    (hcovQ : ∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx qs j = some i) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧
      b'.seqAt idx = some ⟨[posOrList (qs.map (fun v => .atom (posLit v)))], [.ext iQ]⟩ ∧
      b'.size ≤ b.size + 400 * (qs.length + 1) ^ 3 := by
  have hloop : ∀ (suf pre : List (Fin n)) (b0 : PosELNDTBuf n env),
      HasAllExtIds b0 → qs = pre ++ suf →
      ∃ (b1 : PosELNDTBuf n env) (idx : Nat),
        b0.Extends b1 ∧
        b1.seqAt idx = some ⟨[posOrList (suf.map (fun v => .atom (posLit v)))], [.ext iQ]⟩ ∧
        b1.size ≤ b0.size + (suf.length + 1) * (380 * (qs.length + 1) ^ 2) := by
    intro suf
    induction suf with
    | nil =>
        intro _ b0 _ _
        have hwf : posSeqWF env ⟨[.const false], [.ext iQ]⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hQ]
        obtain ⟨b1, idx, h1e, h1s, h1z⟩ := posBuf_push_axFalse b0 _ hwf List.mem_cons_self
        refine ⟨b1, idx, h1e, h1s, ?_⟩
        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, ENDTForm.size, List.length_nil] at h1z ⊢
        have hpos : 1 ≤ (qs.length + 1) ^ 2 := Nat.one_le_pow 2 (qs.length + 1) (by omega)
        nlinarith only [h1z, hpos]
    | cons a rest ih =>
        intro pre b0 hExt0 hqs
        obtain ⟨hcp, hcs, ⟨iA, hA⟩, ⟨iS0, hS0⟩⟩ := hcov pre rest a hqs
        obtain ⟨b1, jA, h1e, h1s, h1z⟩ := posBuf_lemma55 ht b0 hExt0 pre rest a hcp
          (by rwa [← hqs]) hcs hA hS0 (by rwa [← hqs])
        cases rest with
        | nil =>
            refine ⟨b1, jA, h1e, by simpa [posOrList] using h1s, ?_⟩
            rw [← hqs] at h1z; simp only [List.length_singleton]; nlinarith only [h1z]
        | cons a' rest' =>
            have hqs' : qs = (pre ++ [a]) ++ (a' :: rest') := by simp [hqs]
            obtain ⟨b2, jR, h2e, h2s, h2z⟩ := ih (pre ++ [a]) b1 (hExt0.of_extends h1e) hqs'
            let B := posOrList ((a' :: rest').map (fun v => .atom (posLit v)))
            have hBwf := posOrList_wf env.env.defs.length
              ((a' :: rest').map (fun v => .atom (posLit v)))
              (fun X hX => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hX; exact ⟨rfl, rfl⟩)
            have hwf : posSeqWF env ⟨[.or (.atom (posLit a)) B], [.ext iQ]⟩ = true :=
              posSeqWF_pair (by simp only [isPosENDT, posLit, Bool.true_and]; exact hBwf.1) rfl
                (by simp only [ENDTForm.extVarsLt, Bool.true_and]; exact hBwf.2)
                (by simp [ENDTForm.extVarsLt, ht.idx_lt hQ])
            obtain ⟨b3, jO, h3e, h3s, h3z⟩ := posBuf_push_orL b2 (.atom (posLit a)) B
              ⟨[.or (.atom (posLit a)) B], [.ext iQ]⟩ (h2e _ _ h1s) h2s hwf List.mem_cons_self
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (fun _ h => h)
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (fun _ h => h)
            have hBsz : B.size ≤ 2 * (a' :: rest').length + 1 := by
              have h1 := size_posOrList_le ((a' :: rest').map (fun v => .atom (posLit v)))
              have hsum : (((a' :: rest').map (fun v => .atom (posLit v))).map ENDTForm.size).sum =
                  (a' :: rest').length := by
                have hgen : ∀ xs : List (Fin n),
                    ((xs.map (fun v => ENDTForm.atom (posLit v))).map ENDTForm.size).sum =
                      xs.length := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons _ _ ihx =>
                      simp only [List.map_cons, List.sum_cons, ENDTForm.size, ihx,
                        List.length_cons]; omega
                exact hgen (a' :: rest')
              dsimp only [B]; simp only [List.length_map, hsum] at h1; omega
            have hlenR : (a' :: rest').length ≤ qs.length := by rw [hqs]; simp; omega
            refine ⟨b3, jO, h1e.trans (h2e.trans h3e), ?_, ?_⟩
            · simpa [posOrList, B] using h3s
            · rw [← hqs] at h1z
              simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, ENDTForm.size, List.length_cons] at h2z h3z hBsz hlenR ⊢
              nlinarith only [h1z, h2z, h3z, hBsz, hlenR]
  obtain ⟨b1, idx, h1e, h1s, h1z⟩ := hloop qs [] b hExt rfl
  exact ⟨b1, idx, h1e, h1s, by nlinarith only [h1z]⟩

/-- **Proposition 5.6 (Das–Delkos 2025 — Generalized Row Merging):** For any list of row variable
lists `rows`, derives `rows.map rowDisj ⊢ t^{rows.flatten}_{rows.length}` in polynomial size. -/
theorem posBuf_prop56_rows {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (R : Nat) :
    ∀ (rows : List (List (Fin n))) (iAll : Nat),
      (∀ r ∈ rows, r.length ≤ R) →
      (∀ d ≤ rows.length, ∀ j : Int, -1 ≤ j → j ≤ (rows.length : Int) →
        ∃ i, ht.idx (rows.drop d).flatten j = some i) →
      (∀ r ∈ rows, ∀ pre suf : List (Fin n), ∀ a : Fin n, r = pre ++ a :: suf →
        (∀ j : Int, -1 ≤ j → j ≤ 0 → ∃ i, ht.idx pre j = some i) ∧
        (∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx (a :: suf) j = some i) ∧
        (∃ i, ht.idx [a] 1 = some i) ∧ (∃ i, ht.idx suf 0 = some i)) →
      (∀ r ∈ rows, ∀ j : Int, -1 ≤ j → j ≤ 1 → ∃ i, ht.idx r j = some i) →
      ht.idx rows.flatten (rows.length : Int) = some iAll →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧
        b'.seqAt idx = some ⟨rows.map (fun r => posOrList (r.map (fun v => .atom (posLit v)))),
          [.ext iAll]⟩ ∧
        b'.size ≤ b.size + rows.length * (600 * (R + 1) ^ 3 + 10 * rows.length * (R + 2)) + 25 := by
  intro rows
  induction rows with
  | nil =>
      intro iAll _ _ _ _ hAll
      obtain ⟨b1, idx, h1e, h1s, h1z⟩ := posBuf_prop46_1 ht b hExt [] iAll hAll
      exact ⟨b1, idx, h1e, h1s, by simp at h1z ⊢; omega⟩
  | cons r rs ih =>
      intro iAll hR htails hsplits hrows hAll
      have hrLen : r.length ≤ R := hR r List.mem_cons_self
      obtain ⟨iRS, hRS⟩ := htails 1 (by simp) (rs.length : Int) (by omega) (by simp)
      simp only [List.drop_succ_cons, List.drop_zero] at hRS
      obtain ⟨b1, jRS, h1e, h1s, h1z⟩ := ih iRS
        (fun x hx => hR x (List.mem_cons_of_mem _ hx))
        (fun d hd j hj1 hj2 => by
          have := htails (d + 1) (by simp; omega) j hj1 (by simp; omega)
          simpa [List.drop_succ_cons] using this)
        (fun x hx => hsplits x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrows x (List.mem_cons_of_mem _ hx))
        hRS
      obtain ⟨iR1, hR1⟩ := hrows r List.mem_cons_self 1 (by omega) (le_refl _)
      obtain ⟨b2, jR1, h2e, h2s, h2z⟩ := posBuf_row_disj_to_thresh1 ht b1 (hExt.of_extends h1e)
        r iR1 hR1 (hsplits r List.mem_cons_self) (hrows r List.mem_cons_self)
      have hflat : (r :: rs).flatten = r ++ rs.flatten := rfl
      have hlen1 : ((1 + rs.length : Nat) : Int) = ((r :: rs).length : Int) := by simp; omega
      obtain ⟨b3, jM, h3e, h3s, h3z⟩ := posBuf_lemma54_1 ht b2 (hExt.of_extends (h1e.trans h2e))
        r rs.flatten 1 rs.length (hrows r List.mem_cons_self)
        (fun j hj1 hj2 => by
          have := htails 0 (Nat.zero_le _) j (by omega) (by simp; omega)
          simpa [hflat] using this)
        hR1 hRS (by simpa [hflat, hlen1] using hAll)
      let rowF : List (Fin n) → ENDTForm n := fun xs => posOrList (xs.map (fun v => .atom (posLit v)))
      have hrowF_wf : ∀ xs : List (Fin n),
          isPosENDT (rowF xs) = true ∧ (rowF xs).extVarsLt env.env.defs.length = true := fun xs =>
        posOrList_wf env.env.defs.length (xs.map (fun v => .atom (posLit v)))
          (fun X hX => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hX; exact ⟨rfl, rfl⟩)
      have hrowF_sz : ∀ xs : List (Fin n), (rowF xs).size ≤ 2 * xs.length + 1 := by
        intro xs
        have h1 := size_posOrList_le (xs.map (fun v => .atom (posLit v)))
        have hsum : ((xs.map (fun v => ENDTForm.atom (posLit v))).map ENDTForm.size).sum =
            xs.length := by
          clear h1
          induction xs with
          | nil => rfl
          | cons _ _ ihx =>
              simp only [List.map_cons, List.sum_cons, ENDTForm.size, ihx, List.length_cons]; omega
        dsimp only [rowF]; simp only [List.length_map, hsum] at h1; omega
      have hwfC1 : posSeqWF env ⟨[rowF r, .ext iRS], [.ext iAll]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, (hrowF_wf r).1,
          (hrowF_wf r).2, ht.idx_lt hRS, ht.idx_lt hAll]
      obtain ⟨b4, jC1, h4e, h4s, h4z⟩ := posBuf_push_cut b3 (.ext iR1)
        ⟨[rowF r, .ext iRS], [.ext iAll]⟩ (h3e _ _ h2s) h3s rfl
        (by simp [ENDTForm.extVarsLt, ht.idx_lt hR1]) hwfC1
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => h)
      have hwfC2 : posSeqWF env ⟨(r :: rs).map rowF, [.ext iAll]⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hX; exact (hrowF_wf xs).1
        · intro Y hY; obtain rfl := List.mem_singleton.mp hY; rfl
        · intro X hX; obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hX; exact (hrowF_wf xs).2
        · intro Y hY; obtain rfl := List.mem_singleton.mp hY; simp [ENDTForm.extVarsLt, ht.idx_lt hAll]
      obtain ⟨b5, jC2, h5e, h5s, h5z⟩ := posBuf_push_cut b4 (.ext iRS)
        ⟨(r :: rs).map rowF, [.ext iAll]⟩ ((h2e.trans (h3e.trans h4e)) _ _ h1s) h4s rfl
        (by simp [ENDTForm.extVarsLt, ht.idx_lt hRS]) hwfC2
        (fun X hX => List.mem_cons_of_mem _ hX)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
        (fun _ h => h)
      have hsumRS : ((rs.map rowF).map ENDTForm.size).sum ≤ rs.length * (2 * R + 1) := by
        have hgen : ∀ l : List (List (Fin n)), (∀ x ∈ l, x.length ≤ R) →
            ((l.map rowF).map ENDTForm.size).sum ≤ l.length * (2 * R + 1) := by
          intro l hl; induction l with
          | nil => simp
          | cons x xs ihx =>
              have hx := hrowF_sz x
              have hxl := hl x List.mem_cons_self
              have iht := ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
        exact hgen rs (fun x hx => hR x (List.mem_cons_of_mem _ hx))
      refine ⟨b5, jC2, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), h5s, ?_⟩
      have hrSz := hrowF_sz r
      have hR3 : (r.length + 1) ^ 3 ≤ (R + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hR2 : (r.length + 1) ^ 2 ≤ (R + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hR13 : (R + 1) ≤ (R + 1) ^ 3 := by
        have h1 : (R + 1) ^ 1 ≤ (R + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using h1
      have hR23 : (R + 1) ^ 2 ≤ (R + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ENDTForm.size, List.length_cons] at h3z h4z h5z ⊢
      have hmono_rs : rs.length * (600 * (R + 1) ^ 3 + 10 * rs.length * (R + 2)) ≤
          rs.length * (600 * (R + 1) ^ 3 + 10 * (rs.length + 1) * (R + 2)) := by
        apply Nat.mul_le_mul_left
        have : 10 * rs.length * (R + 2) ≤ 10 * (rs.length + 1) * (R + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hinc : 400 * (r.length + 1) ^ 3 + 80 * (r.length + 1) * 2 + 20 * (r.length + 1) ^ 2 +
          (rowF r).size + ((rowF r).size + ((rs.map rowF).map ENDTForm.size).sum) + 6 ≤
          600 * (R + 1) ^ 3 + 10 * (rs.length + 1) * (R + 2) := by
        have h1 : 80 * (r.length + 1) * 2 ≤ 160 * (R + 1) ^ 3 := by omega
        have h2 : 20 * (r.length + 1) ^ 2 ≤ 20 * (R + 1) ^ 3 := by omega
        have h3 : 400 * (r.length + 1) ^ 3 ≤ 400 * (R + 1) ^ 3 := by omega
        have h4 : (rowF r).size + ((rowF r).size + ((rs.map rowF).map ENDTForm.size).sum) + 6 ≤
            10 * (rs.length + 1) * (R + 2) := by
          have : rs.length * (2 * R + 1) + 4 * R + 8 ≤ 10 * (rs.length + 1) * (R + 2) := by
            nlinarith
          omega
        omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Proposition 5.9 (Das–Delkos 2025 — Generalized Column Splitting):** For any list of column
variable lists `cols`, derives `t^{cols.flatten}_{cols.length + 1} ⊢ cols.flatMap pairCollisions`
in polynomial size. -/
theorem posBuf_prop59_cols {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (C L : Nat) :
    ∀ (cols : List (List (Fin n))) (iAll : Nat),
      (∀ c ∈ cols, c.length ≤ C) → cols.flatten.length ≤ L →
      (∀ d ≤ cols.length, ∀ j : Nat, j ≤ cols.length + 1 →
        ∃ i, ht.idx (cols.drop d).flatten j = some i) →
      (∀ c ∈ cols, ∃ i, ht.idx c 2 = some i) →
      ht.idx cols.flatten ((cols.length + 1 : Nat) : Int) = some iAll →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧
        b'.seqAt idx = some ⟨[.ext iAll], cols.flatMap pairCollisions⟩ ∧
        b'.size ≤ b.size + cols.length *
          (160 * (C + 1) + 90 * (L + 1) * (cols.length + 2) + 55 * (C + L + 1) ^ 2 +
            80 * (C + 1) ^ 3 + 15 * (cols.length + 1) * (C + 1) ^ 2 + 20) + 15 := by
  intro cols
  induction cols with
  | nil =>
      intro iAll _ _ _ _ hAll
      have hdef := ht.def_nil_ne 1 iAll (by omega) hAll
      have hwf0 : posSeqWF env ⟨[.const false], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
      obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posBuf_push_axFalse b _ hwf0 List.mem_cons_self
      have hwf1 : posSeqWF env ⟨[.ext iAll], []⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hAll]
      obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posBuf_push_extL b1 _ h1s hdef hwf1 List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b2, j1, h1e.trans h2e, h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ENDTForm.size, List.length_nil] at h1z h2z ⊢; omega
  | cons c cs ih =>
      intro iAll hC hL htails hcols hAll
      have hcLen : c.length ≤ C := hC c List.mem_cons_self
      have hcsLen : cs.flatten.length ≤ L := by
        simp only [List.flatten_cons, List.length_append] at hL; omega
      obtain ⟨iCS, hCS⟩ := htails 1 (by simp) (cs.length + 1) (by simp)
      simp only [List.drop_succ_cons, List.drop_zero] at hCS
      obtain ⟨b1, jCS, h1e, h1s, h1z⟩ := ih iCS
        (fun x hx => hC x (List.mem_cons_of_mem _ hx)) hcsLen
        (fun d hd j hj => by
          have := htails (d + 1) (by simp; omega) j (by simp; omega)
          simpa [List.drop_succ_cons] using this)
        (fun x hx => hcols x (List.mem_cons_of_mem _ hx)) hCS
      obtain ⟨iC2, hC2⟩ := hcols c List.mem_cons_self
      obtain ⟨b2, jC2, h2e, h2s, h2z⟩ := posBuf_lemma58 ht b1 c iC2 hC2
      have hflat : (c :: cs).flatten = c ++ cs.flatten := rfl
      have hkl : ((1 + (cs.length + 1) : Nat) : Int) = (((c :: cs).length + 1 : Nat) : Int) := by
        simp; omega
      obtain ⟨b3, jSp, h3e, h3s, h3z⟩ := posBuf_lemma54_2 ht b2 (hExt.of_extends (h1e.trans h2e))
        c cs.flatten 1 (cs.length + 1)
        (fun j hj => by
          have := htails 1 (by simp) j (by simp; omega)
          simpa [List.drop_succ_cons] using this)
        (by simpa [hflat, hkl] using hAll) hC2 hCS
      have hpcAll : ∀ x ∈ c :: cs,
          (∀ Y ∈ pairCollisions x, isPosENDT Y = true ∧ Y.extVarsLt env.env.defs.length = true) :=
        fun x _ => (pairCollisions_spec env x).1
      have hpcSum : ∀ l : List (List (Fin n)), (∀ x ∈ l, x.length ≤ C) →
          ((l.flatMap pairCollisions).map ENDTForm.size).sum ≤ l.length * (5 * C ^ 2) := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ihx =>
            have h1 := (pairCollisions_spec env x).2
            have hxl := hl x List.mem_cons_self
            have hsq : x.length ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hxl 2
            have h2 := ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
              Nat.add_mul, Nat.one_mul]; nlinarith only [h1, hsq, h2]
      have hwf1 : posSeqWF env ⟨[.ext iAll], .ext iCS :: pairCollisions c⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; rfl
        · intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY'; rfl
          exact (hpcAll c List.mem_cons_self Y hY').1
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; simp [ENDTForm.extVarsLt, ht.idx_lt hAll]
        · intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY'
          · simp [ENDTForm.extVarsLt, ht.idx_lt hCS]
          · exact (hpcAll c List.mem_cons_self Y hY').2
      obtain ⟨b4, jK1, h4e, h4s, h4z⟩ := posBuf_push_cut b3 (.ext iC2)
        ⟨[.ext iAll], .ext iCS :: pairCollisions c⟩ h3s (h3e _ _ h2s) rfl
        (by simp [ENDTForm.extVarsLt, ht.idx_lt hC2]) hwf1 (fun _ h => h)
        (fun Y hY => by
          rcases List.mem_cons.mp hY with rfl | hY'
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hY'
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => List.mem_cons_of_mem _ hY)
      have hwf2 : posSeqWF env ⟨[.ext iAll], (c :: cs).flatMap pairCollisions⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; rfl
        · intro Y hY
          obtain ⟨x, hx, hYx⟩ := List.mem_flatMap.mp hY; exact (hpcAll x hx Y hYx).1
        · intro X hX; obtain rfl := List.mem_singleton.mp hX; simp [ENDTForm.extVarsLt, ht.idx_lt hAll]
        · intro Y hY
          obtain ⟨x, hx, hYx⟩ := List.mem_flatMap.mp hY; exact (hpcAll x hx Y hYx).2
      obtain ⟨b5, jK2, h5e, h5s, h5z⟩ := posBuf_push_cut b4 (.ext iCS)
        ⟨[.ext iAll], (c :: cs).flatMap pairCollisions⟩ h4s ((h2e.trans (h3e.trans h4e)) _ _ h1s)
        rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hCS]) hwf2 (fun _ h => h)
        (fun Y hY => by
          rcases List.mem_cons.mp hY with rfl | hY'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hY'))
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => List.mem_append_right _ hY)
      refine ⟨b5, jK2, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), h5s, ?_⟩
      have hpcC := (pairCollisions_spec env c).2
      have hpcFull := hpcSum (c :: cs) hC
      have hc2 : c.length ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hcLen 2
      have hc3 : (c.length + 1) ^ 3 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hCL2 : (c.length + cs.flatten.length + 1) ^ 2 ≤ (C + L + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hmono_ih : cs.length *
          (160 * (C + 1) + 90 * (L + 1) * (cs.length + 2) + 55 * (C + L + 1) ^ 2 +
            80 * (C + 1) ^ 3 + 15 * (cs.length + 1) * (C + 1) ^ 2 + 20) ≤
          cs.length *
          (160 * (C + 1) + 90 * (L + 1) * (cs.length + 1 + 2) + 55 * (C + L + 1) ^ 2 +
            80 * (C + 1) ^ 3 + 15 * (cs.length + 1 + 1) * (C + 1) ^ 2 + 20) := by
        apply Nat.mul_le_mul_left
        have h1 : 90 * (L + 1) * (cs.length + 2) ≤ 90 * (L + 1) * (cs.length + 1 + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 15 * (cs.length + 1) * (C + 1) ^ 2 ≤ 15 * (cs.length + 1 + 1) * (C + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hterm : 80 * (c.length + 1) * (1 + 1) +
          90 * (cs.flatten.length + 1) * (1 + (cs.length + 1) + 1) +
          55 * (c.length + cs.flatten.length + 1) ^ 2 +
          80 * (c.length + 1) ^ 3 +
          ((pairCollisions c).map ENDTForm.size).sum +
          (((c :: cs).flatMap pairCollisions).map ENDTForm.size).sum + 6 ≤
          160 * (C + 1) + 90 * (L + 1) * (cs.length + 1 + 2) + 55 * (C + L + 1) ^ 2 +
            80 * (C + 1) ^ 3 + 15 * (cs.length + 1 + 1) * (C + 1) ^ 2 + 20 := by
        have hmul1 : 90 * (cs.flatten.length + 1) * (1 + (cs.length + 1) + 1) ≤
            90 * (L + 1) * (cs.length + 1 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 90 (by omega)) (by omega)
        have hmul2 : (cs.length + 1) * (5 * C ^ 2) + 5 * C ^ 2 ≤
            15 * (cs.length + 1 + 1) * (C + 1) ^ 2 := by
          have hCsq : C ^ 2 ≤ (C + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          nlinarith only [hCsq]
        simp only [List.length_cons] at hpcFull
        nlinarith only [hcLen, hc2, hc3, hCL2, hpcC, hpcFull, hmul1, hmul2]
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ENDTForm.size, List.length_cons] at h4z h5z ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Fold any succedent list `Δ` into the single disjunction `[posOrList Δ]` via `orR` steps. -/
theorem posBuf_fold_orR {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (Γ Δ : List (ENDTForm n)) {idx : Nat} (hS : b.seqAt idx = some ⟨Γ, Δ⟩)
    (hΓp : ∀ X ∈ Γ, isPosENDT X = true) (hΔp : ∀ Y ∈ Δ, isPosENDT Y = true)
    (hΓe : ∀ X ∈ Γ, X.extVarsLt env.env.defs.length = true)
    (hΔe : ∀ Y ∈ Δ, Y.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx' : Nat),
      b.Extends b' ∧ b'.seqAt idx' = some ⟨Γ, [posOrList Δ]⟩ ∧
      b'.size ≤ b.size + (Δ.length + 1) *
        ((Γ.map ENDTForm.size).sum + (Δ.map ENDTForm.size).sum + Δ.length + 4) := by
  have hloop : ∀ (suf pre : List (ENDTForm n)) (b0 : PosELNDTBuf n env) (i0 : Nat),
      b0.seqAt i0 = some ⟨Γ, pre ++ suf⟩ →
      (∀ Y ∈ pre, isPosENDT Y = true ∧ Y.extVarsLt env.env.defs.length = true) →
      (∀ Y ∈ suf, isPosENDT Y = true ∧ Y.extVarsLt env.env.defs.length = true) →
      ∃ (b1 : PosELNDTBuf n env) (i1 : Nat),
        b0.Extends b1 ∧ b1.seqAt i1 = some ⟨Γ, pre ++ [posOrList suf]⟩ ∧
        b1.size ≤ b0.size + (suf.length + 1) *
          ((Γ.map ENDTForm.size).sum + (pre.map ENDTForm.size).sum +
            (suf.map ENDTForm.size).sum + suf.length + 4) := by
    intro suf
    induction suf with
    | nil =>
        intro pre b0 i0 hi0 hpre _
        have hwf : posSeqWF env ⟨Γ, pre ++ [.const false]⟩ = true := by
          apply posSeqWF_mk hΓp
          · intro Y hY; rcases List.mem_append.mp hY with h | h
            · exact (hpre Y h).1
            · obtain rfl := List.mem_singleton.mp h; rfl
          · exact hΓe
          · intro Y hY; rcases List.mem_append.mp hY with h | h
            · exact (hpre Y h).2
            · obtain rfl := List.mem_singleton.mp h; rfl
        obtain ⟨b1, i1, h1e, h1s, h1z⟩ := posBuf_push_struct b0 _ hi0 hwf (fun _ h => h)
          (fun Y hY => List.mem_append_left _ (by simpa using hY))
        refine ⟨b1, i1, h1e, h1s, ?_⟩
        simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, ENDTForm.size, List.length_nil] at h1z ⊢
        omega
    | cons A rest ih =>
        intro pre b0 i0 hi0 hpre hsuf
        cases rest with
        | nil =>
            exact ⟨b0, i0, PosELNDTBuf.Extends.refl b0, hi0, Nat.le_add_right _ _⟩
        | cons B rest' =>
            have hAwf := hsuf A List.mem_cons_self
            have hRwf : ∀ Y ∈ B :: rest', isPosENDT Y = true ∧ Y.extVarsLt env.env.defs.length = true :=
              fun Y hY => hsuf Y (List.mem_cons_of_mem _ hY)
            have hi0' : b0.seqAt i0 = some ⟨Γ, (pre ++ [A]) ++ (B :: rest')⟩ := by
              simpa [List.append_assoc] using hi0
            obtain ⟨b1, i1, h1e, h1s, h1z⟩ := ih (pre ++ [A]) b0 i0 hi0'
              (fun Y hY => by
                rcases List.mem_append.mp hY with h | h
                · exact hpre Y h
                · obtain rfl := List.mem_singleton.mp h; exact hAwf)
              hRwf
            let R := posOrList (B :: rest')
            have hRpos := posOrList_wf env.env.defs.length (B :: rest') hRwf
            have hwf : posSeqWF env ⟨Γ, pre ++ [.or A R]⟩ = true := by
              have hRp := hRpos.1; have hRe := hRpos.2
              apply posSeqWF_mk hΓp
              · intro Y hY; rcases List.mem_append.mp hY with h | h
                · exact (hpre Y h).1
                · obtain rfl := List.mem_singleton.mp h; simp [R, isPosENDT, hAwf.1, hRp]
              · exact hΓe
              · intro Y hY; rcases List.mem_append.mp hY with h | h
                · exact (hpre Y h).2
                · obtain rfl := List.mem_singleton.mp h; simp [R, ENDTForm.extVarsLt, hAwf.2, hRe]
            obtain ⟨b2, i2, h2e, h2s, h2z⟩ := posBuf_push_orR b1 A R ⟨Γ, pre ++ [.or A R]⟩ h1s hwf
              (List.mem_append_right _ List.mem_cons_self) (fun _ h => h)
              (fun Y hY => by
                simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
                  List.mem_cons, List.not_mem_nil, or_false] at hY
                rcases hY with h | rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self)
            refine ⟨b2, i2, h1e.trans h2e, by simpa [posOrList, R] using h2s, ?_⟩
            have hRsz := size_posOrList_le (B :: rest')
            simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero, ENDTForm.size, List.length_cons] at h1z h2z hRsz ⊢
            set M := (Γ.map ENDTForm.size).sum + (pre.map ENDTForm.size).sum + A.size +
              (B.size + (rest'.map ENDTForm.size).sum)
            have h1z' : b1.size ≤ b0.size + (rest'.length + 2) * (M + (rest'.length + 1) + 4) := by
              have : (Γ.map ENDTForm.size).sum + ((pre.map ENDTForm.size).sum + A.size) +
                  (B.size + (rest'.map ENDTForm.size).sum) = M := by omega
              rw [this] at h1z; exact h1z
            have h2step : b2.size ≤ b1.size + (M + (rest'.length + 2) + 4) := by
              dsimp only [R] at h2z; omega
            have hmono : (rest'.length + 2) * (M + (rest'.length + 1) + 4) +
                (M + (rest'.length + 2) + 4) ≤
                (rest'.length + 3) * (M + (rest'.length + 2) + 4) := by nlinarith
            have heq : (rest'.length + 3) * (M + (rest'.length + 2) + 4) =
                (rest'.length + 1 + 1 + 1) *
                  ((Γ.map ENDTForm.size).sum + (pre.map ENDTForm.size).sum +
                    (A.size + (B.size + (rest'.map ENDTForm.size).sum)) +
                    (rest'.length + 1 + 1) + 4) := by dsimp only [M]; ring
            omega
  obtain ⟨b1, i1, h1e, h1s, h1z⟩ := hloop Δ [] b idx hS (fun _ h => by cases h)
    (fun Y hY => ⟨hΔp Y hY, hΔe Y hY⟩)
  exact ⟨b1, i1, h1e, by simpa using h1s, by simpa using h1z⟩

/-- All row prefix/suffix/singleton lists needed for `PHP_n` (`Theorem 5.2`). -/
def phpRowSublists (n : Nat) : List (List (Fin ((n + 1) * n))) :=
  (List.finRange (n + 1)).flatMap fun i =>
    let r := phpRowVars n i
    (List.range (n + 1)).map (fun k => r.take k) ++
    (List.range (n + 1)).map (fun k => r.drop k) ++
    r.map (fun v => [v])

/-- Row-boundary suffix lists of `phpAllRowVars n`. -/
def phpRowTails (n : Nat) : List (List (Fin ((n + 1) * n))) :=
  (List.range (n + 2)).map fun d => (((List.finRange (n + 1)).map (phpRowVars n)).drop d).flatten

/-- Column-boundary suffix lists of `phpAllColVars n`. -/
def phpColTails (n : Nat) : List (List (Fin ((n + 1) * n))) :=
  (List.range (n + 1)).map fun d => (((List.finRange n).map (phpColVars n)).drop d).flatten

/-- Complete polynomial list of variable tuples whose threshold tables are allocated for `PHP_n`. -/
def phpThreshLists (n : Nat) : List (List (Fin ((n + 1) * n))) :=
  phpRowSublists n ++ phpRowTails n ++ ((List.finRange n).map (phpColVars n)) ++
    phpColTails n ++ permPullChainLists (buildPermPulls [] (phpAllRowVars n) (phpAllColVars n).reverse)

/-- `Definition 5.1` (`Das–Delkos 2025`): single-disjunction RHS form of `PHP_n`,
`{ ⋁_j p_{i,j} }_{i ≤ n} ⊢ ⋁_{i₁ < i₂, j} (0 p_{i₁,j} (0 ∨ p_{i₂,j}))`. -/
def phpDef51Seq (n : Nat) : BDKSeq (ENDTForm ((n + 1) * n)) where
  ant := (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)).ant
  suc := [posOrList (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)).suc]

/-- Helper: every collision in `pairCollisions (phpColVars n j)` lies in
`(monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)).suc`. -/
private theorem phpCol_pairCollisions_sub (n : Nat) (j : Fin n) :
    ∀ Y ∈ pairCollisions (phpColVars n j),
      Y ∈ (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)).suc := by
  have hgen : ∀ (is : List (Fin (n + 1))), is.Pairwise (fun a b => a.val < b.val) →
      ∀ Y ∈ pairCollisions (is.map (fun i => phpVar n i j)),
        ∃ i₁ ∈ is, ∃ i₂ ∈ is, i₁.val < i₂.val ∧
          Y = posConjForm (phpVar n i₁ j) (.atom (posLit (phpVar n i₂ j))) := by
    intro is
    induction is with
    | nil => intro _ _ h; cases h
    | cons i₁ rest ih =>
        intro hpw Y hY
        obtain ⟨hlt, hpwR⟩ := List.pairwise_cons.mp hpw
        simp only [List.map_cons, pairCollisions, List.mem_append] at hY
        rcases hY with h1 | h2
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
          obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.mp hv
          exact ⟨i₁, List.mem_cons_self, i₂, List.mem_cons_of_mem _ hi₂, hlt i₂ hi₂, rfl⟩
        · obtain ⟨a, ha, b, hb, hab, rfl⟩ := ih hpwR Y h2
          exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, rfl⟩
  have hpwFin : (List.finRange (n + 1)).Pairwise (fun a b => a.val < b.val) :=
    List.pairwise_iff_getElem.mpr fun a b ha hb hab => by simp [List.getElem_finRange]; exact hab
  intro Y hY
  obtain ⟨i₁, _, i₂, _, hlt, rfl⟩ := hgen (List.finRange (n + 1)) hpwFin Y hY
  refine List.mem_map.mpr ⟨phpHoleCollisionMono n i₁ i₂ j, ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
    refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · simp [phpHoleCollisionMono, monoFormToPosENDT, (phpVar n i₁ j).isLt, (phpVar n i₂ j).isLt]

/-- **Theorem 5.2 (Das–Delkos 2025 — Polynomial `eLNDT+` Proofs of `PHP_n` over Live
`MonotoneSequentMLKCore.phpMonotoneSequent`):** For EVERY `n : Nat`, there is an explicit
polynomial-size `eLNDT+` proof of `monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)` using
solely recursive positive threshold extensions (`Def 4.4`, `Thm 4.8`, `Prop 5.6`, `Prop 5.9`) with
zero sorting networks and zero expanders, of symbol size `≤ 660000 * (n + 2) ^ 16`. -/
theorem posELNDT_thm52_phpMonotoneSequent (n : Nat) :
    ∃ π : PosELNDTProof (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)),
      π.size ≤ 660000 * (n + 2) ^ 16 := by
  cases n with
  | zero =>
      let env := PosENDTExtEnv.empty 0
      have hseq : monoSeqToPosENDT ((0 + 1) * 0) (phpMonotoneSequent 0) = ⟨[.const false], []⟩ := by
        simp [monoSeqToPosENDT, phpMonotoneSequent, phpRowMono, MonoForm.bigOr, monoFormToPosENDT,
          List.finRange]
      have hwf : posSeqWF env (monoSeqToPosENDT ((0 + 1) * 0) (phpMonotoneSequent 0)) = true := by
        rw [hseq]; simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
      obtain ⟨b1, idx, _, h1s, h1z⟩ := posBuf_push_axFalse (PosELNDTBuf.empty env) _ hwf
        (by rw [hseq]; exact List.mem_cons_self)
      refine ⟨b1.toProof h1s hwf, ?_⟩
      rw [b1.toProof_size h1s hwf, h1z, hseq]
      simp [env, PosENDTExtEnv.empty, PosENDTExtEnv.size, ENDTExtEnv.size,
        PosELNDTBuf.empty, PosELNDTBuf.size, BDKSeq.size, ENDTForm.size]
  | succ m =>
      set N := m + 1
      set L := (N + 1) * N
      have hNpos : 1 ≤ N := Nat.succ_pos m
      have hNL : N + 1 ≤ L := by dsimp only [L]; nlinarith only [hNpos]
      have hLge2 : 2 ≤ L := by omega
      have hperm := phpAllRowVars_perm_col N
      have hpull := buildPermPulls_spec (phpAllColVars N).reverse [] (phpAllRowVars N)
        (hperm.2.2.trans (List.reverse_perm (phpAllColVars N)).symm)
      simp only [List.length_nil, Nat.zero_add, hperm.1, List.length_reverse, hperm.2.1] at hpull
      -- Bound length and element lengths of `phpThreshLists N`.
      have hflat_eq : ∀ {α β : Type} (f : α → List β) (xs : List α), (xs.map f).flatten = xs.flatMap f := by
        intro α β f xs; induction xs with
        | nil => rfl
        | cons x rest ih => simp [ih]
      have hrows_flat : ((List.finRange (N + 1)).map (phpRowVars N)).flatten = phpAllRowVars N :=
        hflat_eq (phpRowVars N) (List.finRange (N + 1))
      have hcols_flat : ((List.finRange N).map (phpColVars N)).flatten = phpAllColVars N :=
        hflat_eq (phpColVars N) (List.finRange N)
      have hmaxLen : ∀ l ∈ phpThreshLists N, l.length ≤ L := by
        intro l hl
        simp only [phpThreshLists, List.mem_append] at hl
        rcases hl with (((h1 | h2) | h3) | h4) | h5
        · obtain ⟨i, _, hl⟩ := List.mem_flatMap.mp h1
          simp only [List.mem_append] at hl
          rcases hl with (ha | hb) | hc
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
            simp [phpRowVars]; omega
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
            simp [phpRowVars]; omega
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; simp; omega
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h2
          have hsub : (((List.finRange (N + 1)).map (phpRowVars N)).drop d).flatten.length ≤
              ((List.finRange (N + 1)).map (phpRowVars N)).flatten.length := by
            have := List.take_append_drop d ((List.finRange (N + 1)).map (phpRowVars N))
            have hlen := congrArg (fun x => x.flatten.length) this
            simp only [List.flatten_append, List.length_append] at hlen; omega
          rw [hrows_flat, hperm.1] at hsub; exact hsub
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h3
          simp [phpColVars]; omega
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h4
          have hsub : (((List.finRange N).map (phpColVars N)).drop d).flatten.length ≤
              ((List.finRange N).map (phpColVars N)).flatten.length := by
            have := List.take_append_drop d ((List.finRange N).map (phpColVars N))
            have hlen := congrArg (fun x => x.flatten.length) this
            simp only [List.flatten_append, List.length_append] at hlen; omega
          rw [hcols_flat, hperm.2.1] at hsub; exact hsub
        · exact hpull.2.2.1 l h5
      have hlistLen : (phpThreshLists N).length ≤ 10 * (L + 2) ^ 2 := by
        have h1 : (phpRowSublists N).length = (N + 1) * (3 * N + 2) := by
          have hgen : ∀ is : List (Fin (N + 1)),
              (is.flatMap fun i =>
                (List.range (N + 1)).map (fun k => (phpRowVars N i).take k) ++
                (List.range (N + 1)).map (fun k => (phpRowVars N i).drop k) ++
                (phpRowVars N i).map (fun v => [v])).length = is.length * (3 * N + 2) := by
            intro is; induction is with
            | nil => simp
            | cons i rest ih =>
                simp only [List.flatMap_cons, List.length_append, List.length_map,
                  List.length_range, List.length_cons, ih]
                have hlenRow : (phpRowVars N i).length = N := by simp [phpRowVars]
                rw [hlenRow]
                have hadd : (rest.length + 1) * (3 * N + 2) =
                    rest.length * (3 * N + 2) + (3 * N + 2) := by ring
                omega
          simpa [phpRowSublists, List.length_finRange] using hgen (List.finRange (N + 1))
        have h2 : (phpRowTails N).length = N + 2 := by simp [phpRowTails]
        have h3 : ((List.finRange N).map (phpColVars N)).length = N := by simp
        have h4 : (phpColTails N).length = N + 1 := by simp [phpColTails]
        have h5 := hpull.2.2.2
        have hLdef : (N + 1) * N = L := rfl
        simp only [phpThreshLists, List.length_append, h1, h2, h3, h4]
        nlinarith only [hNpos, hNL, hLdef, h5]
      -- Allocate the single `ThreshStore` covering `[-L - 1, N + 4)`.
      let st := (ThreshStore.empty L).allocMany (-(L : Int) - 1) (L + N + 5) (phpThreshLists N)
      obtain ⟨_, hcovAll, hstSz⟩ :=
        ThreshStore.allocMany_spec (-(L : Int) - 1) (L + N + 5) L (phpThreshLists N)
          (ThreshStore.empty L) hmaxLen
      have hcovMem : ∀ l ∈ phpThreshLists N, ∀ j : Int,
          -(L : Int) - 1 ≤ j → j ≤ (N + 3 : Int) → ∃ i, st.ht.idx l j = some i :=
        fun l hl j h1 h2 => hcovAll l hl j h1 (by omega)
      have hstSz4 : st.env.size ≤ 180 * (L + 2) ^ 4 := by
        have hempty : (ThreshStore.empty L).env.size = 0 := rfl
        rw [hempty, Nat.zero_add] at hstSz
        have hm1 : 6 * (L + 1) * (L + N + 5 + L) ≤ 18 * (L + 2) ^ 2 := by
          have : L + N + 5 + L ≤ 3 * (L + 2) := by omega
          nlinarith only [this]
        have hm2 : (phpThreshLists N).length * (6 * (L + 1) * (L + N + 5 + L)) ≤
            10 * (L + 2) ^ 2 * (18 * (L + 2) ^ 2) := Nat.mul_le_mul hlistLen hm1
        have hring : 10 * (L + 2) ^ 2 * (18 * (L + 2) ^ 2) = 180 * (L + 2) ^ 4 := by ring
        dsimp only [st]; omega
      -- Step 0: Precompute `e_i ⊢ e_i` for all extension variables in `st.env`.
      obtain ⟨b0, hExt0_raw, hb0Sz⟩ := posBuf_allExtId st.env
      have hExt0 : HasAllExtIds b0 := hExt0_raw
      have hRowAllMem : phpAllRowVars N ∈ phpThreshLists N := by
        have hmem : phpAllRowVars N ∈ phpRowTails N := by
          refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
          simpa using hrows_flat
        simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
      have hColAllMem : phpAllColVars N ∈ phpThreshLists N := by
        have hmem : phpAllColVars N ∈ phpColTails N := by
          refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
          simpa using hcols_flat
        simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inr hmem)
      obtain ⟨iRowAll, hiRowAll⟩ := hcovMem _ hRowAllMem ((N + 1 : Nat) : Int) (by omega) (by omega)
      obtain ⟨iColAll, hiColAll⟩ := hcovMem _ hColAllMem ((N + 1 : Nat) : Int) (by omega) (by omega)
      -- Step 1: `Proposition 5.6` (`LPHP_N ⊢ t^{phpAllRowVars N}_{N+1}`).
      let rows := (List.finRange (N + 1)).map (phpRowVars N)
      have hrows_len : rows.length = N + 1 := by simp [rows]
      have hSubMem : ∀ i : Fin (N + 1), ∀ l ∈
          (List.range (N + 1)).map (fun k => (phpRowVars N i).take k) ++
          (List.range (N + 1)).map (fun k => (phpRowVars N i).drop k) ++
          (phpRowVars N i).map (fun v => [v]), l ∈ phpThreshLists N := by
        intro i l hl
        have h1 : l ∈ phpRowSublists N := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hl⟩
        simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      obtain ⟨b1, jP56, h1e, h1s, h1z⟩ := posBuf_prop56_rows st.ht b0 hExt0 N rows iRowAll
        (fun r hr => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; simp [phpRowVars])
        (fun d hd j hj1 hj2 => by
          have hmem : (rows.drop d).flatten ∈ phpThreshLists N := by
            have hm : (rows.drop d).flatten ∈ phpRowTails N :=
              List.mem_map.mpr ⟨d, List.mem_range.mpr (by rw [hrows_len] at hd; omega), rfl⟩
            simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
          exact hcovMem _ hmem j (by omega) (by rw [hrows_len] at hj2; omega))
        (fun r hr pre suf a hsplit => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
          have hrlen : (phpRowVars N i).length = N := by simp [phpRowVars]
          have hplen : pre.length + 1 ≤ N := by
            have := congrArg List.length hsplit; simp [hrlen] at this; omega
          have hpre_eq : pre = (phpRowVars N i).take pre.length := by
            rw [hsplit, List.take_left]
          have hasuf_eq : a :: suf = (phpRowVars N i).drop pre.length := by
            rw [hsplit, List.drop_left]
          have hsuf_eq : suf = (phpRowVars N i).drop (pre.length + 1) := by
            have : (phpRowVars N i) = (pre ++ [a]) ++ suf := by simp [hsplit]
            rw [this]; simp [List.drop_left]
          have ha_mem : a ∈ phpRowVars N i := by rw [hsplit]; simp
          have hmPre : pre ∈ phpThreshLists N :=
            hSubMem i pre (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨pre.length, List.mem_range.mpr (by omega), hpre_eq.symm⟩)))
          have hmAS : a :: suf ∈ phpThreshLists N :=
            hSubMem i (a :: suf) (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨pre.length, List.mem_range.mpr (by omega), hasuf_eq.symm⟩)))
          have hmA : [a] ∈ phpThreshLists N :=
            hSubMem i [a] (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha_mem, rfl⟩))
          have hmSuf : suf ∈ phpThreshLists N :=
            hSubMem i suf (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨pre.length + 1, List.mem_range.mpr (by omega), hsuf_eq.symm⟩)))
          exact ⟨fun j _ _ => hcovMem _ hmPre j (by omega) (by omega),
            fun j _ _ => hcovMem _ hmAS j (by omega) (by omega),
            hcovMem _ hmA 1 (by omega) (by omega),
            hcovMem _ hmSuf 0 (by omega) (by omega)⟩)
        (fun r hr j h1 h2 => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
          have hm : phpRowVars N i ∈ phpThreshLists N :=
            hSubMem i _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)))
          exact hcovMem _ hm j (by omega) (by omega))
        (by simpa [rows, hrows_flat, hrows_len] using hiRowAll)
      -- Step 2: `Theorem 4.8` (`t^{phpAllRowVars N}_{N+1} ⊢ t^{phpAllColVars N}_{N+1}`).
      obtain ⟨b2, jT48, _, h2e, h2F, _, h2z⟩ := posBuf_thm48_perm st.ht b1 (hExt0.of_extends h1e)
        (phpAllRowVars N) (phpAllColVars N) hperm.2.2 ((N + 1 : Nat) : Int)
        (fun l hl off hoff => by
          have hm : l ∈ phpThreshLists N := by
            simp only [phpThreshLists, List.mem_append]; exact Or.inr hl
          rw [hperm.1] at hoff
          exact hcovMem l hm _ (by omega) (by omega))
        hiRowAll hiColAll
      -- Step 3: `Proposition 5.9` (`t^{phpAllColVars N}_{N+1} ⊢ cols.flatMap pairCollisions`).
      let cols := (List.finRange N).map (phpColVars N)
      have hcols_len : cols.length = N := by simp [cols]
      obtain ⟨b3, jP59, h3e, h3s, h3z⟩ := posBuf_prop59_cols st.ht b2
        (hExt0.of_extends (h1e.trans h2e)) (N + 1) L cols iColAll
        (fun c hc => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; simp [phpColVars])
        (by rw [hcols_flat, hperm.2.1])
        (fun d hd j hj => by
          have hmem : (cols.drop d).flatten ∈ phpThreshLists N := by
            have hm : (cols.drop d).flatten ∈ phpColTails N :=
              List.mem_map.mpr ⟨d, List.mem_range.mpr (by rw [hcols_len] at hd; omega), rfl⟩
            simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inr hm)
          exact hcovMem _ hmem j (by omega) (by rw [hcols_len] at hj; omega))
        (fun c hc => by
          have hm : c ∈ phpThreshLists N := by
            simp only [phpThreshLists, List.mem_append]; exact Or.inl (Or.inl (Or.inr hc))
          exact hcovMem _ hm 2 (by omega) (by omega))
        (by simpa [cols, hcols_flat, hcols_len] using hiColAll)
      -- Step 4: Cut `Prop 5.6` + `Thm 4.8` + `Prop 5.9` and apply `struct` into `monoSeqToPosENDT`.
      let Sgoal := monoSeqToPosENDT L (phpMonotoneSequent N)
      have hant_eq : rows.map (fun r => posOrList (r.map (fun v => .atom (posLit v)))) = Sgoal.ant := by
        dsimp only [rows, Sgoal, monoSeqToPosENDT, phpMonotoneSequent]
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_def, phpRowMono, phpRowVars]
        rw [monoFormToPosENDT_bigOr, List.map_map, List.map_map]
        congr 1; apply List.map_congr_left
        intro j _
        have hlt : (phpVar N i j).val < L := (phpVar N i j).isLt
        simp [monoFormToPosENDT, hlt, Fin.eta]
      rw [hant_eq] at h1s
      have hgoal_wf : posSeqWF st.env Sgoal = true := by
        apply posSeqWF_mk
        · intro X hX; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hX; exact (monoFormToPosENDT_wf L φ).1
        · intro Y hY; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hY; exact (monoFormToPosENDT_wf L φ).1
        · intro X hX; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hX
          exact (monoFormToPosENDT L φ).extVarsLt_mono (Nat.zero_le _) (monoFormToPosENDT_wf L φ).2
        · intro Y hY; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hY
          exact (monoFormToPosENDT L φ).extVarsLt_mono (Nat.zero_le _) (monoFormToPosENDT_wf L φ).2
      have hwfMid : posSeqWF st.env ⟨Sgoal.ant, [.ext iColAll]⟩ = true := by
        apply posSeqWF_mk
        · intro X hX; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hX; exact (monoFormToPosENDT_wf L φ).1
        · intro Y hY; obtain rfl := List.mem_singleton.mp hY; rfl
        · intro X hX; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hX
          exact (monoFormToPosENDT L φ).extVarsLt_mono (Nat.zero_le _) (monoFormToPosENDT_wf L φ).2
        · intro Y hY; obtain rfl := List.mem_singleton.mp hY
          simp [ENDTForm.extVarsLt, st.ht.idx_lt hiColAll]
      obtain ⟨b4, jMid, h4e, h4s, h4z⟩ := posBuf_push_cut b3 (.ext iRowAll)
        ⟨Sgoal.ant, [.ext iColAll]⟩ ((h2e.trans h3e) _ _ h1s) (h3e _ _ h2F) rfl
        (by simp [ENDTForm.extVarsLt, st.ht.idx_lt hiRowAll]) hwfMid (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      obtain ⟨b5, jFin, h5e, h5s, h5z⟩ := posBuf_push_cut b4 (.ext iColAll) Sgoal h4s
        (h4e _ _ h3s) rfl (by simp [ENDTForm.extVarsLt, st.ht.idx_lt hiColAll]) hgoal_wf
        (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by
          obtain ⟨c, hc, hYc⟩ := List.mem_flatMap.mp hY
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          exact phpCol_pairCollisions_sub N j Y hYc)
      refine ⟨b5.toProof h5s hgoal_wf, ?_⟩
      rw [b5.toProof_size h5s hgoal_wf]
      -- Assemble polynomial bound `≤ 660000 * (N + 2) ^ 16`.
      have hL2N : L + 2 ≤ (N + 2) ^ 2 := by dsimp only [L]; nlinarith only [hNpos]
      have hpow8 : (L + 2) ^ 8 ≤ (N + 2) ^ 16 := by
        have := Nat.pow_le_pow_left hL2N 8
        have hr : ((N + 2) ^ 2) ^ 8 = (N + 2) ^ 16 := by ring
        omega
      have hpow48 : (L + 2) ^ 4 ≤ (L + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow38 : (L + 2) ^ 3 ≤ (L + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hb0_bd : b0.size ≤ 648000 * (L + 2) ^ 8 := by
        have hsq := Nat.pow_le_pow_left hstSz4 2
        have hr : (180 * (L + 2) ^ 4) ^ 2 = 32400 * (L + 2) ^ 8 := by ring
        omega
      have h1_bd : b1.size ≤ b0.size + 700 * (L + 2) ^ 4 := by
        rw [hrows_len] at h1z
        have hN3 : (N + 1) ^ 3 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hN2 : (N + 1) * (N + 2) ≤ (L + 2) ^ 2 := by nlinarith only [hNL]
        have hL23 : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep : (N + 1) * (600 * (N + 1) ^ 3 + 10 * (N + 1) * (N + 2)) + 25 ≤
            700 * (L + 2) ^ 4 := by
          have ha1 : 10 * (N + 1) * (N + 2) ≤ 10 * (L + 2) ^ 3 := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 (Nat.le_trans hN2 hL23)
          have ha : 600 * (N + 1) ^ 3 + 10 * (N + 1) * (N + 2) ≤ 610 * (L + 2) ^ 3 := by omega
          have hb : (N + 1) * (600 * (N + 1) ^ 3 + 10 * (N + 1) * (N + 2)) ≤
              (L + 2) * (610 * (L + 2) ^ 3) := Nat.mul_le_mul (by omega) ha
          have hc : (L + 2) * (610 * (L + 2) ^ 3) = 610 * (L + 2) ^ 4 := by ring
          have hd : 25 ≤ 90 * (L + 2) ^ 4 := by
            have : 1 ≤ (L + 2) ^ 4 := Nat.one_le_pow 4 (L + 2) (by omega); omega
          omega
        omega
      have h2_bd : b2.size ≤ b1.size + 2000 * (L + 2) ^ 3 := by
        have hlenL : (phpAllRowVars N).length = L := hperm.1
        rw [hlenL] at h2z
        have : L * (1810 * (L + 1) ^ 2) ≤ 2000 * (L + 2) ^ 3 := by
          have h1 : (L + 1) ^ 2 ≤ (L + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2 : L * (1810 * (L + 1) ^ 2) ≤ (L + 2) * (1810 * (L + 2) ^ 2) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 1810 h1)
          have h3 : (L + 2) * (1810 * (L + 2) ^ 2) = 1810 * (L + 2) ^ 3 := by ring
          omega
        omega
      have h3_bd : b3.size ≤ b2.size + 1000 * (L + 2) ^ 4 := by
        rw [hcols_len] at h3z
        have hN3 : (N + 1 + 1) ^ 3 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hCL2 : (N + 1 + L + 1) ^ 2 ≤ 4 * (L + 2) ^ 2 := by nlinarith only [hNL]
        have hN2 : (N + 1 + 1) ^ 2 ≤ (L + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hL13 : (L + 2) ≤ (L + 2) ^ 3 := by
          have h1 : (L + 2) ^ 1 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using h1
        have hL23 : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have hinner : 160 * (N + 1 + 1) + 90 * (L + 1) * (N + 2) + 55 * (N + 1 + L + 1) ^ 2 +
            80 * (N + 1 + 1) ^ 3 + 15 * (N + 1) * (N + 1 + 1) ^ 2 + 20 ≤ 900 * (L + 2) ^ 3 := by
          have ha : 90 * (L + 1) * (N + 2) ≤ 90 * (L + 2) ^ 2 := by nlinarith only [hNL]
          have hb : 15 * (N + 1) * (N + 1 + 1) ^ 2 ≤ 15 * (L + 2) ^ 3 := by
            have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 15 (show N + 1 ≤ L + 2 by omega)) hN2
            have h2 : 15 * (L + 2) * (L + 2) ^ 2 = 15 * (L + 2) ^ 3 := by ring
            omega
          have hc : 160 * (N + 1 + 1) ≤ 160 * (L + 2) ^ 3 :=
            Nat.mul_le_mul_left 160 (Nat.le_trans (by omega) hL13)
          have hd : 20 ≤ 20 * (L + 2) ^ 3 := by
            have : 1 ≤ (L + 2) ^ 3 := Nat.one_le_pow 3 (L + 2) (by omega); omega
          omega
        have hmul : N * (160 * (N + 1 + 1) + 90 * (L + 1) * (N + 2) + 55 * (N + 1 + L + 1) ^ 2 +
            80 * (N + 1 + 1) ^ 3 + 15 * (N + 1) * (N + 1 + 1) ^ 2 + 20) ≤
            900 * (L + 2) ^ 4 := by
          have h1 := Nat.mul_le_mul (show N ≤ L + 2 by omega) hinner
          have h2 : (L + 2) * (900 * (L + 2) ^ 3) = 900 * (L + 2) ^ 4 := by ring
          omega
        have h15 : 15 ≤ 100 * (L + 2) ^ 4 := by
          have : 1 ≤ (L + 2) ^ 4 := Nat.one_le_pow 4 (L + 2) (by omega); omega
        omega
      have hSgoal_sz : Sgoal.size ENDTForm.size ≤ 20 * (L + 2) ^ 3 := by
        have hantSz : (Sgoal.ant.map ENDTForm.size).sum ≤ 3 * (L + 2) ^ 2 := by
          rw [← hant_eq]
          have hgen : ∀ l : List (List (Fin L)), (∀ r ∈ l, r.length ≤ N) →
              ((l.map (fun r => posOrList (r.map (fun v => ENDTForm.atom (posLit v))))).map
                ENDTForm.size).sum ≤ l.length * (2 * N + 1) := by
            intro l hl; induction l with
            | nil => simp
            | cons r rs ihr =>
                have hr1 := size_posOrList_le (r.map (fun v => ENDTForm.atom (posLit v)))
                have hsum : ((r.map (fun v => ENDTForm.atom (posLit v))).map ENDTForm.size).sum =
                    r.length := by
                  clear ihr hl hr1; induction r with
                  | nil => rfl
                  | cons _ _ ihx =>
                      simp only [List.map_cons, List.sum_cons, ENDTForm.size, ihx,
                        List.length_cons]; omega
                simp only [List.length_map, hsum] at hr1
                have hrl := hl r List.mem_cons_self
                have iht := ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                omega
          have h1 := hgen rows (fun r hr => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; simp [phpRowVars])
          rw [hrows_len] at h1; nlinarith only [h1, hNL]
        have hsucSz : (Sgoal.suc.map ENDTForm.size).sum ≤ 10 * (L + 2) ^ 3 := by
          have hlen : Sgoal.suc.length ≤ (N + 1) * (N + 1) * N := by
            dsimp only [Sgoal, monoSeqToPosENDT, phpMonotoneSequent]
            rw [List.length_map]
            have hgen1 : ∀ xs : List (Fin (N + 1)),
                (xs.flatMap fun i₁ =>
                  ((List.finRange (N + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
                    (List.finRange N).map fun j => phpHoleCollisionMono N i₁ i₂ j).length ≤
                xs.length * ((N + 1) * N) := by
              intro xs; induction xs with
              | nil => simp
              | cons i₁ rest ih =>
                  have hfilt : ((List.finRange (N + 1)).filter fun i₂ =>
                      decide (i₁.val < i₂.val)).length ≤ N + 1 :=
                    Nat.le_trans (List.length_filter_le _ _) (by simp)
                  have hgen2 : ∀ ys : List (Fin (N + 1)),
                      (ys.flatMap fun i₂ =>
                        (List.finRange N).map fun j => phpHoleCollisionMono N i₁ i₂ j).length =
                      ys.length * N := by
                    intro ys; induction ys with
                    | nil => simp
                    | cons _ _ ihy =>
                        simp [ihy, Nat.add_mul, Nat.one_mul]; omega
                  have h2 := hgen2 ((List.finRange (N + 1)).filter fun i₂ => decide (i₁.val < i₂.val))
                  simp only [List.flatMap_cons, List.length_append, h2, List.length_cons]
                  have h3 : (rest.length + 1) * ((N + 1) * N) =
                      rest.length * ((N + 1) * N) + (N + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
                  have := Nat.mul_le_mul_right N hfilt
                  omega
            have h := hgen1 (List.finRange (N + 1))
            simp only [List.length_finRange] at h
            rw [Nat.mul_assoc]; exact h
          have heach : ∀ Y ∈ Sgoal.suc, Y.size ≤ 5 := by
            intro Y hY
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hY
            obtain ⟨i₁, _, hφ⟩ := List.mem_flatMap.mp hφ
            obtain ⟨i₂, _, hφ⟩ := List.mem_flatMap.mp hφ
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
            have hlt1 : (phpVar N i₁ j).val < L := (phpVar N i₁ j).isLt
            have hlt2 : (phpVar N i₂ j).val < L := (phpVar N i₂ j).isLt
            simp [phpHoleCollisionMono, monoFormToPosENDT, hlt1, hlt2, posConjForm, pdecForm,
              ENDTForm.size]
          have hsum_le : ∀ xs : List (ENDTForm L), (∀ Y ∈ xs, Y.size ≤ 5) →
              (xs.map ENDTForm.size).sum ≤ 5 * xs.length := by
            intro xs hxs; induction xs with
            | nil => simp
            | cons y ys ihy =>
                have h1 := hxs y List.mem_cons_self
                have h2 := ihy (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
                simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
          have h1 := hsum_le Sgoal.suc heach
          have h2 : 5 * ((N + 1) * (N + 1) * N) ≤ 10 * (L + 2) ^ 3 := by
            have ha : (N + 1) * (N + 1) ≤ (L + 2) ^ 2 := by nlinarith only [hNL]
            have hb := Nat.mul_le_mul ha (show N ≤ L + 2 by omega)
            have hc : (L + 2) ^ 2 * (L + 2) = (L + 2) ^ 3 := by ring
            omega
          omega
        dsimp only [BDKSeq.size]
        have hL23 : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h1L3 : 1 ≤ (L + 2) ^ 3 := Nat.one_le_pow 3 (L + 2) (by omega)
        omega
      have h4_bd : b4.size ≤ b3.size + 20 * (L + 2) ^ 3 + 2 := by
        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, ENDTForm.size] at h4z
        have : (Sgoal.ant.map ENDTForm.size).sum ≤ Sgoal.size ENDTForm.size := by
          dsimp only [BDKSeq.size]; omega
        omega
      have h5_bd : b5.size ≤ b4.size + 20 * (L + 2) ^ 3 := by omega
      have h1L : 1 ≤ (L + 2) ^ 8 := Nat.one_le_pow 8 (L + 2) (by omega)
      omega

/-- **Theorem 5.2 (Definition 5.1 Single-Disjunction RHS Form):** Folding the succedent of
`posELNDT_thm52_phpMonotoneSequent` via `posBuf_fold_orR` yields polynomial-size `eLNDT+` proofs
of `phpDef51Seq n` for all `n : Nat`. -/
theorem posELNDT_thm52_phpDef51 (n : Nat) :
    ∃ π : PosELNDTProof (phpDef51Seq n),
      π.size ≤ 660000 * (n + 2) ^ 16 + 200 * (n + 2) ^ 12 := by
  obtain ⟨π, hsz⟩ := posELNDT_thm52_phpMonotoneSequent n
  let b0 : PosELNDTBuf ((n + 1) * n) π.env := ⟨π.steps, π.valid⟩
  have hlast : ∃ idx, b0.seqAt idx = some (monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)) := by
    refine ⟨π.steps.length - 1, ?_⟩
    dsimp only [PosELNDTBuf.seqAt, b0]
    have hne := π.nonempty
    have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
    congr 1
    rw [← List.getLast_eq_getElem hne]
    exact π.last_eq
  obtain ⟨idx, hidx⟩ := hlast
  let S := monoSeqToPosENDT ((n + 1) * n) (phpMonotoneSequent n)
  have hSwf : (∀ X ∈ S.ant, isPosENDT X = true ∧ X.extVarsLt π.env.env.defs.length = true) ∧
      (∀ Y ∈ S.suc, isPosENDT Y = true ∧ Y.extVarsLt π.env.env.defs.length = true) := by
    constructor
    · intro X hX; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hX
      exact ⟨(monoFormToPosENDT_wf _ φ).1,
        (monoFormToPosENDT _ φ).extVarsLt_mono (Nat.zero_le _) (monoFormToPosENDT_wf _ φ).2⟩
    · intro Y hY; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hY
      exact ⟨(monoFormToPosENDT_wf _ φ).1,
        (monoFormToPosENDT _ φ).extVarsLt_mono (Nat.zero_le _) (monoFormToPosENDT_wf _ φ).2⟩
  obtain ⟨b1, idx', _, h1s, h1z⟩ := posBuf_fold_orR b0 S.ant S.suc hidx
    (fun X hX => (hSwf.1 X hX).1) (fun Y hY => (hSwf.2 Y hY).1)
    (fun X hX => (hSwf.1 X hX).2) (fun Y hY => (hSwf.2 Y hY).2)
  have h1s' : b1.seqAt idx' = some (phpDef51Seq n) := h1s
  have hwfDef : posSeqWF π.env (phpDef51Seq n) = true := by
    have hO := posOrList_wf π.env.env.defs.length S.suc hSwf.2
    dsimp only [phpDef51Seq]
    exact posSeqWF_mk (fun X hX => (hSwf.1 X hX).1)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hO.1)
      (fun X hX => (hSwf.1 X hX).2)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hO.2)
  refine ⟨b1.toProof h1s' hwfDef, ?_⟩
  rw [b1.toProof_size h1s' hwfDef]
  have hb0_eq : π.env.size + b0.size = π.size := rfl
  -- Bound `S.suc.length` and `S.size` crudely by `(n + 2) ^ 6` so overhead `≤ 200 * (n + 2) ^ 12`.
  have hSucLen : S.suc.length ≤ (n + 2) ^ 3 := by
    dsimp only [S, monoSeqToPosENDT, phpMonotoneSequent]; rw [List.length_map]
    have hgen1 : ∀ xs : List (Fin (n + 1)),
        (xs.flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j => phpHoleCollisionMono n i₁ i₂ j).length ≤
        xs.length * ((n + 1) * n) := by
      intro xs; induction xs with
      | nil => simp
      | cons i₁ rest ih =>
          have hfilt : ((List.finRange (n + 1)).filter fun i₂ =>
              decide (i₁.val < i₂.val)).length ≤ n + 1 :=
            Nat.le_trans (List.length_filter_le _ _) (by simp)
          have hgen2 : ∀ ys : List (Fin (n + 1)),
              (ys.flatMap fun i₂ =>
                (List.finRange n).map fun j => phpHoleCollisionMono n i₁ i₂ j).length =
              ys.length * n := by
            intro ys; induction ys with
            | nil => simp
            | cons _ _ ihy => simp [ihy, Nat.add_mul, Nat.one_mul]; omega
          have h2 := hgen2 ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val))
          simp only [List.flatMap_cons, List.length_append, h2, List.length_cons]
          have h3 : (rest.length + 1) * ((n + 1) * n) =
              rest.length * ((n + 1) * n) + (n + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          have := Nat.mul_le_mul_right n hfilt; omega
    have h := hgen1 (List.finRange (n + 1)); simp only [List.length_finRange] at h
    have h1 : (n + 1) * ((n + 1) * n) ≤ (n + 2) ^ 3 := by
      have ha : (n + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
      have hb := Nat.mul_le_mul (show n + 1 ≤ n + 2 by omega) ha
      have hc : (n + 2) * (n + 2) ^ 2 = (n + 2) ^ 3 := by ring
      omega
    omega
  have hSucSz : (S.suc.map ENDTForm.size).sum ≤ 5 * (n + 2) ^ 3 := by
    have heach : ∀ Y ∈ S.suc, Y.size ≤ 5 := by
      intro Y hY; obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hY
      obtain ⟨i₁, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨i₂, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
      simp [phpHoleCollisionMono, monoFormToPosENDT, (phpVar n i₁ j).isLt,
        (phpVar n i₂ j).isLt, posConjForm, pdecForm, ENDTForm.size]
    have hsum_le : ∀ xs : List (ENDTForm ((n + 1) * n)), (∀ Y ∈ xs, Y.size ≤ 5) →
        (xs.map ENDTForm.size).sum ≤ 5 * xs.length := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons y ys ihy =>
          have h1 := hxs y List.mem_cons_self
          have h2 := ihy (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have := hsum_le S.suc heach; omega
  have hAntSz : (S.ant.map ENDTForm.size).sum ≤ 3 * (n + 2) ^ 2 := by
    have heach : ∀ X ∈ S.ant, X.size ≤ 2 * n + 1 := by
      intro X hX; obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hX
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      dsimp only [phpRowMono]; rw [monoFormToPosENDT_bigOr]
      have h1 := size_posOrList_le (((List.finRange n).map fun j =>
        MonoForm.var (phpVar n i j).val).map (monoFormToPosENDT ((n + 1) * n)))
      have hlen : (((List.finRange n).map fun j =>
        MonoForm.var (phpVar n i j).val).map (monoFormToPosENDT ((n + 1) * n))).length = n := by
        simp
      have hsum : ((((List.finRange n).map fun j =>
          MonoForm.var (phpVar n i j).val).map (monoFormToPosENDT ((n + 1) * n))).map
          ENDTForm.size).sum = n := by
        have hgen : ∀ js : List (Fin n),
            (((js.map fun j => MonoForm.var (phpVar n i j).val).map
              (monoFormToPosENDT ((n + 1) * n))).map ENDTForm.size).sum = js.length := by
          intro js; induction js with
          | nil => rfl
          | cons j rest ihj =>
              simp only [List.map_cons, List.sum_cons, monoFormToPosENDT, (phpVar n i j).isLt,
                ↓reduceDIte, ENDTForm.size, ihj, List.length_cons]; omega
        simpa [List.length_finRange] using hgen (List.finRange n)
      omega
    have hsum_le : ∀ xs : List (ENDTForm ((n + 1) * n)), (∀ X ∈ xs, X.size ≤ 2 * n + 1) →
        (xs.map ENDTForm.size).sum ≤ xs.length * (2 * n + 1) := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons x ys ihy =>
          have h1 := hxs x List.mem_cons_self
          have h2 := ihy (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    have h1 := hsum_le S.ant heach
    have hlen : S.ant.length = n + 1 := by simp [S, monoSeqToPosENDT, phpMonotoneSequent]
    rw [hlen] at h1; nlinarith
  have h23 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h13 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
  have h312 : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have hdefSz : (phpDef51Seq n).size ENDTForm.size ≤ 20 * (n + 2) ^ 12 := by
    have hOsz := size_posOrList_le S.suc
    dsimp only [phpDef51Seq, BDKSeq.size]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change (S.ant.map ENDTForm.size).sum + (posOrList S.suc).size + 1 ≤ 20 * (n + 2) ^ 12
    omega
  have hmul : (S.suc.length + 1) *
      ((S.ant.map ENDTForm.size).sum + (S.suc.map ENDTForm.size).sum + S.suc.length + 4) ≤
      150 * (n + 2) ^ 12 := by
    have ha : S.suc.length + 1 ≤ 2 * (n + 2) ^ 3 := by omega
    have hb : (S.ant.map ENDTForm.size).sum + (S.suc.map ENDTForm.size).sum + S.suc.length + 4 ≤
        13 * (n + 2) ^ 3 := by omega
    have hc := Nat.mul_le_mul ha hb
    have hd : 2 * (n + 2) ^ 3 * (13 * (n + 2) ^ 3) = 26 * (n + 2) ^ 6 := by ring
    have he : (n + 2) ^ 6 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

end PNP.PositiveThresholdCountingAndPHP
