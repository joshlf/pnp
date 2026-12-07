/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantMarionTieredPSpaceBridge
import PNP.LeivantMarionTieredPSpaceTier1
import PNP.LeivantMarionTieredPSpaceDFS

/-!
# Leivant–Marion Tiered Substitution Calculus & `PSPACE` Soundness
(`PNP.LeivantMarionTieredPSpaceSound`)

This module formalizes the syntax, 1-Lipschitz polynomial output-length invariant, and DFS
polynomial-space compiler soundness for Daniel Leivant & Jean-Yves Marion's (*Information and
Computation* 139(1):83–97, 1997, *"Ramified recurrence and computational complexity II:
Substitution and poly-space"*) tiered word recurrence with simultaneous parameter substitution:

1. **Tiered Substitution Programs (`TieredSubstProg`, Section 4a):**
   Defines stratified binary-word recurrence with simultaneous tier-0 parameter substitution
   (`substRec`) driven by tier-1 `TieredWordProg` terms, proving exact 1-Lipschitz polynomial
   output-length bounds (`tieredSubstRec_poly_output_len`).
2. **DFS Register-Machine Compiler & `PSPACE` Soundness (Section 4b):**
   Compiles `TieredWordProg` and `TieredSubstProg` into 12-register `RProg 12` programs executing
   a depth-first binary task stack in polynomial peak register length and `2^{poly}` steps,
   yielding `tieredSubstRec_in_bm_pspace`.

Prior art context: building alongside `Heraud & Nowak` (*ITP* 2011, Coq `BC ↔ Cobham`),
`Férée, Hainry, Hoyrup, & Péchoux` (*CPP* 2018, Coq polynomial quasi-interpretations), and
`Glover & Hoffmann` (*LICS* 2026, Istari `LFPL`), this module provides the `PSPACE` soundness
direction (`InTieredSubstPSpace L → InBM_PSPACE L`) paired with Savitch completeness in
`PNP.LeivantMarionTieredPSpace`.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpace

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.BinaryMachine hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.LeivantMarionTieredPSpaceTier1
open PNP.LeivantMarionTieredPSpaceDFS

/-! ## Section 4a: Stratified Word Recurrence with Simultaneous Parameter Substitution -/

section TieredSubstSyntax

mutual
/-- Machine-free Leivant–Marion tiered word recurrence calculus with simultaneous tier-0
parameter substitution (`m` fixed tier-1 inputs, `n` mutable tier-0 parameters). -/
inductive TieredSubstProg (m : Nat) : Nat → Type where
  -- Empty binary word `[]`.
  | nil (n : Nat) : TieredSubstProg m n
  -- Projection of tier-0 parameter `j : Fin n`.
  | param {n : Nat} (j : Fin n) : TieredSubstProg m n
  -- Pure tier-1 subprogram reading only the fixed tier-1 inputs `t1 : Fin m → Word`.
  | tier1 {n : Nat} (e : TieredWordProg (List.replicate m 1) 0) : TieredSubstProg m n
  -- Prepend `false` bit.
  | cons0 {n : Nat} (e : TieredSubstProg m n) : TieredSubstProg m n
  -- Prepend `true` bit.
  | cons1 {n : Nat} (e : TieredSubstProg m n) : TieredSubstProg m n
  -- Drop the leading bit (`tail`).
  | tail {n : Nat} (e : TieredSubstProg m n) : TieredSubstProg m n
  -- Case split on the leading bit of `scrut`.
  | cases {n : Nat} (scrut bNil b0 b1 : TieredSubstProg m n) : TieredSubstProg m n
  -- Simultaneous substitution / composition over a length-indexed tuple of `k` tier-0 arguments.
  | comp {n k : Nat} (h : TieredSubstProg m k) (args : SubstArgVec m n k) : TieredSubstProg m n
  -- Binary recurrence with simultaneous tier-0 parameter substitution driven by tier-1 `drv`.
  | substRec {n : Nat} (drv : TieredWordProg (List.replicate m 1) 0)
      (base : TieredSubstProg m n)
      (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
      (step0 step1 : TieredSubstProg m (n + 2)) : TieredSubstProg m n

  /-- Length-indexed vector of tier-0 argument expressions feeding `comp` and `substRec`. -/
  inductive SubstArgVec (m : Nat) : Nat → Nat → Type where
    -- Empty argument tuple.
    | vnil (n : Nat) : SubstArgVec m n 0
    -- Prepend an argument expression to an argument tuple.
    | vcons {n k : Nat} (hd : TieredSubstProg m n) (tl : SubstArgVec m n k) :
        SubstArgVec m n (k + 1)
end

mutual
/-- Pure operational evaluator for `TieredSubstProg m n`. -/
def evalSubst {m : Nat} (t1 : Fin m → Word) :
    ∀ {n : Nat}, TieredSubstProg m n → (Fin n → Word) → Word
  | _, .nil _, _ => []
  | _, .param j, t0 => t0 j
  | _, .tier1 e, _ => evalTiered e (toTier1Env t1)
  | _, .cons0 e, t0 => false :: evalSubst t1 e t0
  | _, .cons1 e, t0 => true :: evalSubst t1 e t0
  | _, .tail e, t0 => (evalSubst t1 e t0).tail
  | _, .cases scrut bNil b0 b1, t0 =>
      match evalSubst t1 scrut t0 with
      | [] => evalSubst t1 bNil t0
      | false :: _ => evalSubst t1 b0 t0
      | true :: _ => evalSubst t1 b1 t0
  | _, .comp h args, t0 =>
      evalSubst t1 h (evalSubstVec t1 args t0)
  | _, .substRec drv base sub0f sub0t sub1f sub1t step0 step1, t0 =>
      evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1
        (evalTiered drv (toTier1Env t1)) t0
termination_by _ e _ => (2 * sizeOf e + 1, 0)

/-- Evaluate a `SubstArgVec m n k` tuple into a `Fin k → Word` parameter vector. -/
def evalSubstVec {m : Nat} (t1 : Fin m → Word) {n : Nat} :
    ∀ {k : Nat}, SubstArgVec m n k → (Fin n → Word) → (Fin k → Word)
  | _, .vnil _, _ => Fin.elim0
  | _, .vcons hd tl, t0 => Fin.cons (evalSubst t1 hd t0) (evalSubstVec t1 tl t0)
termination_by _ v _ => (2 * sizeOf v + 1, 0)

/-- Structural binary recurrence evaluator on concrete driver word `w` with simultaneous
parameter substitution. -/
def evalSubstRec {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
    (step0 step1 : TieredSubstProg m (n + 2)) :
    Word → (Fin n → Word) → Word
  | [], t0 => evalSubst t1 base t0
  | false :: ws, t0 =>
      let r0 := evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
        (evalSubstVec t1 sub0f t0)
      let r1 := evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
        (evalSubstVec t1 sub1f t0)
      evalSubst t1 step0 (cons2Env r0 r1 t0)
  | true :: ws, t0 =>
      let r0 := evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
        (evalSubstVec t1 sub0t t0)
      let r1 := evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
        (evalSubstVec t1 sub1t t0)
      evalSubst t1 step1 (cons2Env r0 r1 t0)
termination_by w _ =>
  (2 * sizeOf (TieredSubstProg.substRec drv base sub0f sub0t sub1f sub1t step0 step1), w.length)
end

/-- Boolean decision convention for word-valued `TieredSubstProg 1 0` deciders. -/
def boolOfWord (w : Word) : Bool := w.head?.getD false

/-- A language `L : Word → Bool` is decided in Leivant–Marion tiered parameter-substitution
recurrence (`InTieredSubstPSpace L`) iff some closed program `e : TieredSubstProg 1 0` outputs `L x`
on its leading bit for every input word `x`. -/
def InTieredSubstPSpace (L : Word → Bool) : Prop :=
  ∃ e : TieredSubstProg 1 0, ∀ x : Word, boolOfWord (evalSubst (fun _ => x) e Fin.elim0) = L x

mutual
private theorem evalSubst_bound_core {m : Nat} :
    ∀ {n : Nat} (e : TieredSubstProg m n),
      ∃ C D : Nat, 1 ≤ C ∧ ∀ (t1 : Fin m → Word) (t0 : Fin n → Word),
        (evalSubst t1 e t0).length ≤ C * (sumWordVec t1 + 1) ^ D + maxWordVec t0
  | n, .nil _ => ⟨1, 0, le_rfl, fun _ _ => by simp [evalSubst]⟩
  | n, .param j => ⟨1, 0, le_rfl, fun _ t0 => by
      simp only [evalSubst]
      exact le_trans (le_maxWordVec t0 j) (Nat.le_add_left _ _)⟩
  | n, .tier1 e => by
      obtain ⟨c, d, hc, he⟩ := tieredWordProg_poly_bound e
      refine ⟨c, d, hc, fun t1 t0 => ?_⟩
      simp only [evalSubst]
      have h1 := (he (toTier1Env t1)).1
      rw [sumTierAll_toTier1Env] at h1
      exact le_trans h1 (Nat.le_add_right _ _)
  | n, .cons0 e => by
      obtain ⟨c, d, hc, he⟩ := evalSubst_bound_core e
      refine ⟨c + 1, d, by omega, fun t1 t0 => ?_⟩
      simp only [evalSubst, List.length_cons]
      have h1 := he t1 t0
      have hpow : 1 ≤ (sumWordVec t1 + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      have hmul : (c + 1) * (sumWordVec t1 + 1) ^ d =
          c * (sumWordVec t1 + 1) ^ d + (sumWordVec t1 + 1) ^ d := by ring
      omega
  | n, .cons1 e => by
      obtain ⟨c, d, hc, he⟩ := evalSubst_bound_core e
      refine ⟨c + 1, d, by omega, fun t1 t0 => ?_⟩
      simp only [evalSubst, List.length_cons]
      have h1 := he t1 t0
      have hpow : 1 ≤ (sumWordVec t1 + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      have hmul : (c + 1) * (sumWordVec t1 + 1) ^ d =
          c * (sumWordVec t1 + 1) ^ d + (sumWordVec t1 + 1) ^ d := by ring
      omega
  | n, .tail e => by
      obtain ⟨c, d, hc, he⟩ := evalSubst_bound_core e
      refine ⟨c, d, hc, fun t1 t0 => ?_⟩
      simp only [evalSubst]
      have h1 := he t1 t0
      have htl : (evalSubst t1 e t0).tail.length ≤ (evalSubst t1 e t0).length := by
        cases evalSubst t1 e t0 <;> simp
      exact le_trans htl h1
  | n, .cases scrut bNil b0 b1 => by
      obtain ⟨cN, dN, hcN, hN⟩ := evalSubst_bound_core bNil
      obtain ⟨c0, d0, hc0, h0⟩ := evalSubst_bound_core b0
      obtain ⟨c1, d1, hc1, h1⟩ := evalSubst_bound_core b1
      let C := cN + c0 + c1
      let D := max dN (max d0 d1)
      refine ⟨C, D, by omega, fun t1 t0 => ?_⟩
      have mN : cN * (sumWordVec t1 + 1) ^ dN ≤ C * (sumWordVec t1 + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (Nat.le_max_left _ _)) (Nat.mul_le_mul_right _ (by omega))
      have m0 : c0 * (sumWordVec t1 + 1) ^ d0 ≤ C * (sumWordVec t1 + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
          (Nat.mul_le_mul_right _ (by omega))
      have m1 : c1 * (sumWordVec t1 + 1) ^ d1 ≤ C * (sumWordVec t1 + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          (Nat.mul_le_mul_right _ (by omega))
      simp only [evalSubst]
      cases evalSubst t1 scrut t0 with
      | nil => exact le_trans (hN t1 t0) (Nat.add_le_add_right mN _)
      | cons b _ =>
          cases b
          · exact le_trans (h0 t1 t0) (Nat.add_le_add_right m0 _)
          · exact le_trans (h1 t1 t0) (Nat.add_le_add_right m1 _)
  | n, .comp h args => by
      obtain ⟨ch, dh, hch, hh⟩ := evalSubst_bound_core h
      obtain ⟨ca, da, hca, ha⟩ := evalSubstVec_bound_core args
      refine ⟨ch + ca, max dh da, by omega, fun t1 t0 => ?_⟩
      simp only [evalSubst]
      have hmax := ha t1 t0
      have hres := hh t1 (evalSubstVec t1 args t0)
      have mh := pspace_poly_mono_deg (c := ch) (x := sumWordVec t1) (Nat.le_max_left dh da)
      have ma := pspace_poly_mono_deg (c := ca) (x := sumWordVec t1) (Nat.le_max_right dh da)
      have hadd : (ch + ca) * (sumWordVec t1 + 1) ^ max dh da =
          ch * (sumWordVec t1 + 1) ^ max dh da + ca * (sumWordVec t1 + 1) ^ max dh da := by ring
      omega
  | n, .substRec drv base sub0f sub0t sub1f sub1t step0 step1 => by
      obtain ⟨cd, dd, hcd, hd⟩ := tieredWordProg_poly_bound drv
      obtain ⟨cb, db, hcb, hb⟩ := evalSubst_bound_core base
      obtain ⟨c0f, d0f, _, h0f⟩ := evalSubstVec_bound_core sub0f
      obtain ⟨c0t, d0t, _, h0t⟩ := evalSubstVec_bound_core sub0t
      obtain ⟨c1f, d1f, _, h1f⟩ := evalSubstVec_bound_core sub1f
      obtain ⟨c1t, d1t, _, h1t⟩ := evalSubstVec_bound_core sub1t
      obtain ⟨cs0, ds0, _, hs0⟩ := evalSubst_bound_core step0
      obtain ⟨cs1, ds1, _, hs1⟩ := evalSubst_bound_core step1
      let cS := c0f + c0t + c1f + c1t
      let dS := max d0f (max d0t (max d1f d1t))
      let cSt := cs0 + cs1
      let dSt := max ds0 ds1
      let C := cd * (cS + cSt) + cb
      let D := dd + max dS (max dSt db)
      refine ⟨C, D, by
        have : 1 ≤ cd * (cS + cSt) + cb := by nlinarith
        exact this, fun t1 t0 => ?_⟩
      let M₁ := sumWordVec t1
      let dBody := max dS (max dSt db)
      let Psub := cS * (M₁ + 1) ^ dBody
      let Pstep := cSt * (M₁ + 1) ^ dBody
      let Pbase := cb * (M₁ + 1) ^ dBody
      have sub0f_le : ∀ t0', maxWordVec (evalSubstVec t1 sub0f t0') ≤ Psub + maxWordVec t0' := by
        intro t0'
        have h := h0f t1 t0'
        have m1 : c0f * (M₁ + 1) ^ d0f ≤ Psub :=
          le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
            (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have sub0t_le : ∀ t0', maxWordVec (evalSubstVec t1 sub0t t0') ≤ Psub + maxWordVec t0' := by
        intro t0'
        have h := h0t t1 t0'
        have m1 : c0t * (M₁ + 1) ^ d0t ≤ Psub :=
          le_trans (pspace_poly_mono_deg (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (Nat.le_max_left _ _))) (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have sub1f_le : ∀ t0', maxWordVec (evalSubstVec t1 sub1f t0') ≤ Psub + maxWordVec t0' := by
        intro t0'
        have h := h1f t1 t0'
        have m1 : c1f * (M₁ + 1) ^ d1f ≤ Psub :=
          le_trans (pspace_poly_mono_deg (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
            (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have sub1t_le : ∀ t0', maxWordVec (evalSubstVec t1 sub1t t0') ≤ Psub + maxWordVec t0' := by
        intro t0'
        have h := h1t t1 t0'
        have m1 : c1t * (M₁ + 1) ^ d1t ≤ Psub :=
          le_trans (pspace_poly_mono_deg (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
            (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have step0_le : ∀ r0 r1 t0',
          (evalSubst t1 step0 (cons2Env r0 r1 t0')).length ≤
            Pstep + max r0.length (max r1.length (maxWordVec t0')) := by
        intro r0 r1 t0'
        have h := hs0 t1 (cons2Env r0 r1 t0')
        rw [maxWordVec_cons2] at h
        have m1 : cs0 * (M₁ + 1) ^ ds0 ≤ Pstep :=
          le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _)
            (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
            (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have step1_le : ∀ r0 r1 t0',
          (evalSubst t1 step1 (cons2Env r0 r1 t0')).length ≤
            Pstep + max r0.length (max r1.length (maxWordVec t0')) := by
        intro r0 r1 t0'
        have h := hs1 t1 (cons2Env r0 r1 t0')
        rw [maxWordVec_cons2] at h
        have m1 : cs1 * (M₁ + 1) ^ ds1 ≤ Pstep :=
          le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
            (Nat.mul_le_mul_right _ (by omega))
        exact le_trans h (Nat.add_le_add_right m1 _)
      have hrec : ∀ (w : Word) (t0' : Fin n → Word),
          (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 w t0').length ≤
            w.length * (Psub + Pstep) + Pbase + maxWordVec t0' := by
        intro w
        induction w with
        | nil =>
            intro t0'
            simp only [evalSubstRec, List.length_nil, Nat.zero_mul, Nat.zero_add]
            have h := hb t1 t0'
            have m1 : cb * (M₁ + 1) ^ db ≤ Pbase :=
              pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            exact le_trans h (Nat.add_le_add_right m1 _)
        | cons b ws ih =>
            intro t0'
            cases b
            · simp only [evalSubstRec, List.length_cons]
              have hL := ih (evalSubstVec t1 sub0f t0')
              have hR := ih (evalSubstVec t1 sub1f t0')
              have hsL := sub0f_le t0'
              have hsR := sub1f_le t0'
              have hst := step0_le
                (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
                  (evalSubstVec t1 sub0f t0'))
                (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
                  (evalSubstVec t1 sub1f t0'))
                t0'
              have hmul : (ws.length + 1) * (Psub + Pstep) =
                  ws.length * (Psub + Pstep) + Psub + Pstep := by ring
              omega
            · simp only [evalSubstRec, List.length_cons]
              have hL := ih (evalSubstVec t1 sub0t t0')
              have hR := ih (evalSubstVec t1 sub1t t0')
              have hsL := sub0t_le t0'
              have hsR := sub1t_le t0'
              have hst := step1_le
                (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
                  (evalSubstVec t1 sub0t t0'))
                (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
                  (evalSubstVec t1 sub1t t0'))
                t0'
              have hmul : (ws.length + 1) * (Psub + Pstep) =
                  ws.length * (Psub + Pstep) + Psub + Pstep := by ring
              omega
      simp only [evalSubst]
      have hdr := (hd (toTier1Env t1)).1
      rw [sumTierAll_toTier1Env] at hdr
      have hf := hrec (evalTiered drv (toTier1Env t1)) t0
      have hmul : (cd * (M₁ + 1) ^ dd) * (Psub + Pstep) =
          (cd * (cS + cSt)) * (M₁ + 1) ^ D := by
        dsimp only [Psub, Pstep, D]; rw [Nat.pow_add]; ring
      have hbase_le : Pbase ≤ cb * (M₁ + 1) ^ D :=
        pspace_poly_mono_deg (Nat.le_add_left dBody dd)
      have hmul_c : C * (sumWordVec t1 + 1) ^ D =
          cd * (cS + cSt) * (M₁ + 1) ^ D + cb * (M₁ + 1) ^ D := by
        dsimp only [C, M₁]; ring
      have hmul_w : (evalTiered drv (toTier1Env t1)).length * (Psub + Pstep) ≤
          (cd * (M₁ + 1) ^ dd) * (Psub + Pstep) := Nat.mul_le_mul_right _ hdr
      omega

private theorem evalSubstVec_bound_core {m n : Nat} :
    ∀ {k : Nat} (v : SubstArgVec m n k),
      ∃ C D : Nat, 1 ≤ C ∧ ∀ (t1 : Fin m → Word) (t0 : Fin n → Word),
        maxWordVec (evalSubstVec t1 v t0) ≤ C * (sumWordVec t1 + 1) ^ D + maxWordVec t0
  | _, .vnil _ => ⟨1, 0, le_rfl, fun _ _ => by simp [evalSubstVec, maxWordVec_elim0]⟩
  | _, .vcons hd tl => by
      obtain ⟨ch, dh, hch, hh⟩ := evalSubst_bound_core hd
      obtain ⟨ct, dt, hct, ht⟩ := evalSubstVec_bound_core tl
      refine ⟨ch + ct, max dh dt, by omega, fun t1 t0 => ?_⟩
      simp only [evalSubstVec]
      rw [maxWordVec_cons]
      have h1 := hh t1 t0
      have h2 := ht t1 t0
      have mh := pspace_poly_mono_deg (c := ch) (x := sumWordVec t1) (Nat.le_max_left dh dt)
      have mt := pspace_poly_mono_deg (c := ct) (x := sumWordVec t1) (Nat.le_max_right dh dt)
      have hadd : (ch + ct) * (sumWordVec t1 + 1) ^ max dh dt =
          ch * (sumWordVec t1 + 1) ^ max dh dt + ct * (sumWordVec t1 + 1) ^ max dh dt := by ring
      omega
end

/-- **1-Lipschitz Polynomial Output Length Bound (`tieredSubstRec_poly_output_len`):**
Every Leivant–Marion tiered substitution program `e : TieredSubstProg m n` computes words of
length bounded polynomially in the fixed tier-1 inputs `t1` plus an additive `1`-Lipschitz term
`maxWordVec t0` in the mutable tier-0 parameters `t0`. -/
theorem tieredSubstRec_poly_output_len {m n : Nat} (e : TieredSubstProg m n) :
    ∃ C D : Nat, 1 ≤ C ∧ ∀ (t1 : Fin m → Word) (t0 : Fin n → Word),
      (evalSubst t1 e t0).length ≤ C * (sumWordVec t1 + 1) ^ D + maxWordVec t0 :=
  evalSubst_bound_core e

end TieredSubstSyntax

private theorem evalRecGen_eq_evalSubstRec {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
    (step0 step1 : TieredSubstProg m (n + 2)) :
    ∀ (w : Word) (t0 : Fin n → Word),
      evalRecGen t1 (fun x u => evalSubst x base u)
        (fun x u => evalSubstVec x sub0f u) (fun x u => evalSubstVec x sub1f u)
        (fun x u => evalSubstVec x sub0t u) (fun x u => evalSubstVec x sub1t u)
        (fun x u => evalSubst x step0 u) (fun x u => evalSubst x step1 u) w t0 =
      evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 w t0 := by
  intro w
  induction w with
  | nil => intro t0; rw [evalSubstRec]; rfl
  | cons b ws ih =>
      intro t0
      cases b with
      | false => rw [evalSubstRec]; dsimp only [evalRecGen]; simp only [ih]
      | true => rw [evalSubstRec]; dsimp only [evalRecGen]; simp only [ih]

/-! ## Section 4b: Register-Machine Compiler & `PSPACE` Soundness -/

section CompilerSoundness

open PNP.LeivantMarionTieredPSpaceTier1
open PNP.LeivantMarionTieredPSpaceDFS

private abbrev compileSubstArgsAux (pArgs : RProg 12) (k : Nat) : RProg 12 :=
  .seq pArgs (.seq (popPushN sr10 sr7 sr1 k) (.clear sr1))

mutual
/-- Compiles a `TieredSubstProg m n` into a 12-register `RProg 12` operating in `2^{poly}` time
and polynomial peak register space. -/
def compileSubst {m : Nat} : ∀ {n : Nat}, TieredSubstProg m n → RProg 12
  | _, .nil _ => .nop
  | _, .param j => fetchFrameR sr7 j.val
  | _, .tier1 e => runTier1FromSr6 m e
  | _, .cons0 e => .seq (compileSubst e) (.pushBit sr0 false)
  | _, .cons1 e => .seq (compileSubst e) (.pushBit sr0 true)
  | _, .tail e => .seq (compileSubst e) (.popBit sr0 .nop .nop .nop)
  | _, .cases scrut bNil b0 b1 =>
      .seq (compileSubst scrut)
        (.popBit sr0 (compileSubst bNil)
          (.seq (.clear sr0) (compileSubst b0))
          (.seq (.clear sr0) (compileSubst b1)))
  | _, .comp (k := k) h args =>
      .seq (compileSubstArgsAux (evalArgsToSr10 args) k) (.seq (compileSubst h) (popDiscardSr7 k))
  | n, .substRec drv base sub0f sub0t sub1f sub1t step0 step1 =>
      substDfsProg n (runTier1FromSr6 m drv) (compileSubst base)
        (compileSubstArgsAux (evalArgsToSr10 sub0f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub0t) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1t) n)
        (compileSubst step0) (compileSubst step1)
termination_by _ e => (sizeOf e, 0)

/-- Pushes the `k` evaluated argument frames of `v : SubstArgVec m n k` onto `sr10`. -/
private def evalArgsToSr10 {m n : Nat} : ∀ {k : Nat}, SubstArgVec m n k → RProg 12
  | _, .vnil _ => .nop
  | _, .vcons hd tl => .seq (compileSubst hd) (.seq pushSr0ToSr10 (evalArgsToSr10 tl))
termination_by _ v => (sizeOf v, 0)
end

/-- Evaluates a `SubstArgVec m n k` tuple and pushes the resulting `k`-frame vector onto `sr7`. -/
def compileSubstArgs {m n k : Nat} (v : SubstArgVec m n k) : RProg 12 :=
  compileSubstArgsAux (evalArgsToSr10 v) k

private def EvalArgsSr10Spec {m n k : Nat} (P : RProg 12)
    (fv : (Fin m → Word) → (Fin n → Word) → Fin k → Word) : Prop :=
  ∃ M cT cS dT dS : Nat, 1 ≤ M ∧ 1 ≤ cT ∧ 1 ≤ cS ∧
    ∀ (t1 : Fin m → Word) (t0 : Fin n → Word) (s : RState 12) (rem6 rem7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ rem6 → s sr7 = encWordVec t0 ++ rem7 →
      RRun P s (supd s sr10 (encWordList (List.ofFn (fv t1 t0)).reverse ++ s sr10))
        (2 ^ (cT * (sumWordVec t1 + 1) ^ dT))
        (M * rtotalLen s + cS * (sumWordVec t1 + 1) ^ dS * (maxWordVec t0 + 1))

private theorem encWordList_append (xs ys : List Word) :
    encWordList (xs ++ ys) = encWordList xs ++ encWordList ys := by
  induction xs with
  | nil => simp [encWordList]
  | cons w tl ih => simp [encWordList, encWordList_cons, ih, List.append_assoc]

private theorem evalSubst_polyOut {m n : Nat} (e : TieredSubstProg m n) :
    PolyOutSpec (fun t1 t0 => evalSubst t1 e t0) :=
  evalSubst_bound_core e

private theorem evalSubstVec_polyOut {m n k : Nat} (v : SubstArgVec m n k) :
    PolyVecOutSpec (fun t1 t0 => evalSubstVec t1 v t0) :=
  evalSubstVec_bound_core v

private theorem polyRRun_nil {m n : Nat} :
    PolyRRunSpec (m := m) (n := n) .nop (fun _ _ => []) := by
  refine ⟨1, 1, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun t1 t0 s _ _ hsub _ _ => ?_⟩
  have heq : outState12 s [] = s := by
    dsimp only [outState12]; exact supd_eq_self12 s hsub.1.1
  rw [heq]
  have hp : 1 ≤ 2 ^ (1 * (sumWordVec t1 + 1) ^ 0) := by simp
  refine (RRun.nop s).mono (Nat.zero_le _) ?_
  have hr : rtotalLen s ≤ 1 * rtotalLen s + 1 * (sumWordVec t1 + 1) ^ 0 * (maxWordVec t0 + 1) := by
    simp
  exact hr

private theorem polyRRun_param {m n : Nat} (j : Fin n) :
    PolyRRunSpec (m := m) (n := n) (fetchFrameR sr7 j.val) (fun _ t0 => t0 j) := by
  refine ⟨1, 4 * n + 5, 11, 0, 0, le_rfl, by omega, by decide,
    fun t1 t0 s _ rem7 hsub _ hs7 => ?_⟩
  let xs := List.ofFn t0
  have hlen : xs.length = n := List.length_ofFn
  have hj : j.val < xs.length := by rw [hlen]; exact j.isLt
  have hf := fetchFrameR_run (by decide : sr7 ≠ sr0) (by decide : sr7 ≠ sr1)
    (by decide : sr7 ≠ sr2) xs rem7 j.val hj s hs7 hsub.1.1 hsub.1.2.1 hsub.1.2.2.1
  have hget : xs[j.val] = t0 j := List.getElem_ofFn hj
  rw [hget] at hf
  have hmax : maxWordList xs = maxWordVec t0 := maxWordList_ofFn t0
  rw [hmax] at hf
  have htim : 4 * j.val + 5 ≤ 2 ^ ((4 * n + 5) * (sumWordVec t1 + 1) ^ 0) := by
    have hle : 4 * j.val + 5 ≤ 4 * n + 5 := by have := j.isLt; omega
    have hpow := self_le_two_pow (4 * n + 5)
    simpa using le_trans hle hpow
  refine hf.mono htim ?_
  simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  clear * -; omega

private theorem polyRRun_tier1 {m n : Nat} (e : TieredWordProg (List.replicate m 1) 0) :
    PolyRRunSpec (m := m) (n := n) (runTier1FromSr6 m e) (fun t1 _ => evalTiered e (toTier1Env t1)) := by
  obtain ⟨M, C, D, hM, hC, hrun⟩ := runTier1FromSr6_run e
  refine ⟨M, C + D + 1, C, 1, D, hM, by omega, hC, fun t1 t0 s rem6 _ hsub hs6 _ => ?_⟩
  have h1 := hrun t1 s rem6 hsub hs6
  have htim : C * (sumWordVec t1 + 1) ^ D ≤ 2 ^ ((C + D + 1) * (sumWordVec t1 + 1) ^ 1) := by
    simpa [Nat.pow_one] using poly_le_exp2 C D (sumWordVec t1)
  have hsp : M * rtotalLen s + C * (sumWordVec t1 + 1) ^ D ≤
      M * rtotalLen s + C * (sumWordVec t1 + 1) ^ D * (maxWordVec t0 + 1) := by
    have := Nat.mul_le_mul_left (C * (sumWordVec t1 + 1) ^ D) (Nat.succ_pos (maxWordVec t0))
    simpa [Nat.mul_one] using Nat.add_le_add_left this (M * rtotalLen s)
  exact h1.mono htim hsp

private theorem polyRRun_cons {m n : Nat} (b : Bool) {P : RProg 12}
    {f : (Fin m → Word) → (Fin n → Word) → Word}
    (hOut : PolyOutSpec f) (hP : PolyRRunSpec P f) :
    PolyRRunSpec (.seq P (.pushBit sr0 b)) (fun t1 t0 => b :: f t1 t0) := by
  obtain ⟨cf, df, _, hf⟩ := hOut
  obtain ⟨M, cT, cS, dT, dS, hM, hcT, hcS, hr⟩ := hP
  refine ⟨M, cT + 2, cS + cf + 1, dT, max dS df, hM, by omega, by omega,
    fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  change RRun (.seq P (.pushBit sr0 b)) s (outState12 s (b :: f t1 t0))
    (2 ^ ((cT + 2) * X ^ dT)) (M * rtotalLen s + (cS + cf + 1) * X ^ max dS df * (maxWordVec t0 + 1))
  have hX : 1 ≤ X := Nat.succ_pos _
  have hP1 := hr t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun P s (outState12 s (f t1 t0)) (2 ^ (cT * X ^ dT))
    (M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1)) at hP1
  let s1 := outState12 s (f t1 t0)
  have hb := RRun.pushBit sr0 b s1
  have hs1_0 : s1 sr0 = f t1 t0 := supd_self12 _ _ _
  have hs1_out : supd s1 sr0 (b :: s1 sr0) = outState12 s (b :: f t1 t0) := by
    rw [hs1_0]; dsimp only [s1, outState12]; rw [supd_idem12]
  rw [hs1_out] at hb
  have hlen1 : rtotalLen s1 = rtotalLen s + (f t1 t0).length :=
    rtotalLen_outState12 s hsub.1.1 (f t1 t0)
  rw [hlen1] at hb
  have htim : 2 ^ (cT * X ^ dT) + 1 ≤ 2 ^ ((cT + 2) * X ^ dT) := by
    have h1 := two_pow_add_const_le (a := cT * X ^ dT) (K := 1)
    have hp : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
    have h2 : cT * X ^ dT + 1 + 1 ≤ (cT + 2) * X ^ dT := by
      have : (cT + 2) * X ^ dT = cT * X ^ dT + 2 * X ^ dT := by ring
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  refine (hP1.seq hb).mono htim ?_
  have hf_b := hf t1 t0
  change (f t1 t0).length ≤ cf * X ^ df + maxWordVec t0 at hf_b
  have hf_m : cf * X ^ df ≤ cf * X ^ max dS df := poly_mono_both hX le_rfl (Nat.le_max_right _ _)
  have hs_m : cS * X ^ dS ≤ cS * X ^ max dS df := poly_mono_both hX le_rfl (Nat.le_max_left _ _)
  have hpow1 : 1 ≤ X ^ max dS df := Nat.one_le_pow _ _ hX
  have h1_XB : 1 ≤ X ^ max dS df * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul hpow1 (Nat.succ_pos (maxWordVec t0))
  have hB_XB : maxWordVec t0 + 1 ≤ X ^ max dS df * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hpow1
  have hcf_XB : cf * X ^ max dS df ≤ cf * X ^ max dS df * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_left (cf * X ^ max dS df) (Nat.succ_pos (maxWordVec t0))
  have hMs : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left (rtotalLen s) hM
  have hExp : (cS + cf + 1) * X ^ max dS df * (maxWordVec t0 + 1) =
      cS * X ^ max dS df * (maxWordVec t0 + 1) +
        cf * X ^ max dS df * (maxWordVec t0 + 1) + X ^ max dS df * (maxWordVec t0 + 1) := by
    ring
  simp only [Nat.max_le]
  refine ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs_m) _) (by clear * - hExp; omega), ?_⟩
  clear * - hMs hf_b hf_m h1_XB hB_XB hcf_XB hExp; omega

private theorem polyRRun_tail {m n : Nat} {P : RProg 12}
    {f : (Fin m → Word) → (Fin n → Word) → Word}
    (hOut : PolyOutSpec f) (hP : PolyRRunSpec P f) :
    PolyRRunSpec (.seq P (.popBit sr0 .nop .nop .nop)) (fun t1 t0 => (f t1 t0).tail) := by
  obtain ⟨cf, df, _, hf⟩ := hOut
  obtain ⟨M, cT, cS, dT, dS, hM, hcT, hcS, hr⟩ := hP
  refine ⟨M, cT + 2, cS + cf + 1, dT, max dS df, hM, by omega, by omega,
    fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  change RRun (.seq P (.popBit sr0 .nop .nop .nop)) s (outState12 s (f t1 t0).tail)
    (2 ^ ((cT + 2) * X ^ dT)) (M * rtotalLen s + (cS + cf + 1) * X ^ max dS df * (maxWordVec t0 + 1))
  have hX : 1 ≤ X := Nat.succ_pos _
  have hP1 := hr t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun P s (outState12 s (f t1 t0)) (2 ^ (cT * X ^ dT))
    (M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1)) at hP1
  have htim : 2 ^ (cT * X ^ dT) + 1 ≤ 2 ^ ((cT + 2) * X ^ dT) := by
    have h1 := two_pow_add_const_le (a := cT * X ^ dT) (K := 1)
    have hp : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
    have h2 : cT * X ^ dT + 1 + 1 ≤ (cT + 2) * X ^ dT := by
      have : (cT + 2) * X ^ dT = cT * X ^ dT + 2 * X ^ dT := by ring
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  have hf_b := hf t1 t0
  change (f t1 t0).length ≤ cf * X ^ df + maxWordVec t0 at hf_b
  have hf_m : cf * X ^ df ≤ cf * X ^ max dS df := poly_mono_both hX le_rfl (Nat.le_max_right _ _)
  have hs_m : cS * X ^ dS ≤ cS * X ^ max dS df := poly_mono_both hX le_rfl (Nat.le_max_left _ _)
  have hpow1 : 1 ≤ X ^ max dS df := Nat.one_le_pow _ _ hX
  have hB_XB : maxWordVec t0 ≤ X ^ max dS df * (maxWordVec t0 + 1) :=
    le_trans (Nat.le_succ _) (by simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hpow1)
  have hcf_XB : cf * X ^ max dS df ≤ cf * X ^ max dS df * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_left (cf * X ^ max dS df) (Nat.succ_pos (maxWordVec t0))
  have hMs : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left (rtotalLen s) hM
  have hExp : (cS + cf + 1) * X ^ max dS df * (maxWordVec t0 + 1) =
      cS * X ^ max dS df * (maxWordVec t0 + 1) +
        cf * X ^ max dS df * (maxWordVec t0 + 1) + X ^ max dS df * (maxWordVec t0 + 1) := by
    ring
  cases hw : f t1 t0 with
  | nil =>
      rw [hw] at hP1
      have h0 : outState12 s [] sr0 = [] := supd_self12 _ _ _
      have hpb := RRun.popBitNil (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
      simp only [List.tail_nil]
      refine (hP1.seq hpb).mono htim ?_
      simp only [Nat.max_le, rtotalLen_outState12 _ hsub.1.1, List.length_nil, Nat.add_zero]
      exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs_m) _)
        (by clear * - hExp; omega), by clear * - hMs; omega⟩
  | cons b ws =>
      rw [hw] at hP1
      have h0 : outState12 s (b :: ws) sr0 = b :: ws := supd_self12 _ _ _
      have hpb : RRun (.popBit sr0 .nop .nop .nop) (outState12 s (b :: ws))
          (outState12 s ws) 1
          (max (rtotalLen s + (b :: ws).length) (rtotalLen s + ws.length)) := by
        cases b with
        | false =>
            have hpb0 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
            rw [outState12, supd_idem12] at hpb0
            have h1 := rtotalLen_outState12 s hsub.1.1 (false :: ws)
            have h2 := rtotalLen_outState12 s hsub.1.1 ws
            unfold outState12 at h1 h2
            rw [h1, h2] at hpb0
            exact hpb0
        | true =>
            have hpb1 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
            rw [outState12, supd_idem12] at hpb1
            have h1 := rtotalLen_outState12 s hsub.1.1 (true :: ws)
            have h2 := rtotalLen_outState12 s hsub.1.1 ws
            unfold outState12 at h1 h2
            rw [h1, h2] at hpb1
            exact hpb1
      simp only [List.tail_cons]
      refine (hP1.seq hpb).mono htim ?_
      rw [hw, List.length_cons] at hf_b
      simp only [Nat.max_le, List.length_cons]
      refine ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs_m) _)
        (by clear * - hExp; omega), ?_, ?_⟩ <;>
        (clear * - hMs hf_b hf_m hB_XB hcf_XB hExp; omega)

private theorem polyRRun_cases {m n : Nat} {Pscrut Pnil P0 P1 : RProg 12}
    {fScrut fNil f0 f1 : (Fin m → Word) → (Fin n → Word) → Word}
    (hOut : PolyOutSpec fScrut)
    (hS : PolyRRunSpec Pscrut fScrut) (hN : PolyRRunSpec Pnil fNil)
    (h0 : PolyRRunSpec P0 f0) (h1 : PolyRRunSpec P1 f1) :
    PolyRRunSpec (.seq Pscrut (.popBit sr0 Pnil (.seq (.clear sr0) P0) (.seq (.clear sr0) P1)))
      (fun t1 t0 => match fScrut t1 t0 with | [] => fNil t1 t0 | false :: _ => f0 t1 t0 | true :: _ => f1 t1 t0) := by
  obtain ⟨cw, dw, _, hw_b⟩ := hOut
  obtain ⟨Ms, cTs, cSs, dTs, dSs, hMs, _, _, hrs⟩ := hS
  obtain ⟨Mn, cTn, cSn, dTn, dSn, hMn, _, _, hrn⟩ := hN
  obtain ⟨M0, cT0, cS0, dT0, dS0, hM0, _, _, hr0⟩ := h0
  obtain ⟨M1, cT1, cS1, dT1, dS1, hM1, _, _, hr1⟩ := h1
  let M := max Ms (max Mn (max M0 M1))
  let cT := max cTs (max cTn (max cT0 cT1)) + 4
  let dT := max dTs (max dTn (max dT0 dT1))
  let cS := cSs + cSn + cS0 + cS1 + cw + 1
  let dS := max dSs (max dSn (max dS0 (max dS1 dw)))
  refine ⟨M, cT, cS, dT, dS, by dsimp only [M]; omega, by dsimp only [cT]; omega,
    by dsimp only [cS]; omega, fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  change RRun (.seq Pscrut (.popBit sr0 Pnil (.seq (.clear sr0) P0) (.seq (.clear sr0) P1))) s
    (outState12 s (match fScrut t1 t0 with
      | [] => fNil t1 t0 | false :: _ => f0 t1 t0 | true :: _ => f1 t1 t0))
    (2 ^ (cT * X ^ dT)) (M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1))
  have hX : 1 ≤ X := Nat.succ_pos _
  have hps := hrs t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun Pscrut s (outState12 s (fScrut t1 t0)) (2 ^ (cTs * X ^ dTs))
    (Ms * rtotalLen s + cSs * X ^ dSs * (maxWordVec t0 + 1)) at hps
  have hM_s : Ms ≤ M := by dsimp only [M]; omega
  have hM_n : Mn ≤ M := by dsimp only [M]; omega
  have hM_0 : M0 ≤ M := by dsimp only [M]; omega
  have hM_1 : M1 ≤ M := by dsimp only [M]; omega
  have hM_pos : 1 ≤ M := le_trans hMs hM_s
  have hm_s : cSs * X ^ dSs ≤ cSs * X ^ dS := poly_mono_both hX le_rfl (by dsimp only [dS]; omega)
  have hm_n : cSn * X ^ dSn ≤ cSn * X ^ dS := poly_mono_both hX le_rfl (by dsimp only [dS]; omega)
  have hm_0 : cS0 * X ^ dS0 ≤ cS0 * X ^ dS := poly_mono_both hX le_rfl (by dsimp only [dS]; omega)
  have hm_1 : cS1 * X ^ dS1 ≤ cS1 * X ^ dS := poly_mono_both hX le_rfl (by dsimp only [dS]; omega)
  have hm_w : cw * X ^ dw ≤ cw * X ^ dS := poly_mono_both hX le_rfl (by dsimp only [dS]; omega)
  have hp1 : 1 ≤ X ^ dS := Nat.one_le_pow _ _ hX
  have hcT_b : ∀ {a da}, a ≤ max cTs (max cTn (max cT0 cT1)) → da ≤ dT →
      2 ^ (cTs * X ^ dTs) + (2 + 2 ^ (a * X ^ da)) ≤ 2 ^ (cT * X ^ dT) := by
    intro a da ha hda
    have h1 := two_pow_add_const_le (a := a * X ^ da) (K := 2)
    have h1' : 2 + 2 ^ (a * X ^ da) ≤ 2 ^ ((a + 3) * X ^ da) := by
      have hp : 1 ≤ X ^ da := Nat.one_le_pow _ _ hX
      have hexp : a * X ^ da + 2 + 1 ≤ (a + 3) * X ^ da := by
        have : (a + 3) * X ^ da = a * X ^ da + 3 * X ^ da := by ring
        omega
      rw [Nat.add_comm 2]
      exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
    have h2 := two_pow_add_two_pow (cTs * X ^ dTs) ((a + 3) * X ^ da)
    have hm1 : cTs * X ^ dTs ≤ (max cTs (max cTn (max cT0 cT1)) + 3) * X ^ dT :=
      poly_mono_both hX (by omega) (by dsimp only [dT]; omega)
    have hm2 : (a + 3) * X ^ da ≤ (max cTs (max cTn (max cT0 cT1)) + 3) * X ^ dT :=
      poly_mono_both hX (by omega) hda
    have hm3 : max (cTs * X ^ dTs) ((a + 3) * X ^ da) + 1 ≤ cT * X ^ dT := by
      have hp : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
      have : cT * X ^ dT = (max cTs (max cTn (max cT0 cT1)) + 3) * X ^ dT + X ^ dT := by
        dsimp only [cT]; ring
      omega
    exact le_trans (Nat.add_le_add_left h1' _) (le_trans h2 (Nat.pow_le_pow_right (by decide) hm3))
  have hS_sp : Ms * rtotalLen s + cSs * X ^ dSs * (maxWordVec t0 + 1) ≤
      M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1) := by
    have h1 := Nat.mul_le_mul_right (rtotalLen s) hM_s
    have h2 : cS * X ^ dS * (maxWordVec t0 + 1) =
        (cSs * X ^ dS + cSn * X ^ dS + cS0 * X ^ dS + cS1 * X ^ dS + cw * X ^ dS + X ^ dS) *
          (maxWordVec t0 + 1) := by
      dsimp only [cS]; ring
    have h3 : (cSs * X ^ dS + cSn * X ^ dS + cS0 * X ^ dS + cS1 * X ^ dS + cw * X ^ dS + X ^ dS) *
        (maxWordVec t0 + 1) =
        cSs * X ^ dS * (maxWordVec t0 + 1) + cSn * X ^ dS * (maxWordVec t0 + 1) +
        cS0 * X ^ dS * (maxWordVec t0 + 1) + cS1 * X ^ dS * (maxWordVec t0 + 1) +
        cw * X ^ dS * (maxWordVec t0 + 1) + X ^ dS * (maxWordVec t0 + 1) := by
      ring
    have hm_s' := Nat.mul_le_mul_right (maxWordVec t0 + 1) hm_s
    clear * - h1 h2 h3 hm_s'; omega
  have hw_sp : rtotalLen s + (fScrut t1 t0).length ≤
      M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1) := by
    have h1 := Nat.le_mul_of_pos_left (rtotalLen s) hM_pos
    have hwb := hw_b t1 t0
    change (fScrut t1 t0).length ≤ cw * X ^ dw + maxWordVec t0 at hwb
    have hcf_XB : cw * X ^ dS ≤ cw * X ^ dS * (maxWordVec t0 + 1) := by
      simpa using Nat.mul_le_mul_left (cw * X ^ dS) (Nat.succ_pos (maxWordVec t0))
    have hB_XB : maxWordVec t0 ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans (Nat.le_succ _) (by simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hp1)
    have h2 : cS * X ^ dS * (maxWordVec t0 + 1) =
        (cSs + cSn + cS0 + cS1) * (X ^ dS * (maxWordVec t0 + 1)) +
          cw * X ^ dS * (maxWordVec t0 + 1) + X ^ dS * (maxWordVec t0 + 1) := by
      dsimp only [cS]; ring
    clear * - h1 hwb hm_w hcf_XB hB_XB h2; omega
  cases hw : fScrut t1 t0 with
  | nil =>
      rw [hw] at hps
      have heq : outState12 s [] = s := supd_eq_self12 s hsub.1.1
      rw [heq] at hps
      have hn := hrn t1 t0 s rem6 rem7 hsub hs6 hs7
      change RRun Pnil s (outState12 s (fNil t1 t0)) (2 ^ (cTn * X ^ dTn))
        (Mn * rtotalLen s + cSn * X ^ dSn * (maxWordVec t0 + 1)) at hn
      have hpb := RRun.popBitNil (p0 := .seq (.clear sr0) P0) (p1 := .seq (.clear sr0) P1) hsub.1.1 hn
      refine (hps.seq hpb).mono ?_ ?_
      · have := hcT_b (a := cTn) (da := dTn) (by omega) (by dsimp only [dT]; omega)
        clear * - this; omega
      · simp only [Nat.max_le]
        refine ⟨hS_sp, le_trans (Nat.le_mul_of_pos_left _ hM_pos) ?_, ?_⟩
        · clear * - hS_sp; omega
        · have h1 := Nat.mul_le_mul_right (rtotalLen s) hM_n
          have hm' := Nat.mul_le_mul_right (maxWordVec t0 + 1) hm_n
          have h2 : cS * X ^ dS * (maxWordVec t0 + 1) =
              (cSs + cS0 + cS1 + cw + 1) * (X ^ dS * (maxWordVec t0 + 1)) +
                cSn * X ^ dS * (maxWordVec t0 + 1) := by
            dsimp only [cS]; ring
          clear * - h1 hm' h2; omega
  | cons b ws =>
      rw [hw] at hps
      have h0_s : outState12 s (b :: ws) sr0 = b :: ws := supd_self12 _ _ _
      let sPop := supd (outState12 s (b :: ws)) sr0 ws
      have hsPop_eq : sPop = outState12 s ws := by
        dsimp only [sPop, outState12]; rw [supd_idem12]
      have hcl : supd sPop sr0 [] = s := by
        rw [hsPop_eq]; dsimp only [outState12]; rw [supd_idem12]; exact supd_eq_self12 s hsub.1.1
      have hcl_run := RRun.clear sr0 sPop
      rw [hcl] at hcl_run
      have hsPop_len : rtotalLen sPop ≤ rtotalLen s + (fScrut t1 t0).length := by
        rw [hsPop_eq, rtotalLen_outState12 s hsub.1.1 ws, hw, List.length_cons]
        clear * -; omega
      cases b with
      | false =>
          have hb0 := hr0 t1 t0 s rem6 rem7 hsub hs6 hs7
          change RRun P0 s (outState12 s (f0 t1 t0)) (2 ^ (cT0 * X ^ dT0))
            (M0 * rtotalLen s + cS0 * X ^ dS0 * (maxWordVec t0 + 1)) at hb0
          have hpb := RRun.popBitCons (pN := Pnil) (p0 := .seq (.clear sr0) P0)
            (p1 := .seq (.clear sr0) P1) h0_s (hcl_run.seq hb0)
          refine (hps.seq hpb).mono ?_ ?_
          · have := hcT_b (a := cT0) (da := dT0) (by omega) (by dsimp only [dT]; omega)
            clear * - this; omega
          · simp only [Nat.max_le]
            have hr1_l : rtotalLen (outState12 s (false :: ws)) ≤ rtotalLen s + (fScrut t1 t0).length := by
              rw [rtotalLen_outState12 s hsub.1.1, hw]
            have h0_sp : M0 * rtotalLen s + cS0 * X ^ dS0 * (maxWordVec t0 + 1) ≤
                M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1) := by
              have h1 := Nat.mul_le_mul_right (rtotalLen s) hM_0
              have hm' := Nat.mul_le_mul_right (maxWordVec t0 + 1) hm_0
              have h2 : cS * X ^ dS * (maxWordVec t0 + 1) =
                  (cSs + cSn + cS1 + cw + 1) * (X ^ dS * (maxWordVec t0 + 1)) +
                    cS0 * X ^ dS * (maxWordVec t0 + 1) := by
                dsimp only [cS]; ring
              clear * - h1 hm' h2; omega
            refine ⟨hS_sp, le_trans hr1_l hw_sp, le_trans hsPop_len hw_sp, h0_sp⟩
      | true =>
          have hb1 := hr1 t1 t0 s rem6 rem7 hsub hs6 hs7
          change RRun P1 s (outState12 s (f1 t1 t0)) (2 ^ (cT1 * X ^ dT1))
            (M1 * rtotalLen s + cS1 * X ^ dS1 * (maxWordVec t0 + 1)) at hb1
          have hpb := RRun.popBitCons (pN := Pnil) (p0 := .seq (.clear sr0) P0)
            (p1 := .seq (.clear sr0) P1) h0_s (hcl_run.seq hb1)
          refine (hps.seq hpb).mono ?_ ?_
          · have := hcT_b (a := cT1) (da := dT1) (by omega) (by dsimp only [dT]; omega)
            clear * - this; omega
          · simp only [Nat.max_le]
            have hr1_l : rtotalLen (outState12 s (true :: ws)) ≤ rtotalLen s + (fScrut t1 t0).length := by
              rw [rtotalLen_outState12 s hsub.1.1, hw]
            have h1_sp : M1 * rtotalLen s + cS1 * X ^ dS1 * (maxWordVec t0 + 1) ≤
                M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1) := by
              have h1 := Nat.mul_le_mul_right (rtotalLen s) hM_1
              have hm' := Nat.mul_le_mul_right (maxWordVec t0 + 1) hm_1
              have h2 : cS * X ^ dS * (maxWordVec t0 + 1) =
                  (cSs + cSn + cS0 + cw + 1) * (X ^ dS * (maxWordVec t0 + 1)) +
                    cS1 * X ^ dS * (maxWordVec t0 + 1) := by
                dsimp only [cS]; ring
              clear * - h1 hm' h2; omega
            refine ⟨hS_sp, le_trans hr1_l hw_sp, le_trans hsPop_len hw_sp, h1_sp⟩

private theorem polyRRun_comp {m n k : Nat} {Pargs Ph : RProg 12}
    {fv : (Fin m → Word) → (Fin n → Word) → Fin k → Word}
    {fh : (Fin m → Word) → (Fin k → Word) → Word}
    (hVout : PolyVecOutSpec fv) (hHout : PolyOutSpec fh)
    (hArgs : PolyVecRRunSpec Pargs fv) (hH : PolyRRunSpec Ph fh) :
    PolyRRunSpec (.seq Pargs (.seq Ph (popDiscardSr7 k))) (fun t1 t0 => fh t1 (fv t1 t0)) := by
  obtain ⟨cv, dv, _, hv_b⟩ := hVout
  obtain ⟨ch, dh, _, hh_b⟩ := hHout
  obtain ⟨Ma, cTa, cSa, dTa, dSa, hMa, _, _, hra⟩ := hArgs
  obtain ⟨Mh, cTh, cSh, dTh, dSh, hMh, _, _, hrh⟩ := hH
  let M := max Ma Mh
  let cT := max cTa cTh + 2 * k + 4
  let dT := max dTa dTh
  let cS := cSa + M * (2 * k * cv + 3 * k) + cSh * (cv + 1) + 2 * k * cv + ch + 6 * cv + 3 * k + 7
  let dS := max dSa (dv + max dSh dh)
  refine ⟨M, cT, cS, dT, dS, by dsimp only [M]; omega, by dsimp only [cT]; omega,
    by dsimp only [cS]; omega, fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  change RRun (.seq Pargs (.seq Ph (popDiscardSr7 k))) s (outState12 s (fh t1 (fv t1 t0)))
    (2 ^ (cT * X ^ dT)) (M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1))
  have hX : 1 ≤ X := Nat.succ_pos _
  let v := fv t1 t0
  have ha := hra t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun Pargs s (supd s sr7 (encWordVec v ++ s sr7)) (2 ^ (cTa * X ^ dTa))
    (Ma * rtotalLen s + cSa * X ^ dSa * (maxWordVec t0 + 1)) at ha
  let s1 := supd s sr7 (encWordVec v ++ s sr7)
  have hsub1 : CleanSubstState s1 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [s1, supd, hsub.1.1, hsub.1.2.1, hsub.1.2.2.1, hsub.1.2.2.2.1,
        hsub.1.2.2.2.2.1, hsub.1.2.2.2.2.2, hsub.2]
  have hs1_6 : s1 sr6 = encWordVec t1 ++ rem6 := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hs6]
  have hs1_7 : s1 sr7 = encWordVec v ++ s sr7 := supd_self12 _ _ _
  have hh := hrh t1 v s1 rem6 (s sr7) hsub1 hs1_6 hs1_7
  change RRun Ph s1 (outState12 s1 (fh t1 v)) (2 ^ (cTh * X ^ dTh))
    (Mh * rtotalLen s1 + cSh * X ^ dSh * (maxWordVec v + 1)) at hh
  let wRes := fh t1 v
  let s2 := outState12 s1 wRes
  have hs2_1 : s2 sr1 = [] := by dsimp only [s2, outState12]; rw [supd_ne12 _ (by decide), hsub1.1.2.1]
  have hs2_2 : s2 sr2 = [] := by dsimp only [s2, outState12]; rw [supd_ne12 _ (by decide), hsub1.1.2.2.1]
  have hs2_7 : s2 sr7 = encWordList (List.ofFn v) ++ s sr7 := by
    dsimp only [s2, outState12]; rw [supd_ne12 _ (by decide)]; exact hs1_7
  have hp := popDiscardSr7_run k (List.ofFn v) (s sr7) s2 List.length_ofFn hs2_1 hs2_2 hs2_7
  have hfin : supd s2 sr7 (s sr7) = outState12 s wRes := by
    funext i
    by_cases hi0 : i = sr0
    · subst hi0; simp [s2, outState12, supd]
    · by_cases hi7 : i = sr7
      · subst hi7; simp [outState12, supd, hi0]
      · simp [s2, s1, outState12, supd, hi0, hi7]
  rw [hfin] at hp
  have hv_b' := hv_b t1 t0
  change maxWordVec v ≤ cv * X ^ dv + maxWordVec t0 at hv_b'
  have hh_b' := hh_b t1 v
  change wRes.length ≤ ch * X ^ dh + maxWordVec v at hh_b'
  have hmax_v : maxWordList (List.ofFn v) = maxWordVec v := maxWordList_ofFn v
  have henc_v := encWordVec_length_le_vec v
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + (encWordVec v).length := by
    have hr := rtotalLen_supd_eq s sr7 (encWordVec v ++ s sr7)
    change rtotalLen s1 + (s sr7).length = rtotalLen s + (encWordVec v ++ s sr7).length at hr
    rw [List.length_append] at hr; clear * - hr; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen s1 + wRes.length := by
    rw [rtotalLen_outState12 s1 hsub1.1.1 wRes]
  have htim : 2 ^ (cTa * X ^ dTa) + (2 ^ (cTh * X ^ dTh) + (2 * k + 2)) ≤ 2 ^ (cT * X ^ dT) := by
    have h1 := two_pow_add_const_le (a := cTh * X ^ dTh) (K := 2 * k + 2)
    have h2 := two_pow_add_two_pow (cTa * X ^ dTa) (cTh * X ^ dTh + (2 * k + 2) + 1)
    have hp1 : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
    have hm1 : cTa * X ^ dTa ≤ (max cTa cTh + 2 * k + 3) * X ^ dT :=
      poly_mono_both hX (by omega) (by dsimp only [dT]; omega)
    have hm2 : cTh * X ^ dTh + (2 * k + 2) + 1 ≤ (max cTa cTh + 2 * k + 3) * X ^ dT := by
      have hm2a : cTh * X ^ dTh ≤ max cTa cTh * X ^ dT :=
        poly_mono_both hX (Nat.le_max_right _ _) (by dsimp only [dT]; omega)
      have hmul := Nat.mul_le_mul_left (2 * k + 3) hp1
      have hring : (max cTa cTh + 2 * k + 3) * X ^ dT =
          max cTa cTh * X ^ dT + (2 * k + 3) * X ^ dT := by ring
      clear * - hm2a hmul hring; omega
    have hfin_e : max (cTa * X ^ dTa) (cTh * X ^ dTh + (2 * k + 2) + 1) + 1 ≤ cT * X ^ dT := by
      have : cT * X ^ dT = (max cTa cTh + 2 * k + 3) * X ^ dT + X ^ dT := by
        dsimp only [cT]; ring
      clear * - hm1 hm2 hp1 this; omega
    exact le_trans (Nat.add_le_add_left h1 _) (le_trans h2 (Nat.pow_le_pow_right (by decide) hfin_e))
  refine (ha.seq (hh.seq hp)).mono htim ?_
  have h1_X : 1 ≤ X ^ dS := Nat.one_le_pow _ _ hX
  have hXB : maxWordVec t0 + 1 ≤ X ^ dS * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) h1_X
  have h1_XB : 1 ≤ X ^ dS * (maxWordVec t0 + 1) := le_trans (Nat.succ_pos _) hXB
  have hdv : dv ≤ dS := by dsimp only [dS]; omega
  have hdSa' : dSa ≤ dS := by dsimp only [dS]; omega
  have hdSh' : dSh ≤ dS := by
    dsimp only [dS]; exact le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _))
  have hdh' : dh ≤ dS := by
    dsimp only [dS]; exact le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _))
  have hdv_sh : dv + dSh ≤ dS := by
    dsimp only [dS]
    exact le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)
  have hpow_dv : X ^ dv ≤ X ^ dS := Nat.pow_le_pow_right hX hdv
  have hpow_sa : X ^ dSa ≤ X ^ dS := Nat.pow_le_pow_right hX hdSa'
  have hpow_sh : X ^ dSh ≤ X ^ dS := Nat.pow_le_pow_right hX hdSh'
  have hpow_dh : X ^ dh ≤ X ^ dS := Nat.pow_le_pow_right hX hdh'
  have henc_bd : (encWordVec v).length ≤ (2 * k * cv + 3 * k) * X ^ dv * (maxWordVec t0 + 1) := by
    have h2k_v : 2 * k * maxWordVec v ≤ 2 * k * cv * X ^ dv + 2 * k * maxWordVec t0 := by
      have hmul := Nat.mul_le_mul_left (2 * k) hv_b'
      have hring : 2 * k * (cv * X ^ dv + maxWordVec t0) =
          2 * k * cv * X ^ dv + 2 * k * maxWordVec t0 := by ring
      clear * - hmul hring; omega
    have h2 : (2 * k * cv + 3 * k) * X ^ dv * (maxWordVec t0 + 1) =
        2 * k * cv * (X ^ dv * (maxWordVec t0 + 1)) + 2 * k * (X ^ dv * (maxWordVec t0 + 1)) +
          k * (X ^ dv * (maxWordVec t0 + 1)) := by ring
    have hpx : 1 ≤ X ^ dv := Nat.one_le_pow _ _ hX
    have hx1 : X ^ dv ≤ X ^ dv * (maxWordVec t0 + 1) := by
      simpa using Nat.mul_le_mul_left (X ^ dv) (Nat.succ_pos (maxWordVec t0))
    have hx2 : maxWordVec t0 ≤ X ^ dv * (maxWordVec t0 + 1) :=
      le_trans (Nat.le_succ _) (by simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hpx)
    have hx3 : 1 ≤ X ^ dv * (maxWordVec t0 + 1) :=
      Nat.mul_le_mul hpx (Nat.succ_pos (maxWordVec t0))
    have hm1 := Nat.mul_le_mul_left (2 * k * cv) hx1
    have hm2 := Nat.mul_le_mul_left (2 * k) hx2
    have hm3 := Nat.mul_le_mul_left k hx3
    clear * - henc_v h2k_v h2 hm1 hm2 hm3; omega
  have henc_bdS : (encWordVec v).length ≤ (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) :=
    le_trans henc_bd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_dv))
  have hv1_bd : maxWordVec v + 1 ≤ (cv + 1) * X ^ dv * (maxWordVec t0 + 1) := by
    have h1 : (cv + 1) * X ^ dv * (maxWordVec t0 + 1) =
        cv * (X ^ dv * (maxWordVec t0 + 1)) + X ^ dv * (maxWordVec t0 + 1) := by ring
    have hpx : 1 ≤ X ^ dv := Nat.one_le_pow _ _ hX
    have hx1 : X ^ dv ≤ X ^ dv * (maxWordVec t0 + 1) := by
      simpa using Nat.mul_le_mul_left (X ^ dv) (Nat.succ_pos (maxWordVec t0))
    have hx2 : maxWordVec t0 + 1 ≤ X ^ dv * (maxWordVec t0 + 1) := by
      simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hpx
    have hm1 := Nat.mul_le_mul_left cv hx1
    clear * - hv_b' h1 hm1 hx2; omega
  have hsh_v1 : cSh * X ^ dSh * (maxWordVec v + 1) ≤
      cSh * (cv + 1) * X ^ dS * (maxWordVec t0 + 1) := by
    calc cSh * X ^ dSh * (maxWordVec v + 1)
        ≤ cSh * X ^ dSh * ((cv + 1) * X ^ dv * (maxWordVec t0 + 1)) := Nat.mul_le_mul_left _ hv1_bd
      _ = cSh * (cv + 1) * X ^ (dv + dSh) * (maxWordVec t0 + 1) := by rw [Nat.pow_add]; ring
      _ ≤ cSh * (cv + 1) * X ^ dS * (maxWordVec t0 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hdv_sh))
  have hMh_enc : Mh * (encWordVec v).length ≤
      M * (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) := by
    have hM_h : Mh ≤ M := by dsimp only [M]; omega
    calc Mh * (encWordVec v).length
        ≤ M * ((2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1)) := Nat.mul_le_mul hM_h henc_bdS
      _ = M * (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) := by ring
  have hw_bdS : wRes.length ≤ (ch + cv + 1) * X ^ dS * (maxWordVec t0 + 1) := by
    have hm1 : X ^ dh ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dh (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm2 : X ^ dv ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dv (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm1' := Nat.mul_le_mul_left ch hm1
    have hm2' := Nat.mul_le_mul_left cv hm2
    have hadd : (ch + cv + 1) * X ^ dS * (maxWordVec t0 + 1) =
        ch * (X ^ dS * (maxWordVec t0 + 1)) + cv * (X ^ dS * (maxWordVec t0 + 1)) +
          X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - hh_b' hv_b' hm1' hm2' hXB hadd; omega
  have hv_bdS : maxWordVec v ≤ (cv + 1) * X ^ dS * (maxWordVec t0 + 1) := by
    have hm2 : X ^ dv ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dv (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm2' := Nat.mul_le_mul_left cv hm2
    have hadd : (cv + 1) * X ^ dS * (maxWordVec t0 + 1) =
        cv * (X ^ dS * (maxWordVec t0 + 1)) + X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - hv_b' hm2' hXB hadd; omega
  have hM_a' : Ma ≤ M := by dsimp only [M]; omega
  have hM_h' : Mh ≤ M := by dsimp only [M]; omega
  have hMa_s : Ma * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ hM_a'
  have hMh_s : Mh * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ hM_h'
  have hs_M : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega)
  have hSa_bd : cSa * X ^ dSa * (maxWordVec t0 + 1) ≤ cSa * X ^ dS * (maxWordVec t0 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cSa hpow_sa)
  have hs1_bd : Mh * rtotalLen s1 + cSh * X ^ dSh * (maxWordVec v + 1) ≤
      M * rtotalLen s + (M * (2 * k * cv + 3 * k) + cSh * (cv + 1)) * X ^ dS * (maxWordVec t0 + 1) := by
    have h1 : Mh * rtotalLen s1 ≤ Mh * (rtotalLen s + (encWordVec v).length) := Nat.mul_le_mul_left _ hs1_len
    rw [Nat.mul_add] at h1
    have h2 : (M * (2 * k * cv + 3 * k) + cSh * (cv + 1)) * X ^ dS * (maxWordVec t0 + 1) =
        M * (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) +
          cSh * (cv + 1) * X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - h1 hMh_s hMh_enc hsh_v1 h2; omega
  have hcS_exp : cS * X ^ dS * (maxWordVec t0 + 1) =
      cSa * X ^ dS * (maxWordVec t0 + 1) +
        (M * (2 * k * cv + 3 * k) + cSh * (cv + 1)) * X ^ dS * (maxWordVec t0 + 1) +
        (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) +
        (ch + cv + 1) * X ^ dS * (maxWordVec t0 + 1) +
        5 * ((cv + 1) * X ^ dS * (maxWordVec t0 + 1)) +
        X ^ dS * (maxWordVec t0 + 1) := by
    dsimp only [cS]; ring
  simp only [Nat.max_le]
  refine ⟨?_, ?_, ?_⟩
  · clear * - hMa_s hSa_bd hcS_exp; omega
  · clear * - hs1_bd hcS_exp; omega
  · rw [hmax_v]
    clear * - hs_M hs2_len hs1_len henc_bdS hw_bdS hv_bdS h1_XB hcS_exp; omega

private theorem evalArgs_vnil {m n : Nat} :
    EvalArgsSr10Spec (m := m) (n := n) (k := 0) .nop (fun _ _ => Fin.elim0) := by
  refine ⟨1, 1, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun t1 t0 s _ _ _ _ _ => ?_⟩
  have h1 : (List.ofFn (Fin.elim0 : Fin 0 → Word)).reverse = [] := by simp
  rw [h1, encWordList_nil, List.nil_append, supd_eq_self12 s (rfl : s sr10 = s sr10)]
  refine (RRun.nop s).mono (Nat.zero_le _) ?_
  have hr : rtotalLen s ≤ 1 * rtotalLen s + 1 * (sumWordVec t1 + 1) ^ 0 * (maxWordVec t0 + 1) := by
    simp
  exact hr

private theorem evalArgs_vcons {m n k : Nat} {Ph Ptl : RProg 12}
    {fh : (Fin m → Word) → (Fin n → Word) → Word}
    {ftl : (Fin m → Word) → (Fin n → Word) → Fin k → Word}
    (hOut : PolyOutSpec fh)
    (hH : PolyRRunSpec Ph fh) (hTl : EvalArgsSr10Spec Ptl ftl) :
    EvalArgsSr10Spec (.seq Ph (.seq pushSr0ToSr10 Ptl)) (fun t1 t0 => Fin.cons (fh t1 t0) (ftl t1 t0)) := by
  obtain ⟨ch, dh, _, hh_b⟩ := hOut
  obtain ⟨Mh, cTh, cSh, dTh, dSh, hMh, _, _, hrh⟩ := hH
  obtain ⟨Mtl, cTtl, cStl, dTtl, dStl, hMtl, _, _, hrtl⟩ := hTl
  let M := max Mh Mtl
  let cT := max cTh cTtl + 4
  let dT := max dTh dTtl
  let cS := cSh + cStl + M * (2 * ch + 3) + 3 * ch + 5
  let dS := max dSh (max dStl dh)
  refine ⟨M, cT, cS, dT, dS, by dsimp only [M]; omega, by dsimp only [cT]; omega,
    by dsimp only [cS]; omega, fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  change RRun (.seq Ph (.seq pushSr0ToSr10 Ptl)) s
    (supd s sr10 (encWordList (List.ofFn (Fin.cons (fh t1 t0) (ftl t1 t0))).reverse ++ s sr10))
    (2 ^ (cT * X ^ dT)) (M * rtotalLen s + cS * X ^ dS * (maxWordVec t0 + 1))
  have hX : 1 ≤ X := Nat.succ_pos _
  let wh := fh t1 t0
  have hh := hrh t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun Ph s (outState12 s wh) (2 ^ (cTh * X ^ dTh))
    (Mh * rtotalLen s + cSh * X ^ dSh * (maxWordVec t0 + 1)) at hh
  have hpush := pushSr0ToSr10_run s wh hsub.1.1
  let s1 := supd s sr10 (encWord wh ++ s sr10)
  have hsub1 : CleanSubstState s1 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [s1, supd, hsub.1.1, hsub.1.2.1, hsub.1.2.2.1, hsub.1.2.2.2.1,
        hsub.1.2.2.2.2.1, hsub.1.2.2.2.2.2, hsub.2]
  have hs1_6 : s1 sr6 = encWordVec t1 ++ rem6 := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hs6]
  have hs1_7 : s1 sr7 = encWordVec t0 ++ rem7 := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hs7]
  have htl := hrtl t1 t0 s1 rem6 rem7 hsub1 hs1_6 hs1_7
  change RRun Ptl s1 (supd s1 sr10 (encWordList (List.ofFn (ftl t1 t0)).reverse ++ s1 sr10))
    (2 ^ (cTtl * X ^ dTtl)) (Mtl * rtotalLen s1 + cStl * X ^ dStl * (maxWordVec t0 + 1)) at htl
  have hfin : supd s1 sr10 (encWordList (List.ofFn (ftl t1 t0)).reverse ++ s1 sr10) =
      supd s sr10 (encWordList (List.ofFn (Fin.cons wh (ftl t1 t0))).reverse ++ s sr10) := by
    have hs1_10 : s1 sr10 = encWord wh ++ s sr10 := supd_self12 _ _ _
    have hlist : List.ofFn (Fin.cons wh (ftl t1 t0)) = wh :: List.ofFn (ftl t1 t0) := by
      rw [List.ofFn_succ]; simp
    have henc_l : encWordList (wh :: List.ofFn (ftl t1 t0)).reverse =
        encWordList (List.ofFn (ftl t1 t0)).reverse ++ encWord wh := by
      rw [List.reverse_cons, encWordList_append, encWordList_cons, encWordList_nil, List.append_nil]
    rw [hs1_10]
    dsimp only [s1]
    rw [supd_idem12, hlist, henc_l, List.append_assoc]
  rw [hfin] at htl
  have htim : 2 ^ (cTh * X ^ dTh) + (2 + 2 ^ (cTtl * X ^ dTtl)) ≤ 2 ^ (cT * X ^ dT) := by
    have h1 := two_pow_add_const_le (a := cTtl * X ^ dTtl) (K := 2)
    have h2 := two_pow_add_two_pow (cTh * X ^ dTh) (cTtl * X ^ dTtl + 2 + 1)
    have hp1 : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
    have hm1 : cTh * X ^ dTh ≤ (max cTh cTtl + 3) * X ^ dT :=
      poly_mono_both hX (le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ 3))
        (by dsimp only [dT]; omega)
    have hm2 : cTtl * X ^ dTtl + 2 + 1 ≤ (max cTh cTtl + 3) * X ^ dT := by
      have hm2a : cTtl * X ^ dTtl ≤ max cTh cTtl * X ^ dT :=
        poly_mono_both hX (Nat.le_max_right _ _) (by dsimp only [dT]; omega)
      have hmul := Nat.mul_le_mul_left 3 hp1
      have hring : (max cTh cTtl + 3) * X ^ dT = max cTh cTtl * X ^ dT + 3 * X ^ dT := by ring
      clear * - hm2a hmul hring; omega
    have hfin_e : max (cTh * X ^ dTh) (cTtl * X ^ dTtl + 2 + 1) + 1 ≤ cT * X ^ dT := by
      have : cT * X ^ dT = (max cTh cTtl + 3) * X ^ dT + X ^ dT := by dsimp only [cT]; ring
      clear * - hm1 hm2 hp1 this; omega
    rw [Nat.add_comm 2]
    exact le_trans (Nat.add_le_add_left h1 _) (le_trans h2 (Nat.pow_le_pow_right (by decide) hfin_e))
  refine (hh.seq (hpush.seq htl)).mono htim ?_
  have hs1_len : rtotalLen s1 = rtotalLen s + (2 * wh.length + 1) := by
    have ha := rtotalLen_supd_eq s sr10 (encWord wh ++ s sr10)
    change rtotalLen s1 + (s sr10).length = rtotalLen s + (encWord wh ++ s sr10).length at ha
    rw [List.length_append, encWord_len] at ha
    clear * - ha; omega
  have hwh := hh_b t1 t0
  change wh.length ≤ ch * X ^ dh + maxWordVec t0 at hwh
  have hp_dS : 1 ≤ X ^ dS := Nat.one_le_pow _ _ hX
  have hXB : maxWordVec t0 + 1 ≤ X ^ dS * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hp_dS
  have h1_XB : 1 ≤ X ^ dS * (maxWordVec t0 + 1) := le_trans (Nat.succ_pos _) hXB
  have hpow_sh : X ^ dSh ≤ X ^ dS := Nat.pow_le_pow_right hX (by dsimp only [dS]; omega)
  have hpow_stl : X ^ dStl ≤ X ^ dS := Nat.pow_le_pow_right hX (by dsimp only [dS]; omega)
  have hpow_dh : X ^ dh ≤ X ^ dS := Nat.pow_le_pow_right hX (by dsimp only [dS]; omega)
  have hwh_bd : 2 * wh.length + 1 ≤ (2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1) := by
    have h2wh : 2 * wh.length ≤ 2 * ch * X ^ dh + 2 * maxWordVec t0 := by
      have hmul := Nat.mul_le_mul_left 2 hwh
      have hring : 2 * (ch * X ^ dh + maxWordVec t0) = 2 * ch * X ^ dh + 2 * maxWordVec t0 := by ring
      clear * - hmul hring; omega
    have hm1 : X ^ dh ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dh (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm1' := Nat.mul_le_mul_left (2 * ch) hm1
    have hadd : (2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1) =
        2 * ch * (X ^ dS * (maxWordVec t0 + 1)) + 2 * (X ^ dS * (maxWordVec t0 + 1)) +
          X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - h2wh hm1' hXB h1_XB hadd; omega
  have hwh3_bd : 3 * wh.length + 1 ≤ (3 * ch + 4) * X ^ dS * (maxWordVec t0 + 1) := by
    have h3wh : 3 * wh.length ≤ 3 * ch * X ^ dh + 3 * maxWordVec t0 := by
      have hmul := Nat.mul_le_mul_left 3 hwh
      have hring : 3 * (ch * X ^ dh + maxWordVec t0) = 3 * ch * X ^ dh + 3 * maxWordVec t0 := by ring
      clear * - hmul hring; omega
    have hm1 : X ^ dh ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dh (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm1' := Nat.mul_le_mul_left (3 * ch) hm1
    have hadd : (3 * ch + 4) * X ^ dS * (maxWordVec t0 + 1) =
        3 * ch * (X ^ dS * (maxWordVec t0 + 1)) + 3 * (X ^ dS * (maxWordVec t0 + 1)) +
          X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - h3wh hm1' hXB h1_XB hadd; omega
  have hs_M : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega)
  have hMh_M : Mh ≤ M := by dsimp only [M]; omega
  have hMtl_M : Mtl ≤ M := by dsimp only [M]; omega
  have hMh_s : Mh * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ hMh_M
  have hMtl_s : Mtl * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ hMtl_M
  have hMtl_wh : Mtl * (2 * wh.length + 1) ≤ M * (2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1) := by
    calc Mtl * (2 * wh.length + 1)
        ≤ M * ((2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1)) := Nat.mul_le_mul hMtl_M hwh_bd
      _ = M * (2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1) := by ring
  have hcS_exp : cS * X ^ dS * (maxWordVec t0 + 1) =
      cSh * X ^ dS * (maxWordVec t0 + 1) +
        cStl * X ^ dS * (maxWordVec t0 + 1) +
        M * (2 * ch + 3) * X ^ dS * (maxWordVec t0 + 1) +
        (3 * ch + 4) * X ^ dS * (maxWordVec t0 + 1) +
        X ^ dS * (maxWordVec t0 + 1) := by
    dsimp only [cS]; ring
  have hsh_b := Nat.mul_le_mul_right (maxWordVec t0 + 1) (Nat.mul_le_mul_left cSh hpow_sh)
  have hstl_b := Nat.mul_le_mul_right (maxWordVec t0 + 1) (Nat.mul_le_mul_left cStl hpow_stl)
  simp only [Nat.max_le]
  refine ⟨?_, ?_, ?_⟩
  · clear * - hMh_s hsh_b hcS_exp; omega
  · clear * - hs_M hwh3_bd hcS_exp; omega
  · rw [hs1_len, Nat.mul_add]
    clear * - hMtl_s hMtl_wh hstl_b hcS_exp; omega

private theorem polyVecRRun_of_evalArgs {m n k : Nat} {P : RProg 12}
    {fv : (Fin m → Word) → (Fin n → Word) → Fin k → Word}
    (hOut : PolyVecOutSpec fv) (hP : EvalArgsSr10Spec P fv) :
    PolyVecRRunSpec (.seq P (.seq (popPushN sr10 sr7 sr1 k) (.clear sr1))) fv := by
  obtain ⟨cv, dv, _, hv_b⟩ := hOut
  obtain ⟨Ma, cTa, cSa, dTa, dSa, hMa, _, _, hra⟩ := hP
  let dS := max dSa dv
  refine ⟨Ma, cTa + 2 * k + 3, cSa + 2 * k * cv + 4 * cv + 4 * k + 6, dTa, dS,
    hMa, by omega, by omega, fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  set X := sumWordVec t1 + 1
  have hX : 1 ≤ X := Nat.succ_pos _
  let v := fv t1 t0
  have ha := hra t1 t0 s rem6 rem7 hsub hs6 hs7
  change RRun P s (supd s sr10 (encWordList (List.ofFn v).reverse ++ s sr10))
    (2 ^ (cTa * X ^ dTa)) (Ma * rtotalLen s + cSa * X ^ dSa * (maxWordVec t0 + 1)) at ha
  let s1 := supd s sr10 (encWordList (List.ofFn v).reverse ++ s sr10)
  have hs1_10 : s1 sr10 = encWordList (List.ofFn v).reverse ++ s sr10 := supd_self12 _ _ _
  have hs1_7 : s1 sr7 = encWordList [] ++ s sr7 := by
    dsimp only [s1]; rw [supd_ne12 _ (by decide), encWordList_nil, List.nil_append]
  have hs1_1 : s1 sr1 = [] := by
    dsimp only [s1]; rw [supd_ne12 _ (by decide), hsub.1.2.1]
  obtain ⟨tmpW, htmpW, hp⟩ := popPushN_run (by decide : sr10 ≠ sr7) (by decide : sr10 ≠ sr1)
    (by decide : sr7 ≠ sr1) (List.ofFn v).reverse (s sr10) [] (s sr7) s1 hs1_10 hs1_7
  have hlen_rev : (List.ofFn v).reverse.length = k := by simp
  rw [hlen_rev, List.reverse_reverse, List.append_nil] at hp
  rw [maxWordList_reverse, maxWordList_ofFn, hs1_1, List.length_nil, Nat.zero_max] at hp htmpW
  have hsup_cl : supd s1 sr1 [] = s1 := supd_eq_self12 s1 hs1_1
  rw [hsup_cl] at hp
  let s2 := supd (supd (supd s1 sr10 (s sr10)) sr7 (encWordVec v ++ s sr7)) sr1 tmpW
  have hcl := RRun.clear sr1 s2
  have hfin : supd s2 sr1 [] = supd s sr7 (encWordVec v ++ s sr7) := by
    funext i
    by_cases hi1 : i = sr1
    · subst hi1; simp [supd, hsub.1.2.1]
    · by_cases hi7 : i = sr7
      · subst hi7; simp [s2, supd]
      · by_cases hi10 : i = sr10
        · subst hi10; simp [s2, supd]
        · simp [s2, s1, supd, hi1, hi7, hi10]
  rw [hfin] at hcl
  have htim : 2 ^ (cTa * X ^ dTa) + (2 * k + 1) ≤ 2 ^ ((cTa + 2 * k + 3) * X ^ dTa) := by
    have h1 := two_pow_add_const_le (a := cTa * X ^ dTa) (K := 2 * k + 1)
    have hp1 : 1 ≤ X ^ dTa := Nat.one_le_pow _ _ hX
    have hexp : cTa * X ^ dTa + (2 * k + 1) + 1 ≤ (cTa + 2 * k + 3) * X ^ dTa := by
      have hm := Nat.mul_le_mul_left (2 * k + 3) hp1
      have hr : (cTa + 2 * k + 3) * X ^ dTa = cTa * X ^ dTa + (2 * k + 3) * X ^ dTa := by ring
      clear * - hm hr; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  refine (ha.seq (hp.seq hcl)).mono htim ?_
  have hv_b' := hv_b t1 t0
  change maxWordVec v ≤ cv * X ^ dv + maxWordVec t0 at hv_b'
  have henc_v := encWordVec_length_le_vec v
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + (encWordVec v).length := by
    have hrt := rtotalLen_supd_eq s sr10 (encWordList (List.ofFn v).reverse ++ s sr10)
    change rtotalLen s1 + (s sr10).length =
        rtotalLen s + (encWordList (List.ofFn v).reverse ++ s sr10).length at hrt
    rw [List.length_append, encWordList_reverse_len_eq] at hrt
    have henc_l : (encWordList (List.ofFn v)).length = (encWordVec v).length := rfl
    rw [henc_l] at hrt
    exact Nat.le_of_eq (by clear * - hrt; omega)
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + (encWordVec v).length + tmpW.length := by
    let sa := supd s1 sr10 (s sr10)
    let sb := supd sa sr7 (encWordVec v ++ s sr7)
    have hr1 := rtotalLen_supd_eq s1 sr10 (s sr10)
    have hr2 := rtotalLen_supd_eq sa sr7 (encWordVec v ++ s sr7)
    have hr3 := rtotalLen_supd_eq sb sr1 tmpW
    have hsa_7 : sa sr7 = s sr7 := by dsimp only [sa, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]
    have hsb_1 : sb sr1 = [] := by dsimp only [sb, sa]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_1]
    change rtotalLen sa + (s1 sr10).length = rtotalLen s1 + (s sr10).length at hr1
    change rtotalLen sb + (sa sr7).length = rtotalLen sa + (encWordVec v ++ s sr7).length at hr2
    change rtotalLen s2 + (sb sr1).length = rtotalLen sb + tmpW.length at hr3
    have hr1' : rtotalLen sa ≤ rtotalLen s := by
      have hrt := rtotalLen_supd_eq s sr10 (encWordList (List.ofFn v).reverse ++ s sr10)
      change rtotalLen s1 + (s sr10).length =
          rtotalLen s + (encWordList (List.ofFn v).reverse ++ s sr10).length at hrt
      rw [hs1_10] at hr1
      clear * - hr1 hrt; omega
    have hr2' : rtotalLen sb ≤ rtotalLen s + (encWordVec v).length := by
      rw [hsa_7, List.length_append] at hr2
      clear * - hr1' hr2; omega
    rw [hsb_1, List.length_nil] at hr3
    clear * - hr2' hr3; omega
  have hp_dS : 1 ≤ X ^ dS := Nat.one_le_pow _ _ hX
  have hXB : maxWordVec t0 + 1 ≤ X ^ dS * (maxWordVec t0 + 1) := by
    simpa using Nat.mul_le_mul_right (maxWordVec t0 + 1) hp_dS
  have h1_XB : 1 ≤ X ^ dS * (maxWordVec t0 + 1) := le_trans (Nat.succ_pos _) hXB
  have hpow_sa : X ^ dSa ≤ X ^ dS := Nat.pow_le_pow_right hX (Nat.le_max_left _ _)
  have hpow_dv : X ^ dv ≤ X ^ dS := Nat.pow_le_pow_right hX (Nat.le_max_right _ _)
  have hmv_bd : maxWordVec v ≤ (cv + 1) * X ^ dS * (maxWordVec t0 + 1) := by
    have hm1 : X ^ dv ≤ X ^ dS * (maxWordVec t0 + 1) :=
      le_trans hpow_dv (by simpa using Nat.mul_le_mul_left (X ^ dS) (Nat.succ_pos (maxWordVec t0)))
    have hm1' := Nat.mul_le_mul_left cv hm1
    have hadd : (cv + 1) * X ^ dS * (maxWordVec t0 + 1) =
        cv * (X ^ dS * (maxWordVec t0 + 1)) + X ^ dS * (maxWordVec t0 + 1) := by ring
    clear * - hv_b' hm1' hXB hadd; omega
  have henc_bd : (encWordVec v).length ≤ (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) := by
    have hm := Nat.mul_le_mul_left (2 * k) hmv_bd
    have hk_XB : k ≤ k * (X ^ dS * (maxWordVec t0 + 1)) := by
      simpa using Nat.mul_le_mul_left k h1_XB
    have hadd : (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) =
        2 * k * ((cv + 1) * X ^ dS * (maxWordVec t0 + 1)) + k * (X ^ dS * (maxWordVec t0 + 1)) := by ring
    clear * - henc_v hm hk_XB hadd; omega
  have hs_M : rtotalLen s ≤ Ma * rtotalLen s := Nat.le_mul_of_pos_left _ hMa
  have hsa_b := Nat.mul_le_mul_right (maxWordVec t0 + 1) (Nat.mul_le_mul_left cSa hpow_sa)
  have hcS_exp : (cSa + 2 * k * cv + 4 * cv + 4 * k + 6) * X ^ dS * (maxWordVec t0 + 1) =
      cSa * X ^ dS * (maxWordVec t0 + 1) +
        (2 * k * cv + 3 * k) * X ^ dS * (maxWordVec t0 + 1) +
        4 * ((cv + 1) * X ^ dS * (maxWordVec t0 + 1)) +
        k * (X ^ dS * (maxWordVec t0 + 1)) + 2 * (X ^ dS * (maxWordVec t0 + 1)) := by
    ring
  simp only [Nat.max_le]
  refine ⟨?_, ?_, ?_⟩
  · clear * - hsa_b hcS_exp; omega
  · clear * - hs_M hs1_len henc_bd hmv_bd h1_XB hcS_exp; omega
  · clear * - hs_M hs2_len henc_bd htmpW hmv_bd hcS_exp; omega

/-- Unfolding equation for `evalSubst` on `.nil`. -/
theorem evalSubst_nil_eq {m n : Nat} (t1 : Fin m → Word) (t0 : Fin n → Word) :
    evalSubst t1 (.nil n) t0 = [] := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.param`. -/
theorem evalSubst_param_eq {m n : Nat} (t1 : Fin m → Word) (j : Fin n) (t0 : Fin n → Word) :
    evalSubst t1 (.param j) t0 = t0 j := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.tier1`. -/
theorem evalSubst_tier1_eq {m n : Nat} (t1 : Fin m → Word)
    (e : TieredWordProg (List.replicate m 1) 0) (t0 : Fin n → Word) :
    evalSubst t1 (.tier1 e) t0 = evalTiered e (toTier1Env t1) := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.cons0`. -/
theorem evalSubst_cons0_eq {m n : Nat} (t1 : Fin m → Word)
    (e : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (.cons0 e) t0 = false :: evalSubst t1 e t0 := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.cons1`. -/
theorem evalSubst_cons1_eq {m n : Nat} (t1 : Fin m → Word)
    (e : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (.cons1 e) t0 = true :: evalSubst t1 e t0 := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.tail`. -/
theorem evalSubst_tail_eq {m n : Nat} (t1 : Fin m → Word)
    (e : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (.tail e) t0 = (evalSubst t1 e t0).tail := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.cases`. -/
theorem evalSubst_cases_eq {m n : Nat} (t1 : Fin m → Word)
    (scrut bNil b0 b1 : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (.cases scrut bNil b0 b1) t0 =
      match evalSubst t1 scrut t0 with
      | [] => evalSubst t1 bNil t0
      | false :: _ => evalSubst t1 b0 t0
      | true :: _ => evalSubst t1 b1 t0 := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.comp`. -/
theorem evalSubst_comp_eq {m n k : Nat} (t1 : Fin m → Word)
    (h : TieredSubstProg m k) (args : SubstArgVec m n k) (t0 : Fin n → Word) :
    evalSubst t1 (.comp h args) t0 = evalSubst t1 h (evalSubstVec t1 args t0) := by
  conv_lhs => unfold evalSubst

/-- Unfolding equation for `evalSubst` on `.substRec`. -/
theorem evalSubst_substRec_eq {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n) (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
    (step0 step1 : TieredSubstProg m (n + 2)) (t0 : Fin n → Word) :
    evalSubst t1 (.substRec drv base sub0f sub0t sub1f sub1t step0 step1) t0 =
      evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1
        (evalTiered drv (toTier1Env t1)) t0 := by
  conv_lhs => unfold evalSubst

private theorem compileSubst_substRec_eq {m n : Nat}
    (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n) (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
    (step0 step1 : TieredSubstProg m (n + 2)) :
    compileSubst (.substRec drv base sub0f sub0t sub1f sub1t step0 step1) =
      substDfsProg n (runTier1FromSr6 m drv) (compileSubst base)
        (compileSubstArgsAux (evalArgsToSr10 sub0f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub0t) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1t) n)
        (compileSubst step0) (compileSubst step1) := by
  conv_lhs => unfold compileSubst

mutual
private theorem compileSubst_run_core {m : Nat} :
    ∀ {n : Nat} (e : TieredSubstProg m n), PolyRRunSpec (compileSubst e) (fun t1 t0 => evalSubst t1 e t0)
  | n, .nil _ => by
      have heq : (fun (t1 : Fin m → Word) (t0 : Fin n → Word) => ([] : Word)) =
          (fun t1 t0 => evalSubst t1 (.nil n) t0) := by
        funext t1 t0; exact (evalSubst_nil_eq t1 t0).symm
      rw [← heq, compileSubst]; exact polyRRun_nil
  | _, .param j => by
      have heq : (fun (t1 : Fin m → Word) t0 => t0 j) = (fun t1 t0 => evalSubst t1 (.param j) t0) := by
        funext t1 t0; exact (evalSubst_param_eq t1 j t0).symm
      rw [← heq, compileSubst]; exact polyRRun_param j
  | n, .tier1 e => by
      have heq : (fun (t1 : Fin m → Word) (_ : Fin n → Word) => evalTiered e (toTier1Env t1)) =
          (fun t1 t0 => evalSubst t1 (.tier1 e) t0) := by
        funext t1 t0; exact (evalSubst_tier1_eq t1 e t0).symm
      rw [← heq, compileSubst]; exact polyRRun_tier1 e
  | _, .cons0 e => by
      have hc := polyRRun_cons false (evalSubst_polyOut e) (compileSubst_run_core e)
      have heq : (fun t1 t0 => false :: evalSubst t1 e t0) =
          (fun t1 t0 => evalSubst t1 (.cons0 e) t0) := by
        funext t1 t0; exact (evalSubst_cons0_eq t1 e t0).symm
      rw [heq] at hc; rw [compileSubst]; exact hc
  | _, .cons1 e => by
      have hc := polyRRun_cons true (evalSubst_polyOut e) (compileSubst_run_core e)
      have heq : (fun t1 t0 => true :: evalSubst t1 e t0) =
          (fun t1 t0 => evalSubst t1 (.cons1 e) t0) := by
        funext t1 t0; exact (evalSubst_cons1_eq t1 e t0).symm
      rw [heq] at hc; rw [compileSubst]; exact hc
  | _, .tail e => by
      have hc := polyRRun_tail (evalSubst_polyOut e) (compileSubst_run_core e)
      have heq : (fun t1 t0 => (evalSubst t1 e t0).tail) =
          (fun t1 t0 => evalSubst t1 (.tail e) t0) := by
        funext t1 t0; exact (evalSubst_tail_eq t1 e t0).symm
      rw [heq] at hc; rw [compileSubst]; exact hc
  | _, .cases scrut bNil b0 b1 => by
      have hc := polyRRun_cases (evalSubst_polyOut scrut) (compileSubst_run_core scrut)
        (compileSubst_run_core bNil) (compileSubst_run_core b0) (compileSubst_run_core b1)
      have heq : (fun t1 t0 => match evalSubst t1 scrut t0 with
          | [] => evalSubst t1 bNil t0
          | false :: _ => evalSubst t1 b0 t0
          | true :: _ => evalSubst t1 b1 t0) =
          (fun t1 t0 => evalSubst t1 (.cases scrut bNil b0 b1) t0) := by
        funext t1 t0; exact (evalSubst_cases_eq t1 scrut bNil b0 b1 t0).symm
      rw [heq] at hc
      rw [compileSubst]
      exact hc
  | _, .comp h args => by
      have hc := polyRRun_comp (evalSubstVec_polyOut args) (evalSubst_polyOut h)
        (polyVecRRun_of_evalArgs (evalSubstVec_polyOut args) (evalArgsToSr10_run_core args))
        (compileSubst_run_core h)
      have heq : (fun t1 t0 => evalSubst t1 h (evalSubstVec t1 args t0)) =
          (fun t1 t0 => evalSubst t1 (.comp h args) t0) := by
        funext t1 t0; exact (evalSubst_comp_eq t1 h args t0).symm
      rw [heq] at hc
      rw [compileSubst]
      exact hc
  | n, .substRec drv base sub0f sub0t sub1f sub1t step0 step1 => by
      have hcore := substDfsProg_run drv (compileSubst base)
        (compileSubstArgsAux (evalArgsToSr10 sub0f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1f) n)
        (compileSubstArgsAux (evalArgsToSr10 sub0t) n)
        (compileSubstArgsAux (evalArgsToSr10 sub1t) n)
        (compileSubst step0) (compileSubst step1)
        (fun t1 t0 => evalSubst t1 base t0)
        (fun t1 t0 => evalSubstVec t1 sub0f t0) (fun t1 t0 => evalSubstVec t1 sub1f t0)
        (fun t1 t0 => evalSubstVec t1 sub0t t0) (fun t1 t0 => evalSubstVec t1 sub1t t0)
        (fun t1 t0 => evalSubst t1 step0 t0) (fun t1 t0 => evalSubst t1 step1 t0)
        (evalSubst_polyOut base) (evalSubstVec_polyOut sub0f) (evalSubstVec_polyOut sub1f)
        (evalSubstVec_polyOut sub0t) (evalSubstVec_polyOut sub1t)
        (evalSubst_polyOut step0) (evalSubst_polyOut step1)
        (compileSubst_run_core base)
        (polyVecRRun_of_evalArgs (evalSubstVec_polyOut sub0f) (evalArgsToSr10_run_core sub0f))
        (polyVecRRun_of_evalArgs (evalSubstVec_polyOut sub1f) (evalArgsToSr10_run_core sub1f))
        (polyVecRRun_of_evalArgs (evalSubstVec_polyOut sub0t) (evalArgsToSr10_run_core sub0t))
        (polyVecRRun_of_evalArgs (evalSubstVec_polyOut sub1t) (evalArgsToSr10_run_core sub1t))
        (compileSubst_run_core step0) (compileSubst_run_core step1)
      have heq : (fun t1 t0 => evalRecGen t1 (fun x u => evalSubst x base u)
          (fun x u => evalSubstVec x sub0f u) (fun x u => evalSubstVec x sub1f u)
          (fun x u => evalSubstVec x sub0t u) (fun x u => evalSubstVec x sub1t u)
          (fun x u => evalSubst x step0 u) (fun x u => evalSubst x step1 u)
          (evalTiered drv (toTier1Env t1)) t0) =
          (fun t1 t0 => evalSubst t1 (.substRec drv base sub0f sub0t sub1f sub1t step0 step1) t0) := by
        funext t1 t0
        rw [evalRecGen_eq_evalSubstRec t1 drv]
        exact (evalSubst_substRec_eq t1 drv base sub0f sub0t sub1f sub1t step0 step1 t0).symm
      rw [heq] at hcore
      rw [compileSubst_substRec_eq]
      exact hcore
termination_by _ e => (sizeOf e, 0)

private theorem evalArgsToSr10_run_core {m n : Nat} :
    ∀ {k : Nat} (v : SubstArgVec m n k),
      EvalArgsSr10Spec (evalArgsToSr10 v) (fun t1 t0 => evalSubstVec t1 v t0)
  | _, .vnil _ => by rw [evalArgsToSr10]; exact evalArgs_vnil
  | _, .vcons hd tl => by
      have hvec : (fun t1 t0 => Fin.cons (evalSubst t1 hd t0) (evalSubstVec t1 tl t0)) =
          (fun t1 t0 => evalSubstVec t1 (.vcons hd tl) t0) := by
        funext t1 t0; rw [evalSubstVec]
      rw [evalArgsToSr10, ← hvec]
      exact evalArgs_vcons (evalSubst_polyOut hd) (compileSubst_run_core hd) (evalArgsToSr10_run_core tl)
termination_by _ v => (sizeOf v, 0)
end

/-- Operational time/space compiler correctness theorem for `compileSubstArgs`. -/
theorem compileSubstArgs_run {m n k : Nat} (v : SubstArgVec m n k) :
    PolyVecRRunSpec (compileSubstArgs v) (fun t1 t0 => evalSubstVec t1 v t0) :=
  polyVecRRun_of_evalArgs (evalSubstVec_polyOut v) (evalArgsToSr10_run_core v)

/-- Operational time/space compiler correctness theorem for `compileSubst`. -/
theorem compileSubst_run {m n : Nat} (e : TieredSubstProg m n) :
    PolyRRunSpec (compileSubst e) (fun t1 t0 => evalSubst t1 e t0) :=
  compileSubst_run_core e

private theorem bm_pspace_wrapper_bounds {M cT cS dT dS dM cM timeC lenX : Nat}
    (hdM1 : 1 ≤ dM) (hdT : dT ≤ dM) (hdS : dS ≤ dM)
    (hcM_eq : cM = 2 * M + cS + 3) (htimeC_eq : timeC = cT + 3) :
    1 + (1 + 2 ^ (cT * (lenX + 1) ^ dT)) ≤
      2 ^ (timeC * (cM * (lenX + 1) ^ dM + lenX + 1)) ∧
    max (lenX + 2 * lenX + 1)
      (max (3 * lenX + 1) (M * (2 * lenX + 1) + cS * (lenX + 1) ^ dS)) ≤
      cM * (lenX + 1) ^ dM := by
  set X := lenX + 1
  have hX : 1 ≤ X := Nat.succ_pos _
  have hpow_T : X ^ dT ≤ X ^ dM := Nat.pow_le_pow_right hX hdT
  have hpow_S : X ^ dS ≤ X ^ dM := Nat.pow_le_pow_right hX hdS
  have hX_M : X ≤ X ^ dM := by simpa [Nat.pow_one] using Nat.pow_le_pow_right hX hdM1
  constructor
  · have h1 := two_pow_add_const_le (a := cT * X ^ dT) (K := 2)
    have h2 : 1 + (1 + 2 ^ (cT * X ^ dT)) ≤ 2 ^ ((cT + 3) * X ^ dT) := by
      have hp1 : 1 ≤ X ^ dT := Nat.one_le_pow _ _ hX
      have hexp : cT * X ^ dT + 2 + 1 ≤ (cT + 3) * X ^ dT := by
        have hm := Nat.mul_le_mul_left 3 hp1
        have hr : (cT + 3) * X ^ dT = cT * X ^ dT + 3 * X ^ dT := by ring
        clear * - hm hr; omega
      exact le_trans (by clear * -; omega) (le_trans h1 (Nat.pow_le_pow_right (by decide) hexp))
    have hcM_ge1 : 1 ≤ cM := by clear * - hcM_eq; omega
    have h3 : X ^ dT ≤ cM * X ^ dM + lenX + 1 := by
      have h := Nat.mul_le_mul_right (X ^ dM) hcM_ge1
      rw [Nat.one_mul] at h
      exact le_trans hpow_T (le_trans h (by clear * -; omega))
    rw [← htimeC_eq] at h2
    exact le_trans h2 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left timeC h3))
  · have h3x : 3 * lenX + 1 ≤ 3 * X ^ dM := by
      have : 3 * lenX + 1 ≤ 3 * X := by dsimp only [X]; clear * -; omega
      exact le_trans this (Nat.mul_le_mul_left 3 hX_M)
    have h2x : M * (2 * lenX + 1) ≤ 2 * M * X ^ dM := by
      have h1 : 2 * lenX + 1 ≤ 2 * X := by dsimp only [X]; clear * -; omega
      have h2 := Nat.mul_le_mul_left M (le_trans h1 (Nat.mul_le_mul_left 2 hX_M))
      have h3 : M * (2 * X ^ dM) = 2 * M * X ^ dM := by ring
      clear * - h2 h3; omega
    have hcs : cS * X ^ dS ≤ cS * X ^ dM := Nat.mul_le_mul_left cS hpow_S
    have hcM_exp : cM * X ^ dM = 2 * M * X ^ dM + cS * X ^ dM + 3 * X ^ dM := by
      rw [hcM_eq]; ring
    simp only [Nat.max_le]
    refine ⟨?_, ?_, ?_⟩ <;> (clear * - h3x h2x hcs hcM_exp; omega)

/-- **Soundness of Leivant–Marion Tiered Parameter Substitution (`tieredSubstRec_in_bm_pspace`):**
Every language decided by a closed `TieredSubstProg 1 0` program lies in polynomial space
`InBM_PSPACE L` on `BinaryMachine`. -/
theorem tieredSubstRec_in_bm_pspace {L : Word → Bool} (hL : InTieredSubstPSpace L) :
    InBM_PSPACE L := by
  obtain ⟨e, he⟩ := hL
  obtain ⟨M, cT, cS, dT, dS, _hM, _hcT, _hcS, hrun⟩ := compileSubst_run e
  let dM := max 1 (max dT dS)
  let cM := 2 * M + cS + 3
  let timeC := cT + 3
  refine bmPSpaceWitness_of_rprog (.seq (.pushFrame sr0 sr6) (.seq (.clear sr0) (compileSubst e)))
    cM dM timeC fun x => ?_
  let s0 : RState 12 := initRState 11 x
  have hs0_0 : s0 sr0 = x := rfl
  have hs0_ge1 : ∀ i : Fin 12, i ≠ sr0 → s0 i = [] := by
    intro ⟨v, hv⟩ hi
    have hne : v ≠ 0 := fun h0 => hi (Fin.ext h0)
    simp [s0, initRState, initSState, hne]
  have hs0_len : rtotalLen s0 = x.length := by
    rw [rtotalLen_eq_sum12 s0, hs0_0, hs0_ge1 sr1 (by decide), hs0_ge1 sr2 (by decide),
      hs0_ge1 sr3 (by decide), hs0_ge1 sr4 (by decide), hs0_ge1 sr5 (by decide),
      hs0_ge1 sr6 (by decide), hs0_ge1 sr7 (by decide), hs0_ge1 sr8 (by decide),
      hs0_ge1 sr9 (by decide), hs0_ge1 sr10 (by decide), hs0_ge1 sr11 (by decide)]
    simp only [List.length_nil, Nat.add_zero]
  have hpf := RRun.pushFrame (by decide : sr0 ≠ sr6) s0
  let s1 := supd s0 sr6 (encWord (s0 sr0) ++ s0 sr6)
  have hcl := RRun.clear sr0 s1
  let s2 := supd s1 sr0 []
  have hsub2 : CleanSubstState s2 := by
    refine ⟨⟨supd_self12 s1 sr0 [], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr1 (by decide)
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr2 (by decide)
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr3 (by decide)
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr4 (by decide)
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr11 (by decide)
    · dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; exact hs0_ge1 sr5 (by decide)
  have hs2_6 : s2 sr6 = encWordVec (fun _ : Fin 1 => x) ++ [] := by
    have henc1 : encWordVec (fun _ : Fin 1 => x) = encWord x := by
      simp [encWordVec, List.ofFn_succ, encWordList_cons, encWordList_nil]
    rw [henc1]
    dsimp only [s2, s1]
    rw [supd_ne12 _ (by decide), supd_self12, hs0_0, hs0_ge1 sr6 (by decide)]
  have hs2_7 : s2 sr7 = encWordVec (Fin.elim0 : Fin 0 → Word) ++ [] := by
    dsimp only [s2, s1]
    rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs0_ge1 sr7 (by decide),
      encWordVec, List.ofFn_zero, encWordList_nil, List.append_nil]
  have hs1_len : rtotalLen s1 = 3 * x.length + 1 := by
    have hrt := rtotalLen_supd_eq s0 sr6 (encWord (s0 sr0) ++ s0 sr6)
    change rtotalLen s1 + (s0 sr6).length = rtotalLen s0 + (encWord (s0 sr0) ++ s0 sr6).length at hrt
    rw [hs0_ge1 sr6 (by decide), List.append_nil, List.length_nil, encWord_len, hs0_0, hs0_len] at hrt
    clear * - hrt; omega
  have hs2_len : rtotalLen s2 = 2 * x.length + 1 := by
    have hrt := rtotalLen_supd_eq s1 sr0 []
    change rtotalLen s2 + (s1 sr0).length = rtotalLen s1 + 0 at hrt
    have hs1_0 : s1 sr0 = x := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hs0_0]
    rw [hs1_0, hs1_len] at hrt
    clear * - hrt; omega
  have hev := hrun (fun _ : Fin 1 => x) Fin.elim0 s2 [] [] hsub2 hs2_6 hs2_7
  have hsum1 : sumWordVec (fun _ : Fin 1 => x) = x.length := by simp [sumWordVec]
  have hmax0 : maxWordVec (Fin.elim0 : Fin 0 → Word) = 0 := maxWordVec_elim0
  rw [hsum1, hmax0, Nat.add_zero, Nat.mul_one, hs2_len] at hev
  rw [hs0_len, hs0_0] at hpf
  rw [hs1_len] at hcl
  obtain ⟨htim, hsp⟩ := bm_pspace_wrapper_bounds (M := M) (cT := cT) (cS := cS) (dT := dT)
    (dS := dS) (dM := dM) (cM := cM) (timeC := timeC) (lenX := x.length)
    (Nat.le_max_left _ _)
    (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    rfl rfl
  have hall := (hpf.seq (hcl.seq hev)).mono htim hsp
  obtain ⟨t, m, ht, hm, hrr⟩ := hall
  refine ⟨t, m, outState12 s2 (evalSubst (fun _ => x) e Fin.elim0), ht, hm, hrr, ?_⟩
  have hout : outState12 s2 (evalSubst (fun _ => x) e Fin.elim0) 0 =
      evalSubst (fun _ => x) e Fin.elim0 :=
    supd_self12 s2 sr0 _
  rw [hout]
  exact he x

end CompilerSoundness

end PNP.LeivantMarionTieredPSpace
