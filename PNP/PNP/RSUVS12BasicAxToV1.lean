/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVS12ToV1Compiler

/-!
# Buss `BASIC` Axiom Compilation (`BussBasicAx → V¹`)

This module compiles every Buss `BASIC` axiom (`BussBasicAx`) constructively into the two-sorted
`V¹` sequent calculus `V1SOProof` under the `rsuvBussAux` translation, providing the atomic and
arithmetic axiom base for `PNP.RSUVS12ProofToV1`.

## Main Results

- `v1_rsuv_bussBasicAx`: compiles every Buss `BASIC` axiom (`BussBasicAx`) into `V1SOProof`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Compilation of Buss `BASIC` Axioms (`BussBasicAx`) into `V¹` -/

private theorem span_hsMap_of_buss {ctx : Nat} {t : PV1Term false ctx} {sMap : Fin ctx → Nat}
    {sB n : Nat} (ht : ∀ i, sMap i < sB ∨ sB + n ≤ sMap i) (hsp : pv1StrSpan t.toFunc ≤ n) :
    ∀ i, sMap i < sB ∨ sB + pv1StrSpan t.toFunc ≤ sMap i :=
  span_hsMap_mono ht hsp

/-- Compile every single-sorted Buss `BASIC` axiom (`BussBasicAx ctx φ`) constructively into `V1SOProof`. -/
theorem v1_rsuv_bussBasicAx {ctx : Nat} {φ : BussForm ctx}
    (sMap : Fin ctx → Nat) (nB sB : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i)
    (hax : BussBasicAx ctx φ) :
    V1SOProof Γ (rsuvBussAux true sMap nB sB φ :: Δ) := by
  cases hax with
  | pv1Eq hq => exact v1_rsuv_pv1EqAx sMap nB sB hp hs hq
  | leZero t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := (zeroTerm : PV1Term false ctx)) (t₂ := t) hs
      refine v1_rsuvAtom_intro true true zeroTerm t sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 _ _ _ => ?_
      simp only [↓reduceIte]
      have hm1 := Nat.le_max_left (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) (pv1StrSpan t.toFunc)
      refine v1_cut1L (.s0 (binZeroForm W₁ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap W₁ nB (sB + 2) hat.1 (Or.inr (by omega)) List.mem_cons_self) ?_
      exact v1_s0_from_ctx (pre := [binZeroForm W₁ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have hz := hall _ List.mem_cons_self
          rw [sat_binZeroForm, decide_eq_true_eq] at hz
          rw [sat_binLeForm, decide_eq_true_eq, hz]; exact Nat.zero_le _
  | leRefl t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := t) (t₂ := t) hs
      refine v1_rsuvAtom_intro true true t t sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have hm1 := Nat.le_max_left (pv1StrSpan t.toFunc) (pv1StrSpan t.toFunc)
      refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
        (v1_pv1Term_unique t sMap W₁ W₂ nB (sB + 2) nB (sB + 2) 0 hp hp
          hat.1 (Or.inr (by omega)) hat.2.1 (Or.inr (by omega))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm W₁ W₂ 0])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have heq := hall _ List.mem_cons_self
          rw [sat_binEqForm, decide_eq_true_eq] at heq
          rw [sat_binLeForm, decide_eq_true_eq, heq]
  | leTrans t₁ t₂ t₃ =>
      refine v1_rsuv_impl_intro (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃) sMap nB sB hp hs ?_
      have hs_c : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.conj (.le t₁ t₂) (.le t₂ t₃)) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_left _ _)
      have hat1 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₂)
        (span_hsMap_mono hs_c (Nat.le_max_left _ _))
      have hat2 := atom_hsMap_of_span (t₁ := t₂) (t₂ := t₃)
        (span_hsMap_mono hs_c (Nat.le_max_right _ _))
      have hat3 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₃) (span_hsMap_mono hs (Nat.le_max_right _ _))
      dsimp only [rsuvBussAux, ↓reduceIte]
      refine .andL ?_
      refine v1_rsuvAtom_elim true true t₁ t₂ sMap nB sB 0 hat1.2.2.1 hat1.2.2.2
        fun U₁ U₂ hU1 _ _ _ => ?_
      refine V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m3 => (List.mem_cons.mp m3).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
                fun m4 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m4))))
        (fun _ m => m) ?_
      refine v1_rsuvAtom_elim true true t₂ t₃ sMap nB sB U₂ hat2.2.2.1 hat2.2.2.2
        fun V₁ V₂ hV1 _ _ _ => ?_
      refine v1_rsuvAtom_intro true true t₁ t₃ sMap nB sB V₂ hp hat3.1 hat3.2.1 hat3.2.2.1 hat3.2.2.2
        fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have hm_u1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_u2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_v1 := Nat.le_max_left (pv1StrSpan t₂.toFunc) (pv1StrSpan t₃.toFunc)
      have hm_v2 := Nat.le_max_right (pv1StrSpan t₂.toFunc) (pv1StrSpan t₃.toFunc)
      have hm_w1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₃.toFunc)
      have hm_w2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₃.toFunc)
      refine v1_cut1L (.s0 (binEqForm W₁ U₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₁ sMap W₁ U₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat3.1 (Or.inr (by omega)) hat1.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm U₂ V₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                List.mem_cons_self))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₂ sMap U₂ V₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hU1; omega))
            hat2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hV1; omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm V₂ W₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₃ sMap V₂ W₂ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat2.2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hV1; omega))
            hat3.2.1 (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm V₂ W₂ 0, binEqForm U₂ V₁ 0, binEqForm W₁ U₁ 0,
          binLeForm V₁ V₂ nB, binLeForm U₁ U₂ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ List.mem_cons_self))))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
        fun ρ σ hall => by
          have h5 := hall _ List.mem_cons_self
          have h4 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have h3 := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          have h2 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          have h1 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))
          rw [sat_binEqForm, decide_eq_true_eq] at h5 h4 h3
          rw [sat_binLeForm, decide_eq_true_eq] at h2 h1 ⊢; omega
  | leAntisym t₁ t₂ =>
      refine v1_rsuv_impl_intro (.conj (.le t₁ t₂) (.le t₂ t₁)) (.eq t₁ t₂) sMap nB sB hp hs ?_
      have hs_c : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.conj (.le t₁ t₂) (.le t₂ t₁)) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_left _ _)
      have hat1 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₂)
        (span_hsMap_mono hs_c (Nat.le_max_left _ _))
      have hat2 := atom_hsMap_of_span (t₁ := t₂) (t₂ := t₁)
        (span_hsMap_mono hs_c (Nat.le_max_right _ _))
      have hat3 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₂) (span_hsMap_mono hs (Nat.le_max_right _ _))
      dsimp only [rsuvBussAux, ↓reduceIte]
      refine .andL ?_
      refine v1_rsuvAtom_elim true true t₁ t₂ sMap nB sB 0 hat1.2.2.1 hat1.2.2.2
        fun U₁ U₂ hU1 _ _ _ => ?_
      refine V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m3 => (List.mem_cons.mp m3).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
                fun m4 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m4))))
        (fun _ m => m) ?_
      refine v1_rsuvAtom_elim true true t₂ t₁ sMap nB sB U₂ hat2.2.2.1 hat2.2.2.2
        fun V₁ V₂ hV1 _ _ _ => ?_
      refine v1_rsuvAtom_intro true false t₁ t₂ sMap nB sB V₂ hp hat3.1 hat3.2.1 hat3.2.2.1 hat3.2.2.2
        fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm_u1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_u2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_v1 := Nat.le_max_left (pv1StrSpan t₂.toFunc) (pv1StrSpan t₁.toFunc)
      have hm_v2 := Nat.le_max_right (pv1StrSpan t₂.toFunc) (pv1StrSpan t₁.toFunc)
      refine v1_cut1L (.s0 (binEqForm W₁ U₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₁ sMap W₁ U₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat3.1 (Or.inr (by omega)) hat1.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm W₂ U₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₂ sMap W₂ U₂ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat3.2.1 (Or.inr (by omega))
            hat1.2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hU1; omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm U₂ V₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self)))))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self)))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₂ sMap U₂ V₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hU1; omega))
            hat2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hV1; omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm V₂ W₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₁ sMap V₂ W₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat2.2.1 (Or.inr (by have := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hV1; omega))
            hat3.1 (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm V₂ W₁ 0, binEqForm U₂ V₁ 0,
          binEqForm W₂ U₂ 0, binEqForm W₁ U₁ 0, binLeForm V₁ V₂ nB, binLeForm U₁ U₂ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self)))))))))
        fun ρ σ hall => by
          have h6 := hall _ List.mem_cons_self
          have h5 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have h4 := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          have h3 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          have h2 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))
          have h1 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
          rw [sat_binEqForm, decide_eq_true_eq] at h6 h5 h4 h3
          rw [sat_binLeForm, decide_eq_true_eq] at h2 h1
          rw [sat_binEqForm, decide_eq_true_eq]; omega
  | leTotal t₁ t₂ =>
      dsimp only [rsuvBussAux, ↓reduceIte]
      have hat1 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₂) (span_hsMap_mono hs (Nat.le_max_left _ _))
      have hat2 := atom_hsMap_of_span (t₁ := t₂) (t₂ := t₁) (span_hsMap_mono hs (Nat.le_max_right _ _))
      refine .orR ?_
      refine v1_rsuvAtom_intro true true t₁ t₂ sMap nB sB 0
        hp hat1.1 hat1.2.1 hat1.2.2.1 hat1.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      refine v1_wSwapR ?_
      refine v1_rsuvAtom_intro true true t₂ t₁ sMap nB sB W₂
        hp hat2.1 hat2.2.1 hat2.2.2.1 hat2.2.2.2 fun V₁ V₂ hV1 hV12 _ _ => ?_
      simp only [↓reduceIte]
      have hm_w1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_w2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      refine v1_cut1L (.s0 (binEqForm W₁ V₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₁ sMap W₁ V₂ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.1 (Or.inr (by omega)) hat2.2.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm W₂ V₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
            fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₂ sMap W₂ V₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.2.1 (Or.inr (by omega)) hat2.1 (Or.inr (by omega)))) ?_
      exact v1_s0_valid_from_ctx (pre := [binEqForm W₂ V₁ 0, binEqForm W₁ V₂ 0])
        (post := [binLeForm V₁ V₂ nB, binLeForm W₁ W₂ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have h2 := hall _ List.mem_cons_self
          have h1 := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binEqForm, decide_eq_true_eq] at h1 h2
          rcases Nat.le_total (binWordToNat (σ W₁)) (binWordToNat (σ W₂)) with hle | hge
          · exact ⟨_, List.Mem.tail _ List.mem_cons_self, by rw [sat_binLeForm, decide_eq_true_eq]; exact hle⟩
          · exact ⟨_, List.mem_cons_self, by rw [sat_binLeForm, decide_eq_true_eq]; omega⟩
  | eqDec t₁ t₂ =>
      dsimp only [rsuvBussAux, ↓reduceIte]
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq t₁ t₂) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_left _ _)
      exact .orR (V1SOProof.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
          (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuvBussAux_lem (.eq t₁ t₂) sMap nB sB Γ hp hs1))
  | leDec t₁ t₂ =>
      dsimp only [rsuvBussAux, ↓reduceIte]
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.le t₁ t₂) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_left _ _)
      exact .orR (V1SOProof.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
          (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
            (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
        (v1_rsuvBussAux_lem (.le t₁ t₂) sMap nB sB Γ hp hs1))
  | halfLe t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := halfTerm t) (t₂ := t) hs
      refine v1_rsuvAtom_intro true true (halfTerm t) t sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have h_app_h : pv1StrSpan (PV1Term.app .half fun _ => t).toFunc =
          pv1StrSpan (halfTerm t).toFunc := rfl
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
      have hm1 := Nat.le_max_left (pv1StrSpan (halfTerm t).toFunc) (pv1StrSpan t.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (halfTerm t).toFunc) (pv1StrSpan t.toFunc)
      have hsp_h : 1 + max (pv1StrSpan (PV1Func.half (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤ pv1StrSpan (halfTerm t).toFunc :=
        Nat.le_refl _
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      refine v1_pv1Eval_app_elim .half (fun _ => t) sMap W₁ nB (sB + 2) W₂
        hat.1 (Or.inr (by rw [h_app_h]; omega)) List.mem_cons_self fun mid hm _ => ?_
      have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
      refine v1_cut1L (.s0 (binEqForm (mid 0) W₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap (mid 0) W₂ nB (sB + 3) nB (sB + 2) 0 hp hp
            (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)) hat.2.1 (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mid 0) W₂ 0, codeEqOutForm mid (.half (.cvar 0)) W₁ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have heq := hall _ List.mem_cons_self
          have hhalf := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binEqForm, decide_eq_true_eq] at heq
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hhalf
          dsimp only [S11Code.eval] at hhalf
          rw [sat_binLeForm, decide_eq_true_eq]; omega
  | leS0 t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := t) (t₂ := s0Term t) hs
      refine v1_rsuvAtom_intro true true t (s0Term t) sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have h_app_s : pv1StrSpan (PV1Term.app .s0 fun _ => t).toFunc =
          pv1StrSpan (s0Term t).toFunc := rfl
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
      have hm1 := Nat.le_max_left (pv1StrSpan t.toFunc) (pv1StrSpan (s0Term t).toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t.toFunc) (pv1StrSpan (s0Term t).toFunc)
      have hsp_s : 1 + max (pv1StrSpan (PV1Func.s0 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤ pv1StrSpan (s0Term t).toFunc :=
        Nat.le_refl _
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      refine v1_pv1Eval_app_elim .s0 (fun _ => t) sMap W₂ nB (sB + 2) W₂
        hat.2.1 (Or.inr (by rw [h_app_s]; omega)) (List.Mem.tail _ List.mem_cons_self) fun mid hm _ => ?_
      have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
      refine v1_cut1L (.s0 (binEqForm W₁ (mid 0) 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap W₁ (mid 0) nB (sB + 2) nB (sB + 3) 0 hp hp
            hat.1 (Or.inr (by omega))
            (fun i => (hat.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm W₁ (mid 0) 0, codeEqOutForm mid (.s0 (.cvar 0)) W₂ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have heq := hall _ List.mem_cons_self
          have hs0 := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binEqForm, decide_eq_true_eq] at heq
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hs0
          dsimp only [S11Code.eval] at hs0
          rw [sat_binLeForm, decide_eq_true_eq]; omega
  | s0LeS1 t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := s0Term t) (t₂ := s1Term t) hs
      refine v1_rsuvAtom_intro true true (s0Term t) (s1Term t) sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have h_app_s0 : pv1StrSpan (PV1Term.app .s0 fun _ => t).toFunc =
          pv1StrSpan (s0Term t).toFunc := rfl
      have h_app_s1 : pv1StrSpan (PV1Term.app .s1 fun _ => t).toFunc =
          pv1StrSpan (s1Term t).toFunc := rfl
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
      have hm1 := Nat.le_max_left (pv1StrSpan (s0Term t).toFunc) (pv1StrSpan (s1Term t).toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (s0Term t).toFunc) (pv1StrSpan (s1Term t).toFunc)
      have hsp_0 : 1 + max (pv1StrSpan (PV1Func.s0 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤ pv1StrSpan (s0Term t).toFunc :=
        Nat.le_refl _
      have hsp_1 : 1 + max (pv1StrSpan (PV1Func.s1 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤ pv1StrSpan (s1Term t).toFunc :=
        Nat.le_refl _
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      refine v1_pv1Eval_app_elim .s0 (fun _ => t) sMap W₁ nB (sB + 2) W₂
        hat.1 (Or.inr (by rw [h_app_s0]; omega)) List.mem_cons_self fun mid₁ hm₁ _ => ?_
      have hm₁0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm₁ 0)
      refine v1_pv1Eval_app_elim .s1 (fun _ => t) sMap W₂ nB (sB + 2) (mid₁ 0)
        hat.2.1 (Or.inr (by rw [h_app_s1]; omega))
        (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
        fun mid₂ hm₂ _ => ?_
      have hm₂0 := Nat.lt_of_le_of_lt (Nat.le_max_right (mid₁ 0) _) (hm₂ 0)
      refine v1_cut1L (.s0 (binEqForm (mid₁ 0) (mid₂ 0) 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ mem_ca1 (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0)))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap (mid₁ 0) (mid₂ 0) nB (sB + 3) nB (sB + 3) 0 hp hp
            (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega))
            (fun i => (hat.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mid₁ 0) (mid₂ 0) 0,
          codeEqOutForm mid₁ (.s0 (.cvar 0)) W₁ nB, codeEqOutForm mid₂ (.s1 (.cvar 0)) W₂ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_ca1 List.mem_cons_self)))
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have heq := hall _ List.mem_cons_self
          have hs0 := hall _ (List.Mem.tail _ List.mem_cons_self)
          have hs1 := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          rw [sat_binEqForm, decide_eq_true_eq] at heq
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hs0 hs1
          dsimp only [S11Code.eval] at hs0 hs1
          rw [sat_binLeForm, decide_eq_true_eq]; omega
  | bitLenLeSelf t =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := bitLenTerm t) (t₂ := t) hs
      refine v1_rsuvAtom_intro true true (bitLenTerm t) t sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 _ _ _ => ?_
      simp only [↓reduceIte]
      have h_app_b : pv1StrSpan (PV1Term.app bitLenFunc fun _ => t).toFunc =
          pv1StrSpan (bitLenTerm t).toFunc := rfl
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
      have hm1 := Nat.le_max_left (pv1StrSpan (bitLenTerm t).toFunc) (pv1StrSpan t.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (bitLenTerm t).toFunc) (pv1StrSpan t.toFunc)
      have hsp_b : 1 + max (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤
          pv1StrSpan (bitLenTerm t).toFunc := Nat.le_refl _
      have hle_b := Nat.le_max_left (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc)
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      refine v1_pv1Eval_app_elim bitLenFunc (fun _ => t) sMap W₁ nB (sB + 2) W₂
        hat.1 (Or.inr (by rw [h_app_b]; omega)) List.mem_cons_self fun mid hm _ => ?_
      have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
      refine v1_cut1L (.s0 (binLeForm W₁ (mid 0) nB))
        (v1_pv1Eval_bitLenFunc_leSelf mid W₁ nB (sB + 3) nB hp
          (Or.inr (by omega)) (Or.inr (by omega)) List.mem_cons_self) ?_
      refine v1_cut1L (.s0 (binEqForm (mid 0) W₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t) 0)))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _
                (List.Mem.tail _ List.mem_cons_self))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap (mid 0) W₂ nB (sB + 3) nB (sB + 2) 0 hp hp
            (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)) hat.2.1 (Or.inr (by omega)))) ?_
      exact v1_s0_from_ctx (pre := [binEqForm (mid 0) W₂ 0, binLeForm W₁ (mid 0) nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have heq := hall _ List.mem_cons_self
          have hle := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binEqForm, decide_eq_true_eq] at heq
          rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega
  | bitLenZero =>
      dsimp only [rsuvBussAux]
      have hat := atom_hsMap_of_span (t₁ := bitLenTerm (zeroTerm (ctx := ctx))) (t₂ := zeroTerm) hs
      refine v1_rsuvAtom_intro true false (bitLenTerm zeroTerm) zeroTerm sMap nB sB 0
        hp hat.1 hat.2.1 hat.2.2.1 hat.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have h_app_b : pv1StrSpan (PV1Term.app bitLenFunc fun _ => zeroTerm).toFunc =
          pv1StrSpan (bitLenTerm (zeroTerm (ctx := ctx))).toFunc := rfl
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hW1
      have hm1 := Nat.le_max_left (pv1StrSpan (bitLenTerm (zeroTerm (ctx := ctx))).toFunc)
        (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan (bitLenTerm (zeroTerm (ctx := ctx))).toFunc)
        (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hsp_b : 1 + max (pv1StrSpan bitLenFunc)
          (finMaxNat fun _ : Fin 1 => pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) ≤
          pv1StrSpan (bitLenTerm (zeroTerm (ctx := ctx))).toFunc := Nat.le_refl _
      have hle_b := Nat.le_max_left (pv1StrSpan bitLenFunc)
        (finMaxNat fun _ : Fin 1 => pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (zeroTerm (ctx := ctx)).toFunc) 0
      refine v1_pv1Eval_app_elim bitLenFunc (fun _ => zeroTerm) sMap W₁ nB (sB + 2) W₂
        hat.1 (Or.inr (by rw [h_app_b]; omega)) List.mem_cons_self fun mid hm _ => ?_
      have hm0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm 0)
      refine v1_cut1L (.s0 (binZeroForm (mid 0) nB))
        (v1_pv1Eval_zeroTerm_s0 sMap (mid 0) nB (sB + 3)
          (fun i => (hat.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (Or.inr (by omega))
          (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => zeroTerm) 0))) ?_
      refine v1_cut1L (.s0 (binZeroForm W₂ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap W₂ nB (sB + 2) hat.2.1 (Or.inr (by omega))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))))) ?_
      refine v1_cut1L (.s0 (binZeroForm W₁ nB))
        (v1_pv1Eval_bitLenFunc_zero mid W₁ nB (sB + 3) nB hp
          (Or.inr (by omega)) (Or.inr (by omega))
          (List.Mem.tail _ List.mem_cons_self) (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) ?_
      exact v1_s0_from_ctx (pre := [binZeroForm W₁ nB, binZeroForm W₂ nB])
        (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have hz1 := hall _ List.mem_cons_self
          have hz2 := hall _ (List.Mem.tail _ List.mem_cons_self)
          rw [sat_binZeroForm, decide_eq_true_eq] at hz1 hz2
          rw [sat_binEqForm, decide_eq_true_eq, hz1, hz2]
  | bitLenMono t₁ t₂ =>
      refine v1_rsuv_impl_intro (.le t₁ t₂) (.le (bitLenTerm t₁) (bitLenTerm t₂)) sMap nB sB hp hs ?_
      have hat1 := atom_hsMap_of_span (t₁ := t₁) (t₂ := t₂) (span_hsMap_mono hs (Nat.le_max_left _ _))
      have hat2 := atom_hsMap_of_span (t₁ := bitLenTerm t₁) (t₂ := bitLenTerm t₂)
        (span_hsMap_mono hs (Nat.le_max_right _ _))
      dsimp only [rsuvBussAux]
      refine v1_rsuvAtom_elim true true t₁ t₂ sMap nB sB 0 hat1.2.2.1 hat1.2.2.2
        fun U₁ U₂ hU1 hU12 _ _ => ?_
      refine v1_rsuvAtom_intro true true (bitLenTerm t₁) (bitLenTerm t₂) sMap nB sB U₂
        hp hat2.1 hat2.2.1 hat2.2.2.1 hat2.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      simp only [↓reduceIte]
      have h_app_b1 : pv1StrSpan (PV1Term.app bitLenFunc fun _ => t₁).toFunc =
          pv1StrSpan (bitLenTerm t₁).toFunc := rfl
      have h_app_b2 : pv1StrSpan (PV1Term.app bitLenFunc fun _ => t₂).toFunc =
          pv1StrSpan (bitLenTerm t₂).toFunc := rfl
      have hU1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hU1
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right U₂ _) hW1
      have hm_u1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_u2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm_w1 := Nat.le_max_left (pv1StrSpan (bitLenTerm t₁).toFunc) (pv1StrSpan (bitLenTerm t₂).toFunc)
      have hm_w2 := Nat.le_max_right (pv1StrSpan (bitLenTerm t₁).toFunc) (pv1StrSpan (bitLenTerm t₂).toFunc)
      have hsp_b1 : 1 + max (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t₁.toFunc) ≤
          pv1StrSpan (bitLenTerm t₁).toFunc := Nat.le_refl _
      have hsp_b2 : 1 + max (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t₂.toFunc) ≤
          pv1StrSpan (bitLenTerm t₂).toFunc := Nat.le_refl _
      have hle_b := Nat.le_max_left (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t₁.toFunc)
      have hle_b2 := Nat.le_max_left (pv1StrSpan bitLenFunc) (finMaxNat fun _ : Fin 1 => pv1StrSpan t₂.toFunc)
      have hle_t1 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t₁.toFunc) 0
      have hle_t2 := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t₂.toFunc) 0
      refine v1_pv1Eval_app_elim bitLenFunc (fun _ => t₁) sMap W₁ nB (sB + 2) W₂
        hat2.1 (Or.inr (by rw [h_app_b1]; omega)) List.mem_cons_self fun mid₁ hm₁ _ => ?_
      have hm₁0 := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) (hm₁ 0)
      refine v1_pv1Eval_app_elim bitLenFunc (fun _ => t₂) sMap W₂ nB (sB + 2) (mid₁ 0)
        hat2.2.1 (Or.inr (by rw [h_app_b2]; omega))
        (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)))
        fun mid₂ hm₂ _ => ?_
      have hm₂0 := Nat.lt_of_le_of_lt (Nat.le_max_right (mid₁ 0) _) (hm₂ 0)
      refine v1_cut1L (.s0 (binEqForm (mid₁ 0) U₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ mem_ca1 (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t₁) 0)))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ mem_ca2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₁ sMap (mid₁ 0) U₁ nB (sB + 3) nB (sB + 2) 0 hp hp
            (fun i => (hat2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)) hat1.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm (mid₂ 0) U₂ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => t₂) 0)))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (mem_ca2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self))))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t₂ sMap (mid₂ 0) U₂ nB (sB + 3) nB (sB + 2) 0 hp hp
            (fun i => (hat2.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)) hat1.2.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binLeForm (mid₁ 0) (mid₂ 0) nB))
        (v1_s0_from_ctx (pre := [binEqForm (mid₂ 0) U₂ 0, binEqForm (mid₁ 0) U₁ 0, binLeForm U₁ U₂ nB])
          (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
              (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _
                (mem_ca2 (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
                fun m0 => False.elim (List.not_mem_nil m0))
          fun ρ σ hall => by
            have he2 := hall _ List.mem_cons_self
            have he1 := hall _ (List.Mem.tail _ List.mem_cons_self)
            have hle := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            rw [sat_binEqForm, decide_eq_true_eq] at he1 he2
            rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢; omega) ?_
      exact v1_pv1Eval_bitLenFunc_mono mid₁ mid₂ W₁ W₂ nB (sB + 3) nB (sB + 3) nB hp hp
        (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega))
        List.mem_cons_self
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (mem_ca1 List.mem_cons_self))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
  | binaryCases t =>
      dsimp only [rsuvBussAux, ↓reduceIte]
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq t zeroTerm) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_left _ _)
      have hs23 : ∀ i, sMap i < sB ∨
          sB + rsuvStrSpan (.disj (.eq t (s0Term (halfTerm t))) (.eq t (s1Term (halfTerm t)))) ≤ sMap i :=
        span_hsMap_mono hs (Nat.le_max_right _ _)
      have hs2 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq t (s0Term (halfTerm t))) ≤ sMap i :=
        span_hsMap_mono hs23 (Nat.le_max_left _ _)
      have hs3 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan (.eq t (s1Term (halfTerm t))) ≤ sMap i :=
        span_hsMap_mono hs23 (Nat.le_max_right _ _)
      have hat1 := atom_hsMap_of_span (t₁ := t) (t₂ := zeroTerm) hs1
      have hat2 := atom_hsMap_of_span (t₁ := t) (t₂ := s0Term (halfTerm t)) hs2
      have hat3 := atom_hsMap_of_span (t₁ := t) (t₂ := s1Term (halfTerm t)) hs3
      refine .orR (v1_wSwapR (.orR ?_))
      refine v1_rsuvAtom_intro true false t (s0Term (halfTerm t)) sMap nB sB 0
        hp hat2.1 hat2.2.1 hat2.2.2.1 hat2.2.2.2 fun V₁ V₂ hV1 hV12 _ _ => ?_
      refine v1_wSwapR ?_
      refine v1_rsuvAtom_intro true false t (s1Term (halfTerm t)) sMap nB sB V₂
        hp hat3.1 hat3.2.1 hat3.2.2.1 hat3.2.2.2 fun W₁ W₂ hW1 hW12 _ _ => ?_
      refine .weaken (fun _ m => m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m2 => (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m3 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m3))) ?_
      refine v1_rsuvAtom_intro true false t zeroTerm sMap nB sB W₂
        hp hat1.1 hat1.2.1 hat1.2.2.1 hat1.2.2.2 fun U₁ U₂ hU1 hU12 _ _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have h_app_s0 : pv1StrSpan (PV1Term.app .s0 fun _ => halfTerm t).toFunc =
          pv1StrSpan (s0Term (halfTerm t)).toFunc := rfl
      have h_app_s1 : pv1StrSpan (PV1Term.app .s1 fun _ => halfTerm t).toFunc =
          pv1StrSpan (s1Term (halfTerm t)).toFunc := rfl
      have h_app_hx : pv1StrSpan (PV1Term.app .half fun _ => t).toFunc =
          pv1StrSpan (halfTerm t).toFunc := rfl
      have hV1' := Nat.lt_of_le_of_lt (Nat.le_max_right 0 _) hV1
      have hW1_f := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW1
      have hW1' := Nat.lt_of_le_of_lt (Nat.le_max_right V₂ _) hW1
      have hU1_f := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hU1
      have hU1' := Nat.lt_of_le_of_lt (Nat.le_max_right W₂ _) hU1
      have hm11 := Nat.le_max_left (pv1StrSpan t.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hm12 := Nat.le_max_right (pv1StrSpan t.toFunc) (pv1StrSpan (zeroTerm (ctx := ctx)).toFunc)
      have hm21 := Nat.le_max_left (pv1StrSpan t.toFunc) (pv1StrSpan (s0Term (halfTerm t)).toFunc)
      have hm22 := Nat.le_max_right (pv1StrSpan t.toFunc) (pv1StrSpan (s0Term (halfTerm t)).toFunc)
      have hm31 := Nat.le_max_left (pv1StrSpan t.toFunc) (pv1StrSpan (s1Term (halfTerm t)).toFunc)
      have hm32 := Nat.le_max_right (pv1StrSpan t.toFunc) (pv1StrSpan (s1Term (halfTerm t)).toFunc)
      have hsp_s0 : 1 + max (pv1StrSpan (PV1Func.s0 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan (halfTerm t).toFunc) ≤
          pv1StrSpan (s0Term (halfTerm t)).toFunc := Nat.le_refl _
      have hsp_s1 : 1 + max (pv1StrSpan (PV1Func.s1 (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan (halfTerm t).toFunc) ≤
          pv1StrSpan (s1Term (halfTerm t)).toFunc := Nat.le_refl _
      have hsp_hx : 1 + max (pv1StrSpan (PV1Func.half (b := false)))
          (finMaxNat fun _ : Fin 1 => pv1StrSpan t.toFunc) ≤ pv1StrSpan (halfTerm t).toFunc :=
        Nat.le_refl _
      have hle_hx := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan (halfTerm t).toFunc) 0
      have hle_t := le_finMaxNat (fun _ : Fin 1 => pv1StrSpan t.toFunc) 0
      refine v1_cut1L (.s0 (binZeroForm U₂ nB))
        (v1_pv1Eval_zeroTerm_s0 sMap U₂ nB (sB + 2) hat1.2.1 (Or.inr (by omega))
          (List.Mem.tail _ List.mem_cons_self)) ?_
      refine v1_pv1Eval_app_elim .s0 (fun _ => halfTerm t) sMap V₂ nB (sB + 2) U₂
        hat2.2.1 (Or.inr (by rw [h_app_s0]; omega))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
        fun midS hmS _ => ?_
      have hmS_f := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hmS 0)
      have hmS0 := Nat.lt_of_le_of_lt (Nat.le_max_right U₂ _) (hmS 0)
      refine v1_pv1Eval_app_elim .half (fun _ => t) sMap (midS 0) nB (sB + 3) (midS 0)
        (fun i => (hat2.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (Or.inr (by rw [h_app_hx]; omega))
        (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => halfTerm t) 0))
        fun midSH hmSH _ => ?_
      have hmSH_f := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hmSH 0)
      have hmSH0 := Nat.lt_of_le_of_lt (Nat.le_max_right (midS 0) _) (hmSH 0)
      refine v1_pv1Eval_app_elim .s1 (fun _ => halfTerm t) sMap W₂ nB (sB + 2) (midSH 0)
        hat3.2.1 (Or.inr (by rw [h_app_s1]; omega))
        (mem_ca2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self)))))
        fun midP hmP _ => ?_
      have hmP_f := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hmP 0)
      have hmP0 := Nat.lt_of_le_of_lt (Nat.le_max_right (midSH 0) _) (hmP 0)
      refine v1_pv1Eval_app_elim .half (fun _ => t) sMap (midP 0) nB (sB + 3) (midP 0)
        (fun i => (hat3.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (Or.inr (by rw [h_app_hx]; omega))
        (List.Mem.tail _ (mem_app_arg (args := fun _ : Fin 1 => halfTerm t) 0))
        fun midPH hmPH _ => ?_
      have hmPH0 := Nat.lt_of_le_of_lt (Nat.le_max_right (midP 0) _) (hmPH 0)
      refine v1_cut1L (.s0 (binEqForm U₁ V₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ mem_ca4 (List.Mem.tail _ List.mem_cons_self))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ mem_ca4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self))))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap U₁ V₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.1 (Or.inr (by omega)) hat2.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm U₁ W₁ 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (mem_ca4 (List.Mem.tail _ List.mem_cons_self)))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (mem_ca4 (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ List.mem_cons_self)))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap U₁ W₁ nB (sB + 2) nB (sB + 2) 0 hp hp
            hat1.1 (Or.inr (by omega)) hat3.1 (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm U₁ (midSH 0) 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_ca4 (List.Mem.tail _ List.mem_cons_self))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (mem_ca2 (List.Mem.tail _
                (mem_app_arg (args := fun _ : Fin 1 => t) (sN := sB + 3) 0)))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap U₁ (midSH 0) nB (sB + 2) nB (sB + 4) 0 hp hp
            hat1.1 (Or.inr (by omega))
            (fun i => (hat2.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)))) ?_
      refine v1_cut1L (.s0 (binEqForm (midSH 0) (midPH 0) 0))
        (V1SOProof.weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (mem_ca2 (List.Mem.tail _
              (mem_app_arg (args := fun _ : Fin 1 => t) (sN := sB + 3) 0))))))
            fun m1 => (List.mem_cons.mp m1).elim
              (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (mem_app_arg (args := fun _ : Fin 1 => t) (sN := sB + 3) 0)))))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_pv1Term_unique t sMap (midSH 0) (midPH 0) nB (sB + 4) nB (sB + 4) 0 hp hp
            (fun i => (hat2.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega))
            (fun i => (hat3.2.1 i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            (Or.inr (by omega)))) ?_
      exact v1_s0_valid_from_ctx
        (pre := [binEqForm (midSH 0) (midPH 0) 0, binEqForm U₁ (midSH 0) 0,
          binEqForm U₁ W₁ 0, binEqForm U₁ V₁ 0,
          codeEqOutForm midPH (.half (.cvar 0)) (midP 0) nB,
          codeEqOutForm midP (.s1 (.cvar 0)) W₂ nB,
          codeEqOutForm midSH (.half (.cvar 0)) (midS 0) nB,
          codeEqOutForm midS (.s0 (.cvar 0)) V₂ nB,
          binZeroForm U₂ nB])
        (post := [binEqForm U₁ U₂ nB, binEqForm W₁ W₂ nB, binEqForm V₁ V₂ nB])
        (fun g mg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (mem_ca1 List.mem_cons_self))))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (mem_ca2 List.mem_cons_self))))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (mem_ca3 List.mem_cons_self))))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (mem_ca4 List.mem_cons_self)))))
        (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
            (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
              fun m0 => False.elim (List.not_mem_nil m0))
        fun ρ σ hall => by
          have hsh := hall _ List.mem_cons_self
          have hu_sh := hall _ (List.Mem.tail _ List.mem_cons_self)
          have huw := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          have huv := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          have hph := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            List.mem_cons_self))))
          have hp1 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self)))))
          have hhs := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
          have hs0 := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
          have hz := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
          rw [sat_binEqForm, decide_eq_true_eq] at hsh hu_sh huw huv
          rw [sat_binZeroForm, decide_eq_true_eq] at hz
          rw [sat_codeEqOutForm_pub _ _ _ _ _ _ hp, decide_eq_true_eq] at hph hp1 hhs hs0
          dsimp only [S11Code.eval] at hph hp1 hhs hs0
          by_cases hzero : binWordToNat (σ U₁) = 0
          · exact ⟨_, List.mem_cons_self, by rw [sat_binEqForm, decide_eq_true_eq]; omega⟩
          · by_cases heven : binWordToNat (σ U₁) % 2 = 0
            · exact ⟨_, List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),
                by rw [sat_binEqForm, decide_eq_true_eq]; omega⟩
            · exact ⟨_, List.Mem.tail _ List.mem_cons_self,
                by rw [sat_binEqForm, decide_eq_true_eq]; omega⟩


end PNP.RSUVIsomorphism
