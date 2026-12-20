/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25NoFaultBigOCore

/-!
# Witness Construction, Contrapositive Equivalence, and Characterization

This module formalizes Sections 8, 9, and the main characterizations (`Theorem 5.4`,
`Theorem 5.3`, and `Theorem 5.1`) of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Faulty Factorization Trees Induce Tractable Witnesses (Section 1 / Paper Section 8):**
   - `prop8_1_of_hasFault` and `prop8_1_fault_tractable_witness` (`(4) -> (3)`): maps any faulty
     height-bounded word factorization tree bottom-up along the fault spine via `stab`, left/right
     `barM_{A,B}` products, and `flat` to an `IsTractableWitness`.
2. **Finite Path Cycle Decomposition (Section 2):**
   - `MatEdge`, `EdgeChain`, `pathNodes`, `cycle_decomp_of_not_noDup`, `cycle_edges_p_le_one`,
     `path_cycle_decomp_bound_zero`, and `path_cycle_decomp_bound_flat`.
3. **Witness Implies Non-Big-O (Section 3 / Paper Section 9):**
   - `prop9_1_inMAsymAB` and `prop9_1_witness_not_bigO` (`(2) -> (1)`), incorporating the
     nonempty-exponent guard `K_s = (s + 1) * (Theta * |Q_B| + 1) >= 1` (`y = 1` stabilisation),
     the `Theta'_s = max 1 Theta_s` guard with iterated simple-cycle decomposition (`flat`), and
     the `Mat.flat_le_stab` bridge when `y = infty` under `stab`.
4. **Main Characterization Theorems (Section 4 / Paper Theorems 5.4, 5.3, 5.1):**
   - `thm5_4_equivalences`, `thm5_3_tractable_iff`, `thm5_1_witness_iff`, and unrestricted
     `thm5_1_unrestricted_bigO` via `prop3_3_totalize` and `prop3_3_det`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Faulty Trees Induce Tractable Witnesses (`Proposition 8.1`) -/

private def nmaxNat : NMax -> Nat
  | .negInf => 0
  | .fin n => n

private theorem le_finMax_nat_local {n : Nat} (f : Fin n -> Nat) (i : Fin n) :
    f i <= finMax n 0 Nat.max f := by
  have go : forall (k : Nat) (hk : k <= n) (j : Fin n), j.val < k ->
      f j <= finFoldAux 0 (fun t acc => Nat.max acc (f t)) k hk := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj; simp only [finFoldAux]
      by_cases hjk : j.val = k
      . have heq : j = Fin.mk k hk := Fin.ext hjk; rw [heq]; exact Nat.le_max_right _ _
      . exact Nat.le_trans (ih (Nat.le_of_succ_le hk) j (by omega)) (Nat.le_max_left _ _)
  exact go n (Nat.le_refl n) i i.isLt

private theorem exists_eq_finMax_nat_local {n : Nat} (hn : 0 < n) (f : Fin n -> Nat) :
    exists i : Fin n, finMax n 0 Nat.max f = f i := by
  have go : forall (k : Nat) (hk : k <= n), 0 < k ->
      exists i : Fin n, i.val < k /\
        finFoldAux 0 (fun j acc => Nat.max acc (f j)) k hk = f i := by
    intro k; induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _; simp only [finFoldAux]
      cases k with
      | zero =>
        simp only [finFoldAux]
        exact Exists.intro (Fin.mk 0 hk) (And.intro (Nat.lt_succ_self 0) (Nat.zero_max _))
      | succ k' =>
        cases ih (Nat.le_of_succ_le hk) (Nat.succ_pos k') with | intro j hj =>
        rw [hj.2]
        by_cases hle : f j <= f (Fin.mk (k' + 1) hk)
        . exact Exists.intro (Fin.mk (k' + 1) hk) (And.intro (Nat.lt_succ_self _) (Nat.max_eq_right hle))
        . exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1)
            (Nat.max_eq_left (Nat.le_of_not_le hle)))
  cases go n (Nat.le_refl n) hn with | intro i hi => exact Exists.intro i hi.2

private theorem omega_ofBar_le_one_local (x : OmegaBar) : Omega.le (Omega.ofBar x) .one := by
  cases x <;> trivial

private theorem omega_add2_le_one {a b : Omega}
    (ha : Omega.le a .one) (hb : Omega.le b .one) :
    Omega.le (Omega.add a b) .one := by
  cases a <;> cases b <;> simp_all [Omega.le, Omega.add]

private theorem omega_add3_le_one {a b c : Omega}
    (ha : Omega.le a .one) (hb : Omega.le b .one) (hc : Omega.le c .one) :
    Omega.le (Omega.add (Omega.add a b) c) .one :=
  omega_add2_le_one (omega_add2_le_one ha hb) hc

private theorem omega_bar_eq_negInf_iff (x : Omega) : Omega.bar x = OmegaBar.negInf <-> x = Omega.negInf := by
  cases x with
  | negInf => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | zero => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | one => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | infty => exact Iff.intro (fun h => by cases h) (fun h => by cases h)

private theorem omegaBar_ne_negInf_of_omega_ne {x : Omega} (hx : Not (x = Omega.negInf)) :
    Not (Omega.bar x = OmegaBar.negInf) :=
  fun h => hx ((omega_bar_eq_negInf_iff x).mp h)

private theorem omega_ne_negInf_of_bar_ne {x : Omega} (hx : Not (Omega.bar x = OmegaBar.negInf)) :
    Not (x = Omega.negInf) :=
  fun h => hx (by rw [h]; rfl)

private theorem omegaBar_idem_mul_ne_negInf {d : Nat} {M : Mat OmegaBar d d}
    (hid : Mat.IsIdempotent M) {a b c : Fin d}
    (hab : Not (M a b = OmegaBar.negInf)) (hbc : Not (M b c = OmegaBar.negInf)) :
    Not (M a c = OmegaBar.negInf) := by
  intro h0
  have hle := Mat.add_le_mul srOmegaBar M M a b c
  rw [hid, h0] at hle
  cases ha : M a b with
  | negInf => exact hab ha
  | zero | one =>
    cases hb : M b c with
    | negInf => exact hbc hb
    | zero | one => rw [ha, hb] at hle; cases hle

private theorem le_nat_max_left (a b : Nat) : a <= Nat.max a b := Nat.le_max_left a b
private theorem le_nat_max_right (a b : Nat) : b <= Nat.max a b := Nat.le_max_right a b
private theorem omegaBar_add_eq {a1 b1 a2 b2 : OmegaBar} (ha : a1 = a2) (hb : b1 = b2) :
    a1.add b1 = a2.add b2 := by rw [ha, hb]

private theorem wordTreeHeight_le_listMax {sigmaSize qASize : Nat}
    {c : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hm : MemL c cs) : wordTreeHeight c <= wordTreeListMaxHeight cs := by
  induction cs with
  | nil => cases hm
  | cons d ds ih =>
    dsimp only [wordTreeListMaxHeight]
    cases List.mem_cons.mp hm with
    | inl h => rw [h]; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem wordTreeHeight_mem_le {sigmaSize qASize : Nat}
    {m c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hm : MemL m (c1 :: c2 :: cs)) :
    wordTreeHeight m + 1 <= wordTreeHeight (.idem c0 c1 c2 cs) := by
  dsimp only [wordTreeHeight]; apply Nat.succ_le_succ
  cases List.mem_cons.mp hm with
  | inl h1 => rw [h1]; exact Nat.le_trans (le_nat_max_left _ _) (le_nat_max_right _ _)
  | inr h23 =>
    cases List.mem_cons.mp h23 with
    | inl h2 =>
      rw [h2]; exact Nat.le_trans (le_nat_max_left _ _) (Nat.le_trans (le_nat_max_right _ _) (le_nat_max_right _ _))
    | inr h3 =>
      exact Nat.le_trans (wordTreeHeight_le_listMax h3)
        (Nat.le_trans (le_nat_max_right _ _) (Nat.le_trans (le_nat_max_right _ _) (le_nat_max_right _ _)))

private theorem mat_stab_ofBar_le_one_of_contrib {qBSize : Nat}
    (M : Mat OmegaBar qBSize qBSize) (C : ContribMatrix qBSize) (i j : Fin qBSize)
    (hzero : forall l k : Fin qBSize, contribIdemMid M C l k = true -> M l k = OmegaBar.zero)
    (hij : C i j = true) :
    Omega.le (Mat.stab (Mat.ofBar M) i j) .one := by
  dsimp only [Mat.stab]
  refine Mat.mul_le_entry srOmega _ (Mat.ofBar M) i j .one (fun k => ?_)
  by_cases hkj : M k j = OmegaBar.negInf
  . change Omega.le (Omega.add _ (Omega.ofBar (M k j))) .one
    rw [hkj]; cases Mat.mul srOmega (Mat.ofBar M)
      (fun a b => if a = b then Omega.stab (Mat.ofBar M a a) else Mat.ofBar M a b) i k <;> trivial
  . refine omega_add2_le_one (Mat.mul_le_entry srOmega (Mat.ofBar M) _ i k .one (fun l => ?_))
      (omega_ofBar_le_one_local _)
    by_cases hil : M i l = OmegaBar.negInf
    . change Omega.le (Omega.add (Omega.ofBar (M i l)) _) .one
      rw [hil]; trivial
    . by_cases hlk : l = k
      . subst hlk
        rw [ite_eq_left rfl]
        cases hll : M l l with
        | negInf =>
          have h0 : Mat.ofBar M l l = Omega.negInf := by dsimp only [Mat.ofBar]; rw [hll]; rfl
          change srOmega.le (srOmega.add (Mat.ofBar M i l) (Omega.stab (Mat.ofBar M l l))) .one
          rw [h0]; cases Mat.ofBar M i l <;> trivial
        | zero =>
          have h0 : Omega.stab (Mat.ofBar M l l) = Omega.zero := by
            dsimp only [Mat.ofBar]; rw [hll]; rfl
          change srOmega.le (srOmega.add (Mat.ofBar M i l) (Omega.stab (Mat.ofBar M l l))) .one
          rw [h0]
          exact omega_add2_le_one (omega_ofBar_le_one_local _) (by trivial)
        | one =>
          exfalso
          have hmid : contribIdemMid M C l l = true :=
            (mem_contribIdemMid_iff M C l l).mpr (Exists.intro i (Exists.intro j
              (And.intro hij (And.intro hil (And.intro hkj
                (And.intro (by rw [hll]; intro h; cases h) (by rw [hll]; intro h; cases h)))))))
          have hz := hzero l l hmid
          rw [hz] at hll; cases hll
      . rw [ite_eq_right hlk]
        exact omega_add2_le_one (omega_ofBar_le_one_local _) (omega_ofBar_le_one_local _)

private theorem mat_mul_ofBar_le_one_left {qBSize : Nat}
    {Ml : Mat Omega qBSize qBSize} {ML MR : Mat OmegaBar qBSize qBSize}
    (C : ContribMatrix qBSize) (hbar : Mat.bar Ml = ML)
    (hle : forall i l : Fin qBSize, contribBinLeft ML MR C i l = true -> Omega.le (Ml i l) .one)
    {i j : Fin qBSize} (hij : C i j = true) :
    Omega.le (Mat.mul srOmega Ml (Mat.ofBar MR) i j) .one := by
  refine Mat.mul_le_entry srOmega Ml (Mat.ofBar MR) i j .one (fun l => ?_)
  by_cases hmr : MR l j = OmegaBar.negInf
  . change Omega.le (Omega.add (Ml i l) (Omega.ofBar (MR l j))) .one
    rw [hmr]; cases Ml i l <;> trivial
  . by_cases hml : ML i l = OmegaBar.negInf
    . have hml' : Ml i l = Omega.negInf := by
        apply (omega_bar_eq_negInf_iff (Ml i l)).mp
        change Mat.bar Ml i l = OmegaBar.negInf
        rw [hbar]; exact hml
      change Omega.le (Omega.add (Ml i l) _) .one
      rw [hml']; trivial
    . have hc := (mem_contribBinLeft_iff ML MR C i l).mpr (Exists.intro j (And.intro hij (And.intro hml hmr)))
      exact omega_add2_le_one (hle i l hc) (omega_ofBar_le_one_local _)

private theorem mat_mul_ofBar_le_one_right {qBSize : Nat}
    {Mr : Mat Omega qBSize qBSize} {ML MR : Mat OmegaBar qBSize qBSize}
    (C : ContribMatrix qBSize) (hbar : Mat.bar Mr = MR)
    (hle : forall l j : Fin qBSize, contribBinRight ML MR C l j = true -> Omega.le (Mr l j) .one)
    {i j : Fin qBSize} (hij : C i j = true) :
    Omega.le (Mat.mul srOmega (Mat.ofBar ML) Mr i j) .one := by
  refine Mat.mul_le_entry srOmega (Mat.ofBar ML) Mr i j .one (fun l => ?_)
  by_cases hml : ML i l = OmegaBar.negInf
  . change Omega.le (Omega.add (Omega.ofBar (ML i l)) (Mr l j)) .one
    rw [hml]; trivial
  . by_cases hmr : MR l j = OmegaBar.negInf
    . have hmr' : Mr l j = Omega.negInf := by
        apply (omega_bar_eq_negInf_iff (Mr l j)).mp
        change Mat.bar Mr l j = OmegaBar.negInf
        rw [hbar]; exact hmr
      change Omega.le (Omega.add (Omega.ofBar (ML i l)) (Mr l j)) .one
      rw [hmr']; cases ML i l <;> trivial
    . have hc := (mem_contribBinRight_iff ML MR C l j).mpr (Exists.intro i (And.intro hij (And.intro hml hmr)))
      exact omega_add2_le_one (omega_ofBar_le_one_local _) (hle l j hc)

private theorem mat_flat_le_one_of_contrib {qBSize : Nat}
    {M : Mat Omega qBSize qBSize} {M0 : Mat OmegaBar qBSize qBSize}
    (C : ContribMatrix qBSize) (hbar : Mat.bar M = M0) (hid : Mat.IsIdempotent M0)
    (hle : forall a b : Fin qBSize, contribIdemMid M0 C a b = true -> Omega.le (M a b) .one)
    {i j : Fin qBSize} (hij : C i j = true) :
    Omega.le (Mat.flat M i j) .one := by
  dsimp only [Mat.flat]
  rw [hbar]
  refine Mat.mul_le_entry srOmega _ (Mat.ofBar M0) i j .one (fun k => ?_)
  by_cases hkj : M0 k j = OmegaBar.negInf
  . change Omega.le (Omega.add _ (Omega.ofBar (M0 k j))) .one
    rw [hkj]; cases Mat.mul srOmega (Mat.ofBar M0)
      (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) i k <;> trivial
  . refine omega_add2_le_one (Mat.mul_le_entry srOmega (Mat.ofBar M0) _ i k .one (fun l => ?_))
      (omega_ofBar_le_one_local _)
    by_cases hil : M0 i l = OmegaBar.negInf
    . change Omega.le (Omega.add (Omega.ofBar (M0 i l)) _) .one
      rw [hil]; trivial
    . by_cases hlk : l = k
      . subst hlk
        dsimp only [Mat.bracketDiag]
        rw [ite_eq_left rfl]
        refine omega_add2_le_one (omega_ofBar_le_one_local _) ?_
        refine Mat.mul_le_entry srOmega (Mat.mul srOmega M M) M l l .one (fun b => ?_)
        by_cases hbl : M b l = Omega.negInf
        . change Omega.le (Omega.add _ (M b l)) .one
          rw [hbl]; cases Mat.mul srOmega M M l b <;> trivial
        . by_cases hmm : Mat.mul srOmega M M l b = Omega.negInf
          . change Omega.le (Omega.add (Mat.mul srOmega M M l b) (M b l)) .one
            rw [hmm]; trivial
          . cases Mat.exists_eq_mul srOmega l.pos M M l b with | intro a ha =>
            change Mat.mul srOmega M M l b = Omega.add (M l a) (M a b) at ha
            have hne_mm : Not (Omega.add (M l a) (M a b) = Omega.negInf) := by rw [<- ha]; exact hmm
            have hla : Not (M l a = Omega.negInf) := fun h0 => hne_mm (by rw [h0]; rfl)
            have hab : Not (M a b = Omega.negInf) := fun h0 => hne_mm (by rw [h0]; cases M l a <;> rfl)
            have h0la : Not (M0 l a = OmegaBar.negInf) := by rw [<- hbar]; exact omegaBar_ne_negInf_of_omega_ne hla
            have h0ab : Not (M0 a b = OmegaBar.negInf) := by rw [<- hbar]; exact omegaBar_ne_negInf_of_omega_ne hab
            have h0bl : Not (M0 b l = OmegaBar.negInf) := by rw [<- hbar]; exact omegaBar_ne_negInf_of_omega_ne hbl
            have h0al := omegaBar_idem_mul_ne_negInf hid h0ab h0bl
            have h0lb := omegaBar_idem_mul_ne_negInf hid h0la h0ab
            have h0ba := omegaBar_idem_mul_ne_negInf hid h0bl h0la
            have h0ia := omegaBar_idem_mul_ne_negInf hid hil h0la
            have h0ib := omegaBar_idem_mul_ne_negInf hid hil h0lb
            have h0aj := omegaBar_idem_mul_ne_negInf hid h0al hkj
            have h0bj := omegaBar_idem_mul_ne_negInf hid h0bl hkj
            have hc_la : contribIdemMid M0 C l a = true :=
              (mem_contribIdemMid_iff M0 C l a).mpr (Exists.intro i (Exists.intro j
                (And.intro hij (And.intro hil (And.intro h0aj (And.intro h0la h0al))))))
            have hc_ab : contribIdemMid M0 C a b = true :=
              (mem_contribIdemMid_iff M0 C a b).mpr (Exists.intro i (Exists.intro j
                (And.intro hij (And.intro h0ia (And.intro h0bj (And.intro h0ab h0ba))))))
            have hc_bl : contribIdemMid M0 C b l = true :=
              (mem_contribIdemMid_iff M0 C b l).mpr (Exists.intro i (Exists.intro j
                (And.intro hij (And.intro h0ib (And.intro hkj (And.intro h0bl h0lb))))))
            change Omega.le (Omega.add (Mat.mul srOmega M M l b) (M b l)) .one
            rw [ha]
            exact omega_add3_le_one (hle l a hc_la) (hle a b hc_ab) (hle b l hc_bl)
      . dsimp only [Mat.bracketDiag]
        rw [ite_eq_right hlk]
        exact omega_add2_le_one (omega_ofBar_le_one_local _) (omega_ofBar_le_one_local _)

private theorem validWordFactTree_idem_info {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hv : ValidWordFactTree A B (.idem c0 c1 c2 cs)) :
    wordTreeAlpha B (.idem c0 c1 c2 cs) = wordTreeAlpha B c0 /\
    wordTreeSrc (.idem c0 c1 c2 cs) = wordTreeSrc c0 /\
    wordTreeDst (.idem c0 c1 c2 cs) = wordTreeSrc c0 /\
    wordTreeDst c0 = wordTreeSrc c0 /\
    (wordTreeAlpha B c0).IsIdempotent /\
    forall c, MemL c (c0 :: c1 :: c2 :: cs) ->
      ValidWordFactTree A B c /\
      wordTreeAlpha B c = wordTreeAlpha B c0 /\
      wordTreeSrc c = wordTreeSrc c0 /\
      wordTreeDst c = wordTreeSrc c0 := by
  have ha_idem := validWordFactTree_alpha_eq hv
  cases hv with | idem hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs =>
  have hc0_eq := validWordFactTree_alpha_eq hvc0
  have hid' := hid
  dsimp only [SemigroupElem.IsIdempotent] at hid'
  rw [hc0_eq] at hid'
  dsimp only [SemigroupElem.mul] at hid'
  by_cases hpq : wordTreeDst c0 = wordTreeSrc c0
  . rw [ite_eq_left hpq] at hid'
    have hchild : forall c, MemL c (c0 :: c1 :: c2 :: cs) ->
        ValidWordFactTree A B c /\ wordTreeAlpha B c = wordTreeAlpha B c0 /\
        wordTreeSrc c = wordTreeSrc c0 /\ wordTreeDst c = wordTreeSrc c0 := by
      intro c hm
      have hvc : ValidWordFactTree A B c := by
        cases List.mem_cons.mp hm with
        | inl h0 => rw [h0]; exact hvc0
        | inr hm1 => cases List.mem_cons.mp hm1 with
          | inl h1 => rw [h1]; exact hvc1
          | inr hm2 => cases List.mem_cons.mp hm2 with
            | inl h2 => rw [h2]; exact hvc2
            | inr h3 => exact hvcs c h3
      have hac : wordTreeAlpha B c = wordTreeAlpha B c0 := by
        cases List.mem_cons.mp hm with
        | inl h0 => rw [h0]
        | inr hm1 => cases List.mem_cons.mp hm1 with
          | inl h1 => rw [h1]; exact hc1
          | inr hm2 => cases List.mem_cons.mp hm2 with
            | inl h2 => rw [h2]; exact hc2
            | inr h3 => exact hcs c h3
      have hce := (validWordFactTree_alpha_eq hvc).symm.trans (hac.trans hc0_eq)
      injection hce with hsrc _ hdst _
      exact And.intro hvc (And.intro hac (And.intro hsrc (hdst.trans hpq)))
    have halpha : wordTreeAlpha B (.idem c0 c1 c2 cs) = wordTreeAlpha B c0 := by
      have hlist : forall (e : SemigroupElem qASize qBSize OmegaBar), e.IsIdempotent ->
          forall (ds : List (WordFactTree sigmaSize qASize)),
          (forall d, MemL d ds -> wordTreeAlpha B d = e) ->
          wordTreeListAlpha B e ds = e := by
        intro e he ds hds; induction ds with
        | nil => rfl
        | cons d ds ih =>
          dsimp only [wordTreeListAlpha]; rw [hds d List.mem_cons_self, he]
          exact ih (fun d' hm' => hds d' (List.mem_cons_of_mem d hm'))
      dsimp only [wordTreeAlpha]
      rw [hc1, hid, hc2, hid]
      exact hlist (wordTreeAlpha B c0) hid cs hcs
    have hdst_eq : wordTreeDst (.idem c0 c1 c2 cs) = wordTreeSrc c0 := by
      have he := ha_idem.symm.trans (halpha.trans hc0_eq)
      injection he with _ _ hd _
      exact hd.trans hpq
    exact And.intro halpha (And.intro rfl (And.intro hdst_eq (And.intro hpq (And.intro hid hchild))))
  . rw [ite_eq_right hpq] at hid'; cases hid'

private theorem omega_infty_add_ofBar_fin (n : Nat) :
    Omega.add Omega.infty (Omega.ofBar (NMax.bar (.fin n))) = Omega.infty := by
  cases n <;> rfl

private theorem omega_ofBar_fin_add_infty (n : Nat) :
    Omega.add (Omega.ofBar (NMax.bar (.fin n))) Omega.infty = Omega.infty := by
  cases n <;> rfl

private theorem prop8_1_wrap_right {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize}
    {tl tr : WordFactTree sigmaSize qASize}
    (hvl : ValidWordFactTree A B tl) (hvr : ValidWordFactTree A B tr)
    {k : Nat} {gl : SemigroupElem qASize qBSize Omega} {Ml : Mat Omega qBSize qBSize}
    (hts : TractableShape A B k gl)
    (hbar : gl.bar = wordTreeAlpha B tl)
    (hgl : gl = .elem (wordTreeSrc tl) .infty (wordTreeDst tl) Ml)
    (hle : forall i l : Fin qBSize,
      contribBinLeft (wordTreeMat B tl) (wordTreeMat B tr) C i l = true -> Omega.le (Ml i l) .one)
    (hchain : wordTreeDst tl = wordTreeSrc tr) :
    TractableShape A B k (gl.mul srOmega (wordTreeAlpha B tr).ofBar) /\
    (gl.mul srOmega (wordTreeAlpha B tr).ofBar).bar = (wordTreeAlpha B tl).mul srOmegaBar (wordTreeAlpha B tr) /\
    exists M : Mat Omega qBSize qBSize,
      gl.mul srOmega (wordTreeAlpha B tr).ofBar = .elem (wordTreeSrc tl) .infty (wordTreeDst tr) M /\
      forall i j : Fin qBSize, C i j = true -> Omega.le (M i j) .one := by
  have her_in := validWordFactTree_alpha_inMBarAB hvr
  have hel_eq := validWordFactTree_alpha_eq hvl
  have her_eq := validWordFactTree_alpha_eq hvr
  refine And.intro (tractableShape_mulR hts her_in) (And.intro ?_ ?_)
  . rw [SemigroupElem.bar_mul, SemigroupElem.bar_ofBar, hbar]
  . have hg_eq : gl.mul srOmega (wordTreeAlpha B tr).ofBar = .elem (wordTreeSrc tl) .infty (wordTreeDst tr)
        (Mat.mul srOmega Ml (Mat.ofBar (wordTreeMat B tr))) := by
      rw [hgl, her_eq]; dsimp only [SemigroupElem.ofBar, SemigroupElem.mul]
      rw [ite_eq_left hchain]
      change SemigroupElem.elem (wordTreeSrc tl) (Omega.add .infty (Omega.ofBar (NMax.bar (.fin (wordTreeValA tr)))))
          (wordTreeDst tr) (Mat.mul srOmega Ml (Mat.ofBar (wordTreeMat B tr))) = _
      rw [omega_infty_add_ofBar_fin]
    have hbarM : Mat.bar Ml = wordTreeMat B tl := by
      have h1 : gl.bar = SemigroupElem.elem (wordTreeSrc tl) OmegaBar.one (wordTreeDst tl) (Mat.bar Ml) := by
        rw [hgl]; rfl
      have h2 := h1.symm.trans (hbar.trans hel_eq)
      injection h2
    exact Exists.intro _ (And.intro hg_eq (fun i j hij => mat_mul_ofBar_le_one_left C hbarM hle hij))

private theorem prop8_1_wrap_left {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize}
    {tl tr : WordFactTree sigmaSize qASize}
    (hvl : ValidWordFactTree A B tl) (hvr : ValidWordFactTree A B tr)
    {k : Nat} {gr : SemigroupElem qASize qBSize Omega} {Mr : Mat Omega qBSize qBSize}
    (hts : TractableShape A B k gr)
    (hbar : gr.bar = wordTreeAlpha B tr)
    (hgr : gr = .elem (wordTreeSrc tr) .infty (wordTreeDst tr) Mr)
    (hle : forall l j : Fin qBSize,
      contribBinRight (wordTreeMat B tl) (wordTreeMat B tr) C l j = true -> Omega.le (Mr l j) .one)
    (hchain : wordTreeDst tl = wordTreeSrc tr) :
    TractableShape A B k ((wordTreeAlpha B tl).ofBar.mul srOmega gr) /\
    ((wordTreeAlpha B tl).ofBar.mul srOmega gr).bar = (wordTreeAlpha B tl).mul srOmegaBar (wordTreeAlpha B tr) /\
    exists M : Mat Omega qBSize qBSize,
      (wordTreeAlpha B tl).ofBar.mul srOmega gr = .elem (wordTreeSrc tl) .infty (wordTreeDst tr) M /\
      forall i j : Fin qBSize, C i j = true -> Omega.le (M i j) .one := by
  have hel_in := validWordFactTree_alpha_inMBarAB hvl
  have hel_eq := validWordFactTree_alpha_eq hvl
  have her_eq := validWordFactTree_alpha_eq hvr
  refine And.intro (tractableShape_mulL hts hel_in) (And.intro ?_ ?_)
  . rw [SemigroupElem.bar_mul, SemigroupElem.bar_ofBar, hbar]
  . have hg_eq : (wordTreeAlpha B tl).ofBar.mul srOmega gr = .elem (wordTreeSrc tl) .infty (wordTreeDst tr)
        (Mat.mul srOmega (Mat.ofBar (wordTreeMat B tl)) Mr) := by
      rw [hgr, hel_eq]; dsimp only [SemigroupElem.ofBar, SemigroupElem.mul]
      rw [ite_eq_left hchain]
      change SemigroupElem.elem (wordTreeSrc tl) (Omega.add (Omega.ofBar (NMax.bar (.fin (wordTreeValA tl)))) .infty)
          (wordTreeDst tr) (Mat.mul srOmega (Mat.ofBar (wordTreeMat B tl)) Mr) = _
      rw [omega_ofBar_fin_add_infty]
    have hbarM : Mat.bar Mr = wordTreeMat B tr := by
      have h1 : gr.bar = SemigroupElem.elem (wordTreeSrc tr) OmegaBar.one (wordTreeDst tr) (Mat.bar Mr) := by
        rw [hgr]; rfl
      have h2 := h1.symm.trans (hbar.trans her_eq)
      injection h2
    exact Exists.intro _ (And.intro hg_eq (fun i j hij => mat_mul_ofBar_le_one_right C hbarM hle hij))

/-- Proposition 8.1 (structural spine lemma): any `HasFault B C t` on a valid `WordFactTree`
    with valid contributors `C` yields a `TractableShape A B k g` with `k + 1 <= wordTreeHeight t`,
    `g.bar = wordTreeAlpha B t`, `g.wt = infty`, and `g.mat i j <= 1` on `C`. -/
theorem prop8_1_of_hasFault {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize} {t : WordFactTree sigmaSize qASize}
    (hv : ValidWordFactTree A B t) (hc : ContribValid (wordTreeMat B t) C)
    (hf : HasFault B C t) :
    exists (k : Nat) (g : SemigroupElem qASize qBSize Omega),
      k + 1 <= wordTreeHeight t /\
      TractableShape A B k g /\
      g.bar = wordTreeAlpha B t /\
      exists M : Mat Omega qBSize qBSize,
        g = .elem (wordTreeSrc t) .infty (wordTreeDst t) M /\
        forall i j : Fin qBSize, C i j = true -> Omega.le (M i j) .one := by
  induction hf with
  | @binL C l r hfl ih =>
    cases hv with | bin hvl hvr hchain =>
    have hm : wordTreeMat B (.bin l r) = Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) := by
      dsimp only [wordTreeMat, wordTreeValB]; exact Mat.barNMax_mul _ _
    cases ih hvl (contribValid_binLeft hm hc) with | intro k hk =>
    cases hk with | intro gl hgl =>
    cases hgl.2.2.2 with | intro Ml hMl =>
    have hwrap := prop8_1_wrap_right hvl hvr hgl.2.1 hgl.2.2.1 hMl.1 hMl.2 hchain
    refine Exists.intro k (Exists.intro (gl.mul srOmega (wordTreeAlpha B r).ofBar)
      (And.intro ?_ (And.intro hwrap.1 (And.intro hwrap.2.1 hwrap.2.2))))
    dsimp only [wordTreeHeight]; have := le_nat_max_left (wordTreeHeight l) (wordTreeHeight r); omega
  | @binR C l r hfr ih =>
    cases hv with | bin hvl hvr hchain =>
    have hm : wordTreeMat B (.bin l r) = Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) := by
      dsimp only [wordTreeMat, wordTreeValB]; exact Mat.barNMax_mul _ _
    cases ih hvr (contribValid_binRight hm hc) with | intro k hk =>
    cases hk with | intro gr hgr =>
    cases hgr.2.2.2 with | intro Mr hMr =>
    have hwrap := prop8_1_wrap_left hvl hvr hgr.2.1 hgr.2.2.1 hMr.1 hMr.2 hchain
    refine Exists.intro k (Exists.intro ((wordTreeAlpha B l).ofBar.mul srOmega gr)
      (And.intro ?_ (And.intro hwrap.1 (And.intro hwrap.2.1 hwrap.2.2))))
    dsimp only [wordTreeHeight]; have := le_nat_max_right (wordTreeHeight l) (wordTreeHeight r); omega
  | @idemMidFault C c0 c1 c2 m cs hm hfault =>
    have hinfo := validWordFactTree_idem_info hv
    have hi := validWordFactTree_idem_children_eq hv
    have hm_all := mem_splitMiddleAndLast_fst hm
    have hm_info := hinfo.2.2.2.2.2 m (List.mem_cons_of_mem c0 hm_all)
    let e := wordTreeAlpha B c0
    have he_in : InMBarAB A B e := validWordFactTree_alpha_inMBarAB (hinfo.2.2.2.2.2 c0 List.mem_cons_self).1
    have he_id : e.IsIdempotent := hinfo.2.2.2.2.1
    have hm_eq := validWordFactTree_alpha_eq hm_info.1
    have he_eq : e = .elem (wordTreeSrc c0) OmegaBar.one (wordTreeSrc c0) (wordTreeMat B c0) := by
      dsimp only [e]; rw [<- hm_info.2.1, hm_eq, hfault.1, hm_info.2.2.1, hm_info.2.2.2,
        hi.2.1 m (List.mem_cons_of_mem c0 hm_all)]
    have he_nb : Not (e = .bot) := fun hb => by rw [hb] at he_eq; cases he_eq
    have hts : TractableShape A B 0 e.ofBar.stab :=
      Exists.intro e.ofBar.stab (Exists.intro none (Exists.intro none
        (And.intro (TractableCore.base e he_in he_id he_nb)
          (And.intro (fun _ h => by cases h) (And.intro (fun _ h => by cases h) rfl)))))
    have hbar : e.ofBar.stab.bar = wordTreeAlpha B (.idem c0 c1 c2 cs) := by
      rw [SemigroupElem.bar_stab_of_pathIdem ((SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro he_id he_nb)),
        SemigroupElem.bar_ofBar, hinfo.1]
    have hstab_eq : e.ofBar.stab = .elem (wordTreeSrc (.idem c0 c1 c2 cs)) .infty
        (wordTreeDst (.idem c0 c1 c2 cs)) (Mat.stab (Mat.ofBar (wordTreeMat B c0))) := by
      rw [he_eq]; dsimp only [SemigroupElem.ofBar, SemigroupElem.stab]
      rw [ite_eq_left rfl, hinfo.2.1, hinfo.2.2.1]; rfl
    have hzero : forall l k : Fin qBSize,
        contribIdemMid (wordTreeMat B c0) C l k = true -> wordTreeMat B c0 l k = OmegaBar.zero := by
      intro l k hlk
      rw [<- hi.2.1 m (List.mem_cons_of_mem c0 hm_all)]
      exact hfault.2 l k hlk
    refine Exists.intro 0 (Exists.intro e.ofBar.stab (And.intro ?_ (And.intro hts (And.intro hbar
      (Exists.intro (Mat.stab (Mat.ofBar (wordTreeMat B c0))) (And.intro hstab_eq (fun i j hij =>
        mat_stab_ofBar_le_one_of_contrib (wordTreeMat B c0) C i j hzero hij)))))))
    dsimp only [wordTreeHeight]; omega
  | @idemFirst C c0 c1 c2 cs hfc0 ih =>
    have hinfo := validWordFactTree_idem_info hv
    have hi := validWordFactTree_idem_children_eq hv
    have hvc0 := (hinfo.2.2.2.2.2 c0 List.mem_cons_self).1
    have hc0 : ContribValid (wordTreeMat B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
      rw [hi.1] at hc; exact contribValid_binLeft hi.2.2.symm hc
    cases ih hvc0 hc0 with | intro k hk => cases hk with | intro gl hgl =>
    cases hgl.2.2.2 with | intro Ml hMl =>
    have hwrap := prop8_1_wrap_right hvc0 hvc0 hgl.2.1 hgl.2.2.1 hMl.1 hMl.2 hinfo.2.2.2.1
    have hbar_idem : (wordTreeAlpha B c0).mul srOmegaBar (wordTreeAlpha B c0) =
        wordTreeAlpha B (.idem c0 c1 c2 cs) := by
      rw [hinfo.2.2.2.2.1, hinfo.1]
    have hwrap_eq := hwrap.2.2
    rw [<- hinfo.2.1, hinfo.2.2.2.1, <- hinfo.2.2.1] at hwrap_eq
    refine Exists.intro k (Exists.intro (gl.mul srOmega (wordTreeAlpha B c0).ofBar)
      (And.intro ?_ (And.intro hwrap.1 (And.intro (hwrap.2.1.trans hbar_idem) hwrap_eq))))
    dsimp only [wordTreeHeight]
    exact Nat.le_trans hgl.1 (Nat.le_trans (le_nat_max_left _ _) (Nat.le_succ _))
  | @idemMidSub C c0 c1 c2 m cs hm hfm ih =>
    have hinfo := validWordFactTree_idem_info hv
    have hi := validWordFactTree_idem_children_eq hv
    have hm_all := mem_splitMiddleAndLast_fst hm
    have hm_info := hinfo.2.2.2.2.2 m (List.mem_cons_of_mem c0 hm_all)
    have hcm : ContribValid (wordTreeMat B m) (contribIdemMid (wordTreeMat B c0) C) := by
      rw [hi.1] at hc; rw [hi.2.1 m (List.mem_cons_of_mem c0 hm_all)]
      exact contribValid_idemMid hi.2.2 hc
    cases ih hm_info.1 hcm with | intro k hk => cases hk with | intro gm hgm =>
    cases hgm.2.2.2 with | intro Mm hMm =>
    have hm_mat := hi.2.1 m (List.mem_cons_of_mem c0 hm_all)
    have hm_eq := validWordFactTree_alpha_eq hm_info.1
    have hbarMm : Mat.bar Mm = wordTreeMat B c0 := by
      have h1 : gm.bar = SemigroupElem.elem (wordTreeSrc m) OmegaBar.one (wordTreeDst m) (Mat.bar Mm) := by
        rw [hMm.1]; rfl
      have h2 := h1.symm.trans (hgm.2.2.1.trans hm_eq)
      injection h2 with _ _ _ hmat
      exact hmat.trans hm_mat
    have hpid : gm.IsPathIdempotent := by
      rw [hMm.1]
      refine And.intro (hm_info.2.2.1.trans hm_info.2.2.2.symm) ?_
      dsimp only [Mat.IsPathIdempotent]; rw [hbarMm]; exact hi.2.2
    have hts := tractableShape_flat hgm.2.1 hpid
    have hbar : gm.flat.bar = wordTreeAlpha B (.idem c0 c1 c2 cs) := by
      rw [SemigroupElem.bar_flat_of_pathIdem hpid, hgm.2.2.1, hm_info.2.1, hinfo.1]
    have hflat_eq : gm.flat = .elem (wordTreeSrc (.idem c0 c1 c2 cs)) .infty
        (wordTreeDst (.idem c0 c1 c2 cs)) (Mat.flat Mm) := by
      rw [hMm.1]; dsimp only [SemigroupElem.flat]
      rw [ite_eq_left (hm_info.2.2.1.trans hm_info.2.2.2.symm), hm_info.2.2.1, hm_info.2.2.2,
        hinfo.2.1, hinfo.2.2.1]
    have hht : k + 1 + 1 <= wordTreeHeight (.idem c0 c1 c2 cs) :=
      Nat.le_trans (Nat.succ_le_succ hgm.1) (wordTreeHeight_mem_le hm_all)
    exact Exists.intro (k + 1) (Exists.intro gm.flat (And.intro hht (And.intro hts (And.intro hbar
      (Exists.intro (Mat.flat Mm) (And.intro hflat_eq (fun i j hij =>
        mat_flat_le_one_of_contrib C hbarMm hi.2.2 hMm.2 hij)))))))
  | @idemLast C c0 c1 c2 cs hfl ih =>
    have hinfo := validWordFactTree_idem_info hv
    have hi := validWordFactTree_idem_children_eq hv
    let cLast := (splitMiddleAndLast c1 c2 cs).2
    have hlast_mem : MemL cLast (c1 :: c2 :: cs) := by
      dsimp only [cLast]; rw [splitMiddleAndLast_last_eq]
      have go : forall (x : WordFactTree sigmaSize qASize) (xs : List (WordFactTree sigmaSize qASize)),
          MemL (lastStep x xs) (x :: xs) := by
        intro x xs; induction xs generalizing x with
        | nil => exact List.mem_cons_self
        | cons y ys ihs => exact List.mem_cons_of_mem x (ihs y)
      exact go c1 (c2 :: cs)
    have hvc0 := (hinfo.2.2.2.2.2 c0 List.mem_cons_self).1
    have hlast_info := hinfo.2.2.2.2.2 cLast (List.mem_cons_of_mem c0 hlast_mem)
    have hc_last : ContribValid (wordTreeMat B cLast)
        (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) := by
      rw [hi.1] at hc; rw [hi.2.1 cLast (List.mem_cons_of_mem c0 hlast_mem)]
      exact contribValid_binRight hi.2.2.symm hc
    cases ih hlast_info.1 hc_last with | intro k hk => cases hk with | intro gr hgr =>
    cases hgr.2.2.2 with | intro Mr hMr =>
    have hMr_rw : forall l j : Fin qBSize,
        contribBinRight (wordTreeMat B c0) (wordTreeMat B cLast) C l j = true -> Omega.le (Mr l j) .one := by
      rw [hi.2.1 cLast (List.mem_cons_of_mem c0 hlast_mem)]; exact hMr.2
    have hwrap := prop8_1_wrap_left hvc0 hlast_info.1 hgr.2.1 hgr.2.2.1 hMr.1 hMr_rw
      (hinfo.2.2.2.1.trans hlast_info.2.2.1.symm)
    have hbar_idem : (wordTreeAlpha B c0).mul srOmegaBar (wordTreeAlpha B cLast) =
        wordTreeAlpha B (.idem c0 c1 c2 cs) := by
      rw [hlast_info.2.1, hinfo.2.2.2.2.1, hinfo.1]
    have hwrap_eq := hwrap.2.2
    rw [<- hinfo.2.1, hlast_info.2.2.2, <- hinfo.2.2.1] at hwrap_eq
    have hht : k + 1 <= wordTreeHeight (.idem c0 c1 c2 cs) :=
      Nat.le_trans hgr.1 (Nat.le_trans (Nat.le_succ _) (wordTreeHeight_mem_le hlast_mem))
    exact Exists.intro k (Exists.intro ((wordTreeAlpha B c0).ofBar.mul srOmega gr)
      (And.intro hht (And.intro hwrap.1 (And.intro (hwrap.2.1.trans hbar_idem) hwrap_eq))))

/-- Proposition 8.1 (`Theorem 5.4 (4) -> (3)`): any height-bounded valid `WordFactTree`
    exhibiting a fault induces an `IsTractableWitness A B g`. -/
theorem prop8_1_fault_tractable_witness {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (hB : B.IsTotal) {t : WordFactTree sigmaSize qASize}
    (hv : ValidWordFactTree A B t)
    (hinit : Not (A.init (wordTreeSrc t) = NMax.negInf))
    (hfin : Not (A.final (wordTreeDst t) = NMax.negInf))
    (hht : wordTreeHeight t <= 3 * mBarABCard A B)
    (hf : HasFault B (rootContributors B (wordTreeMat B t)) t) :
    exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g := by
  have hcv : ContribValid (wordTreeMat B t) (rootContributors B (wordTreeMat B t)) := by
    have heq : wordTreeMat B t = Mat.barNMax (B.evalMat (wordTreeWord t)) := by
      dsimp only [wordTreeMat]; rw [wordTreeValB_eq_evalMat]
    rw [heq]; exact contribValid_root B (wordTreeWord t) (hB (wordTreeWord t))
  cases prop8_1_of_hasFault hv hcv hf with | intro k hk => cases hk with | intro g hg =>
  cases hg.2.2.2 with | intro M hM =>
  have hgt_eq := validWordFactTree_alpha_eq hv
  have hbarM : Mat.bar M = wordTreeMat B t := by
    have h1 : g.bar = SemigroupElem.elem (wordTreeSrc t) OmegaBar.one (wordTreeDst t) (Mat.bar M) := by
      rw [hM.1]; rfl
    have h2 := h1.symm.trans (hg.2.2.1.trans hgt_eq)
    injection h2
  refine Exists.intro g (Exists.intro k (And.intro (by omega) (And.intro hg.2.1 ?_)))
  refine (isWitness_iff A B g).mpr (And.intro (tractableShape_inMAsymAB hg.2.1)
    (Exists.intro (wordTreeSrc t) (Exists.intro (wordTreeDst t) (Exists.intro M
      (And.intro hM.1 (And.intro hinit (And.intro hfin (fun i j hi hj => ?_))))))))
  by_cases hmat : wordTreeMat B t i j = OmegaBar.negInf
  . have hMij : M i j = Omega.negInf := by
      apply (omega_bar_eq_negInf_iff (M i j)).mp
      change Mat.bar M i j = OmegaBar.negInf
      rw [hbarM]; exact hmat
    rw [hMij]; trivial
  . exact hM.2 i j ((mem_rootContributors_iff B (wordTreeMat B t) i j).mpr
      (And.intro hi (And.intro hj hmat)))

/-! ## Section 2: Finite Path Cycle Decomposition -/

private structure MatEdge (qBSize : Nat) : Type where
  -- Source state of the edge.
  src : Fin qBSize
  -- Finite weight of the edge in `NMax`.
  wt : Nat
  -- Target state of the edge.
  dst : Fin qBSize

private def EdgeChain {qBSize : Nat} : Fin qBSize -> List (MatEdge qBSize) -> Fin qBSize -> Prop
  | i, [], j => i = j
  | i, e :: es, j => e.src = i /\ EdgeChain e.dst es j

private def sumEdgeWt {qBSize : Nat} : List (MatEdge qBSize) -> Nat
  | [] => 0
  | e :: es => e.wt + sumEdgeWt es

private def pathNodes {qBSize : Nat} (start : Fin qBSize) : List (MatEdge qBSize) -> List (Fin qBSize)
  | [] => [start]
  | e :: es => start :: pathNodes e.dst es

private def powMat1NMax {d : Nat} (W : Mat NMax d d) : Nat -> Mat NMax d d
  | 0 => W
  | k + 1 => Mat.mul srNMax W (powMat1NMax W k)

private def repWord {alpha : Type} : Nat -> List alpha -> List alpha
  | 0, _ => []
  | k + 1, u => u ++ repWord k u

private theorem evalMat_repWord_A {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (u : List (Fin sigmaSize)) (p : Fin qASize) (y : Nat)
    (hu : A.evalMat u p p = NMax.fin y) :
    forall k : Nat, A.evalMat (repWord (k + 1) u) p p = NMax.fin ((k + 1) * y) := by
  intro k; induction k with
  | zero =>
    dsimp only [repWord]; rw [List.append_nil, Nat.one_mul]; exact hu
  | succ k ih =>
    change A.evalMat (u ++ repWord (k + 1) u) p p = _
    rw [MaxPlusAutomaton.det_evalMat_append hDet u (repWord (k + 1) u) p p p y ((k + 1) * y) hu ih]
    have hadd : y + (k + 1) * y = (k + 1 + 1) * y :=
      (Nat.add_comm ((k + 1) * y) y).symm.trans (Nat.succ_mul (k + 1) y).symm
    rw [hadd]

private theorem evalMat_repWord_B_pow {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (u : List (Fin sigmaSize)) :
    forall k : Nat, B.evalMat (repWord (k + 1) u) = powMat1NMax (B.evalMat u) k := by
  intro k; induction k with
  | zero => dsimp only [repWord, powMat1NMax]; rw [List.append_nil]
  | succ k ih =>
    change B.evalMat (u ++ repWord (k + 1) u) = Mat.mul srNMax (B.evalMat u) (powMat1NMax (B.evalMat u) k)
    rw [MaxPlusAutomaton.evalMat_append, ih]

private theorem barNMax_powMat1NMax {d : Nat} {W : Mat NMax d d} {P0 : Mat OmegaBar d d}
    (hW : Mat.barNMax W = P0) (hid : Mat.IsIdempotent P0) :
    forall k : Nat, Mat.barNMax (powMat1NMax W k) = P0 := by
  intro k; induction k with
  | zero => exact hW
  | succ k ih =>
    dsimp only [powMat1NMax]
    rw [Mat.barNMax_mul, hW, ih, hid]

private theorem extract_powMat1_edges {d : Nat} (W : Mat NMax d d) :
    forall (k : Nat) (i j : Fin d) (tot : Nat),
      powMat1NMax W k i j = NMax.fin tot ->
      exists es : List (MatEdge d),
        es.length = k + 1 /\
        EdgeChain i es j /\
        (forall e, MemL e es -> W e.src e.dst = NMax.fin e.wt) /\
        sumEdgeWt es = tot := by
  intro k; induction k with
  | zero =>
    intro i j tot htot
    dsimp only [powMat1NMax] at htot
    let e : MatEdge d := MatEdge.mk i tot j
    refine Exists.intro [e] (And.intro rfl (And.intro (And.intro rfl rfl) (And.intro ?_ ?_)))
    . intro e' he'; cases List.mem_singleton.mp he'; exact htot
    . dsimp only [sumEdgeWt, e]; omega
  | succ k ih =>
    intro i j tot htot
    dsimp only [powMat1NMax] at htot
    cases Mat.exists_eq_mul srNMax i.pos W (powMat1NMax W k) i j with | intro mid hmid =>
    change Mat.mul srNMax W (powMat1NMax W k) i j = NMax.add (W i mid) (powMat1NMax W k mid j) at hmid
    rw [htot] at hmid
    cases hw : W i mid with
    | negInf => rw [hw] at hmid; cases hmid
    | fin w1 =>
      cases hp : powMat1NMax W k mid j with
      | negInf => rw [hw, hp] at hmid; cases hmid
      | fin w2 =>
        rw [hw, hp] at hmid
        have hsum : tot = w1 + w2 := by injection hmid
        cases ih mid j w2 hp with | intro es hes =>
        let e : MatEdge d := MatEdge.mk i w1 mid
        refine Exists.intro (e :: es) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        . dsimp only [List.length_cons]; omega
        . exact And.intro rfl hes.2.1
        . intro e' he'; cases List.mem_cons.mp he' with
          | inl h0 => rw [h0]; exact hw
          | inr htail => exact hes.2.2.1 e' htail
        . dsimp only [sumEdgeWt, e]; rw [hes.2.2.2, hsum]

private theorem edgeChain_append_iff {qBSize : Nat} :
    forall (xs ys : List (MatEdge qBSize)) (a b : Fin qBSize),
      EdgeChain a (xs ++ ys) b <-> exists mid : Fin qBSize, EdgeChain a xs mid /\ EdgeChain mid ys b := by
  intro xs; induction xs with
  | nil =>
    intro ys a b; constructor
    . intro h; exact Exists.intro a (And.intro rfl h)
    . intro h; cases h with | intro mid hm => rw [hm.1]; exact hm.2
  | cons x xs ih =>
    intro ys a b; constructor
    . intro h
      cases (ih ys x.dst b).mp h.2 with | intro mid hm =>
      exact Exists.intro mid (And.intro (And.intro h.1 hm.1) hm.2)
    . intro h
      cases h with | intro mid hm =>
      exact And.intro hm.1.1 ((ih ys x.dst b).mpr (Exists.intro mid (And.intro hm.1.2 hm.2)))

private theorem edgeChain_append {qBSize : Nat} {xs ys : List (MatEdge qBSize)} {a mid b : Fin qBSize}
    (h1 : EdgeChain a xs mid) (h2 : EdgeChain mid ys b) : EdgeChain a (xs ++ ys) b :=
  (edgeChain_append_iff xs ys a b).mpr (Exists.intro mid (And.intro h1 h2))

private theorem sumEdgeWt_append {qBSize : Nat} (xs ys : List (MatEdge qBSize)) :
    sumEdgeWt (xs ++ ys) = sumEdgeWt xs + sumEdgeWt ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumEdgeWt, Nat.zero_add]
  | cons x xs ih => dsimp only [List.cons_append, sumEdgeWt]; rw [ih, Nat.add_assoc]

private theorem length_pathNodes {qBSize : Nat} (start : Fin qBSize) (es : List (MatEdge qBSize)) :
    (pathNodes start es).length = es.length + 1 := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih => dsimp only [pathNodes, List.length_cons]; rw [ih]

private theorem find_prefix_to_target {qBSize : Nat} :
    forall (rest : List (MatEdge qBSize)) (cur target j : Fin qBSize),
      EdgeChain cur rest j -> MemL target (pathNodes cur rest) ->
      exists mid suff : List (MatEdge qBSize),
        rest = mid ++ suff /\ EdgeChain cur mid target /\ EdgeChain target suff j := by
  intro rest; induction rest with
  | nil =>
    intro cur target j hc hm
    dsimp only [pathNodes] at hm
    cases List.mem_singleton.mp hm
    exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro rfl hc)))
  | cons e rest ih =>
    intro cur target j hc hm
    dsimp only [pathNodes] at hm
    cases List.mem_cons.mp hm with
    | inl hcur =>
      rw [hcur]
      exact Exists.intro [] (Exists.intro (e :: rest) (And.intro rfl (And.intro rfl hc)))
    | inr htail =>
      cases ih e.dst target j hc.2 htail with | intro mid h1 => cases h1 with | intro suff h2 =>
      exact Exists.intro (e :: mid) (Exists.intro suff
        (And.intro (by rw [h2.1]; rfl) (And.intro (And.intro hc.1 h2.2.1) h2.2.2)))

private theorem cycle_decomp_of_not_noDup {qBSize : Nat} :
    forall (es : List (MatEdge qBSize)) (i j : Fin qBSize),
      EdgeChain i es j -> Not (NoDup (pathNodes i es)) ->
      exists (pref cyc suff : List (MatEdge qBSize)) (v : Fin qBSize),
        es = pref ++ cyc ++ suff /\
        1 <= cyc.length /\
        EdgeChain i pref v /\
        EdgeChain v cyc v /\
        EdgeChain v suff j := by
  intro es; induction es with
  | nil =>
    intro i j _ hnd
    exfalso; apply hnd
    exact NoDup.cons (fun h => by cases h) NoDup.nil
  | cons e rest ih =>
    intro i j hc hnd
    by_cases hmem : MemL i (pathNodes e.dst rest)
    . cases find_prefix_to_target rest e.dst i j hc.2 hmem with | intro mid h1 =>
      cases h1 with | intro suff h2 =>
      refine Exists.intro [] (Exists.intro (e :: mid) (Exists.intro suff (Exists.intro i
        (And.intro ?_ (And.intro (by simp) (And.intro rfl (And.intro (And.intro hc.1 h2.2.1) h2.2.2)))))))
      rw [h2.1]; rfl
    . have hnd_rest : Not (NoDup (pathNodes e.dst rest)) := fun h => hnd (NoDup.cons hmem h)
      cases ih e.dst j hc.2 hnd_rest with | intro pref h1 => cases h1 with | intro cyc h2 =>
      cases h2 with | intro suff h3 => cases h3 with | intro v hv =>
      refine Exists.intro (e :: pref) (Exists.intro cyc (Exists.intro suff (Exists.intro v
        (And.intro ?_ (And.intro hv.2.1 (And.intro (And.intro hc.1 hv.2.2.1)
          (And.intro hv.2.2.2.1 hv.2.2.2.2)))))))
      rw [hv.1]; rfl

private theorem pigeonhole_not_noDup {qBSize : Nat} (i : Fin qBSize) (es : List (MatEdge qBSize))
    (hlen : qBSize <= es.length) : Not (NoDup (pathNodes i es)) := by
  intro hnd
  have hle := noDup_length_le (pathNodes i es) (allFin qBSize) hnd (fun z _ => mem_allFin z)
  rw [length_pathNodes, length_allFin] at hle
  omega

private theorem edgeChain_p0_ne_negInf {qBSize : Nat} {P0 : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent P0) :
    forall (es : List (MatEdge qBSize)) (a b : Fin qBSize),
      1 <= es.length -> EdgeChain a es b ->
      (forall e, MemL e es -> Not (P0 e.src e.dst = OmegaBar.negInf)) ->
      Not (P0 a b = OmegaBar.negInf) := by
  intro es; induction es with
  | nil => intro _ _ h0 _ _; cases h0
  | cons e es ih =>
    intro a b _ hc hne
    have he := hne e List.mem_cons_self
    rw [hc.1] at he
    cases es with
    | nil => rw [<- hc.2]; exact he
    | cons e2 es2 =>
      have ih' := ih e.dst b (Nat.succ_pos _) hc.2 (fun e' hm => hne e' (List.mem_cons_of_mem e hm))
      exact omegaBar_idem_mul_ne_negInf hid he ih'

private theorem edgeChain_p0_zero {qBSize : Nat} {P0 : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent P0) :
    forall (es : List (MatEdge qBSize)) (a b : Fin qBSize),
      1 <= es.length -> EdgeChain a es b ->
      (forall e, MemL e es -> Not (P0 e.src e.dst = OmegaBar.negInf)) ->
      P0 a b = OmegaBar.zero ->
      forall e, MemL e es -> P0 e.src e.dst = OmegaBar.zero := by
  intro es; induction es with
  | nil => intro _ _ h0 _ _ _ _ hm; cases hm
  | cons e es ih =>
    intro a b _ hc hne hz e' hm
    have he := hne e List.mem_cons_self
    rw [hc.1] at he
    cases es with
    | nil =>
      cases List.mem_singleton.mp hm
      rw [hc.1, hc.2]; exact hz
    | cons e2 es2 =>
      have htail := edgeChain_p0_ne_negInf hid (e2 :: es2) e.dst b (Nat.succ_pos _) hc.2
        (fun x hx => hne x (List.mem_cons_of_mem e hx))
      have hle := Mat.add_le_mul srOmegaBar P0 P0 a e.dst b
      rw [hid, hz] at hle
      have he_z : P0 a e.dst = OmegaBar.zero := by
        cases h1 : P0 a e.dst <;> cases h2 : P0 e.dst b <;>
          first | exact absurd h1 he | exact absurd h2 htail | (rw [h1, h2] at hle; cases hle) | rfl
      have htail_z : P0 e.dst b = OmegaBar.zero := by
        cases h1 : P0 a e.dst <;> cases h2 : P0 e.dst b <;>
          first | exact absurd h1 he | exact absurd h2 htail | (rw [h1, h2] at hle; cases hle) | rfl
      cases List.mem_cons.mp hm with
      | inl heq => rw [heq, hc.1]; exact he_z
      | inr hmem =>
        exact ih e.dst b (Nat.succ_pos _) hc.2 (fun x hx => hne x (List.mem_cons_of_mem e hx)) htail_z e' hmem

private theorem mem_split_list {alpha : Type} :
    forall (x : alpha) (xs : List alpha), MemL x xs ->
      exists ys zs : List alpha, xs = ys ++ x :: zs := by
  intro x xs hx; induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases List.mem_cons.mp hx with
    | inl hxy => rw [hxy]; exact Exists.intro [] (Exists.intro ys rfl)
    | inr htail =>
      cases ih htail with | intro c1 h1 => cases h1 with | intro c2 h2 =>
      exact Exists.intro (y :: c1) (Exists.intro c2 (by rw [h2]; rfl))

private theorem cycle_edges_p_le_one {qBSize : Nat} {P : Mat Omega qBSize qBSize}
    (hpid : Mat.IsPathIdempotent P) {v : Fin qBSize} {cyc : List (MatEdge qBSize)}
    (hlen : 1 <= cyc.length) (hchain : EdgeChain v cyc v)
    (hne : forall e, MemL e cyc -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf))
    (hp3 : Omega.le (Mat.mul srOmega (Mat.mul srOmega P P) P v v) .one) :
    forall e, MemL e cyc -> Omega.le (P e.src e.dst) .one := by
  have hvv_bar : Not (Mat.bar P v v = OmegaBar.negInf) := edgeChain_p0_ne_negInf hpid cyc v v hlen hchain hne
  intro e hm
  cases mem_split_list e cyc hm with | intro c1 hc1 => cases hc1 with | intro c2 heq =>
  rw [heq] at hchain
  cases (edgeChain_append_iff c1 (e :: c2) v v).mp hchain with | intro m1 hm1 =>
  have hve_bar : Not (Mat.bar P v e.src = OmegaBar.negInf) := by
    cases c1 with
    | nil =>
      have hvm1 : v = m1 := hm1.1
      rw [hm1.2.1, <- hvm1]; exact hvv_bar
    | cons x xs =>
      rw [hm1.2.1]
      exact edgeChain_p0_ne_negInf hpid (x :: xs) v m1 (Nat.succ_pos _) hm1.1
        (fun e' he' => hne e' (by rw [heq]; exact List.mem_append.mpr (Or.inl he')))
  have hev_bar : Not (Mat.bar P e.dst v = OmegaBar.negInf) := by
    cases c2 with
    | nil =>
      have hedv : e.dst = v := hm1.2.2
      rw [hedv]; exact hvv_bar
    | cons x xs =>
      exact edgeChain_p0_ne_negInf hpid (x :: xs) e.dst v (Nat.succ_pos _) hm1.2.2
        (fun e' he' => hne e' (by rw [heq]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem e he'))))
  have hve : Not (P v e.src = Omega.negInf) := omega_ne_negInf_of_bar_ne hve_bar
  have hev : Not (P e.dst v = Omega.negInf) := omega_ne_negInf_of_bar_ne hev_bar
  have h3 := Omega.le_trans
    (Omega.add_le_add (Mat.add_le_mul srOmega P P v e.src e.dst) (Omega.le_refl _))
    (Mat.add_le_mul srOmega (Mat.mul srOmega P P) P v e.dst v)
  have hle1 := Omega.le_trans h3 hp3
  cases h3e : P e.src e.dst with
  | negInf | zero | one => trivial
  | infty =>
    exfalso
    change Omega.le (Omega.add (Omega.add (P v e.src) (P e.src e.dst)) (P e.dst v)) .one at hle1
    rw [h3e] at hle1
    cases h1 : P v e.src <;> cases h2 : P e.dst v <;>
      first | exact absurd h1 hve | exact absurd h2 hev | (rw [h1, h2] at hle1; cases hle1)

private theorem mat_stab_cycle_zero {qBSize : Nat} {P : Mat Omega qBSize qBSize}
    {i j v : Fin qBSize}
    (hiv : Not (Mat.bar P i v = OmegaBar.negInf))
    (hvj : Not (Mat.bar P v j = OmegaBar.negInf))
    (hvv : Not (Mat.bar P v v = OmegaBar.negInf))
    (hm : Omega.le (Mat.stab P i j) .one) :
    Mat.bar P v v = OmegaBar.zero := by
  have hiv' := omega_ne_negInf_of_bar_ne hiv
  have hvj' := omega_ne_negInf_of_bar_ne hvj
  have hstab := Omega.le_trans (Omega.le_trans
    (Omega.add_le_add (Mat.add_le_mul srOmega P
      (fun a b => if a = b then Omega.stab (P a a) else P a b) i v v) (Omega.le_refl _))
    (Mat.add_le_mul srOmega (Mat.mul srOmega P
      (fun a b => if a = b then Omega.stab (P a a) else P a b)) P i v j)) hm
  dsimp only [srOmega] at hstab
  rw [ite_eq_left (rfl : v = v)] at hstab
  cases hvv' : Mat.bar P v v with
  | negInf => exact absurd hvv' hvv
  | zero => rfl
  | one =>
    exfalso
    have hstab_v : Omega.stab (P v v) = Omega.infty := by
      cases hp : P v v with
      | negInf => rw [Mat.bar, hp] at hvv'; cases hvv'
      | zero => rw [Mat.bar, hp] at hvv'; cases hvv'
      | one => dsimp only [Omega.stab]
      | infty => dsimp only [Omega.stab]
    rw [hstab_v] at hstab
    cases h1 : P i v <;> cases h2 : P v j <;>
      first | exact absurd h1 hiv' | exact absurd h2 hvj' | (rw [h1, h2] at hstab; cases hstab)

private theorem omega_ofBar_add_infty_add_ofBar_false {x y : OmegaBar}
    (hx : Not (x = OmegaBar.negInf)) (hy : Not (y = OmegaBar.negInf))
    (h : Omega.le (Omega.add (Omega.add (Omega.ofBar x) Omega.infty) (Omega.ofBar y)) .one) : False := by
  cases x <;> cases y <;> first | exact absurd rfl hx | exact absurd rfl hy | cases h

private theorem mat_flat_cycle_p3_le_one {qBSize : Nat} {P : Mat Omega qBSize qBSize}
    {i j v : Fin qBSize}
    (hiv : Not (Mat.bar P i v = OmegaBar.negInf))
    (hvj : Not (Mat.bar P v j = OmegaBar.negInf))
    (hm : Omega.le (Mat.flat P i j) .one) :
    Omega.le (Mat.mul srOmega (Mat.mul srOmega P P) P v v) .one := by
  let m3 := Mat.mul srOmega (Mat.mul srOmega P P) P v v
  have hflat : Omega.le (Omega.add (Omega.add (Mat.ofBar (Mat.bar P) i v) m3) (Mat.ofBar (Mat.bar P) v j)) .one := by
    have h0 := Omega.le_trans (Omega.le_trans
      (Omega.add_le_add (Mat.add_le_mul srOmega (Mat.ofBar (Mat.bar P))
        (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega P P) P)) i v v) (Omega.le_refl _))
      (Mat.add_le_mul srOmega (Mat.mul srOmega (Mat.ofBar (Mat.bar P))
        (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega P P) P))) (Mat.ofBar (Mat.bar P)) i v j)) hm
    dsimp only [Mat.bracketDiag] at h0
    rw [ite_eq_left (rfl : v = v)] at h0
    exact h0
  change Omega.le m3 .one
  cases h3 : m3 with
  | negInf | zero | one => trivial
  | infty =>
    exfalso; rw [h3] at hflat
    exact omega_ofBar_add_infty_add_ofBar_false hiv hvj hflat

private theorem sumEdgeWt_le_mul {qBSize : Nat} (es : List (MatEdge qBSize)) (b : Nat)
    (hb : forall e, MemL e es -> e.wt <= b) : sumEdgeWt es <= es.length * b := by
  induction es with
  | nil => simp [sumEdgeWt]
  | cons e es ih =>
    dsimp only [sumEdgeWt, List.length_cons]
    have h1 := hb e List.mem_cons_self
    have h2 := ih (fun e' hm => hb e' (List.mem_cons_of_mem e hm))
    have hmul : (es.length + 1) * b = es.length * b + b := Nat.succ_mul _ _
    omega

private theorem cycle_decomp_with_bar {qBSize : Nat} {W : Mat NMax qBSize qBSize}
    {P : Mat Omega qBSize qBSize} (hWbar : Mat.barNMax W = Mat.bar P) (hpid : Mat.IsPathIdempotent P)
    {i j : Fin qBSize} {es : List (MatEdge qBSize)} (hq : qBSize <= es.length)
    (hchain : EdgeChain i es j) (hwe : forall e, MemL e es -> W e.src e.dst = NMax.fin e.wt) :
    exists (pref cyc suff : List (MatEdge qBSize)) (v : Fin qBSize),
      es = pref ++ cyc ++ suff /\ 1 <= cyc.length /\
      EdgeChain i pref v /\ EdgeChain v cyc v /\ EdgeChain v suff j /\
      (forall e, MemL e cyc -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf)) /\
      Not (Mat.bar P v v = OmegaBar.negInf) /\
      Not (Mat.bar P i v = OmegaBar.negInf) /\
      Not (Mat.bar P v j = OmegaBar.negInf) := by
  cases cycle_decomp_of_not_noDup es i j hchain (pigeonhole_not_noDup i es hq) with
  | intro pref h1 => cases h1 with | intro cyc h2 =>
  cases h2 with | intro suff h3 => cases h3 with | intro v hv =>
  have hne_all : forall e, MemL e es -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf) := by
    intro e he h0
    have hw := hwe e he
    have hb : Mat.barNMax W e.src e.dst = OmegaBar.negInf := by rw [hWbar]; exact h0
    change NMax.bar (W e.src e.dst) = OmegaBar.negInf at hb
    rw [hw] at hb; cases hwt : e.wt <;> rw [hwt] at hb <;> cases hb
  have hne_pref : forall e, MemL e pref -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf) :=
    fun e he => hne_all e (by rw [hv.1]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))))
  have hne_cyc : forall e, MemL e cyc -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf) :=
    fun e he => hne_all e (by rw [hv.1]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
  have hne_suff : forall e, MemL e suff -> Not (Mat.bar P e.src e.dst = OmegaBar.negInf) :=
    fun e he => hne_all e (by rw [hv.1]; exact List.mem_append.mpr (Or.inr he))
  have hvv := edgeChain_p0_ne_negInf hpid cyc v v hv.2.1 hv.2.2.2.1 hne_cyc
  have hiv : Not (Mat.bar P i v = OmegaBar.negInf) := by
    cases pref with
    | nil => have hvi : i = v := hv.2.2.1; rw [hvi]; exact hvv
    | cons x xs => exact edgeChain_p0_ne_negInf hpid (x :: xs) i v (Nat.succ_pos _) hv.2.2.1 hne_pref
  have hvj : Not (Mat.bar P v j = OmegaBar.negInf) := by
    cases suff with
    | nil => have hvj' : v = j := hv.2.2.2.2; rw [<- hvj']; exact hvv
    | cons x xs => exact edgeChain_p0_ne_negInf hpid (x :: xs) v j (Nat.succ_pos _) hv.2.2.2.2 hne_suff
  exact Exists.intro pref (Exists.intro cyc (Exists.intro suff (Exists.intro v
    (And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro hv.2.2.2.1
      (And.intro hv.2.2.2.2 (And.intro hne_cyc (And.intro hvv (And.intro hiv hvj)))))))))))

private theorem path_cycle_decomp_bound_zero {qBSize : Nat} {W : Mat NMax qBSize qBSize}
    {P : Mat Omega qBSize qBSize} (hWbar : Mat.barNMax W = Mat.bar P)
    (hpid : Mat.IsPathIdempotent P) {i j : Fin qBSize}
    (hstab : Omega.le (Mat.stab P i j) .one) (theta : Nat)
    (htheta : forall a b : Fin qBSize, nmaxNat (W a b) <= theta) :
    forall (n : Nat) (es : List (MatEdge qBSize)),
      es.length <= n -> 1 <= es.length -> EdgeChain i es j ->
      (forall e, MemL e es -> W e.src e.dst = NMax.fin e.wt) ->
      sumEdgeWt es <= qBSize * theta := by
  intro n; induction n with
  | zero => intro es h0 h1 _ _; omega
  | succ n ih =>
    intro es hlen hpos hchain hwe
    by_cases hsmall : es.length <= qBSize
    . have hsum := sumEdgeWt_le_mul es theta (fun e he => by
        have hw := hwe e he; have hb := htheta e.src e.dst; rw [hw] at hb; exact hb)
      exact Nat.le_trans hsum (Nat.mul_le_mul_right theta hsmall)
    . cases cycle_decomp_with_bar hWbar hpid (by omega) hchain hwe with
      | intro pref h1 => cases h1 with | intro cyc h2 =>
      cases h2 with | intro suff h3 => cases h3 with | intro v hv =>
      have hvv_zero := mat_stab_cycle_zero hv.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2 hv.2.2.2.2.2.2.1 hstab
      have hcyc_zero := edgeChain_p0_zero hpid cyc v v hv.2.1 hv.2.2.2.1 hv.2.2.2.2.2.1 hvv_zero
      have hcyc_wt0 : sumEdgeWt cyc = 0 := by
        have hle0 := sumEdgeWt_le_mul cyc 0 (fun e he => by
          have hz := hcyc_zero e he
          have hw := hwe e (by
            rw [hv.1]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
          have hb : Mat.barNMax W e.src e.dst = OmegaBar.zero := by rw [hWbar]; exact hz
          change NMax.bar (W e.src e.dst) = OmegaBar.zero at hb
          rw [hw] at hb
          cases hwt : e.wt with
          | zero => exact Nat.le_refl 0
          | succ w' => rw [hwt] at hb; cases hb)
        rw [Nat.mul_zero] at hle0; omega
      have hsum_split : sumEdgeWt es = sumEdgeWt (pref ++ suff) + sumEdgeWt cyc := by
        rw [hv.1, sumEdgeWt_append, sumEdgeWt_append, sumEdgeWt_append]; omega
      cases hrem : pref ++ suff with
      | nil =>
        have h_eq : es = cyc := by
          rw [hv.1, (List.append_eq_nil_iff.mp hrem).1, (List.append_eq_nil_iff.mp hrem).2,
            List.nil_append, List.append_nil]
        rw [h_eq, hcyc_wt0]; exact Nat.zero_le _
      | cons r rs =>
        have hlen_rem : (pref ++ suff).length <= n := by
          have h1 : es.length = pref.length + cyc.length + suff.length := by
            rw [hv.1, List.length_append, List.length_append]
          have h2 : (pref ++ suff).length = pref.length + suff.length := List.length_append
          have h3 := hv.2.1; omega
        have hsub := ih (pref ++ suff) hlen_rem (by rw [hrem]; exact Nat.succ_pos _)
          (edgeChain_append hv.2.2.1 hv.2.2.2.2.1) (fun e he => hwe e (by
            rw [hv.1]
            cases List.mem_append.mp he with
            | inl hp => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))
            | inr hs => exact List.mem_append.mpr (Or.inr hs)))
        rw [hsum_split, hcyc_wt0, Nat.add_zero]; exact hsub

private theorem path_cycle_decomp_bound_flat {qBSize : Nat} {W : Mat NMax qBSize qBSize}
    {P : Mat Omega qBSize qBSize} (hWbar : Mat.barNMax W = Mat.bar P)
    (hpid : Mat.IsPathIdempotent P) {i j : Fin qBSize}
    (hflat : Omega.le (Mat.flat P i j) .one) (theta R : Nat)
    (htheta : forall a b : Fin qBSize, nmaxNat (W a b) <= theta)
    (hR : forall a b : Fin qBSize, Omega.le (P a b) .one -> nmaxNat (W a b) <= R) :
    forall (n : Nat) (es : List (MatEdge qBSize)),
      es.length <= n -> 1 <= es.length -> EdgeChain i es j ->
      (forall e, MemL e es -> W e.src e.dst = NMax.fin e.wt) ->
      sumEdgeWt es <= qBSize * theta + es.length * R /\
      (qBSize < es.length ->
        exists a b : Fin qBSize, Omega.le (P a b) .one /\ Not (W a b = NMax.negInf)) := by
  intro n; induction n with
  | zero => intro es h0 h1 _ _; omega
  | succ n ih =>
    intro es hlen hpos hchain hwe
    by_cases hsmall : es.length <= qBSize
    . refine And.intro ?_ (fun hgt => False.elim (by omega))
      have hsum := sumEdgeWt_le_mul es theta (fun e he => by
        have hw := hwe e he; have hb := htheta e.src e.dst; rw [hw] at hb; exact hb)
      exact Nat.le_trans hsum (Nat.le_trans (Nat.mul_le_mul_right theta hsmall) (Nat.le_add_right _ _))
    . cases cycle_decomp_with_bar hWbar hpid (by omega) hchain hwe with
      | intro pref h1 => cases h1 with | intro cyc h2 =>
      cases h2 with | intro suff h3 => cases h3 with | intro v hv =>
      have hp3 := mat_flat_cycle_p3_le_one hv.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2 hflat
      have hcyc_le := cycle_edges_p_le_one hpid hv.2.1 hv.2.2.2.1 hv.2.2.2.2.2.1 hp3
      have hwit : exists a b : Fin qBSize, Omega.le (P a b) .one /\ Not (W a b = NMax.negInf) := by
        cases hcyc : cyc with
        | nil => have hcpos := hv.2.1; rw [hcyc] at hcpos; cases hcpos
        | cons e0 _ =>
          have hm0 : MemL e0 cyc := by rw [hcyc]; exact List.mem_cons_self
          have hw0 := hwe e0 (by
            rw [hv.1]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm0))))
          exact Exists.intro e0.src (Exists.intro e0.dst (And.intro (hcyc_le e0 hm0) (by rw [hw0]; intro h; cases h)))
      have hcyc_sum : sumEdgeWt cyc <= cyc.length * R := sumEdgeWt_le_mul cyc R (fun e he => by
        have hw := hwe e (by rw [hv.1]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
        have hr := hR e.src e.dst (hcyc_le e he)
        rw [hw] at hr; exact hr)
      have hsum_split : sumEdgeWt es = sumEdgeWt (pref ++ suff) + sumEdgeWt cyc := by
        rw [hv.1, sumEdgeWt_append, sumEdgeWt_append, sumEdgeWt_append]; omega
      have hlen_split : es.length = (pref ++ suff).length + cyc.length := by
        rw [hv.1, List.length_append, List.length_append, List.length_append]; omega
      refine And.intro ?_ (fun _ => hwit)
      cases hrem : pref ++ suff with
      | nil =>
        have hsum0 : sumEdgeWt (pref ++ suff) = 0 := by rw [hrem]; rfl
        have hlen0 : (pref ++ suff).length = 0 := by rw [hrem]; rfl
        rw [hsum_split, hsum0, Nat.zero_add, hlen_split, hlen0, Nat.zero_add]
        exact Nat.le_trans hcyc_sum (Nat.le_add_left _ _)
      | cons r rs =>
        have hlen_rem : (pref ++ suff).length <= n := by have h3 := hv.2.1; omega
        have hsub := ih (pref ++ suff) hlen_rem (by rw [hrem]; exact Nat.succ_pos _)
          (edgeChain_append hv.2.2.1 hv.2.2.2.2.1) (fun e he => hwe e (by
            rw [hv.1]
            cases List.mem_append.mp he with
            | inl hp => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))
            | inr hs => exact List.mem_append.mpr (Or.inr hs)))
        rw [hsum_split, hlen_split, Nat.add_mul]
        have h1 := Nat.add_le_add hsub.1 hcyc_sum
        omega

/-! ## Section 3: Witness Implies Non-Big-O (`Proposition 9.1`) -/

private def maxMatNat {qBSize : Nat} (W : Mat NMax qBSize qBSize) : Nat :=
  finMax qBSize 0 Nat.max fun a => finMax qBSize 0 Nat.max fun b => nmaxNat (W a b)

private theorem le_maxMatNat {qBSize : Nat} (W : Mat NMax qBSize qBSize) (a b : Fin qBSize) :
    nmaxNat (W a b) <= maxMatNat W :=
  Nat.le_trans (le_finMax_nat_local (fun b' => nmaxNat (W a b')) b)
    (le_finMax_nat_local (fun a' => finMax qBSize 0 Nat.max fun b' => nmaxNat (W a' b')) a)

private def maxMatOmegaLeOne {qBSize : Nat} (W : Mat NMax qBSize qBSize)
    (P : Mat Omega qBSize qBSize) : Nat :=
  finMax qBSize 0 Nat.max fun a =>
    finMax qBSize 0 Nat.max fun b => if decide (Omega.le (P a b) .one) then nmaxNat (W a b) else 0

private theorem le_maxMatOmegaLeOne {qBSize : Nat} (W : Mat NMax qBSize qBSize)
    (P : Mat Omega qBSize qBSize) (a b : Fin qBSize) (hp : Omega.le (P a b) .one) :
    nmaxNat (W a b) <= maxMatOmegaLeOne W P := by
  have h1 : (if decide (Omega.le (P a b) .one) then nmaxNat (W a b) else 0) <=
      finMax qBSize 0 Nat.max (fun b' => if decide (Omega.le (P a b') .one) then nmaxNat (W a b') else 0) :=
    le_finMax_nat_local (fun b' => if decide (Omega.le (P a b') .one) then nmaxNat (W a b') else 0) b
  have h2 := Nat.le_trans h1 (le_finMax_nat_local (fun a' =>
    finMax qBSize 0 Nat.max fun b' => if decide (Omega.le (P a' b') .one) then nmaxNat (W a' b') else 0) a)
  rw [ite_eq_left (decide_eq_true hp)] at h2
  exact h2

private theorem exists_attains_maxMatOmegaLeOne {qBSize : Nat} (W : Mat NMax qBSize qBSize)
    (P : Mat Omega qBSize qBSize)
    (hex : exists a b : Fin qBSize, Omega.le (P a b) .one /\ Not (W a b = NMax.negInf)) :
    exists a b : Fin qBSize, Omega.le (P a b) .one /\ W a b = NMax.fin (maxMatOmegaLeOne W P) := by
  cases hex with | intro a0 ha0 => cases ha0 with | intro b0 hab0 =>
  have hq : 0 < qBSize := a0.pos
  cases exists_eq_finMax_nat_local hq (fun a =>
      finMax qBSize 0 Nat.max fun b => if decide (Omega.le (P a b) .one) then nmaxNat (W a b) else 0) with
  | intro a ha =>
  cases exists_eq_finMax_nat_local hq
      (fun b => if decide (Omega.le (P a b) .one) then nmaxNat (W a b) else 0) with
  | intro b hb =>
  have hval : maxMatOmegaLeOne W P = if decide (Omega.le (P a b) .one) then nmaxNat (W a b) else 0 :=
    ha.trans hb
  by_cases hpab : Omega.le (P a b) .one
  . rw [ite_eq_left (decide_eq_true hpab)] at hval
    cases hw : W a b with
    | negInf =>
      rw [hw] at hval; dsimp only [nmaxNat] at hval
      cases hw0 : W a0 b0 with
      | negInf => exact absurd hw0 hab0.2
      | fin v0 =>
        have hv0_le := le_maxMatOmegaLeOne W P a0 b0 hab0.1
        rw [hw0] at hv0_le; dsimp only [nmaxNat] at hv0_le
        rw [hval] at hv0_le
        have hv0z : v0 = 0 := Nat.le_zero.mp hv0_le
        rw [hv0z] at hw0
        exact Exists.intro a0 (Exists.intro b0 (And.intro hab0.1 (by rw [hw0, hval])))
    | fin v =>
      rw [hw] at hval; dsimp only [nmaxNat] at hval
      exact Exists.intro a (Exists.intro b (And.intro hpab (by rw [hw, hval])))
  . have hzero : maxMatOmegaLeOne W P = 0 := by
      rw [ite_eq_right (fun h => hpab (of_decide_eq_true h))] at hval; exact hval
    cases hw0 : W a0 b0 with
    | negInf => exact absurd hw0 hab0.2
    | fin v0 =>
      have hv0_le := le_maxMatOmegaLeOne W P a0 b0 hab0.1
      rw [hw0] at hv0_le; dsimp only [nmaxNat] at hv0_le
      rw [hzero] at hv0_le
      have hv0z : v0 = 0 := Nat.le_zero.mp hv0_le
      rw [hv0z] at hw0
      exact Exists.intro a0 (Exists.intro b0 (And.intro hab0.1 (by rw [hw0, hzero])))

/-- Witness invariant of `Proposition 9.1` preserved across `InMAsymAB A B` (`0`, `1`, and `infty` scaling). -/
def Prop91WitnessProp {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (p q : Fin qASize) (x : Omega) (M : Mat Omega qBSize qBSize) : Prop :=
  Not (x = Omega.negInf) /\
  forall s : Nat, exists (w_s : List (Fin sigmaSize)) (x_s : Nat),
    A.evalMat w_s p q = NMax.fin x_s /\
    Omega.bar x = NMax.bar (NMax.fin x_s) /\
    Mat.barNMax (B.evalMat w_s) = Mat.bar M /\
    (x = Omega.infty -> forall i j : Fin qBSize, Omega.le (M i j) .one ->
      forall v : Nat, B.evalMat w_s i j = NMax.fin v -> s * v + s <= x_s)

private theorem prop9_1_flat_infty {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (B : MaxPlusAutomaton sigmaSize qBSize) {p : Fin qASize} {P : Mat Omega qBSize qBSize}
    (hpid : Mat.IsPathIdempotent P) (ih : Prop91WitnessProp A B p p .infty P) :
    Prop91WitnessProp A B p p .infty (Mat.flat P) := by
  refine And.intro (fun h => by cases h) (fun s => ?_)
  cases ih.2 s with | intro us hus => cases hus with | intro ys hys =>
  let W := B.evalMat us
  let theta := maxMatNat W
  let theta' := Nat.max 1 theta
  let K := qBSize * theta' + 1
  have hK_pos : 1 <= K := by omega
  have hkm1 : K = (K - 1) + 1 := by omega
  refine Exists.intro (repWord K us) (Exists.intro (K * ys)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . rw [hkm1]; exact evalMat_repWord_A hDet us p ys hys.1 (K - 1)
  . have h1 : NMax.bar (NMax.fin ys) = OmegaBar.one := by rw [<- hys.2.1]; rfl
    have hys1 : 1 <= ys := by
      cases ys with
      | zero => cases h1
      | succ y' => exact Nat.succ_le_succ (Nat.zero_le y')
    have hkys1 : 1 <= K * ys := Nat.le_trans hK_pos (Nat.le_mul_of_pos_right K hys1)
    cases hky : K * ys with
    | zero => omega
    | succ _ => rfl
  . rw [hkm1, evalMat_repWord_B_pow B us (K - 1),
      barNMax_powMat1NMax hys.2.2.1 hpid (K - 1), Mat.bar_flat_of_pathIdem hpid]
  . intro _ i j hij v hv
    rw [hkm1, evalMat_repWord_B_pow B us (K - 1)] at hv
    cases extract_powMat1_edges W (K - 1) i j v hv with | intro es hes =>
    let R := maxMatOmegaLeOne W P
    have hK_len : es.length = K := by omega
    have hK_gt : qBSize < es.length := by
      have hth1 : 1 <= theta' := Nat.le_max_left 1 theta
      have hqth : qBSize * 1 <= qBSize * theta' := Nat.mul_le_mul_left qBSize hth1
      omega
    have hbound := path_cycle_decomp_bound_flat hys.2.2.1 hpid hij theta R
      (le_maxMatNat W) (le_maxMatOmegaLeOne W P) es.length es (Nat.le_refl _) (by omega)
      hes.2.1 hes.2.2.1
    have hv_le : v <= qBSize * theta + K * R := by rw [<- hes.2.2.2, <- hK_len]; exact hbound.1
    cases exists_attains_maxMatOmegaLeOne W P (hbound.2 hK_gt) with | intro a0 ha0 =>
    cases ha0 with | intro b0 hab0 =>
    have hR_le := hys.2.2.2 rfl a0 b0 hab0.1 R hab0.2
    have hth_le : theta <= theta' := Nat.le_max_right 1 theta
    have hqth_le : qBSize * theta + 1 <= K := by
      have := Nat.mul_le_mul_left qBSize hth_le; omega
    have h1 : s * v + s <= s * (qBSize * theta + K * R) + s := by
      have := Nat.mul_le_mul_left s hv_le; omega
    have h2 : s * (qBSize * theta + K * R) + s = s * (K * R) + s * (qBSize * theta + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have h3 : s * (K * R) + s * (qBSize * theta + 1) <= K * (s * R + s) := by
      have hmul : s * (K * R) = K * (s * R) := by rw [<- Nat.mul_assoc, Nat.mul_comm s K, Nat.mul_assoc]
      have hleK : s * (qBSize * theta) + s <= K * s := by
        have h1' : s * (qBSize * theta) + s = s * (qBSize * theta + 1) := by rw [Nat.mul_add, Nat.mul_one]
        rw [h1', Nat.mul_comm K s]; exact Nat.mul_le_mul_left s hqth_le
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hmul]
      exact Nat.add_le_add_left hleK (K * (s * R))
    have h4 : K * (s * R + s) <= K * ys := Nat.mul_le_mul_left K hR_le
    omega

private theorem prop9_1_bar_ne_negInf {qBSize : Nat} {W : Mat NMax qBSize qBSize}
    {M : Mat Omega qBSize qBSize} (hbar : Mat.barNMax W = Mat.bar M)
    {i j : Fin qBSize} {v : Nat} (hv : W i j = NMax.fin v) :
    Not (M i j = Omega.negInf) := by
  apply omega_ne_negInf_of_bar_ne
  change Not (Mat.bar M i j = OmegaBar.negInf)
  rw [<- hbar]
  intro h0
  change NMax.bar (W i j) = OmegaBar.negInf at h0
  rw [hv] at h0
  cases v <;> cases h0

private theorem prop9_1_mul_entry_le_one_left {qBSize : Nat} {Mx My : Mat Omega qBSize qBSize}
    {i l j : Fin qBSize} (hmul : Omega.le (Mat.mul srOmega Mx My i j) .one)
    (hx : Not (Mx i l = Omega.negInf)) (hy : Not (My l j = Omega.negInf)) :
    Omega.le (Mx i l) .one /\ Omega.le (My l j) .one := by
  have hle := Omega.le_trans (Mat.add_le_mul srOmega Mx My i l j) hmul
  cases h1 : Mx i l with
  | negInf => exact absurd h1 hx
  | zero | one =>
    cases h2 : My l j with
    | negInf => exact absurd h2 hy
    | zero | one => exact And.intro (by trivial) (by trivial)
    | infty => rw [h1, h2] at hle; cases hle
  | infty =>
    cases h2 : My l j with
    | negInf => exact absurd h2 hy
    | zero | one | infty => rw [h1, h2] at hle; cases hle

/-- Proposition 9.1: every non-`bot` element `(p, x, q, M)` in `M_{A,B}` induces for each
    `s : Nat` a pair `(w_s, x_s)` realizing `(p, bar x, q, bar M)` and dominating `s * M_B(w_s)_{i,j} + s`
    whenever `x = infty` and `M_{i,j} <= 1`. -/
theorem prop9_1_inMAsymAB {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (B : MaxPlusAutomaton sigmaSize qBSize) {g : SemigroupElem qASize qBSize Omega}
    (hg : InMAsymAB A B g) :
    g = .bot \/
    exists p x q M, g = .elem p x q M /\ Prop91WitnessProp A B p q x M := by
  induction hg with
  | gen a p q =>
    dsimp only [genStepBar, genStepNMax]
    cases ht : A.trans a p q with
    | negInf => left; rfl
    | fin wt =>
      right
      refine Exists.intro p (Exists.intro (Omega.ofBar (NMax.bar (.fin wt)))
        (Exists.intro q (Exists.intro (Mat.ofBar (Mat.barNMax (B.trans a))) (And.intro rfl ?_))))
      refine And.intro (fun h => by cases wt <;> cases h) (fun _ => ?_)
      refine Exists.intro [a] (Exists.intro wt (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . rw [MaxPlusAutomaton.evalMat_singleton]; exact ht
      . exact Omega.bar_ofBar _
      . rw [MaxPlusAutomaton.evalMat_singleton, Mat.bar_ofBar]
      . intro hinf; exfalso; cases wt <;> cases hinf
  | @mul x y hx hy ihx ihy =>
    rcases ihx with rfl | hwx
    . left; rfl
    . rcases ihy with rfl | hwy
      . left; cases x <;> rfl
      . cases hwx with | intro px h1 => cases h1 with | intro wx h2 =>
        cases h2 with | intro qx h3 => cases h3 with | intro Mx hMx =>
        cases hwy with | intro py h4 => cases h4 with | intro wy h5 =>
        cases h5 with | intro qy h6 => cases h6 with | intro My hMy =>
        rw [hMx.1, hMy.1]; dsimp only [SemigroupElem.mul]
        by_cases hlink : qx = py
        . rw [ite_eq_left hlink]; subst hlink; right
          refine Exists.intro px (Exists.intro (Omega.add wx wy)
            (Exists.intro qy (Exists.intro (Mat.mul srOmega Mx My) (And.intro rfl ?_))))
          have hadd_ne : Not (Omega.add wx wy = Omega.negInf) := by
            cases wx <;> cases wy <;>
              first | exact absurd rfl hMx.2.1 | exact absurd rfl hMy.2.1 | (intro h; cases h)
          refine And.intro hadd_ne (fun s => ?_)
          cases hwx_c : wx with
          | negInf => exact absurd hwx_c hMx.2.1
          | zero | one =>
            cases hwy_c : wy with
            | negInf => exact absurd hwy_c hMy.2.1
            | zero | one =>
              cases hMx.2.2 s with | intro us hus => cases hus with | intro ys hys =>
              cases hMy.2.2 s with | intro vs hvs => cases hvs with | intro zs hzs =>
              refine Exists.intro (us ++ vs) (Exists.intro (ys + zs)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
              . exact MaxPlusAutomaton.det_evalMat_append hDet us vs px qx qy ys zs hys.1 hzs.1
              . have h1 := hys.2.1; rw [hwx_c] at h1; have h2 := hzs.2.1; rw [hwy_c] at h2
                rw [Omega.bar_add]; exact (omegaBar_add_eq h1 h2).trans (lem4_2_add _ _).symm
              . rw [MaxPlusAutomaton.evalMat_append, Mat.barNMax_mul, hys.2.2.1, hzs.2.2.1, <- Mat.bar_mul]
              . intro hinf; cases hinf
            | infty =>
              cases hMx.2.2 0 with | intro u0 hu0 => cases hu0 with | intro y0 hy0 =>
              let theta := maxMatNat (B.evalMat u0)
              let m := s * (theta + 1)
              cases hMy.2.2 m with | intro vm hvm => cases hvm with | intro zm hzm =>
              refine Exists.intro (u0 ++ vm) (Exists.intro (y0 + zm)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
              . exact MaxPlusAutomaton.det_evalMat_append hDet u0 vm px qx qy y0 zm hy0.1 hzm.1
              . have h1 := hy0.2.1; rw [hwx_c] at h1; have h2 := hzm.2.1; rw [hwy_c] at h2
                rw [Omega.bar_add]; exact (omegaBar_add_eq h1 h2).trans (lem4_2_add _ _).symm
              . rw [MaxPlusAutomaton.evalMat_append, Mat.barNMax_mul, hy0.2.2.1, hzm.2.2.1, <- Mat.bar_mul]
              . intro _ i j hij v hv
                rw [MaxPlusAutomaton.evalMat_append] at hv
                cases Mat.exists_eq_mul srNMax i.pos (B.evalMat u0) (B.evalMat vm) i j with | intro l hl =>
                change Mat.mul srNMax (B.evalMat u0) (B.evalMat vm) i j =
                  NMax.add (B.evalMat u0 i l) (B.evalMat vm l j) at hl
                rw [hv] at hl
                cases hb1 : B.evalMat u0 i l with
                | negInf => rw [hb1] at hl; cases hl
                | fin v1 =>
                  cases hb2 : B.evalMat vm l j with
                  | negInf => rw [hb1, hb2] at hl; cases hl
                  | fin v2 =>
                    rw [hb1, hb2] at hl
                    have hv_eq : v = v1 + v2 := by injection hl
                    have hv1_le : v1 <= theta := by
                      have h1 := le_maxMatNat (B.evalMat u0) i l; rw [hb1] at h1; exact h1
                    have hmy_le := (prop9_1_mul_entry_le_one_left hij
                      (prop9_1_bar_ne_negInf hy0.2.2.1 hb1) (prop9_1_bar_ne_negInf hzm.2.2.1 hb2)).2
                    have hbound := hzm.2.2.2 hwy_c l j hmy_le v2 hb2
                    have hm_v2 : s * v2 <= m * v2 :=
                      Nat.mul_le_mul_right v2 (by dsimp only [m]; exact Nat.le_mul_of_pos_right s (Nat.succ_pos theta))
                    have hm_v1 : s * v1 + s <= m := by
                      have h1' : s * v1 + s = s * (v1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                      rw [h1']; exact Nat.mul_le_mul_left s (by omega)
                    have hsv : s * v + s = s * v1 + s * v2 + s := by rw [hv_eq, Nat.mul_add]
                    dsimp only [m] at hbound hm_v2 hm_v1; omega
          | infty =>
            cases hwy_c : wy with
            | negInf => exact absurd hwy_c hMy.2.1
            | zero | one =>
              cases hMy.2.2 0 with | intro v0 hv0 => cases hv0 with | intro z0 hz0 =>
              let theta := maxMatNat (B.evalMat v0)
              let m := s * (theta + 1)
              cases hMx.2.2 m with | intro um hum => cases hum with | intro ym hym =>
              refine Exists.intro (um ++ v0) (Exists.intro (ym + z0)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
              . exact MaxPlusAutomaton.det_evalMat_append hDet um v0 px qx qy ym z0 hym.1 hz0.1
              . have h1 := hym.2.1; rw [hwx_c] at h1; have h2 := hz0.2.1; rw [hwy_c] at h2
                rw [Omega.bar_add]; exact (omegaBar_add_eq h1 h2).trans (lem4_2_add _ _).symm
              . rw [MaxPlusAutomaton.evalMat_append, Mat.barNMax_mul, hym.2.2.1, hz0.2.2.1, <- Mat.bar_mul]
              . intro _ i j hij v hv
                rw [MaxPlusAutomaton.evalMat_append] at hv
                cases Mat.exists_eq_mul srNMax i.pos (B.evalMat um) (B.evalMat v0) i j with | intro l hl =>
                change Mat.mul srNMax (B.evalMat um) (B.evalMat v0) i j =
                  NMax.add (B.evalMat um i l) (B.evalMat v0 l j) at hl
                rw [hv] at hl
                cases hb1 : B.evalMat um i l with
                | negInf => rw [hb1] at hl; cases hl
                | fin v1 =>
                  cases hb2 : B.evalMat v0 l j with
                  | negInf => rw [hb1, hb2] at hl; cases hl
                  | fin v2 =>
                    rw [hb1, hb2] at hl
                    have hv_eq : v = v1 + v2 := by injection hl
                    have hv2_le : v2 <= theta := by
                      have h1 := le_maxMatNat (B.evalMat v0) l j; rw [hb2] at h1; exact h1
                    have hmx_le := (prop9_1_mul_entry_le_one_left hij
                      (prop9_1_bar_ne_negInf hym.2.2.1 hb1) (prop9_1_bar_ne_negInf hz0.2.2.1 hb2)).1
                    have hbound := hym.2.2.2 hwx_c i l hmx_le v1 hb1
                    have hm_v1 : s * v1 <= m * v1 :=
                      Nat.mul_le_mul_right v1 (by dsimp only [m]; exact Nat.le_mul_of_pos_right s (Nat.succ_pos theta))
                    have hm_v2 : s * v2 + s <= m := by
                      have h1' : s * v2 + s = s * (v2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                      rw [h1']; exact Nat.mul_le_mul_left s (by omega)
                    have hsv : s * v + s = s * v1 + s * v2 + s := by rw [hv_eq, Nat.mul_add]
                    dsimp only [m] at hbound hm_v1 hm_v2; omega
            | infty =>
              cases hMx.2.2 s with | intro us hus => cases hus with | intro ys hys =>
              cases hMy.2.2 s with | intro vs hvs => cases hvs with | intro zs hzs =>
              refine Exists.intro (us ++ vs) (Exists.intro (ys + zs)
                (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
              . exact MaxPlusAutomaton.det_evalMat_append hDet us vs px qx qy ys zs hys.1 hzs.1
              . have h1 := hys.2.1; rw [hwx_c] at h1; have h2 := hzs.2.1; rw [hwy_c] at h2
                rw [Omega.bar_add]; exact (omegaBar_add_eq h1 h2).trans (lem4_2_add _ _).symm
              . rw [MaxPlusAutomaton.evalMat_append, Mat.barNMax_mul, hys.2.2.1, hzs.2.2.1, <- Mat.bar_mul]
              . intro _ i j hij v hv
                rw [MaxPlusAutomaton.evalMat_append] at hv
                cases Mat.exists_eq_mul srNMax i.pos (B.evalMat us) (B.evalMat vs) i j with | intro l hl =>
                change Mat.mul srNMax (B.evalMat us) (B.evalMat vs) i j =
                  NMax.add (B.evalMat us i l) (B.evalMat vs l j) at hl
                rw [hv] at hl
                cases hb1 : B.evalMat us i l with
                | negInf => rw [hb1] at hl; cases hl
                | fin v1 =>
                  cases hb2 : B.evalMat vs l j with
                  | negInf => rw [hb1, hb2] at hl; cases hl
                  | fin v2 =>
                    rw [hb1, hb2] at hl
                    have hv_eq : v = v1 + v2 := by injection hl
                    have hle := prop9_1_mul_entry_le_one_left hij
                      (prop9_1_bar_ne_negInf hys.2.2.1 hb1) (prop9_1_bar_ne_negInf hzs.2.2.1 hb2)
                    have hb_1 := hys.2.2.2 hwx_c i l hle.1 v1 hb1
                    have hb_2 := hzs.2.2.2 hwy_c l j hle.2 v2 hb2
                    rw [hv_eq, Nat.mul_add]; omega
        . rw [ite_eq_right hlink]; left; rfl
  | @stab x hx hpid ihx =>
    rcases ihx with rfl | hwx
    . left; rfl
    . cases hwx with | intro p h1 => cases h1 with | intro y h2 =>
      cases h2 with | intro q h3 => cases h3 with | intro P hP =>
      rw [hP.1] at hpid |-
      cases hpid with | intro hpq hPpid =>
      subst hpq
      dsimp only [SemigroupElem.stab]; rw [ite_eq_left rfl]; right
      cases hyc : y with
      | negInf => exact absurd hyc hP.2.1
      | zero =>
        refine Exists.intro p (Exists.intro Omega.zero (Exists.intro p (Exists.intro (Mat.stab P)
          (And.intro rfl (And.intro (fun h => by cases h) (fun s => ?_))))))
        cases hP.2.2 s with | intro us hus => cases hus with | intro ys hys =>
        refine Exists.intro us (Exists.intro ys (And.intro hys.1 (And.intro ?_ (And.intro ?_ ?_))))
        . rw [<- hyc]; exact hys.2.1
        . rw [hys.2.2.1, Mat.bar_stab_of_pathIdem hPpid]
        . intro hinf; cases hinf
      | one =>
        refine Exists.intro p (Exists.intro Omega.infty (Exists.intro p (Exists.intro (Mat.stab P)
          (And.intro rfl (And.intro (fun h => by cases h) (fun s => ?_))))))
        cases hP.2.2 0 with | intro u0 hu0 => cases hu0 with | intro y0 hy0 =>
        have hy0_bar : NMax.bar (NMax.fin y0) = OmegaBar.one := by rw [<- hy0.2.1, hyc]; rfl
        have hy0_pos : 1 <= y0 := by
          cases y0 with
          | zero => cases hy0_bar
          | succ y0' => exact Nat.succ_le_succ (Nat.zero_le y0')
        let W := B.evalMat u0
        let theta := maxMatNat W
        let K := (s + 1) * (theta * qBSize + 1)
        have hK_pos : 1 <= K := by
          have : 1 <= s + 1 := Nat.succ_pos s
          have : 1 <= theta * qBSize + 1 := Nat.succ_pos _
          exact Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos _)
        have hkm1 : K = (K - 1) + 1 := by omega
        refine Exists.intro (repWord K u0) (Exists.intro (K * y0)
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        . rw [hkm1]; exact evalMat_repWord_A hDet u0 p y0 hy0.1 (K - 1)
        . have hky_pos : 1 <= K * y0 := Nat.le_trans hK_pos (Nat.le_mul_of_pos_right K hy0_pos)
          cases hky : K * y0 with
          | zero => omega
          | succ _ => rfl
        . rw [hkm1, evalMat_repWord_B_pow B u0 (K - 1),
            barNMax_powMat1NMax hy0.2.2.1 hPpid (K - 1), Mat.bar_stab_of_pathIdem hPpid]
        . intro _ i j hij v hv
          rw [hkm1, evalMat_repWord_B_pow B u0 (K - 1)] at hv
          cases extract_powMat1_edges W (K - 1) i j v hv with | intro es hes =>
          have hv_le := path_cycle_decomp_bound_zero hy0.2.2.1 hPpid hij theta
            (le_maxMatNat W) es.length es (Nat.le_refl _) (by omega) hes.2.1 hes.2.2.1
          rw [hes.2.2.2] at hv_le
          have h1 : s * v + s <= s * (qBSize * theta) + s := by
            have := Nat.mul_le_mul_left s hv_le; omega
          have h2 : s * (qBSize * theta) + s = s * (theta * qBSize + 1) := by
            rw [Nat.mul_comm qBSize theta, Nat.mul_add, Nat.mul_one]
          have h3 : s * (theta * qBSize + 1) <= K :=
            Nat.mul_le_mul_right (theta * qBSize + 1) (Nat.le_succ s)
          have h4 : K <= K * y0 := Nat.le_mul_of_pos_right K hy0_pos
          omega
      | infty =>
        have hP' : Prop91WitnessProp A B p p .infty P := by rw [<- hyc]; exact hP.2
        have hf := prop9_1_flat_infty hDet B hPpid hP'
        refine Exists.intro p (Exists.intro Omega.infty (Exists.intro p (Exists.intro (Mat.stab P)
          (And.intro rfl (And.intro hf.1 (fun s => ?_))))))
        cases hf.2 s with | intro ws hws => cases hws with | intro xs hxs =>
        refine Exists.intro ws (Exists.intro xs (And.intro hxs.1 (And.intro hxs.2.1 (And.intro ?_ ?_))))
        . rw [hxs.2.2.1, Mat.bar_flat_of_pathIdem hPpid, Mat.bar_stab_of_pathIdem hPpid]
        . intro _ i j hij v hv
          exact hxs.2.2.2 rfl i j (Omega.le_trans (Mat.flat_le_stab hPpid i j) hij) v hv
  | @flat x hx hpid ihx =>
    rcases ihx with rfl | hwx
    . left; rfl
    . cases hwx with | intro p h1 => cases h1 with | intro y h2 =>
      cases h2 with | intro q h3 => cases h3 with | intro P hP =>
      rw [hP.1] at hpid |-
      cases hpid with | intro hpq hPpid =>
      subst hpq
      dsimp only [SemigroupElem.flat]; rw [ite_eq_left rfl]; right
      cases hyc : y with
      | negInf => exact absurd hyc hP.2.1
      | zero | one =>
        refine Exists.intro p (Exists.intro y (Exists.intro p (Exists.intro (Mat.flat P)
          (And.intro ?_ (And.intro hP.2.1 (fun s => ?_))))))
        . rw [hyc]
        . cases hP.2.2 s with | intro us hus => cases hus with | intro ys hys =>
          refine Exists.intro us (Exists.intro ys (And.intro hys.1 (And.intro ?_ (And.intro ?_ ?_))))
          . exact hys.2.1
          . rw [hys.2.2.1, Mat.bar_flat_of_pathIdem hPpid]
          . intro hinf; rw [hyc] at hinf; cases hyc <;> cases hinf
      | infty =>
        have hP' : Prop91WitnessProp A B p p .infty P := by rw [<- hyc]; exact hP.2
        exact Exists.intro p (Exists.intro Omega.infty (Exists.intro p (Exists.intro (Mat.flat P)
          (And.intro rfl (prop9_1_flat_infty hDet B hPpid hP')))))

/-- Proposition 9.1 (`Theorem 5.4 (2) -> (1)`): any witness of non-domination in `M_{A,B}`
    refutes `MaxPlusAutomaton.BigO A B`. -/
theorem prop9_1_witness_not_bigO {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize} (hB : B.IsTotal)
    {g : SemigroupElem qASize qBSize Omega} (hw : IsWitness A B g) :
    Not (MaxPlusAutomaton.BigO A B) := by
  intro hbig
  cases hbig with | intro c hc =>
  have hwc := (isWitness_iff A B g).mp hw
  cases hwc.2 with | intro p hp1 => cases hp1 with | intro q hq1 =>
  cases hq1 with | intro M hM => cases hM with | intro hg hrest =>
  cases hrest with | intro hp hrest2 => cases hrest2 with | intro hq hMle =>
  rcases prop9_1_inMAsymAB hDet B hwc.1 with hbot | hprop
  . rw [hg] at hbot; cases hbot
  . cases hprop with | intro p' hp1' => cases hp1' with | intro x' hx1' =>
    cases hx1' with | intro q' hq1' => cases hq1' with | intro M' hM' =>
    have heq := hg.symm.trans hM'.1
    injection heq with hpeq hxeq hqeq hMeq
    subst hpeq; subst hxeq; subst hqeq; subst hMeq
    let s := c * (2 * lambdaA B + 1) + 1
    cases hM'.2.2 s with | intro ws hws => cases hws with | intro xs hxs =>
    have hA_eq := MaxPlusAutomaton.det_eval_eq_of_path hDet ws p q hp
      (by rw [hxs.1]; intro h; cases h)
    cases hai : A.init p with
    | negInf => exact absurd hai hp
    | fin ia =>
      cases haf : A.final q with
      | negInf => exact absurd haf hq
      | fin fa =>
        have hAe : A.eval ws = NMax.fin (ia + (xs + fa)) := by
          rw [hA_eq, hxs.1, hai, haf]; rfl
        cases hc.2 ws with
        | inl hneg => rw [hAe] at hneg; cases hneg
        | inr hfin =>
          cases hfin with | intro na hna => cases hna with | intro nb hnb =>
          have hna_eq : na = ia + (xs + fa) := by
            have h1 := hnb.1.symm.trans hAe; injection h1
          cases MaxPlusAutomaton.exists_eval_path ws (hB ws) with | intro i hi =>
          cases hi with | intro j hj =>
          cases hbi : B.init i with
          | negInf => exact absurd hbi hj.1
          | fin bi =>
            cases hbf : B.final j with
            | negInf => exact absurd hbf hj.2.2.1
            | fin bj =>
              cases hbm : B.evalMat ws i j with
              | negInf => exact absurd hbm hj.2.1
              | fin bij =>
                have hnb_eq : nb = bi + (bij + bj) := by
                  have h1 := hnb.2.1.symm.trans hj.2.2.2
                  rw [hbi, hbf, hbm] at h1; injection h1
                have hbi_le := init_le_lambdaA B i bi hbi
                have hbj_le := final_le_lambdaA B j bj hbf
                have hxs_bound := hxs.2.2.2 rfl i j (hMle i j hj.1 hj.2.2.1) bij hbm
                have hcs : c <= s := by
                  have : c * 1 <= c * (2 * lambdaA B + 1) := Nat.mul_le_mul_left c (Nat.succ_pos _)
                  dsimp only [s]; omega
                have hcbij : c * bij <= s * bij := Nat.mul_le_mul_right bij hcs
                have hcb : c * nb + c = c * bij + c * (bi + bj + 1) := by
                  rw [hnb_eq]; simp only [Nat.mul_add, Nat.mul_one]; omega
                have hcb2 : c * (bi + bj + 1) <= c * (2 * lambdaA B + 1) :=
                  Nat.mul_le_mul_left c (by omega)
                have hle_na := hnb.2.2
                have hs_lt : c * (2 * lambdaA B + 1) < s := by
                  dsimp only [s]; exact Nat.lt_succ_self _
                omega

/-! ## Section 4: Characterization Theorems (`Theorem 5.4`, `Theorem 5.3`, `Theorem 5.1`) -/

/-- Theorem 5.4 (4-way Big-O equivalence for deterministic `A` and total `B`):
    (1) `A` is not big-O of `B`,
    (2) there exists a witness of non-domination in `M_{A,B}`,
    (3) there exists a tractable witness of non-domination in `M_{A,B}`,
    (4) some nonempty word has a valid factorization tree of height `<= 3 * |barM_{A,B}|` with a fault. -/
theorem thm5_4_equivalences {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize} (hB : B.IsTotal) :
    let P1 := Not (MaxPlusAutomaton.BigO A B)
    let P2 := exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g
    let P3 := exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g
    let P4 := exists (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
      ValidWordFactTree A B t /\ wordTreeWord t = a :: as /\
      Not (A.init (wordTreeSrc t) = NMax.negInf) /\
      Not (A.final (wordTreeDst t) = NMax.negInf) /\
      wordTreeHeight t <= 3 * mBarABCard A B /\
      HasFault B (rootContributors B (wordTreeMat B t)) t
    (P1 <-> P2) /\ (P2 <-> P3) /\ (P3 <-> P4) /\ (P1 <-> P4) := by
  have h14 : Not (MaxPlusAutomaton.BigO A B) ->
      exists (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
        ValidWordFactTree A B t /\ wordTreeWord t = a :: as /\
        Not (A.init (wordTreeSrc t) = NMax.negInf) /\
        Not (A.final (wordTreeDst t) = NMax.negInf) /\
        wordTreeHeight t <= 3 * mBarABCard A B /\
        HasFault B (rootContributors B (wordTreeMat B t)) t := by
    intro hnb
    exact Classical.byContradiction fun hno =>
      hnb (prop7_1_no_fault_bigO hDet hB (fun a as t hv hw hi hf hht hfault =>
        hno (Exists.intro a (Exists.intro as (Exists.intro t (And.intro hv (And.intro hw
          (And.intro hi (And.intro hf (And.intro (Nat.le_trans hht (Nat.sub_le _ _)) hfault))))))))))
  have h43 : (exists (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
        ValidWordFactTree A B t /\ wordTreeWord t = a :: as /\
        Not (A.init (wordTreeSrc t) = NMax.negInf) /\
        Not (A.final (wordTreeDst t) = NMax.negInf) /\
        wordTreeHeight t <= 3 * mBarABCard A B /\
        HasFault B (rootContributors B (wordTreeMat B t)) t) ->
      exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g := by
    intro h; cases h with | intro a ha => cases ha with | intro as has =>
    cases has with | intro t ht =>
    exact prop8_1_fault_tractable_witness hB ht.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
  have h32 : (exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g) ->
      exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g := by
    intro h; cases h with | intro g hg => exact Exists.intro g (tractableWitness_isWitness hg)
  have h21 : (exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g) ->
      Not (MaxPlusAutomaton.BigO A B) := by
    intro h; cases h with | intro g hg => exact prop9_1_witness_not_bigO hDet hB hg
  exact And.intro (Iff.intro (fun h => h32 (h43 (h14 h))) h21)
    (And.intro (Iff.intro (fun h => h43 (h14 (h21 h))) h32)
      (And.intro (Iff.intro (fun h => h14 (h21 (h32 h))) h43)
        (Iff.intro h14 (fun h => h21 (h32 (h43 h))))))

/-- Theorem 5.3 (tractable-witness and general-witness characterization for deterministic `A`
    and total `B`). -/
theorem thm5_3_tractable_iff {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize} (hB : B.IsTotal) :
    (MaxPlusAutomaton.BigO A B <->
      Not (exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g)) /\
    (MaxPlusAutomaton.BigO A B <->
      Not (exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g)) := by
  have heq := thm5_4_equivalences hDet hB
  have h12 : MaxPlusAutomaton.BigO A B <->
      Not (exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g) :=
    Iff.intro (fun hb hw => heq.1.mpr hw hb)
      (fun hnw => Classical.byContradiction fun hnb => hnw (heq.1.mp hnb))
  have h13 : MaxPlusAutomaton.BigO A B <->
      Not (exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g) :=
    Iff.intro (fun hb ht => heq.1.mpr (heq.2.1.mpr ht) hb)
      (fun hnt => Classical.byContradiction fun hnb => hnt (heq.2.1.mp (heq.1.mp hnb)))
  exact And.intro h12 h13

/-- Theorem 5.1 (witness characterization for deterministic `A` and total `B`). -/
theorem thm5_1_witness_iff {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize} (hB : B.IsTotal) :
    MaxPlusAutomaton.BigO A B <->
      Not (exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g) :=
  (thm5_3_tractable_iff hDet hB).1

private theorem inMAsymAB_empty_sigma_bot {sigmaSize qASize qBSize : Nat}
    (h0 : sigmaSize = 0) (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {g : SemigroupElem qASize qBSize Omega} (hg : InMAsymAB A B g) : g = .bot := by
  subst h0
  induction hg with
  | gen a _ _ => exact Fin.elim0 a
  | mul _ _ ihx ihy =>
    rw [ihx, ihy]; rfl
  | stab _ _ ih =>
    rw [ih]; rfl
  | flat _ _ ih =>
    rw [ih]; rfl

/-- Unrestricted Big-O characterization (`Theorem 5.1` combined with `Proposition 3.3`):
    for arbitrary `A` and `B` (including `sigmaSize = 0`), `A` is big-O of `B` iff
    `DomSub A B` holds and the determinized totalized pair admits no tractable witness
    (equivalently, no witness). -/
theorem thm5_1_unrestricted_bigO {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    let A' := MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero A)
    let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero B)
    (MaxPlusAutomaton.BigO A B <->
      (MaxPlusAutomaton.DomSub A B /\
       Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsTractableWitness A' B' g))) /\
    (MaxPlusAutomaton.BigO A B <->
      (MaxPlusAutomaton.DomSub A B /\
       Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsWitness A' B' g))) := by
  let A' := MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero A)
  let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero B)
  have hDet : A'.IsDeterministic := MaxPlusAutomaton.detReduceA_isDeterministic _
  have hTot : B'.IsTotal := MaxPlusAutomaton.detReduceB_isTotal _ _ (MaxPlusAutomaton.totalizeZero_isTotal B)
  cases Nat.eq_zero_or_pos sigmaSize with
  | inl h0 =>
    have hnoW : Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsWitness A' B' g) := by
      intro hw; cases hw with | intro g hg =>
      have hg' := (isWitness_iff A' B' g).mp hg
      have hbot := inMAsymAB_empty_sigma_bot (by rw [h0, Nat.zero_mul]) A' B' hg'.1
      cases hg'.2 with | intro p hp => cases hp with | intro q hq => cases hq with | intro M hM =>
      rw [hM.1] at hbot; cases hbot
    have hnoTW : Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsTractableWitness A' B' g) :=
      fun ht => hnoW (by cases ht with | intro g hg => exact Exists.intro g (tractableWitness_isWitness hg))
    have hdom_iff : MaxPlusAutomaton.BigO A B <-> MaxPlusAutomaton.DomSub A B := by
      subst h0
      constructor
      . intro hbig w ha
        cases hbig with | intro c hc =>
        cases hc.2 w with
        | inl he => exact absurd he ha
        | inr hf => cases hf with | intro na hna => cases hna with | intro nb hnb =>
          rw [hnb.2.1]; intro h0; cases h0
      . intro hdom
        cases ha : A.eval [] with
        | negInf =>
          refine Exists.intro 1 (And.intro Nat.zero_lt_one (fun w => ?_))
          cases w with
          | nil => left; exact ha
          | cons a _ => exact Fin.elim0 a
        | fin na =>
          have hneB := hdom [] (by rw [ha]; intro h; cases h)
          cases hb : B.eval [] with
          | negInf => exact absurd hb hneB
          | fin nb =>
            refine Exists.intro (na + 1) (And.intro (Nat.succ_pos na) (fun w => ?_))
            cases w with
            | nil =>
              right
              refine Exists.intro na (Exists.intro nb (And.intro ha (And.intro hb (by omega))))
            | cons a _ => exact Fin.elim0 a
    exact And.intro
      (Iff.intro (fun h => And.intro (hdom_iff.mp h) hnoTW) (fun h => hdom_iff.mpr h.1))
      (Iff.intro (fun h => And.intro (hdom_iff.mp h) hnoW) (fun h => hdom_iff.mpr h.1))
  | inr hpos =>
    have htot := MaxPlusAutomaton.prop3_3_totalize hpos A B
    have hdet := MaxPlusAutomaton.prop3_3_det (MaxPlusAutomaton.totalizeZero A) (MaxPlusAutomaton.totalizeZero B)
    have h53 := thm5_3_tractable_iff hDet hTot
    have h_tw : MaxPlusAutomaton.BigO A B <->
        (MaxPlusAutomaton.DomSub A B /\
         Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsTractableWitness A' B' g)) := by
      constructor
      . intro hb
        have ht1 := htot.mp hb
        exact And.intro ht1.1 (h53.2.mp (hdet.mp ht1.2))
      . intro h
        exact htot.mpr (And.intro h.1 (hdet.mpr (h53.2.mpr h.2)))
    have h_w : MaxPlusAutomaton.BigO A B <->
        (MaxPlusAutomaton.DomSub A B /\
         Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsWitness A' B' g)) := by
      constructor
      . intro hb
        have ht1 := htot.mp hb
        exact And.intro ht1.1 (h53.1.mp (hdet.mp ht1.2))
      . intro h
        exact htot.mpr (And.intro h.1 (hdet.mpr (h53.1.mpr h.2)))
    exact And.intro h_tw h_w

end PNP.DaviaudPT25
