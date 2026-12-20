/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25FactorisationAndContributorsCore

/-!
# No-Fault Factorization Trees Imply Big-O (Section 7)

This module formalizes Section 7 (`Proposition 7.1` and its Big-O corollary) of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Uniform Automaton Weight Bound and `boundC` (Section 1):**
   - `lambdaA` bounding all initial, final, and transition weights of `A` (`>= 1`) and `boundC`
     giving `(4 * |Q_B| + 4)^h * Lambda`.
2. **Contributor Value Maximum and Partial Equivalence Bucketing (Section 2):**
   - `maxContribVal`, canonical partial-equivalence representatives `equivRep` on idempotent
     matrices over `OmegaBar`, parity-separated path reconstruction `idem_bucket_bound`, and the
     boundary-child `>= 1` bridge `idem_children_valB_ge_one`.
3. **Contrapositive `(1) -> (4)` Big-O Theorem (Section 3):**
   - `prop7_1_tree_bound` and `prop7_1_no_fault_bigO` handling both empty and nonempty words.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Uniform Weight Bound `lambdaA`, `boundC`, and `finSum` Utilities -/

private def nmaxToNat : NMax -> Nat
  | .negInf => 0
  | .fin n => n

private theorem le_finMax_nat {n : Nat} (f : Fin n -> Nat) (i : Fin n) :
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

private def finSum (n : Nat) (f : Fin n -> Nat) : Nat :=
  finFold n 0 (fun i acc => acc + f i)

private theorem finSum_le {n : Nat} {f g : Fin n -> Nat} (hle : forall i, f i <= g i) :
    finSum n f <= finSum n g := by
  have go : forall (k : Nat) (hk : k <= n),
      finFoldAux 0 (fun i acc => acc + f i) k hk <= finFoldAux 0 (fun i acc => acc + g i) k hk := by
    intro k; induction k with
    | zero => intro _; exact Nat.le_refl _
    | succ k ih =>
      intro hk; simp only [finFoldAux]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (hle (Fin.mk k hk))
  exact go n (Nat.le_refl n)

private theorem finSum_mul_left (c n : Nat) (f : Fin n -> Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  have go : forall (k : Nat) (hk : k <= n),
      finFoldAux 0 (fun i acc => acc + c * f i) k hk =
      c * finFoldAux 0 (fun i acc => acc + f i) k hk := by
    intro k; induction k with
    | zero => intro _; simp [finFoldAux]
    | succ k ih => intro hk; simp only [finFoldAux]; rw [ih (Nat.le_of_succ_le hk), Nat.mul_add]
  exact go n (Nat.le_refl n)

private theorem finSum_add (n : Nat) (f g : Fin n -> Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  have go : forall (k : Nat) (hk : k <= n),
      finFoldAux 0 (fun i acc => acc + (f i + g i)) k hk =
      finFoldAux 0 (fun i acc => acc + f i) k hk + finFoldAux 0 (fun i acc => acc + g i) k hk := by
    intro k; induction k with
    | zero => intro _; simp [finFoldAux]
    | succ k ih => intro hk; simp only [finFoldAux]; rw [ih (Nat.le_of_succ_le hk)]; omega
  exact go n (Nat.le_refl n)

private theorem finSum_le_mul_const (n : Nat) (f : Fin n -> Nat) (b : Nat)
    (hb : forall i, f i <= b) : finSum n f <= n * b := by
  have go : forall (k : Nat) (hk : k <= n),
      finFoldAux 0 (fun i acc => acc + f i) k hk <= k * b := by
    intro k; induction k with
    | zero => intro _; simp [finFoldAux]
    | succ k ih =>
      intro hk; simp only [finFoldAux]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hb (Fin.mk k hk)
      have hmul : (k + 1) * b = k * b + b := Nat.succ_mul k b
      omega
  exact go n (Nat.le_refl n)

private theorem finSum_comm (m n : Nat) (h : Fin m -> Fin n -> Nat) :
    finSum m (fun i => finSum n (fun j => h i j)) =
    finSum n (fun j => finSum m (fun i => h i j)) := by
  have go : forall (k : Nat) (hk : k <= m),
      finFoldAux 0 (fun i acc => acc + finSum n (fun j => h i j)) k hk =
      finSum n (fun j => finFoldAux 0 (fun i acc => acc + h i j) k hk) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [finFoldAux]
      symm
      have gz : forall (r : Nat) (hr : r <= n),
          finFoldAux 0 (fun _ acc => acc + 0) r hr = 0 := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr => intro hr; simp only [finFoldAux]; rw [ihr (Nat.le_of_succ_le hr)]
      exact gz n (Nat.le_refl n)
    | succ k ih =>
      intro hk; simp only [finFoldAux]
      rw [ih (Nat.le_of_succ_le hk), <- finSum_add]
  exact go m (Nat.le_refl m)

private theorem finSum_succ_head {n : Nat} (f : Fin (n + 1) -> Nat) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (Fin.succ i)) := by
  have go : forall (k : Nat) (hk : k <= n),
      finFoldAux 0 (fun i acc => acc + f i) (k + 1) (Nat.succ_le_succ hk) =
      f 0 + finFoldAux 0 (fun i acc => acc + f (Fin.succ i)) k hk := by
    intro k; induction k with
    | zero => intro _; simp [finFoldAux]
    | succ k ih =>
      intro hk
      change finFoldAux 0 (fun i acc => acc + f i) (k + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hk)) +
          f (Fin.mk (k + 1) (Nat.succ_le_succ hk)) =
        f 0 + (finFoldAux 0 (fun i acc => acc + f (Fin.succ i)) k (Nat.le_of_succ_le hk) +
          f (Fin.succ (Fin.mk k hk)))
      rw [ih (Nat.le_of_succ_le hk)]
      have hsucc : Fin.mk (k + 1) (Nat.succ_le_succ hk) = Fin.succ (Fin.mk k hk) := rfl
      rw [hsucc]; omega
  exact go n (Nat.le_refl n)

private theorem finSum_cons {alpha : Type} (x : alpha) (xs : List alpha)
    (f : (i : Nat) -> i < (x :: xs).length -> Nat) :
    finSum (x :: xs).length (fun i => f i.val i.isLt) =
    f 0 (Nat.succ_pos xs.length) +
      finSum xs.length (fun i => f (i.val + 1) (Nat.succ_lt_succ i.isLt)) :=
  finSum_succ_head (fun i : Fin (xs.length + 1) => f i.val i.isLt)

/-- Uniform upper bound `Lambda >= 1` over all initial, final, and transition weights of `A`. -/
def lambdaA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) : Nat :=
  Nat.max 1 (Nat.max
    (finMax qASize 0 Nat.max (fun p => nmaxToNat (A.init p)))
    (Nat.max (finMax qASize 0 Nat.max (fun q => nmaxToNat (A.final q)))
      (finMax sigmaSize 0 Nat.max (fun a =>
        finMax qASize 0 Nat.max (fun p =>
          finMax qASize 0 Nat.max (fun q => nmaxToNat (A.trans a p q)))))))

/-- `lambdaA A >= 1`. -/
theorem one_le_lambdaA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    1 <= lambdaA A :=
  Nat.le_max_left 1 _

/-- Every finite initial weight of `A` is bounded by `lambdaA A`. -/
theorem init_le_lambdaA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (p : Fin qASize) (n : Nat) (h : A.init p = NMax.fin n) : n <= lambdaA A := by
  have h1 : nmaxToNat (A.init p) <= finMax qASize 0 Nat.max (fun r => nmaxToNat (A.init r)) :=
    le_finMax_nat (fun r => nmaxToNat (A.init r)) p
  rw [h] at h1; dsimp only [nmaxToNat] at h1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-- Every finite final weight of `A` is bounded by `lambdaA A`. -/
theorem final_le_lambdaA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (q : Fin qASize) (n : Nat) (h : A.final q = NMax.fin n) : n <= lambdaA A := by
  have h1 : nmaxToNat (A.final q) <= finMax qASize 0 Nat.max (fun r => nmaxToNat (A.final r)) :=
    le_finMax_nat (fun r => nmaxToNat (A.final r)) q
  rw [h] at h1; dsimp only [nmaxToNat] at h1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Every finite transition weight of `A` is bounded by `lambdaA A`. -/
theorem trans_le_lambdaA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (a : Fin sigmaSize) (p q : Fin qASize) (n : Nat) (h : A.trans a p q = NMax.fin n) :
    n <= lambdaA A := by
  have h1 : nmaxToNat (A.trans a p q) <=
      finMax qASize 0 Nat.max (fun q' => nmaxToNat (A.trans a p q')) :=
    le_finMax_nat (fun q' => nmaxToNat (A.trans a p q')) q
  have h2 := Nat.le_trans h1 (le_finMax_nat (fun p' =>
    finMax qASize 0 Nat.max (fun q' => nmaxToNat (A.trans a p' q'))) p)
  have h3 := Nat.le_trans h2 (le_finMax_nat (fun a' =>
    finMax qASize 0 Nat.max (fun p' =>
      finMax qASize 0 Nat.max (fun q' => nmaxToNat (A.trans a' p' q')))) a)
  rw [h] at h3; dsimp only [nmaxToNat] at h3
  exact Nat.le_trans h3 (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Height-indexed linear bound coefficient `c_h = (4 * qBSize + 4)^h * lam`. -/
def boundC (qBSize lam h : Nat) : Nat := (4 * qBSize + 4) ^ h * lam

private theorem boundC_succ (qBSize lam h : Nat) :
    boundC qBSize lam (h + 1) = (4 * qBSize + 4) * boundC qBSize lam h := by
  dsimp only [boundC]; rw [Nat.pow_succ, Nat.mul_comm ((4 * qBSize + 4) ^ h) (4 * qBSize + 4), Nat.mul_assoc]

private theorem two_mul_boundC_le (qBSize lam h : Nat) :
    2 * boundC qBSize lam h <= boundC qBSize lam (h + 1) := by
  rw [boundC_succ]; exact Nat.mul_le_mul_right _ (by omega)

private theorem boundC_mono (qBSize lam : Nat) {h1 h2 : Nat} (hle : h1 <= h2) :
    boundC qBSize lam h1 <= boundC qBSize lam h2 := by
  dsimp only [boundC]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle)

/-! ## Section 2: Contributors, Boundary-Child Bridge, and Equivalence Bucketing -/

/-- Maximum `B`-matrix weight over contributor pairs `(i, j)` with `C i j = true`. -/
def maxContribVal {qBSize : Nat} (M : Mat NMax qBSize qBSize) (C : ContribMatrix qBSize) : Nat :=
  finMax qBSize 0 Nat.max fun i =>
    finMax qBSize 0 Nat.max fun j => if C i j then nmaxToNat (M i j) else 0

private theorem le_maxContribVal {qBSize : Nat} (M : Mat NMax qBSize qBSize)
    (C : ContribMatrix qBSize) (i j : Fin qBSize) (hij : C i j = true) (v : Nat)
    (hv : M i j = NMax.fin v) : v <= maxContribVal M C := by
  have h1 : (if C i j then nmaxToNat (M i j) else 0) <=
      finMax qBSize 0 Nat.max (fun j' => if C i j' then nmaxToNat (M i j') else 0) :=
    le_finMax_nat (fun j' => if C i j' then nmaxToNat (M i j') else 0) j
  have h2 := Nat.le_trans h1 (le_finMax_nat (fun i' =>
    finMax qBSize 0 Nat.max (fun j' => if C i' j' then nmaxToNat (M i' j') else 0)) i)
  rw [hij, ite_eq_left rfl, hv] at h2; dsimp only [nmaxToNat] at h2
  exact h2

private theorem exists_eq_finMax_nat {n : Nat} (hn : 0 < n) (f : Fin n -> Nat) :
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

private theorem exists_attains_maxContribVal {qBSize : Nat}
    {M : Mat NMax qBSize qBSize} {C : ContribMatrix qBSize}
    (hc : ContribValid (Mat.barNMax M) C) :
    exists i j : Fin qBSize, C i j = true /\ M i j = NMax.fin (maxContribVal M C) := by
  cases hc.2 with | intro i0 hi0 => cases hi0 with | intro j0 hij0 =>
  have hq : 0 < qBSize := i0.pos
  cases exists_eq_finMax_nat hq (fun i =>
      finMax qBSize 0 Nat.max fun j => if C i j then nmaxToNat (M i j) else 0) with | intro i hi =>
  cases exists_eq_finMax_nat hq (fun j => if C i j then nmaxToNat (M i j) else 0) with | intro j hj =>
  have hval : maxContribVal M C = if C i j then nmaxToNat (M i j) else 0 := by
    dsimp only [maxContribVal]; exact hi.trans hj
  by_cases hcij : C i j = true
  . rw [hcij, ite_eq_left rfl] at hval
    have hne := hc.1 i j hcij
    cases hm : M i j with
    | negInf => exfalso; apply hne; dsimp only [Mat.barNMax]; rw [hm]; rfl
    | fin v =>
      rw [hm] at hval; dsimp only [nmaxToNat] at hval
      exact Exists.intro i (Exists.intro j (And.intro hcij (by rw [hm, hval])))
  . have hzero : maxContribVal M C = 0 := by
      rw [ite_eq_right (fun h => hcij h)] at hval; exact hval
    have hne0 := hc.1 i0 j0 hij0
    cases hm0 : M i0 j0 with
    | negInf => exfalso; apply hne0; dsimp only [Mat.barNMax]; rw [hm0]; rfl
    | fin v0 =>
      have hv0_le := le_maxContribVal M C i0 j0 hij0 v0 hm0
      rw [hzero] at hv0_le
      have hv0z : v0 = 0 := Nat.le_zero.mp hv0_le
      rw [hv0z] at hm0
      exact Exists.intro i0 (Exists.intro j0 (And.intro hij0 (by rw [hm0, hzero])))

private theorem mat_barNMax_ne_negInf_iff {m n : Nat} (M : Mat NMax m n) (i : Fin m) (j : Fin n) :
    Not (Mat.barNMax M i j = OmegaBar.negInf) <-> Not (M i j = NMax.negInf) := by
  constructor
  . intro h1 h2; apply h1; dsimp only [Mat.barNMax]; rw [h2]; rfl
  . intro h1 h2; apply h1; exact (nmax_bar_eq_negInf_iff (M i j)).mp h2

private theorem lastStep_mem_local {alpha : Type} (hd : alpha) (tl : List alpha) :
    MemL (lastStep hd tl) (hd :: tl) := by
  induction tl generalizing hd with
  | nil => exact List.mem_cons_self
  | cons x xs ih => exact List.mem_cons_of_mem hd (ih x)

private theorem validWordFactTree_child_valA_one {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hv : ValidWordFactTree A B (.idem c0 c1 c2 cs))
    (hone : NMax.bar (.fin (wordTreeValA (.idem c0 c1 c2 cs))) = OmegaBar.one)
    {m : WordFactTree sigmaSize qASize} (hm : MemL m (c0 :: c1 :: c2 :: cs)) :
    NMax.bar (.fin (wordTreeValA m)) = OmegaBar.one := by
  have hvt := validWordFactTree_alpha_eq hv
  cases hv with | idem hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs =>
  have halpha_idem : wordTreeAlpha B (.idem c0 c1 c2 cs) = wordTreeAlpha B c0 := by
    dsimp only [wordTreeAlpha]
    rw [hc1, hid, hc2, hid]
    exact goList (wordTreeAlpha B c0) hid cs hcs
  have hm_alpha : wordTreeAlpha B m = wordTreeAlpha B c0 := by
    cases List.mem_cons.mp hm with
    | inl h0 => rw [h0]
    | inr hm1 => cases List.mem_cons.mp hm1 with
      | inl h1 => rw [h1]; exact hc1
      | inr hm2 => cases List.mem_cons.mp hm2 with
        | inl h2 => rw [h2]; exact hc2
        | inr h3 => exact hcs m h3
  have hvm : ValidWordFactTree A B m := by
    cases List.mem_cons.mp hm with
    | inl h0 => rw [h0]; exact hvc0
    | inr hm1 => cases List.mem_cons.mp hm1 with
      | inl h1 => rw [h1]; exact hvc1
      | inr hm2 => cases List.mem_cons.mp hm2 with
        | inl h2 => rw [h2]; exact hvc2
        | inr h3 => exact hvcs m h3
  have heq := (validWordFactTree_alpha_eq hvm).symm.trans (hm_alpha.trans (halpha_idem.symm.trans hvt))
  injection heq with _ hx _ _
  rw [hone] at hx
  exact hx
where
  goList (e : SemigroupElem qASize qBSize OmegaBar) (hid : e.IsIdempotent) :
      forall (ds : List (WordFactTree sigmaSize qASize)),
        (forall c, MemL c ds -> wordTreeAlpha B c = e) ->
        wordTreeListAlpha B e ds = e
    | [], _ => rfl
    | d :: ds, hds => by
      simp only [wordTreeListAlpha]
      rw [hds d List.mem_cons_self, hid]
      exact goList e hid ds (fun c hc => hds c (List.mem_cons_of_mem d hc))

private theorem idem_children_valB_ge_one {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize}
    {c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hv : ValidWordFactTree A B (.idem c0 c1 c2 cs))
    (hc : ContribValid (wordTreeMat B (.idem c0 c1 c2 cs)) C)
    (hnf : Not (HasFault B C (.idem c0 c1 c2 cs)))
    (hone : NMax.bar (.fin (wordTreeValA (.idem c0 c1 c2 cs))) = OmegaBar.one) :
    let mids := (splitMiddleAndLast c1 c2 cs).1
    let cLast := (splitMiddleAndLast c1 c2 cs).2
    let M := wordTreeMat B c0
    (1 <= maxContribVal (wordTreeValB B c0) (contribBinLeft M M C)) /\
    (1 <= maxContribVal (wordTreeValB B cLast) (contribBinRight M M C)) /\
    (forall m, MemL m mids -> 1 <= maxContribVal (wordTreeValB B m) (contribIdemMid M C)) := by
  have hi := validWordFactTree_idem_children_eq hv
  have hc_mid_valid : ContribValid (wordTreeMat B c0) (contribIdemMid (wordTreeMat B c0) C) :=
    contribValid_idemMid hi.2.2 (by rw [<- hi.1]; exact hc)
  have hm_ge : forall m, MemL m (splitMiddleAndLast c1 c2 cs).1 ->
      1 <= maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C) := by
    intro m hm
    have hnotfault : Not (IsFaultNode B (contribIdemMid (wordTreeMat B c0) C) m) :=
      fun hf => hnf (HasFault.idemMidFault hm hf)
    have hm_all := mem_splitMiddleAndLast_fst hm
    have hm_one : NMax.bar (.fin (wordTreeValA m)) = OmegaBar.one :=
      validWordFactTree_child_valA_one hv hone (List.mem_cons_of_mem c0 hm_all)
    have hex : exists i j : Fin qBSize,
        contribIdemMid (wordTreeMat B c0) C i j = true /\
        Not (wordTreeMat B m i j = OmegaBar.zero) :=
      Classical.byContradiction fun hno =>
        hnotfault (And.intro hm_one (fun i j hij => Classical.byContradiction fun hnz =>
          hno (Exists.intro i (Exists.intro j (And.intro hij hnz)))))
    cases hex with | intro i hi' => cases hi' with | intro j hj =>
    have hm_eq := hi.2.1 m (List.mem_cons_of_mem c0 hm_all)
    have hne : Not (wordTreeMat B m i j = OmegaBar.negInf) := by
      rw [hm_eq]; exact hc_mid_valid.1 i j hj.1
    have hbar_one : wordTreeMat B m i j = OmegaBar.one := by
      cases h0 : wordTreeMat B m i j with
      | negInf => exact absurd h0 hne
      | zero => exact absurd h0 hj.2
      | one => rfl
    cases hvij : wordTreeValB B m i j with
    | negInf => exfalso; apply hne; change NMax.bar (wordTreeValB B m i j) = OmegaBar.negInf; rw [hvij]; rfl
    | fin v =>
      have hv1 : 1 <= v := by
        cases v with
        | zero =>
          change NMax.bar (wordTreeValB B m i j) = OmegaBar.one at hbar_one
          rw [hvij] at hbar_one; cases hbar_one
        | succ v' => exact Nat.succ_le_succ (Nat.zero_le v')
      exact Nat.le_trans hv1 (le_maxContribVal (wordTreeValB B m) _ i j hj.1 v hvij)
  have hex_mid_one : exists l k : Fin qBSize,
      contribIdemMid (wordTreeMat B c0) C l k = true /\ wordTreeMat B c0 l k = OmegaBar.one := by
    cases hm_ne : (splitMiddleAndLast c1 c2 cs).1 with
    | nil => have hne := splitMiddleAndLast_nonempty c1 c2 cs; rw [hm_ne] at hne; simp at hne
    | cons m0 _ =>
      have hm0 : MemL m0 (splitMiddleAndLast c1 c2 cs).1 := by rw [hm_ne]; exact List.mem_cons_self
      have hm0_all := mem_splitMiddleAndLast_fst hm0
      have hm0_one := validWordFactTree_child_valA_one hv hone (List.mem_cons_of_mem c0 hm0_all)
      have hnf0 : Not (IsFaultNode B (contribIdemMid (wordTreeMat B c0) C) m0) :=
        fun hf => hnf (HasFault.idemMidFault hm0 hf)
      have hex : exists l k : Fin qBSize,
          contribIdemMid (wordTreeMat B c0) C l k = true /\
          Not (wordTreeMat B m0 l k = OmegaBar.zero) :=
        Classical.byContradiction fun hno =>
          hnf0 (And.intro hm0_one (fun l k hlk => Classical.byContradiction fun hnz =>
            hno (Exists.intro l (Exists.intro k (And.intro hlk hnz)))))
      cases hex with | intro l hl => cases hl with | intro k hk =>
      have hm0_eq := hi.2.1 m0 (List.mem_cons_of_mem c0 hm0_all)
      have hlk_one : wordTreeMat B c0 l k = OmegaBar.one := by
        have hne := hc_mid_valid.1 l k hk.1
        cases h0 : wordTreeMat B c0 l k with
        | negInf => exact absurd h0 hne
        | zero => exfalso; apply hk.2; rw [hm0_eq]; exact h0
        | one => rfl
      exact Exists.intro l (Exists.intro k (And.intro hk.1 hlk_one))
  cases hex_mid_one with | intro l hl => cases hl with | intro k hk =>
  cases (mem_contribIdemMid_iff (wordTreeMat B c0) C l k).mp hk.1 with | intro i hi0 =>
  cases hi0 with | intro j hj0 =>
  refine And.intro ?_ (And.intro ?_ hm_ge)
  . have hMik_le := Mat.add_le_mul srOmegaBar (wordTreeMat B c0) (wordTreeMat B c0) i l k
    rw [hi.2.2, hk.2] at hMik_le
    have hMik_one : wordTreeMat B c0 i k = OmegaBar.one := by
      cases h0 : wordTreeMat B c0 i l with
      | negInf => exact absurd h0 hj0.2.1
      | zero | one =>
        rw [h0] at hMik_le
        cases h1 : wordTreeMat B c0 i k <;> rw [h1] at hMik_le <;> cases hMik_le <;> rfl
    have hfirst : contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C i k = true :=
      (mem_contribBinLeft_iff _ _ _ _ _).mpr (Exists.intro j (And.intro hj0.1
        (And.intro (by rw [hMik_one]; intro h; cases h) hj0.2.2.1)))
    cases hv0 : wordTreeValB B c0 i k with
    | negInf =>
      exfalso; change NMax.bar (wordTreeValB B c0 i k) = OmegaBar.one at hMik_one
      rw [hv0] at hMik_one; cases hMik_one
    | fin v =>
      have hv1 : 1 <= v := by
        cases v with
        | zero =>
          change NMax.bar (wordTreeValB B c0 i k) = OmegaBar.one at hMik_one
          rw [hv0] at hMik_one; cases hMik_one
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.le_trans hv1 (le_maxContribVal (wordTreeValB B c0) _ i k hfirst v hv0)
  . have hMlj_le := Mat.add_le_mul srOmegaBar (wordTreeMat B c0) (wordTreeMat B c0) l k j
    rw [hi.2.2, hk.2] at hMlj_le
    have hMlj_one : wordTreeMat B c0 l j = OmegaBar.one := by
      cases h0 : wordTreeMat B c0 k j with
      | negInf => exact absurd h0 hj0.2.2.1
      | zero | one =>
        rw [h0] at hMlj_le
        cases h1 : wordTreeMat B c0 l j <;> rw [h1] at hMlj_le <;> cases hMlj_le <;> rfl
    have hlast_mem : MemL (splitMiddleAndLast c1 c2 cs).2 (c0 :: c1 :: c2 :: cs) := by
      rw [splitMiddleAndLast_last_eq]; exact List.mem_cons_of_mem c0 (lastStep_mem_local c1 (c2 :: cs))
    have hlast_eq := hi.2.1 _ hlast_mem
    have hlast_c : contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C l j = true :=
      (mem_contribBinRight_iff _ _ _ _ _).mpr (Exists.intro i (And.intro hj0.1
        (And.intro hj0.2.1 (by rw [hMlj_one]; intro h; cases h))))
    cases hv0 : wordTreeValB B (splitMiddleAndLast c1 c2 cs).2 l j with
    | negInf =>
      exfalso; have h2 : wordTreeMat B (splitMiddleAndLast c1 c2 cs).2 l j = OmegaBar.negInf := by
        change NMax.bar (wordTreeValB B _ l j) = OmegaBar.negInf; rw [hv0]; rfl
      rw [hlast_eq, hMlj_one] at h2; cases h2
    | fin v =>
      have hv1 : 1 <= v := by
        cases v with
        | zero =>
          have h2 : wordTreeMat B (splitMiddleAndLast c1 c2 cs).2 l j = OmegaBar.zero := by
            change NMax.bar (wordTreeValB B _ l j) = OmegaBar.zero; rw [hv0]; rfl
          rw [hlast_eq, hMlj_one] at h2; cases h2
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.le_trans hv1 (le_maxContribVal (wordTreeValB B _) _ l j hlast_c v hv0)

private def equivSymRel {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) (a b : Fin qBSize) : Bool :=
  decide (Not (M a b = OmegaBar.negInf) /\ Not (M b a = OmegaBar.negInf))

private theorem equivSymRel_mem_trans {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) {a b c : Fin qBSize}
    (hab : equivSymRel M a b = true) (hbc : equivSymRel M b c = true) :
    equivSymRel M a c = true := by
  have hab' := of_decide_eq_true hab
  have hbc' := of_decide_eq_true hbc
  refine decide_eq_true (And.intro ?_ ?_)
  . intro h0
    have hle := Mat.add_le_mul srOmegaBar M M a b c
    rw [hid, h0] at hle
    cases ha : M a b <;> cases hb : M b c <;>
      first | exact hab'.1 ha | exact hbc'.1 hb | (rw [ha, hb] at hle; cases hle)
  . intro h0
    have hle := Mat.add_le_mul srOmegaBar M M c b a
    rw [hid, h0] at hle
    cases hc : M c b <;> cases hb : M b a <;>
      first | exact hbc'.2 hc | exact hab'.2 hb | (rw [hc, hb] at hle; cases hle)

private theorem equivSymRel_of_contrib {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) {C : ContribMatrix qBSize} {im jm : Fin qBSize}
    (hm : contribIdemMid M C im jm = true) :
    equivSymRel M im im = true /\ equivSymRel M jm jm = true /\ equivSymRel M im jm = true := by
  cases (mem_contribIdemMid_iff M C im jm).mp hm with | intro _ hi =>
  cases hi with | intro _ hj =>
  have hij : equivSymRel M im jm = true := decide_eq_true (And.intro hj.2.2.2.1 hj.2.2.2.2)
  have hji : equivSymRel M jm im = true := decide_eq_true (And.intro hj.2.2.2.2 hj.2.2.2.1)
  exact And.intro (equivSymRel_mem_trans hid hij hji)
    (And.intro (equivSymRel_mem_trans hid hji hij) hij)

private def findFirstEquiv {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) (a : Fin qBSize) :
    List (Fin qBSize) -> Fin qBSize
  | [] => a
  | r :: rs => if equivSymRel M a r then r else findFirstEquiv M a rs

private def equivRep {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) (a : Fin qBSize) : Fin qBSize :=
  findFirstEquiv M a (allFin qBSize).reverse

private theorem equivRep_spec {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (a : Fin qBSize) (haa : equivSymRel M a a = true) :
    equivSymRel M a (equivRep M a) = true := by
  dsimp only [equivRep]
  have go : forall (xs : List (Fin qBSize)), MemL a xs ->
      equivSymRel M a (findFirstEquiv M a xs) = true := by
    intro xs hmem; induction xs with
    | nil => cases hmem
    | cons r rs ih =>
      simp only [findFirstEquiv]
      by_cases h : equivSymRel M a r = true
      . rw [ite_eq_left h]; exact h
      . have hne : Not (equivSymRel M a r = true) := h
        rw [ite_eq_right (fun heq => hne heq)]
        cases List.mem_cons.mp hmem with
        | inl har => rw [<- har] at hne; exact absurd haa hne
        | inr hrs => exact ih hrs
  exact go (allFin qBSize).reverse (List.mem_reverse.mpr (mem_allFin a))

private theorem equivRep_eq_of_rel {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) {a b : Fin qBSize} (hab : equivSymRel M a b = true) :
    equivRep M a = equivRep M b := by
  have hab' := of_decide_eq_true hab
  have hba : equivSymRel M b a = true := decide_eq_true (And.intro hab'.2 hab'.1)
  have hmem_a : MemL a (allFin qBSize).reverse := List.mem_reverse.mpr (mem_allFin a)
  have go : forall xs : List (Fin qBSize),
      (exists r, MemL r xs /\ equivSymRel M a r = true) ->
      findFirstEquiv M a xs = findFirstEquiv M b xs := by
    intro xs hex; induction xs with
    | nil => cases hex with | intro r hr => cases hr.1
    | cons r rs ih =>
      simp only [findFirstEquiv]
      by_cases ha : equivSymRel M a r = true
      . have hb : equivSymRel M b r = true := equivSymRel_mem_trans hid hba ha
        rw [ite_eq_left ha, ite_eq_left hb]
      . have hb : Not (equivSymRel M b r = true) := fun hbr =>
          ha (equivSymRel_mem_trans hid hab hbr)
        rw [ite_eq_right ha, ite_eq_right hb]
        cases hex with | intro r0 hr0 =>
        cases List.mem_cons.mp hr0.1 with
        | inl heq => rw [heq] at hr0; exact absurd hr0.2 ha
        | inr hrs => exact ih (Exists.intro r0 (And.intro hrs hr0.2))
  exact go (allFin qBSize).reverse (Exists.intro a (And.intro hmem_a (equivSymRel_mem_trans hid hab hba)))

private theorem omegaBar_ne_negInf_of_pow_ge {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) {i j : Fin qBSize} (hM : Not (M i j = OmegaBar.negInf))
    {cs : List (WordFactTree sigmaSize qASize)} (hcs : 1 <= cs.length)
    (hmat : forall c, MemL c cs -> wordTreeMat B c = M) :
    exists s : Nat -> Fin qBSize, s 0 = i /\ s cs.length = j /\
      forall idx : Nat, (hidx : idx < cs.length) ->
        Not (wordTreeValB B (cs[idx]'hidx) (s idx) (s (idx + 1)) = NMax.negInf) := by
  have go : forall (k : Nat), 1 <= k -> forall a b : Fin qBSize, Not (M a b = OmegaBar.negInf) ->
      exists s : Nat -> Fin qBSize, s 0 = a /\ s k = b /\
        forall idx : Nat, idx < k -> Not (M (s idx) (s (idx + 1)) = OmegaBar.negInf) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro a b hab
      cases k with
      | zero =>
        refine Exists.intro (fun n => if n = 0 then a else b) (And.intro rfl (And.intro rfl ?_))
        intro idx hidx; have h0 : idx = 0 := Nat.lt_one_iff.mp hidx; subst h0; exact hab
      | succ k' =>
        rw [<- hid] at hab
        cases Mat.exists_eq_mul srOmegaBar a.pos M M a b with | intro mid hmid =>
        change Mat.mul srOmegaBar M M a b = OmegaBar.add (M a mid) (M mid b) at hmid
        rw [hmid] at hab
        have hne1 : Not (M a mid = OmegaBar.negInf) := fun h0 => by apply hab; rw [h0]; rfl
        have hne2 : Not (M mid b = OmegaBar.negInf) := fun h0 => by
          apply hab; rw [h0]; cases M a mid <;> rfl
        cases ih (Nat.succ_pos k') a mid hne1 with | intro s hs =>
        refine Exists.intro (fun n => if n <= k' + 1 then s n else b) (And.intro ?_ (And.intro ?_ ?_))
        . dsimp only; rw [ite_eq_left (Nat.zero_le _)]; exact hs.1
        . dsimp only; have hgt : Not (k' + 1 + 1 <= k' + 1) := by omega
          rw [ite_eq_right hgt]
        . intro idx hidx
          by_cases hlt : idx < k' + 1
          . dsimp only
            have hle1 : idx <= k' + 1 := Nat.le_of_lt hlt
            have hle2 : idx + 1 <= k' + 1 := hlt
            rw [ite_eq_left hle1, ite_eq_left hle2]
            exact hs.2.2 idx hlt
          . have heq : idx = k' + 1 := by omega
            subst heq; dsimp only
            rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega : Not (k' + 1 + 1 <= k' + 1)), hs.2.1]
            exact hne2
  cases go cs.length hcs i j hM with | intro s hs =>
  refine Exists.intro s (And.intro hs.1 (And.intro hs.2.1 ?_))
  intro idx hidx
  have hcm : wordTreeMat B (cs[idx]'hidx) = M := hmat _ (List.getElem_mem hidx)
  have hne := hs.2.2 idx hidx
  rw [<- hcm] at hne
  exact (mat_barNMax_ne_negInf_iff (wordTreeValB B (cs[idx]'hidx)) (s idx) (s (idx + 1))).mp hne

private theorem valB_prod_path_ge_sum {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    forall (ds : List (WordFactTree sigmaSize qASize)) (s : Nat -> Fin qBSize) (acc : Mat NMax qBSize qBSize)
      (st : Nat) (wAcc : Nat),
      acc (s 0) (s st) = NMax.fin wAcc ->
      (forall idx : Nat, (hidx : idx < ds.length) ->
        Not (wordTreeValB B (ds[idx]'hidx) (s (st + idx)) (s (st + idx + 1)) = NMax.negInf)) ->
      exists tot : Nat,
        wordTreeListValB B acc ds (s 0) (s (st + ds.length)) = NMax.fin tot /\
        wAcc + finSum ds.length (fun idx =>
          nmaxToNat (wordTreeValB B (ds[idx.val]'idx.isLt) (s (st + idx.val)) (s (st + idx.val + 1)))) <= tot := by
  intro ds; induction ds with
  | nil =>
    intro s acc st wAcc hacc _
    simp only [List.length_nil, Nat.add_zero, wordTreeListValB, finSum, finFold, finFoldAux]
    exact Exists.intro wAcc (And.intro hacc (Nat.le_refl _))
  | cons d ds ih =>
    intro s acc st wAcc hacc hne
    have hd_ne := hne 0 (Nat.succ_pos _)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hd_ne
    cases hd_v : wordTreeValB B d (s st) (s (st + 1)) with
    | negInf => exact absurd hd_v hd_ne
    | fin vd =>
      have hmul_le : NMax.le (NMax.fin (wAcc + vd))
          (Mat.mul srNMax acc (wordTreeValB B d) (s 0) (s (st + 1))) := by
        have hle := Mat.add_le_mul srNMax acc (wordTreeValB B d) (s 0) (s st) (s (st + 1))
        rw [hacc, hd_v] at hle; exact hle
      cases hm : Mat.mul srNMax acc (wordTreeValB B d) (s 0) (s (st + 1)) with
      | negInf => rw [hm] at hmul_le; cases hmul_le
      | fin wNext =>
        have hw_le : wAcc + vd <= wNext := by rw [hm] at hmul_le; exact hmul_le
        have hne' : forall idx : Nat, (hidx : idx < ds.length) ->
            Not (wordTreeValB B (ds[idx]'hidx) (s ((st + 1) + idx)) (s ((st + 1) + idx + 1)) = NMax.negInf) := by
          intro idx hidx
          have h1 : s ((st + 1) + idx) = s (st + (idx + 1)) := congrArg s (by omega)
          have h2 : s ((st + 1) + idx + 1) = s (st + (idx + 1) + 1) := congrArg s (by omega)
          rw [h1, h2]; exact hne (idx + 1) (Nat.succ_lt_succ hidx)
        cases ih s (Mat.mul srNMax acc (wordTreeValB B d)) (st + 1) wNext hm hne' with | intro tot htot =>
        refine Exists.intro tot (And.intro ?_ ?_)
        . have hlen : st + (d :: ds).length = (st + 1) + ds.length := by simp; omega
          rw [hlen]; exact htot.1
        . have hcons := finSum_cons d ds (fun i hi =>
              nmaxToNat (wordTreeValB B ((d :: ds)[i]'hi) (s (st + i)) (s (st + i + 1))))
          have h0 : nmaxToNat (wordTreeValB B ((d :: ds)[0]'(Nat.succ_pos ds.length))
              (s (st + 0)) (s (st + 0 + 1))) = vd := by
            simp only [List.getElem_cons_zero, Nat.add_zero, hd_v, nmaxToNat]
          have htail : (fun idx : Fin ds.length => nmaxToNat (wordTreeValB B
              ((d :: ds)[idx.val + 1]'(Nat.succ_lt_succ idx.isLt))
              (s (st + (idx.val + 1))) (s (st + (idx.val + 1) + 1)))) =
              (fun idx : Fin ds.length => nmaxToNat (wordTreeValB B (ds[idx.val]'idx.isLt)
                (s (st + 1 + idx.val)) (s (st + 1 + idx.val + 1)))) := by
            funext idx
            have h1 : s (st + (idx.val + 1)) = s (st + 1 + idx.val) := congrArg s (by omega)
            have h2 : s (st + (idx.val + 1) + 1) = s (st + 1 + idx.val + 1) := congrArg s (by omega)
            rw [h1, h2]; simp only [List.getElem_cons_succ]
          rw [hcons, h0, htail]
          exact Nat.le_trans (by omega) htot.2

private theorem idem_valB_at_path {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize)
    (c0 c1 c2 : WordFactTree sigmaSize qASize) (cs : List (WordFactTree sigmaSize qASize))
    (s : Nat -> Fin qBSize)
    (hne : forall idx : Nat, (hidx : idx < (c0 :: c1 :: c2 :: cs).length) ->
      Not (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx]'hidx) (s idx) (s (idx + 1)) = NMax.negInf)) :
    exists tot : Nat,
      wordTreeValB B (.idem c0 c1 c2 cs) (s 0) (s (c0 :: c1 :: c2 :: cs).length) = NMax.fin tot /\
      finSum (c0 :: c1 :: c2 :: cs).length (fun idx =>
        nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx.val]'idx.isLt)
          (s idx.val) (s (idx.val + 1)))) <= tot := by
  have h0_ne := hne 0 (Nat.succ_pos _)
  simp only [List.getElem_cons_zero] at h0_ne
  cases hv0 : wordTreeValB B c0 (s 0) (s 1) with
  | negInf => exact absurd hv0 h0_ne
  | fin v0 =>
    have h1_ne := hne 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1_ne
    cases hv1 : wordTreeValB B c1 (s 1) (s 2) with
    | negInf => exact absurd hv1 h1_ne
    | fin v1 =>
      have h2_ne := hne 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2_ne
      cases hv2 : wordTreeValB B c2 (s 2) (s 3) with
      | negInf => exact absurd hv2 h2_ne
      | fin v2 =>
        have hm01 := Mat.add_le_mul srNMax (wordTreeValB B c0) (wordTreeValB B c1) (s 0) (s 1) (s 2)
        rw [hv0, hv1] at hm01
        cases h01 : Mat.mul srNMax (wordTreeValB B c0) (wordTreeValB B c1) (s 0) (s 2) with
        | negInf => rw [h01] at hm01; cases hm01
        | fin w01 =>
          have hm012 := Mat.add_le_mul srNMax (Mat.mul srNMax (wordTreeValB B c0) (wordTreeValB B c1))
            (wordTreeValB B c2) (s 0) (s 2) (s 3)
          rw [h01, hv2] at hm012
          cases h012 : Mat.mul srNMax (Mat.mul srNMax (wordTreeValB B c0) (wordTreeValB B c1))
              (wordTreeValB B c2) (s 0) (s 3) with
          | negInf => rw [h012] at hm012; cases hm012
          | fin w012 =>
            have hle01 : v0 + v1 <= w01 := by rw [h01] at hm01; exact hm01
            have hle012 : w01 + v2 <= w012 := by rw [h012] at hm012; exact hm012
            have hle_012 : v0 + v1 + v2 <= w012 := by omega
            have hne_cs : forall idx : Nat, (hidx : idx < cs.length) ->
                Not (wordTreeValB B (cs[idx]'hidx) (s (3 + idx)) (s (3 + idx + 1)) = NMax.negInf) := by
              intro idx hidx
              have h1 : s (3 + idx) = s (idx + 3) := congrArg s (by omega)
              have h2 : s (3 + idx + 1) = s (idx + 3 + 1) := congrArg s (by omega)
              rw [h1, h2]; exact hne (idx + 3) (by simp; omega)
            cases valB_prod_path_ge_sum B cs s
                (Mat.mul srNMax (Mat.mul srNMax (wordTreeValB B c0) (wordTreeValB B c1))
                  (wordTreeValB B c2)) 3 w012 h012 hne_cs with | intro tot htot =>
            refine Exists.intro tot (And.intro ?_ ?_)
            . have hlen : (c0 :: c1 :: c2 :: cs).length = 3 + cs.length := by simp; omega
              rw [hlen]; exact htot.1
            . have hcons0 := finSum_cons c0 (c1 :: c2 :: cs) (fun i hi =>
                nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[i]'hi) (s i) (s (i + 1))))
              have hcons1 := finSum_cons c1 (c2 :: cs) (fun i hi =>
                nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[i + 1]'(Nat.succ_lt_succ hi))
                  (s (i + 1)) (s (i + 1 + 1))))
              have hcons2 := finSum_cons c2 cs (fun i hi =>
                nmaxToNat (wordTreeValB B
                  ((c0 :: c1 :: c2 :: cs)[i + 1 + 1]'(Nat.succ_lt_succ (Nat.succ_lt_succ hi)))
                  (s (i + 1 + 1)) (s (i + 1 + 1 + 1))))
              have hv0' : nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[0]'(Nat.succ_pos _))
                  (s 0) (s (0 + 1))) = v0 := by
                simp only [List.getElem_cons_zero, Nat.zero_add, hv0, nmaxToNat]
              have hv1' : nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[0 + 1]'(by simp))
                  (s (0 + 1)) (s (0 + 1 + 1))) = v1 := by
                simp only [List.getElem_cons_succ, List.getElem_cons_zero, hv1, nmaxToNat]
              have hv2' : nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[0 + 1 + 1]'(by simp))
                  (s (0 + 1 + 1)) (s (0 + 1 + 1 + 1))) = v2 := by
                simp only [List.getElem_cons_succ, List.getElem_cons_zero, hv2, nmaxToNat]
              have htail : (fun idx : Fin cs.length => nmaxToNat (wordTreeValB B
                  ((c0 :: c1 :: c2 :: cs)[idx.val + 1 + 1 + 1]'(Nat.succ_lt_succ
                    (Nat.succ_lt_succ (Nat.succ_lt_succ idx.isLt))))
                  (s (idx.val + 1 + 1 + 1)) (s (idx.val + 1 + 1 + 1 + 1)))) =
                  (fun idx : Fin cs.length => nmaxToNat (wordTreeValB B (cs[idx.val]'idx.isLt)
                    (s (3 + idx.val)) (s (3 + idx.val + 1)))) := by
                funext idx
                have h1 : s (idx.val + 1 + 1 + 1) = s (3 + idx.val) := congrArg s (by omega)
                have h2 : s (idx.val + 1 + 1 + 1 + 1) = s (3 + idx.val + 1) := congrArg s (by omega)
                rw [h1, h2]; simp only [List.getElem_cons_succ]
              rw [hcons0, hcons1, hcons2, hv0', hv1', hv2', htail]
              exact Nat.le_trans (by omega) htot.2

private def inBucket {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (M : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) (mids : List (WordFactTree sigmaSize qASize))
    (r : Fin qBSize) (parity : Bool) (k : Nat) (hk : k < mids.length) : Bool :=
  let m := mids[k]'hk
  (decide (k % 2 = 0) == parity) &&
  ((allFin qBSize).any (fun im => (allFin qBSize).any fun jm =>
    contribIdemMid M C im jm &&
    decide (wordTreeValB B m im jm = NMax.fin (maxContribVal (wordTreeValB B m) (contribIdemMid M C))) &&
    decide (equivRep M im = r)))

private theorem idem_bucket_bound {sigmaSize qASize qBSize lam h_child : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize)
    {C : ContribMatrix qBSize}
    {c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hi_mat : wordTreeMat B (.idem c0 c1 c2 cs) = wordTreeMat B c0 /\
      (forall c, MemL c (c0 :: c1 :: c2 :: cs) -> wordTreeMat B c = wordTreeMat B c0) /\
      Mat.IsIdempotent (wordTreeMat B c0))
    (r : Fin qBSize) (parity : Bool)
    (hstep : forall m, MemL m (splitMiddleAndLast c1 c2 cs).1 ->
      wordTreeValA m <= 2 * boundC qBSize lam h_child *
        maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C)) :
    let mids := (splitMiddleAndLast c1 c2 cs).1
    let M := wordTreeMat B c0
    finSum mids.length (fun idx =>
      if inBucket B M C mids r parity idx.val idx.isLt then wordTreeValA (mids[idx.val]'idx.isLt) else 0) <=
    2 * boundC qBSize lam h_child * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
  intro mids M
  have hid := hi_mat.2.2
  let cLast := (splitMiddleAndLast c1 c2 cs).2
  let allKids := c0 :: c1 :: c2 :: cs
  have hall_eq : c0 :: (mids ++ [cLast]) = allKids := by
    dsimp only [mids, cLast, allKids]; rw [splitMiddleAndLast_append]
  have hall_len : allKids.length = mids.length + 2 := by rw [<- hall_eq]; simp
  let picked : List (Subtype (fun k : Nat => k < mids.length)) :=
    (List.finRange mids.length).filterMap fun k =>
      if h : inBucket B M C mids r parity k.val k.isLt = true then some (Subtype.mk k.val k.isLt) else none
  have hpick_all : forall p : Subtype (fun k : Nat => k < mids.length),
      MemL p picked -> inBucket B M C mids r parity p.1 p.2 = true := by
    intro p hp; simp only [picked, List.mem_filterMap] at hp
    cases hp with | intro k hk =>
    by_cases hb : inBucket B M C mids r parity k.val k.isLt = true
    . rw [dite_eq_left hb] at hk; injection hk.2 with hsub; rw [<- hsub]; exact hb
    . rw [dite_eq_right hb] at hk; cases hk.2
  by_cases hne_pick : picked = []
  . have hzero : finSum mids.length (fun idx =>
        if inBucket B M C mids r parity idx.val idx.isLt then wordTreeValA (mids[idx.val]'idx.isLt) else 0) = 0 := by
      have hle0 := finSum_le_mul_const mids.length (fun idx =>
        if inBucket B M C mids r parity idx.val idx.isLt then wordTreeValA (mids[idx.val]'idx.isLt) else 0) 0
        (fun idx => by
          cases hbin : inBucket B M C mids r parity idx.val idx.isLt with
          | false => rw [ite_eq_right (fun h => by cases h)]; exact Nat.le_refl 0
          | true =>
            exfalso
            have hmem : MemL (Subtype.mk idx.val idx.isLt) picked := by
              simp only [picked, List.mem_filterMap]
              refine Exists.intro idx (And.intro (List.mem_finRange _) ?_)
              rw [dite_eq_left hbin]
            rw [hne_pick] at hmem; cases hmem)
      rw [Nat.mul_zero] at hle0; exact Nat.le_zero.mp hle0
    rw [hzero]; exact Nat.zero_le _
  . have hinB_witness : forall k (hk : k < mids.length), inBucket B M C mids r parity k hk = true ->
        exists im jm : Fin qBSize,
          contribIdemMid M C im jm = true /\
          wordTreeValB B (mids[k]'hk) im jm =
            NMax.fin (maxContribVal (wordTreeValB B (mids[k]'hk)) (contribIdemMid M C)) /\
          equivRep M im = r /\ equivRep M jm = r := by
      intro k hk hbk; dsimp only [inBucket] at hbk
      have hb2 := (Bool.and_eq_true _ _).mp hbk
      cases List.any_eq_true.mp hb2.2 with | intro im him =>
      cases List.any_eq_true.mp him.2 with | intro jm hjm =>
      have ha1 := (Bool.and_eq_true _ _).mp hjm.2
      have ha2 := (Bool.and_eq_true _ _).mp ha1.1
      have hm_rel := (equivSymRel_of_contrib hid ha2.1).2.2
      have hrep_j := (equivRep_eq_of_rel hid hm_rel).symm.trans (of_decide_eq_true ha1.2)
      exact Exists.intro im (Exists.intro jm (And.intro ha2.1 (And.intro (of_decide_eq_true ha2.2)
        (And.intro (of_decide_eq_true ha1.2) hrep_j))))
    cases hp0 : picked with
    | nil => exact absurd hp0 hne_pick
    | cons p0 _ =>
      have hp0_mem : MemL p0 picked := by rw [hp0]; exact List.mem_cons_self
      cases hinB_witness p0.1 p0.2 (hpick_all p0 hp0_mem) with | intro im0 hm0 =>
      cases hm0 with | intro jm0 hm0' =>
      cases (mem_contribIdemMid_iff M C im0 jm0).mp hm0'.1 with | intro i0 hi0 =>
      cases hi0 with | intro j0 hj0 =>
      let pairFor (idx : Nat) : Prod (Fin qBSize) (Fin qBSize) :=
        if h : idx < mids.length then
          if _ : inBucket B M C mids r parity idx h = true then
            let imOpt := (allFin qBSize).find? (fun im => (allFin qBSize).any fun jm =>
              contribIdemMid M C im jm &&
              decide (wordTreeValB B (mids[idx]'h) im jm =
                NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
              decide (equivRep M im = r))
            match imOpt with
            | none => (r, r)
            | some im =>
              let jmOpt := (allFin qBSize).find? (fun jm =>
                contribIdemMid M C im jm &&
                decide (wordTreeValB B (mids[idx]'h) im jm =
                  NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))))
              match jmOpt with
              | none => (im, r)
              | some jm => (im, jm)
          else (r, r)
        else (r, r)
      have hpairFor_spec : forall idx (h : idx < mids.length), inBucket B M C mids r parity idx h = true ->
          let p := pairFor idx
          contribIdemMid M C p.1 p.2 = true /\
          wordTreeValB B (mids[idx]'h) p.1 p.2 =
            NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)) /\
          equivRep M p.1 = r /\ equivRep M p.2 = r := by
        intro idx h hb; dsimp only [pairFor]; rw [dite_eq_left h, dite_eq_left hb]
        have hfind1 : exists im, (allFin qBSize).find? (fun im => (allFin qBSize).any fun jm =>
            contribIdemMid M C im jm &&
            decide (wordTreeValB B (mids[idx]'h) im jm =
              NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
            decide (equivRep M im = r)) = some im := by
          cases hinB_witness idx h hb with | intro im0' hm0'' => cases hm0'' with | intro jm0' hm0''' =>
          have hany : ((allFin qBSize).any fun jm =>
              contribIdemMid M C im0' jm &&
              decide (wordTreeValB B (mids[idx]'h) im0' jm =
                NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
              decide (equivRep M im0' = r)) = true :=
            List.any_eq_true.mpr (Exists.intro jm0' (And.intro (mem_allFin jm0')
              ((Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr
                (And.intro hm0'''.1 (decide_eq_true hm0'''.2.1))) (decide_eq_true hm0'''.2.2.1)))))
          have goF : forall xs : List (Fin qBSize), (exists x, MemL x xs /\
              ((allFin qBSize).any fun jm =>
                contribIdemMid M C x jm &&
                decide (wordTreeValB B (mids[idx]'h) x jm =
                  NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
                decide (equivRep M x = r)) = true) ->
              exists x, xs.find? (fun x => (allFin qBSize).any fun jm =>
                contribIdemMid M C x jm &&
                decide (wordTreeValB B (mids[idx]'h) x jm =
                  NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
                decide (equivRep M x = r)) = some x := by
            intro xs hxs; induction xs with
            | nil => cases hxs with | intro x hx => cases hx.1
            | cons x xs ih =>
              simp only [List.find?]
              by_cases hc : ((allFin qBSize).any fun jm =>
                  contribIdemMid M C x jm &&
                  decide (wordTreeValB B (mids[idx]'h) x jm =
                    NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
                  decide (equivRep M x = r)) = true
              . rw [hc]; exact Exists.intro x rfl
              . have hcf : ((allFin qBSize).any fun jm =>
                    contribIdemMid M C x jm &&
                    decide (wordTreeValB B (mids[idx]'h) x jm =
                      NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
                    decide (equivRep M x = r)) = false := by cases h0 : ((allFin qBSize).any fun jm => _) <;> simp_all
                rw [hcf]; cases hxs with | intro y hy =>
                cases List.mem_cons.mp hy.1 with
                | inl hyx => rw [hyx] at hy; exact absurd hy.2 hc
                | inr hys => exact ih (Exists.intro y (And.intro hys hy.2))
          exact goF (allFin qBSize) (Exists.intro im0' (And.intro (mem_allFin im0') hany))
        cases hfind1 with
        | intro im him =>
        rw [him]
        cases List.any_eq_true.mp (List.find?_some (p := fun im => (allFin qBSize).any fun jm =>
            contribIdemMid M C im jm &&
            decide (wordTreeValB B (mids[idx]'h) im jm =
              NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C))) &&
            decide (equivRep M im = r)) him) with | intro jm0' hjm0' =>
        have hfind2 : exists jm, (allFin qBSize).find? (fun jm =>
            contribIdemMid M C im jm &&
            decide (wordTreeValB B (mids[idx]'h) im jm =
              NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) = some jm := by
          have ha1 := (Bool.and_eq_true _ _).mp hjm0'.2
          have goF2 : forall xs : List (Fin qBSize), (exists x, MemL x xs /\
              (contribIdemMid M C im x &&
              decide (wordTreeValB B (mids[idx]'h) im x =
                NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) = true) ->
              exists x, xs.find? (fun x =>
                contribIdemMid M C im x &&
                decide (wordTreeValB B (mids[idx]'h) im x =
                  NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) = some x := by
            intro xs hxs; induction xs with
            | nil => cases hxs with | intro x hx => cases hx.1
            | cons x xs ih =>
              simp only [List.find?]
              by_cases hc : (contribIdemMid M C im x &&
                  decide (wordTreeValB B (mids[idx]'h) im x =
                    NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) = true
              . rw [hc]; exact Exists.intro x rfl
              . have hcf : (contribIdemMid M C im x &&
                    decide (wordTreeValB B (mids[idx]'h) im x =
                      NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) = false := by
                  cases h0 : (_ && _) <;> simp_all
                rw [hcf]; cases hxs with | intro y hy =>
                cases List.mem_cons.mp hy.1 with
                | inl hyx => rw [hyx] at hy; exact absurd hy.2 hc
                | inr hys => exact ih (Exists.intro y (And.intro hys hy.2))
          exact goF2 (allFin qBSize) (Exists.intro jm0' (And.intro (mem_allFin jm0') ha1.1))
        cases hfind2 with
        | intro jm hjm =>
        dsimp only
        rw [hjm]
        have hjmp := (Bool.and_eq_true _ _).mp (List.find?_some (p := fun jm =>
          contribIdemMid M C im jm &&
          decide (wordTreeValB B (mids[idx]'h) im jm =
            NMax.fin (maxContribVal (wordTreeValB B (mids[idx]'h)) (contribIdemMid M C)))) hjm)
        have ha1 := (Bool.and_eq_true _ _).mp hjm0'.2
        have hrepi := of_decide_eq_true ha1.2
        have hm_rel := (equivSymRel_of_contrib hid hjmp.1).2.2
        exact And.intro hjmp.1 (And.intro (of_decide_eq_true hjmp.2)
          (And.intro hrepi ((equivRep_eq_of_rel hid hm_rel).symm.trans hrepi)))
      have hsegment : forall (aIdx bIdx : Nat) (u v : Fin qBSize),
          aIdx < bIdx -> bIdx <= mids.length + 2 -> Not (M u v = OmegaBar.negInf) ->
          exists sSeg : Nat -> Fin qBSize, sSeg aIdx = u /\ sSeg bIdx = v /\
            forall t : Nat, aIdx <= t -> t < bIdx -> forall (ht_all : t < allKids.length),
              Not (wordTreeValB B (allKids[t]'ht_all) (sSeg t) (sSeg (t + 1)) = NMax.negInf) := by
        intro aIdx bIdx u v hab hb huv
        let segTrees := (allKids.drop aIdx).take (bIdx - aIdx)
        have hseg_len : segTrees.length = bIdx - aIdx := by
          dsimp only [segTrees]; rw [List.length_take, List.length_drop, hall_len]; omega
        cases omegaBar_ne_negInf_of_pow_ge B hid huv (by rw [hseg_len]; omega)
            (fun c hc => hi_mat.2.1 c (List.mem_of_mem_drop (List.mem_of_mem_take hc))) with | intro f hf =>
        refine Exists.intro (fun t => f (t - aIdx)) (And.intro ?_ (And.intro ?_ ?_))
        . dsimp only; rw [Nat.sub_self]; exact hf.1
        . dsimp only; rw [<- hseg_len]; exact hf.2.1
        . intro t hat htb ht_all
          have hidx : t - aIdx < segTrees.length := by rw [hseg_len]; omega
          have hne_f := hf.2.2 (t - aIdx) hidx
          have htree_eq : segTrees[t - aIdx]'hidx = allKids[t]'ht_all := by
            dsimp only [segTrees]; rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [htree_eq] at hne_f
          have hplus : t - aIdx + 1 = (t + 1) - aIdx := by omega
          rw [hplus] at hne_f; exact hne_f
      have hinB_props : forall idx (hidx : idx < mids.length),
          inBucket B M C mids r parity idx hidx = true ->
          Not (M i0 (pairFor idx).1 = OmegaBar.negInf) /\
          Not (M (pairFor idx).2 j0 = OmegaBar.negInf) /\
          (forall idx2 (hidx2 : idx2 < mids.length),
            inBucket B M C mids r parity idx2 hidx2 = true ->
            Not (M (pairFor idx).2 (pairFor idx2).1 = OmegaBar.negInf)) := by
        intro idx hidx hb1
        have hp1 := hpairFor_spec idx hidx hb1
        have hself0 := (equivSymRel_of_contrib hid hm0'.1).1
        have hself1 := equivSymRel_of_contrib hid hp1.1
        have hr1 := equivRep_spec (pairFor idx).1 hself1.1
        have hr0 := equivRep_spec im0 hself0
        rw [hp1.2.2.1.trans hm0'.2.2.1.symm] at hr1
        have hr0' := of_decide_eq_true hr0
        have hrel_p1_im0 := equivSymRel_mem_trans hid hr1 (decide_eq_true (And.intro hr0'.2 hr0'.1))
        have hrel_p2_jm0 := equivSymRel_mem_trans hid
          (equivSymRel_mem_trans hid (decide_eq_true (And.intro (of_decide_eq_true hself1.2.2).2
            (of_decide_eq_true hself1.2.2).1)) hrel_p1_im0)
          (equivSymRel_of_contrib hid hm0'.1).2.2
        have hidM : Mat.mul srOmegaBar M M = M := hid
        have hi0_p1 : Not (M i0 (pairFor idx).1 = OmegaBar.negInf) := by
          intro h0; have hle := Mat.add_le_mul srOmegaBar M M i0 im0 (pairFor idx).1
          rw [hidM, h0] at hle; have hrel := (of_decide_eq_true hrel_p1_im0).2
          cases ha : M i0 im0 <;> cases hb : M im0 (pairFor idx).1 <;>
            first | exact hj0.2.1 ha | exact hrel hb | (rw [ha, hb] at hle; cases hle)
        have hp2_j0 : Not (M (pairFor idx).2 j0 = OmegaBar.negInf) := by
          intro h0; have hle := Mat.add_le_mul srOmegaBar M M (pairFor idx).2 jm0 j0
          rw [hidM, h0] at hle; have hrel := (of_decide_eq_true hrel_p2_jm0).1
          cases ha : M (pairFor idx).2 jm0 <;> cases hb : M jm0 j0 <;>
            first | exact hrel ha | exact hj0.2.2.1 hb | (rw [ha, hb] at hle; cases hle)
        refine And.intro hi0_p1 (And.intro hp2_j0 ?_)
        intro idx2 hidx2 hb2
        have hp2 := hpairFor_spec idx2 hidx2 hb2
        have hr2 := equivRep_spec (pairFor idx2).1 (equivSymRel_of_contrib hid hp2.1).1
        rw [hp2.2.2.1] at hr2
        have hr12 := equivRep_spec (pairFor idx).2 hself1.2.1
        rw [hp1.2.2.2] at hr12
        have hrel21' := of_decide_eq_true hr2
        exact (of_decide_eq_true (equivSymRel_mem_trans hid hr12
          (decide_eq_true (And.intro hrel21'.2 hrel21'.1)))).1
      have hbuild : forall (k : Nat) (hk : k <= mids.length),
          forall (nextPos : Nat) (nextState : Fin qBSize),
            (nextPos = mids.length + 1 /\ nextState = j0 \/
              exists hnp : nextPos < mids.length, k <= nextPos /\
                inBucket B M C mids r parity nextPos hnp = true /\ nextState = (pairFor nextPos).1) ->
            exists s : Nat -> Fin qBSize,
              s 0 = i0 /\ s (nextPos + 1) = nextState /\
              (forall t : Nat, t <= nextPos -> (ht_all : t < allKids.length) ->
                Not (wordTreeValB B (allKids[t]'ht_all) (s t) (s (t + 1)) = NMax.negInf)) /\
              (forall idx : Nat, (hidx : idx < k) ->
                inBucket B M C mids r parity idx (Nat.lt_of_lt_of_le hidx hk) = true ->
                s (idx + 1) = (pairFor idx).1 /\ s (idx + 2) = (pairFor idx).2) := by
        intro k; induction k with
        | zero =>
          intro hk nextPos nextState htarget
          have hnp_le : nextPos + 1 <= mids.length + 2 := by
            rcases htarget with hfull | hex
            . rw [hfull.1]; omega
            . cases hex with | intro _ h1 => omega
          have hiv : Not (M i0 nextState = OmegaBar.negInf) := by
            rcases htarget with hfull | hex
            . rw [hfull.2]
              have hidM : Mat.mul srOmegaBar M M = M := hid
              have hle := Mat.add_le_mul srOmegaBar M M i0 im0 j0
              rw [hidM] at hle; intro h0; rw [h0] at hle
              cases ha : M i0 im0 <;> cases hb : M im0 j0 <;>
                first | exact hj0.2.1 ha | (
                  have hm_ij : Not (M im0 j0 = OmegaBar.negInf) := by
                    intro h1; have hle2 := Mat.add_le_mul srOmegaBar M M im0 jm0 j0
                    rw [hidM, h1] at hle2
                    have hrel := of_decide_eq_true (equivSymRel_of_contrib hid hm0'.1).2.2
                    cases hc : M im0 jm0 <;> cases hd : M jm0 j0 <;>
                      first | exact hrel.1 hc | exact hj0.2.2.1 hd | (rw [hc, hd] at hle2; cases hle2)
                  exact hm_ij hb) | (rw [ha, hb] at hle; cases hle)
            . cases hex with | intro hnp h1 => rw [h1.2.2]; exact (hinB_props nextPos hnp h1.2.1).1
          cases hsegment 0 (nextPos + 1) i0 nextState (Nat.succ_pos _) hnp_le hiv with | intro s hs =>
          refine Exists.intro s (And.intro hs.1 (And.intro hs.2.1 (And.intro ?_ (fun idx hidx => by omega))))
          intro t ht ht_all; exact hs.2.2 t (Nat.zero_le t) (Nat.lt_succ_of_le ht) ht_all
        | succ k ih =>
          intro hk nextPos nextState htarget
          have hk_lt : k < mids.length := hk
          by_cases hb : inBucket B M C mids r parity k hk_lt = true
          . cases ih (Nat.le_of_succ_le hk) k (pairFor k).1
                (Or.inr (Exists.intro hk_lt (And.intro (Nat.le_refl k) (And.intro hb rfl)))) with | intro sL hsL =>
            have hgap_lt : k + 2 < nextPos + 1 := by
              rcases htarget with hfull | hex
              . rw [hfull.1]; omega
              . cases hex with | intro hnp h1 =>
                have hne_knp : Not (k + 1 = nextPos) := by
                  intro heq
                  have hb_k := (Bool.and_eq_true _ _).mp hb
                  have hb_np := (Bool.and_eq_true _ _).mp h1.2.1
                  have hpar : decide (k % 2 = 0) = decide (nextPos % 2 = 0) := by
                    cases parity <;> simp_all
                  rw [<- heq] at hpar
                  have hmod : k % 2 = 0 <-> (k + 1) % 2 = 0 := by
                    have h1m : decide (k % 2 = 0) = true <-> decide ((k + 1) % 2 = 0) = true := by rw [hpar]
                    simpa [decide_eq_true_iff] using h1m
                  omega
                have hkle := h1.1; omega
            have hnp_le : nextPos + 1 <= mids.length + 2 := by
              rcases htarget with hfull | hex
              . rw [hfull.1]; omega
              . cases hex with | intro _ h1 => omega
            have hseg_M : Not (M (pairFor k).2 nextState = OmegaBar.negInf) := by
              rcases htarget with hfull | hex
              . rw [hfull.2]; exact (hinB_props k hk_lt hb).2.1
              . cases hex with | intro hnp h1 =>
                rw [h1.2.2]; exact (hinB_props k hk_lt hb).2.2 nextPos hnp h1.2.1
            cases hsegment (k + 2) (nextPos + 1) (pairFor k).2 nextState hgap_lt hnp_le hseg_M with | intro sR hsR =>
            let s := fun t => if t <= k + 1 then sL t else sR t
            have hs_all : forall t : Nat, t <= nextPos -> (ht_all : t < allKids.length) ->
                Not (wordTreeValB B (allKids[t]'ht_all) (s t) (s (t + 1)) = NMax.negInf) := by
              intro t ht ht_all
              by_cases htl : t + 1 <= k + 1
              . dsimp only [s]; rw [ite_eq_left (by omega : t <= k + 1), ite_eq_left htl]
                exact hsL.2.2.1 t (by omega) ht_all
              . by_cases hteq : t = k + 1
                . subst hteq; dsimp only [s]
                  rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega : Not (k + 1 + 1 <= k + 1)), hsL.2.1, hsR.1]
                  have hmid_tree : allKids[k + 1]'ht_all = mids[k]'hk_lt := by
                    have heq : allKids[k + 1]'ht_all = (c0 :: (mids ++ [cLast]))[k + 1]'(by
                        rw [hall_eq]; exact ht_all) := by
                      congr 1; exact hall_eq.symm
                    simp only [List.getElem_cons_succ, List.getElem_append_left hk_lt] at heq; exact heq
                  rw [hmid_tree, (hpairFor_spec k hk_lt hb).2.1]; intro h0; cases h0
                . dsimp only [s]
                  rw [ite_eq_right (by omega : Not (t <= k + 1)), ite_eq_right (by omega : Not (t + 1 <= k + 1))]
                  exact hsR.2.2 t (by omega) (by omega) ht_all
            refine Exists.intro s (And.intro ?_ (And.intro ?_ (And.intro hs_all ?_)))
            . dsimp only [s]; rw [ite_eq_left (Nat.zero_le _)]; exact hsL.1
            . dsimp only [s]; rw [ite_eq_right (by omega)]; exact hsR.2.1
            . intro idx hidx hbi
              by_cases hidx_eq : idx = k
              . subst hidx_eq; dsimp only [s]
                rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega : Not (idx + 2 <= idx + 1)), hsL.2.1, hsR.1]
                exact And.intro rfl rfl
              . dsimp only [s]
                rw [ite_eq_left (by omega : idx + 1 <= k + 1), ite_eq_left (by omega : idx + 2 <= k + 1)]
                exact hsL.2.2.2 idx (by omega) hbi
          . have htarget' : nextPos = mids.length + 1 /\ nextState = j0 \/
                exists hnp : nextPos < mids.length, k <= nextPos /\
                  inBucket B M C mids r parity nextPos hnp = true /\ nextState = (pairFor nextPos).1 := by
              rcases htarget with hfull | hex
              . exact Or.inl hfull
              . cases hex with | intro hnp h1 =>
                exact Or.inr (Exists.intro hnp (And.intro (Nat.le_of_succ_le h1.1) h1.2))
            cases ih (Nat.le_of_succ_le hk) nextPos nextState htarget' with | intro s hs =>
            refine Exists.intro s (And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1 ?_)))
            intro idx hidx hbi
            by_cases hidx_eq : idx = k
            . subst hidx_eq; exact absurd hbi hb
            . exact hs.2.2.2 idx (by omega) hbi
      cases hbuild mids.length (Nat.le_refl _) (mids.length + 1) j0 (Or.inl (And.intro rfl rfl)) with | intro s hs =>
      have hlen_kids : (c0 :: c1 :: c2 :: cs).length = mids.length + 2 := hall_len
      cases idem_valB_at_path B c0 c1 c2 cs s (fun idx hidx =>
          hs.2.2.1 idx (by omega) hidx) with | intro tot htot =>
      have hval_tot : wordTreeValB B (.idem c0 c1 c2 cs) i0 j0 = NMax.fin tot := by
        rw [<- hs.1, <- hs.2.1, <- hall_len]; exact htot.1
      have htot_le := le_maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C i0 j0 hj0.1 tot hval_tot
      let gTerm : Fin mids.length -> Nat := fun idx =>
        if inBucket B M C mids r parity idx.val idx.isLt then
          nmaxToNat (wordTreeValB B (mids[idx.val]'idx.isLt) (s (idx.val + 1)) (s (idx.val + 2))) else 0
      let gAll : Fin allKids.length -> Nat := fun idx =>
        nmaxToNat (wordTreeValB B (allKids[idx.val]'idx.isLt) (s idx.val) (s (idx.val + 1)))
      have hsum_mid_le_all : finSum mids.length gTerm <= finSum allKids.length gAll := by
        have hgo : forall (k : Nat) (hk : k <= mids.length),
            finFoldAux 0 (fun idx acc => acc + gTerm idx) k hk <=
            finFoldAux 0 (fun idx acc => acc + gAll idx) (k + 1) (by omega) := by
          intro k; induction k with
          | zero => intro _; simp only [finFoldAux, Nat.zero_add]; exact Nat.zero_le _
          | succ k ihk =>
            intro hk; simp only [finFoldAux]
            refine Nat.add_le_add (ihk (Nat.le_of_succ_le hk)) ?_
            dsimp only [gTerm, gAll]
            by_cases hbk : inBucket B M C mids r parity k hk = true
            . rw [ite_eq_left hbk]
              have hall_k : allKids[k + 1]'(by omega) = mids[k]'hk := by
                have heq : allKids[k + 1]'(by omega) = (c0 :: (mids ++ [cLast]))[k + 1]'(by
                    rw [hall_eq]; omega) := by
                  congr 1; exact hall_eq.symm
                simp only [List.getElem_cons_succ, List.getElem_append_left hk] at heq; exact heq
              rw [hall_k]; exact Nat.le_refl _
            . rw [ite_eq_right hbk]; exact Nat.zero_le _
        have hmono : forall (k : Nat) (hk1 : k <= allKids.length) (hk2 : k + 1 <= allKids.length),
            finFoldAux 0 (fun idx acc => acc + gAll idx) k hk1 <=
            finFoldAux 0 (fun idx acc => acc + gAll idx) (k + 1) hk2 := by
          intro k hk1 hk2; simp only [finFoldAux]; exact Nat.le_add_right _ _
        have h2 := hmono (mids.length + 1) (by omega) (by omega)
        have hrew : finFoldAux 0 (fun idx acc => acc + gAll idx) (mids.length + 2) (by omega) =
            finSum allKids.length gAll := by
          dsimp only [finSum, finFold]
          have goC : forall (a b : Nat) (ha : a <= allKids.length) (hb : b <= allKids.length),
              a = b -> finFoldAux 0 (fun idx acc => acc + gAll idx) a ha =
                finFoldAux 0 (fun idx acc => acc + gAll idx) b hb := by
            intro a b ha hb hab; subst hab; rfl
          exact goC _ _ _ _ hall_len.symm
        rw [hrew] at h2
        exact Nat.le_trans (hgo mids.length (Nat.le_refl _)) h2
      have hterm_le := finSum_le (fun idx : Fin mids.length => by
        show (if inBucket B M C mids r parity idx.val idx.isLt then wordTreeValA (mids[idx.val]'idx.isLt) else 0) <=
          2 * boundC qBSize lam h_child * gTerm idx
        dsimp only [gTerm]
        by_cases hb : inBucket B M C mids r parity idx.val idx.isLt = true
        . rw [ite_eq_left hb, ite_eq_left hb]
          have hpair := hpairFor_spec idx.val idx.isLt hb
          have hss := hs.2.2.2 idx.val idx.isLt hb
          rw [hss.1, hss.2, hpair.2.1]
          exact hstep (mids[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
        . rw [ite_eq_right hb, ite_eq_right hb]; exact Nat.zero_le _)
      rw [finSum_mul_left] at hterm_le
      exact Nat.le_trans hterm_le (Nat.mul_le_mul_left _ (Nat.le_trans hsum_mid_le_all (Nat.le_trans htot.2 htot_le)))

/-! ## Section 3: Proposition 7.1 and `(1) -> (4)` Big-O Corollary -/

/-- Proposition 7.1: any node in a fault-free `WordFactTree` satisfies `valA(t) <= c_h * max_C ValB(t) + c_h`. -/
theorem prop7_1_tree_bound {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (B : MaxPlusAutomaton sigmaSize qBSize) :
    forall (t : WordFactTree sigmaSize qASize) (C : ContribMatrix qBSize),
      ValidWordFactTree A B t -> ContribValid (wordTreeMat B t) C -> Not (HasFault B C t) ->
      wordTreeValA t <=
        boundC qBSize (lambdaA A) (wordTreeHeight t) * maxContribVal (wordTreeValB B t) C +
        boundC qBSize (lambdaA A) (wordTreeHeight t) := by
  intro t C
  have go : forall (h : Nat) (t : WordFactTree sigmaSize qASize) (C : ContribMatrix qBSize),
      wordTreeHeight t <= h -> ValidWordFactTree A B t -> ContribValid (wordTreeMat B t) C ->
      Not (HasFault B C t) ->
      wordTreeValA t <=
        boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B t) C +
        boundC qBSize (lambdaA A) h := by
    intro h; induction h with
    | zero =>
      intro t C hh hv _ _
      cases t with
      | leaf s =>
        cases hv with | leaf _ hs =>
        have hval : wordTreeValA (.leaf s) <= lambdaA A := by
          dsimp only [wordTreeValA, wordTreeSteps, sumStepWt]; rw [Nat.add_zero]
          exact trans_le_lambdaA A s.letter s.src s.dst s.wt hs
        have hc0 : boundC qBSize (lambdaA A) 0 = lambdaA A := by
          dsimp only [boundC]; rw [Nat.pow_zero, Nat.one_mul]
        rw [hc0]; exact Nat.le_trans hval (Nat.le_add_left _ _)
      | bin _ _ => simp only [wordTreeHeight] at hh; omega
      | idem _ _ _ _ => simp only [wordTreeHeight] at hh; omega
    | succ h ih =>
      intro t C hh hv hc hnf
      cases t with
      | leaf s =>
        cases hv with | leaf _ hs =>
        have hval : wordTreeValA (.leaf s) <= lambdaA A := by
          dsimp only [wordTreeValA, wordTreeSteps, sumStepWt]; rw [Nat.add_zero]
          exact trans_le_lambdaA A s.letter s.src s.dst s.wt hs
        have hmono := boundC_mono qBSize (lambdaA A) (Nat.zero_le (h + 1))
        have hc0 : boundC qBSize (lambdaA A) 0 = lambdaA A := by
          dsimp only [boundC]; rw [Nat.pow_zero, Nat.one_mul]
        rw [hc0] at hmono
        exact Nat.le_trans (Nat.le_trans hval hmono) (Nat.le_add_left _ _)
      | bin l r =>
        cases hv with | bin hvl hvr _ =>
        have hm : wordTreeMat B (.bin l r) = Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) := by
          dsimp only [wordTreeMat, wordTreeValB]; exact Mat.barNMax_mul _ _
        have hcl := contribValid_binLeft hm hc
        have hcr := contribValid_binRight hm hc
        have hmax_lr : Nat.max (wordTreeHeight l) (wordTreeHeight r) <= h := by
          simp only [wordTreeHeight] at hh; omega
        have ihl := ih l _ (Nat.le_trans (Nat.le_max_left _ _) hmax_lr) hvl hcl (fun hf => hnf (HasFault.binL hf))
        have ihr := ih r _ (Nat.le_trans (Nat.le_max_right _ _) hmax_lr) hvr hcr (fun hf => hnf (HasFault.binR hf))
        have hsum : wordTreeValA (.bin l r) = wordTreeValA l + wordTreeValA r := by
          dsimp only [wordTreeValA, wordTreeSteps]
          have goSum : forall xs ys : List (RunStep sigmaSize qASize),
              sumStepWt (xs ++ ys) = sumStepWt xs + sumStepWt ys := by
            intro xs ys; induction xs with
            | nil => simp [sumStepWt]
            | cons _ _ ixs => simp [sumStepWt, ixs, Nat.add_assoc]
          exact goSum _ _
        cases exists_attains_maxContribVal (M := wordTreeValB B l) hcl with | intro d hd =>
        cases hd with | intro f hf =>
        cases (mem_contribBinLeft_iff _ _ _ _ _).mp hf.1 with | intro g hg =>
        cases hrfg : wordTreeValB B r f g with
        | negInf => exact absurd hrfg ((mat_barNMax_ne_negInf_iff (wordTreeValB B r) f g).mp hg.2.2)
        | fin vrg =>
          have hmul_le : maxContribVal (wordTreeValB B l) (contribBinLeft (wordTreeMat B l) (wordTreeMat B r) C) <=
              maxContribVal (wordTreeValB B (.bin l r)) C := by
            have hle := Mat.add_le_mul srNMax (wordTreeValB B l) (wordTreeValB B r) d f g
            rw [hf.2, hrfg] at hle
            cases hm_v : wordTreeValB B (.bin l r) d g with
            | negInf => change NMax.le _ (wordTreeValB B (.bin l r) d g) at hle; rw [hm_v] at hle; cases hle
            | fin vd =>
              have hle' : maxContribVal (wordTreeValB B l)
                  (contribBinLeft (wordTreeMat B l) (wordTreeMat B r) C) + vrg <= vd := by
                change NMax.le _ (wordTreeValB B (.bin l r) d g) at hle; rw [hm_v] at hle; exact hle
              exact Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans hle' (le_maxContribVal (wordTreeValB B (.bin l r)) C d g hg.1 vd hm_v))
          cases exists_attains_maxContribVal (M := wordTreeValB B r) hcr with | intro a ha =>
          cases ha with | intro b hb =>
          cases (mem_contribBinRight_iff _ _ _ _ _).mp hb.1 with | intro s hs =>
          cases hlsa : wordTreeValB B l s a with
          | negInf => exact absurd hlsa ((mat_barNMax_ne_negInf_iff (wordTreeValB B l) s a).mp hs.2.1)
          | fin vsa =>
            have hmul_re : maxContribVal (wordTreeValB B r) (contribBinRight (wordTreeMat B l) (wordTreeMat B r) C) <=
                maxContribVal (wordTreeValB B (.bin l r)) C := by
              have hle := Mat.add_le_mul srNMax (wordTreeValB B l) (wordTreeValB B r) s a b
              rw [hlsa, hb.2] at hle
              cases hm_v : wordTreeValB B (.bin l r) s b with
              | negInf => change NMax.le _ (wordTreeValB B (.bin l r) s b) at hle; rw [hm_v] at hle; cases hle
              | fin vd =>
                have hle' : vsa + maxContribVal (wordTreeValB B r)
                    (contribBinRight (wordTreeMat B l) (wordTreeMat B r) C) <= vd := by
                  change NMax.le _ (wordTreeValB B (.bin l r) s b) at hle; rw [hm_v] at hle; exact hle
                exact Nat.le_trans (Nat.le_add_left _ _)
                  (Nat.le_trans hle' (le_maxContribVal (wordTreeValB B (.bin l r)) C s b hs.1 vd hm_v))
            have h2c := two_mul_boundC_le qBSize (lambdaA A) h
            by_cases hcmp : wordTreeValA l <= wordTreeValA r
            . have h2 := Nat.le_trans (by omega : wordTreeValA (.bin l r) <= 2 * wordTreeValA r)
                (Nat.mul_le_mul_left 2 ihr)
              have h3 : 2 * (boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B r) (contribBinRight (wordTreeMat B l) (wordTreeMat B r) C) +
                  boundC qBSize (lambdaA A) h) <=
                  2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.bin l r)) C +
                  2 * boundC qBSize (lambdaA A) h := by
                rw [Nat.mul_add, <- Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul_re) _
              exact Nat.le_trans (Nat.le_trans h2 h3) (Nat.add_le_add (Nat.mul_le_mul_right _ h2c) h2c)
            . have h2 := Nat.le_trans (by omega : wordTreeValA (.bin l r) <= 2 * wordTreeValA l)
                (Nat.mul_le_mul_left 2 ihl)
              have h3 : 2 * (boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B l) (contribBinLeft (wordTreeMat B l) (wordTreeMat B r) C) +
                  boundC qBSize (lambdaA A) h) <=
                  2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.bin l r)) C +
                  2 * boundC qBSize (lambdaA A) h := by
                rw [Nat.mul_add, <- Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul_le) _
              exact Nat.le_trans (Nat.le_trans h2 h3) (Nat.add_le_add (Nat.mul_le_mul_right _ h2c) h2c)
      | idem c0 c1 c2 cs =>
        cases hbar : NMax.bar (.fin (wordTreeValA (.idem c0 c1 c2 cs))) with
        | negInf =>
          cases hw : wordTreeValA (.idem c0 c1 c2 cs) <;> rw [hw] at hbar <;> cases hbar
        | zero =>
          have hval0 : wordTreeValA (.idem c0 c1 c2 cs) = 0 := by
            cases hw : wordTreeValA (.idem c0 c1 c2 cs) with | zero => rfl | succ _ => rw [hw] at hbar; cases hbar
          rw [hval0]; exact Nat.zero_le _
        | one =>
          have hi := validWordFactTree_idem_children_eq hv
          have hge1 := idem_children_valB_ge_one hv hc hnf hbar
          have hc_first : ContribValid (wordTreeMat B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
            rw [hi.1] at hc; exact contribValid_binLeft hi.2.2.symm hc
          have hlast_mem : MemL (splitMiddleAndLast c1 c2 cs).2 (c1 :: c2 :: cs) := by
            rw [splitMiddleAndLast_last_eq]; exact lastStep_mem_local _ _
          have hc_last : ContribValid (wordTreeMat B (splitMiddleAndLast c1 c2 cs).2)
              (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) := by
            rw [hi.1] at hc; rw [hi.2.1 _ (List.mem_cons_of_mem c0 hlast_mem)]
            exact contribValid_binRight hi.2.2.symm hc
          have hc_mid : forall m, MemL m (splitMiddleAndLast c1 c2 cs).1 ->
              ContribValid (wordTreeMat B m) (contribIdemMid (wordTreeMat B c0) C) := by
            intro m hm; rw [hi.1] at hc; rw [hi.2.1 m (List.mem_cons_of_mem c0 (mem_splitMiddleAndLast_fst hm))]
            exact contribValid_idemMid hi.2.2 hc
          cases hv with | idem hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs =>
          have hvc_last : ValidWordFactTree A B (splitMiddleAndLast c1 c2 cs).2 := by
            cases List.mem_cons.mp hlast_mem with
            | inl h1 => rw [h1]; exact hvc1
            | inr hm1 => cases List.mem_cons.mp hm1 with | inl h2 => rw [h2]; exact hvc2 | inr h3 => exact hvcs _ h3
          have hvc_mid : forall m, MemL m (splitMiddleAndLast c1 c2 cs).1 -> ValidWordFactTree A B m := by
            intro m hm
            cases List.mem_cons.mp (mem_splitMiddleAndLast_fst hm) with
            | inl h1 => rw [h1]; exact hvc1
            | inr hm1 => cases List.mem_cons.mp hm1 with | inl h2 => rw [h2]; exact hvc2 | inr h3 => exact hvcs m h3
          have hh_all_le : forall m, MemL m (c1 :: c2 :: cs) -> wordTreeHeight m <= h := by
            intro m hm
            have go_list : forall ds : List (WordFactTree sigmaSize qASize),
                (forall d, MemL d ds -> wordTreeHeight d <= wordTreeListMaxHeight ds) := by
              intro ds d hd; induction ds with
              | nil => cases hd
              | cons d0 ds0 ihds =>
                simp only [wordTreeListMaxHeight]
                cases List.mem_cons.mp hd with
                | inl heq => rw [heq]; exact Nat.le_max_left _ _
                | inr htail => exact Nat.le_trans (ihds htail) (Nat.le_max_right _ _)
            simp only [wordTreeHeight] at hh
            have hmax : Nat.max (wordTreeHeight c0)
                (Nat.max (wordTreeHeight c1) (Nat.max (wordTreeHeight c2) (wordTreeListMaxHeight cs))) <= h := by
              omega
            cases List.mem_cons.mp hm with
            | inl h1 => rw [h1]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hmax)
            | inr hm1 => cases List.mem_cons.mp hm1 with
              | inl h2 =>
                rw [h2]; exact Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hmax))
              | inr h3 =>
                have hle := go_list cs m h3
                exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hmax)))
          have hstep0 : wordTreeValA c0 <= 2 * boundC qBSize (lambdaA A) h *
              maxContribVal (wordTreeValB B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
            have hmax_c0 : Nat.max (wordTreeHeight c0)
                (Nat.max (wordTreeHeight c1) (Nat.max (wordTreeHeight c2) (wordTreeListMaxHeight cs))) <= h := by
              simp only [wordTreeHeight] at hh; omega
            have ih0 := ih c0 _ (Nat.le_trans (Nat.le_max_left _ _) hmax_c0) hvc0 hc_first
              (fun hf => hnf (HasFault.idemFirst hf))
            have hc1' : boundC qBSize (lambdaA A) h <=
                boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) :=
              Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hge1.1)
            have hmul2 : boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) +
                boundC qBSize (lambdaA A) h <=
                2 * boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
              rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left hc1' _
            exact Nat.le_trans ih0 hmul2
          have hstep_last : wordTreeValA (splitMiddleAndLast c1 c2 cs).2 <= 2 * boundC qBSize (lambdaA A) h *
              maxContribVal (wordTreeValB B (splitMiddleAndLast c1 c2 cs).2)
                (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) := by
            have ihl := ih _ _ (hh_all_le _ hlast_mem) hvc_last hc_last (fun hf => hnf (HasFault.idemLast hf))
            have hc1' : boundC qBSize (lambdaA A) h <=
                boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B (splitMiddleAndLast c1 c2 cs).2)
                    (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) :=
              Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hge1.2.1)
            have hmul2 : boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B (splitMiddleAndLast c1 c2 cs).2)
                    (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) +
                boundC qBSize (lambdaA A) h <=
                2 * boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B (splitMiddleAndLast c1 c2 cs).2)
                    (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) := by
              rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left hc1' _
            exact Nat.le_trans ihl hmul2
          have hstep_mid : forall m, MemL m (splitMiddleAndLast c1 c2 cs).1 ->
              wordTreeValA m <= 2 * boundC qBSize (lambdaA A) h *
                maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C) := by
            intro m hm
            have ihm := ih m _ (hh_all_le m (mem_splitMiddleAndLast_fst hm)) (hvc_mid m hm) (hc_mid m hm)
              (fun hf => hnf (HasFault.idemMidSub hm hf))
            have hc1' : boundC qBSize (lambdaA A) h <=
                boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C) :=
              Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (hge1.2.2 m hm))
            have hmul2 : boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C) +
                boundC qBSize (lambdaA A) h <=
                2 * boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B m) (contribIdemMid (wordTreeMat B c0) C) := by
              rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left hc1' _
            exact Nat.le_trans ihm hmul2
          let mids := (splitMiddleAndLast c1 c2 cs).1
          let cLast := (splitMiddleAndLast c1 c2 cs).2
          let M := wordTreeMat B c0
          have hfirst_le : wordTreeValA c0 <= 2 * boundC qBSize (lambdaA A) h *
              maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
            cases exists_attains_maxContribVal (M := wordTreeValB B c0) hc_first with | intro a ha =>
            cases ha with | intro b hb =>
            cases (mem_contribBinLeft_iff _ _ _ _ _).mp hb.1 with | intro g hg =>
            have htail_mat : forall c, MemL c (c1 :: c2 :: cs) -> wordTreeMat B c = M :=
              fun c hc_m => hi.2.1 c (List.mem_cons_of_mem c0 hc_m)
            cases omegaBar_ne_negInf_of_pow_ge B hi.2.2 hg.2.2 (by simp) htail_mat with | intro sTail hsTail =>
            let s := fun n : Nat => if n = 0 then a else sTail (n - 1)
            have hs_ne : forall idx : Nat, (hidx : idx < (c0 :: c1 :: c2 :: cs).length) ->
                Not (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx]'hidx) (s idx) (s (idx + 1)) = NMax.negInf) := by
              intro idx hidx; cases idx with
              | zero =>
                dsimp only [s, List.getElem_cons_zero]
                rw [ite_eq_left rfl, ite_eq_right (by omega : Not (1 = 0)), hsTail.1, hb.2]; intro h0; cases h0
              | succ idx' =>
                dsimp only [s, List.getElem_cons_succ]
                rw [ite_eq_right (by omega : Not (idx' + 1 = 0)), ite_eq_right (by omega : Not (idx' + 2 = 0))]
                exact hsTail.2.2 idx' (by simp at hidx; omega)
            cases idem_valB_at_path B c0 c1 c2 cs s hs_ne with | intro tot htot =>
            have htot_eq : wordTreeValB B (.idem c0 c1 c2 cs) a g = NMax.fin tot := by
              have h0 : s 0 = a := rfl
              have hn : s (c0 :: c1 :: c2 :: cs).length = g := by
                dsimp only [s]
                rw [ite_eq_right (by simp)]
                exact hsTail.2.1
              rw [<- h0, <- hn]; exact htot.1
            have htot_le := le_maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C a g hg.1 tot htot_eq
            have hmax0 : maxContribVal (wordTreeValB B c0)
                  (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) <=
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
              have hterm0 : maxContribVal (wordTreeValB B c0)
                    (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) <=
                  finSum (c0 :: c1 :: c2 :: cs).length (fun idx => nmaxToNat
                    (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx.val]'idx.isLt) (s idx.val) (s (idx.val + 1)))) := by
                have hcons0 := finSum_cons c0 (c1 :: c2 :: cs) (fun i hi =>
                  nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[i]'hi) (s i) (s (i + 1))))
                have hf0 : nmaxToNat (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[0]'(Nat.succ_pos _)) (s 0) (s (0 + 1))) =
                    maxContribVal (wordTreeValB B c0)
                      (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
                  dsimp only [s, List.getElem_cons_zero]
                  rw [ite_eq_left rfl, ite_eq_right (by omega : Not (1 = 0)), hsTail.1, hb.2]; rfl
                rw [hcons0, hf0]
                exact Nat.le_add_right _ _
              exact Nat.le_trans hterm0 (Nat.le_trans htot.2 htot_le)
            exact Nat.le_trans hstep0 (Nat.mul_le_mul_left _ hmax0)
          have hlast_le : wordTreeValA cLast <= 2 * boundC qBSize (lambdaA A) h *
              maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
            cases exists_attains_maxContribVal (M := wordTreeValB B cLast) hc_last with | intro a ha =>
            cases ha with | intro b hb =>
            cases (mem_contribBinRight_iff _ _ _ _ _).mp hb.1 with | intro g hg =>
            have hpref_len : (c0 :: mids).length = mids.length + 1 := rfl
            have hpref_mat : forall c, MemL c (c0 :: mids) -> wordTreeMat B c = M := by
              intro c hc_m; cases List.mem_cons.mp hc_m with
              | inl h0 => rw [h0]
              | inr hm' => exact hi.2.1 c (List.mem_cons_of_mem c0 (mem_splitMiddleAndLast_fst hm'))
            cases omegaBar_ne_negInf_of_pow_ge B hi.2.2 hg.2.1 (by simp) hpref_mat with | intro sPref hsPref =>
            let s := fun n : Nat => if n <= mids.length + 1 then sPref n else b
            have hall_eq : c0 :: mids ++ [cLast] = c0 :: c1 :: c2 :: cs := by
              dsimp only [mids, cLast]; rw [List.cons_append, splitMiddleAndLast_append]
            have hall_len : (c0 :: c1 :: c2 :: cs).length = mids.length + 2 := by rw [<- hall_eq]; simp
            have hs_ne : forall idx : Nat, (hidx : idx < (c0 :: c1 :: c2 :: cs).length) ->
                Not (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx]'hidx) (s idx) (s (idx + 1)) = NMax.negInf) := by
              intro idx hidx
              by_cases hlt : idx < mids.length + 1
              . dsimp only [s]; rw [ite_eq_left (Nat.le_of_lt hlt), ite_eq_left (by omega : idx + 1 <= mids.length + 1)]
                have hpref_eq : (c0 :: c1 :: c2 :: cs)[idx]'hidx = (c0 :: mids)[idx]'(by simp; omega) := by
                  have h1 : (c0 :: c1 :: c2 :: cs)[idx]'hidx = ((c0 :: mids) ++ [cLast])[idx]'(by
                      rw [hall_eq]; exact hidx) := by
                    congr 1; exact hall_eq.symm
                  rw [List.getElem_append_left (by simp; omega)] at h1; exact h1
                rw [hpref_eq]; exact hsPref.2.2 idx (by simp; omega)
              . have heq : idx = mids.length + 1 := by omega
                subst heq; dsimp only [s]
                rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega : Not (mids.length + 1 + 1 <= mids.length + 1))]
                have hsPref_mid : sPref (mids.length + 1) = a := by rw [<- hpref_len]; exact hsPref.2.1
                rw [hsPref_mid]
                have hlast_tree : (c0 :: c1 :: c2 :: cs)[mids.length + 1]'hidx = cLast := by
                  have h1 : (c0 :: c1 :: c2 :: cs)[mids.length + 1]'hidx =
                      ((c0 :: mids) ++ [cLast])[mids.length + 1]'(by rw [hall_eq]; exact hidx) := by
                    congr 1; exact hall_eq.symm
                  rw [List.getElem_append_right (by simp)] at h1; simp at h1; exact h1
                rw [hlast_tree, hb.2]; intro h0; cases h0
            cases idem_valB_at_path B c0 c1 c2 cs s hs_ne with | intro tot htot =>
            have htot_eq : wordTreeValB B (.idem c0 c1 c2 cs) g b = NMax.fin tot := by
              have h0 : s 0 = g := by dsimp only [s]; rw [ite_eq_left (Nat.zero_le _)]; exact hsPref.1
              have hn : s (c0 :: c1 :: c2 :: cs).length = b := by
                dsimp only [s]; rw [hall_len, ite_eq_right (by omega)]
              rw [<- h0, <- hn]; exact htot.1
            have htot_le := le_maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C g b hg.1 tot htot_eq
            have hmaxL : maxContribVal (wordTreeValB B cLast)
                  (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) <=
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
              have htermL : maxContribVal (wordTreeValB B cLast)
                    (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) <=
                  finSum (c0 :: c1 :: c2 :: cs).length (fun idx => nmaxToNat
                    (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx.val]'idx.isLt) (s idx.val) (s (idx.val + 1)))) := by
                have hsingle : forall (n : Nat) (f : Fin n -> Nat) (k : Fin n), f k <= finSum n f := by
                  intro n f k
                  have goS : forall (r : Nat) (hr : r <= n), k.val < r ->
                      f k <= finFoldAux 0 (fun i acc => acc + f i) r hr := by
                    intro r; induction r with
                    | zero => intro _ h0; omega
                    | succ r ihr =>
                      intro hr hk; simp only [finFoldAux]
                      by_cases heq : k.val = r
                      . have hke : k = Fin.mk r hr := Fin.ext heq; rw [hke]; exact Nat.le_add_left _ _
                      . exact Nat.le_trans (ihr (Nat.le_of_succ_le hr) (by omega)) (Nat.le_add_right _ _)
                  exact goS n (Nat.le_refl n) k.isLt
                have hlast_idx : mids.length + 1 < (c0 :: c1 :: c2 :: cs).length := by omega
                have hsg := hsingle (c0 :: c1 :: c2 :: cs).length (fun idx => nmaxToNat
                  (wordTreeValB B ((c0 :: c1 :: c2 :: cs)[idx.val]'idx.isLt) (s idx.val) (s (idx.val + 1))))
                  (Fin.mk (mids.length + 1) hlast_idx)
                dsimp only at hsg
                have hlast_tree : (c0 :: c1 :: c2 :: cs)[mids.length + 1]'hlast_idx = cLast := by
                  have h1 : (c0 :: c1 :: c2 :: cs)[mids.length + 1]'hlast_idx =
                      ((c0 :: mids) ++ [cLast])[mids.length + 1]'(by rw [hall_eq]; exact hlast_idx) := by
                    congr 1; exact hall_eq.symm
                  rw [List.getElem_append_right (by simp)] at h1; simp at h1; exact h1
                have hs1 : s (mids.length + 1) = a := by
                  dsimp only [s]; rw [ite_eq_left (Nat.le_refl _), <- hpref_len]; exact hsPref.2.1
                have hs2 : s (mids.length + 1 + 1) = b := by
                  dsimp only [s]; rw [ite_eq_right (by omega)]
                rw [hlast_tree, hs1, hs2, hb.2] at hsg; exact hsg
              exact Nat.le_trans htermL (Nat.le_trans htot.2 htot_le)
            exact Nat.le_trans hstep_last (Nat.mul_le_mul_left _ hmaxL)
          have hval_split : wordTreeValA (.idem c0 c1 c2 cs) =
              wordTreeValA c0 + finSum mids.length (fun idx => wordTreeValA (mids[idx.val]'idx.isLt)) +
              wordTreeValA cLast := by
            have goSum : forall xs ys : List (RunStep sigmaSize qASize),
                sumStepWt (xs ++ ys) = sumStepWt xs + sumStepWt ys := by
              intro xs ys; induction xs with
              | nil => simp [sumStepWt]
              | cons _ _ ixs => simp [sumStepWt, ixs, Nat.add_assoc]
            have hlist_eq : forall ds : List (WordFactTree sigmaSize qASize),
                sumStepWt (wordTreeListSteps ds) =
                finSum ds.length (fun idx => wordTreeValA (ds[idx.val]'idx.isLt)) := by
              intro ds; induction ds with
              | nil => simp [wordTreeListSteps, sumStepWt, finSum, finFold, finFoldAux]
              | cons d ds ihds =>
                have hcons := finSum_cons d ds (fun i hi => wordTreeValA ((d :: ds)[i]'hi))
                rw [hcons, wordTreeListSteps, goSum, ihds]
                rfl
            have hsteps : wordTreeSteps (.idem c0 c1 c2 cs) =
                wordTreeSteps c0 ++ wordTreeListSteps mids ++ wordTreeSteps cLast := by
              have happ : mids ++ [cLast] = c1 :: c2 :: cs := splitMiddleAndLast_append c1 c2 cs
              have hls : forall as bs : List (WordFactTree sigmaSize qASize),
                  wordTreeListSteps (as ++ bs) = wordTreeListSteps as ++ wordTreeListSteps bs := by
                intro as bs; induction as with
                | nil => rfl
                | cons a as ihas => simp only [List.cons_append, wordTreeListSteps, ihas, List.append_assoc]
              have hst : wordTreeSteps (.idem c0 c1 c2 cs) =
                  wordTreeSteps c0 ++ wordTreeListSteps (c1 :: c2 :: cs) := by
                simp only [wordTreeSteps, wordTreeListSteps, List.append_assoc]
              rw [hst, <- happ, hls, wordTreeListSteps, wordTreeListSteps, List.append_nil, List.append_assoc]
            change sumStepWt (wordTreeSteps (.idem c0 c1 c2 cs)) = _
            rw [hsteps, goSum, goSum, hlist_eq mids]; rfl
          have hmids_le : finSum mids.length (fun idx => wordTreeValA (mids[idx.val]'idx.isLt)) <=
              2 * qBSize * (2 * boundC qBSize (lambdaA A) h *
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) := by
            let bucket (r : Fin qBSize) (parity : Bool) (idx : Fin mids.length) : Nat :=
              if inBucket B M C mids r parity idx.val idx.isLt then wordTreeValA (mids[idx.val]'idx.isLt) else 0
            have hcov : forall idx : Fin mids.length,
                wordTreeValA (mids[idx.val]'idx.isLt) <=
                finSum qBSize (fun r => bucket r false idx + bucket r true idx) := by
              intro idx
              have hm_mem : MemL (mids[idx.val]'idx.isLt) mids := List.getElem_mem idx.isLt
              cases exists_attains_maxContribVal (M := wordTreeValB B (mids[idx.val]'idx.isLt)) (hc_mid _ hm_mem) with
              | intro im him => cases him with | intro jm hjm =>
              let r0 := equivRep M im
              let par0 := decide (idx.val % 2 = 0)
              have hhit : inBucket B M C mids r0 par0 idx.val idx.isLt = true := by
                dsimp only [inBucket, r0, par0]
                refine (Bool.and_eq_true _ _).mpr (And.intro (by cases decide (idx.val % 2 = 0) <;> rfl) ?_)
                refine List.any_eq_true.mpr (Exists.intro im (And.intro (mem_allFin im)
                  (List.any_eq_true.mpr (Exists.intro jm (And.intro (mem_allFin jm)
                    ((Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr
                      (And.intro hjm.1 (decide_eq_true hjm.2))) (decide_eq_true rfl))))))))
              have hsingle : forall (n : Nat) (f : Fin n -> Nat) (k : Fin n), f k <= finSum n f := by
                intro n f k
                have goS : forall (r : Nat) (hr : r <= n), k.val < r ->
                    f k <= finFoldAux 0 (fun i acc => acc + f i) r hr := by
                  intro r; induction r with
                  | zero => intro _ h0; omega
                  | succ r ihr =>
                    intro hr hk; simp only [finFoldAux]
                    by_cases heq : k.val = r
                    . have hke : k = Fin.mk r hr := Fin.ext heq; rw [hke]; exact Nat.le_add_left _ _
                    . exact Nat.le_trans (ihr (Nat.le_of_succ_le hr) (by omega)) (Nat.le_add_right _ _)
                exact goS n (Nat.le_refl n) k.isLt
              have hle_r0 := hsingle qBSize (fun r => bucket r false idx + bucket r true idx) r0
              have hval_r0 : wordTreeValA (mids[idx.val]'idx.isLt) <= bucket r0 false idx + bucket r0 true idx := by
                cases hp : par0
                . have hhit' := hhit; rw [hp] at hhit'
                  have hb' : bucket r0 false idx = wordTreeValA (mids[idx.val]'idx.isLt) := by
                    dsimp only [bucket]; rw [ite_eq_left hhit']
                  omega
                . have hhit' := hhit; rw [hp] at hhit'
                  have hb' : bucket r0 true idx = wordTreeValA (mids[idx.val]'idx.isLt) := by
                    dsimp only [bucket]; rw [ite_eq_left hhit']
                  omega
              exact Nat.le_trans hval_r0 hle_r0
            have h1 := finSum_le hcov
            rw [finSum_comm mids.length qBSize (fun idx r => bucket r false idx + bucket r true idx)] at h1
            have hper_r : forall r : Fin qBSize,
                finSum mids.length (fun idx => bucket r false idx + bucket r true idx) <=
                2 * (2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) := by
              intro r
              rw [finSum_add]
              have hb0 : finSum mids.length (fun idx => bucket r false idx) <=
                  2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C :=
                idem_bucket_bound B hi r false hstep_mid
              have hb1 : finSum mids.length (fun idx => bucket r true idx) <=
                  2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C :=
                idem_bucket_bound B hi r true hstep_mid
              rw [Nat.two_mul]; exact Nat.add_le_add hb0 hb1
            have h2 := Nat.le_trans h1 (finSum_le_mul_const qBSize _ _ hper_r)
            have hassoc : qBSize * (2 * (2 * boundC qBSize (lambdaA A) h *
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C)) =
                2 * qBSize * (2 * boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) := by
              rw [<- Nat.mul_assoc qBSize 2 _, Nat.mul_comm qBSize 2]
            rw [<- hassoc]; exact h2
          have htot_bound : wordTreeValA (.idem c0 c1 c2 cs) <=
              (2 * qBSize + 2) * (2 * boundC qBSize (lambdaA A) h *
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) := by
            rw [hval_split]
            have hadd : (2 * qBSize + 2) * (2 * boundC qBSize (lambdaA A) h *
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) =
                2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C +
                2 * qBSize * (2 * boundC qBSize (lambdaA A) h *
                  maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) +
                2 * boundC qBSize (lambdaA A) h * maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
              have h1 : 2 * qBSize + 2 = 1 + 2 * qBSize + 1 := by omega
              rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            rw [hadd]
            exact Nat.add_le_add (Nat.add_le_add hfirst_le hmids_le) hlast_le
          have hcoef : (2 * qBSize + 2) * (2 * boundC qBSize (lambdaA A) h *
              maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C) =
              boundC qBSize (lambdaA A) (h + 1) *
                maxContribVal (wordTreeValB B (.idem c0 c1 c2 cs)) C := by
            have h2q : (2 * qBSize + 2) * 2 = 4 * qBSize + 4 := by rw [Nat.add_mul]; omega
            rw [boundC_succ, <- Nat.mul_assoc (2 * qBSize + 2), <- Nat.mul_assoc (2 * qBSize + 2) 2, h2q]
          rw [hcoef] at htot_bound
          exact Nat.le_trans htot_bound (Nat.le_add_right _ _)
  exact go (wordTreeHeight t) t C (Nat.le_refl _)

/-- Contrapositive `(1) -> (4)` of Theorem 5.4: if no word admits a height-bounded valid
    `WordFactTree` with a fault, then `A` is big-O of `B`. -/
theorem prop7_1_no_fault_bigO {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize} (hB : B.IsTotal)
    (hNoFault : forall (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
      ValidWordFactTree A B t -> wordTreeWord t = a :: as ->
      Not (A.init (wordTreeSrc t) = NMax.negInf) ->
      Not (A.final (wordTreeDst t) = NMax.negInf) ->
      wordTreeHeight t <= 3 * mBarABCard A B - 1 ->
      Not (HasFault B (rootContributors B (wordTreeMat B t)) t)) :
    MaxPlusAutomaton.BigO A B := by
  let H := 3 * mBarABCard A B
  let c := boundC qBSize (lambdaA A) H + 2 * lambdaA A
  have hc_pos : 0 < c := by
    have h1 := one_le_lambdaA A
    dsimp only [c]; omega
  refine Exists.intro c (And.intro hc_pos (fun w => ?_))
  cases haw : A.eval w with
  | negInf => left; rfl
  | fin na =>
    right
    have hBw : Not (B.eval w = NMax.negInf) := hB w
    cases hbw : B.eval w with
    | negInf => exact absurd hbw hBw
    | fin nb =>
      refine Exists.intro na (Exists.intro nb (And.intro rfl (And.intro rfl ?_)))
      cases w with
      | nil =>
        have hpe : exists p : Fin qASize, Not (A.init p = NMax.negInf) /\
            Not (A.final p = NMax.negInf) /\ A.eval [] = NMax.add (A.init p) (A.final p) := by
          cases MaxPlusAutomaton.exists_eval_path [] (by rw [haw]; intro h; cases h) with | intro p hp =>
          cases hp with | intro q hq =>
          have hpq : p = q := by
            have hmat := hq.2.1
            dsimp only [MaxPlusAutomaton.evalMat, Mat.idMat, srNMax] at hmat
            by_cases he : p = q
            . exact he
            . rw [ite_eq_right he] at hmat; exact absurd rfl hmat
          subst hpq
          have hmat : A.evalMat [] p p = NMax.fin 0 := by
            dsimp only [MaxPlusAutomaton.evalMat, Mat.idMat, srNMax]; exact ite_eq_left rfl
          have hfin_eq := hq.2.2.2
          rw [hmat, NMax.zero_add] at hfin_eq
          exact Exists.intro p (And.intro hq.1 (And.intro hq.2.2.1 hfin_eq))
        cases hpe with | intro p hp =>
        cases hi : A.init p with
        | negInf => exact absurd hi hp.1
        | fin ip =>
          cases hf : A.final p with
          | negInf => exact absurd hf hp.2.1
          | fin fp =>
            have hna : na = ip + fp := by
              have heq := haw.symm.trans hp.2.2
              rw [hi, hf] at heq; injection heq
            have hip := init_le_lambdaA A p ip hi
            have hfp := final_le_lambdaA A p fp hf
            dsimp only [c]; omega
      | cons a as =>
        cases thm6_1_word_factorization_tree hDet B a as (by rw [haw]; intro h; cases h) with | intro t ht =>
        have hnf := hNoFault a as t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.2
        have hcv : ContribValid (wordTreeMat B t) (rootContributors B (wordTreeMat B t)) := by
          have heq : wordTreeMat B t = Mat.barNMax (B.evalMat (wordTreeWord t)) := by
            dsimp only [wordTreeMat]; rw [wordTreeValB_eq_evalMat]
          rw [heq]; exact contribValid_root B (wordTreeWord t) (by rw [ht.2.1]; exact hB (a :: as))
        have hbound := prop7_1_tree_bound B t (rootContributors B (wordTreeMat B t)) ht.1 hcv hnf
        have hmono := boundC_mono qBSize (lambdaA A) (Nat.le_trans ht.2.2.2.2.2 (Nat.sub_le _ _))
        have hmax_le_nb : maxContribVal (wordTreeValB B t) (rootContributors B (wordTreeMat B t)) <= nb := by
          cases exists_attains_maxContribVal (M := wordTreeValB B t) hcv with | intro i hi =>
          cases hi with | intro j hj =>
          have hmem := (mem_rootContributors_iff B (wordTreeMat B t) i j).mp hj.1
          cases hbi : B.init i with
          | negInf => exact absurd hbi hmem.1
          | fin bi =>
            cases hbf : B.final j with
            | negInf => exact absurd hbf hmem.2.1
            | fin bj =>
              have hle_eval : NMax.le (NMax.add (B.init i) (NMax.add (B.evalMat (a :: as) i j) (B.final j)))
                  (B.eval (a :: as)) := by
                dsimp only [MaxPlusAutomaton.eval]
                exact NMax.le_trans
                  (le_finMax srNMax
                    (fun j' => NMax.add (B.init i) (NMax.add (B.evalMat (a :: as) i j') (B.final j'))) j)
                  (le_finMax srNMax (fun i' => finMax qBSize NMax.negInf NMax.max
                    (fun j' => NMax.add (B.init i') (NMax.add (B.evalMat (a :: as) i' j') (B.final j')))) i)
              rw [<- ht.2.1, <- wordTreeValB_eq_evalMat B t, hj.2, hbi, hbf, ht.2.1, hbw] at hle_eval
              have hle' : bi + (maxContribVal (wordTreeValB B t)
                  (rootContributors B (wordTreeMat B t)) + bj) <= nb := hle_eval
              omega
        cases hi : A.init (wordTreeSrc t) with
        | negInf => exact absurd hi ht.2.2.1
        | fin ip =>
          cases hf : A.final (wordTreeDst t) with
          | negInf => exact absurd hf ht.2.2.2.1
          | fin fp =>
            have hna : na = ip + (wordTreeValA t + fp) := by
              have heq := haw.symm.trans ht.2.2.2.2.1
              rw [hi, hf] at heq; injection heq
            have hip := init_le_lambdaA A (wordTreeSrc t) ip hi
            have hfp := final_le_lambdaA A (wordTreeDst t) fp hf
            have hcm : boundC qBSize (lambdaA A) (wordTreeHeight t) <= boundC qBSize (lambdaA A) H := hmono
            have hprod : boundC qBSize (lambdaA A) (wordTreeHeight t) *
                maxContribVal (wordTreeValB B t) (rootContributors B (wordTreeMat B t)) <=
                boundC qBSize (lambdaA A) H * nb :=
              Nat.mul_le_mul hcm hmax_le_nb
            dsimp only [c]
            have h1 : wordTreeValA t <= boundC qBSize (lambdaA A) H * nb + boundC qBSize (lambdaA A) H := by omega
            have h2 : ip + (wordTreeValA t + fp) <= boundC qBSize (lambdaA A) H * nb +
                (boundC qBSize (lambdaA A) H + 2 * lambdaA A) := by omega
            have h3 : boundC qBSize (lambdaA A) H * nb <=
                (boundC qBSize (lambdaA A) H + 2 * lambdaA A) * nb :=
              Nat.mul_le_mul_right nb (Nat.le_add_right _ _)
            omega

end PNP.DaviaudPT25
