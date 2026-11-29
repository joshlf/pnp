import PNP.RRefReflectionCore
import PNP.DAGResolutionWidthSize
import PNP.PigeonholeTreeResolution

/-!
# Atserias–Müller (2020) Index-Width Lower Bound for `REF(F, s)` (Lemma 4)

This module formalizes **Lemma 4** of Atserias–Müller (2020): whenever `F : CNF n` is unsatisfiable
and `1 ≤ n`, `1 ≤ w`, `6 * n * w ≤ s`, `s ≤ 2 ^ n`, every general DAG Resolution refutation
`π : DAGResProof (refCNF F s)` contains a clause of index-width at least `w`
(`ref_unsat_index_width_lower_bound`).

The proof encodes the canonical full binary tree refutation `G* = REF(F, 2 ^ (n + 1) - 1)` via a
top-down binary heap parameterization (`treeHeapQ`, `treeLevel`, `treeDStar`), partitions `[s]`
and `[2 ^ (n + 1) - 1]` into matching intervals `B_0 .. B_{n-k}` and `B*_0 .. B*_{n-k}`
(`2 ^ k < 3 * w ≤ 2 ^ (k + 1)`), and proves Claims 5–8 for interval-preserving partial bijection
conditions `(g, h)` (`RefCond`).
-/

namespace PNP.RRefWidthLowerBound

open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.RRefReflectionCore

/-- Size `s* = 2 ^ (n + 1) - 1` of the canonical full binary tree Resolution refutation `G*`. -/
def fullTreeSize (n : Nat) : Nat := 2 ^ (n + 1) - 1

private theorem fullTreeSize_pos (n : Nat) : 0 < fullTreeSize n := by
  dsimp only [fullTreeSize]
  have h : 2 ≤ 2 ^ (n + 1) :=
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem log2_eq_of_bounds {q h : Nat} (h1 : 2 ^ h ≤ q) (h2 : q < 2 ^ (h + 1)) :
    Nat.log2 q = h := by
  have hq : q ≠ 0 := by have := Nat.one_le_pow h 2 (by omega); omega
  rw [← Nat.log2_lt hq] at h2
  have hle : h ≤ Nat.log2 q := by
    by_contra hlt
    have hpow : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
    have hmono : 2 ^ (Nat.log2 q + 1) ≤ 2 ^ h :=
      Nat.pow_le_pow_right (by omega) (Nat.lt_of_not_le hlt)
    omega
  omega

private theorem pow_log2_le {q : Nat} (hq : q ≠ 0) : 2 ^ Nat.log2 q ≤ q := by
  by_contra hlt
  have := (Nat.log2_lt hq).mpr (Nat.lt_of_not_le hlt)
  omega

private theorem testBit_two_mul_add (q c k : Nat) (hc : c ≤ 1) :
    Nat.testBit (2 * q + c) 0 = (c == 1) ∧
      Nat.testBit (2 * q + c) (k + 1) = Nat.testBit q k := by
  have hd1 : (2 * q + c) / 2 ^ (k + 1) = q / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    have hdiv : (2 * q + c) / 2 = q := by omega
    rw [hdiv]
  have hsr : (2 * q + c) >>> (k + 1) = q >>> k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd1]
  constructor
  · simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp
  · simp only [Nat.testBit, hsr]

private def treeHeapQ (n y : Nat) : Nat := fullTreeSize n + 1 - y

private def treeLevel (n y : Nat) : Nat := Nat.log2 (treeHeapQ n y)

private def treeLStar (n y : Nat) : Nat :=
  if treeLevel n y < n then fullTreeSize n + 1 - 2 * treeHeapQ n y else 0

private def treeRStar (n y : Nat) : Nat :=
  if treeLevel n y < n then fullTreeSize n + 1 - (2 * treeHeapQ n y + 1) else 0

private def treeVStar (n y : Nat) : Nat :=
  if treeLevel n y < n then treeLevel n y + 1 else 0

private theorem exists_falsified_clause {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (y : Nat) :
    ∃ j : Fin F.length, (F[j]).eval (fun i => !(Nat.testBit (treeHeapQ n y) (n - 1 - i.val))) =
      false := by
  have hf : ¬ (List.all F fun c =>
      c.eval (fun i : Fin n => !(Nat.testBit (treeHeapQ n y) (n - 1 - i.val)))) = true :=
    fun ht => Bool.false_ne_true ((hunsat _).symm.trans ht)
  rw [List.all_eq_true, not_forall] at hf
  obtain ⟨c, hc⟩ := hf
  rw [not_imp] at hc
  obtain ⟨hc_mem, hce⟩ := hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_mem
  exact ⟨⟨j, hj⟩, Bool.eq_false_iff.mpr hce⟩

private noncomputable def leafFalsifiedClause {n : Nat} (F : CNF n)
    (hunsat : CNF.Unsatisfiable F) (y : Nat) : Fin F.length :=
  Classical.choose (exists_falsified_clause F hunsat y)

private theorem leafFalsifiedClause_spec {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (y : Nat) :
    (F[leafFalsifiedClause F hunsat y]).eval
      (fun i => !(Nat.testBit (treeHeapQ n y) (n - 1 - i.val))) = false :=
  Classical.choose_spec (exists_falsified_clause F hunsat y)

private noncomputable def treeIStar {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (y : Nat) : Nat :=
  if treeLevel n y < n then 0 else (leafFalsifiedClause F hunsat y).val + 1

private def treeDStar (n y : Nat) (i : Fin n) (b : Bool) : Bool :=
  let h := treeLevel n y
  decide (i.val < h) && decide (b = Nat.testBit (treeHeapQ n y) (h - 1 - i.val))

private theorem treeHeapQ_bounds {n y : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ fullTreeSize n) :
    1 ≤ treeHeapQ n y ∧ treeHeapQ n y ≤ fullTreeSize n ∧ treeLevel n y ≤ n := by
  have hfs : fullTreeSize n = 2 ^ (n + 1) - 1 := rfl
  have hq1 : 1 ≤ treeHeapQ n y := by dsimp only [treeHeapQ]; omega
  have hq2 : treeHeapQ n y ≤ fullTreeSize n := by dsimp only [treeHeapQ]; omega
  have hlt : treeHeapQ n y < 2 ^ (n + 1) := by omega
  have hlog : Nat.log2 (treeHeapQ n y) ≤ n := by
    have hq0 : treeHeapQ n y ≠ 0 := by omega
    have hlt2 : Nat.log2 (treeHeapQ n y) < n + 1 := (Nat.log2_lt hq0).mpr hlt
    omega
  exact ⟨hq1, hq2, hlog⟩

private theorem treeHeapQ_children {n y : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ fullTreeSize n)
    (hlv : treeLevel n y < n) :
    let q := treeHeapQ n y
    let yl := treeLStar n y
    let yr := treeRStar n y
    1 ≤ yl ∧ yl < y ∧ treeHeapQ n yl = 2 * q ∧ treeLevel n yl = treeLevel n y + 1 ∧
      1 ≤ yr ∧ yr < y ∧ treeHeapQ n yr = 2 * q + 1 ∧ treeLevel n yr = treeLevel n y + 1 := by
  have h2pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  have hq0 : treeHeapQ n y ≠ 0 := by dsimp only [treeHeapQ, fullTreeSize] at *; omega
  have hqb : treeHeapQ n y < 2 ^ (treeLevel n y + 1) := Nat.lt_log2_self
  have hqa : 2 ^ treeLevel n y ≤ treeHeapQ n y := pow_log2_le hq0
  have h2n : 2 ^ (treeLevel n y + 2) ≤ 2 ^ (n + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2q_lt : 2 * treeHeapQ n y + 1 < 2 ^ (n + 1) := by
    have : 2 * treeHeapQ n y + 1 < 2 * 2 ^ (treeLevel n y + 1) := by omega
    rw [Nat.pow_succ, Nat.mul_comm _ 2] at h2n
    omega
  have hyl : treeLStar n y = fullTreeSize n + 1 - 2 * treeHeapQ n y := by simp [treeLStar, hlv]
  have hyr : treeRStar n y = fullTreeSize n + 1 - (2 * treeHeapQ n y + 1) := by simp [treeRStar, hlv]
  have hql : treeHeapQ n (treeLStar n y) = 2 * treeHeapQ n y := by
    rw [hyl]; dsimp only [treeHeapQ, fullTreeSize] at *; omega
  have hqr : treeHeapQ n (treeRStar n y) = 2 * treeHeapQ n y + 1 := by
    rw [hyr]; dsimp only [treeHeapQ, fullTreeSize] at *; omega
  have hpowL : 2 ^ (treeLevel n y + 1) ≤ 2 * treeHeapQ n y := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
  have hpowL2 : 2 * treeHeapQ n y < 2 ^ (treeLevel n y + 2) := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
  have hpowR2 : 2 * treeHeapQ n y + 1 < 2 ^ (treeLevel n y + 2) := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
  refine ⟨by rw [hyl]; dsimp only [fullTreeSize]; omega,
    by rw [hyl]; dsimp only [treeHeapQ, fullTreeSize] at *; omega, hql,
    by dsimp only [treeLevel]; rw [hql]; exact log2_eq_of_bounds hpowL hpowL2,
    by rw [hyr]; dsimp only [fullTreeSize]; omega,
    by rw [hyr]; dsimp only [treeHeapQ, fullTreeSize] at *; omega, hqr,
    by dsimp only [treeLevel]; rw [hqr]; exact log2_eq_of_bounds (le_trans hpowL (Nat.le_succ _)) hpowR2⟩

private theorem treeLStar_le {n gu : Nat} (h1 : 1 ≤ gu) (h2 : gu ≤ fullTreeSize n) :
    treeLStar n gu ≤ fullTreeSize n := by
  dsimp only [treeLStar]; split_ifs with hlv
  · have hlt_gu : treeLStar n gu < gu := (treeHeapQ_children h1 h2 hlv).2.1
    dsimp only [treeLStar] at hlt_gu
    split_ifs at hlt_gu
    omega
  · exact Nat.zero_le _

private theorem treeRStar_le {n gu : Nat} (h1 : 1 ≤ gu) (h2 : gu ≤ fullTreeSize n) :
    treeRStar n gu ≤ fullTreeSize n := by
  dsimp only [treeRStar]; split_ifs with hlv
  · have hlt_gu : treeRStar n gu < gu := (treeHeapQ_children h1 h2 hlv).2.2.2.2.2.1
    dsimp only [treeRStar] at hlt_gu
    split_ifs at hlt_gu
    omega
  · exact Nat.zero_le _

private theorem treeLevel_lt_of_eq_treeVStar {n gu k : Nat} (h : k + 1 = treeVStar n gu) :
    treeLevel n gu < n ∧ k = treeLevel n gu := by
  by_cases hlt : treeLevel n gu < n <;> simp [treeVStar, hlt] at h
  exact ⟨hlt, by omega⟩

private theorem treeDStar_child_pivot {n y v : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ fullTreeSize n)
    (hlv : treeLevel n y < n) (isRight : Bool)
    (hv : v = if isRight then treeRStar n y else treeLStar n y)
    (i : Fin n) (hi : i.val = treeLevel n y) :
    treeDStar n v i isRight = true := by
  have hch := treeHeapQ_children hy1 hy2 hlv
  have hlv' : treeLevel n v = treeLevel n y + 1 := by
    cases isRight <;> simp only [hv] <;> [exact hch.2.2.2.1; exact hch.2.2.2.2.2.2.2]
  have hq : treeHeapQ n v = 2 * treeHeapQ n y + if isRight then 1 else 0 := by
    cases isRight <;> simp only [hv] <;> [exact hch.2.2.1; exact hch.2.2.2.2.2.2.1]
  have hsub : treeLevel n v - 1 - i.val = 0 := by omega
  have hbit := (testBit_two_mul_add (treeHeapQ n y) (if isRight then 1 else 0) 0
    (by cases isRight <;> simp)).1
  simp only [treeDStar, Bool.and_eq_true, decide_eq_true_eq, hq, hsub, hbit]
  refine ⟨by omega, ?_⟩
  cases isRight <;> simp

private theorem treeDStar_child_preserve_eq {n y v : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ fullTreeSize n)
    (hlv : treeLevel n y < n) (isRight : Bool)
    (hv : v = if isRight then treeRStar n y else treeLStar n y)
    (i i' : Fin n) (hi : i.val = treeLevel n y) (hne : i ≠ i') (b : Bool) :
    treeDStar n v i' b = treeDStar n y i' b := by
  have hch := treeHeapQ_children hy1 hy2 hlv
  have hq : treeHeapQ n v = 2 * treeHeapQ n y + if isRight then 1 else 0 := by
    cases isRight <;> simp only [hv] <;> [exact hch.2.2.1; exact hch.2.2.2.2.2.2.1]
  have hlv' : treeLevel n v = treeLevel n y + 1 := by
    cases isRight <;> simp only [hv] <;> [exact hch.2.2.2.1; exact hch.2.2.2.2.2.2.2]
  have hne' : i'.val ≠ i.val := fun he => hne (Fin.ext he).symm
  by_cases hlt : i'.val < treeLevel n y
  · have hsub : treeLevel n v - 1 - i'.val = (treeLevel n y - 1 - i'.val) + 1 := by omega
    have hbit := (testBit_two_mul_add (treeHeapQ n y) (if isRight then 1 else 0)
      (treeLevel n y - 1 - i'.val) (by cases isRight <;> simp)).2
    have hlt' : i'.val < treeLevel n v := by omega
    simp only [treeDStar, hlt, hlt', decide_true, Bool.true_and, hq, hsub, hbit]
  · have hnlt : ¬ i'.val < treeLevel n v := by omega
    simp only [treeDStar, hlt, hnlt, decide_false, Bool.false_and]

private def widthSplitK (w : Nat) : Nat := Nat.log2 (3 * w - 1)

private theorem widthSplitK_bounds {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) :
    let k := widthSplitK w
    1 ≤ k ∧ k < n ∧ 2 ^ k < 3 * w ∧ 3 * w ≤ 2 ^ (k + 1) ∧
      2 ^ (k + 1) < 6 * w ∧ 2 ^ (k + 1) ≤ s ∧ 3 * w ≤ s - 2 ^ (k + 1) * (n - k) + 1 := by
  dsimp only
  have hpos : 3 * w - 1 ≠ 0 := by omega
  have h1 : 2 ^ widthSplitK w ≤ 3 * w - 1 := pow_log2_le hpos
  have h2 : 3 * w - 1 < 2 ^ (widthSplitK w + 1) := Nat.lt_log2_self
  have h2k_lt : 2 ^ widthSplitK w < 3 * w := by omega
  have h3w_le : 3 * w ≤ 2 ^ (widthSplitK w + 1) := by omega
  have hk1 : 1 ≤ widthSplitK w := by
    by_contra hk0
    have hz : widthSplitK w = 0 := by omega
    rw [hz] at h3w_le; omega
  have h6w_le : 6 * w ≤ 2 ^ n :=
    calc 6 * w = 6 * 1 * w := by omega
      _ ≤ 6 * n * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 6 hn)
      _ ≤ s := hs1
      _ ≤ 2 ^ n := hs2
  have hk_lt_n : widthSplitK w < n := by
    by_contra hnk
    have hp : 2 ^ n ≤ 2 ^ widthSplitK w := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hnk)
    omega
  have h2kp1_lt : 2 ^ (widthSplitK w + 1) < 6 * w := by rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
  have h2kp1_le_s : 2 ^ (widthSplitK w + 1) ≤ s := by
    have : 6 * w ≤ s :=
      calc 6 * w = 6 * 1 * w := by omega
        _ ≤ 6 * n * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 6 hn)
        _ ≤ s := hs1
    omega
  have hprod : 2 ^ (widthSplitK w + 1) * (n - widthSplitK w) ≤ (6 * w - 1) * (n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (6 * w - 1) * (n - 1) + 6 * w ≤ 6 * n * w := by
    cases n with
    | zero => omega
    | succ n' =>
        simp only [Nat.add_sub_cancel]
        have hm := Nat.mul_le_mul_right n' (Nat.sub_le (6 * w) 1)
        have heq : 6 * w * n' + 6 * w = 6 * (n' + 1) * w :=
          calc 6 * w * n' + 6 * w = 6 * w * (n' + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = 6 * (n' + 1) * w := by rw [Nat.mul_assoc, Nat.mul_comm w (n' + 1), ← Nat.mul_assoc]
        omega
  exact ⟨hk1, hk_lt_n, h2k_lt, h3w_le, h2kp1_lt, h2kp1_le_s, by omega⟩

private def refBlockIdx (s k n x : Nat) : Nat :=
  min (n - k) ((s + 1 - x) / 2 ^ (k + 1))

private def starBlockIdx (k n y : Nat) : Nat := treeLevel n y - k

private def tMap (s n x : Nat) : Nat := x + fullTreeSize n - s

private theorem tMap_bounds {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ s)
    (hb : refBlockIdx s (widthSplitK w) n x = 0) :
    1 ≤ tMap s n x ∧ tMap s n x ≤ fullTreeSize n ∧
      starBlockIdx (widthSplitK w) n (tMap s n x) = 0 ∧
      tMap s n x + s = x + fullTreeSize n := by
  have hkb := widthSplitK_bounds hn hw hs1 hs2
  set k := widthSplitK w
  have hlt : s + 1 - x < 2 ^ (k + 1) := by
    dsimp only [refBlockIdx] at hb
    have hK := Nat.pow_pos (by omega : 0 < 2) (n := k + 1)
    by_contra hge
    have h1 : 1 ≤ (s + 1 - x) / 2 ^ (k + 1) := Nat.div_pos (Nat.le_of_not_lt hge) hK
    omega
  have hfs : fullTreeSize n = 2 ^ (n + 1) - 1 := rfl
  have h2kp1_le_fs : 2 ^ (k + 1) ≤ fullTreeSize n := by
    have : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hkb.2.1
    omega
  have ht1 : 1 ≤ tMap s n x := by dsimp only [tMap]; omega
  have ht2 : tMap s n x ≤ fullTreeSize n := by dsimp only [tMap]; omega
  have hq : treeHeapQ n (tMap s n x) = s + 1 - x := by
    dsimp only [treeHeapQ, tMap]; omega
  have hq_pos : treeHeapQ n (tMap s n x) ≠ 0 := by omega
  have hlv : treeLevel n (tMap s n x) ≤ k := by
    dsimp only [treeLevel]; rw [hq]
    by_contra hgt
    have hle : k + 1 ≤ Nat.log2 (s + 1 - x) := Nat.lt_of_not_le hgt
    have hp : 2 ^ (k + 1) ≤ s + 1 - x :=
      le_trans (Nat.pow_le_pow_right (by omega) hle) (pow_log2_le (hq ▸ hq_pos))
    omega
  exact ⟨ht1, ht2, by dsimp only [starBlockIdx]; omega, by dsimp only [tMap]; omega⟩

private theorem tMap_inv_bounds {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (y : Nat) (hy1 : 1 ≤ y) (hy2 : y ≤ fullTreeSize n)
    (hb : starBlockIdx (widthSplitK w) n y = 0) :
    let x := y + s - fullTreeSize n
    1 ≤ x ∧ x ≤ s ∧ refBlockIdx s (widthSplitK w) n x = 0 ∧ tMap s n x = y := by
  have hkb := widthSplitK_bounds hn hw hs1 hs2
  set k := widthSplitK w
  have hlv : treeLevel n y ≤ k := by dsimp only [starBlockIdx] at hb; omega
  have hqb : treeHeapQ n y < 2 ^ (treeLevel n y + 1) := Nat.lt_log2_self
  have hq_lt : treeHeapQ n y < 2 ^ (k + 1) :=
    lt_of_lt_of_le hqb (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hlv))
  have hx1 : 1 ≤ y + s - fullTreeSize n := by dsimp only [treeHeapQ] at hq_lt; omega
  have hx2 : y + s - fullTreeSize n ≤ s := by omega
  have hsub : s + 1 - (y + s - fullTreeSize n) = treeHeapQ n y := by
    dsimp only [treeHeapQ]; omega
  have hdiv : (s + 1 - (y + s - fullTreeSize n)) / 2 ^ (k + 1) = 0 := by
    rw [hsub]; exact Nat.div_eq_of_lt hq_lt
  exact ⟨hx1, hx2, by simp [refBlockIdx, hdiv], by dsimp only [tMap]; omega⟩

private def partDom {A B : Type*} [Fintype A] (f : A → Option B) : Finset A :=
  Finset.univ.filter fun a => (f a).isSome

private def partImg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → Option B) :
    Finset B :=
  Finset.univ.filter fun b => ∃ a, f a = some b

private theorem mem_partImg_iff {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → Option B) (b : B) : b ∈ partImg f ↔ ∃ a, f a = some b := by
  dsimp only [partImg]
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem card_partImg_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → Option B) (hinj : ∀ a1 a2 b, f a1 = some b → f a2 = some b → a1 = a2) :
    (partImg f).card = (partDom f).card := by
  symm
  refine Finset.card_bij (fun a ha => (f a).get (by simpa [partDom] using ha)) ?_ ?_ ?_
  · intro a ha
    exact (mem_partImg_iff f _).mpr ⟨a, (Option.some_get _).symm⟩
  · intro a1 ha1 a2 ha2 heq
    have h1 : f a1 = some ((f a1).get (by simpa [partDom] using ha1)) := (Option.some_get _).symm
    have h2 : f a2 = some ((f a2).get (by simpa [partDom] using ha2)) := (Option.some_get _).symm
    exact hinj a1 a2 _ h1 (heq ▸ h2)
  · intro b hb
    obtain ⟨a, ha⟩ := (mem_partImg_iff f b).mp hb
    exact ⟨a, by simp [partDom, ha], by simp [ha]⟩

private structure RefPartialBij (n s k : Nat) where
  h : Fin (s + 1) → Option (Fin (fullTreeSize n + 1))
  h_inj : ∀ x1 x2 y, h x1 = some y → h x2 = some y → x1 = x2
  h_zero : h 0 = some 0
  h_B0 : ∀ x y, h x = some y → x.val ≠ 0 → refBlockIdx s k n x.val = 0 → y.val = tMap s n x.val
  h_Bi : ∀ x y, h x = some y → x.val ≠ 0 → starBlockIdx k n y.val = refBlockIdx s k n x.val
  h_pos : ∀ x y, h x = some y → x.val ≠ 0 → 1 ≤ y.val

private structure RefCond (n s : Nat) where
  g : Fin (s + 1) → Option (Fin (fullTreeSize n + 1))
  w : Nat
  bij : RefPartialBij n s (widthSplitK w)
  g_zero : g 0 = some 0
  g_sub_h : ∀ x y, g x = some y → bij.h x = some y
  img_exact : ∀ y, (∃ x, bij.h x = some y) ↔
    (∃ x, g x = some y) ∨
      (∃ x gx, x.val ≠ 0 ∧ g x = some gx ∧
        (y.val = treeLStar n gx.val ∨ y.val = treeRStar n gx.val))

private theorem cond_h_card_le {n s : Nat} (p : RefCond n s) :
    (partDom p.bij.h).card + 2 ≤ 3 * (partDom p.g).card := by
  rw [← card_partImg_eq p.bij.h p.bij.h_inj]
  let S0 : Finset (Fin (s + 1)) := (partDom p.g).erase 0
  let SL : Finset (Fin (fullTreeSize n + 1)) :=
    S0.image fun x => ⟨min (treeLStar n (p.g x |>.getD 0).val) (fullTreeSize n),
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  let SR : Finset (Fin (fullTreeSize n + 1)) :=
    S0.image fun x => ⟨min (treeRStar n (p.g x |>.getD 0).val) (fullTreeSize n),
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hsub : partImg p.bij.h ⊆ partImg p.g ∪ SL ∪ SR := by
    intro y hy
    rcases (p.img_exact y).mp ((mem_partImg_iff p.bij.h y).mp hy) with
      hx | ⟨x, gx, hne, hxg, hlr⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_partImg_iff p.g y).mpr hx))
    · have hxS0 : x ∈ S0 := Finset.mem_erase.mpr ⟨fun hz => hne (by simp [hz]),
        by simp [partDom, hxg]⟩
      rcases hlr with hL | hR
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxS0, ?_⟩))
        apply Fin.ext
        have hy_le : treeLStar n gx.val ≤ fullTreeSize n := by rw [← hL]; exact Nat.lt_succ_iff.mp y.isLt
        simp [hxg, hL, min_eq_left hy_le]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxS0, ?_⟩)
        apply Fin.ext
        have hy_le : treeRStar n gx.val ≤ fullTreeSize n := by rw [← hR]; exact Nat.lt_succ_iff.mp y.isLt
        simp [hxg, hR, min_eq_left hy_le]
  have hginj : ∀ x1 x2 y, p.g x1 = some y → p.g x2 = some y → x1 = x2 :=
    fun x1 x2 y h1 h2 => p.bij.h_inj x1 x2 y (p.g_sub_h x1 y h1) (p.g_sub_h x2 y h2)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (partImg p.g ∪ SL) SR
  have hc3 := Finset.card_union_le (partImg p.g) SL
  have hcImg : (partImg p.g).card = (partDom p.g).card := card_partImg_eq p.g hginj
  have hcS0 : S0.card + 1 = (partDom p.g).card :=
    Finset.card_erase_add_one (by simp [partDom, p.g_zero])
  have hcL : SL.card ≤ S0.card := Finset.card_image_le
  have hcR : SR.card ≤ S0.card := Finset.card_image_le
  omega

private theorem cond_claim5 {n w s : Nat} (_hn : 1 ≤ n) (_hw : 1 ≤ w)
    (_hs1 : 6 * n * w ≤ s) (_hs2 : s ≤ 2 ^ n) (p : RefPartialBij n s (widthSplitK w))
    {hu hv : Fin (s + 1)} (hu0 : hu.val ≠ 0) (hv0 : hv.val ≠ 0)
    {yu yv : Fin (fullTreeSize n + 1)} (h1 : p.h hu = some yu) (h2 : p.h hv = some yv)
    (hlr : yv.val = treeLStar n yu.val ∨ yv.val = treeRStar n yu.val) :
    hv.val < hu.val := by
  have hyu_pos : 1 ≤ yu.val := p.h_pos hu yu h1 hu0
  have hyu_le : yu.val ≤ fullTreeSize n := Nat.lt_succ_iff.mp yu.isLt
  have hyv_pos : 1 ≤ yv.val := p.h_pos hv yv h2 hv0
  have hlv_lt : treeLevel n yu.val < n := by
    by_contra hnlv
    rcases hlr with hL | hR
    · dsimp only [treeLStar] at hL; split_ifs at hL; omega
    · dsimp only [treeRStar] at hR; split_ifs at hR; omega
  have hch := treeHeapQ_children hyu_pos hyu_le hlv_lt
  have hyv_lt : yv.val < yu.val := by
    rcases hlr with hL | hR <;> [exact hL ▸ hch.2.1; exact hR ▸ hch.2.2.2.2.2.1]
  have hlv_yv : treeLevel n yv.val = treeLevel n yu.val + 1 := by
    rcases hlr with hL | hR <;> [exact hL ▸ hch.2.2.2.1; exact hR ▸ hch.2.2.2.2.2.2.2]
  have hsu := p.h_Bi hu yu h1 hu0
  have hsv := p.h_Bi hv yv h2 hv0
  by_cases hB0 : refBlockIdx s (widthSplitK w) n hu.val = 0
  · have htu := p.h_B0 hu yu h1 hu0 hB0
    by_cases hBv0 : refBlockIdx s (widthSplitK w) n hv.val = 0
    · have htv := p.h_B0 hv yv h2 hv0 hBv0
      dsimp only [tMap] at htu htv; omega
    · have hlt_pos : 0 < refBlockIdx s (widthSplitK w) n hv.val := Nat.pos_of_ne_zero hBv0
      dsimp only [refBlockIdx] at hB0 hlt_pos
      have hK := Nat.pow_pos (by omega : 0 < 2) (n := widthSplitK w + 1)
      have hmin : (s + 1 - hu.val) / 2 ^ (widthSplitK w + 1) <
          (s + 1 - hv.val) / 2 ^ (widthSplitK w + 1) := by omega
      by_contra hge
      have hsub : s + 1 - hv.val ≤ s + 1 - hu.val := Nat.sub_le_sub_left (Nat.le_of_not_lt hge) _
      have hdiv := Nat.div_le_div_right (c := 2 ^ (widthSplitK w + 1)) hsub
      omega
  · have hge_k : widthSplitK w ≤ treeLevel n yu.val := by
      by_contra hlt_k
      have hst0 : starBlockIdx (widthSplitK w) n yu.val = 0 := by
        dsimp only [starBlockIdx]; omega
      exact hB0 (hsu.symm.trans hst0)
    have hlt_bi : refBlockIdx s (widthSplitK w) n hu.val <
        refBlockIdx s (widthSplitK w) n hv.val := by
      rw [← hsu, ← hsv]; dsimp only [starBlockIdx]; rw [hlv_yv]; omega
    dsimp only [refBlockIdx] at hlt_bi
    have hdiv : (s + 1 - hu.val) / 2 ^ (widthSplitK w + 1) <
        (s + 1 - hv.val) / 2 ^ (widthSplitK w + 1) := by omega
    by_contra hge
    have hsub : s + 1 - hv.val ≤ s + 1 - hu.val := Nat.sub_le_sub_left (Nat.le_of_not_lt hge) _
    have hd := Nat.div_le_div_right (c := 2 ^ (widthSplitK w + 1)) hsub
    omega

private def restrictG {n s : Nat} (p : RefCond n s) (I : List (Fin s))
    (x : Fin (s + 1)) : Option (Fin (fullTreeSize n + 1)) :=
  if x.val = 0 ∨ ∃ u ∈ I, u.succ = x then p.g x else none

private def restrictHPred {n s : Nat} (p : RefCond n s) (I : List (Fin s))
    (x : Fin (s + 1)) : Prop :=
  ∃ y, p.bij.h x = some y ∧
    ((∃ x', restrictG p I x' = some y) ∨
     (∃ x' gx, x'.val ≠ 0 ∧ restrictG p I x' = some gx ∧
       (y.val = treeLStar n gx.val ∨ y.val = treeRStar n gx.val)))

private theorem my_ite_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem my_ite_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private noncomputable def condRestrict {n s : Nat} (p : RefCond n s) (I : List (Fin s)) :
    RefCond n s := by
  classical
  exact
    { g := restrictG p I
      w := p.w
      g_zero := by simp [restrictG, p.g_zero]
      bij :=
        { h := fun x => if restrictHPred p I x then p.bij.h x else none
          h_inj := fun x1 x2 y h1 h2 => by
            by_cases hp1 : restrictHPred p I x1 <;> by_cases hp2 : restrictHPred p I x2 <;>
              simp only [hp1, hp2, ↓reduceIte] at h1 h2
            · exact p.bij.h_inj x1 x2 y h1 h2
            · cases h2
            · cases h1
            · cases h1
          h_zero := by
            have hpred : restrictHPred p I 0 :=
              ⟨0, p.bij.h_zero, Or.inl ⟨0, by simp [restrictG, p.g_zero]⟩⟩
            simp only [hpred, ↓reduceIte, p.bij.h_zero]
          h_B0 := fun x y hx hx0 hb0 => by
            by_cases hp : restrictHPred p I x
            · simp only [hp, ↓reduceIte] at hx
              exact p.bij.h_B0 x y hx hx0 hb0
            · simp only [hp, ↓reduceIte] at hx; cases hx
          h_Bi := fun x y hx hx0 => by
            by_cases hp : restrictHPred p I x
            · simp only [hp, ↓reduceIte] at hx
              exact p.bij.h_Bi x y hx hx0
            · simp only [hp, ↓reduceIte] at hx; cases hx
          h_pos := fun x y hx hx0 => by
            by_cases hp : restrictHPred p I x
            · simp only [hp, ↓reduceIte] at hx
              exact p.bij.h_pos x y hx hx0
            · simp only [hp, ↓reduceIte] at hx; cases hx }
      g_sub_h := fun x y hg => by
        by_cases hc : x.val = 0 ∨ ∃ u ∈ I, u.succ = x
        · have hg' : p.g x = some y := by
            dsimp only [restrictG] at hg; rw [my_ite_pos hc] at hg; exact hg
          have hhx := p.g_sub_h x y hg'
          have hcond : restrictHPred p I x := ⟨y, hhx, Or.inl ⟨x, hg⟩⟩
          exact (my_ite_pos hcond).trans hhx
        · dsimp only [restrictG] at hg; rw [my_ite_neg hc] at hg; cases hg
      img_exact := fun y => by
        constructor
        · rintro ⟨x, hx⟩
          dsimp only at hx
          by_cases hpred : restrictHPred p I x
          · rw [my_ite_pos hpred] at hx
            obtain ⟨y1, hy1, hcond⟩ := hpred
            have heq : y1 = y := Option.some.inj (hy1.symm.trans hx)
            subst heq
            exact hcond
          · rw [my_ite_neg hpred] at hx; cases hx
        · intro hy
          rcases hy with ⟨x, hx⟩ | ⟨x, gx, hx0, hxg, hlr⟩
          · have hxg' : restrictG p I x = some y := hx
            by_cases hc : x.val = 0 ∨ ∃ u ∈ I, u.succ = x
            · have hg' : p.g x = some y := by
                dsimp only [restrictG] at hx; rw [my_ite_pos hc] at hx; exact hx
              have hhx := p.g_sub_h x y hg'
              have hcond : restrictHPred p I x := ⟨y, hhx, Or.inl ⟨x, hxg'⟩⟩
              exact ⟨x, (my_ite_pos hcond).trans hhx⟩
            · dsimp only [restrictG] at hx; rw [my_ite_neg hc] at hx; cases hx
          · have hxg' : restrictG p I x = some gx := hxg
            by_cases hc : x.val = 0 ∨ ∃ u ∈ I, u.succ = x
            · have hg' : p.g x = some gx := by
                dsimp only [restrictG] at hxg; rw [my_ite_pos hc] at hxg; exact hxg
              obtain ⟨x', hx'⟩ := (p.img_exact y).mpr (Or.inr ⟨x, gx, hx0, hg', hlr⟩)
              have hcond : restrictHPred p I x' := ⟨y, hx', Or.inr ⟨x, gx, hx0, hxg', hlr⟩⟩
              exact ⟨x', (my_ite_pos hcond).trans hx'⟩
            · dsimp only [restrictG] at hxg
              rw [my_ite_neg hc] at hxg; cases hxg }

private theorem condRestrict_card_le {n s : Nat} (p : RefCond n s) (I : List (Fin s)) :
    (partDom (condRestrict p I).g).card ≤ I.length + 1 := by
  classical
  let S : Finset (Fin (s + 1)) := insert 0 (I.toFinset.image Fin.succ)
  have hsub : partDom (condRestrict p I).g ⊆ S := by
    intro x hx
    dsimp only [partDom] at hx
    have hxs : ((condRestrict p I).g x).isSome = true := (Finset.mem_filter.mp hx).2
    by_cases hc : x.val = 0 ∨ ∃ u ∈ I, u.succ = x
    · rcases hc with hz | ⟨u, hu, rfl⟩
      · have hxz : x = 0 := Fin.ext hz
        rw [hxz]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
    · dsimp only [condRestrict, restrictG] at hxs
      rw [my_ite_neg hc] at hxs; cases hxs
  have hc1 := Finset.card_le_card hsub
  dsimp only [S] at hc1
  have hc2 := Finset.card_insert_le (0 : Fin (s + 1)) (I.toFinset.image Fin.succ)
  have hc3 := Finset.card_image_le (f := Fin.succ) (s := I.toFinset)
  have hc4 := List.toFinset_card_le I
  omega

private theorem starBlock_card_ge {n w s i : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - widthSplitK w) :
    3 * w ≤ (Finset.univ.filter fun y : Fin (fullTreeSize n + 1) =>
      1 ≤ y.val ∧ starBlockIdx (widthSplitK w) n y.val = i).card := by
  have hkb := widthSplitK_bounds hn hw hs1 hs2
  set k := widthSplitK w
  have h3w : 3 * w ≤ 2 ^ (k + i) :=
    le_trans hkb.2.2.2.1 (Nat.pow_le_pow_right (by omega) (by omega))
  refine le_trans h3w ?_
  have h2ki_lt : 2 ^ (k + i) + (2 ^ (k + i) - 1) < fullTreeSize n + 1 := by
    have hp : 2 ^ (k + i + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 * 2 ^ (k + i) = 2 ^ (k + i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [fullTreeSize]; omega
  let f : Fin (2 ^ (k + i)) → Fin (fullTreeSize n + 1) :=
    fun q => ⟨fullTreeSize n + 1 - (2 ^ (k + i) + q.val), by omega⟩
  have hinj : Function.Injective f := fun q1 q2 heq =>
    Fin.ext (by have hv := congrArg Fin.val heq; dsimp only [f] at hv; omega)
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun y : Fin (fullTreeSize n + 1) =>
      1 ≤ y.val ∧ starBlockIdx (widthSplitK w) n y.val = i) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
    rw [Finset.mem_filter]
    have hq : treeHeapQ n (f q).val = 2 ^ (k + i) + q.val := by dsimp only [treeHeapQ, f]; omega
    have hlv : treeLevel n (f q).val = k + i := by
      dsimp only [treeLevel]; rw [hq]
      exact log2_eq_of_bounds (by omega) (by rw [Nat.pow_succ, Nat.mul_comm]; omega)
    exact ⟨Finset.mem_univ _, by dsimp only [f]; omega, by dsimp only [starBlockIdx]; rw [hlv]; omega⟩
  calc 2 ^ (k + i) = (Finset.univ : Finset (Fin (2 ^ (k + i)))).card := (Finset.card_fin _).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem refBlock_card_ge {n w s i : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - widthSplitK w) :
    3 * w ≤ (Finset.univ.filter fun x : Fin (s + 1) =>
      x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i).card := by
  have hkb := widthSplitK_bounds hn hw hs1 hs2
  set k := widthSplitK w
  have hsub_le : (n - k) * 2 ^ (k + 1) ≤ s := by
    calc (n - k) * 2 ^ (k + 1) ≤ n * 2 ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ n * (6 * w) := Nat.mul_le_mul_left _ (Nat.le_of_lt hkb.2.2.2.2.1)
      _ = 6 * n * w := by rw [Nat.mul_comm n (6 * w), Nat.mul_assoc, Nat.mul_comm w n, ← Nat.mul_assoc]
      _ ≤ s := hs1
  have h3w_s : 3 * w ≤ s := by
    calc 3 * w ≤ 6 * n * w := by
          have : 1 ≤ n := hn
          have : 3 * w ≤ 6 * 1 * w := by omega
          exact le_trans this (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
      _ ≤ s := hs1
  have h3w_sub : 3 * w + (n - k) * 2 ^ (k + 1) ≤ s + 1 := by
    have h3w := hkb.2.2.2.2.2.2
    rw [Nat.mul_comm (2 ^ (k + 1)) (n - k)] at h3w
    omega
  by_cases hilt : i < n - k
  · refine le_trans hkb.2.2.2.1 ?_
    have hK := Nat.pow_pos (by omega : 0 < 2) (n := k + 1)
    have hi2k : 1 ≤ i * 2 ^ (k + 1) := Nat.mul_pos hi1 hK
    have hmul : (i + 1) * 2 ^ (k + 1) ≤ (n - k) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hilt
    have hprod : (n - k) * 2 ^ (k + 1) ≤ s - 3 * w + 1 := by omega
    let f : Fin (2 ^ (k + 1)) → Fin (s + 1) := fun q =>
      ⟨s + 1 - (i * 2 ^ (k + 1) + q.val), by
        have hlt1 : i * 2 ^ (k + 1) + q.val < (i + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega⟩
    have hinj : Function.Injective f := fun q1 q2 heq => by
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      have h1 : i * 2 ^ (k + 1) + q1.val < s + 1 := by
        have : i * 2 ^ (k + 1) + q1.val < (i + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have h2 : i * 2 ^ (k + 1) + q2.val < s + 1 := by
        have : i * 2 ^ (k + 1) + q2.val < (i + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun x : Fin (s + 1) =>
        x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      rw [Finset.mem_filter]
      have hx1 : 1 ≤ (f q).val := by
        have h1 : i * 2 ^ (k + 1) + q.val < (i + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (i + 1) * 2 ^ (k + 1) ≤ s + 1 := by omega
        dsimp only [f]; omega
      have hsubq : s + 1 - (f q).val = i * 2 ^ (k + 1) + q.val := by
        have h1 : i * 2 ^ (k + 1) + q.val < (i + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        dsimp only [f]; omega
      have hdiv : (i * 2 ^ (k + 1) + q.val) / 2 ^ (k + 1) = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      dsimp only [refBlockIdx]
      change _ ∧ (f q).val ≠ 0 ∧ min (n - widthSplitK w) ((s + 1 - (f q).val) / 2 ^ (widthSplitK w + 1)) = i
      rw [hsubq]; change _ ∧ (f q).val ≠ 0 ∧ min (n - k) ((i * 2 ^ (k + 1) + q.val) / 2 ^ (k + 1)) = i
      rw [hdiv]
      exact ⟨Finset.mem_univ _, by omega, by omega⟩
    calc 2 ^ (k + 1) = (Finset.univ : Finset (Fin (2 ^ (k + 1)))).card := (Finset.card_fin _).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  · have hieq : i = n - k := by omega
    subst hieq
    let f : Fin (3 * w) → Fin (s + 1) := fun q => ⟨q.val + 1, by omega⟩
    have hinj : Function.Injective f := fun q1 q2 heq =>
      Fin.ext (by have hv := congrArg Fin.val heq; dsimp only [f] at hv; omega)
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun x : Fin (s + 1) =>
        x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = n - k) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      rw [Finset.mem_filter]
      have hK := Nat.pow_pos (by omega : 0 < 2) (n := k + 1)
      have hsubq : 2 ^ (k + 1) * (n - k) ≤ s + 1 - (q.val + 1) := by
        rw [Nat.mul_comm] at h3w_sub; omega
      have hdiv : n - k ≤ (s + 1 - (q.val + 1)) / 2 ^ (k + 1) := by
        rw [Nat.le_div_iff_mul_le hK, Nat.mul_comm]; exact hsubq
      dsimp only [refBlockIdx, f]
      exact ⟨Finset.mem_univ _, by omega, by change min (n - k) ((s + 1 - (q.val + 1)) / 2 ^ (k + 1)) = n - k; omega⟩
    calc 3 * w = (Finset.univ : Finset (Fin (3 * w))).card := (Finset.card_fin _).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub

private def addPairBij {n s k : Nat} (p : RefPartialBij n s k) (x : Fin (s + 1))
    (y : Fin (fullTreeSize n + 1)) (hfree : p.h x = none) (hnot : ∀ x', p.h x' ≠ some y)
    (hx0 : x.val ≠ 0) (hy1 : 1 ≤ y.val)
    (hb0 : refBlockIdx s k n x.val = 0 → y.val = tMap s n x.val)
    (hbi : starBlockIdx k n y.val = refBlockIdx s k n x.val) : RefPartialBij n s k where
  h z := if z = x then some y else p.h z
  h_inj z1 z2 w h1 h2 := by
    split_ifs at h1 h2 with c1 c2 c2
    · exact c1.trans c2.symm
    · cases h1; exact absurd h2 (hnot z2)
    · cases h2; exact absurd h1 (hnot z1)
    · exact p.h_inj z1 z2 w h1 h2
  h_zero := by
    have hzx : (0 : Fin (s + 1)) ≠ x := fun h => hx0 (by simp [← h])
    simp [hzx, p.h_zero]
  h_B0 z w hz hz0 hzb := by
    split_ifs at hz with cz
    · cases hz; subst cz; exact hb0 hzb
    · exact p.h_B0 z w hz hz0 hzb
  h_Bi z w hz hz0 := by
    split_ifs at hz with cz
    · cases hz; subst cz; exact hbi
    · exact p.h_Bi z w hz hz0
  h_pos z w hz hz0 := by
    split_ifs at hz with cz
    · cases hz; exact hy1
    · exact p.h_pos z w hz hz0

private theorem extendBij_one {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (p : RefPartialBij n s (widthSplitK w))
    (y : Fin (fullTreeSize n + 1)) (hy1 : 1 ≤ y.val)
    (hblock : let i := starBlockIdx (widthSplitK w) n y.val
      i = 0 ∨ (Finset.univ.filter fun x : Fin (s + 1) =>
        x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i ∧ (p.h x).isSome).card < 3 * w) :
    ∃ x : Fin (s + 1),
      p.h x = some y ∨ (p.h x = none ∧ (∀ x', p.h x' ≠ some y) ∧ x.val ≠ 0 ∧
        (refBlockIdx s (widthSplitK w) n x.val = 0 → y.val = tMap s n x.val) ∧
        starBlockIdx (widthSplitK w) n y.val = refBlockIdx s (widthSplitK w) n x.val) := by
  classical
  by_cases hex : ∃ x, p.h x = some y
  · obtain ⟨x, hx⟩ := hex; exact ⟨x, Or.inl hx⟩
  · have hnot : ∀ x', p.h x' ≠ some y := fun x' hx' => hex ⟨x', hx'⟩
    by_cases hB0 : starBlockIdx (widthSplitK w) n y.val = 0
    · have hti := tMap_inv_bounds hn hw hs1 hs2 y.val hy1 (Nat.lt_succ_iff.mp y.isLt) hB0
      let x : Fin (s + 1) := ⟨y.val + s - fullTreeSize n, by omega⟩
      have hxnone : p.h x = none := by
        rcases hpx : p.h x with _ | y'
        · rfl
        · have hy' : y'.val = tMap s n x.val := p.h_B0 x y' hpx (by dsimp [x]; omega) hti.2.2.1
          exact absurd ⟨x, (Fin.ext (hy'.trans hti.2.2.2)) ▸ hpx⟩ hex
      exact ⟨x, Or.inr ⟨hxnone, hnot, by dsimp [x]; omega, fun _ => hti.2.2.2.symm,
        hB0.trans hti.2.2.1.symm⟩⟩
    · set i := starBlockIdx (widthSplitK w) n y.val
      have hbc : (Finset.univ.filter fun x : Fin (s + 1) =>
          x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i ∧ (p.h x).isSome).card < 3 * w := by
        rcases hblock with hz | hb
        · exact absurd hz hB0
        · exact hb
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hB0
      have hbd := treeHeapQ_bounds hy1 (Nat.lt_succ_iff.mp y.isLt)
      have hi2 : i ≤ n - widthSplitK w := by dsimp only [i, starBlockIdx]; omega
      let Bi := Finset.univ.filter fun x : Fin (s + 1) =>
        x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i
      let BiDom := Finset.univ.filter fun x : Fin (s + 1) =>
        x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i ∧ (p.h x).isSome
      have hBi_ge : 3 * w ≤ Bi.card := refBlock_card_ge hn hw hs1 hs2 hi1 hi2
      have hne : (Bi \ BiDom).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hc := Finset.card_le_card hemp
        change BiDom.card < 3 * w at hbc
        omega
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hx
      have hxnone : p.h x = none := by
        by_contra hne_n
        have hsm : (p.h x).isSome = true := Option.isSome_iff_ne_none.mpr hne_n
        exact hx.2 ⟨Finset.mem_univ _, hx.1.2.1, hx.1.2.2, hsm⟩
      exact ⟨x, Or.inr ⟨hxnone, hnot, hx.1.2.1, fun hb0 => by omega, hx.1.2.2.symm⟩⟩

private theorem cond_claim7_aux {n s : Nat} (hn : 1 ≤ n) (p : RefCond n s)
    (hw : 1 ≤ p.w) (hs1 : 6 * n * p.w ≤ s) (hs2 : s ≤ 2 ^ n)
    (hcard : (partDom p.g).card ≤ p.w) (u : Fin s) :
    ∃ p' : RefCond n s, p'.w = p.w ∧
      (∀ x y, p.g x = some y → p'.g x = some y) ∧
      (∀ x y, p.bij.h x = some y → p'.bij.h x = some y) ∧
      (partDom p'.g).card ≤ p.w + 1 ∧ (p'.g u.succ).isSome := by
  classical
  let w := p.w
  change 1 ≤ w at hw
  change 6 * n * w ≤ s at hs1
  change (partDom p.g).card ≤ w at hcard
  change ∃ p' : RefCond n s, p'.w = w ∧
      (∀ x y, p.g x = some y → p'.g x = some y) ∧
      (∀ x y, p.bij.h x = some y → p'.bij.h x = some y) ∧
      (partDom p'.g).card ≤ w + 1 ∧ (p'.g u.succ).isSome
  by_cases hgu : (p.g u.succ).isSome
  · exact ⟨p, rfl, fun _ _ h => h, fun _ _ h => h, by omega, hgu⟩
  · have hgunone : p.g u.succ = none := Option.not_isSome_iff_eq_none.mp hgu
    have hhc := cond_h_card_le p
    have hp_bij_bound : (partDom p.bij.h).card ≤ 3 * w - 2 := by omega
    have hbij_u : ∃ (u' : Fin (fullTreeSize n + 1)) (p0 : RefPartialBij n s (widthSplitK w)),
        (∀ x y, p.bij.h x = some y → p0.h x = some y) ∧
        p0.h u.succ = some u' ∧ 1 ≤ u'.val ∧
        (∀ j, 1 ≤ j → j ≠ refBlockIdx s (widthSplitK w) n u.succ.val ∨ (p.bij.h u.succ).isSome →
          (Finset.univ.filter fun x : Fin (s + 1) =>
            x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = j ∧ (p0.h x).isSome).card ≤
            3 * w - 2) ∧
        (∀ y, (∃ x, p0.h x = some y) ↔ (∃ x, p.bij.h x = some y) ∨ y = u') := by
      rcases hhu : p.bij.h u.succ with _ | u'
      · by_cases hB0 : refBlockIdx s (widthSplitK w) n u.succ.val = 0
        · have htm := tMap_bounds hn hw hs1 hs2 u.succ.val (by simp) (by simp) hB0
          let u' : Fin (fullTreeSize n + 1) := ⟨tMap s n u.succ.val, by omega⟩
          have hnot : ∀ x', p.bij.h x' ≠ some u' := by
            intro x' hx'
            by_cases hx0 : x'.val = 0
            · have : x' = 0 := Fin.ext hx0; subst this; rw [p.bij.h_zero] at hx'
              have hval0 : u'.val = 0 := congrArg Fin.val (Option.some.inj hx'.symm)
              change tMap s n u.succ.val = 0 at hval0
              omega
            · have hxb0 : refBlockIdx s (widthSplitK w) n x'.val = 0 := by
                have := p.bij.h_Bi x' u' hx' hx0; rw [← this]; exact htm.2.2.1
              have hxt := p.bij.h_B0 x' u' hx' hx0 hxb0
              have hx_eq : x' = u.succ := Fin.ext (by
                have huval : u'.val = tMap s n u.succ.val := rfl
                dsimp only [tMap] at hxt huval
                have hxle : x'.val ≤ s := Nat.lt_succ_iff.mp x'.isLt
                have hule : u.succ.val ≤ s := Nat.lt_succ_iff.mp u.succ.isLt
                omega)
              subst hx_eq; rw [hhu] at hx'; cases hx'
          let p0 := addPairBij p.bij u.succ u' hhu hnot (by simp) htm.1 (fun _ => rfl)
            (htm.2.2.1.trans hB0.symm)
          refine ⟨u', p0, fun x y hx => by
              dsimp only [p0, addPairBij]; split_ifs with c
              · subst c; rw [hhu] at hx; cases hx
              · exact hx,
            by simp [p0, addPairBij], htm.1, fun j hj _ => ?_, fun y => by
              simp only [p0, addPairBij]
              constructor
              · rintro ⟨x, hx⟩; split_ifs at hx with c
                · exact Or.inr (Option.some.inj hx).symm
                · exact Or.inl ⟨x, hx⟩
              · rintro (⟨x, hx⟩ | rfl)
                · refine ⟨x, ?_⟩; split_ifs with c
                  · subst c; rw [hhu] at hx; cases hx
                  · exact hx
                · exact ⟨u.succ, by simp⟩⟩
          have hsub : (Finset.univ.filter fun x : Fin (s + 1) =>
              x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = j ∧ (p0.h x).isSome) ⊆
              partDom p.bij.h := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, partDom, p0, addPairBij] at hx ⊢
            rcases hx with ⟨hx0, hxj, hxs⟩
            split_ifs at hxs with c
            · subst c; omega
            · exact hxs
          exact le_trans (Finset.card_le_card hsub) hp_bij_bound
        · set iu := refBlockIdx s (widthSplitK w) n u.succ.val
          have hi1 : 1 ≤ iu := Nat.pos_of_ne_zero hB0
          have hi2 : iu ≤ n - widthSplitK w := by dsimp [iu, refBlockIdx]; exact min_le_left _ _
          let Bsi := Finset.univ.filter fun y : Fin (fullTreeSize n + 1) =>
            1 ≤ y.val ∧ starBlockIdx (widthSplitK w) n y.val = iu
          have hBsi_ge : 3 * w ≤ Bsi.card := starBlock_card_ge hn hw hs1 hs2 hi1 hi2
          have hcImg : (partImg p.bij.h).card = (partDom p.bij.h).card :=
            card_partImg_eq p.bij.h p.bij.h_inj
          have hne : (Bsi \ partImg p.bij.h).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hc := Finset.card_le_card hemp
            change Bsi.card ≤ (partImg p.bij.h).card at hc
            omega
          obtain ⟨u', hu'⟩ := hne
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_partImg_iff] at hu'
          have hnot : ∀ x', p.bij.h x' ≠ some u' := fun x' hx' => hu'.2 ⟨x', hx'⟩
          let p0 := addPairBij p.bij u.succ u' hhu hnot (by simp) hu'.1.2.1
            (fun hb0 => absurd hb0 (by change refBlockIdx s (widthSplitK p.w) n u.succ.val ≠ 0; exact hB0))
            hu'.1.2.2
          refine ⟨u', p0, fun x y hx => by
              dsimp only [p0, addPairBij]; split_ifs with c
              · subst c; rw [hhu] at hx; cases hx
              · exact hx,
            by simp [p0, addPairBij], hu'.1.2.1, fun j _ hj => ?_, fun y => by
              simp only [p0, addPairBij]
              constructor
              · rintro ⟨x, hx⟩; split_ifs at hx with c
                · exact Or.inr (Option.some.inj hx).symm
                · exact Or.inl ⟨x, hx⟩
              · rintro (⟨x, hx⟩ | rfl)
                · refine ⟨x, ?_⟩; split_ifs with c
                  · subst c; rw [hhu] at hx; cases hx
                  · exact hx
                · exact ⟨u.succ, by simp⟩⟩
          rcases hj with hjne | hsom
          · have hsub : (Finset.univ.filter fun x : Fin (s + 1) =>
                x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = j ∧ (p0.h x).isSome) ⊆
                partDom p.bij.h := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, partDom, p0, addPairBij] at hx ⊢
              rcases hx with ⟨hx0, hxj, hxs⟩
              split_ifs at hxs with c
              · subst c; exact absurd hxj.symm (by change j ≠ iu at hjne; exact hjne)
              · exact hxs
            exact le_trans (Finset.card_le_card hsub) hp_bij_bound
          · cases hsom
      · refine ⟨u', p.bij, fun _ _ h => h, hhu, p.bij.h_pos u.succ u' hhu (by simp),
          fun j _ _ => le_trans (Finset.card_le_card (fun x hx => by
            rw [Finset.mem_filter] at hx
            rw [partDom, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hx.2.2.2⟩)) hp_bij_bound,
          fun y => ⟨fun h => Or.inl h, fun h => by
            rcases h with h | rfl
            · exact h
            · exact ⟨u.succ, hhu⟩⟩⟩
    obtain ⟨u', p0, hp0_ext, hp0_u, hu'_pos, hp0_blk, hp0_img⟩ := hbij_u
    have hu'_le : u'.val ≤ fullTreeSize n := Nat.lt_succ_iff.mp u'.isLt
    have hChildBlk : ∀ {yval : Nat},
        (yval = treeLStar n u'.val ∨ yval = treeRStar n u'.val) →
        yval ≤ fullTreeSize n ∧
          (yval = 0 ∨ starBlockIdx (widthSplitK w) n yval = 0 ∨
            (1 ≤ starBlockIdx (widthSplitK w) n yval ∧
              starBlockIdx (widthSplitK w) n yval = starBlockIdx (widthSplitK w) n u'.val + 1)) := by
      intro yval hy
      by_cases hlv : treeLevel n u'.val < n
      · have hch := treeHeapQ_children hu'_pos hu'_le hlv
        have hyle : yval ≤ fullTreeSize n := by rcases hy with h | h <;> rw [h] <;> omega
        refine ⟨hyle, Or.inr ?_⟩
        have hst : treeLevel n yval = treeLevel n u'.val + 1 := by
          rcases hy with h | h <;> rw [h] <;> [exact hch.2.2.2.1; exact hch.2.2.2.2.2.2.2]
        by_cases hle0 : treeLevel n u'.val + 1 ≤ widthSplitK w
        · exact Or.inl (by dsimp [starBlockIdx]; omega)
        · right
          have hk1 : 1 ≤ starBlockIdx (widthSplitK w) n yval := by dsimp [starBlockIdx]; omega
          have heq : starBlockIdx (widthSplitK w) n yval = starBlockIdx (widthSplitK w) n u'.val + 1 := by
            by_cases hleu : treeLevel n u'.val ≤ widthSplitK w
            · have : treeLevel n u'.val = widthSplitK w := by omega
              dsimp [starBlockIdx]; omega
            · dsimp [starBlockIdx]; omega
          exact ⟨hk1, heq⟩
      · have hy0 : yval = 0 := by rcases hy with h | h <;> simp [treeLStar, treeRStar, hlv] at h <;> exact h
        exact ⟨by omega, Or.inl hy0⟩
    have hAdd : ∀ (q : RefPartialBij n s (widthSplitK w)) (yval : Nat),
        yval ≤ fullTreeSize n →
        (yval = 0 ∨ starBlockIdx (widthSplitK w) n yval = 0 ∨
          (Finset.univ.filter fun x : Fin (s + 1) =>
            x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val =
              starBlockIdx (widthSplitK w) n yval ∧ (q.h x).isSome).card < 3 * w) →
        ∃ q' : RefPartialBij n s (widthSplitK w),
          (∀ x y, q.h x = some y → q'.h x = some y) ∧
          (∀ j, (Finset.univ.filter fun x : Fin (s + 1) =>
              x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = j ∧ (q'.h x).isSome).card ≤
            (Finset.univ.filter fun x : Fin (s + 1) =>
              x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = j ∧ (q.h x).isSome).card + 1) ∧
          (∀ z, (∃ x, q'.h x = some z) ↔ (∃ x, q.h x = some z) ∨ z.val = yval) := by
      intro q yval hyval hblk
      by_cases hy0 : yval = 0
      · refine ⟨q, fun _ _ h => h, fun _ => Nat.le_succ _, fun z => ⟨fun h => Or.inl h, fun h => by
          rcases h with h | hz
          · exact h
          · exact ⟨0, by rw [show z = 0 from Fin.ext (hz.trans hy0)]; exact q.h_zero⟩⟩⟩
      · let y : Fin (fullTreeSize n + 1) := ⟨yval, Nat.lt_succ_of_le hyval⟩
        have hblk' : let i := starBlockIdx (widthSplitK w) n y.val
            i = 0 ∨ (Finset.univ.filter fun x : Fin (s + 1) =>
              x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val = i ∧ (q.h x).isSome).card < 3 * w := by
          rcases hblk with h | h | h
          · exact absurd h hy0
          · exact Or.inl h
          · exact Or.inr h
        obtain ⟨x, hx⟩ := extendBij_one hn hw hs1 hs2 q y (Nat.pos_of_ne_zero hy0) hblk'
        rcases hx with hsome | ⟨hxnone, hnot, hx0, hxb0, hxbi⟩
        · refine ⟨q, fun _ _ h => h, fun _ => Nat.le_succ _, fun z => ⟨fun h => Or.inl h, fun h => by
            rcases h with h | hz
            · exact h
            · exact ⟨x, by rw [show z = y from Fin.ext hz]; exact hsome⟩⟩⟩
        · let q' := addPairBij q x y hxnone hnot hx0 (Nat.pos_of_ne_zero hy0) hxb0 hxbi
          refine ⟨q', fun z w hz => by
              dsimp [q', addPairBij]; split_ifs with c
              · subst c; rw [hxnone] at hz; cases hz
              · exact hz,
            fun j => ?_, fun z => by
              simp only [q', addPairBij]
              constructor
              · rintro ⟨a, ha⟩; split_ifs at ha with c
                · exact Or.inr (by cases ha; rfl)
                · exact Or.inl ⟨a, ha⟩
              · rintro (⟨a, ha⟩ | hz)
                · refine ⟨a, ?_⟩; split_ifs with c
                  · subst c; rw [hxnone] at ha; cases ha
                  · exact ha
                · exact ⟨x, by simp [show z = y from Fin.ext hz]⟩⟩
          have hsub : (Finset.univ.filter fun a : Fin (s + 1) =>
              a.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n a.val = j ∧ (q'.h a).isSome) ⊆
              insert x (Finset.univ.filter fun a : Fin (s + 1) =>
                a.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n a.val = j ∧ (q.h a).isSome) := by
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              q', addPairBij] at ha ⊢
            rcases ha with ⟨ha1, ha2, ha3⟩
            split_ifs at ha3 with c
            · exact Or.inl c
            · exact Or.inr ⟨ha1, ha2, ha3⟩
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hbi_u' : starBlockIdx (widthSplitK w) n u'.val =
        refBlockIdx s (widthSplitK w) n u.succ.val := p0.h_Bi u.succ u' hp0_u (by simp)
    have hL_prop := hChildBlk (yval := treeLStar n u'.val) (Or.inl rfl)
    have hL_blk : (treeLStar n u'.val = 0 ∨ starBlockIdx (widthSplitK w) n (treeLStar n u'.val) = 0 ∨
        (Finset.univ.filter fun x : Fin (s + 1) =>
          x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val =
            starBlockIdx (widthSplitK w) n (treeLStar n u'.val) ∧ (p0.h x).isSome).card < 3 * w) := by
      rcases hL_prop.2 with h0 | h0 | ⟨hj1, hjeq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · refine Or.inr (Or.inr ?_)
        have hne_u : starBlockIdx (widthSplitK w) n (treeLStar n u'.val) ≠
            refBlockIdx s (widthSplitK w) n u.succ.val := by rw [← hbi_u']; omega
        have hle := hp0_blk _ hj1 (Or.inl hne_u)
        omega
    obtain ⟨p1, hp1_ext, hp1_cnt, hp1_img⟩ := hAdd p0 (treeLStar n u'.val) hL_prop.1 hL_blk
    have hR_prop := hChildBlk (yval := treeRStar n u'.val) (Or.inr rfl)
    have hR_blk : (treeRStar n u'.val = 0 ∨ starBlockIdx (widthSplitK w) n (treeRStar n u'.val) = 0 ∨
        (Finset.univ.filter fun x : Fin (s + 1) =>
          x.val ≠ 0 ∧ refBlockIdx s (widthSplitK w) n x.val =
            starBlockIdx (widthSplitK w) n (treeRStar n u'.val) ∧ (p1.h x).isSome).card < 3 * w) := by
      rcases hR_prop.2 with h0 | h0 | ⟨hj1, hjeq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · refine Or.inr (Or.inr ?_)
        have hne_u : starBlockIdx (widthSplitK w) n (treeRStar n u'.val) ≠
            refBlockIdx s (widthSplitK w) n u.succ.val := by rw [← hbi_u']; omega
        have hle0 := hp0_blk _ hj1 (Or.inl hne_u)
        have hle1 := hp1_cnt (starBlockIdx (widthSplitK w) n (treeRStar n u'.val))
        omega
    obtain ⟨p2, hp2_ext, _, hp2_img⟩ := hAdd p1 (treeRStar n u'.val) hR_prop.1 hR_blk
    let g' : Fin (s + 1) → Option (Fin (fullTreeSize n + 1)) :=
      fun x => if x = u.succ then some u' else p.g x
    let p' : RefCond n s :=
      { g := g'
        bij := p2
        w := w
        g_zero := by
          dsimp only [g']
          split_ifs with c
          · exact absurd (congrArg Fin.val c) (by simp)
          · exact p.g_zero
        g_sub_h := fun x y hx => by
          dsimp [g'] at hx
          split_ifs at hx with c
          · cases hx; subst c; exact hp2_ext _ _ (hp1_ext _ _ hp0_u)
          · exact hp2_ext _ _ (hp1_ext _ _ (hp0_ext _ _ (p.g_sub_h x y hx)))
        img_exact := fun y => by
          rw [hp2_img, hp1_img, hp0_img, p.img_exact]
          constructor
          · rintro ((((⟨x, hx⟩ | ⟨x, gx, hx0, hxg, hlr⟩) | rfl) | hL) | hR)
            · exact Or.inl ⟨x, by
                dsimp [g']; split_ifs with c
                · subst c; rw [hgunone] at hx; cases hx
                · exact hx⟩
            · exact Or.inr ⟨x, gx, hx0, by
                dsimp [g']; split_ifs with c
                · subst c; rw [hgunone] at hxg; cases hxg
                · exact hxg, hlr⟩
            · exact Or.inl ⟨u.succ, by simp [g']⟩
            · exact Or.inr ⟨u.succ, u', by simp, by simp [g'], Or.inl hL⟩
            · exact Or.inr ⟨u.succ, u', by simp, by simp [g'], Or.inr hR⟩
          · rintro (⟨x, hx⟩ | ⟨x, gx, hx0, hxg, hlr⟩)
            · dsimp [g'] at hx; split_ifs at hx with c
              · cases hx; exact Or.inl (Or.inl (Or.inr rfl))
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx⟩)))
            · dsimp [g'] at hxg; split_ifs at hxg with c
              · cases hxg
                rcases hlr with hL | hR
                · exact Or.inl (Or.inr hL)
                · exact Or.inr hR
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, gx, hx0, hxg, hlr⟩))) }
    refine ⟨p', rfl, fun x y hx => by
        dsimp [p', g']; split_ifs with c
        · subst c; rw [hgunone] at hx; cases hx
        · exact hx,
      fun x y hx => hp2_ext x y (hp1_ext x y (hp0_ext x y hx)), ?_, by simp [p', g']⟩
    have hsub : partDom p'.g ⊆ insert u.succ (partDom p.g) := by
      intro x hx
      simp only [partDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        p', g'] at hx ⊢
      split_ifs at hx with c
      · exact Or.inl c
      · exact Or.inr hx
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by omega))

private theorem cond_claim7 {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (p : RefCond n s)
    (hpw : p.w = w) (hcard : (partDom p.g).card ≤ w) (u : Fin s) :
    ∃ p' : RefCond n s, p'.w = w ∧
      (∀ x y, p.g x = some y → p'.g x = some y) ∧
      (∀ x y, p.bij.h x = some y → p'.bij.h x = some y) ∧
      (partDom p'.g).card ≤ w + 1 ∧ (p'.g u.succ).isSome := by
  subst hpw
  exact cond_claim7_aux hn p hw hs1 hs2 hcard u

private noncomputable def condEvalVar {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (x : Fin (refVarCount n F.length s)) : Option Bool :=
  match decodeRRefSym (liftRefVar x) with
  | .d u i b => (p.g u.succ).map fun gu => treeDStar n gu.val i b
  | .v u i => (p.g u.succ).map fun gu => decide (i.val = treeVStar n gu.val)
  | .ax u j => (p.g u.succ).map fun gu => decide (j.val = treeIStar F hunsat gu.val)
  | .l u v => (p.g u.succ).map fun gu =>
      (p.bij.h v).elim false (fun y => decide (y.val = treeLStar n gu.val))
  | .r u v => (p.g u.succ).map fun gu =>
      (p.bij.h v).elim false (fun y => decide (y.val = treeRStar n gu.val))
  | .p _ => none

private noncomputable def condEvalLit {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (lt : Lit (refVarCount n F.length s)) : Option Bool :=
  (condEvalVar F hunsat p lt.var).map fun b => b == lt.sign

private def condClauseUnsat {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (c : Clause (refVarCount n F.length s)) : Prop :=
  ∀ lt ∈ c, condEvalLit F hunsat p lt = some false

private def condClauseSat {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (c : Clause (refVarCount n F.length s)) : Prop :=
  ∃ lt ∈ c, condEvalLit F hunsat p lt = some true

private theorem decode_liftRefVar_ne_p {n m s : Nat} (x : Fin (refVarCount n m s)) (u : Fin s) :
    decodeRRefSym (liftRefVar x) ≠ RRefSym.p u := by
  intro heq
  dsimp only [decodeRRefSym, liftRefVar] at heq
  have hlt : x.val < refVarCount n m s := x.isLt
  split_ifs at heq

private theorem condEvalVar_isSome_iff {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (x : Fin (refVarCount n F.length s)) :
    (condEvalVar F hunsat p x).isSome ↔ (p.g (refMentionIndex x).succ).isSome := by
  dsimp only [condEvalVar, refMentionIndex, rrefMentionIndex]
  rcases hx : decodeRRefSym (liftRefVar x) with ⟨u, i, b⟩ | ⟨u, i⟩ | ⟨u, j⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u⟩
  · simp [RRefSym.idx]
  · simp [RRefSym.idx]
  · simp [RRefSym.idx]
  · simp [RRefSym.idx]
  · simp [RRefSym.idx]
  · exact absurd hx (decode_liftRefVar_ne_p x u)

private theorem condEvalVar_mono {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} {p p' : RefCond n s}
    (hg : ∀ x y, p.g x = some y → p'.g x = some y)
    (hh : ∀ x y, p.bij.h x = some y → p'.bij.h x = some y)
    {x : Fin (refVarCount n F.length s)} {b : Bool}
    (hev : condEvalVar F hunsat p x = some b) :
    condEvalVar F hunsat p' x = some b := by
  dsimp only [condEvalVar] at hev ⊢
  rcases hx : decodeRRefSym (liftRefVar x) with ⟨u, i, b'⟩ | ⟨u, i⟩ | ⟨u, j⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u⟩
  · rw [hx] at hev; dsimp only at hev ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hev
    rw [hg u.succ gu hgu]; exact Option.map_eq_some_iff.mpr ⟨gu, rfl, hval⟩
  · rw [hx] at hev; dsimp only at hev ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hev
    rw [hg u.succ gu hgu]; exact Option.map_eq_some_iff.mpr ⟨gu, rfl, hval⟩
  · rw [hx] at hev; dsimp only at hev ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hev
    rw [hg u.succ gu hgu]; exact Option.map_eq_some_iff.mpr ⟨gu, rfl, hval⟩
  · rw [hx] at hev; dsimp only at hev ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hev
    rw [hg u.succ gu hgu]
    simp only [Option.map_some, Option.some.injEq]
    rcases hv : p.bij.h v with _ | y
    · rw [hv] at hval
      rcases hv' : p'.bij.h v with _ | y'
      · simp [← hval]
      · have hlt_fs : treeLStar n gu.val ≤ fullTreeSize n :=
          treeLStar_le (p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp))
            (Nat.lt_succ_iff.mp gu.isLt)
        let yL : Fin (fullTreeSize n + 1) := ⟨treeLStar n gu.val, Nat.lt_succ_of_le hlt_fs⟩
        obtain ⟨v0, hv0⟩ := (p.img_exact yL).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inl rfl⟩)
        have hv0' := hh v0 yL hv0
        rcases hbe : decide (y'.val = treeLStar n gu.val)
        · simp only [Option.elim_some]; rw [hbe]; exact hval
        · exfalso
          have heq_y : y' = yL := Fin.ext (of_decide_eq_true hbe)
          have hv_eq := p'.bij.h_inj v v0 yL (heq_y ▸ hv') hv0'
          subst hv_eq; rw [hv0] at hv; cases hv
    · rw [hh v y hv]; simpa [hv] using hval
  · rw [hx] at hev; dsimp only at hev ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hev
    rw [hg u.succ gu hgu]
    simp only [Option.map_some, Option.some.injEq]
    rcases hv : p.bij.h v with _ | y
    · rw [hv] at hval
      rcases hv' : p'.bij.h v with _ | y'
      · simp [← hval]
      · have hlt_fs : treeRStar n gu.val ≤ fullTreeSize n :=
          treeRStar_le (p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp))
            (Nat.lt_succ_iff.mp gu.isLt)
        let yR : Fin (fullTreeSize n + 1) := ⟨treeRStar n gu.val, Nat.lt_succ_of_le hlt_fs⟩
        obtain ⟨v0, hv0⟩ := (p.img_exact yR).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inr rfl⟩)
        have hv0' := hh v0 yR hv0
        rcases hbe : decide (y'.val = treeRStar n gu.val)
        · simp only [Option.elim_some]; rw [hbe]; exact hval
        · exfalso
          have heq_y : y' = yR := Fin.ext (of_decide_eq_true hbe)
          have hv_eq := p'.bij.h_inj v v0 yR (heq_y ▸ hv') hv0'
          subst hv_eq; rw [hv0] at hv; cases hv
    · rw [hh v y hv]; simpa [hv] using hval
  · rw [hx] at hev; cases hev

private theorem condEvalLit_mono {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} {p p' : RefCond n s}
    (hg : ∀ x y, p.g x = some y → p'.g x = some y)
    (hh : ∀ x y, p.bij.h x = some y → p'.bij.h x = some y)
    {lt : Lit (refVarCount n F.length s)} {b : Bool}
    (hev : condEvalLit F hunsat p lt = some b) :
    condEvalLit F hunsat p' lt = some b := by
  dsimp only [condEvalLit] at hev ⊢
  obtain ⟨bv, hbv, heq⟩ := Option.map_eq_some_iff.mp hev
  exact Option.map_eq_some_iff.mpr ⟨bv, condEvalVar_mono F hunsat hg hh hbv, heq⟩

private theorem cond_claim8 {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (p : RefCond n s) (hpw : p.w = w) {c : Clause (refVarCount n F.length s)}
    (hc : c ∈ refCNF F s) (hdom : ∀ u ∈ refClauseIndices c, (p.g u.succ).isSome = true) :
    condClauseSat F hunsat p c := by
  subst hpw
  have hs0 : 0 < s := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn) hw
    omega
  dsimp only [refCNF] at hc
  rw [dite_eq_left_of_eq_true (eq_true hs0)] at hc
  obtain ⟨bk, _, hcb⟩ := List.mem_flatMap.mp hc
  have hmem_dom : ∀ {lt : Lit (refVarCount n F.length s)}, lt ∈ c →
      ∃ gu, p.g (refMentionIndex lt.var).succ = some gu := fun {lt} hlt =>
    Option.isSome_iff_exists.mp (hdom _ (refClauseIndices_mem.mpr ⟨lt, hlt, rfl⟩))
  have hD : ∀ (u : Fin s) (i : Fin n) (b : Bool) (gu : Fin (fullTreeSize n + 1)),
      p.g u.succ = some gu →
      condEvalVar F hunsat p (refVarD (m := F.length) u i b) =
        some (treeDStar n gu.val i b) := by
    intro u i b gu hgu
    have hd : decodeRRefSym (liftRefVar (refVarD (m := F.length) u i b)) =
        RRefSym.d (m := F.length) u i b := by
      change decodeRRefSym (encodeRRefSym (RRefSym.d (m := F.length) u i b)) = _
      exact decodeRRefSym_encodeRRefSym _
    dsimp only [condEvalVar]; rw [hd]; dsimp only; rw [hgu]; rfl
  have hV : ∀ (u : Fin s) (i : Fin (n + 1)) (gu : Fin (fullTreeSize n + 1)),
      p.g u.succ = some gu →
      condEvalVar F hunsat p (refVarV (m := F.length) u i) =
        some (decide (i.val = treeVStar n gu.val)) := by
    intro u i gu hgu
    have hd : decodeRRefSym (liftRefVar (refVarV (m := F.length) u i)) =
        RRefSym.v (m := F.length) u i := by
      change decodeRRefSym (encodeRRefSym (RRefSym.v (m := F.length) u i)) = _
      exact decodeRRefSym_encodeRRefSym _
    dsimp only [condEvalVar]; rw [hd]; dsimp only; rw [hgu]; rfl
  have hI : ∀ (u : Fin s) (j : Fin (F.length + 1)) (gu : Fin (fullTreeSize n + 1)),
      p.g u.succ = some gu →
      condEvalVar F hunsat p (refVarI u j) =
        some (decide (j.val = treeIStar F hunsat gu.val)) := by
    intro u j gu hgu
    have hd : decodeRRefSym (liftRefVar (refVarI (n := n) u j)) =
        RRefSym.ax (m := F.length) u j := by
      change decodeRRefSym (encodeRRefSym (RRefSym.ax (m := F.length) u j)) = _
      exact decodeRRefSym_encodeRRefSym _
    dsimp only [condEvalVar]; rw [hd]; dsimp only; rw [hgu]; rfl
  have hL : ∀ (u : Fin s) (v : Fin (s + 1)) (gu : Fin (fullTreeSize n + 1)),
      p.g u.succ = some gu →
      condEvalVar F hunsat p (refVarL (n := n) (m := F.length) u v) =
        some ((p.bij.h v).elim false (fun y => decide (y.val = treeLStar n gu.val))) := by
    intro u v gu hgu
    have hd : decodeRRefSym (liftRefVar (refVarL (n := n) (m := F.length) u v)) =
        RRefSym.l (n := n) (m := F.length) u v := by
      change decodeRRefSym (encodeRRefSym (RRefSym.l (n := n) (m := F.length) u v)) = _
      exact decodeRRefSym_encodeRRefSym _
    dsimp only [condEvalVar]; rw [hd]; dsimp only; rw [hgu]; rfl
  have hR : ∀ (u : Fin s) (v : Fin (s + 1)) (gu : Fin (fullTreeSize n + 1)),
      p.g u.succ = some gu →
      condEvalVar F hunsat p (refVarR (n := n) (m := F.length) u v) =
        some ((p.bij.h v).elim false (fun y => decide (y.val = treeRStar n gu.val))) := by
    intro u v gu hgu
    have hd : decodeRRefSym (liftRefVar (refVarR (n := n) (m := F.length) u v)) =
        RRefSym.r (n := n) (m := F.length) u v := by
      change decodeRRefSym (encodeRRefSym (RRefSym.r (n := n) (m := F.length) u v)) = _
      exact decodeRRefSym_encodeRRefSym _
    dsimp only [condEvalVar]; rw [hd]; dsimp only; rw [hgu]; rfl
  fin_cases bk <;> dsimp only [refBlock] at hcb
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom (List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
    rw [refMentionIndex_refVarV] at hgu
    have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
    have := treeHeapQ_bounds hgu1 (Nat.lt_succ_iff.mp gu.isLt)
    have hlt : treeVStar n gu.val < n + 1 := by dsimp only [treeVStar]; split_ifs <;> omega
    exact ⟨⟨refVarV u ⟨treeVStar n gu.val, hlt⟩, true⟩,
      List.mem_map.mpr ⟨⟨treeVStar n gu.val, hlt⟩, List.mem_finRange _, rfl⟩,
      by simp [condEvalLit, hV u _ gu hgu]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom (List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
    rw [refMentionIndex_refVarI] at hgu
    have hlt : treeIStar F hunsat gu.val < F.length + 1 := by
      dsimp only [treeIStar]; split_ifs
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (leafFalsifiedClause F hunsat gu.val).isLt
    exact ⟨⟨refVarI u ⟨treeIStar F hunsat gu.val, hlt⟩, true⟩,
      List.mem_map.mpr ⟨⟨treeIStar F hunsat gu.val, hlt⟩, List.mem_finRange _, rfl⟩,
      by simp [condEvalLit, hI u _ gu hgu]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom (List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
    rw [refMentionIndex_refVarL] at hgu
    have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
    have hlt : treeLStar n gu.val ≤ fullTreeSize n :=
      treeLStar_le hgu1 (Nat.lt_succ_iff.mp gu.isLt)
    let yL : Fin (fullTreeSize n + 1) := ⟨treeLStar n gu.val, Nat.lt_succ_of_le hlt⟩
    obtain ⟨v, hv⟩ := (p.img_exact yL).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inl rfl⟩)
    exact ⟨⟨refVarL u v, true⟩, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩,
      by simp [condEvalLit, hL u v gu hgu, hv, yL]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom (List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
    rw [refMentionIndex_refVarR] at hgu
    have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
    have hlt : treeRStar n gu.val ≤ fullTreeSize n :=
      treeRStar_le hgu1 (Nat.lt_succ_iff.mp gu.isLt)
    let yR : Fin (fullTreeSize n + 1) := ⟨treeRStar n gu.val, Nat.lt_succ_of_le hlt⟩
    obtain ⟨v, hv⟩ := (p.img_exact yR).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inr rfl⟩)
    exact ⟨⟨refVarR u v, true⟩, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩,
      by simp [condEvalLit, hR u v gu hgu, hv, yR]⟩
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp with hne; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarV] at hgu
    have hne' : pr.1.val ≠ pr.2.val := fun he => hne (Fin.ext he)
    by_cases h1 : pr.1.val = treeVStar n gu.val
    · refine ⟨⟨refVarV u pr.2, false⟩, by simp, ?_⟩
      simp [condEvalLit, hV u pr.2 gu hgu, show pr.2.val ≠ treeVStar n gu.val by omega]
    · refine ⟨⟨refVarV u pr.1, false⟩, by simp, ?_⟩
      simp [condEvalLit, hV u pr.1 gu hgu, h1]
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp with hne; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    have hne' : pr.1.val ≠ pr.2.val := fun he => hne (Fin.ext he)
    by_cases h1 : pr.1.val = treeIStar F hunsat gu.val
    · refine ⟨⟨refVarI u pr.2, false⟩, by simp, ?_⟩
      simp [condEvalLit, hI u pr.2 gu hgu, show pr.2.val ≠ treeIStar F hunsat gu.val by omega]
    · refine ⟨⟨refVarI u pr.1, false⟩, by simp, ?_⟩
      simp [condEvalLit, hI u pr.1 gu hgu, h1]
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp with hne; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarL] at hgu
    rcases hv1 : p.bij.h pr.1 with _ | y1
    · exact ⟨⟨refVarL u pr.1, false⟩, by simp, by simp [condEvalLit, hL u pr.1 gu hgu, hv1]⟩
    · by_cases hy1 : y1.val = treeLStar n gu.val
      · rcases hv2 : p.bij.h pr.2 with _ | y2
        · exact ⟨⟨refVarL u pr.2, false⟩, by simp, by simp [condEvalLit, hL u pr.2 gu hgu, hv2]⟩
        · have hy2 : y2.val ≠ treeLStar n gu.val := fun h =>
            hne (p.bij.h_inj pr.1 pr.2 y1 hv1 ((Fin.ext (h.trans hy1.symm)) ▸ hv2))
          exact ⟨⟨refVarL u pr.2, false⟩, by simp,
            by simp [condEvalLit, hL u pr.2 gu hgu, hv2, hy2]⟩
      · exact ⟨⟨refVarL u pr.1, false⟩, by simp,
          by simp [condEvalLit, hL u pr.1 gu hgu, hv1, hy1]⟩
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp with hne; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarR] at hgu
    rcases hv1 : p.bij.h pr.1 with _ | y1
    · exact ⟨⟨refVarR u pr.1, false⟩, by simp, by simp [condEvalLit, hR u pr.1 gu hgu, hv1]⟩
    · by_cases hy1 : y1.val = treeRStar n gu.val
      · rcases hv2 : p.bij.h pr.2 with _ | y2
        · exact ⟨⟨refVarR u pr.2, false⟩, by simp, by simp [condEvalLit, hR u pr.2 gu hgu, hv2]⟩
        · have hy2 : y2.val ≠ treeRStar n gu.val := fun h =>
            hne (p.bij.h_inj pr.1 pr.2 y1 hv1 ((Fin.ext (h.trans hy1.symm)) ▸ hv2))
          exact ⟨⟨refVarR u pr.2, false⟩, by simp,
            by simp [condEvalLit, hR u pr.2 gu hgu, hv2, hy2]⟩
      · exact ⟨⟨refVarR u pr.1, false⟩, by simp,
          by simp [condEvalLit, hR u pr.1 gu hgu, hv1, hy1]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    by_cases hlv : treeLevel n gu.val < n
    · exact ⟨⟨refVarV u 0, false⟩, by simp, by simp [condEvalLit, hV u 0 gu hgu, treeVStar, hlv]⟩
    · exact ⟨⟨refVarI u 0, false⟩, by simp, by simp [condEvalLit, hI u 0 gu hgu, treeIStar, hlv]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    by_cases hlv : treeLevel n gu.val < n
    · exact ⟨⟨refVarI u 0, true⟩, by simp, by simp [condEvalLit, hI u 0 gu hgu, treeIStar, hlv]⟩
    · exact ⟨⟨refVarV u 0, true⟩, by simp, by simp [condEvalLit, hV u 0 gu hgu, treeVStar, hlv]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    by_cases hlv : treeLevel n gu.val < n
    · have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
      have hch := treeHeapQ_children hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv
      refine ⟨⟨refVarL u 0, false⟩, by simp, ?_⟩
      simp only [condEvalLit, hL u 0 gu hgu, p.bij.h_zero, Option.elim_some, Fin.val_zero,
        Option.map_some, Option.some.injEq, beq_false]
      have hpos : 0 < treeLStar n gu.val := hch.1
      simp [Nat.ne_of_lt hpos]
    · exact ⟨⟨refVarI u 0, false⟩, by simp, by simp [condEvalLit, hI u 0 gu hgu, treeIStar, hlv]⟩
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcb
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    by_cases hlv : treeLevel n gu.val < n
    · have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
      have hch := treeHeapQ_children hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv
      refine ⟨⟨refVarR u 0, false⟩, by simp, ?_⟩
      simp only [condEvalLit, hR u 0 gu hgu, p.bij.h_zero, Option.elim_some, Fin.val_zero,
        Option.map_some, Option.some.injEq, beq_false]
      have hpos : 0 < treeRStar n gu.val := hch.2.2.2.2.1
      simp [Nat.ne_of_lt hpos]
    · exact ⟨⟨refVarI u 0, false⟩, by simp, by simp [condEvalLit, hI u 0 gu hgu, treeIStar, hlv]⟩
  · obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hcb
    split_ifs at hp with hle; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarL] at hgu
    refine ⟨⟨refVarL pr.1 ⟨pr.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
    simp only [condEvalLit, hL pr.1 ⟨pr.2.val + 1, by omega⟩ gu hgu, Option.map_some,
      Option.some.injEq, beq_false, Bool.not_eq_true']
    rcases hv : p.bij.h pr.2.succ with _ | yv
    · change (p.bij.h pr.2.succ).elim false (fun y => decide (y.val = treeLStar n gu.val)) = false
      rw [hv]; rfl
    · change (p.bij.h pr.2.succ).elim false (fun y => decide (y.val = treeLStar n gu.val)) = false
      rw [hv]; simp only [Option.elim_some, decide_eq_false_iff_not]
      intro hyeq
      have hlt := cond_claim5 hn hw hs1 hs2 p.bij (by simp) (by simp) (p.g_sub_h _ _ hgu) hv
        (Or.inl hyeq)
      simp at hlt; omega
  · obtain ⟨pr, _, hp⟩ := List.mem_filterMap.mp hcb
    split_ifs at hp with hle; cases hp
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarR] at hgu
    refine ⟨⟨refVarR pr.1 ⟨pr.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
    simp only [condEvalLit, hR pr.1 ⟨pr.2.val + 1, by omega⟩ gu hgu, Option.map_some,
      Option.some.injEq, beq_false, Bool.not_eq_true']
    rcases hv : p.bij.h pr.2.succ with _ | yv
    · change (p.bij.h pr.2.succ).elim false (fun y => decide (y.val = treeRStar n gu.val)) = false
      rw [hv]; rfl
    · change (p.bij.h pr.2.succ).elim false (fun y => decide (y.val = treeRStar n gu.val)) = false
      rw [hv]; simp only [Option.elim_some, decide_eq_false_iff_not]
      intro hyeq
      have hlt := cond_claim5 hn hw hs1 hs2 p.bij (by simp) (by simp) (p.g_sub_h _ _ hgu) hv
        (Or.inr hyeq)
      simp at hlt; omega
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hcb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarL] at hgu
    obtain ⟨gv, hgv⟩ := hmem_dom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [refMentionIndex_refVarD] at hgv
    have hgu1 : 1 ≤ gu.val := p.bij.h_pos uv.1.succ gu (p.g_sub_h _ _ hgu) (by simp)
    have hgv_h : p.bij.h uv.2.succ = some gv := p.g_sub_h uv.2.succ gv hgv
    by_cases h1 : gv.val = treeLStar n gu.val
    · by_cases h2 : i.val + 1 = treeVStar n gu.val
      · obtain ⟨hlv, hi⟩ := treeLevel_lt_of_eq_treeVStar h2
        have ht := treeDStar_child_pivot hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv false h1 i hi
        exact ⟨⟨refVarD uv.2 i false, true⟩, by simp, by simp [condEvalLit, hD uv.2 i false gv hgv, ht]⟩
      · exact ⟨⟨refVarV uv.1 ⟨i.val + 1, by omega⟩, false⟩, by simp,
          by simp [condEvalLit, hV uv.1 _ gu hgu, h2]⟩
    · refine ⟨⟨refVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
      change Option.map (fun b => b == false) (condEvalVar F hunsat p (refVarL uv.1 uv.2.succ)) = some true
      simp [hL uv.1 uv.2.succ gu hgu, hgv_h, h1]
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hcb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarR] at hgu
    obtain ⟨gv, hgv⟩ := hmem_dom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [refMentionIndex_refVarD] at hgv
    have hgu1 : 1 ≤ gu.val := p.bij.h_pos uv.1.succ gu (p.g_sub_h _ _ hgu) (by simp)
    have hgv_h : p.bij.h uv.2.succ = some gv := p.g_sub_h uv.2.succ gv hgv
    by_cases h1 : gv.val = treeRStar n gu.val
    · by_cases h2 : i.val + 1 = treeVStar n gu.val
      · obtain ⟨hlv, hi⟩ := treeLevel_lt_of_eq_treeVStar h2
        have ht := treeDStar_child_pivot hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv true h1 i hi
        exact ⟨⟨refVarD uv.2 i true, true⟩, by simp, by simp [condEvalLit, hD uv.2 i true gv hgv, ht]⟩
      · exact ⟨⟨refVarV uv.1 ⟨i.val + 1, by omega⟩, false⟩, by simp,
          by simp [condEvalLit, hV uv.1 _ gu hgu, h2]⟩
    · refine ⟨⟨refVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
      change Option.map (fun b => b == false) (condEvalVar F hunsat p (refVarR uv.1 uv.2.succ)) = some true
      simp [hR uv.1 uv.2.succ gu hgu, hgv_h, h1]
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hcb
    obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
    split_ifs at hii' with hne
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii'
      obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
      rw [refMentionIndex_refVarL] at hgu
      obtain ⟨gv, hgv⟩ := hmem_dom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [refMentionIndex_refVarD] at hgv
      have hgu1 : 1 ≤ gu.val := p.bij.h_pos uv.1.succ gu (p.g_sub_h _ _ hgu) (by simp)
      have hgv_h : p.bij.h uv.2.succ = some gv := p.g_sub_h uv.2.succ gv hgv
      by_cases h1 : gv.val = treeLStar n gu.val
      · by_cases h2 : ii'.1.val + 1 = treeVStar n gu.val
        · obtain ⟨hlv, hi⟩ := treeLevel_lt_of_eq_treeVStar h2
          have heq_d := treeDStar_child_preserve_eq hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv false h1
            ii'.1 ii'.2 hi hne b
          by_cases hdb : treeDStar n gu.val ii'.2 b = true
          · exact ⟨⟨refVarD uv.1 ii'.2 b, true⟩, by simp,
              by simp [condEvalLit, hD uv.1 ii'.2 b gu hgu, hdb]⟩
          · have hgv_f : treeDStar n gv.val ii'.2 b = false := by
              rw [heq_d]; exact Bool.eq_false_iff.mpr hdb
            exact ⟨⟨refVarD uv.2 ii'.2 b, false⟩, by simp,
              by simp [condEvalLit, hD uv.2 ii'.2 b gv hgv, hgv_f]⟩
        · exact ⟨⟨refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩, by simp,
            by simp [condEvalLit, hV uv.1 _ gu hgu, h2]⟩
      · refine ⟨⟨refVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
        change Option.map (fun b => b == false) (condEvalVar F hunsat p (refVarL uv.1 uv.2.succ)) = some true
        simp [hL uv.1 uv.2.succ gu hgu, hgv_h, h1]
    · cases hii'
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hcb
    obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
    split_ifs at hii' with hne
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii'
      obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
      rw [refMentionIndex_refVarR] at hgu
      obtain ⟨gv, hgv⟩ := hmem_dom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [refMentionIndex_refVarD] at hgv
      have hgu1 : 1 ≤ gu.val := p.bij.h_pos uv.1.succ gu (p.g_sub_h _ _ hgu) (by simp)
      have hgv_h : p.bij.h uv.2.succ = some gv := p.g_sub_h uv.2.succ gv hgv
      by_cases h1 : gv.val = treeRStar n gu.val
      · by_cases h2 : ii'.1.val + 1 = treeVStar n gu.val
        · obtain ⟨hlv, hi⟩ := treeLevel_lt_of_eq_treeVStar h2
          have heq_d := treeDStar_child_preserve_eq hgu1 (Nat.lt_succ_iff.mp gu.isLt) hlv true h1
            ii'.1 ii'.2 hi hne b
          by_cases hdb : treeDStar n gu.val ii'.2 b = true
          · exact ⟨⟨refVarD uv.1 ii'.2 b, true⟩, by simp,
              by simp [condEvalLit, hD uv.1 ii'.2 b gu hgu, hdb]⟩
          · have hgv_f : treeDStar n gv.val ii'.2 b = false := by
              rw [heq_d]; exact Bool.eq_false_iff.mpr hdb
            exact ⟨⟨refVarD uv.2 ii'.2 b, false⟩, by simp,
              by simp [condEvalLit, hD uv.2 ii'.2 b gv hgv, hgv_f]⟩
        · exact ⟨⟨refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩, by simp,
            by simp [condEvalLit, hV uv.1 _ gu hgu, h2]⟩
      · refine ⟨⟨refVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
        change Option.map (fun b => b == false) (condEvalVar F hunsat p (refVarR uv.1 uv.2.succ)) = some true
        simp [hR uv.1 uv.2.succ gu hgu, hgv_h, h1]
    · cases hii'
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hu
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hj
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarI] at hgu
    by_cases hlv : treeLevel n gu.val < n
    · exact ⟨⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, by simp,
        by simp [condEvalLit, hI u _ gu hgu, treeIStar, hlv]⟩
    · have hgu1 : 1 ≤ gu.val := p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp)
      have := treeHeapQ_bounds hgu1 (Nat.lt_succ_iff.mp gu.isLt)
      have hlv_eq : treeLevel n gu.val = n := by omega
      by_cases hjeq : j.val + 1 = (leafFalsifiedClause F hunsat gu.val).val + 1
      · have hj_eq : leafFalsifiedClause F hunsat gu.val = j := Fin.ext (by omega)
        have hfalse : (F[j]).eval (fun i : Fin n => !(Nat.testBit (treeHeapQ n gu.val) (n - 1 - i.val))) =
            false := by simpa [hj_eq] using leafFalsifiedClause_spec F hunsat gu.val
        have hlt_f : lt.eval (fun i : Fin n => !(Nat.testBit (treeHeapQ n gu.val) (n - 1 - i.val))) =
            false := Bool.eq_false_iff.mpr fun ht => by
          have hct : (F[j]).eval (fun i : Fin n => !(Nat.testBit (treeHeapQ n gu.val) (n - 1 - i.val))) =
              true := by
            dsimp only [PigeonholeTreeResolution.Clause.eval]
            exact List.any_eq_true.mpr ⟨lt, hlt, ht⟩
          rw [hct] at hfalse; cases hfalse
        have hsign : lt.sign = Nat.testBit (treeHeapQ n gu.val) (n - 1 - lt.var.val) := by
          cases hs' : lt.sign <;>
            cases hb' : Nat.testBit (treeHeapQ n gu.val) (n - 1 - lt.var.val) <;>
            simp_all [PigeonholeTreeResolution.Lit.eval]
        exact ⟨⟨refVarD u lt.var lt.sign, true⟩, by simp, by
          have hd := hD u lt.var lt.sign gu hgu
          dsimp only [condEvalLit]
          rw [hd]
          simp [treeDStar, hlv_eq, lt.var.isLt, hsign]⟩
      · exact ⟨⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, by simp, by
          simp [condEvalLit, hI u _ gu hgu, treeIStar, hlv,
            show j.val ≠ (leafFalsifiedClause F hunsat gu.val).val by omega]⟩
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hcb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarD] at hgu
    by_cases h1 : treeDStar n gu.val i false = true
    · have h2 : treeDStar n gu.val i true = false := by
        simp [treeDStar] at h1 ⊢; exact fun _ => by simp [h1.2]
      exact ⟨⟨refVarD u i true, false⟩, by simp, by simp [condEvalLit, hD u i true gu hgu, h2]⟩
    · exact ⟨⟨refVarD u i false, false⟩, by simp,
        by simp [condEvalLit, hD u i false gu hgu, Bool.eq_false_iff.mpr h1]⟩
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hcb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs0 Nat.zero_lt_one⟩
    obtain ⟨gu, hgu⟩ := hmem_dom List.mem_cons_self
    rw [refMentionIndex_refVarD] at hgu
    have hkb := widthSplitK_bounds hn hw hs1 hs2
    have hK : 2 ≤ 2 ^ (widthSplitK p.w + 1) := by
      have := Nat.one_le_pow (widthSplitK p.w) 2 (by omega)
      rw [Nat.pow_succ]; omega
    have hB0 : refBlockIdx s (widthSplitK p.w) n lastU.succ.val = 0 := by
      dsimp only [refBlockIdx, Fin.val_succ, lastU]
      have hsub : s + 1 - ((s - 1) + 1) = 1 := by omega
      rw [hsub, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (widthSplitK p.w + 1)), Nat.min_zero]
    have hgu_t : gu.val = tMap s n lastU.succ.val :=
      p.bij.h_B0 lastU.succ gu (p.g_sub_h _ _ hgu) (by simp) hB0
    have hgu_fs : gu.val = fullTreeSize n := by dsimp [tMap, lastU] at hgu_t; omega
    have hlv0 : treeLevel n gu.val = 0 := by
      have hsub : fullTreeSize n + 1 - fullTreeSize n = 1 := by omega
      dsimp [treeLevel, treeHeapQ]; rw [hgu_fs, hsub]; rfl
    exact ⟨⟨refVarD lastU i b, false⟩, List.mem_cons_self,
      by simp [condEvalLit, hD lastU i b gu hgu, treeDStar, hlv0]⟩

private theorem condEvalLit_condRestrict {n : Nat} (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    {s : Nat} (p : RefCond n s) (cR : Clause (refVarCount n F.length s))
    (hcR : condClauseUnsat F hunsat p cR) :
    condClauseUnsat F hunsat (condRestrict p (refClauseIndices cR)) cR := by
  intro lt hlt
  have hltf := hcR lt hlt
  dsimp only [condEvalLit] at hltf ⊢
  obtain ⟨bv', hbv', heq⟩ := Option.map_eq_some_iff.mp hltf
  refine Option.map_eq_some_iff.mpr ⟨bv', ?_, heq⟩
  have hmem : refMentionIndex lt.var ∈ refClauseIndices cR :=
    refClauseIndices_mem.mpr ⟨lt, hlt, rfl⟩
  dsimp only [condEvalVar] at hbv' ⊢
  rcases hx' : decodeRRefSym (liftRefVar lt.var) with
    ⟨u, i, b'⟩ | ⟨u, i⟩ | ⟨u, j⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u⟩
  · have hu : u = refMentionIndex lt.var := by
      dsimp [refMentionIndex, rrefMentionIndex]; rw [hx']; rfl
    rw [hx'] at hbv'; dsimp only at hbv' ⊢
    have hg_eq : (condRestrict p (refClauseIndices cR)).g u.succ = p.g u.succ := by
      dsimp only [condRestrict, restrictG]
      split_ifs with h_if; rfl; exact absurd (Or.inr ⟨u, hu ▸ hmem, rfl⟩) h_if
    rw [hg_eq]; exact hbv'
  · have hu : u = refMentionIndex lt.var := by
      dsimp [refMentionIndex, rrefMentionIndex]; rw [hx']; rfl
    rw [hx'] at hbv'; dsimp only at hbv' ⊢
    have hg_eq : (condRestrict p (refClauseIndices cR)).g u.succ = p.g u.succ := by
      dsimp only [condRestrict, restrictG]
      split_ifs with h_if; rfl; exact absurd (Or.inr ⟨u, hu ▸ hmem, rfl⟩) h_if
    rw [hg_eq]; exact hbv'
  · have hu : u = refMentionIndex lt.var := by
      dsimp [refMentionIndex, rrefMentionIndex]; rw [hx']; rfl
    rw [hx'] at hbv'; dsimp only at hbv' ⊢
    have hg_eq : (condRestrict p (refClauseIndices cR)).g u.succ = p.g u.succ := by
      dsimp only [condRestrict, restrictG]
      split_ifs with h_if; rfl; exact absurd (Or.inr ⟨u, hu ▸ hmem, rfl⟩) h_if
    rw [hg_eq]; exact hbv'
  · have hu : u = refMentionIndex lt.var := by
      dsimp [refMentionIndex, rrefMentionIndex]; rw [hx']; rfl
    rw [hx'] at hbv'; dsimp only at hbv' ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hbv'
    have hg_eq : (condRestrict p (refClauseIndices cR)).g u.succ = some gu := by
      have hcond_u : u.succ.val = 0 ∨ ∃ u_1 ∈ refClauseIndices cR, u_1.succ = u.succ :=
        Or.inr ⟨u, hu ▸ hmem, rfl⟩
      dsimp only [condRestrict, restrictG]
      rw [my_ite_pos hcond_u]; exact hgu
    rw [hg_eq]; simp only [Option.map_some, Option.some.injEq]
    have hlt_fs : treeLStar n gu.val ≤ fullTreeSize n :=
      treeLStar_le (p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp))
        (Nat.lt_succ_iff.mp gu.isLt)
    let yL : Fin (fullTreeSize n + 1) := ⟨treeLStar n gu.val, Nat.lt_succ_of_le hlt_fs⟩
    obtain ⟨v0, hv0⟩ := (p.img_exact yL).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inl rfl⟩)
    have hv0_eq : (condRestrict p (refClauseIndices cR)).bij.h v0 = some yL := by
      have hpred : restrictHPred p (refClauseIndices cR) v0 :=
        ⟨yL, hv0, Or.inr ⟨u.succ, gu, by simp, hg_eq, Or.inl rfl⟩⟩
      simp only [condRestrict, hpred, ↓reduceIte, hv0]
    rcases hv' : p.bij.h v with _ | y
    · rw [hv'] at hval
      rcases hv'' : (condRestrict p (refClauseIndices cR)).bij.h v with _ | y''
      · exact hval
      · exfalso
        have h_eq : (condRestrict p (refClauseIndices cR)).bij.h v = p.bij.h v := by
          by_cases hp : restrictHPred p (refClauseIndices cR) v
          · simp only [condRestrict, hp, ↓reduceIte]
          · simp only [condRestrict, hp, ↓reduceIte] at hv''; cases hv''
        rw [h_eq, hv'] at hv''; cases hv''
    · by_cases hy : y = yL
      · have hveq : v = v0 := p.bij.h_inj v v0 y hv' (hy ▸ hv0)
        rw [hveq, hv0_eq]; simpa [hv', hy] using hval
      · rcases hv'' : (condRestrict p (refClauseIndices cR)).bij.h v with _ | y''
        · have hdec : decide (y.val = treeLStar n gu.val) = false :=
            decide_eq_false (fun h => hy (Fin.ext h))
          rw [hv', Option.elim_some, hdec] at hval
          simpa using hval
        · have hy_eq : p.bij.h v = some y'' := by
            by_cases hp : restrictHPred p (refClauseIndices cR) v
            · simpa only [condRestrict, hp, ↓reduceIte] using hv''
            · simp only [condRestrict, hp, ↓reduceIte] at hv''; cases hv''
          rw [hv'] at hy_eq; cases hy_eq
          simpa [hv'] using hval
  · have hu : u = refMentionIndex lt.var := by
      dsimp [refMentionIndex, rrefMentionIndex]; rw [hx']; rfl
    rw [hx'] at hbv'; dsimp only at hbv' ⊢
    obtain ⟨gu, hgu, hval⟩ := Option.map_eq_some_iff.mp hbv'
    have hg_eq : (condRestrict p (refClauseIndices cR)).g u.succ = some gu := by
      have hcond_u : u.succ.val = 0 ∨ ∃ u_1 ∈ refClauseIndices cR, u_1.succ = u.succ :=
        Or.inr ⟨u, hu ▸ hmem, rfl⟩
      dsimp only [condRestrict, restrictG]
      rw [my_ite_pos hcond_u]; exact hgu
    rw [hg_eq]; simp only [Option.map_some, Option.some.injEq]
    have hlt_fs : treeRStar n gu.val ≤ fullTreeSize n :=
      treeRStar_le (p.bij.h_pos u.succ gu (p.g_sub_h _ _ hgu) (by simp))
        (Nat.lt_succ_iff.mp gu.isLt)
    let yR : Fin (fullTreeSize n + 1) := ⟨treeRStar n gu.val, Nat.lt_succ_of_le hlt_fs⟩
    obtain ⟨v0, hv0⟩ := (p.img_exact yR).mpr (Or.inr ⟨u.succ, gu, by simp, hgu, Or.inr rfl⟩)
    have hv0_eq : (condRestrict p (refClauseIndices cR)).bij.h v0 = some yR := by
      have hpred : restrictHPred p (refClauseIndices cR) v0 :=
        ⟨yR, hv0, Or.inr ⟨u.succ, gu, by simp, hg_eq, Or.inr rfl⟩⟩
      simp only [condRestrict, hpred, ↓reduceIte, hv0]
    rcases hv' : p.bij.h v with _ | y
    · rw [hv'] at hval
      rcases hv'' : (condRestrict p (refClauseIndices cR)).bij.h v with _ | y''
      · exact hval
      · exfalso
        have h_eq : (condRestrict p (refClauseIndices cR)).bij.h v = p.bij.h v := by
          by_cases hp : restrictHPred p (refClauseIndices cR) v
          · simp only [condRestrict, hp, ↓reduceIte]
          · simp only [condRestrict, hp, ↓reduceIte] at hv''; cases hv''
        rw [h_eq, hv'] at hv''; cases hv''
    · by_cases hy : y = yR
      · have hveq : v = v0 := p.bij.h_inj v v0 y hv' (hy ▸ hv0)
        rw [hveq, hv0_eq]; simpa [hv', hy] using hval
      · rcases hv'' : (condRestrict p (refClauseIndices cR)).bij.h v with _ | y''
        · have hdec : decide (y.val = treeRStar n gu.val) = false :=
            decide_eq_false (fun h => hy (Fin.ext h))
          rw [hv', Option.elim_some, hdec] at hval
          simpa using hval
        · have hy_eq : p.bij.h v = some y'' := by
            by_cases hp : restrictHPred p (refClauseIndices cR) v
            · simpa only [condRestrict, hp, ↓reduceIte] using hv''
            · simp only [condRestrict, hp, ↓reduceIte] at hv''; cases hv''
          rw [hv'] at hy_eq; cases hy_eq
          simpa [hv'] using hval
  · exact absurd hx' (decode_liftRefVar_ne_p lt.var u)

private theorem dagStepsValid_getElem {N : Nat} {cnf : CNF N} :
    ∀ (prev : List (Clause N)) (steps : List (DAGResStep N)),
      dagStepsValid cnf prev steps = true →
      ∀ idx (hidx : idx < steps.length),
        (steps[idx]'hidx).isValid cnf (prev ++ (steps.take idx).map DAGResStep.clause) = true
  | _, [], _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | prev, st :: _, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | prev, st :: rest, hv, idx + 1, hidx => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dagStepsValid_getElem (prev ++ [st.clause]) rest hv.2 idx (Nat.lt_of_succ_lt_succ hidx)
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

/-- **Atserias–Müller (2020) Lemma 4 (`ref_unsat_index_width_lower_bound`):**
For every `n, w ≥ 1`, `6 * n * w ≤ s ≤ 2 ^ n`, and unsatisfiable `F : CNF n`, every general
DAG Resolution refutation `π : DAGResProof (refCNF F s)` contains a clause of index-width
at least `w`. -/
theorem ref_unsat_index_width_lower_bound {n w s : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n) (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (π : DAGResProof (refCNF F s)) :
    ∃ st ∈ π.steps, w ≤ refClauseIndexWidth st.clause := by
  by_contra hlt_all
  simp only [not_exists, not_and, not_le] at hlt_all
  have hNoFalsify : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      ∀ idx (hidx : idx < k),
        ¬ ∃ p : RefCond n s, p.w = w ∧ (partDom p.g).card ≤ w ∧
          condClauseUnsat F hunsat p (π.steps[idx]'(Nat.lt_of_lt_of_le hidx hk)).clause := by
    intro k
    induction k with
    | zero => intro _ idx hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk idx hidx
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hprev | rfl
        · exact ih (Nat.le_of_lt hk) idx hprev
        · rintro ⟨p, hpw, hcard, hunsatC⟩
          have hStepV := dagStepsValid_getElem (cnf := refCNF F s) [] π.steps π.valid idx
            (Nat.lt_of_lt_of_le hidx hk)
          simp only [List.nil_append] at hStepV
          rcases hst : π.steps[idx]'(Nat.lt_of_lt_of_le hidx hk) with
            c | ⟨prev, c⟩ | ⟨x, iL, iR, c⟩
          · simp only [hst, DAGResStep.isValid, decide_eq_true_eq] at hStepV
            simp only [hst, DAGResStep.clause] at hunsatC
            have hdom : ∀ u ∈ refClauseIndices c, (p.g u.succ).isSome = true := by
              intro u hu
              obtain ⟨lt, hlt, rfl⟩ := refClauseIndices_mem.mp hu
              have hltf := hunsatC lt hlt
              dsimp only [condEvalLit] at hltf
              obtain ⟨bv, hbv, _⟩ := Option.map_eq_some_iff.mp hltf
              exact (condEvalVar_isSome_iff F hunsat p lt.var).mp (by rw [hbv]; rfl)
            obtain ⟨lt, hlt, hsatLt⟩ := cond_claim8 hn hw hs1 hs2 F hunsat p hpw hStepV hdom
            have hltf := hunsatC lt hlt
            rw [hsatLt] at hltf; cases hltf
          · simp only [hst, DAGResStep.isValid, List.getElem?_map] at hStepV
            rw [List.getElem?_take] at hStepV
            split_ifs at hStepV with hp_lt
            · have hp_lt' : prev < π.steps.length := Nat.lt_trans hp_lt (Nat.lt_of_lt_of_le hidx hk)
              simp only [List.getElem?_eq_getElem hp_lt', Option.map_some, List.all_eq_true,
                decide_eq_true_eq] at hStepV
              simp only [hst, DAGResStep.clause] at hunsatC
              have hup : condClauseUnsat F hunsat p (π.steps[prev]'hp_lt').clause := fun lt hlt =>
                hunsatC lt (hStepV lt hlt)
              exact ih (Nat.le_of_lt hk) prev hp_lt ⟨p, hpw, hcard, hup⟩
            · simp at hStepV
          · simp only [hst, DAGResStep.isValid, List.getElem?_map, List.getElem?_take] at hStepV
            split_ifs at hStepV with hL_idx hR_idx
            · have hL_lt' : iL < π.steps.length := Nat.lt_trans hL_idx (Nat.lt_of_lt_of_le hidx hk)
              have hR_lt' : iR < π.steps.length := Nat.lt_trans hR_idx (Nat.lt_of_lt_of_le hidx hk)
              simp only [List.getElem?_eq_getElem hL_lt', List.getElem?_eq_getElem hR_lt',
                Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hStepV
              rcases hStepV with ⟨⟨⟨_, _⟩, hsL⟩, hsR⟩
              obtain ⟨p', hpw', hp'g, hp'h, _, hpx⟩ :=
                cond_claim7 hn hw hs1 hs2 p hpw hcard (refMentionIndex x)
              have hxv : (condEvalVar F hunsat p' x).isSome = true :=
                (condEvalVar_isSome_iff F hunsat p' x).mpr hpx
              obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hxv
              simp only [hst, DAGResStep.clause] at hunsatC
              have hunsatC' : condClauseUnsat F hunsat p' c := fun lt hlt =>
                condEvalLit_mono F hunsat hp'g hp'h (hunsatC lt hlt)
              cases bv
              · have hcL : condClauseUnsat F hunsat p' (π.steps[iL]'hL_lt').clause := by
                  intro lt hlt
                  rcases hsL lt hlt with rfl | hinc
                  · simp [condEvalLit, hbv]
                  · exact hunsatC' lt hinc
                let cL := (π.steps[iL]'hL_lt').clause
                let p'' := condRestrict p' (refClauseIndices cL)
                have hw'' : p''.w = w := hpw'
                have hcard'' : (partDom p''.g).card ≤ w := by
                  have h1 : (partDom p''.g).card ≤ (refClauseIndices cL).length + 1 :=
                    condRestrict_card_le p' (refClauseIndices cL)
                  have h2 : (refClauseIndices cL).length < w :=
                    hlt_all (π.steps[iL]'hL_lt') (List.getElem_mem hL_lt')
                  omega
                have hcL'' : condClauseUnsat F hunsat p'' cL :=
                  condEvalLit_condRestrict F hunsat p' cL hcL
                exact ih (Nat.le_of_lt hk) iL hL_idx ⟨p'', hw'', hcard'', hcL''⟩
              · have hcR : condClauseUnsat F hunsat p' (π.steps[iR]'hR_lt').clause := by
                  intro lt hlt
                  rcases hsR lt hlt with rfl | hinc
                  · simp [condEvalLit, hbv]
                  · exact hunsatC' lt hinc
                let cR := (π.steps[iR]'hR_lt').clause
                let p'' := condRestrict p' (refClauseIndices cR)
                have hw'' : p''.w = w := hpw'
                have hcard'' : (partDom p''.g).card ≤ w := by
                  have h1 : (partDom p''.g).card ≤ (refClauseIndices cR).length + 1 :=
                    condRestrict_card_le p' (refClauseIndices cR)
                  have h2 : (refClauseIndices cR).length < w :=
                    hlt_all (π.steps[iR]'hR_lt') (List.getElem_mem hR_lt')
                  omega
                have hcR'' : condClauseUnsat F hunsat p'' cR :=
                  condEvalLit_condRestrict F hunsat p' cR hcR
                exact ih (Nat.le_of_lt hk) iR hR_idx ⟨p'', hw'', hcard'', hcR''⟩
            · simp at hStepV
            · simp at hStepV
            · simp at hStepV
  let p0 : RefCond n s :=
    { g := fun x => if x = 0 then some 0 else none
      w := w
      g_zero := rfl
      bij :=
        { h := fun x => if x = 0 then some 0 else none
          h_inj := fun x1 x2 y h1 h2 => by
            by_cases c1 : x1 = 0 <;> by_cases c2 : x2 = 0 <;> simp_all
          h_zero := rfl
          h_B0 := fun x y hx hx0 => by
            by_cases cx : x = 0
            · exact absurd (congrArg Fin.val cx) hx0
            · simp [cx] at hx
          h_Bi := fun x y hx hx0 => by
            by_cases cx : x = 0
            · exact absurd (congrArg Fin.val cx) hx0
            · simp [cx] at hx
          h_pos := fun x y hx hx0 => by
            by_cases cx : x = 0
            · exact absurd (congrArg Fin.val cx) hx0
            · simp [cx] at hx }
      g_sub_h := fun x y h => h
      img_exact := fun y => by
        constructor
        · rintro ⟨x, hx⟩
          by_cases cx : x = 0
          · simp [cx] at hx; subst hx; exact Or.inl ⟨0, rfl⟩
          · simp [cx] at hx
        · rintro (⟨x, hx⟩ | ⟨x, gx, hx0, hxg, _⟩)
          · by_cases cx : x = 0
            · simp [cx] at hx; subst hx; exact ⟨0, rfl⟩
            · simp [cx] at hx
          · by_cases cx : x = 0
            · exact absurd (congrArg Fin.val cx) hx0
            · simp [cx] at hxg }
  have hp0_card : (partDom p0.g).card ≤ w := by
    have hsub : partDom p0.g ⊆ ({0} : Finset (Fin (s + 1))) := by
      intro x hx; simp only [partDom, Finset.mem_filter, Finset.mem_univ, true_and, p0] at hx
      by_cases cx : x = 0
      · exact Finset.mem_singleton.mpr cx
      · simp [cx] at hx
    exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  refine hNoFalsify π.steps.length le_rfl (π.steps.length - 1) (Nat.sub_lt hlen_pos Nat.zero_lt_one)
    ⟨p0, rfl, hp0_card, ?_⟩
  have hlast : (π.steps[π.steps.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one)).clause = [] := by
    simpa [List.getLast_eq_getElem] using π.last_nil
  rw [hlast]; intro lt hlt; cases hlt

end PNP.RRefWidthLowerBound
