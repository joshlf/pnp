/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlonVuAndPodolskiiPTFWeightLB

/-!
# Podolskii '13 Improved `PTF_d` Weight Lower Bound (`2^{Ω(2^{2n/5})}`) and Degree Padding

Continuation of `PNP.AlonVuAndPodolskiiPTFWeightLB`, reusing its `PTF_d` engine (`PolyExpr`,
`substPoly`, parity symmetrization `filterGroupsOdd`) and its unified alternating induction
(`altChainInduction`, `buildAltTuples`, `gtGroups_slice_eval`):

1. **Podolskii '13 `g_1 / g_0` (`2^{Ω(2^{2n/5})}`) (`Section 5`):** `{-1, +1}` uniform linear forms
   `L_0..L_{k-1}`, exact coordinate telescoping, and
   `2 ^ ((k_d - 2) ∏ (k_i - 1)) ≤ (2 * M)^d * W` (`k_i = 5, k_d = 3`), giving
   `podolskii13_improved_weight_lb` and `podolskii13_exp_2n5_cor`.
2. **`d ≤ (1 - ε) n` Degree Padding (`Section 5`):** XOR-padding with `c` fresh `{-1, +1}` bits raises
   the degree by `c` and the weight by at most `2^c` (`podolskii13_degree_padding`,
   `podolskii13_high_deg_cor`).
3. **Concrete Finite Witnesses (`Section 6`):** decidable checks for `ordGT`, the `k = 5` block orders,
   and `k = 5` linear-form telescoping.

## Attribution & References
- Vladimir V. Podolskii, *LMCS* 9(2:13):1–17, 2013, `doi:10.2168/LMCS-9(2:13)2013` (`arXiv:1204.2652`).
- Vladimir V. Podolskii, *Problems Inform. Transmission* 45(1):46–53, 2009, `doi:10.1134/S0032946009010062`.
-/

namespace PNP.Podolskii13ImprovedPTFWeightLB

open scoped BigOperators Matrix
open PNP.AlonVuAndPodolskiiPTFWeightLB
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.GHRWeightBoundMurogaCore (BoolVec bitInt bitReal bitInt_cast_real RealLTF ltfMaxWeight
  ltf_weight_natAbs_le_maxWeight ltfGate_weightedSum_eq_sum int_matrix_det_sq_le_of_abs_le_one
  pairVec)
open PNP.AntiHadamardMatrixAndHastad94WeightLB (intMatCast_mul intMatCast_one
  hastadP hastadQ hastadMat hastadMatInv hastadMat_entry_abs_le_one
  hastadMat_det_natAbs hastadMat_mul_inv hastadMatInv_mul hastadWeightExp
  hastadMat_inv_entry_ge)

/-! ## Section 5: Podolskii '13 `g_1 / g_0` (`2^{Ω(2^{2n/5})}`) & `d ≤ (1 - ε) n` Degree Padding -/

/-- Domain predicate `IsPmOneVec x` asserting every coordinate of `x : Fin n → ℤ` lies in `{-1, +1}`. -/
def IsPmOneVec {n : Nat} (x : Fin n → ℤ) : Prop := ∀ i, x i = -1 ∨ x i = 1

/-- XOR-padded `{-1, +1}` Boolean function `padXorFn f c` flipping `f` when an odd number of the
`c` padding coordinates equal `-1` (Podolskii '13 §5 degree-padding reduction). -/
def padXorFn {n : Nat} (f : (Fin n → ℤ) → Bool) (c : Nat) (z : Fin (n + c) → ℤ) : Bool :=
  xor (f fun i => z ⟨i.val, by omega⟩) (decide (((List.finRange c).map fun j => z ⟨n + j.val, by omega⟩).prod < 0))
private def restrictPad {n c : Nat} (q : PolyExpr (n + c)) : PolyExpr n :=
  q.map fun t => (t.1, t.2.filterMap fun v => if hv : v.val < n then some (⟨v.val, hv⟩ : Fin n) else none)
private theorem restrictPad_weight {n c : Nat} : ∀ (q : PolyExpr (n + c)), (restrictPad q).weight = q.weight
  | [] => rfl
  | _ :: q => by simp only [restrictPad, List.map_cons, PolyExpr.weight_cons]; rw [← restrictPad, restrictPad_weight q]
private theorem restrictPad_eval {n c : Nat} (x : Fin n → ℤ) :
    ∀ (q : PolyExpr (n + c)), PolyExpr.eval (restrictPad q) x =
      PolyExpr.eval q (fun v => if hv : v.val < n then x ⟨v.val, hv⟩ else 1)
  | [] => rfl
  | t :: q => by
    have hvs : ∀ vs : List (Fin (n + c)),
        ((vs.filterMap fun v => if hv : v.val < n then some (⟨v.val, hv⟩ : Fin n) else none).map x).prod =
        (vs.map fun v => if hv : v.val < n then x ⟨v.val, hv⟩ else 1).prod := fun vs => by
      induction vs with
      | nil => rfl
      | cons v vs ih => by_cases hv : v.val < n <;> simp [hv, ih]
    simp only [restrictPad, List.map_cons, PolyExpr.eval_cons, hvs]; rw [← restrictPad, restrictPad_eval x q]
private theorem prod_map_neg_at {α : Type*} [DecidableEq α] (g : α → ℤ) (a : α) :
    ∀ (l : List α), l.Nodup → a ∈ l → (l.map fun x => if x = a then - g x else g x).prod = - (l.map g).prod
  | [], _, ha => by simp at ha
  | x :: xs, hnd, ha => by
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons]
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte]
      rw [List.map_congr_left (g := g) fun y hy => by simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]]; ring
    · simp only [hxa, ↓reduceIte]
      rw [prod_map_neg_at g a xs hnd.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))]; ring

/-- **Podolskii '13 Degree-Padding Reduction (`podolskii13_degree_padding`):**
every `(d + c)`-PTF for `padXorFn f c` on `{-1, +1}^{n + c}` restricts via odd-parity
symmetrization over the `c` padding bits to a `d`-PTF for `f` on `{-1, +1}^n` with weight
`≤ 2^c * p.weight` (extending doubly-exponential weight lower bounds to `d ≤ (1 - ε) n`). -/
theorem podolskii13_degree_padding {n d c : Nat} (f : (Fin n → ℤ) → Bool)
    {p : PolyExpr (n + c)} (hp : IsPTF (d + c) IsPmOneVec (padXorFn f c) p) :
    ∃ q : PolyExpr n, IsPTF d IsPmOneVec f q ∧ q.weight ≤ 2 ^ c * p.weight := by
  let gs : List (Finset (Fin (n + c))) := (List.finRange c).map fun j => {⟨n + j.val, by omega⟩}
  have hI : ∀ S ∈ gs, ∀ z, IsPmOneVec z → IsPmOneVec (flipSign S z) := fun S _ z hz v => by
    dsimp only [flipSign]; split_ifs <;> rcases hz v with h | h <;> simp [h]
  have hflip : ∀ S ∈ gs, ∀ z, IsPmOneVec z → padXorFn f c (flipSign S z) = !(padXorFn f c z) := fun S hS z hz => by
    obtain ⟨j0, _, rfl⟩ := List.mem_map.mp hS; unfold padXorFn
    have hpref : (fun i : Fin n => flipSign {⟨n + j0.val, by omega⟩} z ⟨i.val, by omega⟩) =
        fun i => z ⟨i.val, by omega⟩ := funext fun i => by simp [flipSign, Fin.ext_iff]; omega
    have hprodEq : ((List.finRange c).map fun j => flipSign {⟨n + j0.val, by omega⟩} z ⟨n + j.val, by omega⟩).prod =
        - ((List.finRange c).map fun j => z ⟨n + j.val, by omega⟩).prod := by
      have hfn : (fun j : Fin c => flipSign {⟨n + j0.val, by omega⟩} z ⟨n + j.val, by omega⟩) =
          fun j => if j = j0 then - z ⟨n + j.val, by omega⟩ else z ⟨n + j.val, by omega⟩ :=
        funext fun j => by simp [flipSign, Fin.ext_iff]
      rw [hfn]; exact prod_map_neg_at (fun j => z ⟨n + j.val, by omega⟩) j0 (List.finRange c)
        (List.nodup_finRange c) (List.mem_finRange j0)
    have hpm : ∀ l : List (Fin c), (l.map fun j => z ⟨n + j.val, by omega⟩).prod = 1 ∨
        (l.map fun j => z ⟨n + j.val, by omega⟩).prod = -1 := fun l => by
      induction l with
      | nil => left; rfl
      | cons a as ih => rcases hz ⟨n + a.val, by omega⟩ with ha | ha <;> rcases ih with h | h <;> simp [ha, h]
    rw [hpref, hprodEq]; rcases hpm (List.finRange c) with hp1 | hp1 <;> rw [hp1] <;> cases f _ <;> decide
  cases c with
  | zero =>
    refine ⟨restrictPad p, ⟨fun t ht => ?_, fun x hx => ?_⟩, by rw [restrictPad_weight]; simp⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact le_trans (List.length_filterMap_le _ _) (by simpa using hp.1 u hu)
    · rw [restrictPad_eval]
      let z : Fin (n + 0) → ℤ := fun v => if hv : v.val < n then x ⟨v.val, hv⟩ else 1
      have hzPm : IsPmOneVec z := fun v => by dsimp only [z]; simp; exact hx ⟨v.val, v.isLt⟩
      have hfEq : padXorFn f 0 z = f x := by
        unfold padXorFn; simp only [List.finRange_zero, List.map_nil, List.prod_nil]
        have : (fun i : Fin n => z ⟨i.val, by omega⟩) = x := funext fun i => by simp [z]
        rw [this]; simp
      have h2 := hp.2 z hzPm; rw [hfEq] at h2
      have hzEq : (fun v : Fin (n + 0) => if hv : v.val < n then x ⟨v.val, hv⟩ else 1) = z := rfl
      rwa [hzEq]
  | succ c' =>
    have hgsCons : gs = ({⟨n + 0, by omega⟩} : Finset (Fin (n + (c' + 1)))) ::
        ((List.finRange c').map fun j => {⟨n + (j.val + 1), by omega⟩}) := by
      simp [gs, List.finRange_succ, List.map_map, Function.comp_def]
    have hsp := filterGroupsOdd_strict_spec _ _ IsPmOneVec (padXorFn f (c' + 1)) p
      (hgsCons ▸ hI) (hgsCons ▸ hflip) hp.1 hp.2
    rw [← hgsCons] at hsp; let q0 := filterGroupsOdd gs p
    refine ⟨restrictPad q0, ⟨?_, ?_⟩, by rw [restrictPad_weight]; exact le_trans hsp.2.1 (Nat.le_mul_of_pos_left _
        (by positivity))⟩
    · intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have huDeg : u.2.length ≤ d + (c' + 1) := hsp.1 u hu
      have hbad : c' + 1 ≤ (u.2.filter fun v => decide (¬ v.val < n)).length := by
        let s : Finset (Fin (n + (c' + 1))) := Finset.univ.image fun j : Fin (c' + 1) => ⟨n + j.val, by omega⟩
        have hcard : s.card = c' + 1 := by
          rw [Finset.card_image_of_injective _ fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)]; simp
        have hsub : s ⊆ (u.2.filter fun v => decide (¬ v.val < n)).toFinset := fun v hv => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          let vj : Fin (n + (c' + 1)) := ⟨n + j.val, by omega⟩
          have hcnt := hsp.2.2.1 u hu {vj} (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          have hpos : 0 < u.2.countP (fun w => decide (w ∈ ({vj} : Finset _))) := by omega
          obtain ⟨w, hwMem, hwEq⟩ := List.countP_pos_iff.mp hpos
          simp only [Finset.mem_singleton, decide_eq_true_eq] at hwEq; subst hwEq
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwMem, by simp⟩)
        have hle := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
        omega
      have hsplit : ∀ vs : List (Fin (n + (c' + 1))),
          (vs.filterMap fun v => if hv : v.val < n then some (⟨v.val, hv⟩ : Fin n) else none).length +
          (vs.filter fun v => decide (¬ v.val < n)).length = vs.length := fun vs => by
        induction vs with
        | nil => rfl
        | cons v vs ih =>
          by_cases hv : v.val < n
          · simp only [List.filterMap_cons, hv, ↓reduceDIte, List.length_cons, List.filter_cons,
              not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [List.filterMap_cons, hv, ↓reduceDIte, List.filter_cons, not_false_eq_true,
              decide_true, ↓reduceIte, List.length_cons]; omega
      dsimp only; have := hsplit u.2; omega
    · intro x hx
      let z : Fin (n + (c' + 1)) → ℤ := fun v => if hv : v.val < n then x ⟨v.val, hv⟩ else 1
      have hzPm : IsPmOneVec z := fun v => by
        dsimp only [z]; split_ifs with hv
        · exact hx ⟨v.val, hv⟩
        · right; rfl
      have hpad1 : padXorFn f (c' + 1) z = f x := by
        unfold padXorFn
        have hp1 : ((List.finRange (c' + 1)).map fun j => z ⟨n + j.val, by omega⟩).prod = 1 := by
          have : ((List.finRange (c' + 1)).map fun j => z ⟨n + j.val, by omega⟩) =
              List.replicate (c' + 1) 1 := by
            apply List.ext_getElem (by simp); intro i hi _; simp [z]
          rw [this, List.prod_replicate, one_pow]
        have hf1 : (fun i : Fin n => z ⟨i.val, by omega⟩) = x := funext fun i => by simp [z, i.isLt]
        rw [hp1, hf1]; simp
      have hst := hsp.2.2.2 z hzPm; rw [restrictPad_eval]
      change (0 ≤ PolyExpr.eval q0 z ↔ f x = true)
      dsimp only [q0] at *; rw [hpad1] at hst
      exact ⟨fun h0 => by by_contra hf; exact not_lt_of_ge h0 (hst.2.mpr (Bool.eq_false_iff.mpr hf)),
        fun ht => le_of_lt (hst.1.mpr ht)⟩

private def ord13 (b : Bool) (k : Nat) : List Nat :=
  0 :: if b then List.range' 1 (k - 1) else (List.range' 1 (k - 1)).reverse
private def chain13 (b : Bool) (k : Nat) : List Nat :=
  if b then List.range' 1 (k - 1) else (List.range' 1 (k - 1)).reverse
private theorem ord13_nodup (b : Bool) (k : Nat) : (ord13 b k).Nodup := by
  cases b <;> simp [ord13, List.nodup_reverse, List.nodup_range', List.mem_range'] <;> omega
private theorem mem_ord13_iff (b : Bool) (k : Nat) (hk : 1 ≤ k) (a : Nat) : a ∈ ord13 b k ↔ a < k := by
  cases b <;> simp [ord13] <;> omega
private theorem ord13_chain_spec (b : Bool) (k : Nat) (hk : 3 ≤ k ∧ k % 2 = 1) :
    ∃ x0 xs, chain13 b k = x0 :: xs ∧ x0 = (if b then 1 else k - 1) ∧
      (x0 :: xs).getLast (by simp) = (if b then k - 1 else 1) ∧ (x0 :: xs).length = k - 1 ∧
      (x0 :: xs).length % 2 = 0 ∧ findParity x0 true (ord13 b k) = false ∧
      (∀ i (hi : i + 1 < (x0 :: xs).length), findParity ((x0 :: xs).get ⟨i + 1, hi⟩) true (ord13 b k) =
        !(findParity ((x0 :: xs).get ⟨i, by omega⟩) true (ord13 b k))) ∧ (∀ x ∈ x0 :: xs, 1 ≤ x ∧ x < k) := by
  have hlen : (chain13 b k).length = k - 1 := by cases b <;> simp [chain13]
  have hne : chain13 b k ≠ [] := fun h => by have := congrArg List.length h; rw [hlen] at this; simp at this; omega
  obtain ⟨x0, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have hlen' : (x0 :: xs).length = k - 1 := hx ▸ hlen
  have h0? : (chain13 b k).head? = some x0 := by rw [hx]; rfl
  have hL? : (chain13 b k).getLast? = some ((x0 :: xs).getLast (by simp)) := by
    rw [← List.getLast?_eq_some_getLast (by simp), ← hx]
  obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
  have hx0 : x0 = if b then 1 else k - 1 := by
    cases b
    · have hrev : (chain13 false k).head? = some (k - 1) := by
        simp only [chain13, Bool.false_eq_true, ↓reduceIte, hm, List.range'_concat, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.head?_cons]; congr 1; omega
      exact Option.some.inj (h0?.symm.trans hrev)
    · exact Option.some.inj (h0?.symm.trans (by simp [chain13, hm, List.range'_succ]))
  have hxLast : (x0 :: xs).getLast (by simp) = if b then k - 1 else 1 := by
    cases b
    · exact Option.some.inj (hL?.symm.trans (by simp [chain13, hm, List.range'_succ]))
    · have hf : (chain13 true k).getLast? = some (k - 1) := by
        simp only [chain13, ↓reduceIte, hm, List.range'_concat, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]; congr 1; omega
      exact Option.some.inj (hL?.symm.trans hf)
  have hordEq : ord13 b k = 0 :: x0 :: xs := by
    change 0 :: chain13 b k = 0 :: x0 :: xs; rw [hx]
  have hnd : (ord13 b k).Nodup := ord13_nodup b k
  refine ⟨x0, xs, hx, hx0, hxLast, hlen', by omega, ?_, ?_, ?_⟩
  · have h1 := findParity_getElem_nodup (ord13 b k) true 1 (by rw [hordEq]; simp) hnd
    simpa [hordEq] using h1
  · intro i hi
    have hi1 : i + 1 < (ord13 b k).length := by rw [hordEq, List.length_cons]; omega
    have hi2 : i + 2 < (ord13 b k).length := by rw [hordEq, List.length_cons]; omega
    have h1 := findParity_getElem_nodup (ord13 b k) true (i + 1) hi1 hnd
    have h2 := findParity_getElem_nodup (ord13 b k) true (i + 2) hi2 hnd
    simp only [hordEq, List.getElem_cons_succ, List.get_eq_getElem] at h1 h2 ⊢
    rw [h1, h2]; split_ifs <;> first | rfl | omega
  · intro x hxm; rw [← hx] at hxm; cases b <;> simp [chain13] at hxm <;> omega

private def locateBlock : List Nat → Nat → Nat → Nat × Nat
  | [], i, c => (i, c)
  | k :: ks, i, c => if c < k then (i, c) else locateBlock ks (i + 1) (c - k)
private theorem locateBlock_spec : ∀ (ks : List Nat) (i c : Nat), c < ks.sum →
    let p := locateBlock ks i c; i ≤ p.1 ∧ p.1 - i < ks.length ∧
      (∀ h : p.1 - i < ks.length, p.2 < ks[p.1 - i]'h) ∧ blockOffset ks (p.1 - i) + p.2 = c
  | [], _, c, hc => by simp at hc
  | k :: ks, i, c, hc => by
    unfold locateBlock; split_ifs with hck
    · exact ⟨le_refl i, by simp, fun _ => by simpa using hck, by simp [blockOffset]⟩
    · have ih := locateBlock_spec ks (i + 1) (c - k) (by simp at hc; omega)
      have hge : i + 1 ≤ (locateBlock ks (i + 1) (c - k)).1 := ih.1
      have hsub : (locateBlock ks (i + 1) (c - k)).1 - i = ((locateBlock ks (i + 1) (c - k)).1 - (i + 1)) + 1 :=
          by omega
      refine ⟨by omega, by simp; omega, fun _ => ?_, ?_⟩
      · simpa [hsub] using ih.2.2.1 ih.2.1
      · rw [hsub]; simp only [blockOffset, List.take_succ_cons, List.sum_cons]; have := ih.2.2.2; dsimp only
          [blockOffset] at this; omega
private theorem locateBlock_eq : ∀ (ks : List Nat) (i j m : Nat) (hj : j < ks.length), m < ks[j]'hj →
    locateBlock ks i (blockOffset ks j + m) = (i + j, m)
  | [], _, _, _, hj, _ => by simp at hj
  | k :: ks, i, 0, m, _, hm => by
    have hm' : m < k := by simpa using hm
    simp [locateBlock, blockOffset, hm']
  | k :: ks, i, j + 1, m, hj, hm => by
    have hj' : j < ks.length := by simpa using hj
    have hbo : blockOffset (k :: ks) (j + 1) = k + blockOffset ks j := by
      simp [blockOffset, List.take_succ_cons, List.sum_cons]
    rw [hbo]; unfold locateBlock
    simp only [show ¬ (k + blockOffset ks j + m < k) by omega, ↓reduceIte,
      show k + blockOffset ks j + m - k = blockOffset ks j + m by omega]
    rw [locateBlock_eq ks (i + 1) j m hj' (by simpa using hm)]; ext <;> omega

private def lin13Expr (ks : List Nat) (kd : Nat) (i : Fin (ks ++ [kd]).length) (b : Bool) (j : Nat)
    (hj : j < (ks ++ [kd]).get i) : PolyExpr (ks.sum + 2 * kd) :=
  if hi : i.val < ks.length then
    let off := blockOffset ks i.val; let k := ks[i.val]'hi
    have hlt : off + k ≤ ks.sum := by
      have := blockOffset_mono ks (by omega : i.val + 1 ≤ ks.length)
      rw [blockOffset_succ_eq ks i.val hi] at this; simpa [blockOffset, off, k] using this
    have hjk : j < k := by simpa [List.get_eq_getElem, List.getElem_append_left hi] using hj
    if j = 0 then
      let s : ℤ := if b then 1 else -1
      PolyExpr.ofLin [(s, ⟨off, by omega⟩), (s, ⟨off + (k - 1), by omega⟩)]
    else PolyExpr.ofLin [(1, ⟨off + (j - 1), by omega⟩), (-1, ⟨off + j, by omega⟩)]
  else
    have hj' : j < kd := by
      have heq : i.val = ks.length := by have := i.isLt; simp at this; omega
      simpa [List.get_eq_getElem, heq] using hj
    PolyExpr.ofLin [(1, ⟨ks.sum + j, by omega⟩), (-1, ⟨ks.sum + kd + j, by omega⟩)]
private theorem lin13Expr_deg (ks : List Nat) (kd : Nat) (i : Fin (ks ++ [kd]).length) (b : Bool) (j : Nat)
    (hj : j < (ks ++ [kd]).get i) : PolyExpr.HasDegBound (lin13Expr ks kd i b j hj) 1 := by
  unfold lin13Expr; by_cases hi : i.val < ks.length
  · simp only [hi, ↓reduceDIte]; by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] <;> exact PolyExpr.ofLin_deg _
  · simp only [hi, ↓reduceDIte]; exact PolyExpr.ofLin_deg _
private theorem lin13Expr_abs_le (ks : List Nat) (kd : Nat) (i : Fin (ks ++ [kd]).length) (b : Bool) (j : Nat)
    (hj : j < (ks ++ [kd]).get i) {x : Fin (ks.sum + 2 * kd) → ℤ} (hx : IsPmOneVec x) :
    |PolyExpr.eval (lin13Expr ks kd i b j hj) x| ≤ 2 := by
  have h2 : ∀ (c1 c2 : ℤ) (v1 v2 : Fin (ks.sum + 2 * kd)), (c1 = -1 ∨ c1 = 1) → (c2 = -1 ∨ c2 = 1) →
      |PolyExpr.eval (PolyExpr.ofLin [(c1, v1), (c2, v2)]) x| ≤ 2 := fun c1 c2 v1 v2 hc1 hc2 => by
    simp only [PolyExpr.ofLin, PolyExpr.eval_cons, PolyExpr.eval_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, add_zero]
    rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      rcases hx v1 with h1 | h1 <;> rcases hx v2 with h2 | h2 <;> simp [h1, h2]
  unfold lin13Expr; by_cases hi : i.val < ks.length
  · simp only [hi, ↓reduceDIte]; by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact h2 _ _ _ _ (by cases b <;> simp) (by cases b <;> simp)
    · simp only [hj0, ↓reduceIte]; exact h2 _ _ _ _ (Or.inr rfl) (Or.inl rfl)
  · simp only [hi, ↓reduceDIte]; exact h2 _ _ _ _ (Or.inr rfl) (Or.inl rfl)
private def tuplePoly13From (ks : List Nat) (kd : Nat) : Nat → Bool → List Nat → List Nat → PolyExpr (ks.sum + 2 * kd)
  | _, _, [], _ => [(1, [])]
  | _, _, _ :: _, [] => [(1, [])]
  | idx, b, k :: rest, a :: tup =>
    if h1 : idx < (ks ++ [kd]).length then
      if h2 : a < (ks ++ [kd]).get ⟨idx, h1⟩ then
        PolyExpr.mul (lin13Expr ks kd ⟨idx, h1⟩ b a h2)
          (tuplePoly13From ks kd (idx + 1) (findParity a true (ord13 b k)) rest tup)
      else [(1, [])]
    else [(1, [])]

/-- Explicit Podolskii '13 `g_1 / g_0` dominating polynomial list (`podolskii13Exprs ks kd`). -/
def podolskii13Exprs (ks : List Nat) (kd : Nat) : List (PolyExpr (ks.sum + 2 * kd)) :=
  (buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) true ks).map (tuplePoly13From ks kd 0 true (ks ++ [kd]))

/-- **Podolskii '13 Improved `g_1 / g_0` Target Function (`podolskii13Fn ks kd`):**
Boolean function on `{-1, +1}^{ks.sum + 2 * kd}` whose `d`-PTFs require weight
`≥ 2 ^ ((kd - 2) * ∏ (k_i - 1)) / (2 * M)^d` (`2^{Ω(2^{2n/5})}` at `k_i = 5, kd = 3`). -/
def podolskii13Fn (ks : List Nat) (kd : Nat) (x : Fin (ks.sum + 2 * kd) → ℤ) : Bool :=
  match domLastOpt x (podolskii13Exprs ks kd) with | none => true | some v => decide (0 < v)

/-- **Podolskii '13 Upper Bound (`podolskii13_deg_le`):** `podolskii13Fn ks kd` is computed by a
degree-`(ks.length + 1)` PTF on `{-1, +1}^{ks.sum + 2 * kd}`. -/
theorem podolskii13_deg_le (ks : List Nat) (kd : Nat) :
    ∃ p : PolyExpr (ks.sum + 2 * kd), IsPTF (ks.length + 1) IsPmOneVec (podolskii13Fn ks kd) p := by
  let M := 2 ^ (ks.length + 1); refine ⟨weightedDomFrom (M + 1) 0 (podolskii13Exprs ks kd), ?_, ?_⟩
  · refine weightedDomFrom_deg (M + 1) 0 _ fun e he => ?_
    obtain ⟨tup, _, rfl⟩ := List.mem_map.mp he
    have hdeg : ∀ (idx : Nat) (b : Bool) (rs ts : List Nat),
        PolyExpr.HasDegBound (tuplePoly13From ks kd idx b rs ts) rs.length := fun idx b rs ts => by
      induction rs generalizing idx b ts with
      | nil => intro t ht; simp [tuplePoly13From] at ht; subst ht; simp
      | cons k rs ih =>
        cases ts with
        | nil => intro t ht; simp [tuplePoly13From] at ht; subst ht; simp
        | cons a ts =>
          unfold tuplePoly13From; split_ifs with h1 h2
          · simpa [Nat.add_comm] using PolyExpr.mul_deg (lin13Expr_deg ks kd ⟨idx, h1⟩ b a h2) (ih _ _ _)
          · intro t ht; simp at ht; subst ht; simp
          · intro t ht; simp at ht; subst ht; simp
    simpa using hdeg 0 true (ks ++ [kd]) tup
  · intro x hx
    have hbd : ∀ e ∈ podolskii13Exprs ks kd, |PolyExpr.eval e x| ≤ (M : ℤ) := fun e he => by
      obtain ⟨tup, _, rfl⟩ := List.mem_map.mp he
      have habs : ∀ (idx : Nat) (b : Bool) (rs ts : List Nat),
          |PolyExpr.eval (tuplePoly13From ks kd idx b rs ts) x| ≤ (2 : ℤ) ^ rs.length := fun idx b rs ts => by
        induction rs generalizing idx b ts with
        | nil => simp [tuplePoly13From]
        | cons k rs ih =>
          cases ts with
          | nil => simp [tuplePoly13From]; exact one_le_pow₀ (by decide)
          | cons a ts =>
            unfold tuplePoly13From; split_ifs with h1 h2
            · rw [PolyExpr.mul_eval, abs_mul, List.length_cons, pow_succ']
              exact mul_le_mul (lin13Expr_abs_le ks kd ⟨idx, h1⟩ b a h2 hx) (ih _ _ _) (abs_nonneg _) (by positivity)
            · simp; exact one_le_pow₀ (by decide)
            · simp; exact one_le_pow₀ (by decide)
      simpa [M] using habs 0 true (ks ++ [kd]) tup
    have hsp := weightedDomFrom_spec (M + 1) M (Nat.one_le_pow _ _ (by decide)) (le_refl _) x 0
      (podolskii13Exprs ks kd) hbd
    unfold podolskii13Fn; cases hd : domLastOpt x (podolskii13Exprs ks kd) with
    | none => simp [hsp.1 hd]
    | some v =>
      obtain ⟨hvne, hvpos, hvneg⟩ := hsp.2 v hd
      by_cases hv : 0 < v
      · simp [hv, show 0 ≤ PolyExpr.eval (weightedDomFrom (M + 1) 0 (podolskii13Exprs ks kd)) x by linarith [hvpos hv]]
      · simp [hv, show ¬ (0 ≤ PolyExpr.eval (weightedDomFrom (M + 1) 0 (podolskii13Exprs ks kd)) x) by
          linarith [hvneg (by omega)]]

private def max13K (ks : List Nat) : Nat := max 2 (ks.foldl max 0)
private theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_refl a, fun _ h => by simp at h⟩
  | y :: ys, a => by
    have ih := le_foldl_max ys (max a y)
    exact ⟨le_trans (le_max_left a y) ih.1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right a x) ih.1
      · exact ih.2 x hmem⟩
private theorem le_max13K {ks : List Nat} {k : Nat} (hk : k ∈ ks) : k ≤ max13K ks :=
  le_trans ((le_foldl_max ks 0).2 k hk) (le_max_right 2 _)
private theorem blockOffset_append_left {ks : List Nat} {kd i : Nat} (hi : i ≤ ks.length) :
    blockOffset (ks ++ [kd]) i = blockOffset ks i := by
  simp [blockOffset, List.take_append_of_le_length hi]
private theorem blockOffset_len_eq_sum (l : List Nat) : blockOffset l l.length = l.sum := by simp [blockOffset]
private theorem blockOffset_add_le_sum {l : List Nat} {i : Nat} (hi : i < l.length) :
    blockOffset l i + l[i]'hi ≤ l.sum := by
  have := blockOffset_mono l (by omega : i + 1 ≤ l.length)
  rwa [blockOffset_succ_eq l i hi, blockOffset_len_eq_sum] at this
private theorem gtGroupAt_mem_blockOffset_iff (szs : List Nat) (i idx j : Nat)
    (hi : i < szs.length) (hidx : idx < szs.length) (hj : j < szs[idx]'hidx) :
    (⟨blockOffset szs idx + j, by have := blockOffset_add_lt szs idx hidx j hj; omega⟩ : Fin (2 * szs.sum)) ∈
      gtGroupAt szs i ↔ idx = i := by
  have hlt := blockOffset_add_lt szs idx hidx j hj
  simp only [gtGroupAt, hi, ↓reduceDIte, mem_liftFinset]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hwEq : w = ⟨blockOffset szs idx + j, hlt⟩ := Fin.ext hwv
    subst hwEq
    have h1 : blockOffset szs i ≤ blockOffset szs idx + j ∧ blockOffset szs idx + j < blockOffset szs i + szs[i]'hi :=
      (mem_blockFinset szs ⟨i, hi⟩ _).mp hw
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hm := blockOffset_mono szs (show idx + 1 ≤ i by omega)
      rw [blockOffset_succ_eq szs idx hidx] at hm; omega
    · have hm := blockOffset_mono szs (show i + 1 ≤ idx by omega)
      rw [blockOffset_succ_eq szs i hi] at hm; omega
  · rintro rfl
    exact ⟨⟨blockOffset szs idx + j, hlt⟩, (mem_blockFinset szs ⟨idx, hidx⟩ _).mpr (by dsimp; omega), rfl⟩
private def x13OfUV (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (c : Fin (ks.sum + 2 * kd)) : ℤ :=
  if hc : c.val < ks.sum then
    let p := locateBlock ks 0 c.val
    have hsp := locateBlock_spec ks 0 c.val hc
    have hi : p.1 < ks.length := by simpa using hsp.2.1
    let k := ks[p.1]'hi; let off := blockOffset (ks ++ [kd]) p.1
    ∑ j : Fin k, (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
      z ⟨off + j.val, by
        have := blockOffset_add_lt (ks ++ [kd]) p.1 (by simp; omega) j.val (by simp [k, List.getElem_append_left hi])
        omega⟩
  else if hc2 : c.val < ks.sum + kd then
    let j := c.val - ks.sum
    z ⟨(ks ++ [kd]).sum + (ks.sum + j), by simp; omega⟩ + z ⟨ks.sum + j, by simp; omega⟩
  else
    let j := c.val - ks.sum - kd
    z ⟨(ks ++ [kd]).sum + (ks.sum + j), by simp; omega⟩ - z ⟨ks.sum + j, by simp; omega⟩
private def sub13 (ks : List Nat) (kd : Nat) (c : Fin (ks.sum + 2 * kd)) :
    List (ℤ × Fin (2 * (ks ++ [kd]).sum)) :=
  if hc : c.val < ks.sum then
    let p := locateBlock ks 0 c.val
    have hsp := locateBlock_spec ks 0 c.val hc
    have hi : p.1 < ks.length := by simpa using hsp.2.1
    let k := ks[p.1]'hi; let off := blockOffset (ks ++ [kd]) p.1
    have hlt := blockOffset_add_le_sum (l := ks ++ [kd]) (i := p.1) (by simp; omega)
    (List.finRange k).map fun j => (if j.val = 0 ∨ p.2 < j.val then (2 : ℤ) else -2,
      ⟨off + j.val, by simp [List.getElem_append_left hi, off, k] at hlt ⊢; omega⟩)
  else if hc2 : c.val < ks.sum + kd then
    let j := c.val - ks.sum
    [(2, ⟨(ks ++ [kd]).sum + (ks.sum + j), by simp; omega⟩), (2, ⟨ks.sum + j, by simp; omega⟩)]
  else
    let j := c.val - ks.sum - kd
    [(2, ⟨(ks ++ [kd]).sum + (ks.sum + j), by simp; omega⟩), (-2, ⟨ks.sum + j, by simp; omega⟩)]
private theorem ofLin_eval_eq_sum {m : Nat} (l : List (ℤ × Fin m)) (z : Fin m → ℤ) :
    PolyExpr.eval (PolyExpr.ofLin l) z = (l.map fun p => p.1 * z p.2).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change PolyExpr.eval ((p.1, [p.2]) :: PolyExpr.ofLin l) z = p.1 * z p.2 + (l.map fun p => p.1 * z p.2).sum
    rw [PolyExpr.eval_cons, ih]; simp
private theorem ofLin_weight_eq_sum {m : Nat} (l : List (ℤ × Fin m)) :
    PolyExpr.weight (PolyExpr.ofLin l) = (l.map fun p => p.1.natAbs).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change PolyExpr.weight ((p.1, [p.2]) :: PolyExpr.ofLin l) = p.1.natAbs + (l.map fun p => p.1.natAbs).sum
    rw [PolyExpr.weight_cons, ih]
private theorem sub13_eval (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (c : Fin (ks.sum + 2 * kd)) :
    PolyExpr.eval (PolyExpr.ofLin (sub13 ks kd c)) z = 2 * x13OfUV ks kd z c := by
  unfold sub13 x13OfUV; by_cases hc : c.val < ks.sum
  · simp only [hc, ↓reduceDIte, ofLin_eval_eq_sum, List.map_map, Function.comp_def]
    let p := locateBlock ks 0 c.val; have hi : p.1 < ks.length := by simpa using (locateBlock_spec ks 0 c.val hc).2.1
    rw [Finset.mul_sum, ← List.sum_ofFn]
    have hEq : List.ofFn (fun j : Fin (ks[p.1]'hi) => 2 * ((if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
        z ⟨blockOffset (ks ++ [kd]) p.1 + j.val, by
          have := blockOffset_add_lt (ks ++ [kd]) p.1 (by simp; omega) j.val (by simp [List.getElem_append_left hi]);
              omega⟩)) =
        (List.finRange (ks[p.1]'hi)).map fun j => (if j.val = 0 ∨ p.2 < j.val then (2 : ℤ) else -2) *
          z ⟨blockOffset (ks ++ [kd]) p.1 + j.val, by
            have := blockOffset_add_lt (ks ++ [kd]) p.1 (by simp; omega) j.val (by simp [List.getElem_append_left hi]);
                omega⟩ := by
      apply List.ext_getElem (by simp); intro r hr _; simp
    exact congrArg List.sum hEq.symm
  · simp only [hc, ↓reduceDIte]; by_cases hc2 : c.val < ks.sum + kd <;>
      (simp [hc2, ofLin_eval_eq_sum]; ring)
private theorem sub13_weight (ks : List Nat) (kd : Nat) (c : Fin (ks.sum + 2 * kd)) :
    PolyExpr.weight (PolyExpr.ofLin (sub13 ks kd c)) ≤ 2 * max13K ks := by
  unfold sub13; by_cases hc : c.val < ks.sum
  · simp only [hc, ↓reduceDIte, ofLin_weight_eq_sum, List.map_map, Function.comp_def]
    let p := locateBlock ks 0 c.val; have hi : p.1 < ks.length := by simpa using (locateBlock_spec ks 0 c.val hc).2.1
    have hmap : ((List.finRange (ks[p.1]'hi)).map fun j => (if j.val = 0 ∨ p.2 < j.val then (2 : ℤ) else -2).natAbs) =
        List.replicate (ks[p.1]'hi) 2 := by
      apply List.ext_getElem (by simp); intro r hr _; simp; split_ifs <;> decide
    rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (le_max13K (List.getElem_mem hi))
  · simp only [hc, ↓reduceDIte]; by_cases hc2 : c.val < ks.sum + kd <;>
      simp only [hc2, ↓reduceDIte, ofLin_weight_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
      have : 2 ≤ max13K ks := le_max_left 2 _ <;> omega
private def x13BlockSum (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (i m : Nat) (hi : i < ks.length) : ℤ :=
  ∑ j : Fin (ks[i]'hi), (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) *
    z ⟨blockOffset (ks ++ [kd]) i + j.val, by
      have := blockOffset_add_lt (ks ++ [kd]) i (by simp; omega) j.val (by simp [List.getElem_append_left hi]); omega⟩
private theorem x13BlockSum_congr (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    {p1 p2 : Nat × Nat} (h1 : p1.1 < ks.length) (h2 : p2.1 < ks.length) (heq : p1 = p2) :
    x13BlockSum ks kd z p1.1 p1.2 h1 = x13BlockSum ks kd z p2.1 p2.2 h2 := by
  subst heq; rfl
private theorem x13OfUV_at_block (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (i m : Nat) (hi : i < ks.length) (hm : m < ks[i]'hi)
    (hc : blockOffset ks i + m < ks.sum + 2 * kd) :
    x13OfUV ks kd z ⟨blockOffset ks i + m, hc⟩ =
      ∑ j : Fin (ks[i]'hi), (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) *
        z ⟨blockOffset (ks ++ [kd]) i + j.val, by
          have := blockOffset_add_lt (ks ++ [kd]) i (by simp; omega) j.val (by simp [List.getElem_append_left hi]);
              omega⟩ := by
  have hlt : blockOffset ks i + m < ks.sum := blockOffset_add_lt ks i hi m hm
  unfold x13OfUV; simp only [hlt, ↓reduceDIte]
  have hloc : locateBlock ks 0 (blockOffset ks i + m) = (i, m) := by simpa using locateBlock_eq ks 0 i m hi hm
  exact x13BlockSum_congr ks kd z (by simpa using (locateBlock_spec ks 0 (blockOffset ks i + m) hlt).2.1) hi hloc
private theorem lin13Expr_eval_x13 (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (i : Fin (ks ++ [kd]).length) (b : Bool) (j : Nat) (hj : j < (ks ++ [kd]).get i) :
    PolyExpr.eval (lin13Expr ks kd i b j hj) (x13OfUV ks kd z) =
      (if i.val < ks.length ∧ j = 0 ∧ b = false then -2 else 2) *
        z ⟨blockOffset (ks ++ [kd]) i.val + j, by
          have := blockOffset_add_lt (ks ++ [kd]) i.val i.isLt j (by simpa [List.get_eq_getElem] using hj); omega⟩ := by
  unfold lin13Expr; by_cases hi : i.val < ks.length
  · simp only [hi, ↓reduceDIte]; have hjk : j < ks[i.val]'hi :=
      by simpa [List.get_eq_getElem, List.getElem_append_left hi] using hj
    have hkPos : 0 < ks[i.val]'hi := by omega
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, ofLin_eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      have h0lt : blockOffset ks i.val + 0 < ks.sum + 2 * kd := by have := blockOffset_add_lt ks i.val hi 0 hkPos; omega
      have h0 := x13OfUV_at_block ks kd z i.val 0 hi hkPos h0lt
      have hL := x13OfUV_at_block ks kd z i.val (ks[i.val]'hi - 1) hi (by omega)
        (by have := blockOffset_add_lt ks i.val hi (ks[i.val]'hi - 1) (by omega); omega)
      have h0' : x13OfUV ks kd z ⟨blockOffset ks i.val, by omega⟩ = x13OfUV ks kd z ⟨blockOffset ks i.val + 0,
          h0lt⟩ := by congr 1
      rw [h0', h0, hL, ← mul_add, ← Finset.sum_add_distrib]
      have hsum : (∑ r : Fin (ks[i.val]'hi), ((if r.val = 0 ∨ 0 < r.val then (1 : ℤ) else -1) *
            z ⟨blockOffset (ks ++ [kd]) i.val + r.val, by
              have := blockOffset_add_lt (ks ++ [kd]) i.val (by simp; omega) r.val
                  (by simp [List.getElem_append_left hi]); omega⟩ +
          (if r.val = 0 ∨ ks[i.val]'hi - 1 < r.val then (1 : ℤ) else -1) *
            z ⟨blockOffset (ks ++ [kd]) i.val + r.val, by
              have := blockOffset_add_lt (ks ++ [kd]) i.val (by simp; omega) r.val
                  (by simp [List.getElem_append_left hi]); omega⟩)) =
          2 * z ⟨blockOffset (ks ++ [kd]) i.val + 0, by
            have := blockOffset_add_lt (ks ++ [kd]) i.val (by simp; omega) 0
                (by simp [List.getElem_append_left hi, hkPos]); omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, hkPos⟩]
        · simp; ring
        · intro r _ hr0; have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          have hrl : r.val < ks[i.val]'hi := r.isLt
          simp [hr0', show 0 < r.val by omega, show ¬ (ks[i.val]'hi - 1 < r.val) by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]; cases b <;> simp
    · simp only [hj0, ↓reduceIte, ofLin_eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := x13OfUV_at_block ks kd z i.val (j - 1) hi (by omega)
          (by have := blockOffset_add_lt ks i.val hi (j - 1) (by omega); omega)
      have h2 := x13OfUV_at_block ks kd z i.val j hi hjk (by have := blockOffset_add_lt ks i.val hi j hjk; omega)
      rw [h1, h2, one_mul, neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨j, hjk⟩]
      · simp [hj0, show j - 1 < j by omega]; ring
      · intro r _ hrj; have hrj' : r.val ≠ j := fun h => hrj (Fin.ext h)
        by_cases hr0 : r.val = 0
        · simp [hr0]
        · have : (j - 1 < r.val) ↔ (j < r.val) := by omega
          simp [hr0, this]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, false_and, ↓reduceDIte, ↓reduceIte, ofLin_eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hiEq : i.val = ks.length := by have := i.isLt; simp at this; omega
    have hj' : j < kd := by simpa [List.get_eq_getElem, hiEq] using hj
    have hbo : blockOffset (ks ++ [kd]) i.val = ks.sum := by
      rw [hiEq, blockOffset_append_left (le_refl _), blockOffset_len_eq_sum]
    unfold x13OfUV
    simp only [show ¬ (ks.sum + j < ks.sum) by omega, show ks.sum + j < ks.sum + kd by omega,
      show ¬ (ks.sum + kd + j < ks.sum) by omega, show ¬ (ks.sum + kd + j < ks.sum + kd) by omega, ↓reduceDIte,
      show ks.sum + j - ks.sum = j by omega, show ks.sum + kd + j - ks.sum - kd = j by omega, hbo]; ring
private def prod13UV (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ) :
    Nat → Bool → List Nat → List Nat → ℤ
  | _, _, [], _ => 1 | _, _, _ :: _, [] => 1
  | idx, b, k :: rest, a :: tup =>
    if h1 : idx < (ks ++ [kd]).length then
      if h2 : a < (ks ++ [kd]).get ⟨idx, h1⟩ then
        (if idx < ks.length ∧ a = 0 ∧ b = false then -2 else 2) *
          z ⟨blockOffset (ks ++ [kd]) idx + a, by
            have := blockOffset_add_lt (ks ++ [kd]) idx h1 a (by simpa [List.get_eq_getElem] using h2); omega⟩ *
          prod13UV ks kd z (idx + 1) (findParity a true (ord13 b k)) rest tup
      else 1
    else 1
private theorem tuplePoly13From_eval_x13 (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ) :
    ∀ (idx : Nat) (b : Bool) (rs ts : List Nat),
      PolyExpr.eval (tuplePoly13From ks kd idx b rs ts) (x13OfUV ks kd z) = prod13UV ks kd z idx b rs ts
  | _, _, [], _ => by simp [tuplePoly13From, prod13UV]
  | _, _, _ :: _, [] => by simp [tuplePoly13From, prod13UV]
  | idx, b, k :: rest, a :: tup => by
    unfold tuplePoly13From prod13UV
    by_cases h1 : idx < (ks ++ [kd]).length
    · by_cases h2 : a < (ks ++ [kd]).get ⟨idx, h1⟩
      · simp only [h1, h2, ↓reduceDIte, PolyExpr.mul_eval, lin13Expr_eval_x13, tuplePoly13From_eval_x13]
      · simp only [h1, h2, ↓reduceDIte, PolyExpr.eval_cons, PolyExpr.eval_nil, List.map_nil, List.prod_nil, mul_one,
          add_zero]
    · simp only [h1, ↓reduceDIte, PolyExpr.eval_cons, PolyExpr.eval_nil, List.map_nil, List.prod_nil, mul_one, add_zero]
private def Is13UV (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ) : Prop :=
  IsPmOneVec (x13OfUV ks kd z) ∧ ∀ i : Fin (ks ++ [kd]).length, ∃ j, ∃ hj : j < (ks ++ [kd]).get i,
    z ⟨blockOffset (ks ++ [kd]) i.val + j, by
      have := blockOffset_add_lt (ks ++ [kd]) i.val i.isLt j (by simpa [List.get_eq_getElem] using hj); omega⟩ ≠ 0
private theorem is13UV_flipSign (ks : List Nat) (kd : Nat) (i : Fin (ks ++ [kd]).length)
    {z : Fin (2 * (ks ++ [kd]).sum) → ℤ} (hz : Is13UV ks kd z) :
    Is13UV ks kd (flipSign (gtGroupAt (ks ++ [kd]) i.val) z) := by
  let szs := ks ++ [kd]; have hszSum : szs.sum = ks.sum + kd := by simp [szs]
  have hszLen : szs.length = ks.length + 1 := by simp [szs]
  refine ⟨fun c => ?_, fun r => ?_⟩
  · unfold x13OfUV; by_cases hc : c.val < ks.sum
    · simp only [hc, ↓reduceDIte]
      let p := locateBlock ks 0 c.val; have hi : p.1 < ks.length := by simpa using (locateBlock_spec ks 0 c.val hc).2.1
      by_cases hpi : p.1 = i.val
      · have hneg : (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
            flipSign (gtGroupAt szs i.val) z ⟨blockOffset szs p.1 + j.val, by
              have := blockOffset_add_lt szs p.1 (by simp [szs]; omega) j.val
                  (by simp [szs, List.getElem_append_left hi]); omega⟩) =
            - x13OfUV ks kd z c := by
          unfold x13OfUV; simp only [hc, ↓reduceDIte, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hIn := (gtGroupAt_mem_blockOffset_iff szs i.val p.1 j.val i.isLt (by simp [szs]; omega)
            (by simp [szs, List.getElem_append_left hi])).mpr hpi
          simp only [flipSign, hIn, ↓reduceIte]; ring
        change (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
            flipSign (gtGroupAt szs i.val) z ⟨blockOffset szs p.1 + j.val, _⟩) = -1 ∨ _
        rw [hneg]; rcases hz.1 c with h | h <;> simp [h]
      · have hpos : (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
            flipSign (gtGroupAt szs i.val) z ⟨blockOffset szs p.1 + j.val, by
              have := blockOffset_add_lt szs p.1 (by simp [szs]; omega) j.val
                  (by simp [szs, List.getElem_append_left hi]); omega⟩) =
            x13OfUV ks kd z c := by
          unfold x13OfUV; simp only [hc, ↓reduceDIte]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hOut : ¬ (⟨blockOffset szs p.1 + j.val, by
              have := blockOffset_add_lt szs p.1 (by simp [szs]; omega) j.val
                  (by simp [szs, List.getElem_append_left hi]); omega⟩ ∈
              gtGroupAt szs i.val) := fun h => hpi
            ((gtGroupAt_mem_blockOffset_iff szs i.val p.1 j.val i.isLt (by simp [szs]; omega)
              (by simp [szs, List.getElem_append_left hi])).mp h)
          simp only [flipSign, hOut, ↓reduceIte]; rfl
        change (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
            flipSign (gtGroupAt szs i.val) z ⟨blockOffset szs p.1 + j.val, _⟩) = -1 ∨ _
        rw [hpos]; exact hz.1 c
    · simp only [hc, ↓reduceDIte]
      have hOutV : ∀ (j : Nat) (hj : j < kd), (⟨(ks ++ [kd]).sum + (ks.sum + j), by simp; omega⟩ : Fin
          (2 * (ks ++ [kd]).sum)) ∉
          gtGroupAt (ks ++ [kd]) i.val := fun j _ h => by
        simp only [gtGroupAt, i.isLt, ↓reduceDIte, mem_liftFinset] at h; obtain ⟨w, _, hwv⟩ := h; have := w.isLt; omega
      have hbo : blockOffset (ks ++ [kd]) ks.length = ks.sum := by
        rw [blockOffset_append_left (le_refl _), blockOffset_len_eq_sum]
      by_cases hiL : i.val = ks.length
      · have hInU : ∀ (j : Nat) (hj : j < kd), (⟨ks.sum + j, by simp; omega⟩ : Fin (2 * (ks ++ [kd]).sum)) ∈
            gtGroupAt (ks ++ [kd]) i.val := fun j hj => by
          have h1 := (gtGroupAt_mem_blockOffset_iff (ks ++ [kd]) i.val ks.length j i.isLt (by simp) (by simp [hj])).mpr
              hiL.symm
          have hfe : (⟨blockOffset (ks ++ [kd]) ks.length + j, by
              have := blockOffset_add_lt (ks ++ [kd]) ks.length (by simp) j (by simp [hj]); omega⟩ : Fin
                  (2 * (ks ++ [kd]).sum)) =
              ⟨ks.sum + j, by simp; omega⟩ := Fin.ext (by simp [hbo])
          rwa [hfe] at h1
        by_cases hc2 : c.val < ks.sum + kd
        · have hj : c.val - ks.sum < kd := by omega
          have hsw := hz.1 ⟨ks.sum + kd + (c.val - ks.sum), by omega⟩
          unfold x13OfUV at hsw
          simp only [show ¬ (ks.sum + kd + (c.val - ks.sum) < ks.sum) by omega,
            show ¬ (ks.sum + kd + (c.val - ks.sum) < ks.sum + kd) by omega, ↓reduceDIte,
            show ks.sum + kd + (c.val - ks.sum) - ks.sum - kd = c.val - ks.sum by omega] at hsw
          simp only [hc2, ↓reduceDIte, flipSign, hOutV _ hj, hInU _ hj, ↓reduceIte, ← sub_eq_add_neg]; exact hsw
        · have hj : c.val - ks.sum - kd < kd := by omega
          have hsw := hz.1 ⟨ks.sum + (c.val - ks.sum - kd), by omega⟩
          unfold x13OfUV at hsw
          simp only [show ¬ (ks.sum + (c.val - ks.sum - kd) < ks.sum) by omega,
            show ks.sum + (c.val - ks.sum - kd) < ks.sum + kd by omega, ↓reduceDIte,
            show ks.sum + (c.val - ks.sum - kd) - ks.sum = c.val - ks.sum - kd by omega] at hsw
          simp only [hc2, ↓reduceDIte, flipSign, hOutV _ hj, hInU _ hj, ↓reduceIte, sub_neg_eq_add]; exact hsw
      · have hOutU : ∀ (j : Nat) (hj : j < kd), (⟨ks.sum + j, by simp; omega⟩ : Fin (2 * (ks ++ [kd]).sum)) ∉
            gtGroupAt (ks ++ [kd]) i.val := fun j hj h => hiL <| by
          have hfe : (⟨ks.sum + j, by simp; omega⟩ : Fin (2 * (ks ++ [kd]).sum)) =
              ⟨blockOffset (ks ++ [kd]) ks.length + j, by
                have := blockOffset_add_lt (ks ++ [kd]) ks.length (by simp) j (by simp [hj]); omega⟩ :=
            Fin.ext (by simp [hbo])
          rw [hfe] at h
          exact ((gtGroupAt_mem_blockOffset_iff (ks ++ [kd]) i.val ks.length j i.isLt (by simp) (by simp [hj])).mp
              h).symm
        by_cases hc2 : c.val < ks.sum + kd
        · have hj : c.val - ks.sum < kd := by omega
          have heq := hz.1 c; unfold x13OfUV at heq; simp only [hc, hc2, ↓reduceDIte] at heq
          simp only [hc2, ↓reduceDIte, flipSign, hOutV _ hj, hOutU _ hj, ↓reduceIte]; exact heq
        · have hj : c.val - ks.sum - kd < kd := by omega
          have heq := hz.1 c; unfold x13OfUV at heq; simp only [hc, hc2, ↓reduceDIte] at heq
          simp only [hc2, ↓reduceDIte, flipSign, hOutV _ hj, hOutU _ hj, ↓reduceIte]; exact heq
  · obtain ⟨j, hj, hne⟩ := hz.2 r; refine ⟨j, hj, ?_⟩; dsimp only [flipSign]; split_ifs <;> omega

private theorem buildAlt13_mem_bounds (kd : Nat) : ∀ (l : List Nat) (b : Bool) (t : List Nat), (∀ k ∈ l, 1 ≤ k) →
    t ∈ buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) b l →
    ∃ hL : t.length = (l ++ [kd]).length, ∀ m (hm : m < (l ++ [kd]).length),
      t[m]'(hL ▸ hm) < (l ++ [kd]).get ⟨m, hm⟩
  | [], b, t, _, ht => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact ⟨rfl, fun m hm => by simp at hm; subst hm; simpa [List.get_eq_getElem] using (mem_ordGT_iff b kd j).mp hj⟩
  | k :: l, b, t, hl, ht => by
    simp only [buildAltTuples, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨q, hq, u, hu, rfl⟩ := ht
    obtain ⟨huL, huLt⟩ := buildAlt13_mem_bounds kd l q.2 u (fun k' hk' => hl k' (List.mem_cons_of_mem k hk')) hu
    refine ⟨by simp [huL], fun m hm => ?_⟩
    cases m with
    | zero => simpa using (mem_ord13_iff b k (hl k List.mem_cons_self) q.1).mp (mem_altStep_fst hq)
    | succ m' => exact huLt m' (by simp at hm ⊢; omega)
private theorem buildAlt13_append_mem (kd : Nat) : ∀ (l : List Nat) (b : Bool) (t : List Nat) (j : Nat),
    (∀ k ∈ l, 1 ≤ k) → (htl : t.length = l.length) → (∀ m (hm : m < l.length), t[m]'(by omega) < l[m]) → j < kd →
    t ++ [j] ∈ buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) b l
  | [], b, t, j, _, ht, _, hj => by
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht
    exact List.mem_map.mpr ⟨j, (mem_ordGT_iff b kd j).mpr hj, rfl⟩
  | k :: l, b, [], _, _, htl, _, _ => by simp at htl
  | k :: l, b, a :: t, j, hl, htl, hlt, hj => by
    simp only [List.cons_append, buildAltTuples, List.mem_flatMap, List.mem_map]
    refine ⟨(a, findParity a true (ord13 b k)),
      (mem_altStep_nodup (ord13_nodup b k)).mpr ⟨(mem_ord13_iff b k (hl k List.mem_cons_self) a).mpr (hlt 0 (by simp)),
          rfl⟩,
      t ++ [j], buildAlt13_append_mem kd l _ t j (fun k' hk' => hl k' (List.mem_cons_of_mem k hk')) (by simpa using htl)
        (fun m hm => hlt (m + 1) (by simp; omega)) hj, rfl⟩
private theorem prod13UV_flipSign (ks : List Nat) (kd : Nat) (i : Fin (ks ++ [kd]).length)
    (z : Fin (2 * (ks ++ [kd]).sum) → ℤ) :
    ∀ (idx : Nat) (b : Bool) (rs ts : List Nat) (hBd : idx + rs.length = (ks ++ [kd]).length) (hL : ts.length =
        rs.length),
      (∀ m (hm : m < rs.length), ts[m]'(by omega) < (ks ++ [kd]).get ⟨idx + m, by omega⟩) →
      prod13UV ks kd (flipSign (gtGroupAt (ks ++ [kd]) i.val) z) idx b rs ts =
        (if idx ≤ i.val then -1 else 1) * prod13UV ks kd z idx b rs ts
  | idx, _, [], [], hBd, _, _ => by
    have h1 := i.isLt; simp at hBd h1; simp [prod13UV, show ¬ (idx ≤ i.val) by omega]
  | _, _, [], _ :: _, _, hL, _ => by simp at hL
  | _, _, _ :: _, [], _, hL, _ => by simp at hL
  | idx, b, k :: rest, a :: tup, hBd, hL, hLt => by
    have hidx : idx < (ks ++ [kd]).length := by simp at hBd ⊢; omega
    have ha : a < (ks ++ [kd]).get ⟨idx, hidx⟩ := by simpa using hLt 0 (by simp)
    have ih := prod13UV_flipSign ks kd i z (idx + 1) (findParity a true (ord13 b k)) rest tup
      (by simp at hBd ⊢; omega) (by simpa using hL) fun m hm => by
        simpa [show idx + 1 + m = idx + (m + 1) by omega] using hLt (m + 1) (by simp; omega)
    unfold prod13UV; simp only [hidx, ha, ↓reduceDIte, ih]
    have hmem := gtGroupAt_mem_blockOffset_iff (ks ++ [kd]) i.val idx a i.isLt hidx
        (by simpa [List.get_eq_getElem] using ha)
    dsimp only [flipSign]; simp only [hmem]
    by_cases heq : idx = i.val
    · simp only [heq, ↓reduceIte, le_refl, show ¬ (i.val + 1 ≤ i.val) by omega]; ring
    · by_cases hlt : idx ≤ i.val
      · simp only [heq, hlt, ↓reduceIte, show idx + 1 ≤ i.val by omega]; ring
      · simp only [heq, hlt, ↓reduceIte, show ¬ (idx + 1 ≤ i.val) by omega]; ring

private theorem podolskii13Fn_flipSign (ks : List Nat) (hks : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) (kd : Nat) (_hkd : 3 ≤ kd)
    (i : Fin (ks ++ [kd]).length) {z : Fin (2 * (ks ++ [kd]).sum) → ℤ} (hz : Is13UV ks kd z) :
    podolskii13Fn ks kd (x13OfUV ks kd (flipSign (gtGroupAt (ks ++ [kd]) i.val) z)) =
      !(podolskii13Fn ks kd (x13OfUV ks kd z)) := by
  let szs := ks ++ [kd]; let z' := flipSign (gtGroupAt szs i.val) z
  have hneg : ∀ e ∈ podolskii13Exprs ks kd, PolyExpr.eval e (x13OfUV ks kd z') = - PolyExpr.eval e (x13OfUV ks kd z) :=
      by
    intro e he; obtain ⟨tup, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨hL, hLtT⟩ := buildAlt13_mem_bounds kd ks true tup (fun k hk => by have := hks k hk; omega) ht
    rw [tuplePoly13From_eval_x13, tuplePoly13From_eval_x13,
      prod13UV_flipSign ks kd i z 0 true szs tup (by simp [szs]) hL (fun m hm => by simpa [szs] using hLtT m hm)]
    simp [szs]
  let witP : List Nat := (List.finRange ks.length).map fun m => Classical.choose (hz.2 ⟨m.val, by simp⟩)
  let j0 := Classical.choose (hz.2 ⟨ks.length, by simp⟩); let wt := witP ++ [j0]
  have hwMem : wt ∈ buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) true ks := by
    refine buildAlt13_append_mem kd ks true witP j0 (fun k hk => by have := hks k hk; omega) (by simp [witP])
        (fun m hm => ?_) ?_
    · have hsp := (Classical.choose_spec (hz.2 ⟨m, by simp; exact Nat.le_of_lt hm⟩)).1
      simp only [witP, List.getElem_map, List.getElem_finRange]
      simpa [szs, List.get_eq_getElem, List.getElem_append_left hm] using hsp
    · have hsp := (Classical.choose_spec (hz.2 ⟨ks.length, by simp⟩)).1
      change j0 < szs.get ⟨ks.length, by simp [szs]⟩ at hsp; simpa [szs, List.get_eq_getElem] using hsp
  have hwNe : PolyExpr.eval (tuplePoly13From ks kd 0 true szs wt) (x13OfUV ks kd z) ≠ 0 := by
    rw [tuplePoly13From_eval_x13]
    have hne : ∀ (idx : Nat) (b : Bool) (rs ts : List Nat) (hBd : idx + rs.length = szs.length) (hL : ts.length =
        rs.length),
        (∀ m (hm : m < rs.length), ∃ hlt : ts[m]'(by omega) < szs[idx + m]'(by omega),
          z ⟨blockOffset szs (idx + m) + ts[m]'(by omega),
            Nat.lt_of_lt_of_le (blockOffset_add_lt szs (idx + m) (by omega) _ hlt) (Nat.le_mul_of_pos_left _
                (by decide))⟩ ≠ 0) →
        prod13UV ks kd z idx b rs ts ≠ 0 := by
      intro idx b rs ts; induction rs generalizing idx b ts with
      | nil => intro _ _ _; simp [prod13UV]
      | cons r0 rs ih =>
        intro hBd hL hnz; cases ts with
        | nil => simp at hL
        | cons a ts =>
          have hidx : idx < szs.length := by simp at hBd ⊢; omega
          obtain ⟨ha, hza⟩ := hnz 0 (by simp)
          unfold prod13UV; dsimp only [szs] at hidx ha hza ⊢
          simp only [hidx, show a < (ks ++ [kd]).get ⟨idx, hidx⟩ by simpa [List.get_eq_getElem] using ha, ↓reduceDIte]
          refine mul_ne_zero (mul_ne_zero (by split_ifs <;> decide) (by simpa using hza))
            (ih (idx + 1) _ ts (by simp at hBd ⊢; omega) (by simpa using hL) fun m hm => by
              simpa [show idx + 1 + m = idx + (m + 1) by omega] using hnz (m + 1) (by simp; omega))
    refine hne 0 true szs wt (by simp [szs]) (by simp [wt, witP, szs]) fun m hm => ?_
    have hm' : m < szs.length := hm
    let w := Classical.choose (hz.2 ⟨m, hm'⟩); have hsp := Classical.choose_spec (hz.2 ⟨m, hm'⟩)
    have hwm : wt[m]'(by simp [wt, witP, szs] at hm ⊢; exact hm) = w := by
      by_cases hml : m < ks.length
      · rw [List.getElem_append_left (by simp [witP, hml])]; simp only [witP, List.getElem_map,
          List.getElem_finRange]; rfl
      · have hmEq : m = ks.length := by simp [szs] at hm'; omega
        subst hmEq; rw [List.getElem_append_right (by simp [witP])]; simp [witP, j0, w]
    exact ⟨by simpa [hwm, List.get_eq_getElem] using hsp.1, by simpa [hwm] using hsp.2⟩
  have hneNone : domLastOpt (x13OfUV ks kd z) (podolskii13Exprs ks kd) ≠ none := fun h0 =>
    hwNe ((domLastOpt_eq_none_iff _ _).mp h0 _ (List.mem_map.mpr ⟨wt, hwMem, rfl⟩))
  exact domLastOpt_swap_flip _ _ (podolskii13Exprs ks kd) (domLastOpt_map_neg _ _ _ hneg) hneNone

private theorem prod13UV_drop_eval (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ)
    (prefSzs suffSzs : List Nat) (k : Nat) (hEq : ks ++ [kd] = prefSzs ++ [k] ++ suffSzs)
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (hPrefOk : ∀ i (hi : i < prefSzs.length), 1 ≤ tupPref.getD i 0 ∧ tupPref.getD i 0 < prefSzs[i])
    (hSuffOk : ∀ i (hi : i < suffSzs.length), (i + 1 < suffSzs.length → 1 ≤ tupSuff.getD i 0) ∧ tupSuff.getD i 0 <
        suffSzs[i])
    (gBlock : Nat → ℤ)
    (hzAt : ∀ i (hi : i < (ks ++ [kd]).length) a (ha : a < (ks ++ [kd]).get ⟨i, hi⟩),
      z ⟨blockOffset (ks ++ [kd]) i + a,
          by have := blockOffset_add_lt _ i hi a (by simpa [List.get_eq_getElem] using ha); omega⟩ =
        if i < prefSzs.length then (if a = tupPref.getD i 0 then 1 else 0)
        else if i = prefSzs.length then gBlock a else (if a = tupSuff.getD (i - prefSzs.length - 1) 0 then 1 else 0)) :
    ∀ (ts : List Nat) (idx : Nat) (b' : Bool) (hBd : idx + ts.length = (ks ++ [kd]).length),
      (∀ m (hm : m < ts.length), ts[m]'hm < (ks ++ [kd]).get ⟨idx + m, by omega⟩) →
      (idx ≤ prefSzs.length → b' = parityAfter ord13 true (prefSzs.take idx) (tupPref.take idx)) →
      prod13UV ks kd z idx b' ((ks ++ [kd]).drop idx) ts =
        if (∀ m (hm : m < ts.length), idx + m < prefSzs.length → ts[m]'hm = tupPref.getD (idx + m) 0) ∧
           (∀ m (hm : m < ts.length), prefSzs.length < idx + m → ts[m]'hm = tupSuff.getD (idx + m - prefSzs.length - 1)
               0)
        then (2 : ℤ) ^ ts.length *
          (if hli : idx ≤ prefSzs.length then
            (if suffSzs ≠ [] ∧ ts[prefSzs.length - idx]'(by
                have hS : (ks ++ [kd]).length = prefSzs.length + 1 + suffSzs.length := by rw [hEq]; simp; omega
                omega) = 0 ∧
                parityAfter ord13 true prefSzs tupPref = false then -1 else 1) *
              gBlock (ts[prefSzs.length - idx]'(by
                have hS : (ks ++ [kd]).length = prefSzs.length + 1 + suffSzs.length := by rw [hEq]; simp; omega
                omega))
          else 1)
        else 0 := by
  intro ts; induction ts with
  | nil =>
    intro idx b' hBd _ _
    have hS : (ks ++ [kd]).length = prefSzs.length + 1 + suffSzs.length := by rw [hEq]; simp; omega
    have hidx : idx = (ks ++ [kd]).length := by simp at hBd ⊢; omega
    simp only [hidx, List.drop_length, prod13UV, List.length_nil, pow_zero, one_mul,
      show ¬ ((ks ++ [kd]).length ≤ prefSzs.length) by omega, ↓reduceDIte]
    split_ifs with h1
    · rfl
    · exfalso; exact h1 ⟨fun _ hm _ => by simp at hm, fun _ hm _ => by simp at hm⟩
  | cons a ts ih =>
    intro idx b' hBd hLt hB'
    have hS : (ks ++ [kd]).length = prefSzs.length + 1 + suffSzs.length := by rw [hEq]; simp; omega
    have hidx : idx < (ks ++ [kd]).length := by simp at hBd ⊢; omega
    have hdrop : (ks ++ [kd]).drop idx = (ks ++ [kd]).get ⟨idx, hidx⟩ :: (ks ++ [kd]).drop (idx + 1) := by
      simp [List.get_eq_getElem]
    have ha : a < (ks ++ [kd]).get ⟨idx,
        hidx⟩ := by have h0 := hLt 0 (by simp); simp only [List.getElem_cons_zero] at h0; simpa using h0
    have hLtTail : ∀ m (hm : m < ts.length), ts[m]'hm < (ks ++ [kd]).get ⟨idx + 1 + m,
        by simp at hBd ⊢; omega⟩ := fun m hm => by
      have hm1 := hLt (m + 1) (by simp; omega); simp only [List.getElem_cons_succ] at hm1
      simpa [show idx + 1 + m = idx + (m + 1) by omega] using hm1
    rw [hdrop]; unfold prod13UV; simp only [hidx, ha, ↓reduceDIte, hzAt idx hidx a ha]
    let ats := a :: ts
    by_cases hltP : idx < prefSzs.length
    · simp only [hltP, ↓reduceIte]
      by_cases haP : a = tupPref.getD idx 0
      · have ha1 : 1 ≤ a := haP ▸ (hPrefOk idx hltP).1
        have hltKs : idx < ks.length := by simp at hS; omega
        have hpar : findParity a true (ord13 b' ((ks ++ [kd]).get ⟨idx, hidx⟩)) =
            parityAfter ord13 true (prefSzs.take (idx + 1)) (tupPref.take (idx + 1)) := by
          have htakeP : prefSzs.take (idx + 1) = prefSzs.take idx ++ [prefSzs[idx]'hltP] :=
              List.take_succ_eq_append_getElem hltP
          have htakeT : tupPref.take (idx + 1) = tupPref.take idx ++ [tupPref[idx]'(hLenP.symm ▸ hltP)] :=
            List.take_succ_eq_append_getElem (hLenP.symm ▸ hltP)
          have haT : tupPref[idx]'(hLenP.symm ▸ hltP) = a := by
            rw [haP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLenP.symm ▸ hltP), Option.getD_some]
          rw [htakeP, htakeT, haT, parityAfter_append_singleton ord13 true _ _ _ _ (by simp [hLenP]),
            ← hB' (by omega), List.get_eq_getElem, getElem_append3_left_eq hEq hltP]
        have hih := ih (idx + 1) (findParity a true (ord13 b' ((ks ++ [kd]).get ⟨idx, hidx⟩)))
          (by simp at hBd ⊢; omega) hLtTail (fun _ => hpar)
        have haNe0 : a ≠ 0 := by omega
        rw [hih, ite_eq_left haP]; simp only [haNe0, false_and, and_false, ↓reduceIte, mul_one, List.length_cons,
            pow_succ']
        have hidx1 : idx + 1 ≤ prefSzs.length := by omega
        have hsub : prefSzs.length - idx = (prefSzs.length - (idx + 1)) + 1 := by omega
        have hiff : ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
            (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                (idx + m - prefSzs.length - 1) 0)) ↔
            ((∀ m (hm : m < ts.length), idx + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD (idx + 1 + m) 0) ∧
            (∀ m (hm : m < ts.length), prefSzs.length < idx + 1 + m → ts[m]'hm = tupSuff.getD
                (idx + 1 + m - prefSzs.length - 1) 0)) := by
          constructor
          · rintro ⟨hp, hs⟩; refine ⟨fun m hm h => ?_, fun m hm h => ?_⟩
            · have h1 := hp (m + 1) (by simp [ats]; omega) (by omega); simp only [ats, List.getElem_cons_succ] at h1;
                simpa [show idx + 1 + m = idx + (m + 1) by omega] using h1
            · have h1 := hs (m + 1) (by simp [ats]; omega) (by omega); simp only [ats, List.getElem_cons_succ] at h1;
                simpa [show idx + 1 + m = idx + (m + 1) by omega] using h1
          · rintro ⟨hp, hs⟩; refine ⟨fun m hm h => ?_, fun m hm h => ?_⟩
            · cases m with
              | zero => simpa [ats] using haP
              | succ m' =>
                simpa [ats, List.getElem_cons_succ, show idx + (m' + 1) = idx + 1 + m' by omega] using
                  hp m' (by simp [ats] at hm; omega) (by omega)
            · cases m with
              | zero => omega
              | succ m' =>
                simpa [ats, List.getElem_cons_succ, show idx + (m' + 1) = idx + 1 + m' by omega] using
                  hs m' (by simp [ats] at hm; omega) (by omega)
        by_cases h1 : (∀ m (hm : m < ts.length), idx + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD (idx + 1 + m) 0)
            ∧
            (∀ m (hm : m < ts.length), prefSzs.length < idx + 1 + m → ts[m]'hm = tupSuff.getD
                (idx + 1 + m - prefSzs.length - 1) 0)
        · have h2 := hiff.mpr h1; simp only [ats, List.length_cons] at h2
          rw [ite_eq_left h1, ite_eq_left h2, dite_eq_left hidx1, dite_eq_left (show idx ≤ prefSzs.length by omega)]
          have hget : ats[prefSzs.length - idx]'(by simp [ats, hS] at hBd ⊢; omega) =
              ts[prefSzs.length - (idx + 1)]'(by simp [hS] at hBd ⊢; omega) := by
            simp [ats, hsub]
          dsimp only [ats] at hget; rw [← hget]; ring
        · have h2 : ¬ ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
              (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                  (idx + m - prefSzs.length - 1) 0)) :=
            fun h => h1 (hiff.mp h)
          simp only [ats, List.length_cons] at h2; rw [ite_eq_right h1, ite_eq_right h2]; ring
      · have hfail : ¬ ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
            (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                (idx + m - prefSzs.length - 1) 0)) :=
          fun h => haP (by have h0 := h.1 0 (by simp [ats]) hltP; simpa [ats] using h0)
        dsimp only [ats] at hfail; simp only [haP, ↓reduceIte, mul_zero, zero_mul, hfail]
    · by_cases heqP : idx = prefSzs.length
      · subst heqP; simp only [lt_irrefl, ↓reduceIte]
        have hbEq : b' = parityAfter ord13 true prefSzs tupPref := by
          have hb0 := hB' (le_refl _); rwa [List.take_length, List.take_of_length_le (by omega)] at hb0
        have hih := ih (prefSzs.length + 1) (findParity a true (ord13 b' ((ks ++ [kd]).get ⟨prefSzs.length, hidx⟩)))
          (by simp at hBd ⊢; omega) hLtTail (fun h => by omega)
        rw [hih]; simp only [show ¬ (prefSzs.length + 1 ≤ prefSzs.length) by omega, ↓reduceDIte, mul_one,
          le_refl, Nat.sub_self, List.getElem_cons_zero, List.length_cons, pow_succ', hbEq]
        have hsuffIff : (prefSzs.length < ks.length) ↔ suffSzs ≠ [] := by
          simp at hS; cases suffSzs <;> simp at hS ⊢ <;> omega
        have hiff : ((∀ m (hm : m < ats.length), prefSzs.length + m < prefSzs.length → ats[m]'hm = tupPref.getD
            (prefSzs.length + m) 0) ∧
            (∀ m (hm : m < ats.length), prefSzs.length < prefSzs.length + m → ats[m]'hm = tupSuff.getD
                (prefSzs.length + m - prefSzs.length - 1) 0)) ↔
            ((∀ m (hm : m < ts.length), prefSzs.length + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD
                (prefSzs.length + 1 + m) 0) ∧
            (∀ m (hm : m < ts.length), prefSzs.length < prefSzs.length + 1 + m → ts[m]'hm = tupSuff.getD
                (prefSzs.length + 1 + m - prefSzs.length - 1) 0)) := by
          constructor
          · rintro ⟨_, hs⟩; refine ⟨fun _ _ h => by omega, fun m hm h => ?_⟩
            have h1 := hs (m + 1) (by simp [ats]; omega) (by omega); simp only [ats, List.getElem_cons_succ] at h1
            simpa [show prefSzs.length + 1 + m = prefSzs.length + (m + 1) by omega] using h1
          · rintro ⟨_, hs⟩
            refine ⟨fun _ _ h => by omega, fun m hm h => ?_⟩
            cases m with
            | zero => omega
            | succ m' =>
              simpa [ats, List.getElem_cons_succ,
                show prefSzs.length + (m' + 1) = prefSzs.length + 1 + m' by omega] using
                hs m' (by simp [ats] at hm; omega) (by omega)
        by_cases h1 : (∀ m (hm : m < ts.length), prefSzs.length + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD
            (prefSzs.length + 1 + m) 0) ∧
            (∀ m (hm : m < ts.length), prefSzs.length < prefSzs.length + 1 + m → ts[m]'hm = tupSuff.getD
                (prefSzs.length + 1 + m - prefSzs.length - 1) 0)
        · have h2 := hiff.mpr h1; simp only [ats, List.length_cons] at h2
          rw [ite_eq_left h1, ite_eq_left h2]; simp only [hsuffIff]
          by_cases hs : suffSzs ≠ [] ∧ a = 0 ∧ parityAfter ord13 true prefSzs tupPref = false
          · rw [ite_eq_left hs, ite_eq_left hs]; ring
          · rw [ite_eq_right hs, ite_eq_right hs]; ring
        · have h2 : ¬ ((∀ m (hm : m < ats.length), prefSzs.length + m < prefSzs.length → ats[m]'hm = tupPref.getD
            (prefSzs.length + m) 0) ∧
              (∀ m (hm : m < ats.length), prefSzs.length < prefSzs.length + m → ats[m]'hm = tupSuff.getD
                  (prefSzs.length + m - prefSzs.length - 1) 0)) := fun h => h1 (hiff.mp h)
          simp only [ats, List.length_cons] at h2; rw [ite_eq_right h1, ite_eq_right h2]; ring
      · have hgtP : prefSzs.length < idx := by omega
        simp only [hltP, heqP, ↓reduceIte]
        by_cases haS : a = tupSuff.getD (idx - prefSzs.length - 1) 0
        · have hnotNeg : ¬ (idx < ks.length ∧ a = 0 ∧ b' = false) := fun ⟨hltK, ha0, _⟩ => by
            have hmS : idx - prefSzs.length - 1 < suffSzs.length := by omega
            have hmS1 : (idx - prefSzs.length - 1) + 1 < suffSzs.length := by simp at hS; omega
            have := (hSuffOk _ hmS).1 hmS1; omega
          have hih := ih (idx + 1) (findParity a true (ord13 b' ((ks ++ [kd]).get ⟨idx, hidx⟩)))
            (by simp at hBd ⊢; omega) hLtTail (fun h => by omega)
          rw [hih, ite_eq_left haS]; simp only [hnotNeg, ↓reduceIte, mul_one, show ¬ (idx + 1 ≤ prefSzs.length)
              by omega,
            show ¬ (idx ≤ prefSzs.length) by omega, ↓reduceDIte, List.length_cons, pow_succ']
          have hiff : ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
              (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                  (idx + m - prefSzs.length - 1) 0)) ↔
              ((∀ m (hm : m < ts.length), idx + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD (idx + 1 + m) 0) ∧
              (∀ m (hm : m < ts.length), prefSzs.length < idx + 1 + m → ts[m]'hm = tupSuff.getD
                  (idx + 1 + m - prefSzs.length - 1) 0)) := by
            constructor
            · rintro ⟨_, hs⟩; refine ⟨fun _ _ h => by omega, fun m hm h => ?_⟩
              have h1 := hs (m + 1) (by simp [ats]; omega) (by omega); simp only [ats, List.getElem_cons_succ] at h1
              simpa [show idx + 1 + m = idx + (m + 1) by omega] using h1
            · rintro ⟨_, hs⟩
              refine ⟨fun _ _ h => by omega, fun m hm h => ?_⟩
              cases m with
              | zero => simpa [ats] using haS
              | succ m' =>
                simpa [ats, List.getElem_cons_succ, show idx + (m' + 1) = idx + 1 + m' by omega] using
                  hs m' (by simp [ats] at hm; omega) (by omega)
          by_cases h1 : (∀ m (hm : m < ts.length), idx + 1 + m < prefSzs.length → ts[m]'hm = tupPref.getD (idx + 1 + m)
              0) ∧
              (∀ m (hm : m < ts.length), prefSzs.length < idx + 1 + m → ts[m]'hm = tupSuff.getD
                  (idx + 1 + m - prefSzs.length - 1) 0)
          · have h2 := hiff.mpr h1; simp only [ats, List.length_cons] at h2; rw [ite_eq_left h1, ite_eq_left h2]
          · have h2 : ¬ ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
                (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                    (idx + m - prefSzs.length - 1) 0)) := fun h => h1 (hiff.mp h)
            simp only [ats, List.length_cons] at h2; rw [ite_eq_right h1, ite_eq_right h2]; ring
        · have hfail : ¬ ((∀ m (hm : m < ats.length), idx + m < prefSzs.length → ats[m]'hm = tupPref.getD (idx + m) 0) ∧
              (∀ m (hm : m < ats.length), prefSzs.length < idx + m → ats[m]'hm = tupSuff.getD
                  (idx + m - prefSzs.length - 1) 0)) :=
            fun h => haS (by have h0 := h.2 0 (by simp [ats]) hgtP; simpa [ats] using h0)
          dsimp only [ats] at hfail; simp only [haS, ↓reduceIte, mul_zero, zero_mul, hfail]

private theorem podolskii13_slice_dom (ks : List Nat) (hks : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) (kd : Nat) (hkd : 3 ≤ kd)
    (hPos : 0 < (ks ++ [kd]).sum) {q : PolyExpr (2 * (ks ++ [kd]).sum)}
    (hqDeg : PolyExpr.HasDegBound q (ks ++ [kd]).length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups (ks ++ [kd]), t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (hqStrict : ∀ z, Is13UV ks kd z → (0 < PolyExpr.eval q z ↔ podolskii13Fn ks kd (x13OfUV ks kd z) = true))
    (prefSzs : List Nat) (k : Nat) (suffSzs : List Nat) (hEq : ks ++ [kd] = prefSzs ++ [k] ++ suffSzs)
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (hPrefOk : ∀ i (hi : i < prefSzs.length), 1 ≤ tupPref.getD i 0 ∧ tupPref.getD i 0 < prefSzs[i])
    (hSuffOk : ∀ i (hi : i < suffSzs.length), (i + 1 < suffSzs.length → 1 ≤ tupSuff.getD i 0) ∧ tupSuff.getD i 0 <
        suffSzs[i])
    (gBlock : Nat → ℤ) (hgNe : ∃ j0 < k, gBlock j0 ≠ 0)
    (hgOk : if suffSzs = [] then (∀ j < k, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1)
      else (∀ m < k, (∑ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * gBlock j.val) = -1 ∨
        (∑ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * gBlock j.val) = 1)) :
    let b := parityAfter ord13 true prefSzs tupPref
    let ordA := if suffSzs = [] then ordGT b kd else ord13 b k
    (0 < ∑ j ∈ Finset.range k, extractGroupCoeff (gtGroups (ks ++ [kd])) q
        (gtVarListFrom (ks ++ [kd]) hPos 0 (tupPref ++ [j] ++ tupSuff)) * gBlock j) ↔
      (match lastNonzeroVal (ordA.map fun a => (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * gBlock a) with
        | none => true | some v => decide (0 < v)) = true := by
  intro b ordA; let szs := ks ++ [kd]; let l := prefSzs.length
  have hszLen : szs.length = ks.length + 1 := by simp [szs]
  have hszSum : szs.sum = ks.sum + kd := by simp [szs]
  have hSlen : szs.length = l + 1 + suffSzs.length := by simp [szs, hEq, l]; omega
  let fSlice : Nat → Nat → ℤ := fun i j =>
    if i < l then (if j = tupPref.getD i 0 then 1 else 0)
    else if i = l then gBlock j else (if j = tupSuff.getD (i - l - 1) 0 then 1 else 0)
  let u : Fin szs.sum → ℤ := fun c => evalBlockFn szs 0 fSlice c.val
  let z : Fin (2 * szs.sum) → ℤ := fun c =>
    if hc : c.val < szs.sum then u ⟨c.val, hc⟩ else if u ⟨c.val - szs.sum, by omega⟩ = 0 then 1 else 0
  have hzAt : ∀ i (hi : i < szs.length) a (ha : a < szs[i]'hi),
      z ⟨blockOffset szs i + a, by have := blockOffset_add_lt szs i hi a ha; omega⟩ = fSlice i a := fun i hi a ha => by
    have hlt := blockOffset_add_lt szs i hi a ha
    dsimp only [z]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; simpa [u] using evalBlockFn_eq szs 0 i a fSlice hi ha
  have his : Is13UV ks kd z := by
    refine ⟨fun c => ?_, fun r => ?_⟩
    · by_cases hc : c.val < ks.sum
      · let p := locateBlock ks 0 c.val; have hsp := locateBlock_spec ks 0 c.val hc
        have hi : p.1 < ks.length := by simpa using hsp.2.1
        have hm : p.2 < ks[p.1]'hi := hsp.2.2.1 hi
        have hEqVal : blockOffset ks p.1 + p.2 = c.val := by simpa using hsp.2.2.2
        have hEqC : c = ⟨blockOffset ks p.1 + p.2, by omega⟩ := Fin.ext hEqVal.symm
        rw [hEqC, x13OfUV_at_block ks kd z p.1 p.2 hi hm]
        have hsum : (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) *
            z ⟨blockOffset szs p.1 + j.val, by
              have := blockOffset_add_lt szs p.1 (by simp [szs]; omega) j.val
                  (by simp [szs, List.getElem_append_left hi]); omega⟩) =
            ∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) * fSlice p.1 j.val :=
          Finset.sum_congr rfl fun j _ => by
            rw [hzAt p.1 (by simp [szs]; omega) j.val (by simp [szs, List.getElem_append_left hi])]
        rw [hsum]; by_cases h1 : p.1 < l
        · let a0 := tupPref.getD p.1 0
          have ha0 : 1 ≤ a0 ∧ a0 < ks[p.1]'hi := by
            have := hPrefOk p.1 h1; rwa [← getElem_append3_left_eq hEq h1, List.getElem_append_left hi] at this
          rw [Finset.sum_eq_single ⟨a0, ha0.2⟩]
          · simp only [fSlice, h1, ↓reduceIte, a0, mul_one]; by_cases hlt : a0 = 0 ∨ p.2 < a0 <;> simp only
              [hlt, a0, ↓reduceIte] <;> decide
          · intro j _ hjne; have hjne' : j.val ≠ a0 := fun h => hjne (Fin.ext h)
            simp only [fSlice, h1, ↓reduceIte, a0, hjne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h2 : p.1 = l
          · have hSne : suffSzs ≠ [] := fun h0 => by simp [h0] at hSlen; omega
            have hkEq : ks[p.1]'hi = k := by
              have hmid := getElem_append3_mid_eq hEq; dsimp only [l] at h2
              have : szs[p.1]'(by simp [szs]; omega) = k := by simpa [szs, h2] using hmid
              simpa [szs, List.getElem_append_left hi] using this
            simp only [hSne, ↓reduceIte] at hgOk
            have hconv : (∑ j : Fin (ks[p.1]'hi), (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) * fSlice p.1 j.val)
                =
                ∑ j : Fin k, (if j.val = 0 ∨ p.2 < j.val then (1 : ℤ) else -1) * gBlock j.val := by
              have : ∀ j : Fin (ks[p.1]'hi), fSlice p.1 j.val = gBlock j.val := fun j => by simp [fSlice, h2]
              simp_rw [this]
              rw [Fin.sum_univ_eq_sum_range (fun j => (if j = 0 ∨ p.2 < j then (1 : ℤ) else -1) * gBlock j),
                Fin.sum_univ_eq_sum_range (fun j => (if j = 0 ∨ p.2 < j then (1 : ℤ) else -1) * gBlock j), hkEq]
            rw [hconv]; exact hgOk p.2 (hkEq ▸ hm)
          · have hmgt : p.1 - l - 1 < suffSzs.length := by omega
            let a0 := tupSuff.getD (p.1 - l - 1) 0
            have ha0 : a0 < ks[p.1]'hi := by
              have hsz := getElem_append3_right_idx hEq (by show prefSzs.length < p.1; omega) (by simp; omega)
              have := (hSuffOk _ hmgt).2; rwa [← hsz, List.getElem_append_left hi] at this
            rw [Finset.sum_eq_single ⟨a0, ha0⟩]
            · simp only [fSlice, h1, h2, ↓reduceIte, a0, mul_one]; by_cases hlt : a0 = 0 ∨ p.2 < a0 <;> simp
                only [hlt, a0, ↓reduceIte] <;> decide
            · intro j _ hjne; have hjne' : j.val ≠ a0 := fun h => hjne (Fin.ext h)
              simp only [fSlice, h1, h2, ↓reduceIte, a0, hjne', mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
      · have hLastVal : ∀ j (hj : j < kd), fSlice ks.length j = -1 ∨ fSlice ks.length j = 0 ∨ fSlice ks.length j = 1 :=
          fun j hj => by
            by_cases hs : suffSzs = []
            · have hlEq : ks.length = l := by simp [hs] at hSlen; omega
              have hkEq : k = kd := by
                have h1 := getElem_append3_mid_eq hEq; simp only [show prefSzs.length = ks.length from hlEq.symm] at h1
                simpa using h1.symm
              simp only [hs, ↓reduceIte] at hgOk; simpa [fSlice, hlEq, lt_irrefl] using hgOk j (hkEq ▸ hj)
            · have hlt : l < ks.length := by cases suffSzs <;> simp at hs hSlen; omega
              dsimp only [fSlice]; simp only [show ¬ (ks.length < l) by omega, show ks.length ≠ l by omega, ↓reduceIte]
              split_ifs <;> simp
        have hbo : blockOffset szs ks.length = ks.sum := by
          rw [show szs = ks ++ [kd] from rfl, blockOffset_append_left (le_refl _), blockOffset_len_eq_sum]
        have hzPair : ∀ (j : Nat) (hj : j < kd),
            z ⟨szs.sum + (ks.sum + j), by omega⟩ + z ⟨ks.sum + j, by omega⟩ = -1 ∨
            z ⟨szs.sum + (ks.sum + j), by omega⟩ + z ⟨ks.sum + j, by omega⟩ = 1 := fun j hj => by
          have hu : z ⟨ks.sum + j, by omega⟩ = fSlice ks.length j := by
            simpa [hbo] using hzAt ks.length (by omega) j (by simp [szs, hj])
          have hu' : u ⟨ks.sum + j, by omega⟩ = fSlice ks.length j := by
            simpa [z, show ks.sum + j < szs.sum by omega] using hu
          have hv : z ⟨szs.sum + (ks.sum + j), by omega⟩ = if fSlice ks.length j = 0 then 1 else 0 := by
            dsimp only [z]; simp only [show ¬ (szs.sum + (ks.sum + j) < szs.sum) by omega, ↓reduceDIte,
              show szs.sum + (ks.sum + j) - szs.sum = ks.sum + j by omega, hu']
          rw [hu, hv]; rcases hLastVal j hj with h | h | h <;> simp [h]
        have hzDiff : ∀ (j : Nat) (hj : j < kd),
            z ⟨szs.sum + (ks.sum + j), by omega⟩ - z ⟨ks.sum + j, by omega⟩ = -1 ∨
            z ⟨szs.sum + (ks.sum + j), by omega⟩ - z ⟨ks.sum + j, by omega⟩ = 1 := fun j hj => by
          have hu : z ⟨ks.sum + j, by omega⟩ = fSlice ks.length j := by
            simpa [hbo] using hzAt ks.length (by omega) j (by simp [szs, hj])
          have hu' : u ⟨ks.sum + j, by omega⟩ = fSlice ks.length j := by
            simpa [z, show ks.sum + j < szs.sum by omega] using hu
          have hv : z ⟨szs.sum + (ks.sum + j), by omega⟩ = if fSlice ks.length j = 0 then 1 else 0 := by
            dsimp only [z]; simp only [show ¬ (szs.sum + (ks.sum + j) < szs.sum) by omega, ↓reduceDIte,
              show szs.sum + (ks.sum + j) - szs.sum = ks.sum + j by omega, hu']
          rw [hu, hv]; rcases hLastVal j hj with h | h | h <;> simp [h]
        by_cases hc2 : c.val < ks.sum + kd
        · unfold x13OfUV; simp only [hc, hc2, ↓reduceDIte]; simpa [szs] using hzPair (c.val - ks.sum) (by omega)
        · unfold x13OfUV; simp only [hc, hc2, ↓reduceDIte]; simpa [szs] using hzDiff (c.val - ks.sum - kd) (by omega)
    · by_cases h1 : r.val < l
      · have hlt := (hPrefOk r.val h1).2
        have hltS : tupPref.getD r.val 0 < szs[r.val]'r.isLt := by rw [getElem_append3_left_eq hEq h1]; exact hlt
        exact ⟨tupPref.getD r.val 0,
            by simpa [List.get_eq_getElem] using hltS, by rw [hzAt r.val r.isLt _ hltS]; simp [fSlice, h1]⟩
      · by_cases h2 : r.val = l
        · obtain ⟨j0, hj0, hgj0⟩ := hgNe
          have hkEq : szs[r.val]'r.isLt = k := by
            have hmid := getElem_append3_mid_eq hEq; dsimp only [l] at h2; simpa [szs, h2] using hmid
          have hj0' : j0 < szs[r.val]'r.isLt := hkEq ▸ hj0
          exact ⟨j0,
              by simpa [List.get_eq_getElem] using hj0', by rw [hzAt r.val r.isLt j0 hj0']; simp [fSlice, h2, hgj0]⟩
        · have hmgt : r.val - l - 1 < suffSzs.length := by have := r.isLt; simp [szs] at this hSlen; omega
          have hsz := getElem_append3_right_idx hEq (by show prefSzs.length < r.val; omega) r.isLt
          have hltS : tupSuff.getD (r.val - l - 1) 0 < szs[r.val]'r.isLt := hsz ▸ (hSuffOk _ hmgt).2
          exact ⟨tupSuff.getD (r.val - l - 1) 0, by simpa [List.get_eq_getElem] using hltS,
            by rw [hzAt r.val r.isLt _ hltS]; simp [fSlice, h1, h2]⟩
  have heval : PolyExpr.eval q z = ∑ j ∈ Finset.range k, extractGroupCoeff (gtGroups szs) q
      (gtVarListFrom szs hPos 0 (tupPref ++ [j] ++ tupSuff)) * gBlock j :=
    gtGroups_slice_eval szs prefSzs k suffSzs hEq hPos hqDeg hqOdd tupPref tupSuff hLenP hLenS
      (fun i hi => (hPrefOk i hi).2) (fun i hi => (hSuffOk i hi).2) gBlock z fun i hi a ha => by
        have hlt := blockOffset_add_lt szs i hi a ha
        rw [show gtVar szs hPos i a = ⟨blockOffset szs i + a, by omega⟩ from
          Fin.ext (gtVar_val_of_lt szs hPos i a (by omega))]
        exact hzAt i hi a ha
  have hProd : ∀ (tup : List Nat) (hL : tup.length = szs.length)
      (hLt : ∀ m (hm : m < szs.length), tup[m]'(hL ▸ hm) < szs[m]),
      PolyExpr.eval (tuplePoly13From ks kd 0 true szs tup) (x13OfUV ks kd z) =
        if sliceMatch tupPref tupSuff tup = true then
          (2 : ℤ) ^ szs.length * ((if suffSzs ≠ [] ∧ tup[l]'(by omega) = 0 ∧ b = false then -1 else 1) *
            gBlock (tup[l]'(by omega))) else 0 := fun tup hL hLt => by
    rw [tuplePoly13From_eval_x13]
    have h0 := prod13UV_drop_eval ks kd z prefSzs suffSzs k hEq tupPref tupSuff hLenP hLenS hPrefOk hSuffOk gBlock
      (fun i hi a ha => hzAt i hi a (by simpa [List.get_eq_getElem] using ha))
      tup 0 true (by simp [hL, szs]) (fun m hm => by simpa [szs, List.get_eq_getElem] using hLt m (hL ▸ hm))
          (fun _ => rfl)
    simp only [List.drop_zero, Nat.zero_add, Nat.sub_zero, Nat.zero_le, ↓reduceDIte, hL] at h0
    rw [h0]; have hsm := sliceMatch_eq_true_iff tupPref tupSuff tup (by simp [hL, hSlen, hLenP, hLenS, l])
    have hcond : ((∀ m (hm : m < tup.length), m < prefSzs.length → tup[m]'hm = tupPref.getD m 0) ∧
        (∀ m (hm : m < tup.length), prefSzs.length < m → tup[m]'hm = tupSuff.getD (m - prefSzs.length - 1) 0)) ↔
        sliceMatch tupPref tupSuff tup = true := by
      rw [hsm]; constructor
      · rintro ⟨hp, hs⟩; refine ⟨List.ext_getElem (by simp [hL, hSlen, hLenP, l]; omega) fun m hm1 hm2 => ?_,
            List.ext_getElem (by simp [hL, hSlen, hLenP, hLenS, l]) fun m hm1 hm2 => ?_⟩
        · simp only [List.getElem_take]; rw [hp m (by omega) (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hm2, Option.getD_some]
        · simp only [List.getElem_drop]; rw [hs (tupPref.length + 1 + m) (by omega) (by omega),
            show tupPref.length + 1 + m - prefSzs.length - 1 = m by omega, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hm2, Option.getD_some]
      · rintro ⟨htk, hdr⟩; refine ⟨fun m hm hmp => ?_, fun m hm hms => ?_⟩
        · have h1 := congrArg (fun ll => ll[m]?) htk
          simp only [List.getElem?_take_of_lt (show m < tupPref.length by omega), List.getElem?_eq_getElem hm,
            List.getElem?_eq_getElem (show m < tupPref.length by omega)] at h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < tupPref.length by omega), Option.getD_some]
          exact Option.some.inj h1
        · have h1 := congrArg (fun ll => ll[m - prefSzs.length - 1]?) hdr
          have hmS : m - prefSzs.length - 1 < tupSuff.length := by omega
          simp only [List.getElem?_drop, show tupPref.length + 1 + (m - prefSzs.length - 1) = m by omega,
            List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hmS] at h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmS, Option.getD_some]
          exact Option.some.inj h1
    by_cases h1 : sliceMatch tupPref tupSuff tup = true
    · have h2 := hcond.mpr h1
      have h2' : (∀ m (hm : m < szs.length), m < prefSzs.length → tup[m]'(hL ▸ hm) = tupPref.getD m 0) ∧
          (∀ m (hm : m < szs.length), prefSzs.length < m → tup[m]'(hL ▸ hm) = tupSuff.getD (m - prefSzs.length - 1) 0)
              :=
        ⟨fun m hm => h2.1 m (hL ▸ hm), fun m hm => h2.2 m (hL ▸ hm)⟩
      rw [ite_eq_left h1, ite_eq_left h2']
    · have h2' : ¬ ((∀ m (hm : m < szs.length), m < prefSzs.length → tup[m]'(hL ▸ hm) = tupPref.getD m 0) ∧
          (∀ m (hm : m < szs.length), prefSzs.length < m → tup[m]'(hL ▸ hm) = tupSuff.getD (m - prefSzs.length - 1) 0))
              :=
        fun h => h1 (hcond.mp ⟨fun m hm => h.1 m (hL ▸ hm), fun m hm => h.2 m (hL ▸ hm)⟩)
      rw [ite_eq_right h1, ite_eq_right h2']
  -- Filter `buildAltTuples ord13` along slice
  have hfilt : (buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) true ks).filter (sliceMatch tupPref tupSuff) =
      ordA.map fun a => tupPref ++ [a] ++ tupSuff := by
    by_cases hs : suffSzs = []
    · subst hs
      have hBoth : ks = prefSzs ∧ kd = k := by simpa using hEq
      have hEqK : ks = prefSzs := hBoth.1; have hkEq : k = kd := hBoth.2.symm
      have hts : tupSuff = [] := List.eq_nil_of_length_eq_zero hLenS
      have hbase : ∀ (l' : List Nat) (b0 : Bool) (tp : List Nat), (∀ x ∈ l', 1 ≤ x) → tp.length = l'.length →
          (∀ i (hi : i < l'.length), tp.getD i 0 < l'[i]) →
          (buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) b0 l').filter (sliceMatch tp []) =
            (ordGT (parityAfter ord13 b0 l' tp) kd).map fun a => tp ++ [a] ++ [] := by
        intro l'; induction l' with
        | nil =>
          intro b0 tp _ htl _
          obtain rfl : tp = [] := List.eq_nil_of_length_eq_zero htl
          simp [buildAltTuples, parityAfter, List.filter_map, Function.comp_def, sliceMatch]
        | cons kp ls ih =>
          intro b0 tp hl htl hlt; cases tp with
          | nil => simp at htl
          | cons p ps =>
            have hpsL : ps.length = ls.length := by simpa using htl
            have hpLt : p < kp :=
                by have h0 := hlt 0 (by simp); simp only [List.getElem_cons_zero, List.getD_cons_zero] at h0; exact h0
            have hpOrd : p ∈ ord13 b0 kp := (mem_ord13_iff b0 kp (hl kp List.mem_cons_self) p).mpr hpLt
            unfold buildAltTuples; rw [List.filter_flatMap]
            rw [List.flatMap_congr (g := fun q : Nat × Bool => if q.1 = p then
                ((buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) q.2 ls).filter (sliceMatch ps [])).map (p :: ·)
                else []) fun q _ => by
              rw [List.filter_map]; by_cases hqp : q.1 = p
              · subst hqp; simp [show (sliceMatch (q.1 :: ps) [] ∘ fun x => q.1 :: x) = sliceMatch ps [] by
                  funext x; simp [sliceMatch]]
              · simp [show (sliceMatch (p :: ps) [] ∘ fun x => q.1 :: x) = fun _ => false by
                  funext x; simp [sliceMatch, hqp], hqp]]
            have hfm := flatMap_ite_eq p (findParity p true (ord13 b0 kp))
              (fun b2 => ((buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) b2 ls).filter
                (sliceMatch ps [])).map (p :: ·))
              (altStep true (ord13 b0 kp))
              (by rw [altStep_map_fst]; exact ord13_nodup b0 kp)
              ((mem_altStep_nodup (ord13_nodup b0 kp)).mpr ⟨hpOrd, rfl⟩)
            rw [hfm, ih _ ps (fun x hx => hl x (List.mem_cons_of_mem kp hx)) hpsL
              (fun i hi => by
                have h1 := hlt (i + 1) (by simp; omega)
                simp only [List.getElem_cons_succ, List.getD_cons_succ] at h1; exact h1), List.map_map]
            simp [parityAfter, Function.comp_def]
      rw [hEqK, hts]; simpa [ordA, b] using hbase prefSzs true tupPref
          (fun x hx => by have := hks x (hEqK.symm ▸ hx); omega) hLenP (fun i hi => (hPrefOk i hi).2)
    · have hSNe : suffSzs ≠ [] := hs; let suffK := suffSzs.dropLast; let kd' := suffSzs.getLast hSNe
      have hEqS : suffK ++ [kd'] = suffSzs := List.dropLast_append_getLast hSNe
      have hEqBoth : ks = prefSzs ++ [k] ++ suffK ∧ kd = kd' := by
        have h1 : ks ++ [kd] = (prefSzs ++ [k] ++ suffK) ++ [kd'] := by simpa [← hEqS, List.append_assoc] using hEq
        exact List.append_inj' h1 rfl |> fun ⟨ha, hb⟩ => ⟨ha, List.singleton_inj.mp hb⟩
      have hEqK : ks = prefSzs ++ [k] ++ suffK := hEqBoth.1
      have hkdEq : kd' = kd := hEqBoth.2.symm
      have hSmem : tupSuff ∈ buildAltTuples ord13 (fun b => (ordGT b kd).map ([·])) true suffK := by
        have hRNe : tupSuff ≠ [] := fun h0 => hSNe (List.eq_nil_of_length_eq_zero (by rw [← hLenS, h0]; rfl))
        have hEqR : tupSuff.dropLast ++ [tupSuff.getLast hRNe] = tupSuff := List.dropLast_append_getLast hRNe
        rw [← hEqR]
        refine buildAlt13_append_mem kd suffK true tupSuff.dropLast (tupSuff.getLast hRNe)
          (fun x hx => by have := hks x (by rw [hEqK]; simp [hx]); omega) (by simp [suffK, hLenS]) (fun m hm => ?_) ?_
        · have hmS : m < suffSzs.length := by rw [← hEqS]; simp; omega
          have h1 := (hSuffOk m hmS).2
          have hmT : m < tupSuff.length - 1 := by simp [suffK] at hm; omega
          rw [List.getElem_dropLast]
          simpa [List.getD_eq_getElem?_getD, show m < tupSuff.length by omega, ← hEqS, List.getElem_append_left hm]
              using h1
        · have hSpos : 0 < suffSzs.length := List.length_pos_of_ne_nil hSNe
          have hlast := (hSuffOk (suffSzs.length - 1) (by omega)).2
          have hget : tupSuff.getD (suffSzs.length - 1) 0 = tupSuff.getLast hRNe := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getLast_eq_getElem hRNe]; congr 1; omega
          have hszL : suffSzs[suffSzs.length - 1]'(by omega) = kd :=
            (List.getLast_eq_getElem hSNe).symm.trans hkdEq
          rwa [hget, hszL] at hlast
      have hbf := buildAltTuples_filter_slice ord13 (fun b => (ordGT b kd).map ([·])) ord13_nodup
        (fun b => (ordGT_nodup b kd).map fun _ _ h => List.singleton_inj.mp h)
        (fun b1 b2 k' a => by
          by_cases hk1 : 1 ≤ k'
          · rw [mem_ord13_iff b1 k' hk1, mem_ord13_iff b2 k' hk1]
          · simp [ord13, show k' = 0 by omega])
        (fun b1 b2 t => by simp [mem_ordGT_iff])
        prefSzs k suffK true tupPref tupSuff hLenP
        (fun i hi => (mem_ord13_iff _ _
          (by have := hks prefSzs[i] (by rw [hEqK]; simp [List.getElem_mem hi]); omega) _).mpr (hPrefOk i hi).2)
        hSmem
      rw [← hEqK] at hbf; simpa [ordA, hs, b] using hbf
  -- Collapse `domLastOpt` via `hfilt` + `hProd`
  have hdom : (match domLastOpt (x13OfUV ks kd z) (podolskii13Exprs ks kd) with | none => true | some v => decide (0 <
      v)) =
      (match lastNonzeroVal (ordA.map fun a => (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * gBlock a) with
        | none => true | some v => decide (0 < v)) := by
    unfold podolskii13Exprs
    rw [domLastOpt_filter_map_eq _ _ (sliceMatch tupPref tupSuff) _ fun tup ht hne => by
      obtain ⟨hL, hLt⟩ := buildAlt13_mem_bounds kd ks true tup (fun x hx => by have := hks x hx; omega) ht
      by_contra hf; have h0 := hProd tup hL (fun m hm => by simpa [List.get_eq_getElem] using hLt m hm)
      simp [hf] at h0; exact hne h0]
    rw [hfilt, List.map_map, domLastOpt_eq_lastNonzeroVal]
    let gS : Nat → ℤ := fun a => (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * gBlock a
    have hpos2 : (0 : ℤ) < (2 : ℤ) ^ szs.length := by positivity
    have hne : ∀ (l' : List Nat), lastNonzeroVal (l'.map fun a => (2 : ℤ) ^ szs.length * gS a) = none ↔
        lastNonzeroVal (l'.map gS) = none := fun l' => by
      induction l' with
      | nil => simp [lastNonzeroVal]
      | cons x l' ih' =>
        simp only [List.map_cons, lastNonzeroVal]
        cases hx1 : lastNonzeroVal (l'.map fun a => (2 : ℤ) ^ szs.length * gS a) <;>
          cases hx2 : lastNonzeroVal (l'.map gS)
        · simp [hpos2.ne']
        · exfalso; have := ih'.mp hx1; rw [hx2] at this; simp at this
        · exfalso; have := ih'.mpr hx2; rw [hx1] at this; simp at this
        · simp
    have hscale : ∀ (xs : List Nat),
        (match lastNonzeroVal (xs.map fun a => (2 : ℤ) ^ szs.length * gS a) with | none => true | some v => decide (0 <
            v)) =
        (match lastNonzeroVal (xs.map gS) with | none => true | some v => decide (0 < v)) := fun xs => by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.map_cons, lastNonzeroVal]
        cases h1 : lastNonzeroVal (xs.map fun a => (2 : ℤ) ^ szs.length * gS a) <;>
          cases h2 : lastNonzeroVal (xs.map gS)
        · by_cases hg : gS a = 0 <;> simp [hg, mul_pos_iff_of_pos_left hpos2, hpos2.ne']
        · exfalso; have := (hne xs).mp h1; rw [h2] at this; simp at this
        · exfalso; have := (hne xs).mpr h2; rw [h1] at this; simp at this
        · simpa [h1, h2] using ih
    rw [← hscale ordA]; congr 2
    refine List.map_congr_left fun a ha => ?_
    have haLt : a < k := by
      by_cases hs : suffSzs = []
      · have hkEq : k = kd := by
          have h1 : prefSzs ++ [k] = ks ++ [kd] := by simpa [hs] using hEq.symm
          have hL : prefSzs.length = ks.length := by have := congrArg List.length h1; simp at this; omega
          exact List.singleton_inj.mp (List.append_inj_right h1 hL)
        rw [hkEq]; simpa [ordA, hs, mem_ordGT_iff] using ha
      · have hk1 : 1 ≤ k := by
          have hmem : k ∈ ks ++ [kd] := by rw [hEq]; simp
          rcases List.mem_append.mp hmem with h1 | h2
          · have := hks k h1; omega
          · simp at h2; omega
        simpa [ordA, hs, mem_ord13_iff b k hk1] using ha
    let ta := tupPref ++ [a] ++ tupSuff
    have hLta : ta.length = szs.length := by simp [ta, hSlen, hLenP, hLenS, l]; omega
    have hLtTa := append3_lt_of_eq hEq tupPref tupSuff hLenP hLenS (fun i hi => (hPrefOk i hi).2)
        (fun i hi => (hSuffOk i hi).2) haLt
    have hsmTa : sliceMatch tupPref tupSuff ta = true := (sliceMatch_eq_true_iff tupPref tupSuff ta
        (by simp [ta, hLenP, hLenS]; omega)).mpr
      ⟨by simp [ta], by simp [ta, List.drop_append]⟩
    have hp := hProd ta hLta hLtTa
    simp only [hsmTa, ↓reduceIte, show ta[l]'(by simp [ta, hLenP, l]) = a by simp [ta, l, ← hLenP]] at hp
    simpa [Function.comp_def, gS, ta] using hp
  have hs := hqStrict z his; unfold podolskii13Fn at hs; rw [heval, hdom] at hs; exact hs

/-- **Podolskii '13 Improved `g_1 / g_0` Weight Lower Bound (`podolskii13_improved_weight_lb`):**
for odd prefix block sizes `ks` (`∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1`) and `3 ≤ kd`, every
degree-`(ks.length + 1)` PTF for `podolskii13Fn ks kd` on `{-1, +1}^{ks.sum + 2 * kd}` satisfies
`(2 ^ (kd - 2)) ^ (ks.map (· - 1)).prod ≤ (2 * max13K ks) ^ (ks.length + 1) * p.weight`. -/
theorem podolskii13_improved_weight_lb (ks : List Nat) (hks : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1)
    (kd : Nat) (hkd : 3 ≤ kd) {p : PolyExpr (ks.sum + 2 * kd)}
    (hp : IsPTF (ks.length + 1) IsPmOneVec (podolskii13Fn ks kd) p) :
    (2 : ℤ) ^ ((kd - 2) * (ks.map (· - 1)).prod) ≤ (2 * max13K ks : ℤ) ^ (ks.length + 1) * p.weight := by
  let szs := ks ++ [kd]; have hPos : 0 < szs.sum := by simp [szs]; omega
  let q0 := substPoly szs.length (sub13 ks kd) p
  have hq0Deg : PolyExpr.HasDegBound q0 szs.length := substPoly_hasDegBound szs.length (sub13 ks kd)
      (by simpa [szs] using hp.1)
  have hq0W : q0.weight ≤ (2 * max13K ks) ^ szs.length * p.weight :=
    substPoly_weight_le szs.length (2 * max13K ks) (by have : 2 ≤ max13K ks := le_max_left 2 _; omega)
      (sub13 ks kd) (sub13_weight ks kd) (by simpa [szs] using hp.1)
  have hq0Sign : ∀ z, Is13UV ks kd z → (0 ≤ PolyExpr.eval q0 z ↔ podolskii13Fn ks kd (x13OfUV ks kd z) = true) :=
    fun z hz => by
      have hev := substPoly_eval szs.length (sub13 ks kd) (by simpa [szs] using hp.1) (x13OfUV ks kd z) z (sub13_eval ks
          kd z)
      have hpos2 : (0 : ℤ) < (2 : ℤ) ^ szs.length := by positivity
      rw [show PolyExpr.eval q0 z = (2 : ℤ) ^ szs.length * PolyExpr.eval p (x13OfUV ks kd z) from hev]
      exact (mul_nonneg_iff_of_pos_left hpos2).trans (hp.2 _ hz.1)
  have hgsCons : gtGroups szs = gtGroupAt szs 0 :: (List.range' 1 ks.length).map (gtGroupAt szs) := by
    have : List.range szs.length = 0 :: List.range' 1 ks.length := by
      simp [szs, List.range_eq_range', List.range'_succ]
    simp [gtGroups, this]
  have hsp := filterGroupsOdd_strict_spec (gtGroupAt szs 0) ((List.range' 1 ks.length).map (gtGroupAt szs))
    (Is13UV ks kd) (fun z => podolskii13Fn ks kd (x13OfUV ks kd z)) q0
    (fun T hT z hz => by
      rw [← hgsCons] at hT; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
      exact is13UV_flipSign ks kd ⟨i, List.mem_range.mp hi⟩ hz)
    (fun T hT z hz => by
      rw [← hgsCons] at hT; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
      exact podolskii13Fn_flipSign ks hks kd hkd ⟨i, List.mem_range.mp hi⟩ hz)
    hq0Deg hq0Sign
  rw [← hgsCons] at hsp; let q := filterGroupsOdd (gtGroups szs) q0
  let w : List Nat → ℤ := fun tup => extractGroupCoeff (gtGroups szs) q (gtVarListFrom szs hPos 0 tup)
  let cH : Bool → Nat → Nat := fun b k => if b then 1 else k - 1
  let cL : Bool → Nat → Nat := fun b k => if b then k - 1 else 1
  let lS : Bool → Nat := fun b => if b then 0 else kd - 1
  let lE : Bool → Nat := fun b => if b then kd - 1 else 0
  have hLastBnd := fun (pref : List Nat) (hLen : pref.length = ks.length)
      (hOk : ∀ m (hm : m < ks.length), 1 ≤ pref.getD m 0 ∧ pref.getD m 0 < ks[m]) =>
    ord_slice_bounds kd (ordGT (parityAfter ord13 true ks pref) kd) (ordGT_nodup _ kd) (ordGT_length _ kd)
      (fun a ha => (mem_ordGT_iff _ _ _).mp ha) (fun j => w (pref ++ [j] ++ []))
      (fun g hgV hgN => by
        have hsd := podolskii13_slice_dom ks hks kd hkd hPos hsp.1 hsp.2.2.1 (fun z hz => (hsp.2.2.2 z hz).1)
          ks kd [] (by simp) pref [] hLen rfl hOk (fun _ hm => by simp at hm) g hgN (by simpa using hgV)
        convert hsd using 0; simp [w, q, szs]; rfl)
  have hBase : ∀ prefSzs pref, prefSzs = ks → pref.length = prefSzs.length →
      (∀ m (hm : m < prefSzs.length), 1 ≤ pref.getD m 0 ∧ pref.getD m 0 < prefSzs[m]) →
      let b := parityAfter ord13 true prefSzs pref
      ((2 ^ (kd - 2) : Nat) : ℤ) * w (pref ++ [lS b]) ≤ w (pref ++ [lE b]) := by
    intro prefSzs pref hEqK hLen hOk b; subst prefSzs
    have hbnd := (hLastBnd pref hLen hOk).2.2 (by omega)
    obtain ⟨x0, xs, hx, hx0, hLast, hLenO⟩ := ordGT_head_eq b kd (by omega); let ol := ordGT b kd
    have hGet0 : ol[0]'(by simp [ol, ordGT_length]; omega) = lS b := by simp [ol, hx, hx0, lS]
    have hGetLast : ol[kd - 1]'(by simp [ol, ordGT_length]; omega) = lE b := by
      have hg := List.getLast_eq_getElem (l := x0 :: xs) (by simp); simp only [List.length_cons] at hLenO hg
      rw [show ol[kd - 1]'(by simp [ol, ordGT_length]; omega) = (x0 :: xs).getLast (by simp) by
        simp [ol, hx, hg, show xs.length = kd - 1 by omega], hLast]
    change (2 : ℤ) ^ (kd - 2) * w (pref ++ [ol[0]'(by simp [ol, ordGT_length]; omega)] ++ []) ≤
      w (pref ++ [ol[kd - 1]'(by simp [ol, ordGT_length]; omega)] ++ []) at hbnd
    rw [hGet0, hGetLast] at hbnd; simpa [lS, lE] using hbnd
  have hMono : ∀ prefSzs pref k suffSzs rest, prefSzs ++ [k] ++ suffSzs = ks ++ [kd] →
      pref.length = prefSzs.length → (∀ m (hm : m < prefSzs.length), 1 ≤ pref.getD m 0 ∧ pref.getD m 0 < prefSzs[m]) →
      (3 ≤ k ∧ k % 2 = 1) → rest.length = suffSzs.length →
      (∀ m (hm : m < suffSzs.length), (m + 1 < suffSzs.length → 1 ≤ rest.getD m 0) ∧ rest.getD m 0 < suffSzs[m]) →
      (rest.getLast? = some (lS true) ∨ rest.getLast? = some (lS false)) →
      let b := parityAfter ord13 true prefSzs pref
      ∀ i (hi : i + 1 < (chain13 b k).length),
        w (pref ++ [(chain13 b k).get ⟨i, by omega⟩] ++ rest) ≤
          w (pref ++ [(chain13 b k).get ⟨i + 1, hi⟩] ++ rest) := by
    intro prefSzs pref k suffSzs rest hEqKs hLP hP hk hLS hS hLast b i hi
    have hSNe : suffSzs ≠ [] := fun hs => by subst hs; cases rest <;> simp at hLast hLS
    have hSlice := fun (g : Nat → ℤ) (hgN : ∃ j0 < k, g j0 ≠ 0)
        (hgOk : ∀ m < k, (∑ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * g j.val) = -1 ∨
          (∑ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * g j.val) = 1) =>
      podolskii13_slice_dom ks hks kd hkd hPos hsp.1 hsp.2.2.1 (fun z hz => (hsp.2.2.2 z hz).1)
        prefSzs k suffSzs hEqKs.symm pref rest hLP hLS hP hS g hgN (by simpa [hSNe] using hgOk)
    -- Vector 1: `e_0` (`allOnes`) and `-e_0` (`allZeros`) give `b = true → 1 ≤ w_0`, `b = false → w_0 ≤ -1`
    have hw0 : (b = true → 1 ≤ w (pref ++ [0] ++ rest)) ∧ (b = false → w (pref ++ [0] ++ rest) ≤ -1) := by
      have he0 : ∀ s : ℤ, (s = 1 ∨ s = -1) →
          (0 < w (pref ++ [0] ++ rest) * s ↔ (decide (0 < (if b = false then -1 else 1) * s)) = true) := fun s hs => by
        let g : Nat → ℤ := fun j => if j = 0 then s else 0
        have hsd := hSlice g ⟨0, by omega, by rcases hs with rfl | rfl <;> simp [g]⟩ fun m _ => by
          rw [Finset.sum_eq_single ⟨0, by omega⟩
            (fun j _ hj => by have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [g, hj'])
            (fun h => absurd (Finset.mem_univ _) h)]
          rcases hs with rfl | rfl <;> simp [g]
        have hL : (∑ j ∈ Finset.range k, w (pref ++ [j] ++ rest) * g j) = w (pref ++ [0] ++ rest) * s := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [g, hj])
              (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
          simp [g]
        have hR : lastNonzeroVal ((ord13 b k).map fun a => (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * g a) =
            some ((if b = false then -1 else 1) * s) := by
          let o := ord13 b k
          have h0 := lastNonzeroVal_getElem_eq (fun a => (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * g a)
            o 0 (by simp [o, ord13])
            (by simp [o, ord13, hSNe, g]; rcases hs with rfl | rfl <;> cases b <;> decide)
            (fun m hm hm0 => by
              have hne : o[m]'hm ≠ 0 := by
                have hinj := List.nodup_iff_injective_getElem.mp (ord13_nodup b k)
                intro heq
                have hfin : (⟨m, hm⟩ : Fin o.length) = ⟨0, by simp [o, ord13]⟩ := hinj (by simpa [o, ord13] using heq)
                have := congrArg Fin.val hfin; simp at this; omega
              simp [g, hne])
          simpa [o, ord13, hSNe, g] using h0
        change (0 < ∑ j ∈ Finset.range k, w (pref ++ [j] ++ rest) * g j) ↔
          (match lastNonzeroVal ((if suffSzs = [] then ordGT b kd else ord13 b k).map fun a =>
            (if suffSzs ≠ [] ∧ a = 0 ∧ b = false then -1 else 1) * g a) with | none => true | some v => decide (0 <
                v)) = true at hsd
        simp only [hSNe, ↓reduceIte, hL, hR] at hsd; exact hsd
      constructor
      · intro hb; have h1 := (he0 1 (Or.inl rfl)).mpr (by simp [hb]); omega
      · intro hb; have h1 := (he0 (-1) (Or.inr rfl)).mpr (by simp [hb]); omega
    -- Vector 2: `bumpVec a` (`1 ≤ a ≤ k - 2`) gives `b = true → w_a < w_{a+1}`, `b = false → w_{a+1} < w_a`
    have hstep : ∀ a, 1 ≤ a → a + 1 < k →
        (b = true → w (pref ++ [a] ++ rest) < w (pref ++ [a + 1] ++ rest)) ∧
        (b = false → w (pref ++ [a + 1] ++ rest) < w (pref ++ [a] ++ rest)) := fun a ha1 ha2 => by
      let g : Nat → ℤ := fun j => if j = 0 then 1 else if j = a then 1 else if j = a + 1 then -1 else 0
      have hsd := hSlice g ⟨0, by omega, by simp [g]⟩ fun m hm => by
        have hsum : (∑ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * g j.val) =
            (1 : ℤ) + (if m < a then 1 else -1) - (if m < a + 1 then 1 else -1) := by
          have hfin : ∀ j : Fin k, (if j.val = 0 ∨ m < j.val then (1 : ℤ) else -1) * g j.val =
              (if j = ⟨0, by omega⟩ then (1 : ℤ) else 0) +
              (if j = ⟨a, by omega⟩ then (if m < a then 1 else -1) else 0) +
              (if j = ⟨a + 1, ha2⟩ then -(if m < a + 1 then 1 else -1) else 0) := fun j => by
            by_cases h0 : j = ⟨0, by omega⟩
            · subst h0; simp [g, show (0 : Nat) ≠ a by omega, Fin.ext_iff]
            · by_cases ha' : j = ⟨a, by omega⟩
              · subst ha'; simp [g, show a ≠ 0 by omega, Fin.ext_iff]
              · by_cases ha1' : j = ⟨a + 1, ha2⟩
                · subst ha1'; simp [g, Fin.ext_iff]
                · simp [g, h0, ha', ha1', show j.val ≠ 0 from fun h => h0 (Fin.ext h),
                    show j.val ≠ a from fun h => ha' (Fin.ext h), show j.val ≠ a + 1 from fun h => ha1' (Fin.ext h)]
          rw [Finset.sum_congr rfl fun j _ => hfin j, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [sub_eq_add_neg]
        rw [hsum]; by_cases h1 : m < a <;> by_cases h2 : m < a + 1 <;> simp [h1, h2]; omega
      have hL : (∑ j ∈ Finset.range k, w (pref ++ [j] ++ rest) * g j) =
          w (pref ++ [0] ++ rest) + w (pref ++ [a] ++ rest) - w (pref ++ [a + 1] ++ rest) := by
        have hfin : ∀ j ∈ Finset.range k, w (pref ++ [j] ++ rest) * g j =
            (if j = 0 then w (pref ++ [0] ++ rest) else 0) +
            (if j = a then w (pref ++ [a] ++ rest) else 0) +
            (if j = a + 1 then -w (pref ++ [a + 1] ++ rest) else 0) := fun j _ => by
          by_cases h0 : j = 0
          · rw [h0]; simp [g, show (0 : Nat) ≠ a by omega]
          · by_cases ha' : j = a
            · rw [ha']; simp [g, show a ≠ 0 by omega]
            · by_cases ha1' : j = a + 1
              · rw [ha1']; simp [g]
              · simp [g, h0, ha', ha1']
        rw [Finset.sum_congr rfl hfin, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.mem_range, show 0 < k by omega, show a < k by omega, ha2, sub_eq_add_neg]
      change (0 < ∑ j ∈ Finset.range k, w (pref ++ [j] ++ rest) * g j) ↔
        (match lastNonzeroVal ((if suffSzs = [] then ordGT b kd else ord13 b k).map fun x =>
          (if suffSzs ≠ [] ∧ x = 0 ∧ b = false then -1 else 1) * g x) with | none => true | some v => decide (0 <
              v)) = true at hsd
      rw [hL] at hsd
      constructor
      · intro hb
        have hR : lastNonzeroVal ((ord13 true k).map
            fun x => (if suffSzs ≠ [] ∧ x = 0 ∧ true = false then -1 else 1) * g x) =
            some (-1) := by
          let o := ord13 true k
          have hvalAt : o[a + 1]'(by simp [o, ord13]; omega) = a + 1 := by
            simp [o, ord13, List.getElem_range']; omega
          have h0 := lastNonzeroVal_getElem_eq (fun x => (if suffSzs ≠ [] ∧ x = 0 ∧ true = false then -1 else 1) * g x)
            o (a + 1) (by simp [o, ord13]; omega)
            (by rw [hvalAt]; simp [g])
            (fun m hm hmgt => by
              have hval : o[m]'hm = m := by
                cases m with | zero => omega | succ m' => simp [o, ord13, List.getElem_range']; omega
              rw [hval]; simp [g, show m ≠ 0 by omega, show m ≠ a by omega, show m ≠ a + 1 by omega])
          simpa [hvalAt, g] using h0
        have hlt0 : ¬ (0 < w (pref ++ [0] ++ rest) + w (pref ++ [a] ++ rest) - w (pref ++ [a + 1] ++ rest)) := by
          rw [hb] at hsd; simp only [hSNe, ↓reduceIte, hR] at hsd; rw [hsd]; decide
        have := hw0.1 hb; omega
      · intro hb
        have hR : lastNonzeroVal ((ord13 false k).map
            fun x => (if suffSzs ≠ [] ∧ x = 0 ∧ false = false then -1 else 1) * g x) =
            some 1 := by
          let o := ord13 false k
          have hvalAt : o[k - a]'(by simp [o, ord13]; omega) = a := by
            have he : o[k - a]'(by simp [o, ord13]; omega) = o[(k - 1 - a) + 1]'(by simp [o, ord13]; omega) :=
                by congr 1; omega
            rw [he]; simp [o, ord13, List.getElem_reverse, List.getElem_range']; omega
          have h0 := lastNonzeroVal_getElem_eq (fun x => (if suffSzs ≠ [] ∧ x = 0 ∧ false = false then -1 else 1) * g x)
            o (k - a) (by simp [o, ord13]; omega)
            (by rw [hvalAt]; simp [g, show a ≠ 0 by omega])
            (fun m hm hmgt => by
              have hmlt : m < k := by simp [o, ord13] at hm; omega
              have hval : o[m]'hm = k - m := by
                cases m with | zero
                    => omega | succ m' => simp [o, ord13, List.getElem_reverse, List.getElem_range']; omega
              rw [hval]; simp [g, show k - m ≠ 0 by omega, show k - m ≠ a by omega, show k - m ≠ a + 1 by omega])
          simpa [hvalAt, g, show a ≠ 0 by omega, show a ≠ a + 1 by omega] using h0
        have hgt0 : 0 < w (pref ++ [0] ++ rest) + w (pref ++ [a] ++ rest) - w (pref ++ [a + 1] ++ rest) := by
          rw [hb, ite_eq_right hSNe] at hsd; rw [hR] at hsd; exact hsd.mpr (by decide)
        have := hw0.2 hb; omega
    by_cases hb : b = true
    · have hlen : i + 1 < k - 1 := by simpa [chain13, hb] using hi
      have h1 : (chain13 b k).get ⟨i,
          by omega⟩ = i + 1 := by simp [List.get_eq_getElem, chain13, hb, List.getElem_range']; omega
      have h2 : (chain13 b k).get ⟨i + 1,
          hi⟩ = i + 2 := by simp [List.get_eq_getElem, chain13, hb, List.getElem_range']; omega
      have hst := (hstep (i + 1) (by omega) (by omega)).1 hb
      rw [h1, h2]; exact le_of_lt (by simpa [show i + 1 + 1 = i + 2 by omega] using hst)
    · have hb' : b = false := Bool.eq_false_iff.mpr hb
      have hlen : i + 1 < k - 1 := by simpa [chain13, hb'] using hi
      have hk3 : 3 ≤ k := hk.1
      have h1 : (chain13 b k).get ⟨i, by omega⟩ = k - 1 - i := by
        simp [List.get_eq_getElem, chain13, hb', List.getElem_reverse, List.getElem_range']; omega
      have h2 : (chain13 b k).get ⟨i + 1, hi⟩ = k - 2 - i := by
        simp [List.get_eq_getElem, chain13, hb', List.getElem_reverse, List.getElem_range']; omega
      have := (hstep (k - 2 - i) (by omega) (by omega)).2 hb'
      rw [h1, h2, show k - 1 - i = (k - 2 - i) + 1 by omega]; omega
  have hChain := altChainInduction (fun k => 3 ≤ k ∧ k % 2 = 1) 1 ord13 true chain13 cH cL lS lE (· - 1) false kd
    (2 ^ (kd - 2)) w ks (fun b _ => by cases b <;> rfl) (fun b => by cases b <;> rfl)
    (fun b k hk => by cases b <;> simp [cH] <;> omega) (fun b => by cases b <;> simp [lS] <;> omega)
    ord13_chain_spec hBase hMono ks [] [] (by simp) hks rfl (fun _ hm => by simp at hm)
  have hPrefSpec := altStartList_spec (fun k => 3 ≤ k ∧ k % 2 = 1) 1 cH false
    (fun b k hk => by cases b <;> simp [cH] <;> omega) ks hks true
  have hStartGe : (1 : ℤ) ≤ w (altFullStart cH lS false true ks) := by
    cases ks with
    | nil =>
      have hb1 := (hLastBnd (altStartList cH false true []) hPrefSpec.1 hPrefSpec.2).1 0 (by omega)
      simpa [altFullStart, altStartList, lS] using hb1
    | cons kh kt =>
      have hb1 := (hLastBnd (altStartList cH false true (kh :: kt)) hPrefSpec.1 hPrefSpec.2).1 (kd - 1) (by omega)
      simpa [altFullStart, lS] using hb1
  have hEndLe : w (altFullEnd cH cL lS lE false true ks) ≤ (q.weight : ℤ) := by
    have hsn := sum_natAbs_extractGroupCoeff_le (gtGroups szs) q
      [gtVarListFrom szs hPos 0 (altFullEnd cH cL lS lE false true ks)] (List.nodup_singleton _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsn
    exact le_trans Int.le_natAbs (Int.ofNat_le.mpr hsn)
  have hChain' : (2 : ℤ) ^ ((kd - 2) * (ks.map (· - 1)).prod) * w (altFullStart cH lS false true ks) ≤
      w (altFullEnd cH cL lS lE false true ks) := by
    dsimp only [parityAfter] at hChain; push_cast at hChain; rwa [← pow_mul] at hChain
  have hPowPos : (0 : ℤ) ≤ (2 : ℤ) ^ ((kd - 2) * (ks.map (· - 1)).prod) := by positivity
  have hWle : (q.weight : ℤ) ≤ (2 * max13K ks : ℤ) ^ (ks.length + 1) * p.weight := by
    have hle := le_trans hsp.2.1 hq0W; simpa [szs] using (Int.ofNat_le.mpr hle)
  nlinarith

/-- **Podolskii '13 `2^{Ω(2^{2n/5})}` Corollary (`podolskii13_exp_2n5_cor`):**
setting `k_i = 5` (`d - 1` blocks) and `kd = 3` on `n = 5d + 1` `{-1, +1}` variables gives
`2 ^ (2 ^ (2 * (d - 1))) ≤ 10 ^ d * p.weight` for every `d`-PTF computing `podolskii13Fn`. -/
theorem podolskii13_exp_2n5_cor (d : Nat) (hd : 1 ≤ d)
    {p : PolyExpr ((List.replicate (d - 1) 5).sum + 2 * 3)}
    (hp : IsPTF d IsPmOneVec (podolskii13Fn (List.replicate (d - 1) 5) 3) p) :
    (2 : ℤ) ^ (2 ^ (2 * (d - 1))) ≤ (10 : ℤ) ^ d * p.weight := by
  have hks : ∀ k ∈ List.replicate (d - 1) 5, 3 ≤ k ∧ k % 2 = 1 := fun k hk => by
    rcases (List.mem_replicate.mp hk).2; decide
  have hdEq : (List.replicate (d - 1) 5).length + 1 = d := by simp; omega
  have hp' : IsPTF ((List.replicate (d - 1) 5).length + 1) IsPmOneVec
      (podolskii13Fn (List.replicate (d - 1) 5) 3) p := by rwa [hdEq]
  have hlb := podolskii13_improved_weight_lb (List.replicate (d - 1) 5) hks 3 (le_refl 3) hp'
  have hmax : max13K (List.replicate (d - 1) 5) ≤ 5 := by
    unfold max13K; refine max_le (by decide) ?_
    have hf : ∀ (m a : Nat), a ≤ 5 → (List.replicate m 5).foldl max a ≤ 5 := fun m => by
      induction m with | zero => intro a ha; exact ha | succ m ih => intro a ha; exact ih _ (max_le ha (le_refl 5))
    exact hf _ 0 (by decide)
  have hprod : ((List.replicate (d - 1) 5).map (· - 1)).prod = 2 ^ (2 * (d - 1)) := by
    rw [List.map_replicate, List.prod_replicate, show 5 - 1 = 2 ^ 2 by rfl, ← pow_mul]
  rw [hdEq, hprod, show 3 - 2 = 1 by rfl, one_mul] at hlb
  exact le_trans hlb (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by norm_cast; omega) d) (by positivity))

/-- **Podolskii '13 High-Degree (`d ≤ (1 - ε) n`) Corollary (`podolskii13_high_deg_cor`):**
combining `podolskii13_exp_2n5_cor` with `podolskii13_degree_padding` proves that for every
`1 ≤ d₀` and padding `c : Nat`, every `(d₀ + c)`-PTF on `n = 5 * d₀ + 1 + c` variables computing
`padXorFn (podolskii13Fn (List.replicate (d₀ - 1) 5) 3) c` requires weight
`2 ^ (2 ^ (2 * (d₀ - 1))) ≤ 10 ^ d₀ * 2 ^ c * p.weight` (doubly exponential for all `d ≤ (1 - ε) n`). -/
theorem podolskii13_high_deg_cor (d₀ c : Nat) (hd : 1 ≤ d₀)
    {p : PolyExpr (((List.replicate (d₀ - 1) 5).sum + 2 * 3) + c)}
    (hp : IsPTF (d₀ + c) IsPmOneVec (padXorFn (podolskii13Fn (List.replicate (d₀ - 1) 5) 3) c) p) :
    (2 : ℤ) ^ (2 ^ (2 * (d₀ - 1))) ≤ (10 : ℤ) ^ d₀ * (2 : ℤ) ^ c * p.weight := by
  obtain ⟨q, hq, hqW⟩ := podolskii13_degree_padding (podolskii13Fn (List.replicate (d₀ - 1) 5) 3) hp
  have hlb := podolskii13_exp_2n5_cor d₀ hd hq
  have hW : (q.weight : ℤ) ≤ (2 : ℤ) ^ c * p.weight := by exact_mod_cast hqW
  calc (2 : ℤ) ^ (2 ^ (2 * (d₀ - 1))) ≤ (10 : ℤ) ^ d₀ * q.weight := hlb
    _ ≤ (10 : ℤ) ^ d₀ * ((2 : ℤ) ^ c * p.weight) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (10 : ℤ) ^ d₀ * (2 : ℤ) ^ c * p.weight := by ring

/-! ## Section 6: Concrete Finite Witnesses (`decide`) -/

/-- Decidable witness checking `ordGT` alternating ordering at `k = 4`. -/
theorem ordGT_k4_witness : ordGT true 4 = [0, 1, 2, 3] ∧ ordGT false 4 = [3, 2, 1, 0] := by decide

/-- Decidable witness checking `ord13` and `chain13` at `k = 5` (Podolskii '13 optimal block size). -/
theorem ord13_k5_witness : ord13 true 5 = [0, 1, 2, 3, 4] ∧ ord13 false 5 = [0, 4, 3, 2, 1] ∧
    chain13 true 5 = [1, 2, 3, 4] ∧ chain13 false 5 = [4, 3, 2, 1] := by decide

/-- Decidable witness checking Podolskii '13 `k = 5` linear-form telescoping on `{-1, +1}^5`:
for every `x ∈ {-1, +1}^5` and every coordinate `m ∈ {0..4}`,
`2 * x_m = (x_0 + x_4) - ∑_{j=1}^m (x_{j-1} - x_j) + ∑_{j=m+1}^4 (x_{j-1} - x_j)`. -/
theorem g1g0_telescoping_k5_witness :
    ∀ x0 x1 x2 x3 x4 : Fin 2,
      let v : Fin 5 → ℤ := ![if x0 = 0 then -1 else 1, if x1 = 0 then -1 else 1,
        if x2 = 0 then -1 else 1, if x3 = 0 then -1 else 1, if x4 = 0 then -1 else 1]
      let L : Fin 5 → ℤ := ![v 0 + v 4, v 0 - v 1, v 1 - v 2, v 2 - v 3, v 3 - v 4]
      (∀ m : Fin 5, 2 * v m = ∑ j : Fin 5, (if j.val = 0 ∨ m.val < j.val then (1 : ℤ) else -1) * L j) := by
  decide

end PNP.Podolskii13ImprovedPTFWeightLB
