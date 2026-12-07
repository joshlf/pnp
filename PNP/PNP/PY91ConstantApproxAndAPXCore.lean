/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY91MaxSNPAndLReductionCore

/-!
# Papadimitriou–Yannakakis Theorem 1 (`MAX SNP ⊆ APX`), Tight Approximations, and Universal Reduction

This module proves the core approximation-algorithm and reducibility theorems of Papadimitriou and
Yannakakis (*J. Comput. Syst. Sci.* 43(3):425–440, 1991, `doi:10.1016/0022-0000(91)90023-x`):

1. **Method of Conditional Expectations & `MAX SNP₀ ⊆ APX` (`py91_maxSNP0_subset_APX`):**
   - Formulates a uniform constructive conditional-expectation engine (`localScore`, `condScore`)
     over bounded-arity local Boolean predicates and `PolyTime`-computable finite enumerations.
   - Proves `py91_maxSNP0_subset_APX` unconditionally for EVERY `(sig : MaxSNPSig) (φ : QFForm sig)`:
     exact rational expectation `𝔼[val] ≥ 2^{-φ.numSAtoms} · OPT` derandomized into a deterministic
     `PolyTime` `2^{-φ.numSAtoms}`-approximation algorithm (`derandomizeMaxSNP0`).
2. **`MAX SNP` Closure & Exact Gap Sharpness (`py91_maxSNP_subset_APX`):**
   - Proves `py91_maxSNP_unit_subset_APX` (unit `(α ≤ 1, β ≤ 1)` closure) and the exact threshold
     theorem `py91_maxSNP_subset_APX` (`h.α * h.β * (1 - 2^{-h.φ.numSAtoms}) < 1`), alongside
     an explicit sharpness boundary witness (`py91_maxSNP_lred_gap_sharpness`) explaining why
     generic `L`-reduction pullbacks require the gap-contraction inequality when `(α, β)` are large.
3. **Concrete Tight Constant-Factor Approximations:**
   - Unconditional deterministic `PolyTime` algorithms achieving `7/8` on `MAX-E3SAT`
     (`py91_maxE3SAT_seven_eighths_approx`), `1/2` on general `MAX-3SAT` (`py91_max3SAT_half_approx`
     and `optVal_max3SAT_ge_half_clauses`), `1/2` on `MAX-2SAT` (`py91_max2SAT_half_approx`) and `3/4`
     on distinct-variable `MAX-E2SAT` (`py91_maxE2SAT_three_quarters_approx`), `1/2` on `MAX-CUT`
     (`py91_maxCut_half_approx`), and `1/(B + 1)` on `MAX-IS-B` (`py91_maxISB_approx`).
4. **Universal Reduction from `MAX SNP₀` to `MAX-3SAT` (`py91_maxSNP0_lReduces_to_max3sat`):**
   - Grounds every satisfiable first-order tuple `t < n ^ foArity` into its exact constant-size
     falsifying truth-table 3-CNF Tseitin gadget (`splitClause`, disjoint static auxiliary-variable
     blocks), proving `LReduction (maxSNP0Problem sig φ) max3SAT (2^(2*k) * max 1 k) 1` using
     `py91_maxSNP0_expectation_satCount` (`|SatTuples(G)| ≤ 2^k · OPT`).
-/

set_option autoImplicit false

namespace PNP.PY91

/-! ## Section 1: Conditional Expectation Engine and `MAX SNP₀ ⊆ APX` -/

/-- Bounded-width enumeration `allBoolLists (rFn e)` in `PolyTime` when `rFn e ≤ k` for fixed `k`. -/
def polyTime_allBoolListsPrefix {γ : Type} {cg : ValCodec γ} (rFn : γ → Nat)
    (hr : PolyTime cg codecNat rFn) :
    (k : Nat) → PolyTime cg (codecList (codecList codecBool))
      (fun e => if rFn e ≤ k then allBoolLists (rFn e) else [])
  | 0 =>
      let h := polyTime_ite (polyTime_eq hr (polyTime_const _ codecNat 0))
        (polyTime_const _ (codecList (codecList codecBool)) (allBoolLists 0))
        (polyTime_const _ (codecList (codecList codecBool)) [])
      ⟨h.prog, fun e => by rw [h.spec e]; congr 1; cases rFn e <;> simp⟩
  | k + 1 =>
      let h := polyTime_ite (polyTime_eq hr (polyTime_const _ codecNat (k + 1)))
        (polyTime_const _ (codecList (codecList codecBool)) (allBoolLists (k + 1)))
        (polyTime_allBoolListsPrefix rFn hr k)
      ⟨h.prog, fun e => by
        rw [h.spec e]; congr 1
        by_cases he : rFn e = k + 1
        · simp [he]
        · have hle : (rFn e ≤ k + 1) ↔ (rFn e ≤ k) := by omega
          simp [he, hle]⟩

/-- Constructive duplicate removal on `List Nat`, preserving order of first appearance. -/
def listDedupNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if decide (x ∈ acc) then acc else acc ++ [x]) []

private theorem listDedupNat_foldl_props (acc xs : List Nat) (hnd : acc.Nodup) :
    let res := xs.foldl (fun a x => if decide (x ∈ a) then a else a ++ [x]) acc
    res.Nodup ∧ (∀ y, y ∈ res ↔ y ∈ acc ∨ y ∈ xs) ∧ res.length ≤ acc.length + xs.length ∧
      Val.listSize (res.map codecNat.encode) ≤
        Val.listSize (acc.map codecNat.encode) + Val.listSize (xs.map codecNat.encode) := by
  induction xs generalizing acc with
  | nil => simp [hnd]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hx : x ∈ acc
      · simp only [hx, decide_true, ↓reduceIte]
        have ⟨h1, h2, h3, h4⟩ := ih acc hnd
        refine ⟨h1, fun y => ?_, by rw [List.length_cons]; omega, ?_⟩
        · rw [h2 y]; simp only [List.mem_cons]; constructor
          · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
          · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hx; exact Or.inr h
        · simp only [List.map_cons, Val.listSize]; omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnd' : (acc ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton x,
          fun a ha b hb => by simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx (h ▸ ha)⟩
        have ⟨h1, h2, h3, h4⟩ := ih (acc ++ [x]) hnd'
        refine ⟨h1, fun y => ?_,
          by simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢; omega, ?_⟩
        · rw [h2 y]; simp only [List.mem_append, List.mem_cons]; tauto
        · simp only [List.map_append, List.map_cons, List.map_nil, Val.listSize_append, Val.listSize] at h4 ⊢
          omega

/-- Deduplication preserves membership, yields `Nodup`, and never increases length. -/
theorem listDedupNat_spec (xs : List Nat) :
    (listDedupNat xs).Nodup ∧ (∀ y, y ∈ listDedupNat xs ↔ y ∈ xs) ∧
      (listDedupNat xs).length ≤ xs.length := by
  have ⟨h1, h2, h3, _⟩ := listDedupNat_foldl_props [] xs List.nodup_nil
  exact ⟨h1, fun y => by simpa [listDedupNat] using h2 y, by simpa [listDedupNat] using h3⟩

/-- `listDedupNat` is `PolyTime`-computable for any `PolyTime`-computable list function. -/
def polyTime_listDedupNat {γ : Type} {cg : ValCodec γ} {g : γ → List Nat}
    (hg : PolyTime cg (codecList codecNat) g) :
    PolyTime cg (codecList codecNat) (fun e => listDedupNat (g e)) :=
  let cIn := codecProd cg (codecProd (codecList codecNat) codecNat)
  let hacc := polyTime_fst (polyTime_snd (polyTime_id cIn))
  let hx := polyTime_snd (polyTime_snd (polyTime_id cIn))
  let hstep := polyTime_ite (polyTime_listMem hx hacc) hacc
    (polyTime_listAppend hacc (polyTime_listCons hx (polyTime_const _ (codecList codecNat) [])))
  let h := polyTime_listFoldExact 1 1 hg (polyTime_const cg (codecList codecNat) ([] : List Nat)) hstep
    fun e pref hpref => by
      have ⟨_, _, _, hsz⟩ := listDedupNat_foldl_props [] pref List.nodup_nil
      simp only [List.map_nil, Val.listSize, Nat.zero_add] at hsz
      rcases hpref with ⟨q, hq⟩
      have hp_le : Val.listSize (pref.map codecNat.encode) ≤ Val.listSize ((g e).map codecNat.encode) := by
        rw [← hq, List.map_append, Val.listSize_append]; exact Nat.le_add_right _ _
      dsimp only [codecList] at hp_le ⊢
      simp only [Val.size, Nat.one_mul, Nat.pow_one]
      omega
  ⟨h.prog, fun e => h.spec e⟩

/-- Flip coordinate `p` in a `List Bool`. -/
private def flipBoolAt (p : Nat) (bs : List Bool) : List Bool :=
  bs.set p (!(bs.getD p false))

private theorem flipBoolAt_length (p : Nat) (bs : List Bool) : (flipBoolAt p bs).length = bs.length := by
  simp [flipBoolAt]

private theorem flipBoolAt_getD_eq {p : Nat} {bs : List Bool} (hp : p < bs.length) :
    (flipBoolAt p bs).getD p false = !(bs.getD p false) := by
  simp [flipBoolAt, List.getD_eq_getElem?_getD, List.getElem?_set_self hp, List.getElem?_eq_getElem hp]

private theorem flipBoolAt_getD_ne {p q : Nat} (bs : List Bool) (hne : q ≠ p) :
    (flipBoolAt p bs).getD q false = bs.getD q false := by
  simp only [flipBoolAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

private theorem flipBoolAt_involutive {p : Nat} {bs : List Bool} (hp : p < bs.length) :
    flipBoolAt p (flipBoolAt p bs) = bs := by
  refine List.ext_getElem (by simp [flipBoolAt]) fun i hi1 hi2 => ?_
  have hi_eq : (flipBoolAt p (flipBoolAt p bs))[i] = (flipBoolAt p (flipBoolAt p bs)).getD i false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
  have hi_eq2 : bs[i] = bs.getD i false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
  rw [hi_eq, hi_eq2]
  by_cases hip : i = p
  · subst hip; rw [flipBoolAt_getD_eq (by simp [flipBoolAt, hp]), flipBoolAt_getD_eq hp]; simp
  · rw [flipBoolAt_getD_ne _ hip, flipBoolAt_getD_ne _ hip]

private theorem allBoolLists_nodup (N : Nat) : (allBoolLists N).Nodup := by
  induction N with
  | zero => simp [allBoolLists]
  | succ n ih =>
      simp only [allBoolLists]
      refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), fun a ha b hb hEq => ?_⟩
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      cases hEq

private theorem countP_allBoolLists_split_bit {N p : Nat} (hp : p < N)
    (P : List Bool → Bool) (hP : ∀ bs ∈ allBoolLists N, P (flipBoolAt p bs) = P bs) :
    (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = true)) =
      (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = false)) ∧
    2 * (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = true)) =
      (allBoolLists N).countP P := by
  have to_fin : ∀ Q : List Bool → Bool,
      (allBoolLists N).countP Q = ((allBoolLists N).toFinset.filter fun bs => Q bs = true).card := fun Q => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((allBoolLists_nodup N).filter _)]
    congr 1; ext a; simp
  have heq : (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = true)) =
      (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = false)) := by
    rw [to_fin, to_fin]
    refine Finset.card_bij (fun bs _ => flipBoolAt p bs) ?_ ?_ ?_
    · intro bs hbs
      simp only [Finset.mem_filter, List.mem_toFinset, Bool.and_eq_true, decide_eq_true_eq] at hbs ⊢
      have hlen : bs.length = N := mem_allBoolLists_iff.mp hbs.1
      refine ⟨mem_allBoolLists_iff.mpr (by simp [flipBoolAt, hlen]), ?_⟩
      rw [hP bs hbs.1, flipBoolAt_getD_eq (hlen ▸ hp), hbs.2.2]; simp [hbs.2.1]
    · intro b1 hb1 b2 hb2 hEq
      simp only [Finset.mem_filter, List.mem_toFinset] at hb1 hb2
      have h1 : b1.length = N := mem_allBoolLists_iff.mp hb1.1
      have h2 : b2.length = N := mem_allBoolLists_iff.mp hb2.1
      have hc := congrArg (flipBoolAt p) hEq
      rwa [flipBoolAt_involutive (h1 ▸ hp), flipBoolAt_involutive (h2 ▸ hp)] at hc
    · intro bs hbs
      simp only [Finset.mem_filter, List.mem_toFinset, Bool.and_eq_true, decide_eq_true_eq] at hbs
      have hlen : bs.length = N := mem_allBoolLists_iff.mp hbs.1
      refine ⟨flipBoolAt p bs, ?_, flipBoolAt_involutive (hlen ▸ hp)⟩
      simp only [Finset.mem_filter, List.mem_toFinset, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨mem_allBoolLists_iff.mpr (by simp [flipBoolAt, hlen]), ?_⟩
      rw [hP bs hbs.1, flipBoolAt_getD_eq (hlen ▸ hp), hbs.2.2]; simp [hbs.2.1]
  refine ⟨heq, ?_⟩
  have hsum : (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = true)) +
      (allBoolLists N).countP (fun bs => P bs && decide (bs.getD p false = false)) =
      (allBoolLists N).countP P := by
    clear heq to_fin
    generalize allBoolLists N = zs
    induction zs with
    | nil => simp
    | cons a xs ih =>
        have h1 := List.countP_cons (p := fun bs : List Bool => P bs && decide (bs.getD p false = true))
          (a := a) (l := xs)
        have h2 := List.countP_cons (p := fun bs : List Bool => P bs && decide (bs.getD p false = false))
          (a := a) (l := xs)
        have h3 := List.countP_cons (p := P) (a := a) (l := xs)
        rw [h1, h2, h3]
        cases hpa : P a <;> cases hga : a.getD p false
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.true_and]; rw [decide_eq_false (by decide), decide_true]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.true_and]; rw [decide_true, decide_eq_false (by decide)]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
  omega

/-- Exact restriction count: for any duplicate-free coordinate list `ps ⊆ [0..N-1]`, the number
of `bs ∈ allBoolLists N` restricting on `ps` to `vs` equals `2 ^ (N - ps.length)`. -/
theorem countP_allBoolLists_restrict (N : Nat) :
    ∀ (ps : List Nat), ps.Nodup → (∀ p ∈ ps, p < N) → ∀ (vs : List Bool), vs.length = ps.length →
      (allBoolLists N).countP (fun bs => decide (ps.map (fun p => bs.getD p false) = vs)) =
        2 ^ (N - ps.length) := by
  intro ps hnd hlt vs hvlen
  induction ps generalizing vs with
  | nil =>
      cases vs with
      | nil =>
          simp only [List.map_nil, decide_true, List.countP_true, List.length_nil, Nat.sub_zero]
          clear hnd hlt hvlen
          induction N with
          | zero => simp [allBoolLists]
          | succ n ih => simp [allBoolLists, ih, Nat.pow_succ]; omega
      | cons _ _ => simp at hvlen
  | cons p ps ih =>
      cases vs with
      | nil => simp at hvlen
      | cons v vs =>
          have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
          have hp_notin : p ∉ ps := (List.nodup_cons.mp hnd).1
          have hpN : p < N := hlt p List.mem_cons_self
          have hpsN : ∀ q ∈ ps, q < N := fun q hq => hlt q (List.mem_cons_of_mem p hq)
          have hps_le : ps.length + 1 ≤ N := by
            have hinj : (p :: ps).toFinset ⊆ Finset.range N := by
              intro q hq; simp only [Finset.mem_range, List.mem_toFinset] at hq ⊢; exact hlt q hq
            have hcard := Finset.card_le_card hinj
            rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
            simpa using hcard
          have hP_inv : ∀ bs ∈ allBoolLists N,
              decide (ps.map (fun q => (flipBoolAt p bs).getD q false) = vs) =
              decide (ps.map (fun q => bs.getD q false) = vs) := fun bs _ => by
            congr 1; exact congrArg (· = vs) (List.map_congr_left fun q hq =>
              flipBoolAt_getD_ne bs (fun heq => hp_notin (heq ▸ hq)))
          have ⟨heq_split, h2⟩ := countP_allBoolLists_split_bit hpN
            (fun bs => decide (ps.map (fun q => bs.getD q false) = vs)) hP_inv
          have hcomb : (allBoolLists N).countP
              (fun bs => decide (ps.map (fun q => bs.getD q false) = vs) &&
                decide (bs.getD p false = v)) =
              (allBoolLists N).countP
                (fun bs => decide ((p :: ps).map (fun q => bs.getD q false) = v :: vs)) := by
            congr 1; ext bs
            rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq]
            exact and_comm
          have hih := ih hnd_ps hpsN vs (by simpa using hvlen)
          have hpow_step : 2 ^ (N - ps.length) = 2 * 2 ^ (N - (p :: ps).length) := by
            have hexp : N - ps.length = (N - (p :: ps).length) + 1 := by simp; omega
            rw [hexp, Nat.pow_succ, Nat.mul_comm]
          cases v
          · rw [← hcomb, ← heq_split]
            have hlhs : 2 * (allBoolLists N).countP
                (fun bs => decide (ps.map (fun q => bs.getD q false) = vs) &&
                  decide (bs.getD p false = true)) = 2 * 2 ^ (N - (p :: ps).length) := by
              rw [h2, hih, hpow_step]
            omega
          · rw [← hcomb]
            have hlhs : 2 * (allBoolLists N).countP
                (fun bs => decide (ps.map (fun q => bs.getD q false) = vs) &&
                  decide (bs.getD p false = true)) = 2 * 2 ^ (N - (p :: ps).length) := by
              rw [h2, hih, hpow_step]
            omega

/-- Evaluate a prefix assignment extended by `vals` on free coordinates `free`. -/
def lookupPrefixAssign (pref : List Bool) (free : List Nat) (vals : List Bool) (c : Nat) : Bool :=
  if c < pref.length then pref.getD c false
  else (List.range free.length).any fun i => decide (free.getD i 0 = c) && vals.getD i false

private theorem lookupPrefixAssign_eq_append {m : Nat} {pref : List Bool} {free : List Nat}
    (hnd : free.Nodup) (hfree : ∀ c ∈ free, pref.length ≤ c ∧ c < m)
    {tail : List Bool} (htail : tail.length = m - pref.length)
    {c : Nat} (hc : c ∈ free ∨ c < pref.length ∨ m ≤ c) :
    lookupPrefixAssign pref free (free.map fun q => tail.getD (q - pref.length) false) c =
      (pref ++ tail).getD c false := by
  dsimp only [lookupPrefixAssign]
  split_ifs with hlt
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · have hge : pref.length ≤ c := Nat.le_of_not_lt hlt
    rcases hc with hmem | hc0 | hcm
    · rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
      have hlen : (pref ++ tail).length = m := by
        simp only [List.length_append, htail]; have ⟨h1, h2⟩ := hfree _ (List.getElem_mem hi); omega
      have hsub : free[i] - pref.length < tail.length := by
        have := (hfree _ (List.getElem_mem hi)).2; omega
      have h_any : ((List.range free.length).any fun j =>
          decide (free.getD j 0 = free[i]) &&
            (free.map fun q => tail.getD (q - pref.length) false).getD j false) =
          tail.getD (free[i] - pref.length) false := by
        cases hv : tail.getD (free[i] - pref.length) false
        · rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨j, hj, hcond⟩
          simp only [List.mem_range] at hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hfj : free.getD j 0 = free[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          rw [hfj] at hcond
          have heqj : j = i := hnd.getElem_inj_iff.mp hcond.1
          subst heqj
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at hcond
          simp only [Option.map_some, Option.getD_some] at hcond
          rw [hv] at hcond
          exact absurd hcond.2 (by decide)
        · rw [List.any_eq_true]
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
          exact hv
      rw [h_any, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge]
    · exact absurd hc0 hlt
    · have hnotin : c ∉ free := fun hm => absurd (hfree c hm).2 (Nat.not_lt.mpr hcm)
      have h_false : ((List.range free.length).any fun j =>
          decide (free.getD j 0 = c) &&
            (free.map fun q => tail.getD (q - pref.length) false).getD j false) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨j, hj, hcond⟩
        simp only [List.mem_range] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hfj : free.getD j 0 = free[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        rw [hfj] at hcond
        exact hnotin (hcond.1 ▸ List.getElem_mem hj)
      rw [h_false, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [htail]; omega)]; rfl

private theorem lookupPrefixAssign_nil_empty {free : List Nat} {vals : List Bool} {c : Nat}
    (hf : free = []) : lookupPrefixAssign [] free vals c = false := by
  subst hf; simp [lookupPrefixAssign]

/-- `PolyTime` computation of `lookupPrefixAssign pref free vals c`. -/
def polyTime_lookupPrefixAssign {γ : Type} {cg : ValCodec γ} (capC capD : Nat)
    {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool} {cFn : γ → Nat}
    (hpref : PolyTime cg (codecList codecBool) prefFn)
    (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hc : PolyTime cg codecNat cFn)
    (hfree_bound : ∀ e : γ, (freeFn e).length ≤ capC * ((cg.encode e).size + 1) ^ capD) :
    PolyTime cg codecBool (fun e => lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e) (cFn e)) :=
  let hlt := polyTime_natLt hc (polyTime_listLen hpref)
  let hget := polyTime_listGetD false hpref hc
  let hrange := polyTime_rangeBounded capC capD (polyTime_listLen hfree) hfree_bound
  let hbody := polyTime_boolAnd
    (polyTime_eq
      (polyTime_listGetD 0 (polyTime_comp hfree (polyTime_fst (polyTime_id (codecProd cg codecNat))))
        (polyTime_snd (polyTime_id _)))
      (polyTime_comp hc (polyTime_fst (polyTime_id _))))
    (polyTime_listGetD false (polyTime_comp hvals (polyTime_fst (polyTime_id _)))
      (polyTime_snd (polyTime_id _)))
  let hany := polyTime_listAny hrange hbody
  let h := polyTime_ite hlt hget hany
  ⟨h.prog, fun e => by simpa [lookupPrefixAssign] using h.spec e⟩

/-- Scaled conditional expectation (`× 2^k`) of a local Boolean predicate `evalFn` on `cells`. -/
def localScore (k m : Nat) (cells : List Nat) (evalFn : (Nat → Bool) → Bool) (pref : List Bool) : Nat :=
  let free := cells.filter fun c => decide (pref.length ≤ c && c < m)
  let hits := (allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)
  hits * 2 ^ (k - free.length)

private theorem localScore_eq_sum {k m : Nat} {cells : List Nat}
    (hnd : cells.Nodup) (hk : cells.length ≤ k) (hcm : ∀ c ∈ cells, c < m)
    (evalFn : (Nat → Bool) → Bool)
    (hloc : ∀ b₁ b₂, (∀ c ∈ cells, b₁ c = b₂ c) → evalFn b₁ = evalFn b₂)
    {pref : List Bool} (hp : pref.length ≤ m) :
    (allBoolLists (m - pref.length)).countP
        (fun tail => evalFn (fun c => (pref ++ tail).getD c false)) * 2 ^ k =
      localScore k m cells evalFn pref * 2 ^ (m - pref.length) := by
  let free := cells.filter fun c => decide (pref.length ≤ c && c < m)
  have hfree_nd : free.Nodup := hnd.filter _
  have hfree_sub : ∀ c ∈ free, pref.length ≤ c ∧ c < m := fun c hc => by
    have hf := (List.mem_filter.mp hc).2
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hf
  have hfree_len : free.length ≤ k := le_trans (List.length_filter_le _ _) hk
  have hfree_m_len : free.length ≤ m - pref.length := by
    let ps := free.map fun c => c - pref.length
    have hps_nd : ps.Nodup := List.Nodup.map_on (fun a ha b hb heq => by
      have ha' := (hfree_sub a ha).1; have hb' := (hfree_sub b hb).1; omega) hfree_nd
    have hinj : ps.toFinset ⊆ Finset.range (m - pref.length) := by
      intro q hq; simp only [Finset.mem_range, List.mem_toFinset, ps, List.mem_map] at hq ⊢
      rcases hq with ⟨c, hc, rfl⟩; have := hfree_sub c hc; omega
    have hcard := Finset.card_le_card hinj
    rw [List.toFinset_card_of_nodup hps_nd, Finset.card_range] at hcard
    simpa [ps] using hcard
  have hpart : ∀ xs : List (List Bool),
      (∀ t ∈ xs, t.length = m - pref.length) →
      xs.countP (fun tail => evalFn (fun c => (pref ++ tail).getD c false)) =
        ((allBoolLists free.length).map fun vals =>
          xs.countP (fun tail =>
            evalFn (lookupPrefixAssign pref free vals) &&
              decide (free.map (fun c => tail.getD (c - pref.length) false) = vals))).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons t ts ih =>
        have htlen : t.length = m - pref.length := hxs t List.mem_cons_self
        have hts : ∀ u ∈ ts, u.length = m - pref.length := fun u hu => hxs u (List.mem_cons_of_mem t hu)
        let vt := free.map fun c => t.getD (c - pref.length) false
        have hvt_mem : vt ∈ allBoolLists free.length := mem_allBoolLists_iff.mpr (by simp [vt])
        have heq_t : evalFn (fun c => (pref ++ t).getD c false) =
            evalFn (lookupPrefixAssign pref free vt) := by
          refine hloc _ _ fun c hc => (lookupPrefixAssign_eq_append hfree_nd hfree_sub htlen ?_).symm
          by_cases hlt : c < pref.length
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl (List.mem_filter.mpr ⟨hc, by simp [Nat.le_of_not_lt hlt, hcm c hc]⟩)
        have hsum_single :
            ((allBoolLists free.length).map fun vals =>
              if (evalFn (lookupPrefixAssign pref free vals) && decide (vt = vals)) = true
              then 1 else 0).sum =
            if evalFn (lookupPrefixAssign pref free vt) = true then 1 else 0 := by
          clear ih heq_t hxs hts hloc hnd hk hcm hp
          have hnd_all := allBoolLists_nodup free.length
          generalize allBoolLists free.length = zs at hvt_mem hnd_all ⊢
          induction zs with
          | nil => cases hvt_mem
          | cons w ws ihw =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.nodup_cons.mp hnd_all with ⟨hw_not, hws_nd⟩
              rcases List.mem_cons.mp hvt_mem with hwt | hmem
              · subst hwt
                have hzero : ∀ u ∈ ws, ((evalFn (lookupPrefixAssign pref free u) && decide (vt = u)) = true) → False :=
                  fun u hu hc => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hw_not (hc.2 ▸ hu)
                have hsum0 : (ws.map fun vals =>
                    if (evalFn (lookupPrefixAssign pref free vals) && decide (vt = vals)) = true
                    then 1 else 0).sum = 0 := by
                  rw [List.sum_eq_zero_iff]; intro y hy
                  rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
                  split_ifs with hc; exact absurd hc (hzero u hu); rfl
                rw [hsum0, Nat.add_zero]; cases evalFn (lookupPrefixAssign pref free vt) <;> simp
              · have hne : ¬((evalFn (lookupPrefixAssign pref free w) && decide (vt = w)) = true) := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hw_not (h.2 ▸ hmem)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.zero_add, ihw hmem hws_nd]
        have hstep_sum : ∀ l : List (List Bool),
            (l.map fun vals =>
              ts.countP (fun tail => evalFn (lookupPrefixAssign pref free vals) &&
                decide (free.map (fun c => tail.getD (c - pref.length) false) = vals)) +
              if (evalFn (lookupPrefixAssign pref free vals) && decide (vt = vals)) = true
              then 1 else 0).sum =
            (l.map fun vals =>
              ts.countP (fun tail => evalFn (lookupPrefixAssign pref free vals) &&
                decide (free.map (fun c => tail.getD (c - pref.length) false) = vals))).sum +
            (l.map fun vals =>
              if (evalFn (lookupPrefixAssign pref free vals) && decide (vt = vals)) = true
              then 1 else 0).sum := by
          intro l; induction l with
          | nil => simp
          | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl]; omega
        have hstep_rhs :
            ((allBoolLists free.length).map fun vals =>
              (t :: ts).countP (fun tail => evalFn (lookupPrefixAssign pref free vals) &&
                decide (free.map (fun c => tail.getD (c - pref.length) false) = vals))).sum =
            ((allBoolLists free.length).map fun vals =>
              ts.countP (fun tail => evalFn (lookupPrefixAssign pref free vals) &&
                decide (free.map (fun c => tail.getD (c - pref.length) false) = vals))).sum +
            ((allBoolLists free.length).map fun vals =>
              if (evalFn (lookupPrefixAssign pref free vals) && decide (vt = vals)) = true
              then 1 else 0).sum := by
          rw [← hstep_sum]; congr 1; refine List.map_congr_left fun vals _ => ?_
          rw [List.countP_cons]
        rw [List.countP_cons, ih hts, heq_t, ← hsum_single, ← hstep_rhs]
  rw [hpart (allBoolLists (m - pref.length)) fun _ ht => mem_allBoolLists_iff.mp ht]
  let ps := free.map fun c => c - pref.length
  have hps_nd : ps.Nodup := List.Nodup.map_on (fun a ha b hb heq => by
    have ha' := (hfree_sub a ha).1; have hb' := (hfree_sub b hb).1; omega) hfree_nd
  have hps_lt : ∀ q ∈ ps, q < m - pref.length := fun q hq => by
    rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩; have := hfree_sub c hc; omega
  have hterm : ∀ vals ∈ allBoolLists free.length,
      (allBoolLists (m - pref.length)).countP (fun tail =>
        evalFn (lookupPrefixAssign pref free vals) &&
          decide (free.map (fun c => tail.getD (c - pref.length) false) = vals)) =
        if evalFn (lookupPrefixAssign pref free vals) = true then 2 ^ ((m - pref.length) - free.length) else 0 := by
    intro vals hvals
    cases hev : evalFn (lookupPrefixAssign pref free vals)
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hmap_eq : (fun tail : List Bool => decide (free.map (fun c => tail.getD (c - pref.length) false) = vals)) =
          (fun tail : List Bool => decide (ps.map (fun q => tail.getD q false) = vals)) := by
        ext tail; simp [ps, List.map_map, Function.comp_def]
      rw [hmap_eq, countP_allBoolLists_restrict (m - pref.length) ps hps_nd hps_lt vals
        (by simpa [ps] using mem_allBoolLists_iff.mp hvals)]
      simp [ps]
  have hsum_const : ∀ (l : List (List Bool)) (c : Nat),
      (l.map fun vals => if evalFn (lookupPrefixAssign pref free vals) = true then c else 0).sum =
        (l.countP fun vals => evalFn (lookupPrefixAssign pref free vals)) * c := by
    intro l c; induction l with
    | nil => simp
    | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ihl]
        cases evalFn (lookupPrefixAssign pref free a) <;> simp [Nat.add_mul, Nat.add_comm]
  have hmap2 : ((allBoolLists free.length).map fun vals =>
      (allBoolLists (m - pref.length)).countP (fun tail =>
        evalFn (lookupPrefixAssign pref free vals) &&
          decide (free.map (fun c => tail.getD (c - pref.length) false) = vals))).sum =
      ((allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)) *
        2 ^ ((m - pref.length) - free.length) := by
    rw [← hsum_const]; congr 1; exact List.map_congr_left hterm
  rw [hmap2]
  dsimp only [localScore]
  calc ((allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)) *
        2 ^ ((m - pref.length) - free.length) * 2 ^ k
      = ((allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)) *
          2 ^ (((m - pref.length) - free.length) + k) := by rw [Nat.mul_assoc, Nat.pow_add]
    _ = ((allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)) *
          2 ^ ((k - free.length) + (m - pref.length)) := by
          congr 2; omega
    _ = ((allBoolLists free.length).countP fun vals => evalFn (lookupPrefixAssign pref free vals)) *
          2 ^ (k - free.length) * 2 ^ (m - pref.length) := by
          rw [Nat.pow_add, Nat.mul_assoc]

private theorem localScore_step {k m : Nat} {cells : List Nat}
    (hnd : cells.Nodup) (hk : cells.length ≤ k) (hcm : ∀ c ∈ cells, c < m)
    (evalFn : (Nat → Bool) → Bool)
    (hloc : ∀ b₁ b₂, (∀ c ∈ cells, b₁ c = b₂ c) → evalFn b₁ = evalFn b₂)
    {pref : List Bool} (hp : pref.length < m) :
    2 * localScore k m cells evalFn pref =
      localScore k m cells evalFn (pref ++ [false]) +
        localScore k m cells evalFn (pref ++ [true]) := by
  set r := m - (pref.length + 1)
  have hr_succ : m - pref.length = r + 1 := by omega
  have hp1 : (pref ++ [false]).length ≤ m := by simp; omega
  have hp2 : (pref ++ [true]).length ≤ m := by simp; omega
  have hs0 := localScore_eq_sum hnd hk hcm evalFn hloc hp.le
  have hsF := localScore_eq_sum hnd hk hcm evalFn hloc hp1
  have hsT := localScore_eq_sum hnd hk hcm evalFn hloc hp2
  have hlenF : m - (pref ++ [false]).length = r := by simp [r]
  have hlenT : m - (pref ++ [true]).length = r := by simp [r]
  rw [hlenF] at hsF; rw [hlenT] at hsT
  have hsplit : (allBoolLists (m - pref.length)).countP
      (fun tail => evalFn (fun c => (pref ++ tail).getD c false)) =
      (allBoolLists r).countP (fun tail => evalFn (fun c => ((pref ++ [false]) ++ tail).getD c false)) +
        (allBoolLists r).countP (fun tail => evalFn (fun c => ((pref ++ [true]) ++ tail).getD c false)) := by
    rw [hr_succ, allBoolLists, List.countP_append, List.countP_map, List.countP_map]
    simp [Function.comp_def, List.append_assoc]
  have hmul : (2 * localScore k m cells evalFn pref) * 2 ^ r =
      (localScore k m cells evalFn (pref ++ [false]) +
        localScore k m cells evalFn (pref ++ [true])) * 2 ^ r := by
    calc (2 * localScore k m cells evalFn pref) * 2 ^ r
        = localScore k m cells evalFn pref * (2 * 2 ^ r) := by ring
      _ = localScore k m cells evalFn pref * 2 ^ (m - pref.length) := by
          rw [hr_succ, Nat.pow_succ, Nat.mul_comm 2 _]
      _ = (allBoolLists (m - pref.length)).countP
            (fun tail => evalFn (fun c => (pref ++ tail).getD c false)) * 2 ^ k := hs0.symm
      _ = (allBoolLists r).countP (fun tail => evalFn (fun c => ((pref ++ [false]) ++ tail).getD c false)) * 2 ^ k +
            (allBoolLists r).countP
              (fun tail => evalFn (fun c => ((pref ++ [true]) ++ tail).getD c false)) * 2 ^ k := by
          rw [hsplit, Nat.add_mul]
      _ = (localScore k m cells evalFn (pref ++ [false]) +
            localScore k m cells evalFn (pref ++ [true])) * 2 ^ r := by
          rw [hsF, hsT, Nat.add_mul]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) hmul

private theorem localScore_final {k m : Nat} {cells : List Nat}
    (evalFn : (Nat → Bool) → Bool)
    (hloc : ∀ b₁ b₂, (∀ c ∈ cells, b₁ c = b₂ c) → evalFn b₁ = evalFn b₂)
    {S : List Bool} (hS : S.length = m) :
    localScore k m cells evalFn S = if evalFn (fun c => S.getD c false) then 2 ^ k else 0 := by
  have hfree : (cells.filter fun c => decide (S.length ≤ c && c < m)) = [] := by
    rw [List.filter_eq_nil_iff]; intro c _; simp [hS]
  dsimp only [localScore]
  simp only [hfree, List.length_nil, allBoolLists, Nat.sub_zero, List.countP_cons, List.countP_nil,
    Nat.zero_add]
  have heq : evalFn (lookupPrefixAssign S [] []) = evalFn (fun c => S.getD c false) := by
    refine hloc _ _ fun c _ => ?_
    dsimp only [lookupPrefixAssign]
    split_ifs with hlt
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  rw [heq]; cases evalFn (fun c => S.getD c false) <;> simp

private theorem localScore_pos_of_witness {k m : Nat} {cells : List Nat}
    (hnd : cells.Nodup) (hk : cells.length ≤ k) (hcm : ∀ c ∈ cells, c < m)
    (evalFn : (Nat → Bool) → Bool)
    (hloc : ∀ b₁ b₂, (∀ c ∈ cells, b₁ c = b₂ c) → evalFn b₁ = evalFn b₂)
    {S : List Bool} (hS : S.length = m) (heval : evalFn (fun c => S.getD c false) = true) :
    1 ≤ localScore k m cells evalFn [] := by
  have hsum := localScore_eq_sum hnd hk hcm evalFn hloc (pref := []) (Nat.zero_le m)
  simp only [List.length_nil, Nat.sub_zero] at hsum
  have hS_mem : S ∈ allBoolLists m := mem_allBoolLists_iff.mpr hS
  have hcnt : 1 ≤ (allBoolLists m).countP (fun tail => evalFn (fun c => tail.getD c false)) :=
    List.countP_pos_iff.mpr ⟨S, hS_mem, by simpa using heval⟩
  have hpos_rhs : 0 < localScore k m cells evalFn [] * 2 ^ m := by
    rw [← hsum]; exact Nat.mul_pos hcnt (Nat.pow_pos (by decide : 0 < 2))
  rcases Nat.eq_zero_or_pos (localScore k m cells evalFn []) with h0 | hp
  · simp [h0] at hpos_rhs
  · exact hp

/-- Evaluate `QFForm` using an arbitrary bit oracle `bits : Nat → Bool`. -/
def qfformEvalBits {sig : MaxSNPSig} (G : RelStruct sig) (xs : List Nat) (bits : Nat → Bool) :
    QFForm sig → Bool
  | .const b => b
  | .inAtom i vars =>
      (G.inputTables.getD i []).getD (tupleIndex G.univSize (vars.map fun k => xs.getD k.val 0)) false
  | .exAtom j vars =>
      bits (existOffset sig j G.univSize + tupleIndex G.univSize (vars.map fun k => xs.getD k.val 0))
  | .not φ => !(qfformEvalBits G xs bits φ)
  | .and φ ψ => qfformEvalBits G xs bits φ && qfformEvalBits G xs bits ψ
  | .or φ ψ => qfformEvalBits G xs bits φ || qfformEvalBits G xs bits ψ

/-- List of existential cell indices read by `φ` on tuple `xs`. -/
def QFForm.atomCells {sig : MaxSNPSig} (n : Nat) (xs : List Nat) : QFForm sig → List Nat
  | .const _ => []
  | .inAtom _ _ => []
  | .exAtom j vars => [existOffset sig j n + tupleIndex n (vars.map fun k => xs.getD k.val 0)]
  | .not φ => φ.atomCells n xs
  | .and φ ψ => φ.atomCells n xs ++ ψ.atomCells n xs
  | .or φ ψ => φ.atomCells n xs ++ ψ.atomCells n xs

private theorem qfformAtomCells_length {sig : MaxSNPSig} (n : Nat) (xs : List Nat) (φ : QFForm sig) :
    (φ.atomCells n xs).length = φ.numSAtoms := by
  induction φ <;> simp [QFForm.atomCells, QFForm.numSAtoms, *]

private theorem qfformEvalBits_eq_eval {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool)
    (xs : List Nat) (φ : QFForm sig) :
    qfformEvalBits G xs (fun c => S.getD c false) φ = φ.eval G S xs := by
  induction φ with
  | const _ => rfl
  | inAtom _ _ => rfl
  | exAtom _ _ => simp only [qfformEvalBits, QFForm.eval, existOffset]
  | not ψ ih => simp only [qfformEvalBits, QFForm.eval, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp only [qfformEvalBits, QFForm.eval, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp only [qfformEvalBits, QFForm.eval, ih₁, ih₂]

private theorem qfformEvalBits_congr {sig : MaxSNPSig} (G : RelStruct sig) (xs : List Nat)
    (b₁ b₂ : Nat → Bool) (φ : QFForm sig)
    (h : ∀ c ∈ φ.atomCells G.univSize xs, b₁ c = b₂ c) :
    qfformEvalBits G xs b₁ φ = qfformEvalBits G xs b₂ φ := by
  induction φ with
  | const _ => rfl
  | inAtom _ _ => rfl
  | exAtom _ _ => exact h _ (by simp [QFForm.atomCells])
  | not ψ ih => simp only [qfformEvalBits]; exact congrArg Bool.not (ih h)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [qfformEvalBits]
      rw [ih₁ (fun c hc => h c (by simp [QFForm.atomCells, hc])),
          ih₂ (fun c hc => h c (by simp [QFForm.atomCells, hc]))]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [qfformEvalBits]
      rw [ih₁ (fun c hc => h c (by simp [QFForm.atomCells, hc])),
          ih₂ (fun c hc => h c (by simp [QFForm.atomCells, hc]))]

private theorem qfformEvalBits_valid_cells {sig : MaxSNPSig} (G : RelStruct sig) (xs : List Nat)
    (b₁ b₂ : Nat → Bool) (φ : QFForm sig)
    (h : ∀ c ∈ (φ.atomCells G.univSize xs).filter fun c => decide (c < totalSBits sig G.univSize),
      b₁ c = b₂ c)
    (hout : ∀ c, totalSBits sig G.univSize ≤ c → b₁ c = false ∧ b₂ c = false) :
    qfformEvalBits G xs b₁ φ = qfformEvalBits G xs b₂ φ := by
  refine qfformEvalBits_congr G xs b₁ b₂ φ fun c hc => ?_
  by_cases hlt : c < totalSBits sig G.univSize
  · exact h c (List.mem_filter.mpr ⟨hc, by simp [hlt]⟩)
  · have hb := hout c (Nat.le_of_not_lt hlt)
    exact hb.1.trans hb.2.symm

private def tupleIndexVarsPoly' {sig : MaxSNPSig} (vars : List (Fin sig.foArity)) :
    PolyTime (codecProd (relStructCodec sig) (codecList codecNat)) codecNat
      (fun q => tupleIndex q.1.univSize (vars.map fun k => q.2.getD k.val 0)) :=
  match vars with
  | [] => polyTime_const _ codecNat 0
  | k :: rest =>
      let h := polyTime_natAdd
        (polyTime_listGetD (0 : Nat) (polyTime_snd (polyTime_id _)) (polyTime_const _ codecNat k.val))
        (polyTime_natMul (polyTime_comp (relStructUnivSizePoly sig) (polyTime_fst (polyTime_id _)))
          (tupleIndexVarsPoly' rest))
      ⟨h.prog, fun q => by simpa [tupleIndex] using h.spec q⟩

private def qfformAtomCellsPoly {sig : MaxSNPSig} :
    (φ : QFForm sig) → PolyTime (codecProd (relStructCodec sig) (codecList codecNat)) (codecList codecNat)
      (fun q => φ.atomCells q.1.univSize q.2)
  | .const _ => polyTime_const _ _ []
  | .inAtom _ _ => polyTime_const _ _ []
  | .exAtom j vars =>
      let hn := polyTime_comp (relStructUnivSizePoly sig) (polyTime_fst (polyTime_id _))
      let hidx := polyTime_natAdd (polyTime_existOffsetList hn (sig.existArities.take j))
        (tupleIndexVarsPoly' vars)
      let h := polyTime_listCons hidx (polyTime_const _ (codecList codecNat) [])
      ⟨h.prog, fun q => by simpa [QFForm.atomCells, existOffset] using h.spec q⟩
  | .not ψ => qfformAtomCellsPoly ψ
  | .and ψ₁ ψ₂ => polyTime_listAppend (qfformAtomCellsPoly ψ₁) (qfformAtomCellsPoly ψ₂)
  | .or ψ₁ ψ₂ => polyTime_listAppend (qfformAtomCellsPoly ψ₁) (qfformAtomCellsPoly ψ₂)

/-- Clamp bit oracle `b` to `[0 .. m - 1]` so all out-of-range coordinates read `false`. -/
def clampBits (m : Nat) (b : Nat → Bool) (c : Nat) : Bool :=
  if c < m then b c else false

private theorem clampBits_lookupPrefixAssign {m : Nat} {pref : List Bool} {free : List Nat}
    {vals : List Bool} (hp : pref.length ≤ m) (hfree : ∀ c ∈ free, c < m) :
    clampBits m (lookupPrefixAssign pref free vals) = lookupPrefixAssign pref free vals := by
  funext c; dsimp only [clampBits, lookupPrefixAssign]
  by_cases h1 : c < m
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c < pref.length
    · exact absurd (lt_of_lt_of_le h2 hp) h1
    · simp only [h2, ↓reduceIte]
      refine Eq.symm (Bool.eq_false_iff.mpr ?_)
      rw [ne_eq, List.any_eq_true]; rintro ⟨i, hi_mem, hcond⟩
      have hi : i < free.length := List.mem_range.mp hi_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hfi : free.getD i 0 = free[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hfi] at hcond; exact absurd (hcond.1 ▸ hfree _ (List.getElem_mem hi)) h1

private def polyTime_lookupClamped {γ : Type} {cg : ValCodec γ} (capC capD : Nat)
    {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool} {cFn : γ → Nat}
    (hm : PolyTime cg codecNat mFn)
    (hpref : PolyTime cg (codecList codecBool) prefFn)
    (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hc : PolyTime cg codecNat cFn)
    (hfree_b : ∀ e : γ, (freeFn e).length ≤ capC * ((cg.encode e).size + 1) ^ capD) :
    PolyTime cg codecBool
      (fun e => clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e)) (cFn e)) :=
  let h := polyTime_ite (polyTime_natLt hc hm)
    (polyTime_lookupPrefixAssign capC capD hpref hfree hvals hc hfree_b)
    (polyTime_const cg codecBool false)
  ⟨h.prog, fun e => by simpa [clampBits] using h.spec e⟩

private def qfformEvalLookupPoly {sig : MaxSNPSig} {γ : Type} {cg : ValCodec γ} (capC capD : Nat)
    {gFn : γ → RelStruct sig} {xsFn : γ → List Nat} {mFn : γ → Nat}
    {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool}
    (hg : PolyTime cg (relStructCodec sig) gFn)
    (hxs : PolyTime cg (codecList codecNat) xsFn)
    (hm : PolyTime cg codecNat mFn)
    (hpref : PolyTime cg (codecList codecBool) prefFn)
    (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hfree_b : ∀ e : γ, (freeFn e).length ≤ capC * ((cg.encode e).size + 1) ^ capD) :
    (φ : QFForm sig) →
      PolyTime cg codecBool (fun e => qfformEvalBits (gFn e) (xsFn e)
        (clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))) φ)
  | .const b => polyTime_const cg codecBool b
  | .inAtom i vars =>
      let hidx := polyTime_comp (tupleIndexVarsPoly' vars) (polyTime_pair hg hxs)
      let h := polyTime_listGetD false
        (polyTime_listGetD ([] : List Bool) (polyTime_comp (relStructTablesPoly sig) hg)
          (polyTime_const _ codecNat i)) hidx
      ⟨h.prog, fun e => by simpa [qfformEvalBits] using h.spec e⟩
  | .exAtom j vars =>
      let hc := polyTime_natAdd
        (polyTime_existOffsetList (polyTime_comp (relStructUnivSizePoly sig) hg) (sig.existArities.take j))
        (polyTime_comp (tupleIndexVarsPoly' vars) (polyTime_pair hg hxs))
      let h := polyTime_lookupClamped capC capD hm hpref hfree hvals hc hfree_b
      ⟨h.prog, fun e => by simpa [qfformEvalBits, existOffset] using h.spec e⟩
  | .not ψ => polyTime_boolNot (qfformEvalLookupPoly capC capD hg hxs hm hpref hfree hvals hfree_b ψ)
  | .and ψ₁ ψ₂ => polyTime_boolAnd
      (qfformEvalLookupPoly capC capD hg hxs hm hpref hfree hvals hfree_b ψ₁)
      (qfformEvalLookupPoly capC capD hg hxs hm hpref hfree hvals hfree_b ψ₂)
  | .or ψ₁ ψ₂ => polyTime_boolOr
      (qfformEvalLookupPoly capC capD hg hxs hm hpref hfree hvals hfree_b ψ₁)
      (qfformEvalLookupPoly capC capD hg hxs hm hpref hfree hvals hfree_b ψ₂)

private def polyTime_pow2Sub (k : Nat) {γ : Type} {cg : ValCodec γ} {rFn : γ → Nat}
    (hr : PolyTime cg codecNat rFn) :
    PolyTime cg codecNat (fun e => 2 ^ (k - rFn e)) :=
  match k with
  | 0 =>
      let h := polyTime_const cg codecNat 1
      ⟨h.prog, fun e => by simpa using h.spec e⟩
  | k + 1 =>
      let h := polyTime_ite (polyTime_eq hr (polyTime_const _ codecNat 0))
        (polyTime_const _ codecNat (2 ^ (k + 1)))
        (polyTime_pow2Sub k (polyTime_natSub hr (polyTime_const _ codecNat 1)))
      ⟨h.prog, fun e => by
        rw [h.spec e]; congr 1
        cases rFn e
        · simp
        · simp [Nat.succ_sub_succ_eq_sub]⟩

/-- Valid deduplicated `exAtom` cell list `⊆ [0 .. totalSBits - 1]` for tuple `xs`. -/
def maxSNP0TupleCells {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig) (xs : List Nat) : List Nat :=
  listDedupNat ((φ.atomCells G.univSize xs).filter fun c => decide (c < totalSBits sig G.univSize))

private theorem maxSNP0TupleCells_props {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig) (xs : List Nat) :
    (maxSNP0TupleCells φ G xs).Nodup ∧
      (maxSNP0TupleCells φ G xs).length ≤ φ.numSAtoms ∧
      ∀ c ∈ maxSNP0TupleCells φ G xs, c < totalSBits sig G.univSize := by
  have ⟨hnd, hmem, hlen⟩ := listDedupNat_spec
    ((φ.atomCells G.univSize xs).filter fun c => decide (c < totalSBits sig G.univSize))
  refine ⟨hnd, le_trans hlen (le_trans (List.length_filter_le _ _) ?_), fun c hc => ?_⟩
  · rw [qfformAtomCells_length]
  · exact decide_eq_true_eq.mp (List.mem_filter.mp ((hmem c).mp hc)).2

/-- Conditional expectation objective (`× 2^{φ.numSAtoms}`) summed over all `n^foArity` tuples. -/
def condScoreMaxSNP0 (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (pref : List Bool) : Nat :=
  let m := totalSBits sig G.univSize
  ((List.range (G.univSize ^ sig.foArity)).map fun t =>
    let xs := tupleOfIndex G.univSize sig.foArity t
    localScore φ.numSAtoms m (maxSNP0TupleCells φ G xs)
      (fun b => qfformEvalBits G xs (clampBits m b) φ) pref).sum

private theorem condScoreMaxSNP0_loc {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig) (xs : List Nat) :
    ∀ b₁ b₂, (∀ c ∈ maxSNP0TupleCells φ G xs, b₁ c = b₂ c) →
      qfformEvalBits G xs (clampBits (totalSBits sig G.univSize) b₁) φ =
      qfformEvalBits G xs (clampBits (totalSBits sig G.univSize) b₂) φ := by
  intro b₁ b₂ h
  refine qfformEvalBits_congr G xs _ _ φ fun c hc => ?_
  dsimp only [clampBits]; by_cases hlt : c < totalSBits sig G.univSize
  · simp only [hlt, ↓reduceIte]
    exact h c (((listDedupNat_spec _).2.1 c).mpr (List.mem_filter.mpr ⟨hc, by simp [hlt]⟩))
  · simp [hlt]

private theorem eval_clampBits_eq_eval {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig)
    (xs : List Nat) {S : List Bool} (hS : S.length = totalSBits sig G.univSize) :
    qfformEvalBits G xs (clampBits (totalSBits sig G.univSize) fun c => S.getD c false) φ =
      φ.eval G S xs := by
  rw [← qfformEvalBits_eq_eval G S xs φ]
  refine qfformEvalBits_congr G xs _ _ φ fun c _ => ?_
  dsimp only [clampBits]; split_ifs with hlt
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

private theorem list_sum_map_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_countP_eq_sum_ite {α : Type} (xs : List α) (P : α → Bool) :
    xs.countP P = (xs.map fun x => if P x = true then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases P x
      · simp
      · simp; omega

private theorem list_sum_mul_eq {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [Nat.add_mul, ih]

private theorem condScoreMaxSNP0_eq_sum {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig)
    {pref : List Bool} (hp : pref.length ≤ totalSBits sig G.univSize) :
    ((allBoolLists (totalSBits sig G.univSize - pref.length)).map fun tail =>
        maxSNP0Val sig φ G (pref ++ tail)).sum * 2 ^ φ.numSAtoms =
      condScoreMaxSNP0 sig φ G pref * 2 ^ (totalSBits sig G.univSize - pref.length) := by
  let m := totalSBits sig G.univSize
  let N := G.univSize ^ sig.foArity
  let tails := allBoolLists (m - pref.length)
  have hsum_comm : (tails.map fun tail => maxSNP0Val sig φ G (pref ++ tail)).sum =
      ((List.range N).map fun t => tails.countP fun tail =>
        φ.eval G (pref ++ tail) (tupleOfIndex G.univSize sig.foArity t)).sum := by
    have h1 : (tails.map fun tail => maxSNP0Val sig φ G (pref ++ tail)).sum =
        (tails.map fun tail => ((List.range N).map fun t =>
          if φ.eval G (pref ++ tail) (tupleOfIndex G.univSize sig.foArity t) = true then 1 else 0).sum).sum := by
      congr 1; exact List.map_congr_left fun tail _ => list_countP_eq_sum_ite _ _
    rw [h1, list_sum_map_sum_comm]
    congr 1; exact List.map_congr_left fun t _ => (list_countP_eq_sum_ite _ _).symm
  rw [hsum_comm, list_sum_mul_eq]
  dsimp only [condScoreMaxSNP0]
  rw [list_sum_mul_eq]; congr 1
  refine List.map_congr_left fun t _ => ?_
  let xs := tupleOfIndex G.univSize sig.foArity t
  have ⟨hnd, hlen, hcm⟩ := maxSNP0TupleCells_props φ G xs
  have hs := localScore_eq_sum hnd hlen hcm (fun b => qfformEvalBits G xs (clampBits m b) φ)
    (condScoreMaxSNP0_loc φ G xs) hp
  convert hs using 2
  refine List.countP_congr fun tail htail => ?_
  have hlen_pt : (pref ++ tail).length = m := by
    simp [mem_allBoolLists_iff.mp htail]; omega
  rw [eval_clampBits_eq_eval φ G xs hlen_pt]

private theorem condScoreMaxSNP0_step {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig)
    {pref : List Bool} (hp : pref.length < totalSBits sig G.univSize) :
    2 * condScoreMaxSNP0 sig φ G pref =
      condScoreMaxSNP0 sig φ G (pref ++ [false]) + condScoreMaxSNP0 sig φ G (pref ++ [true]) := by
  dsimp only [condScoreMaxSNP0]
  have hterm : ∀ t ∈ List.range (G.univSize ^ sig.foArity),
      2 * localScore φ.numSAtoms (totalSBits sig G.univSize)
          (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
          (fun b => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
            (clampBits (totalSBits sig G.univSize) b) φ) pref =
        localScore φ.numSAtoms (totalSBits sig G.univSize)
          (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
          (fun b => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
            (clampBits (totalSBits sig G.univSize) b) φ) (pref ++ [false]) +
        localScore φ.numSAtoms (totalSBits sig G.univSize)
          (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
          (fun b => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
            (clampBits (totalSBits sig G.univSize) b) φ) (pref ++ [true]) := fun t _ => by
    have ⟨hnd, hlen, hcm⟩ := maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)
    exact localScore_step hnd hlen hcm _ (condScoreMaxSNP0_loc φ G _) hp
  clear hp
  generalize List.range (G.univSize ^ sig.foArity) = ts at hterm ⊢
  induction ts with
  | nil => simp
  | cons t ts ih =>
      have ht := hterm t List.mem_cons_self
      have iht := ih fun u hu => hterm u (List.mem_cons_of_mem t hu)
      simp only [List.map_cons, List.sum_cons]; omega

private theorem list_mul_sum_eq {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [Nat.mul_add, ih]

private theorem condScoreMaxSNP0_final {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig)
    {S : List Bool} (hS : S.length = totalSBits sig G.univSize) :
    condScoreMaxSNP0 sig φ G S = 2 ^ φ.numSAtoms * maxSNP0Val sig φ G S := by
  dsimp only [condScoreMaxSNP0, maxSNP0Val]
  rw [list_countP_eq_sum_ite, list_mul_sum_eq]
  congr 1; refine List.map_congr_left fun t _ => ?_
  let xs := tupleOfIndex G.univSize sig.foArity t
  rw [localScore_final _ (condScoreMaxSNP0_loc φ G xs) hS, eval_clampBits_eq_eval φ G xs hS]
  cases φ.eval G S xs <;> simp

private theorem optVal_maxSNP0_le_condScore_nil {sig : MaxSNPSig} (φ : QFForm sig) (G : RelStruct sig) :
    (maxSNP0Problem sig φ).optVal G ≤ condScoreMaxSNP0 sig φ G [] := by
  rcases (maxSNP0Problem sig φ).optVal_attained G with ⟨S, hSv, hSe⟩
  have hSlen : S.length = totalSBits sig G.univSize := by simpa [maxSNP0Problem] using hSv
  rw [← hSe]; dsimp only [maxSNP0Problem, maxSNP0Val, condScoreMaxSNP0]
  rw [list_countP_eq_sum_ite]
  clear hSe hSv
  induction List.range (G.univSize ^ sig.foArity) with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : (if φ.eval G S (tupleOfIndex G.univSize sig.foArity t) = true then 1 else 0) ≤
          localScore φ.numSAtoms (totalSBits sig G.univSize)
            (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
            (fun b => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
              (clampBits (totalSBits sig G.univSize) b) φ) [] := by
        cases hev : φ.eval G S (tupleOfIndex G.univSize sig.foArity t)
        · simp
        · simp only [↓reduceIte]
          have ⟨hnd, hlen, hcm⟩ := maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)
          exact localScore_pos_of_witness hnd hlen hcm _ (condScoreMaxSNP0_loc φ G _) hSlen
            (by rw [eval_clampBits_eq_eval φ G _ hSlen, hev])
      omega

/-- Quantitative satisfiable-tuple bound from Theorem 1 (`|SatTuples(G)| ≤ 2^k · OPT`):
crucial for PY91 Theorem 2 (`py91_maxSNP0_lReduces_to_max3sat`) so `OPT_B ≤ α · OPT_A`. -/
theorem py91_maxSNP0_expectation_satCount (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) :
    (List.range (G.univSize ^ sig.foArity)).countP (fun t =>
      (allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).any
        fun vals => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
          (lookupPrefixAssign [] (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)) vals) φ) ≤
      2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).optVal G := by
  set m := totalSBits sig G.univSize
  have h1 : (List.range (G.univSize ^ sig.foArity)).countP (fun t =>
      (allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).any
        fun vals => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
          (lookupPrefixAssign [] (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)) vals) φ) ≤
      condScoreMaxSNP0 sig φ G [] := by
    rw [list_countP_eq_sum_ite]; dsimp only [condScoreMaxSNP0]
    have hpt : ∀ t ∈ List.range (G.univSize ^ sig.foArity),
        (if ((allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).any
              fun vals => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
                (lookupPrefixAssign [] (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)) vals) φ) =
              true then 1 else 0) ≤
            localScore φ.numSAtoms m (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
              (fun b => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t) (clampBits m b) φ) [] := by
      intro t _
      have ⟨_, hlen, hcm⟩ := maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)
      split_ifs with hany
      · dsimp only [localScore]
        have hfilt : (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).filter
            (fun c => decide (([] : List Bool).length ≤ c && c < m)) =
            maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t) := by
          rw [List.filter_eq_self]; intro c hc; simp [m, hcm c hc]
        simp only [hfilt]
        rcases List.any_eq_true.mp hany with ⟨vals, hvm, hvev⟩
        have hcnt : 1 ≤ (allBoolLists (maxSNP0TupleCells φ G
            (tupleOfIndex G.univSize sig.foArity t)).length).countP
            (fun vals => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
              (clampBits m (lookupPrefixAssign []
                (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)) vals)) φ) :=
          List.countP_pos_iff.mpr ⟨vals, hvm, by
            rwa [clampBits_lookupPrefixAssign (Nat.zero_le m) hcm]⟩
        calc 1 ≤ 1 * 2 ^ (φ.numSAtoms - _) := by
              have h2p : 1 ≤ 2 ^ (φ.numSAtoms -
                (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length) :=
                Nat.one_le_two_pow
              omega
          _ ≤ _ * 2 ^ (φ.numSAtoms - _) := Nat.mul_le_mul_right _ hcnt
      · exact Nat.zero_le _
    generalize List.range (G.univSize ^ sig.foArity) = ts at hpt ⊢
    induction ts with
    | nil => simp
    | cons t ts ih =>
        have ht := hpt t List.mem_cons_self
        have iht := ih fun u hu => hpt u (List.mem_cons_of_mem t hu)
        simp only [List.map_cons, List.sum_cons]
        dsimp only [m] at ht ⊢; omega
  have hsum := condScoreMaxSNP0_eq_sum φ G (by simp : ([] : List Bool).length ≤ totalSBits sig G.univSize)
  simp only [List.length_nil, Nat.sub_zero] at hsum
  have hopt_sum : ((allBoolLists m).map fun tail => maxSNP0Val sig φ G ([] ++ tail)).sum ≤
      (allBoolLists m).length * (maxSNP0Problem sig φ).optVal G := by
    have hmem : ∀ tail ∈ allBoolLists m, maxSNP0Val sig φ G ([] ++ tail) ≤ (maxSNP0Problem sig φ).optVal G :=
      fun tail ht => (maxSNP0Problem sig φ).val_le_optVal (by
        simp only [maxSNP0Problem, List.nil_append, decide_eq_true_eq]
        exact mem_allBoolLists_iff.mp ht)
    generalize hzs : allBoolLists m = zs at hmem ⊢
    clear h1 hsum hzs
    induction zs with
    | nil => simp
    | cons a l ih =>
        have ha := hmem a List.mem_cons_self
        have ihl := ih fun t ht => hmem t (List.mem_cons_of_mem a ht)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
  have hlen_all : (allBoolLists m).length = 2 ^ m := by
    clear h1 hsum hopt_sum; induction m with | zero => simp [allBoolLists] | succ k ih =>
      simp [allBoolLists, ih, Nat.pow_succ]; omega
  have hbound : condScoreMaxSNP0 sig φ G [] * 2 ^ m ≤ (2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).optVal G) * 2 ^ m := by
    rw [← hsum]
    calc ((allBoolLists m).map fun tail => maxSNP0Val sig φ G ([] ++ tail)).sum * 2 ^ φ.numSAtoms
        ≤ (2 ^ m * (maxSNP0Problem sig φ).optVal G) * 2 ^ φ.numSAtoms :=
          Nat.mul_le_mul_right _ (by simpa [hlen_all] using hopt_sum)
      _ = (2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).optVal G) * 2 ^ m := by ring
  exact le_trans h1 (Nat.le_of_mul_le_mul_right hbound (Nat.pow_pos (by decide : 0 < 2)))

/-- Deterministic conditional-expectations derandomizer for `maxSNP0Problem sig φ`. -/
def derandomizeMaxSNP0 (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) : List Bool :=
  (List.range (totalSBits sig G.univSize)).foldl
    (fun pref _ =>
      let fScore := condScoreMaxSNP0 sig φ G (pref ++ [false])
      let tScore := condScoreMaxSNP0 sig φ G (pref ++ [true])
      if decide (fScore ≤ tScore) then pref ++ [true] else pref ++ [false])
    []

private theorem derandomizeMaxSNP0_foldl_spec (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig)
    (k : Nat) (hk : k ≤ totalSBits sig G.univSize) :
    let res := (List.range k).foldl
      (fun pref _ =>
        if decide (condScoreMaxSNP0 sig φ G (pref ++ [false]) ≤ condScoreMaxSNP0 sig φ G (pref ++ [true]))
        then pref ++ [true] else pref ++ [false]) []
    res.length = k ∧ condScoreMaxSNP0 sig φ G [] ≤ condScoreMaxSNP0 sig φ G res := by
  induction k with
  | zero => simp
  | succ k ih =>
      have ⟨hlen, hmono⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      set pref := (List.range k).foldl _ []
      have hstep := condScoreMaxSNP0_step φ G (hlen ▸ hk)
      split_ifs with hle
      · simp only [decide_eq_true_eq] at hle; refine ⟨by simp [hlen], le_trans hmono ?_⟩; omega
      · simp only [decide_eq_true_eq, not_le] at hle; refine ⟨by simp [hlen], le_trans hmono ?_⟩; omega

private def condScoreMaxSNP0_poly (sig : MaxSNPSig) (φ : QFForm sig) :
    PolyTime (codecProd (relStructCodec sig) (codecList codecBool)) codecNat
      (fun p => condScoreMaxSNP0 sig φ p.1 p.2) :=
  let cEnv := codecProd (relStructCodec sig) (codecList codecBool)
  let hG := polyTime_fst (polyTime_id cEnv)
  let hpref := polyTime_snd (polyTime_id cEnv)
  let hn := polyTime_comp (relStructUnivSizePoly sig) hG
  let hm0 := polyTime_existOffsetList hn sig.existArities
  let hm : PolyTime cEnv codecNat (fun p => totalSBits sig p.1.univSize) :=
    ⟨hm0.prog, fun p => hm0.spec p⟩
  let hrange := polyTime_rangeBounded 1 sig.foArity (polyTime_natPowConst hn sig.foArity) fun p => by
    have hlt := relStructCodec_univSize_lt p.1
    have hp : p.1.univSize ≤ (cEnv.encode p).size := by simp [cEnv, codecProd, Val.size]; omega
    calc p.1.univSize ^ sig.foArity
        ≤ ((cEnv.encode p).size + 1) ^ sig.foArity := Nat.pow_le_pow_left (by omega) _
      _ = 1 * ((cEnv.encode p).size + 1) ^ sig.foArity := (Nat.one_mul _).symm
  let cIn := codecProd cEnv codecNat
  let hG' := polyTime_comp hG (polyTime_fst (polyTime_id cIn))
  let hpref' := polyTime_comp hpref (polyTime_fst (polyTime_id cIn))
  let hm' : PolyTime cIn codecNat (fun q => totalSBits sig q.1.1.univSize) :=
    ⟨.comp hm.prog .fst, fun q => by
      dsimp only [cIn]; simp [PolyProg.eval, codecProd, Val.fst, hm.spec q.1]⟩
  let hxs := tupleOfIndexPoly (polyTime_comp hn (polyTime_fst (polyTime_id cIn)))
    (polyTime_snd (polyTime_id cIn)) sig.foArity
  let hraw := polyTime_comp (qfformAtomCellsPoly φ) (polyTime_pair hG' hxs)
  let hm_r : PolyTime (codecProd cIn codecNat) codecNat (fun r => totalSBits sig r.1.1.1.univSize) :=
    ⟨.comp hm'.prog .fst, fun r => by
      dsimp only [codecProd]; simp [PolyProg.eval, Val.fst, hm'.spec r.1]⟩
  let hlt_m : PolyTime (codecProd cIn codecNat) codecBool
      (fun r => decide (r.2 < totalSBits sig r.1.1.1.univSize)) :=
    polyTime_natLt (polyTime_snd (polyTime_id (codecProd cIn codecNat))) hm_r
  let hcells : PolyTime cIn (codecList codecNat)
      (fun q => maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)) :=
    polyTime_listDedupNat (polyTime_listFilter hraw hlt_m)
  let hprefLen := polyTime_listLen hpref'
  let hprefLen_r : PolyTime (codecProd cIn codecNat) codecNat (fun r => r.1.1.2.length) :=
    ⟨.comp hprefLen.prog .fst, fun r => by
      dsimp only [codecProd]; simp [PolyProg.eval, Val.fst, hprefLen.spec r.1]⟩
  let hfree_pred : PolyTime (codecProd cIn codecNat) codecBool
      (fun r => decide (r.1.1.2.length ≤ r.2) && decide (r.2 < totalSBits sig r.1.1.1.univSize)) :=
    polyTime_boolAnd (polyTime_natLe hprefLen_r (polyTime_snd (polyTime_id (codecProd cIn codecNat)))) hlt_m
  let hfree : PolyTime cIn (codecList codecNat) (fun q =>
      (maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)).filter
        fun c => decide (q.1.2.length ≤ c) && decide (c < totalSBits sig q.1.1.univSize)) :=
    polyTime_listFilter hcells hfree_pred
  let hfreeLen := polyTime_listLen hfree
  let hrows := polyTime_allBoolListsPrefix _ hfreeLen φ.numSAtoms
  let cLoop := codecProd cIn (codecList codecBool)
  let hlookup := qfformEvalLookupPoly (φ.numSAtoms + 1) 0
    (polyTime_comp hG' (polyTime_fst (polyTime_id cLoop)))
    (polyTime_comp hxs (polyTime_fst (polyTime_id cLoop)))
    (polyTime_comp hm' (polyTime_fst (polyTime_id cLoop)))
    (polyTime_comp hpref' (polyTime_fst (polyTime_id cLoop)))
    (polyTime_comp hfree (polyTime_fst (polyTime_id cLoop)))
    (polyTime_snd (polyTime_id cLoop))
    (fun q => by
      dsimp only [id]
      have h1 : (maxSNP0TupleCells φ q.1.1.1 (tupleOfIndex q.1.1.1.univSize sig.foArity q.1.2)).length ≤
          φ.numSAtoms :=
        (maxSNP0TupleCells_props φ q.1.1.1 (tupleOfIndex q.1.1.1.univSize sig.foArity q.1.2)).2.1
      have h2 : ((maxSNP0TupleCells φ q.1.1.1 (tupleOfIndex q.1.1.1.univSize sig.foArity q.1.2)).filter
          fun c => decide (q.1.1.2.length ≤ c) && decide (c < totalSBits sig q.1.1.1.univSize)).length ≤
          (maxSNP0TupleCells φ q.1.1.1 (tupleOfIndex q.1.1.1.univSize sig.foArity q.1.2)).length :=
        List.length_filter_le _ _
      simp only [Nat.pow_zero, Nat.mul_one]
      omega)
    φ
  let hhits := polyTime_listCountP (p := fun (q : (RelStruct sig × List Bool) × Nat) (vals : List Bool) =>
      qfformEvalBits q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)
        (clampBits (totalSBits sig q.1.1.univSize) (lookupPrefixAssign q.1.2
          ((maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)).filter
            fun c => decide (q.1.2.length ≤ c) && decide (c < totalSBits sig q.1.1.univSize)) vals)) φ)
    hrows hlookup
  let hterm : PolyTime cIn codecNat (fun q =>
      localScore φ.numSAtoms (totalSBits sig q.1.1.univSize)
        (maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2))
        (fun b => qfformEvalBits q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)
          (clampBits (totalSBits sig q.1.1.univSize) b) φ) q.1.2) :=
    let h := polyTime_natMul hhits (polyTime_pow2Sub φ.numSAtoms hfreeLen)
    ⟨h.prog, fun q => by
      have hs := h.spec q
      have ⟨_, hclen, _⟩ := maxSNP0TupleCells_props φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)
      have hfilt : ((maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)).filter
          fun c => decide (q.1.2.length ≤ c) && decide (c < totalSBits sig q.1.1.univSize)) =
          ((maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)).filter
          fun c => decide (q.1.2.length ≤ c && c < totalSBits sig q.1.1.univSize)) := by
        congr 1; ext c; simp [Bool.decide_and]
      have hfl : ((maxSNP0TupleCells φ q.1.1 (tupleOfIndex q.1.1.univSize sig.foArity q.2)).filter
          fun c => decide (q.1.2.length ≤ c && c < totalSBits sig q.1.1.univSize)).length ≤ φ.numSAtoms :=
        le_trans (List.length_filter_le _ _) hclen
      simpa [localScore, hfilt, hfl] using hs⟩
  polyTime_listSum (polyTime_listMap (f := fun (p : RelStruct sig × List Bool) (t : Nat) =>
    localScore φ.numSAtoms (totalSBits sig p.1.univSize)
      (maxSNP0TupleCells φ p.1 (tupleOfIndex p.1.univSize sig.foArity t))
      (fun b => qfformEvalBits p.1 (tupleOfIndex p.1.univSize sig.foArity t)
        (clampBits (totalSBits sig p.1.univSize) b) φ) p.2) hrange hterm)

private theorem listBool_encode_size_le (bs : List Bool) :
    ((codecList codecBool).encode bs).size ≤ 3 * bs.length + 2 := by
  dsimp only [codecList]
  have h : Val.listSize (bs.map codecBool.encode) ≤ 2 * bs.length := by
    induction bs with
    | nil => simp [Val.listSize]
    | cons b bs ih => simp [codecBool, Val.listSize, Val.size, Nat.succ_mul] at ih ⊢; omega
  simp only [Val.size]; omega

private theorem totalSBits_bound (sig : MaxSNPSig) (n : Nat) :
    totalSBits sig n ≤ sig.existArities.length * (n + 1) ^ (sig.existArities.foldl max 0) := by
  have hf : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        have ⟨h1, h2⟩ := ih (max acc x)
        refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hym
        · exact le_trans (le_max_right _ _) h1
        · exact h2 y hym
  set D := sig.existArities.foldl max 0
  have hmax : ∀ a ∈ sig.existArities, n ^ a ≤ (n + 1) ^ D := fun a ha =>
    le_trans (Nat.pow_le_pow_left (Nat.le_succ n) a)
      (Nat.pow_le_pow_right (Nat.succ_pos n) ((hf sig.existArities 0).2 a ha))
  dsimp only [totalSBits]
  generalize sig.existArities = xs at hmax ⊢
  clear hf
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha := hmax a List.mem_cons_self
      have ihl := ih fun y hy => hmax y (List.mem_cons_of_mem a hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private def derandomizeMaxSNP0_poly (sig : MaxSNPSig) (φ : QFForm sig) :
    PolyTime (relStructCodec sig) (codecList codecBool) (derandomizeMaxSNP0 sig φ) :=
  let D := sig.existArities.foldl max 0
  let C := 3 * sig.existArities.length + 3
  let hn := relStructUnivSizePoly sig
  let hm := polyTime_existOffsetList hn sig.existArities
  let hrange := polyTime_rangeBounded (sig.existArities.length + 1) D hm fun G => by
    have hlt := relStructCodec_univSize_lt G
    have hsb := totalSBits_bound sig G.univSize
    calc totalSBits sig G.univSize
        ≤ sig.existArities.length * (G.univSize + 1) ^ D := hsb
      _ ≤ (sig.existArities.length + 1) * (((relStructCodec sig).encode G).size + 1) ^ D :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) D)
  let cStep := codecProd (relStructCodec sig) (codecProd (codecList codecBool) codecNat)
  let hG := polyTime_fst (polyTime_id cStep)
  let hpref := polyTime_fst (polyTime_snd (polyTime_id cStep))
  let hscoreF := polyTime_comp (condScoreMaxSNP0_poly sig φ)
    (polyTime_pair hG (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [false])))
  let hscoreT := polyTime_comp (condScoreMaxSNP0_poly sig φ)
    (polyTime_pair hG (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [true])))
  let hstep := polyTime_ite (polyTime_natLe hscoreF hscoreT)
    (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [true]))
    (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [false]))
  polyTime_listFoldExact C D hrange (polyTime_const _ (codecList codecBool) ([] : List Bool)) hstep
    fun G pref hpref_pfx => by
      rcases hpref_pfx with ⟨q, hq⟩
      have hlen_p : pref.length ≤ totalSBits sig G.univSize := by
        have := congrArg List.length hq
        simp only [List.length_append, List.length_range] at this; omega
      have hsz_pref : ((codecList codecBool).encode
          (pref.foldl (fun acc _ =>
            if decide (condScoreMaxSNP0 sig φ G (acc ++ [false]) ≤
                condScoreMaxSNP0 sig φ G (acc ++ [true]))
            then acc ++ [true] else acc ++ [false]) [])).size ≤
          3 * totalSBits sig G.univSize + 2 := by
        have hlen_fold : ∀ (ls : List Nat) (acc : List Bool),
            (ls.foldl (fun a _ =>
              if decide (condScoreMaxSNP0 sig φ G (a ++ [false]) ≤
                  condScoreMaxSNP0 sig φ G (a ++ [true]))
              then a ++ [true] else a ++ [false]) acc).length = acc.length + ls.length := by
          intro ls; induction ls with
          | nil => intro acc; simp
          | cons _ ls ih => intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp <;> omega
        refine le_trans (listBool_encode_size_le _) ?_
        rw [hlen_fold, List.length_nil, Nat.zero_add]; omega
      have hlt_G := relStructCodec_univSize_lt G
      have hsz_G : ((relStructCodec sig).encode G).size ≤
          (Val.pair ((relStructCodec sig).encode G)
            ((codecList codecNat).encode (List.range (totalSBits sig G.univSize)))).size := by
        simp [Val.size]; omega
      set P := ((Val.pair ((relStructCodec sig).encode G)
        ((codecList codecNat).encode (List.range (totalSBits sig G.univSize)))).size + 1) ^ D
      have hpow_le : (G.univSize + 1) ^ D ≤ P := Nat.pow_le_pow_left (by omega) D
      have hone : 1 ≤ P := Nat.one_le_pow D _ (Nat.succ_pos _)
      have hsb := totalSBits_bound sig G.univSize
      have hm1 : 3 * (sig.existArities.length * (G.univSize + 1) ^ D) ≤ 3 * sig.existArities.length * P := by
        calc 3 * (sig.existArities.length * (G.univSize + 1) ^ D)
            = (3 * sig.existArities.length) * (G.univSize + 1) ^ D := (Nat.mul_assoc _ _ _).symm
          _ ≤ (3 * sig.existArities.length) * P := Nat.mul_le_mul_left _ hpow_le
      have hm0 : 3 * totalSBits sig G.univSize ≤ 3 * (sig.existArities.length * (G.univSize + 1) ^ D) :=
        Nat.mul_le_mul_left 3 hsb
      calc _ ≤ 3 * totalSBits sig G.univSize + 2 := hsz_pref
        _ ≤ 3 * (sig.existArities.length * (G.univSize + 1) ^ D) + 2 := Nat.add_le_add_right hm0 2
        _ ≤ 3 * sig.existArities.length * P + 2 * P :=
            Nat.add_le_add hm1 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left 2 hone)
        _ ≤ C * P := by dsimp only [C]; ring_nf; omega

/-- **PY91 Theorem 1 (`MAX SNP₀ ⊆ APX`):** Every `MAX SNP₀` optimization problem `(sig, φ)`
admits an unconditional deterministic polynomial-time `2 ^ (-φ.numSAtoms)`-approximation algorithm
via the method of conditional expectations (`derandomizeMaxSNP0`). -/
def py91_maxSNP0_constApprox (sig : MaxSNPSig) (φ : QFForm sig) :
    ConstApprox (maxSNP0Problem sig φ) (1 / ((2 : Rat) ^ φ.numSAtoms)) where
  c_pos := div_pos one_pos (pow_pos (by norm_num) _)
  c_le_one := by
    have h1 : (1 : Rat) ≤ (2 : Rat) ^ φ.numSAtoms := one_le_pow₀ (by norm_num)
    exact (div_le_one (pow_pos (by norm_num) _)).mpr h1
  alg := derandomizeMaxSNP0 sig φ
  alg_poly := derandomizeMaxSNP0_poly sig φ
  alg_valid G := by
    simp only [maxSNP0Problem, decide_eq_true_eq]
    exact (derandomizeMaxSNP0_foldl_spec sig φ G _ (le_refl _)).1
  alg_ratio G := by
    have ⟨hlen, hmono⟩ := derandomizeMaxSNP0_foldl_spec sig φ G (totalSBits sig G.univSize) (le_refl _)
    have hopt := optVal_maxSNP0_le_condScore_nil φ G
    have hfin := condScoreMaxSNP0_final φ G hlen
    have hmono' : condScoreMaxSNP0 sig φ G [] ≤ condScoreMaxSNP0 sig φ G (derandomizeMaxSNP0 sig φ G) := hmono
    have hnat : (maxSNP0Problem sig φ).optVal G ≤ 2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).val G
        (derandomizeMaxSNP0 sig φ G) := by
      have hfin' : condScoreMaxSNP0 sig φ G (derandomizeMaxSNP0 sig φ G) =
          2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).val G (derandomizeMaxSNP0 sig φ G) := hfin
      exact hopt.trans (hmono'.trans hfin'.le)
    have hq : ((maxSNP0Problem sig φ).optVal G : Rat) ≤
        ((2 : Rat) ^ φ.numSAtoms) * ((maxSNP0Problem sig φ).val G (derandomizeMaxSNP0 sig φ G) : Rat) := by
      exact_mod_cast hnat
    have hpow_pos : (0 : Rat) < (2 : Rat) ^ φ.numSAtoms := pow_pos (by norm_num) _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpow_pos]
    linarith

/-- Every `MAX SNP₀` problem unconditionally lies in `APX`. -/
def py91_maxSNP0_subset_APX (sig : MaxSNPSig) (φ : QFForm sig) : InAPX (maxSNP0Problem sig φ) :=
  ⟨1 / ((2 : Rat) ^ φ.numSAtoms), py91_maxSNP0_constApprox sig φ⟩

/-! ## Section 2: `MAX SNP` Closure and Exact Gap Sharpness -/

/-- Unconditional `APX` membership for unit/contractive `InMaxSNP` reductions (`α ≤ 1` and `β ≤ 1`),
covering all canonical `(1, 1)` `MAX SNP₀` encodings (`MAX-3SAT`, `MAX-2SAT`, `MAX-NAE-3SAT`,
`MAX-CUT`, `MAX-IS-B`). -/
def py91_maxSNP_unit_subset_APX {A : MaxOptProblem} (h : InMaxSNP A)
    (hα : h.α ≤ 1) (hβ : h.β ≤ 1) : InAPX A :=
  let c0 : Rat := 1 / ((2 : Rat) ^ h.φ.numSAtoms)
  have hc0_pos : 0 < c0 := div_pos one_pos (pow_pos (by norm_num) _)
  have hc0_le1 : c0 ≤ 1 := (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))
  have hgap : h.α * h.β * (1 - c0) < 1 := by
    have h1 : h.α * h.β ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hβ h.lred.alpha_pos.le) (by linarith)
    have h2 : 1 - c0 < 1 := by linarith
    have h3 : 0 ≤ 1 - c0 := sub_nonneg.mpr hc0_le1
    calc h.α * h.β * (1 - c0) ≤ 1 * (1 - c0) := mul_le_mul_of_nonneg_right h1 h3
      _ = 1 - c0 := one_mul _
      _ < 1 := h2
  ⟨1 - h.α * h.β * (1 - c0), lReduction_preserves_const_approx h.lred
    (py91_maxSNP0_constApprox h.sig h.φ) hgap⟩

/-- Exact `MAX SNP ⊆ APX` closure theorem under the sharp error-contraction threshold
`h.α * h.β * (1 - 2 ^ (-h.φ.numSAtoms)) < 1`. -/
def py91_maxSNP_subset_APX {A : MaxOptProblem} (h : InMaxSNP A)
    (hgap : h.α * h.β * (1 - 1 / ((2 : Rat) ^ h.φ.numSAtoms)) < 1) : InAPX A :=
  ⟨1 - h.α * h.β * (1 - 1 / ((2 : Rat) ^ h.φ.numSAtoms)),
    lReduction_preserves_const_approx h.lred (py91_maxSNP0_constApprox h.sig h.φ) hgap⟩

/-- **Exact `L`-Reduction Gap Sharpness (`py91_maxSNP_lred_gap_sharpness`):**
Demonstrates directly why `h.α * h.β * (1 - c) < 1` is mathematically necessary for any generic
`L`-reduction pullback from a `MAX SNP₀` `c`-approximation algorithm: for every `k ≥ 2`,
`lReduction_const_approx_gap_sharpness` constructs `(probGapA k, probGapB k)` with `α * β * (1 - c) = 1`
where pulling back `probGapB k`'s valid `((k - 1) / k)`-approximation yields `0` on `n = 1`
(violating every ratio `c' > 0`); moreover, the canonical unit `L`-reductions proved in Section 3
establish unconditionally that every canonical `MAX SNP`-complete problem lies in `APX`. -/
theorem py91_maxSNP_lred_gap_sharpness (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Σ' (red : LReduction (probGapA k) (probGapB k) 1 (k : Rat))
        (algB : ConstApprox (probGapB k) (((k : Rat) - 1) / (k : Rat))),
      PLift ((1 : Rat) * (k : Rat) * (1 - (((k : Rat) - 1) / (k : Rat))) = 1 ∧
        ∀ c : Rat, 0 < c →
          ((probGapA k).val (1 : Nat) (red.g (1 : Nat) (algB.alg (red.f (1 : Nat)))) : Rat) <
            c * ((probGapA k).optVal (1 : Nat) : Rat))) :=
  ⟨lReduction_const_approx_gap_sharpness k hk⟩

/-! ## Section 3: Tight Deterministic `PolyTime` Approximations for Canonical `MAX SNP` Problems -/

private def localListScore {α β : Type} (k : Nat) (nFn : α → Nat) (itemsFn : α → List β)
    (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α) (pref : List Bool) : Nat :=
  let m := nFn x
  ((itemsFn x).map fun it =>
    localScore k m (cellsFn x it) (fun b => evalFn it (clampBits m b)) pref).sum

private theorem localListScore_step {α β : Type} {k : Nat} (nFn : α → Nat) (itemsFn : α → List β)
    (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α)
    (hcells : ∀ it ∈ itemsFn x, (cellsFn x it).Nodup ∧ (cellsFn x it).length ≤ k ∧
      ∀ c ∈ cellsFn x it, c < nFn x)
    (hloc : ∀ it ∈ itemsFn x, ∀ b₁ b₂ : Nat → Bool,
      (∀ c ∈ cellsFn x it, b₁ c = b₂ c) → evalFn it b₁ = evalFn it b₂)
    {pref : List Bool} (hp : pref.length < nFn x) :
    2 * localListScore k nFn itemsFn cellsFn evalFn x pref =
      localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [false]) +
        localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [true]) := by
  dsimp only [localListScore]
  have hpt : ∀ it ∈ itemsFn x,
      2 * localScore k (nFn x) (cellsFn x it) (fun b => evalFn it (clampBits (nFn x) b)) pref =
        localScore k (nFn x) (cellsFn x it) (fun b => evalFn it (clampBits (nFn x) b)) (pref ++ [false]) +
          localScore k (nFn x) (cellsFn x it) (fun b => evalFn it (clampBits (nFn x) b)) (pref ++ [true]) := by
    intro it hit
    have ⟨hnd, hk, hcm⟩ := hcells it hit
    refine localScore_step hnd hk hcm _ (fun b₁ b₂ hb => ?_) hp
    refine hloc it hit _ _ fun c hc => ?_
    dsimp only [clampBits]; split_ifs; exact hb c hc; rfl
  clear hp hloc hcells
  generalize itemsFn x = ys at hpt ⊢
  induction ys with
  | nil => simp
  | cons y ys ih =>
      have hy := hpt y List.mem_cons_self
      have ihy := ih fun z hz => hpt z (List.mem_cons_of_mem y hz)
      simp only [List.map_cons, List.sum_cons]; omega

private theorem localListScore_final {α β : Type} {k : Nat} (nFn : α → Nat) (itemsFn : α → List β)
    (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α)
    (hloc : ∀ it ∈ itemsFn x, ∀ b₁ b₂ : Nat → Bool,
      (∀ c ∈ cellsFn x it, b₁ c = b₂ c) → evalFn it b₁ = evalFn it b₂)
    {S : List Bool} (hS : S.length = nFn x) :
    localListScore k nFn itemsFn cellsFn evalFn x S =
      2 ^ k * ((itemsFn x).countP fun it => evalFn it (fun c => S.getD c false)) := by
  dsimp only [localListScore]
  have hpt : ∀ it ∈ itemsFn x,
      localScore k (nFn x) (cellsFn x it) (fun b => evalFn it (clampBits (nFn x) b)) S =
        if evalFn it (fun c => S.getD c false) = true then 2 ^ k else 0 := by
    intro it hit
    have hloc' : ∀ b₁ b₂ : Nat → Bool, (∀ c ∈ cellsFn x it, b₁ c = b₂ c) →
        evalFn it (clampBits (nFn x) b₁) = evalFn it (clampBits (nFn x) b₂) := fun b₁ b₂ hb =>
      hloc it hit _ _ fun c hc => by dsimp only [clampBits]; split_ifs; exact hb c hc; rfl
    rw [localScore_final _ hloc' hS]
    have hclamp : evalFn it (clampBits (nFn x) fun c => S.getD c false) =
        evalFn it (fun c => S.getD c false) := by
      refine hloc it hit _ _ fun c _ => ?_
      dsimp only [clampBits]; split_ifs with hlt
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hclamp]
  clear hloc hS
  generalize itemsFn x = ys at hpt ⊢
  induction ys with
  | nil => simp
  | cons y ys ih =>
      have hy := hpt y List.mem_cons_self
      have ihy := ih fun z hz => hpt z (List.mem_cons_of_mem y hz)
      have hc := List.countP_cons (p := fun it : β => evalFn it fun c => S.getD c false) (a := y) (l := ys)
      rw [List.map_cons, List.sum_cons, hc, hy, ihy]
      cases evalFn y (fun c => S.getD c false)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]; omega

private def derandomizeLocalList {α β : Type} (k : Nat) (nFn : α → Nat) (itemsFn : α → List β)
    (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α) : List Bool :=
  (List.range (nFn x)).foldl
    (fun pref _ =>
      if decide (localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [false]) ≤
          localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [true]))
      then pref ++ [true] else pref ++ [false])
    []

private theorem derandomizeLocalList_foldl_spec {α β : Type} (k : Nat) (nFn : α → Nat) (itemsFn : α → List β)
    (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α)
    (hcells : ∀ it ∈ itemsFn x, (cellsFn x it).Nodup ∧ (cellsFn x it).length ≤ k ∧
      ∀ c ∈ cellsFn x it, c < nFn x)
    (hloc : ∀ it ∈ itemsFn x, ∀ b₁ b₂ : Nat → Bool,
      (∀ c ∈ cellsFn x it, b₁ c = b₂ c) → evalFn it b₁ = evalFn it b₂)
    (r : Nat) (hr : r ≤ nFn x) :
    let res := (List.range r).foldl
      (fun pref _ =>
        if decide (localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [false]) ≤
            localListScore k nFn itemsFn cellsFn evalFn x (pref ++ [true]))
        then pref ++ [true] else pref ++ [false]) []
    res.length = r ∧ localListScore k nFn itemsFn cellsFn evalFn x [] ≤
      localListScore k nFn itemsFn cellsFn evalFn x res := by
  induction r with
  | zero => simp
  | succ r ih =>
      have ⟨hlen, hmono⟩ := ih (Nat.le_of_succ_le hr)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      set pref := (List.range r).foldl _ []
      have hstep := localListScore_step nFn itemsFn cellsFn evalFn x hcells hloc (hlen ▸ hr)
      split_ifs with hle
      · simp only [decide_eq_true_eq] at hle; refine ⟨by simp [hlen], le_trans hmono ?_⟩; omega
      · simp only [decide_eq_true_eq, not_le] at hle; refine ⟨by simp [hlen], le_trans hmono ?_⟩; omega

private theorem derandomizeLocalList_bound {α β : Type} (k hitMin : Nat) (nFn : α → Nat)
    (itemsFn : α → List β) (cellsFn : α → β → List Nat) (evalFn : β → (Nat → Bool) → Bool) (x : α)
    (hcells : ∀ it ∈ itemsFn x, (cellsFn x it).Nodup ∧ (cellsFn x it).length ≤ k ∧
      ∀ c ∈ cellsFn x it, c < nFn x)
    (hloc : ∀ it ∈ itemsFn x, ∀ b₁ b₂ : Nat → Bool,
      (∀ c ∈ cellsFn x it, b₁ c = b₂ c) → evalFn it b₁ = evalFn it b₂)
    (hhit : ∀ it ∈ itemsFn x,
      hitMin ≤ localScore k (nFn x) (cellsFn x it) (fun b => evalFn it (clampBits (nFn x) b)) []) :
    (derandomizeLocalList k nFn itemsFn cellsFn evalFn x).length = nFn x ∧
      hitMin * (itemsFn x).length ≤
        2 ^ k * ((itemsFn x).countP fun it =>
          evalFn it (fun c => (derandomizeLocalList k nFn itemsFn cellsFn evalFn x).getD c false)) := by
  have ⟨hlen, hmono⟩ := derandomizeLocalList_foldl_spec k nFn itemsFn cellsFn evalFn x hcells hloc
    (nFn x) (le_refl _)
  refine ⟨hlen, ?_⟩
  have hfin := localListScore_final (k := k) nFn itemsFn cellsFn evalFn x hloc hlen
  have hnil_lb : hitMin * (itemsFn x).length ≤ localListScore k nFn itemsFn cellsFn evalFn x [] := by
    dsimp only [localListScore]; clear hlen hmono hfin hcells hloc
    generalize itemsFn x = ys at hhit ⊢
    induction ys with
    | nil => simp
    | cons y ys ih =>
        have hy := hhit y List.mem_cons_self
        have ihy := ih fun z hz => hhit z (List.mem_cons_of_mem y hz)
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
        omega
  exact le_trans hnil_lb (hmono.trans hfin.le)

private def localListScore_poly {α β : Type} {ca : ValCodec α} {cb : ValCodec β} (k capC capD : Nat)
    {nFn : α → Nat} {itemsFn : α → List β} {cellsFn : α → β → List Nat} {evalFn : β → (Nat → Bool) → Bool}
    (hn : PolyTime ca codecNat nFn)
    (hitems : PolyTime ca (codecList cb) itemsFn)
    (hcells : PolyTime (codecProd ca cb) (codecList codecNat) (fun q => cellsFn q.1 q.2))
    (hcells_le : ∀ x it, (cellsFn x it).length ≤ k)
    (_hitems_b : ∀ x : α, (itemsFn x).length ≤ capC * ((ca.encode x).size + 1) ^ capD)
    (heval : ∀ {γ : Type} {cg : ValCodec γ} (cC cD : Nat)
      {itFn : γ → β} {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat}
      {valsFn : γ → List Bool},
      PolyTime cg cb itFn → PolyTime cg codecNat mFn → PolyTime cg (codecList codecBool) prefFn →
      PolyTime cg (codecList codecNat) freeFn → PolyTime cg (codecList codecBool) valsFn →
      (∀ e, (freeFn e).length ≤ cC * ((cg.encode e).size + 1) ^ cD) →
      PolyTime cg codecBool
        (fun e => evalFn (itFn e) (clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))))) :
    PolyTime (codecProd ca (codecList codecBool)) codecNat
      (fun p => localListScore k nFn itemsFn cellsFn evalFn p.1 p.2) :=
  let cEnv := codecProd ca (codecList codecBool)
  let hX : PolyTime cEnv ca Prod.fst := ⟨.fst, fun _ => rfl⟩
  let hpref : PolyTime cEnv (codecList codecBool) Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hm : PolyTime cEnv codecNat (fun p => nFn p.1) :=
    ⟨.comp hn.prog .fst, fun p => by simp [PolyProg.eval, hn.spec p.1, cEnv, codecProd, Val.fst]⟩
  let hts := polyTime_comp hitems hX
  let cIn := codecProd cEnv cb
  let fstIn : PolyTime cIn cEnv Prod.fst := ⟨.fst, fun _ => rfl⟩
  let sndIn : PolyTime cIn cb Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hX' : PolyTime cIn ca (fun q => q.1.1) := polyTime_comp hX fstIn
  let hpref' : PolyTime cIn (codecList codecBool) (fun q => q.1.2) := polyTime_comp hpref fstIn
  let hm' : PolyTime cIn codecNat (fun q => nFn q.1.1) :=
    ⟨.comp hm.prog .fst, fun q => by simp [PolyProg.eval, hm.spec q.1, cIn, codecProd, Val.fst]⟩
  let hit' : PolyTime cIn cb (fun q => q.2) := sndIn
  let hcs0 := polyTime_comp hcells (polyTime_pair hX' hit')
  let hcs : PolyTime cIn (codecList codecNat) (fun q => cellsFn q.1.1 q.2) :=
    ⟨hcs0.prog, fun q => hcs0.spec q⟩
  let hm_r : PolyTime (codecProd cIn codecNat) codecNat (fun r => nFn r.1.1.1) :=
    ⟨.comp hm'.prog .fst, fun r => by simp [PolyProg.eval, hm'.spec r.1, codecProd, Val.fst]⟩
  let hprefLen := polyTime_listLen hpref'
  let hprefLen_r : PolyTime (codecProd cIn codecNat) codecNat (fun r => r.1.1.2.length) :=
    ⟨.comp hprefLen.prog .fst, fun r => by simp [PolyProg.eval, hprefLen.spec r.1, codecProd, Val.fst]⟩
  let sndRN : PolyTime (codecProd cIn codecNat) codecNat Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hfree_pred : PolyTime (codecProd cIn codecNat) codecBool
      (fun r => decide (r.1.1.2.length ≤ r.2) && decide (r.2 < nFn r.1.1.1)) :=
    polyTime_boolAnd (polyTime_natLe hprefLen_r sndRN) (polyTime_natLt sndRN hm_r)
  let hfree0 := polyTime_listFilter hcs hfree_pred
  let hfree : PolyTime cIn (codecList codecNat)
      (fun q => (cellsFn q.1.1 q.2).filter fun c => decide (q.1.2.length ≤ c) && decide (c < nFn q.1.1)) :=
    ⟨hfree0.prog, fun q => hfree0.spec q⟩
  let hfreeLen := polyTime_listLen hfree
  let hrows := polyTime_allBoolListsPrefix _ hfreeLen k
  let cLoop := codecProd cIn (codecList codecBool)
  let sndLoop : PolyTime cLoop (codecList codecBool) Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hit_loop : PolyTime cLoop cb (fun q => q.1.2) :=
    ⟨.comp hit'.prog .fst, fun q => by
      dsimp only [cLoop]; simp only [PolyProg.eval, codecProd, Val.fst]; exact hit'.spec q.1⟩
  let hm_loop : PolyTime cLoop codecNat (fun q => nFn q.1.1.1) :=
    ⟨.comp hm'.prog .fst, fun q => by
      dsimp only [cLoop]; simp only [PolyProg.eval, codecProd, Val.fst]; exact hm'.spec q.1⟩
  let hpref_loop : PolyTime cLoop (codecList codecBool) (fun q => q.1.1.2) :=
    ⟨.comp hpref'.prog .fst, fun q => by
      dsimp only [cLoop]; simp only [PolyProg.eval, codecProd, Val.fst]; exact hpref'.spec q.1⟩
  let hfree_loop : PolyTime cLoop (codecList codecNat) (fun q =>
      (cellsFn q.1.1.1 q.1.2).filter fun c => decide (q.1.1.2.length ≤ c) && decide (c < nFn q.1.1.1)) :=
    ⟨.comp hfree.prog .fst, fun q => by
      dsimp only [cLoop]; simp only [PolyProg.eval, codecProd, Val.fst]; exact hfree.spec q.1⟩
  let heval_loop := heval k 0 hit_loop hm_loop hpref_loop hfree_loop sndLoop
    (fun q => by
      simp only [Nat.pow_zero, Nat.mul_one]
      exact le_trans (List.length_filter_le _ _) (hcells_le q.1.1.1 q.1.2))
  let hhits := polyTime_listCountP (p := fun q vals =>
      evalFn q.2 (clampBits (nFn q.1.1) (lookupPrefixAssign q.1.2
        ((cellsFn q.1.1 q.2).filter fun c => decide (q.1.2.length ≤ c) && decide (c < nFn q.1.1)) vals)))
    hrows heval_loop
  let hterm : PolyTime cIn codecNat (fun q =>
      localScore k (nFn q.1.1) (cellsFn q.1.1 q.2)
        (fun b => evalFn q.2 (clampBits (nFn q.1.1) b)) q.1.2) :=
    let h := polyTime_natMul hhits (polyTime_pow2Sub k hfreeLen)
    ⟨h.prog, fun q => by
      have hs := h.spec q
      have hfl : ((cellsFn q.1.1 q.2).filter
          fun c => decide (q.1.2.length ≤ c) && decide (c < nFn q.1.1)).length ≤ k :=
        le_trans (List.length_filter_le _ _) (hcells_le q.1.1 q.2)
      have hfilt : ((cellsFn q.1.1 q.2).filter
          fun c => decide (q.1.2.length ≤ c) && decide (c < nFn q.1.1)) =
          ((cellsFn q.1.1 q.2).filter fun c => decide (q.1.2.length ≤ c && c < nFn q.1.1)) := by
        congr 1; ext c
        by_cases h1 : q.1.2.length ≤ c <;> by_cases h2 : c < nFn q.1.1 <;> simp [h1, h2]
      simp only [hfl, ↓reduceIte] at hs
      rw [hs]; congr 1; dsimp only [localScore]; simp only [hfilt]⟩
  let hmap := polyTime_listMap (γ := α × List Bool) (α := β) (β := Nat) (cg := cEnv) (ca := cb)
    (cb := codecNat) (f := fun p it =>
      localScore k (nFn p.1) (cellsFn p.1 it) (fun b => evalFn it (clampBits (nFn p.1) b)) p.2) hts hterm
  let hsum := polyTime_listSum hmap
  ⟨hsum.prog, fun p => hsum.spec p⟩

private def derandomizeLocalList_poly {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    (k capC capD : Nat) {nFn : α → Nat} {itemsFn : α → List β}
    {cellsFn : α → β → List Nat} {evalFn : β → (Nat → Bool) → Bool}
    (hn : PolyTime ca codecNat nFn)
    (hitems : PolyTime ca (codecList cb) itemsFn)
    (hcells : PolyTime (codecProd ca cb) (codecList codecNat) (fun q => cellsFn q.1 q.2))
    (hcells_le : ∀ x it, (cellsFn x it).length ≤ k)
    (hn_b : ∀ x : α, nFn x ≤ capC * ((ca.encode x).size + 1) ^ capD)
    (hitems_b : ∀ x : α, (itemsFn x).length ≤ capC * ((ca.encode x).size + 1) ^ capD)
    (heval : ∀ {γ : Type} {cg : ValCodec γ} (cC cD : Nat)
      {itFn : γ → β} {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat}
      {valsFn : γ → List Bool},
      PolyTime cg cb itFn → PolyTime cg codecNat mFn → PolyTime cg (codecList codecBool) prefFn →
      PolyTime cg (codecList codecNat) freeFn → PolyTime cg (codecList codecBool) valsFn →
      (∀ e, (freeFn e).length ≤ cC * ((cg.encode e).size + 1) ^ cD) →
      PolyTime cg codecBool
        (fun e => evalFn (itFn e) (clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))))) :
    PolyTime ca (codecList codecBool) (derandomizeLocalList k nFn itemsFn cellsFn evalFn) :=
  let hscore := localListScore_poly k capC capD hn hitems hcells hcells_le hitems_b heval
  let hrange := polyTime_rangeBounded capC capD hn hn_b
  let cStep := codecProd ca (codecProd (codecList codecBool) codecNat)
  let hX := polyTime_fst (polyTime_id cStep)
  let hpref := polyTime_fst (polyTime_snd (polyTime_id cStep))
  let hF := polyTime_comp hscore
    (polyTime_pair hX (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [false])))
  let hT := polyTime_comp hscore
    (polyTime_pair hX (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [true])))
  let hstep := polyTime_ite (polyTime_natLe hF hT)
    (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [true]))
    (polyTime_listAppend hpref (polyTime_const _ (codecList codecBool) [false]))
  polyTime_listFoldExact (3 * capC + 3) capD hrange (polyTime_const _ (codecList codecBool) ([] : List Bool))
    hstep fun x pref hpref_pfx => by
      rcases hpref_pfx with ⟨q, hq⟩
      have hlen_p : pref.length ≤ nFn x := by
        have := congrArg List.length hq; simp only [List.length_append, List.length_range] at this; omega
      have hlen_fold : ∀ (ls : List Nat) (acc : List Bool),
          (ls.foldl (fun p _ =>
            if decide (localListScore k nFn itemsFn cellsFn evalFn x (p ++ [false]) ≤
                localListScore k nFn itemsFn cellsFn evalFn x (p ++ [true])) = true
            then p ++ [true] else p ++ [false]) acc).length = acc.length + ls.length := by
        intro ls; induction ls with
        | nil => intro acc; simp
        | cons _ ls ih => intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp <;> omega
      have hsz_pref := listBool_encode_size_le (pref.foldl (fun p _ =>
        if decide (localListScore k nFn itemsFn cellsFn evalFn x (p ++ [false]) ≤
            localListScore k nFn itemsFn cellsFn evalFn x (p ++ [true])) = true
        then p ++ [true] else p ++ [false]) [])
      rw [hlen_fold, List.length_nil, Nat.zero_add] at hsz_pref
      have hsz_x : (ca.encode x).size ≤
          (Val.pair (ca.encode x) ((codecList codecNat).encode (List.range (nFn x)))).size := by
        simp [Val.size]; omega
      set P := ((Val.pair (ca.encode x) ((codecList codecNat).encode (List.range (nFn x)))).size + 1) ^ capD
      have hpow_le : ((ca.encode x).size + 1) ^ capD ≤ P := Nat.pow_le_pow_left (by omega) capD
      have hone : 1 ≤ P := Nat.one_le_pow capD _ (Nat.succ_pos _)
      have h3 : 3 * nFn x ≤ 3 * capC * P := by
        calc 3 * nFn x ≤ 3 * (capC * ((ca.encode x).size + 1) ^ capD) := Nat.mul_le_mul_left 3 (hn_b x)
          _ = (3 * capC) * ((ca.encode x).size + 1) ^ capD := (Nat.mul_assoc _ _ _).symm
          _ ≤ (3 * capC) * P := Nat.mul_le_mul_left _ hpow_le
      calc _ ≤ 3 * pref.length + 2 := hsz_pref
        _ ≤ 3 * nFn x + 2 := by omega
        _ ≤ 3 * capC * P + 2 * P := Nat.add_le_add h3 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left 2 hone)
        _ ≤ (3 * capC + 3) * P := by ring_nf; omega

private def litEvalBits (bits : Nat → Bool) (l : Lit) : Bool :=
  let v := bits l.var; if l.neg then !v else v

private def polyTime_litEvalLookup {γ : Type} {cg : ValCodec γ} (cC cD : Nat)
    {lFn : γ → Lit} {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool}
    (hl : PolyTime cg codecLit lFn) (hm : PolyTime cg codecNat mFn)
    (hpref : PolyTime cg (codecList codecBool) prefFn) (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hfree_b : ∀ e, (freeFn e).length ≤ cC * ((cg.encode e).size + 1) ^ cD) :
    PolyTime cg codecBool
      (fun e => litEvalBits (clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))) (lFn e)) :=
  let hv := polyTime_lookupClamped cC cD hm hpref hfree hvals (polyTime_comp litVarPoly hl) hfree_b
  let h := polyTime_ite (polyTime_comp litNegPoly hl) (polyTime_boolNot hv) hv
  ⟨h.prog, fun e => by simpa [litEvalBits] using h.spec e⟩

private def cnf3EvalLookupPoly {γ : Type} {cg : ValCodec γ} (cC cD : Nat)
    {clFn : γ → Clause3} {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool}
    (hcl : PolyTime cg codecClause3 clFn) (hm : PolyTime cg codecNat mFn)
    (hpref : PolyTime cg (codecList codecBool) prefFn) (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hfree_b : ∀ e, (freeFn e).length ≤ cC * ((cg.encode e).size + 1) ^ cD) :
    PolyTime cg codecBool (fun e =>
      let t := (clFn e).toTriple
      let b := clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))
      litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2) :=
  let ht := polyTime_comp clause3TriplePoly hcl
  polyTime_boolOr
    (polyTime_boolOr
      (polyTime_litEvalLookup cC cD (polyTime_fst ht) hm hpref hfree hvals hfree_b)
      (polyTime_litEvalLookup cC cD (polyTime_fst (polyTime_snd ht)) hm hpref hfree hvals hfree_b))
    (polyTime_litEvalLookup cC cD (polyTime_snd (polyTime_snd ht)) hm hpref hfree hvals hfree_b)

private theorem optVal_le_clauses_max3SAT (x : CNF3Inst) : max3SAT.optVal x ≤ x.clauses.length := by
  rcases max3SAT.optVal_attained x with ⟨S, _, hSe⟩
  rw [← hSe]; exact List.countP_le_length

private theorem optVal_le_clauses_max2SAT (x : CNF2Inst) : max2SAT.optVal x ≤ x.clauses.length := by
  rcases max2SAT.optVal_attained x with ⟨S, _, hSe⟩
  rw [← hSe]; exact List.countP_le_length

private theorem optVal_le_edges_maxCut (G : GraphInst) : maxCut.optVal G ≤ G.val.edges.length := by
  rcases maxCut.optVal_attained G with ⟨S, _, hSe⟩
  rw [← hSe]; exact List.countP_le_length

private theorem lookupPrefixAssign_nil_of_nodup {cells : List Nat} (hnd : cells.Nodup) {vals : List Bool}
    {i : Nat} (hi : i < cells.length) :
    lookupPrefixAssign [] cells vals (cells.getD i 0) = vals.getD i false := by
  dsimp only [lookupPrefixAssign]; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
  have hci : cells.getD i 0 = cells[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hci]
  cases hv : vals.getD i false
  · rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨j, hj_mem, hcond⟩
    have hj : j < cells.length := List.mem_range.mp hj_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hcj : cells.getD j 0 = cells[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hcj] at hcond
    have heq : j = i := hnd.getElem_inj_iff.mp hcond.1
    subst heq; rw [hv] at hcond; exact absurd hcond.2 (by decide)
  · rw [List.any_eq_true]; refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hci], hv⟩

private theorem countP_half_single_lit (m : Nat) (cells : List Nat) (hnd : cells.Nodup) (hk : cells.length ≤ 3)
    (hcm : ∀ c ∈ cells, c < m) (l : Lit) (hl : l.var ∈ cells) :
    4 ≤ (allBoolLists cells.length).countP (fun vals =>
      litEvalBits (clampBits m (lookupPrefixAssign [] cells vals)) l) * 2 ^ (3 - cells.length) := by
  rcases List.getElem_of_mem hl with ⟨i, hi, hiv⟩
  have hcl : cells.getD i 0 = l.var := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hiv
  have hvar : ∀ vals : List Bool,
      litEvalBits (clampBits m (lookupPrefixAssign [] cells vals)) l =
        if l.neg then !(vals.getD i false) else vals.getD i false := fun vals => by
    have hlt : l.var < m := hcm _ hl
    dsimp only [litEvalBits, clampBits]; simp only [hlt, ↓reduceIte]
    have hlk := lookupPrefixAssign_nil_of_nodup hnd hi (vals := vals)
    rw [hcl] at hlk; rw [hlk]
  have hsplit := countP_allBoolLists_split_bit hi (fun _ : List Bool => true) (fun _ _ => rfl)
  have htotal : (allBoolLists cells.length).countP (fun _ => true) = 2 ^ cells.length := by
    clear hsplit hiv hcl hcm hk hnd
    generalize cells.length = N
    rw [List.countP_true]
    induction N with | zero => simp [allBoolLists] | succ k ih => simp [allBoolLists, ih, Nat.pow_succ]; omega
  have hs1 := hsplit.1; have hs2 := hsplit.2
  simp only [Bool.true_and] at hs1 hs2
  rw [htotal] at hs2
  have hexp : 2 ^ cells.length = 2 * 2 ^ (cells.length - 1) := by
    have hclen : cells.length = (cells.length - 1) + 1 := by omega
    calc 2 ^ cells.length = 2 ^ ((cells.length - 1) + 1) := congrArg (2 ^ ·) hclen
      _ = 2 ^ (cells.length - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (cells.length - 1) := Nat.mul_comm _ _
  have htrue : (allBoolLists cells.length).countP (fun vals => decide (vals.getD i false = true)) =
      2 ^ (cells.length - 1) := by omega
  have hfalse : (allBoolLists cells.length).countP (fun vals => decide (vals.getD i false = false)) =
      2 ^ (cells.length - 1) := by omega
  have hcnt : (allBoolLists cells.length).countP
      (fun vals => litEvalBits (clampBits m (lookupPrefixAssign [] cells vals)) l) =
      2 ^ (cells.length - 1) := by
    cases hneg : l.neg
    · convert htrue using 2; ext vals; rw [hvar, hneg]; cases vals.getD i false <;> rfl
    · convert hfalse using 2; ext vals; rw [hvar, hneg]; cases vals.getD i false <;> rfl
  rw [hcnt, ← Nat.pow_add]
  have hexp : cells.length - 1 + (3 - cells.length) = 2 := by omega
  rw [hexp]

/-- **Tight `7/8`-Approximation for `MAX-E3SAT` (`py91_maxE3SAT_seven_eighths_approx`):**
Every `MAX-E3SAT` clause has 3 distinct variables, so a uniform random assignment satisfies `7/8`
of all clauses in expectation, and `derandomizeLocalList` realizes `7/8 · OPT` deterministically in `PolyTime`. -/
def py91_maxE3SAT_seven_eighths_approx : ConstApprox maxE3SAT (7 / 8 : Rat) where
  c_pos := by norm_num
  c_le_one := by norm_num
  alg := derandomizeLocalList 3 (fun x => x.val.numVars) (fun x => x.val.clauses)
    (fun _ cl => [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var])
    (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2)
  alg_poly :=
    derandomizeLocalList_poly 3 1 1
      (polyTime_comp cnf3NumVarsPoly (polyTime_subtypeVal _ _))
      (polyTime_comp cnf3ClausesPoly (polyTime_subtypeVal _ _))
      (let ht := polyTime_comp clause3TriplePoly (polyTime_snd (polyTime_id _))
       let v1 := polyTime_comp litVarPoly (polyTime_fst ht)
       let v2 := polyTime_comp litVarPoly (polyTime_fst (polyTime_snd ht))
       let v3 := polyTime_comp litVarPoly (polyTime_snd (polyTime_snd ht))
       polyTime_listCons v1 (polyTime_listCons v2 (polyTime_listCons v3 (polyTime_const _ (codecList codecNat) []))))
      (fun _ cl => by simp)
      (fun x => by
        have ⟨h1, _⟩ := cnf3Inst_size_bounds x.val
        have hs : (codecCNF3Inst.encode x.val).size = (maxE3SAT.instCodec.encode x).size := rfl
        rw [hs] at h1; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun x => by
        have ⟨_, h2⟩ := cnf3Inst_size_bounds x.val
        have hs : (codecCNF3Inst.encode x.val).size = (maxE3SAT.instCodec.encode x).size := rfl
        rw [hs] at h2; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun cC cD _ _ _ _ _ => cnf3EvalLookupPoly cC cD)
  alg_valid x := by
    simp only [maxE3SAT, restrictProblem, max3SAT, decide_eq_true_eq]
    exact (derandomizeLocalList_bound 3 0 _ _ _ _ x
      (fun cl hcl => by
        have hd : cl.distinctVars = true := (List.all_eq_true.mp x.property) cl hcl
        cases cl with
        | c1 _ => simp [Clause3.distinctVars] at hd
        | c2 _ _ => simp [Clause3.distinctVars] at hd
        | c3 l1 l2 l3 =>
            simp only [Clause3.distinctVars, Bool.and_eq_true, decide_eq_true_eq] at hd
            have hvars := x.val.vars_lt (.c3 l1 l2 l3) hcl
            refine ⟨by simp [Clause3.toTriple, hd.1.1, hd.1.2, hd.2], by simp, fun c hc => ?_⟩
            simp only [Clause3.toTriple, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact hvars l1 (by simp [Clause3.lits])
            · exact hvars l2 (by simp [Clause3.lits])
            · exact hvars l3 (by simp [Clause3.lits]))
      (fun cl _ b₁ b₂ hb => by
        simp only [litEvalBits]
        rw [hb _ List.mem_cons_self, hb _ (List.mem_cons_of_mem _ List.mem_cons_self),
          hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))])
      (fun _ _ => Nat.zero_le _)).1
  alg_ratio x := by
    have hcells : ∀ cl ∈ x.val.clauses, ([cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var].Nodup ∧
        [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var].length ≤ 3 ∧
        ∀ c ∈ [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var], c < x.val.numVars) := by
      intro cl hcl
      have hd : cl.distinctVars = true := (List.all_eq_true.mp x.property) cl hcl
      cases cl with
      | c1 _ => simp [Clause3.distinctVars] at hd
      | c2 _ _ => simp [Clause3.distinctVars] at hd
      | c3 l1 l2 l3 =>
          simp only [Clause3.distinctVars, Bool.and_eq_true, decide_eq_true_eq] at hd
          have hvars := x.val.vars_lt (.c3 l1 l2 l3) hcl
          refine ⟨by simp [Clause3.toTriple, hd.1.1, hd.1.2, hd.2], by simp, fun c hc => ?_⟩
          simp only [Clause3.toTriple, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact hvars l1 (by simp [Clause3.lits])
          · exact hvars l2 (by simp [Clause3.lits])
          · exact hvars l3 (by simp [Clause3.lits])
    have hloc : ∀ cl ∈ x.val.clauses, ∀ b₁ b₂ : Nat → Bool,
        (∀ c ∈ [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var], b₁ c = b₂ c) →
        (let t := cl.toTriple; litEvalBits b₁ t.1 || litEvalBits b₁ t.2.1 || litEvalBits b₁ t.2.2) =
        (let t := cl.toTriple; litEvalBits b₂ t.1 || litEvalBits b₂ t.2.1 || litEvalBits b₂ t.2.2) := by
      intro cl _ b₁ b₂ hb; dsimp only
      simp only [litEvalBits, hb _ List.mem_cons_self,
        hb _ (List.mem_cons_of_mem _ List.mem_cons_self),
        hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    have hhit : ∀ cl ∈ x.val.clauses, 7 ≤ localScore 3 x.val.numVars
        [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var]
        (fun b => let t := cl.toTriple; let b' := clampBits x.val.numVars b
          litEvalBits b' t.1 || litEvalBits b' t.2.1 || litEvalBits b' t.2.2) [] := by
      intro cl hcl; have ⟨hnd, _, hcm⟩ := hcells cl hcl; dsimp only [localScore]
      rw [List.filter_eq_self.mpr fun c hc => by simp [hcm c hc]]
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      let cs := [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var]
      have hsub : ∀ (i : Nat) (hi : i < 3) (l : Lit) (hlm : l.var ∈ cs),
          l.var = cs.getD i 0 → ∀ vals,
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] cs vals)) l =
          if l.neg then !(vals.getD i false) else vals.getD i false := fun i hi l hlm heq vals => by
        dsimp only [litEvalBits, clampBits]; simp only [hcm l.var hlm, ↓reduceIte]
        have hlk := lookupPrefixAssign_nil_of_nodup hnd (i := i) (by simpa [cs] using hi) (vals := vals)
        rw [← heq] at hlk; change lookupPrefixAssign [] cs vals l.var = vals.getD i false at hlk; rw [hlk]
      have heq_f : (fun vals : List Bool =>
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] cs vals)) cl.toTriple.1 ||
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] cs vals)) cl.toTriple.2.1 ||
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] cs vals)) cl.toTriple.2.2) =
          (fun vals : List Bool =>
            (if cl.toTriple.1.neg then !(vals.getD 0 false) else vals.getD 0 false) ||
            (if cl.toTriple.2.1.neg then !(vals.getD 1 false) else vals.getD 1 false) ||
            (if cl.toTriple.2.2.neg then !(vals.getD 2 false) else vals.getD 2 false)) := by
        ext vals
        rw [hsub 0 (by omega) cl.toTriple.1 List.mem_cons_self rfl,
          hsub 1 (by omega) cl.toTriple.2.1 (List.mem_cons_of_mem _ List.mem_cons_self) rfl,
          hsub 2 (by omega) cl.toTriple.2.2
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl]
      rw [heq_f]; cases cl.toTriple.1.neg <;> cases cl.toTriple.2.1.neg <;> cases cl.toTriple.2.2.neg <;> decide
    have ⟨_, hbound⟩ := derandomizeLocalList_bound 3 7 (fun x => x.val.numVars) (fun x => x.val.clauses)
      (fun _ cl => [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var])
      (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2)
      x hcells hloc hhit
    have hopt_le : maxE3SAT.optVal x ≤ x.val.clauses.length := optVal_le_clauses_max3SAT x.val
    let sol := derandomizeLocalList 3 (fun x => x.val.numVars) (fun x => x.val.clauses)
      (fun _ cl => [cl.toTriple.1.var, cl.toTriple.2.1.var, cl.toTriple.2.2.var])
      (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2) x
    change 7 * x.val.clauses.length ≤ 2 ^ 3 * maxE3SAT.val x sol at hbound
    have hnat : 7 * maxE3SAT.optVal x ≤ 8 * maxE3SAT.val x sol := by omega
    have hq : (7 : Rat) * (maxE3SAT.optVal x : Rat) ≤ (8 : Rat) * (maxE3SAT.val x sol : Rat) := by
      exact_mod_cast hnat
    have h78 : (7 / 8 : Rat) * (maxE3SAT.optVal x : Rat) ≤ (maxE3SAT.val x sol : Rat) := by linarith
    exact h78

private theorem countP_or_mono {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP p ≤ xs.countP fun x => p x || q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

private theorem max3SAT_half_alg_bound (x : CNF3Inst) :
    let sol := derandomizeLocalList 3 CNF3Inst.numVars CNF3Inst.clauses
      (fun _ cl => listDedupNat (cl.lits.map Lit.var))
      (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2) x
    sol.length = x.numVars ∧ 4 * x.clauses.length ≤ 8 * max3SAT.val x sol := by
  have hcells : ∀ cl ∈ x.clauses, (listDedupNat (cl.lits.map Lit.var)).Nodup ∧
      (listDedupNat (cl.lits.map Lit.var)).length ≤ 3 ∧
      ∀ c ∈ listDedupNat (cl.lits.map Lit.var), c < x.numVars := by
    intro cl hcl; have ⟨hnd, hmem, hlen⟩ := listDedupNat_spec (cl.lits.map Lit.var)
    refine ⟨hnd, le_trans hlen (by cases cl <;> simp [Clause3.lits]), fun c hc => ?_⟩
    rcases List.mem_map.mp ((hmem c).mp hc) with ⟨l, hl, rfl⟩; exact x.vars_lt cl hcl l hl
  have hloc : ∀ cl ∈ x.clauses, ∀ b₁ b₂ : Nat → Bool,
      (∀ c ∈ listDedupNat (cl.lits.map Lit.var), b₁ c = b₂ c) →
      (let t := cl.toTriple; litEvalBits b₁ t.1 || litEvalBits b₁ t.2.1 || litEvalBits b₁ t.2.2) =
      (let t := cl.toTriple; litEvalBits b₂ t.1 || litEvalBits b₂ t.2.1 || litEvalBits b₂ t.2.2) := by
    intro cl _ b₁ b₂ hb; dsimp only; simp only [litEvalBits]
    have hm := (listDedupNat_spec (cl.lits.map Lit.var)).2.1
    have h1 := hb _ ((hm _).mpr (List.mem_map.mpr ⟨cl.toTriple.1,
      by cases cl <;> simp [Clause3.lits, Clause3.toTriple], rfl⟩))
    have h2 := hb _ ((hm _).mpr (List.mem_map.mpr ⟨cl.toTriple.2.1,
      by cases cl <;> simp [Clause3.lits, Clause3.toTriple], rfl⟩))
    have h3 := hb _ ((hm _).mpr (List.mem_map.mpr ⟨cl.toTriple.2.2,
      by cases cl <;> simp [Clause3.lits, Clause3.toTriple], rfl⟩))
    rw [h1, h2, h3]
  have hhit : ∀ cl ∈ x.clauses, 4 ≤ localScore 3 x.numVars (listDedupNat (cl.lits.map Lit.var))
      (fun b => let t := cl.toTriple; let b' := clampBits x.numVars b
        litEvalBits b' t.1 || litEvalBits b' t.2.1 || litEvalBits b' t.2.2) [] := by
    intro cl hcl; have ⟨hnd, h3, hcm⟩ := hcells cl hcl; dsimp only [localScore]
    rw [List.filter_eq_self.mpr fun c hc => by simp [hcm c hc]]
    have hv1 : cl.toTriple.1.var ∈ listDedupNat (cl.lits.map Lit.var) := ((listDedupNat_spec _).2.1 _).mpr
      (List.mem_map.mpr ⟨cl.toTriple.1, by cases cl <;> simp [Clause3.lits, Clause3.toTriple], rfl⟩)
    have hmono := le_trans
      (countP_or_mono (allBoolLists (listDedupNat (cl.lits.map Lit.var)).length)
        (fun vals => litEvalBits (clampBits x.numVars (lookupPrefixAssign [] (listDedupNat (cl.lits.map Lit.var)) vals))
          cl.toTriple.1)
        (fun vals => litEvalBits (clampBits x.numVars (lookupPrefixAssign [] (listDedupNat (cl.lits.map Lit.var)) vals))
          cl.toTriple.2.1))
      (countP_or_mono (allBoolLists (listDedupNat (cl.lits.map Lit.var)).length)
        (fun vals => let b := clampBits x.numVars (lookupPrefixAssign [] (listDedupNat (cl.lits.map Lit.var)) vals)
          litEvalBits b cl.toTriple.1 || litEvalBits b cl.toTriple.2.1)
        (fun vals => litEvalBits (clampBits x.numVars (lookupPrefixAssign [] (listDedupNat (cl.lits.map Lit.var)) vals))
          cl.toTriple.2.2))
    exact le_trans (countP_half_single_lit x.numVars _ hnd h3 hcm cl.toTriple.1 hv1) (Nat.mul_le_mul_right _ hmono)
  have ⟨hlen, hbound⟩ := derandomizeLocalList_bound 3 4 CNF3Inst.numVars CNF3Inst.clauses
    (fun _ cl => listDedupNat (cl.lits.map Lit.var))
    (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2)
    x hcells hloc hhit
  exact ⟨hlen, hbound⟩

/-- **Tight `1/2`-Approximation for General `MAX-3SAT` (`py91_max3SAT_half_approx`):**
For every `CNF3Inst` clause `cl` (even unit clauses or clauses with duplicate variables), at least
half of all assignments satisfy its first literal, so `derandomizeLocalList` deterministically
achieves at least `|clauses| / 2 ≥ OPT / 2`. -/
def py91_max3SAT_half_approx : ConstApprox max3SAT (1 / 2 : Rat) where
  c_pos := by norm_num
  c_le_one := by norm_num
  alg := derandomizeLocalList 3 CNF3Inst.numVars CNF3Inst.clauses
    (fun _ cl => listDedupNat (cl.lits.map Lit.var))
    (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2)
  alg_poly :=
    derandomizeLocalList_poly 3 1 1 cnf3NumVarsPoly cnf3ClausesPoly
      (polyTime_listDedupNat (polyTime_listMap
        (polyTime_comp clause3LitsPoly (polyTime_snd (polyTime_id _)))
        (polyTime_comp litVarPoly (polyTime_snd (polyTime_id _)))))
      (fun _ cl => le_trans (listDedupNat_spec _).2.2 (by cases cl <;> simp [Clause3.lits]))
      (fun x => by have ⟨h1, _⟩ := cnf3Inst_size_bounds x; simp only [max3SAT, Nat.pow_one, Nat.one_mul]; omega)
      (fun x => by have ⟨_, h2⟩ := cnf3Inst_size_bounds x; simp only [max3SAT, Nat.pow_one, Nat.one_mul]; omega)
      (fun cC cD _ _ _ _ _ => cnf3EvalLookupPoly cC cD)
  alg_valid x := by simp only [max3SAT, decide_eq_true_eq]; exact (max3SAT_half_alg_bound x).1
  alg_ratio x := by
    have hopt_le := optVal_le_clauses_max3SAT x
    have h4 := (max3SAT_half_alg_bound x).2
    let sol := derandomizeLocalList 3 CNF3Inst.numVars CNF3Inst.clauses
      (fun _ cl => listDedupNat (cl.lits.map Lit.var))
      (fun cl b => let t := cl.toTriple; litEvalBits b t.1 || litEvalBits b t.2.1 || litEvalBits b t.2.2) x
    have hnat : max3SAT.optVal x ≤ 2 * max3SAT.val x sol := by
      have h4' : 4 * x.clauses.length ≤ 8 * max3SAT.val x sol := h4
      omega
    have hq : (max3SAT.optVal x : Rat) ≤ (2 : Rat) * (max3SAT.val x sol : Rat) := by exact_mod_cast hnat
    have h12 : (1 / 2 : Rat) * (max3SAT.optVal x : Rat) ≤ (max3SAT.val x sol : Rat) := by linarith
    exact h12

/-- Classic Johnson / PY91 invariant: `x.clauses.length ≤ 2 * max3SAT.optVal x` for every `CNF3Inst`. -/
theorem optVal_max3SAT_ge_half_clauses (x : CNF3Inst) : x.clauses.length ≤ 2 * max3SAT.optVal x := by
  have h1 := (max3SAT_half_alg_bound x).2
  have h2 := max3SAT.val_le_optVal (py91_max3SAT_half_approx.alg_valid x)
  have h1' : 4 * x.clauses.length ≤ 8 * max3SAT.val x (py91_max3SAT_half_approx.alg x) := h1
  have h2' : max3SAT.val x (py91_max3SAT_half_approx.alg x) ≤ max3SAT.optVal x := h2
  omega

private def clause2L1Poly : PolyTime codecClause2 codecLit Clause2.l1 :=
  ⟨.fst, fun cl => by simp [PolyProg.eval, codecClause2, Val.fst]⟩

private def clause2L2Poly : PolyTime codecClause2 codecLit Clause2.l2 :=
  ⟨.snd, fun cl => by simp [PolyProg.eval, codecClause2, Val.snd]⟩

private def cnf2EvalLookupPoly {γ : Type} {cg : ValCodec γ} (cC cD : Nat)
    {clFn : γ → Clause2} {mFn : γ → Nat} {prefFn : γ → List Bool} {freeFn : γ → List Nat} {valsFn : γ → List Bool}
    (hcl : PolyTime cg codecClause2 clFn) (hm : PolyTime cg codecNat mFn)
    (hpref : PolyTime cg (codecList codecBool) prefFn) (hfree : PolyTime cg (codecList codecNat) freeFn)
    (hvals : PolyTime cg (codecList codecBool) valsFn)
    (hfree_b : ∀ e, (freeFn e).length ≤ cC * ((cg.encode e).size + 1) ^ cD) :
    PolyTime cg codecBool (fun e =>
      let b := clampBits (mFn e) (lookupPrefixAssign (prefFn e) (freeFn e) (valsFn e))
      litEvalBits b (clFn e).l1 || litEvalBits b (clFn e).l2) :=
  polyTime_boolOr
    (polyTime_litEvalLookup cC cD (polyTime_comp clause2L1Poly hcl) hm hpref hfree hvals hfree_b)
    (polyTime_litEvalLookup cC cD (polyTime_comp clause2L2Poly hcl) hm hpref hfree hvals hfree_b)

/-- **Tight `1/2`-Approximation for General `MAX-2SAT` (`py91_max2SAT_half_approx`):**
Satisfies at least `1/2` of all clauses (`≥ OPT / 2`) deterministically in `PolyTime`. -/
def py91_max2SAT_half_approx : ConstApprox max2SAT (1 / 2 : Rat) where
  c_pos := by norm_num
  c_le_one := by norm_num
  alg := derandomizeLocalList 2 CNF2Inst.numVars CNF2Inst.clauses
    (fun _ cl => listDedupNat [cl.l1.var, cl.l2.var])
    (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2)
  alg_poly :=
    derandomizeLocalList_poly 2 1 1 cnf2NumVarsPoly cnf2ClausesPoly
      (let hcl := polyTime_snd (polyTime_id (codecProd codecCNF2Inst codecClause2))
       polyTime_listDedupNat (polyTime_listCons (polyTime_comp litVarPoly (polyTime_comp clause2L1Poly hcl))
         (polyTime_listCons (polyTime_comp litVarPoly (polyTime_comp clause2L2Poly hcl))
           (polyTime_const _ (codecList codecNat) []))))
      (fun _ cl => le_trans (listDedupNat_spec _).2.2 (by simp))
      (fun x => by have ⟨h1, _⟩ := cnf2Inst_size_bounds x; simp only [max2SAT, Nat.pow_one, Nat.one_mul]; omega)
      (fun x => by have ⟨_, h2⟩ := cnf2Inst_size_bounds x; simp only [max2SAT, Nat.pow_one, Nat.one_mul]; omega)
      (fun {_} {_} cC cD {_} {_} {_} {_} {_} hcl hm hpref hfree hvals hb =>
        cnf2EvalLookupPoly cC cD hcl hm hpref hfree hvals hb)
  alg_valid x := by
    simp only [max2SAT, decide_eq_true_eq]
    exact (derandomizeLocalList_bound 2 0 _ _ _ _ x
      (fun cl hcl => by
        have ⟨hnd, hmem, hlen⟩ := listDedupNat_spec [cl.l1.var, cl.l2.var]
        have hlt := x.vars_lt cl hcl
        refine ⟨hnd, le_trans hlen (by simp), fun c hc => ?_⟩
        rcases by simpa using (hmem c).mp hc with rfl | rfl <;> tauto)
      (fun cl _ b₁ b₂ hb => by
        have hmem := (listDedupNat_spec [cl.l1.var, cl.l2.var]).2.1
        simp only [litEvalBits]
        rw [hb _ ((hmem _).mpr List.mem_cons_self),
          hb _ ((hmem _).mpr (List.mem_cons_of_mem _ List.mem_cons_self))])
      (fun _ _ => Nat.zero_le _)).1
  alg_ratio x := by
    have hcells : ∀ cl ∈ x.clauses, (listDedupNat [cl.l1.var, cl.l2.var]).Nodup ∧
        (listDedupNat [cl.l1.var, cl.l2.var]).length ≤ 2 ∧
        ∀ c ∈ listDedupNat [cl.l1.var, cl.l2.var], c < x.numVars := fun cl hcl => by
      have ⟨hnd, hmem, hlen⟩ := listDedupNat_spec [cl.l1.var, cl.l2.var]
      have hlt := x.vars_lt cl hcl
      refine ⟨hnd, le_trans hlen (by simp), fun c hc => ?_⟩
      rcases by simpa using (hmem c).mp hc with rfl | rfl <;> tauto
    have hloc : ∀ cl ∈ x.clauses, ∀ b₁ b₂ : Nat → Bool,
        (∀ c ∈ listDedupNat [cl.l1.var, cl.l2.var], b₁ c = b₂ c) →
        (litEvalBits b₁ cl.l1 || litEvalBits b₁ cl.l2) = (litEvalBits b₂ cl.l1 || litEvalBits b₂ cl.l2) := by
      intro cl _ b₁ b₂ hb; have hmem := (listDedupNat_spec [cl.l1.var, cl.l2.var]).2.1
      simp only [litEvalBits]
      rw [hb _ ((hmem _).mpr List.mem_cons_self),
        hb _ ((hmem _).mpr (List.mem_cons_of_mem _ List.mem_cons_self))]
    have hhit : ∀ cl ∈ x.clauses, 2 ≤ localScore 2 x.numVars (listDedupNat [cl.l1.var, cl.l2.var])
        (fun b => let b' := clampBits x.numVars b; litEvalBits b' cl.l1 || litEvalBits b' cl.l2) [] := by
      intro cl hcl; have ⟨hnd, h2, hcm⟩ := hcells cl hcl; dsimp only [localScore]
      rw [List.filter_eq_self.mpr fun c hc => by simp [hcm c hc]]
      have hv1 : cl.l1.var ∈ listDedupNat [cl.l1.var, cl.l2.var] :=
        ((listDedupNat_spec _).2.1 _).mpr List.mem_cons_self
      have hmono := countP_or_mono (allBoolLists (listDedupNat [cl.l1.var, cl.l2.var]).length)
        (fun vals => litEvalBits
          (clampBits x.numVars (lookupPrefixAssign [] (listDedupNat [cl.l1.var, cl.l2.var]) vals)) cl.l1)
        (fun vals => litEvalBits
          (clampBits x.numVars (lookupPrefixAssign [] (listDedupNat [cl.l1.var, cl.l2.var]) vals)) cl.l2)
      have h3_lb := countP_half_single_lit x.numVars _ hnd (by omega) hcm cl.l1 hv1
      have hexp : 2 ^ (3 - (listDedupNat [cl.l1.var, cl.l2.var]).length) =
          2 * 2 ^ (2 - (listDedupNat [cl.l1.var, cl.l2.var]).length) := by
        rw [show 3 - (listDedupNat [cl.l1.var, cl.l2.var]).length =
          (2 - (listDedupNat [cl.l1.var, cl.l2.var]).length) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hexp, Nat.mul_left_comm] at h3_lb
      exact le_trans (by omega : 2 ≤ _ * 2 ^ (2 - (listDedupNat [cl.l1.var, cl.l2.var]).length))
        (Nat.mul_le_mul_right _ hmono)
    have ⟨_, hbound⟩ := derandomizeLocalList_bound 2 2 CNF2Inst.numVars CNF2Inst.clauses
      (fun _ cl => listDedupNat [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2)
      x hcells hloc hhit
    have hopt_le := optVal_le_clauses_max2SAT x
    let sol := derandomizeLocalList 2 CNF2Inst.numVars CNF2Inst.clauses
      (fun _ cl => listDedupNat [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2) x
    change 2 * x.clauses.length ≤ 2 ^ 2 * max2SAT.val x sol at hbound
    have hq : (max2SAT.optVal x : Rat) ≤ (2 : Rat) * (max2SAT.val x sol : Rat) := by
      exact_mod_cast (by omega : max2SAT.optVal x ≤ 2 * max2SAT.val x sol)
    have h12 : (1 / 2 : Rat) * (max2SAT.optVal x : Rat) ≤ (max2SAT.val x sol : Rat) := by linarith
    exact h12

/-- Strict distinct-variable `MAX-E2SAT` maximization problem (`cl.l1.var ≠ cl.l2.var`). -/
def maxE2SAT : MaxOptProblem :=
  restrictProblem max2SAT fun x => x.clauses.all fun cl => decide (cl.l1.var ≠ cl.l2.var)

/-- **Tight `3/4`-Approximation for `MAX-E2SAT` (`py91_maxE2SAT_three_quarters_approx`):**
Every distinct-variable 2-literal clause is satisfied by `3/4` of random assignments, giving
a deterministic `3/4 · OPT` algorithm in `PolyTime`. -/
def py91_maxE2SAT_three_quarters_approx : ConstApprox maxE2SAT (3 / 4 : Rat) where
  c_pos := by norm_num
  c_le_one := by norm_num
  alg := derandomizeLocalList 2 (fun x => x.val.numVars) (fun x => x.val.clauses)
    (fun _ cl => [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2)
  alg_poly :=
    derandomizeLocalList_poly 2 1 1
      (polyTime_comp cnf2NumVarsPoly (polyTime_subtypeVal _ _))
      (polyTime_comp cnf2ClausesPoly (polyTime_subtypeVal _ _))
      (let hcl := polyTime_snd (polyTime_id (codecProd (codecSubtype codecCNF2Inst _) codecClause2))
       polyTime_listCons (polyTime_comp litVarPoly (polyTime_comp clause2L1Poly hcl))
         (polyTime_listCons (polyTime_comp litVarPoly (polyTime_comp clause2L2Poly hcl))
           (polyTime_const _ (codecList codecNat) [])))
      (fun _ cl => by simp)
      (fun x => by
        have ⟨h1, _⟩ := cnf2Inst_size_bounds x.val
        have hs : (codecCNF2Inst.encode x.val).size = (maxE2SAT.instCodec.encode x).size := rfl
        rw [hs] at h1; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun x => by
        have ⟨_, h2⟩ := cnf2Inst_size_bounds x.val
        have hs : (codecCNF2Inst.encode x.val).size = (maxE2SAT.instCodec.encode x).size := rfl
        rw [hs] at h2; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun {_} {_} cC cD {_} {_} {_} {_} {_} hcl hm hpref hfree hvals hb =>
        cnf2EvalLookupPoly cC cD hcl hm hpref hfree hvals hb)
  alg_valid x := by
    simp only [maxE2SAT, restrictProblem, max2SAT, decide_eq_true_eq]
    exact (derandomizeLocalList_bound 2 0 _ _ _ _ x
      (fun cl hcl => by
        have hne : cl.l1.var ≠ cl.l2.var := decide_eq_true_eq.mp ((List.all_eq_true.mp x.property) cl hcl)
        have hlt := x.val.vars_lt cl hcl
        refine ⟨by simp [hne], by simp, fun c hc => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> tauto)
      (fun cl _ b₁ b₂ hb => by
        simp only [litEvalBits]
        rw [hb _ List.mem_cons_self, hb _ (List.mem_cons_of_mem _ List.mem_cons_self)])
      (fun _ _ => Nat.zero_le _)).1
  alg_ratio x := by
    have hcells : ∀ cl ∈ x.val.clauses, [cl.l1.var, cl.l2.var].Nodup ∧
        [cl.l1.var, cl.l2.var].length ≤ 2 ∧ ∀ c ∈ [cl.l1.var, cl.l2.var], c < x.val.numVars := by
      intro cl hcl
      have hne : cl.l1.var ≠ cl.l2.var := decide_eq_true_eq.mp ((List.all_eq_true.mp x.property) cl hcl)
      have hlt := x.val.vars_lt cl hcl
      refine ⟨by simp [hne], by simp, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> tauto
    have hloc : ∀ cl ∈ x.val.clauses, ∀ b₁ b₂ : Nat → Bool,
        (∀ c ∈ [cl.l1.var, cl.l2.var], b₁ c = b₂ c) →
        (litEvalBits b₁ cl.l1 || litEvalBits b₁ cl.l2) =
        (litEvalBits b₂ cl.l1 || litEvalBits b₂ cl.l2) := by
      intro cl _ b₁ b₂ hb; simp only [litEvalBits]
      rw [hb _ List.mem_cons_self, hb _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    have hhit : ∀ cl ∈ x.val.clauses, 3 ≤ localScore 2 x.val.numVars [cl.l1.var, cl.l2.var]
        (fun b => let b' := clampBits x.val.numVars b; litEvalBits b' cl.l1 || litEvalBits b' cl.l2) [] := by
      intro cl hcl
      have ⟨hnd, _, hcm⟩ := hcells cl hcl
      dsimp only [localScore]
      have hfilt : ([cl.l1.var, cl.l2.var].filter
          fun c => decide (([] : List Bool).length ≤ c && c < x.val.numVars)) =
          [cl.l1.var, cl.l2.var] := by
        rw [List.filter_eq_self]; intro c hc; simp [hcm c hc]
      rw [hfilt]
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have hv1 : ∀ vals, litEvalBits (clampBits x.val.numVars
          (lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals)) cl.l1 =
          if cl.l1.neg then !(vals.getD 0 false) else vals.getD 0 false := fun vals => by
        have hlt := hcm cl.l1.var List.mem_cons_self
        dsimp only [litEvalBits, clampBits]; simp only [hlt, ↓reduceIte]
        have hlk := lookupPrefixAssign_nil_of_nodup hnd (i := 0) (by simp) (vals := vals)
        change lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals cl.l1.var = vals.getD 0 false at hlk
        rw [hlk]
      have hv2 : ∀ vals, litEvalBits (clampBits x.val.numVars
          (lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals)) cl.l2 =
          if cl.l2.neg then !(vals.getD 1 false) else vals.getD 1 false := by
        intro vals
        have hlt := hcm cl.l2.var (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [litEvalBits, clampBits]; simp only [hlt, ↓reduceIte]
        have hlk := lookupPrefixAssign_nil_of_nodup hnd (i := 1) (by simp) (vals := vals)
        change lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals cl.l2.var = vals.getD 1 false at hlk
        rw [hlk]
      have heq_f : (fun vals : List Bool =>
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals)) cl.l1 ||
          litEvalBits (clampBits x.val.numVars (lookupPrefixAssign [] [cl.l1.var, cl.l2.var] vals)) cl.l2) =
          (fun vals : List Bool =>
            (if cl.l1.neg then !(vals.getD 0 false) else vals.getD 0 false) ||
            (if cl.l2.neg then !(vals.getD 1 false) else vals.getD 1 false)) := by
        ext vals; rw [hv1, hv2]
      rw [heq_f]; cases cl.l1.neg <;> cases cl.l2.neg <;> decide
    have ⟨_, hbound⟩ := derandomizeLocalList_bound 2 3 (fun x => x.val.numVars) (fun x => x.val.clauses)
      (fun _ cl => [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2)
      x hcells hloc hhit
    have hopt_le := optVal_le_clauses_max2SAT x.val
    have hval_eq : maxE2SAT.val x (derandomizeLocalList 2 (fun x => x.val.numVars) (fun x => x.val.clauses)
        (fun _ cl => [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2) x) =
        x.val.clauses.countP (fun cl =>
          let b := fun c => (derandomizeLocalList 2 (fun x => x.val.numVars) (fun x => x.val.clauses)
            (fun _ cl => [cl.l1.var, cl.l2.var])
            (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2) x).getD c false
          litEvalBits b cl.l1 || litEvalBits b cl.l2) := rfl
    let sol := derandomizeLocalList 2 (fun x => x.val.numVars) (fun x => x.val.clauses)
      (fun _ cl => [cl.l1.var, cl.l2.var]) (fun cl b => litEvalBits b cl.l1 || litEvalBits b cl.l2) x
    have hval_eq2 : (x.val.clauses.countP fun cl =>
        litEvalBits (fun c => sol.getD c false) cl.l1 ||
        litEvalBits (fun c => sol.getD c false) cl.l2) = maxE2SAT.val x sol := rfl
    change 3 * x.val.clauses.length ≤ 2 ^ 2 * _ at hbound
    rw [hval_eq2] at hbound
    have hnat : 3 * maxE2SAT.optVal x ≤ 4 * maxE2SAT.val x sol := by
      have : 3 * x.val.clauses.length ≤ 4 * maxE2SAT.val x sol := by simpa using hbound
      exact le_trans (Nat.mul_le_mul_left 3 hopt_le) this
    have hq : (3 : Rat) * (maxE2SAT.optVal x : Rat) ≤ (4 : Rat) * (maxE2SAT.val x sol : Rat) := by
      exact_mod_cast hnat
    dsimp only [sol] at hq ⊢
    linarith

/-- **Tight `1/2`-Approximation for `MAX-CUT` (`py91_maxCut_half_approx`):**
Every edge `(u, v)` has `u < v` (`edges_wf`), so `1/2` of random 2-colorings cut `(u, v)`, and
`derandomizeLocalList` deterministically achieves `|edges| / 2 ≥ OPT / 2` in `PolyTime`. -/
def py91_maxCut_half_approx : ConstApprox maxCut (1 / 2 : Rat) where
  c_pos := by norm_num
  c_le_one := by norm_num
  alg := derandomizeLocalList 2 (fun G => G.val.numVerts) (fun G => G.val.edges)
    (fun _ e => [e.1, e.2]) (fun e b => b e.1 != b e.2)
  alg_poly :=
    derandomizeLocalList_poly 2 1 1
      (polyTime_comp multiGraphNumVertsPoly (polyTime_subtypeVal _ _))
      (polyTime_comp multiGraphEdgesPoly (polyTime_subtypeVal _ _))
      (let he := polyTime_snd (polyTime_id (codecProd codecGraphInst (codecProd codecNat codecNat)))
       polyTime_listCons (polyTime_fst he) (polyTime_listCons (polyTime_snd he) (polyTime_const _ _ [])))
      (fun _ _ => by simp)
      (fun G => by
        have ⟨h1, _⟩ := multiGraphInst_size_bounds G.val
        have hs : (codecMultiGraphInst.encode G.val).size = (maxCut.instCodec.encode G).size := rfl
        rw [hs] at h1; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun G => by
        have ⟨_, h2⟩ := multiGraphInst_size_bounds G.val
        have hs : (codecMultiGraphInst.encode G.val).size = (maxCut.instCodec.encode G).size := rfl
        rw [hs] at h2; simp only [Nat.pow_one, Nat.one_mul]; omega)
      (fun {γ} {cg} cC cD {eFn} {mFn} {prefFn} {freeFn} {valsFn} he hm hpref hfree hvals hb =>
        let h := polyTime_boolXor
          (polyTime_lookupClamped cC cD hm hpref hfree hvals (polyTime_fst he) hb)
          (polyTime_lookupClamped cC cD hm hpref hfree hvals (polyTime_snd he) hb)
        ⟨h.prog, fun r => by
          have hs := h.spec r
          have heq : xor (clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).1)
              (clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).2) =
              (clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).1 !=
               clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).2) := by
            cases clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).1 <;>
              cases clampBits (mFn r) (lookupPrefixAssign (prefFn r) (freeFn r) (valsFn r)) (eFn r).2 <;> rfl
          simpa [heq] using hs⟩)
  alg_valid G := by
    simp only [maxCut, restrictProblem, maxCutMulti, decide_eq_true_eq]
    exact (derandomizeLocalList_bound 2 0 _ _ _ _ G
      (fun e he => by
        have ⟨h1, h2⟩ := G.val.edges_wf e he
        refine ⟨by simp [Nat.ne_of_lt h1], by simp, fun c hc => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega)
      (fun e _ b₁ b₂ hb => by
        rw [hb _ List.mem_cons_self, hb _ (List.mem_cons_of_mem _ List.mem_cons_self)])
      (fun _ _ => Nat.zero_le _)).1
  alg_ratio G := by
    have hcells : ∀ e ∈ G.val.edges, [e.1, e.2].Nodup ∧ [e.1, e.2].length ≤ 2 ∧
        ∀ c ∈ [e.1, e.2], c < G.val.numVerts := by
      intro e he
      have ⟨h1, h2⟩ := G.val.edges_wf e he
      refine ⟨by simp [Nat.ne_of_lt h1], by simp, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
    have hloc : ∀ e ∈ G.val.edges, ∀ b₁ b₂ : Nat → Bool, (∀ c ∈ [e.1, e.2], b₁ c = b₂ c) →
        (b₁ e.1 != b₁ e.2) = (b₂ e.1 != b₂ e.2) := by
      intro e _ b₁ b₂ hb; rw [hb _ List.mem_cons_self, hb _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    have hhit : ∀ e ∈ G.val.edges, 2 ≤ localScore 2 G.val.numVerts [e.1, e.2]
        (fun b => clampBits G.val.numVerts b e.1 != clampBits G.val.numVerts b e.2) [] := by
      intro e he
      have ⟨hnd, _, hcm⟩ := hcells e he
      dsimp only [localScore]
      have hfilt : ([e.1, e.2].filter fun c => decide (([] : List Bool).length ≤ c && c < G.val.numVerts)) =
          [e.1, e.2] := by rw [List.filter_eq_self]; intro c hc; simp [hcm c hc]
      rw [hfilt]
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have he1 : ∀ vals, clampBits G.val.numVerts (lookupPrefixAssign [] [e.1, e.2] vals) e.1 =
          vals.getD 0 false := fun vals => by
        dsimp only [clampBits]; simp only [hcm e.1 List.mem_cons_self, ↓reduceIte]
        have hlk := lookupPrefixAssign_nil_of_nodup hnd (i := 0) (by simp) (vals := vals)
        simpa using hlk
      have he2 : ∀ vals, clampBits G.val.numVerts (lookupPrefixAssign [] [e.1, e.2] vals) e.2 =
          vals.getD 1 false := fun vals => by
        dsimp only [clampBits]
        simp only [hcm e.2 (List.mem_cons_of_mem _ List.mem_cons_self), ↓reduceIte]
        have hlk := lookupPrefixAssign_nil_of_nodup hnd (i := 1) (by simp) (vals := vals)
        simpa using hlk
      have heq_f : (fun vals : List Bool =>
          clampBits G.val.numVerts (lookupPrefixAssign [] [e.1, e.2] vals) e.1 !=
          clampBits G.val.numVerts (lookupPrefixAssign [] [e.1, e.2] vals) e.2) =
          (fun vals : List Bool => vals.getD 0 false != vals.getD 1 false) := by
        ext vals; rw [he1, he2]
      rw [heq_f]; decide
    have ⟨_, hbound⟩ := derandomizeLocalList_bound 2 2 (fun G => G.val.numVerts) (fun G => G.val.edges)
      (fun _ e => [e.1, e.2]) (fun e b => b e.1 != b e.2) G hcells hloc hhit
    have hopt_le := optVal_le_edges_maxCut G
    let sol := derandomizeLocalList 2 (fun G => G.val.numVerts) (fun G => G.val.edges)
      (fun _ e => [e.1, e.2]) (fun e b => b e.1 != b e.2) G
    have hnat : maxCut.optVal G ≤ 2 * maxCut.val G sol := by
      have h4 : 2 * G.val.edges.length ≤ 4 * maxCut.val G sol := by
        simpa [sol, maxCut, restrictProblem, maxCutMulti] using hbound
      omega
    have hq : (maxCut.optVal G : Rat) ≤ (2 : Rat) * (maxCut.val G sol : Rat) := by exact_mod_cast hnat
    dsimp only [sol] at hq ⊢
    linarith

private def greedyISStep (edges : List (Nat × Nat)) (acc : List Bool) (v : Nat) : List Bool :=
  if edges.all fun e =>
      (!(decide (e.1 = v)) || !(acc.getD e.2 false)) &&
      (!(decide (e.2 = v)) || !(acc.getD e.1 false))
  then acc.set v true else acc

private def greedyIS (G : MultiGraphInst) : List Bool :=
  (List.range G.numVerts).foldl (greedyISStep G.edges) (List.replicate G.numVerts false)

private theorem greedyIS_foldl_invariants (n : Nat) (edges : List (Nat × Nat))
    (hwf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (r : Nat) (hr : r ≤ n) :
    let res := (List.range r).foldl (greedyISStep edges) (List.replicate n false)
    res.length = n ∧ isIndSetBool edges res = true ∧
      ∀ w, w < r → res.getD w false = true ∨ ∃ e ∈ edges,
        (e.1 = w ∧ res.getD e.2 false = true) ∨ (e.2 = w ∧ res.getD e.1 false = true) := by
  induction r with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, true_and]
      refine ⟨?_, fun w hw => absurd hw (Nat.not_lt_zero w)⟩
      simp only [isIndSetBool, List.all_eq_true]; intro e _
      have hg : ∀ k, (List.replicate n false).getD k false = false := fun k => by
        rw [List.getD_eq_getElem?_getD]; cases hk : (List.replicate n false)[k]? with
        | none => rfl | some _ => exact (List.eq_of_mem_replicate (List.mem_of_getElem? hk)) ▸ rfl
      rw [hg e.1, hg e.2]; decide
  | succ r ih =>
      have ⟨hlen, hind, hcov⟩ := ih (Nat.le_of_succ_le hr)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (greedyISStep edges) (List.replicate n false)
      have hmono : ∀ u, acc.getD u false = true → (greedyISStep edges acc r).getD u false = true := by
        intro u hu; dsimp only [greedyISStep]; split_ifs
        · by_cases hu_eq : u = r
          · subst hu_eq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hu_eq)]; exact hu
        · exact hu
      dsimp only; refine ⟨by dsimp only [greedyISStep]; split_ifs <;> simp [hlen], ?_, ?_⟩
      · dsimp only [greedyISStep]
        split_ifs with hok
        · simp only [isIndSetBool, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hind ⊢
          intro e he; have he_wf := hwf e he
          have hguard : (!(decide (e.1 = r)) || !(acc.getD e.2 false)) = true ∧
              (!(decide (e.2 = r)) || !(acc.getD e.1 false)) = true :=
            (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hok) e he)
          by_cases h1 : e.1 = r
          · have h2 : e.2 ≠ r := by omega
            have hg := hguard.1; simp only [h1, decide_true, Bool.not_true, Bool.false_or] at hg
            rw [List.getD_eq_getElem?_getD] at hg
            exact Or.inr (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2)]; exact
              Bool.eq_false_iff.mpr fun hc => by rw [hc] at hg; exact Bool.false_ne_true hg)
          · by_cases h2 : e.2 = r
            · have hg := hguard.2; simp only [h2, decide_true, Bool.not_true, Bool.false_or] at hg
              rw [List.getD_eq_getElem?_getD] at hg
              exact Or.inl (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h1)]; exact
                Bool.eq_false_iff.mpr fun hc => by rw [hc] at hg; exact Bool.false_ne_true hg)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h1),
                List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2)]; exact hind e he
        · exact hind
      · intro w hw; rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hwr | rfl
        · rcases hcov w hwr with htrue | ⟨e, he, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩
          · exact Or.inl (hmono w htrue)
          · exact Or.inr ⟨e, he, Or.inl ⟨rfl, hmono _ ht⟩⟩
          · exact Or.inr ⟨e, he, Or.inr ⟨rfl, hmono _ ht⟩⟩
        · by_cases htrue : (greedyISStep edges acc w).getD w false = true
          · exact Or.inl htrue
          · refine Or.inr ?_
            have hnot : ¬ (edges.all fun e => (!(decide (e.1 = w)) || !(acc.getD e.2 false)) &&
                (!(decide (e.2 = w)) || !(acc.getD e.1 false))) = true := fun hok => htrue (by
              dsimp only [greedyISStep]; simp only [hok, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl)
            rw [List.all_eq_true, not_forall] at hnot
            rcases hnot with ⟨e, hfail⟩; rw [not_imp] at hfail; rcases hfail with ⟨he, hfail⟩
            have hne_all : (edges.all fun e => (!decide (e.1 = w) || !acc.getD e.2 false) &&
                (!decide (e.2 = w) || !acc.getD e.1 false)) = false :=
              Bool.eq_false_iff.mpr fun ha => hfail ((List.all_eq_true.mp ha) e he)
            have hstep_eq : greedyISStep edges acc w = acc := by
              dsimp only [greedyISStep]; simp only [hne_all, Bool.false_eq_true, ↓reduceIte]
            rw [hstep_eq]
            by_cases he1 : e.1 = w
            · by_cases ha2 : acc.getD e.2 false = true
              · exact ⟨e, he, Or.inl ⟨he1, ha2⟩⟩
              · have ha2f := Bool.eq_false_iff.mpr ha2; exfalso; apply hfail; have := hwf e he
                simp only [he1, decide_true, Bool.not_true, Bool.false_or, ha2f, Bool.not_false,
                  show e.2 ≠ w by omega, decide_false, Bool.true_or, Bool.and_self]
            · by_cases he2 : e.2 = w
              · by_cases ha1 : acc.getD e.1 false = true
                · exact ⟨e, he, Or.inr ⟨he2, ha1⟩⟩
                · have ha1f := Bool.eq_false_iff.mpr ha1; exfalso; apply hfail
                  simp only [he1, decide_false, Bool.not_false, Bool.true_or, he2, decide_true,
                    Bool.not_true, Bool.false_or, ha1f, Bool.and_self]
              · exfalso; apply hfail; simp only [he1, he2, decide_false, Bool.not_false, Bool.true_or, Bool.and_self]

private theorem graphNbrs_length_le_deg (edges : List (Nat × Nat))
    (hwf : ∀ e ∈ edges, e.1 < e.2) (v : Nat) :
    (graphNbrs edges v).length = graphDeg edges v := by
  dsimp only [graphNbrs, graphDeg]
  induction edges with
  | nil => simp
  | cons e es ih =>
      have he := hwf e List.mem_cons_self
      have ihes := ih fun x hx => hwf x (List.mem_cons_of_mem e hx)
      by_cases h1 : e.1 = v
      · have h2 : e.2 ≠ v := by omega
        simp [h1, h2, ihes]
      · by_cases h2 : e.2 = v
        · simp [h1, h2, ihes]
        · simp [h1, h2, ihes]

private theorem graphNbrs_mem_of_edge (edges : List (Nat × Nat)) {e : Nat × Nat} (he : e ∈ edges)
    (hwf : ∀ x ∈ edges, x.1 < x.2) :
    e.2 ∈ graphNbrs edges e.1 ∧ e.1 ∈ graphNbrs edges e.2 := by
  dsimp only [graphNbrs]
  have ⟨hlt1, _⟩ : e.1 ≠ e.2 ∧ e.2 ≠ e.1 := by have := hwf e he; omega
  constructor
  · exact List.mem_filterMap.mpr ⟨e, he, by simp⟩
  · exact List.mem_filterMap.mpr ⟨e, he, by simp [hlt1]⟩

private theorem countP_eq_range_filter_len (S : List Bool) :
    S.countP (fun b => b) = ((List.range S.length).filter fun i => S.getD i false).length := by
  have h1 : ∀ (k : Nat) (T : List Bool), k ≤ T.length →
      ((List.range k).filter fun i => T.getD i false).length =
        (T.take k).countP (fun b => b) := by
    intro k; induction k with
    | zero => intro T _; simp
    | succ k ih =>
        intro T hk
        rw [List.range_succ, List.filter_append, List.length_append, ih T (Nat.le_of_succ_le hk)]
        have hkT : T[k]? = some T[k] := List.getElem?_eq_getElem hk
        have htake : T.take (k + 1) = T.take k ++ [T[k]] := by
          rw [List.take_add_one, hkT]; simp
        rw [htake, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
        have hget : T.getD k false = T[k] := by rw [List.getD_eq_getElem?_getD, hkT]; rfl
        simp only [List.filter_cons, List.filter_nil, hget]
        cases T[k] <;> simp
  rw [h1 S.length S (le_refl _), List.take_length]

private def greedyIS_poly (B : Nat) :
    PolyTime (codecBoundedDegGraphInst B) (codecList codecBool) (fun G => greedyIS G.val.val) :=
  let cG := codecBoundedDegGraphInst B
  let hmg : PolyTime cG codecMultiGraphInst (fun G => G.val.val) :=
    polyTime_comp (polyTime_subtypeVal _ _) (polyTime_subtypeVal _ _)
  let hn := polyTime_comp multiGraphNumVertsPoly hmg
  let hedges := polyTime_comp multiGraphEdgesPoly hmg
  let hrange := polyTime_rangeBounded 1 1 hn fun G => by
    have ⟨h1, _⟩ := multiGraphInst_size_bounds G.val.val
    have hs : (codecMultiGraphInst.encode G.val.val).size = (cG.encode G).size := rfl
    rw [hs] at h1; simp only [Nat.pow_one, Nat.one_mul]; omega
  let hinit := polyTime_replicate 1 1 false hn fun G => by
    have ⟨h1, _⟩ := multiGraphInst_size_bounds G.val.val
    have hs : (codecMultiGraphInst.encode G.val.val).size = (cG.encode G).size := rfl
    rw [hs] at h1; simp only [Nat.pow_one, Nat.one_mul]; omega
  let cStep := codecProd cG (codecProd (codecList codecBool) codecNat)
  let hedges' := polyTime_comp hedges (polyTime_fst (polyTime_id cStep))
  let hacc := polyTime_fst (polyTime_snd (polyTime_id cStep))
  let hv := polyTime_snd (polyTime_snd (polyTime_id cStep))
  let cEdge := codecProd cStep (codecProd codecNat codecNat)
  let hacc_e := polyTime_comp hacc (polyTime_fst (polyTime_id cEdge))
  let hv_e := polyTime_comp hv (polyTime_fst (polyTime_id cEdge))
  let he := polyTime_snd (polyTime_id cEdge)
  let hcond_e := polyTime_boolAnd
    (polyTime_boolOr (polyTime_boolNot (polyTime_eq (polyTime_fst he) hv_e))
      (polyTime_boolNot (polyTime_listGetD false hacc_e (polyTime_snd he))))
    (polyTime_boolOr (polyTime_boolNot (polyTime_eq (polyTime_snd he) hv_e))
      (polyTime_boolNot (polyTime_listGetD false hacc_e (polyTime_fst he))))
  let hok := polyTime_listAll hedges' hcond_e
  let hstep := polyTime_ite hok (polyTime_listSet hacc hv (polyTime_const _ codecBool true)) hacc
  let hfold := polyTime_listFoldExact 3 1 hrange hinit hstep fun G pref hp => by
    have hlen_fold : ∀ (ls : List Nat) (acc : List Bool),
        (ls.foldl (greedyISStep G.val.val.edges) acc).length = acc.length := by
      intro ls; induction ls with
      | nil => intro acc; simp
      | cons _ ls ih =>
          intro acc; simp only [List.foldl_cons, ih]
          dsimp only [greedyISStep]; split_ifs <;> simp
    have hsz := listBool_encode_size_le (pref.foldl (greedyISStep G.val.val.edges)
      (List.replicate G.val.val.numVerts false))
    rw [hlen_fold, List.length_replicate] at hsz
    have ⟨h1, _⟩ := multiGraphInst_size_bounds G.val.val
    have hs : (codecMultiGraphInst.encode G.val.val).size = (cG.encode G).size := rfl
    have hsz_x : G.val.val.numVerts <
        (Val.pair (cG.encode G) ((codecList codecNat).encode (List.range G.val.val.numVerts))).size := by
      simp only [Val.size]; omega
    set P := ((Val.pair (cG.encode G) ((codecList codecNat).encode (List.range G.val.val.numVerts))).size + 1) ^ 1
    dsimp only [P] at *; simp only [Nat.pow_one] at hsz_x ⊢
    omega
  ⟨hfold.prog, fun G => hfold.spec G⟩

/-- **Tight `1/(B+1)`-Approximation for `MAX-IS-B` (`py91_maxISB_approx`):**
The greedy maximal independent set algorithm scans vertices `0..n-1` in `PolyTime` and covers all
of any optimal independent set within closed neighborhoods `{u} ∪ N(u)` of size `≤ B + 1`. -/
def py91_maxISB_approx (B : Nat) : ConstApprox (maxISB B) (1 / ((B : Rat) + 1)) where
  c_pos := div_pos one_pos (by positivity)
  c_le_one := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos B
  alg G := greedyIS G.val.val
  alg_poly := greedyIS_poly B
  alg_valid G := by
    have ⟨hlen, hind, _⟩ := greedyIS_foldl_invariants G.val.val.numVerts G.val.val.edges
      G.val.val.edges_wf G.val.val.numVerts (le_refl _)
    simp only [maxISB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlen, hind⟩
  alg_ratio G := by
    rcases (maxISB B).optVal_attained G with ⟨Sopt, hSopt_v, hSopt_e⟩
    have hSopt_len : Sopt.length = G.val.val.numVerts := by
      simp only [maxISB, Bool.and_eq_true, decide_eq_true_eq] at hSopt_v; exact hSopt_v.1
    have ⟨hlen, _, hcov⟩ := greedyIS_foldl_invariants G.val.val.numVerts G.val.val.edges
      G.val.val.edges_wf G.val.val.numVerts (le_refl _)
    set S := greedyIS G.val.val
    let l1 := (List.range G.val.val.numVerts).filter fun w => Sopt.getD w false
    let l2 := ((List.range G.val.val.numVerts).filter fun u => S.getD u false).flatMap
      fun u => u :: graphNbrs G.val.val.edges u
    have hsub : ∀ w ∈ l1, w ∈ l2 := fun w hw => by
      simp only [l1, List.mem_filter, List.mem_range] at hw
      simp only [l2, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons]
      rcases hcov w hw.1 with hS | ⟨e, he, ⟨rfl, he2⟩ | ⟨rfl, he1⟩⟩
      · exact ⟨w, ⟨hw.1, hS⟩, Or.inl rfl⟩
      · exact ⟨e.2, ⟨(G.val.val.edges_wf e he).2, he2⟩,
          Or.inr (graphNbrs_mem_of_edge G.val.val.edges he (fun x hx => (G.val.val.edges_wf x hx).1)).2⟩
      · have := G.val.val.edges_wf e he
        exact ⟨e.1, ⟨by omega, he1⟩,
          Or.inr (graphNbrs_mem_of_edge G.val.val.edges he (fun x hx => (G.val.val.edges_wf x hx).1)).1⟩
    have hcard : l1.length ≤ l2.length := by
      have hc := Finset.card_le_card (Finset.subset_iff.mpr fun w hw =>
        List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw)))
      rw [List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)] at hc
      exact le_trans hc (List.toFinset_card_le l2)
    have hl2_le : l2.length ≤
        (B + 1) * ((List.range G.val.val.numVerts).filter fun u => S.getD u false).length := by
      have hdeg : ∀ u ∈ (List.range G.val.val.numVerts).filter fun u => S.getD u false,
          (u :: graphNbrs G.val.val.edges u).length ≤ B + 1 := fun u hu => by
        have hu_lt := List.mem_range.mp (List.mem_filter.mp hu).1
        have := decide_eq_true_eq.mp ((List.all_eq_true.mp G.property) u (List.mem_range.mpr hu_lt))
        rw [List.length_cons, graphNbrs_length_le_deg _ (fun x hx => (G.val.val.edges_wf x hx).1) u]; omega
      dsimp only [l2]; clear hcard hsub hcov hlen hSopt_e hSopt_v hSopt_len
      generalize ((List.range G.val.val.numVerts).filter fun u => S.getD u false) = us at hdeg ⊢
      induction us with
      | nil => simp
      | cons u us ih =>
          have hu := hdeg u List.mem_cons_self
          have ihu := ih fun z hz => hdeg z (List.mem_cons_of_mem u hz)
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ] at hu ⊢; omega
    have hnat : (maxISB B).optVal G ≤ (B + 1) * (maxISB B).val G S := by
      rw [← hSopt_e]; dsimp only [maxISB]
      have hl1 := countP_eq_range_filter_len Sopt; have hl2 := countP_eq_range_filter_len S
      have hlen' : S.length = G.val.val.numVerts := hlen
      rw [hl1, hl2, hSopt_len, hlen']; exact le_trans hcard hl2_le
    have hq : ((maxISB B).optVal G : Rat) ≤ ((B : Rat) + 1) * ((maxISB B).val G S : Rat) := by exact_mod_cast hnat
    have hpos : (0 : Rat) < (B : Rat) + 1 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]; linarith

/-! ## Section 4: PY91 Theorem 2 — Universal `MAX SNP₀ ≤_L MAX-3SAT` Reduction -/

private def satRowLits (cells : List Nat) (vals : List Bool) : List Lit :=
  (List.range cells.length).map fun i => ⟨cells.getD i 0, vals.getD i false⟩

private def splitClauseHead (firstLit : Lit) : List Lit → Nat → List Clause3
  | [], _ => [.c1 firstLit]
  | [l2], _ => [.c2 firstLit l2]
  | [l2, l3], _ => [.c3 firstLit l2 l3]
  | l2 :: l3 :: l4 :: more, base =>
      .c3 firstLit l2 ⟨base, false⟩ :: splitClauseHead ⟨base, true⟩ (l3 :: l4 :: more) (base + 1)

private def splitClause : List Lit → Nat → List Clause3
  | [], _ => []
  | l1 :: rest, base => splitClauseHead l1 rest base

private theorem splitClauseHead_length (firstLit : Lit) (rest : List Lit) (base : Nat) :
    (splitClauseHead firstLit rest base).length = if rest.length ≤ 2 then 1 else rest.length - 1 := by
  induction rest generalizing firstLit base with
  | nil => simp [splitClauseHead]
  | cons l2 rest2 ih =>
      cases rest2 with
      | nil => simp [splitClauseHead]
      | cons l3 rest3 =>
          cases rest3 with
          | nil => simp [splitClauseHead]
          | cons l4 more =>
              have ih' := ih ⟨base, true⟩ (base + 1)
              simp only [splitClauseHead, List.length_cons] at ih' ⊢
              rw [ih']; split_ifs <;> omega

private theorem splitClause_length (lits : List Lit) (base : Nat) :
    (splitClause lits base).length =
      if lits.length = 0 then 0 else if lits.length ≤ 3 then 1 else lits.length - 2 := by
  cases lits with
  | nil => simp [splitClause]
  | cons l1 rest =>
      rcases rest with _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, more⟩⟩⟩
      · simp [splitClause, splitClauseHead]
      · simp [splitClause, splitClauseHead]
      · simp [splitClause, splitClauseHead]
      · change (splitClauseHead l1 (l2 :: l3 :: l4 :: more) base).length = _
        rw [splitClauseHead_length]; simp

private theorem splitClauseHead_vars (firstLit : Lit) (rest : List Lit) (base : Nat) :
    ∀ cl ∈ splitClauseHead firstLit rest base, ∀ l ∈ cl.lits,
      (l.var = firstLit.var ∨ ∃ l0 ∈ rest, l.var = l0.var) ∨
        (base ≤ l.var ∧ l.var < base + (rest.length - 2)) := by
  induction rest generalizing firstLit base with
  | nil =>
      intro cl hc l hl; simp only [splitClauseHead, List.mem_singleton] at hc; subst hc
      simp only [Clause3.lits, List.mem_singleton] at hl; exact Or.inl (Or.inl (congrArg Lit.var hl))
  | cons l2 rest2 ih =>
      cases rest2 with
      | nil =>
          intro cl hc l hl; simp only [splitClauseHead, List.mem_singleton] at hc; subst hc
          simp only [Clause3.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with h1 | h2
          · exact Or.inl (Or.inl (congrArg Lit.var h1))
          · exact Or.inl (Or.inr ⟨l2, List.mem_cons_self, congrArg Lit.var h2⟩)
      | cons l3 rest3 =>
          cases rest3 with
          | nil =>
              intro cl hc l hl; simp only [splitClauseHead, List.mem_singleton] at hc; subst hc
              simp only [Clause3.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with h1 | h2 | h3
              · exact Or.inl (Or.inl (congrArg Lit.var h1))
              · exact Or.inl (Or.inr ⟨l2, List.mem_cons_self, congrArg Lit.var h2⟩)
              · exact Or.inl (Or.inr ⟨l3, List.mem_cons_of_mem _ List.mem_cons_self, congrArg Lit.var h3⟩)
          | cons l4 more =>
              intro cl hc l hl; simp only [splitClauseHead, List.mem_cons] at hc
              rcases hc with rfl | hrest
              · simp only [Clause3.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with h1 | h2 | h3
                · exact Or.inl (Or.inl (congrArg Lit.var h1))
                · exact Or.inl (Or.inr ⟨l2, List.mem_cons_self, congrArg Lit.var h2⟩)
                · exact Or.inr (by rw [h3]; simp)
              · rcases ih ⟨base, true⟩ (base + 1) cl hrest l hl with (hvf | ⟨l0, hl0, heq⟩) | ⟨h1, h2⟩
                · exact Or.inr (by simp [hvf])
                · exact Or.inl (Or.inr ⟨l0, List.mem_cons_of_mem _ hl0, heq⟩)
                · exact Or.inr ⟨by omega, by simp only [List.length_cons] at h2 ⊢; omega⟩

private theorem splitClause_vars (lits : List Lit) (base : Nat) :
    ∀ cl ∈ splitClause lits base, ∀ l ∈ cl.lits,
      (∃ l0 ∈ lits, l.var = l0.var) ∨ (base ≤ l.var ∧ l.var < base + (lits.length - 3)) := by
  cases lits with
  | nil => intro _ hc; simp [splitClause] at hc
  | cons l1 rest =>
      intro cl hc l hl
      rcases splitClauseHead_vars l1 rest base cl hc l hl with (hvf | ⟨l0, hl0, heq⟩) | ⟨h1, h2⟩
      · exact Or.inl ⟨l1, List.mem_cons_self, hvf⟩
      · exact Or.inl ⟨l0, List.mem_cons_of_mem _ hl0, heq⟩
      · exact Or.inr ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩

private def splitClauseTailBits (headVal : Bool) (a : List Bool) : List Lit → List Bool
  | [] | [_] | [_, _] => []
  | l2 :: l3 :: l4 :: rest =>
      let z := !(headVal || l2.eval a)
      z :: splitClauseTailBits (!z) a (l3 :: l4 :: rest)

private def splitClauseWitness (a : List Bool) : List Lit → List Bool
  | [] => []
  | l1 :: rest => splitClauseTailBits (l1.eval a) a rest

private theorem splitClauseTailBits_eval (a b : List Bool) :
    ∀ (rest : List Lit) (base : Nat) (firstLit : Lit),
      (∀ i < rest.length - 2,
        b.getD (base + i) false = (splitClauseTailBits (firstLit.eval b) a rest).getD i false) →
      (∀ l ∈ rest, l.eval b = l.eval a) →
      (splitClauseHead firstLit rest base).countP (Clause3.eval b) =
        if (firstLit.eval b || rest.any (Lit.eval a)) = true
        then (splitClauseHead firstLit rest base).length
        else (splitClauseHead firstLit rest base).length - 1 := by
  intro rest; induction rest with
  | nil =>
      intro base firstLit _ _
      simp [splitClauseHead, Clause3.eval, Clause3.toTriple]
  | cons l2 rest2 ih =>
      cases rest2 with
      | nil =>
          intro base firstLit _ hrest; have hl2 := hrest l2 List.mem_cons_self
          simp [splitClauseHead, Clause3.eval, Clause3.toTriple, hl2]
      | cons l3 rest3 =>
          cases rest3 with
          | nil =>
              intro base firstLit _ hrest
              have hl2 := hrest l2 List.mem_cons_self
              have hl3 := hrest l3 (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [splitClauseHead, List.countP_cons, List.countP_nil, Nat.zero_add,
                Clause3.eval, Clause3.toTriple, List.any_cons, List.any_nil, Bool.or_false,
                List.length_singleton, hl2, hl3]
              cases firstLit.eval b <;> cases l2.eval a <;> cases l3.eval a <;> simp
          | cons l4 more =>
              intro base firstLit hbits hrest; have hl2 := hrest l2 List.mem_cons_self
              set z := !(firstLit.eval b || l2.eval a)
              have hbase : b.getD base false = z := by
                have := hbits 0 (by simp); simpa [splitClauseTailBits, z] using this
              have hc0 : Clause3.eval b (.c3 firstLit l2 ⟨base, false⟩) = true := by
                change (firstLit.eval b || l2.eval b || (⟨base, false⟩ : Lit).eval b) = true
                have hz_b : (⟨base, false⟩ : Lit).eval b = z := by dsimp only [Lit.eval]; rw [hbase]; rfl
                rw [hl2, hz_b]; dsimp only [z]
                cases firstLit.eval b <;> cases l2.eval a <;> rfl
              have hz_lit : Lit.eval b ⟨base, true⟩ = !z := by dsimp only [Lit.eval]; rw [hbase]; rfl
              have htail := ih (base + 1) ⟨base, true⟩
                (fun i hi => by
                  have hb1 := hbits (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                  rw [hz_lit]
                  have heq : splitClauseTailBits (firstLit.eval b) a (l2 :: l3 :: l4 :: more) =
                      z :: splitClauseTailBits (!z) a (l3 :: l4 :: more) := rfl
                  rw [heq] at hb1; simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb1)
                (fun l hl => hrest l (List.mem_cons_of_mem _ hl))
              have hlen_tail : 1 ≤ (splitClauseHead ⟨base, true⟩ (l3 :: l4 :: more) (base + 1)).length := by
                rw [splitClauseHead_length]; split_ifs <;> simp at *
              simp only [splitClauseHead, List.countP_cons, hc0, ↓reduceIte, List.length_cons, htail]
              rw [hz_lit]
              have hcond : ((!z || (l3 :: l4 :: more).any (Lit.eval a)) =
                  (firstLit.eval b || (l2 :: l3 :: l4 :: more).any (Lit.eval a))) := by
                simp only [z, Bool.not_not, List.any_cons, Bool.or_assoc]
              rw [hcond]
              cases (firstLit.eval b || (l2 :: l3 :: l4 :: more).any (Lit.eval a)) <;> (simp; try omega)

private theorem splitClauseWitness_eval (a b : List Bool) (lits : List Lit) (base : Nat)
    (hne : lits ≠ [])
    (hbits : ∀ i < lits.length - 3,
      b.getD (base + i) false = (splitClauseWitness a lits).getD i false)
    (hlits : ∀ l ∈ lits, l.eval b = l.eval a) :
    (splitClause lits base).countP (Clause3.eval b) =
      if lits.any (Lit.eval a) = true
      then (splitClause lits base).length
      else (splitClause lits base).length - 1 := by
  cases lits with
  | nil => exact absurd rfl hne
  | cons l1 rest =>
      have hl1 := hlits l1 List.mem_cons_self
      have hev := splitClauseTailBits_eval a b rest base l1
        (by simpa [splitClauseWitness, hl1] using hbits)
        (fun l hl => hlits l (List.mem_cons_of_mem _ hl))
      simpa [splitClause, hl1, List.any_cons] using hev

private theorem splitClauseHead_unsat_ub (b : List Bool) :
    ∀ (rest : List Lit) (base : Nat) (firstLit : Lit),
      firstLit.eval b = false → (∀ l ∈ rest, l.eval b = false) →
      (splitClauseHead firstLit rest base).countP (Clause3.eval b) ≤
        (splitClauseHead firstLit rest base).length - 1 := by
  intro rest; induction rest with
  | nil => intro base firstLit hf _; simp [splitClauseHead, Clause3.eval, Clause3.toTriple, hf]
  | cons l2 rest2 ih =>
      cases rest2 with
      | nil =>
          intro base firstLit hf hrest; have h2 := hrest l2 List.mem_cons_self
          simp [splitClauseHead, Clause3.eval, Clause3.toTriple, hf, h2]
      | cons l3 rest3 =>
          cases rest3 with
          | nil =>
              intro base firstLit hf hrest; have h2 := hrest l2 List.mem_cons_self
              have h3 := hrest l3 (List.mem_cons_of_mem _ List.mem_cons_self)
              simp [splitClauseHead, Clause3.eval, Clause3.toTriple, hf, h2, h3]
          | cons l4 more =>
              intro base firstLit hf hrest; have h2 := hrest l2 List.mem_cons_self
              simp only [splitClauseHead, List.countP_cons, List.length_cons]
              have hlen_tail : 1 ≤ (splitClauseHead ⟨base, true⟩ (l3 :: l4 :: more) (base + 1)).length := by
                rw [splitClauseHead_length]; split_ifs <;> simp at *
              cases hb : b.getD base false
              · have hc0 : Clause3.eval b (.c3 firstLit l2 ⟨base, false⟩) = false := by
                  change (firstLit.eval b || l2.eval b || (⟨base, false⟩ : Lit).eval b) = false
                  rw [hf, h2]; dsimp only [Lit.eval]; rw [hb]; rfl
                rw [hc0]
                have hle := List.countP_le_length (p := Clause3.eval b)
                  (l := splitClauseHead ⟨base, true⟩ (l3 :: l4 :: more) (base + 1))
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
              · have ih' := ih (base + 1) ⟨base, true⟩ (by dsimp only [Lit.eval]; rw [hb]; rfl)
                  fun l hl => hrest l (List.mem_cons_of_mem _ hl)
                split_ifs <;> omega
private theorem splitClause_unsat_ub (lits : List Lit) (base : Nat) (b : List Bool)
    (hne : lits ≠ []) (hall : ∀ l ∈ lits, l.eval b = false) :
    (splitClause lits base).countP (Clause3.eval b) ≤ (splitClause lits base).length - 1 := by
  cases lits with
  | nil => exact absurd rfl hne
  | cons l1 rest =>
      exact splitClauseHead_unsat_ub b rest base l1 (hall l1 List.mem_cons_self)
        fun l hl => hall l (List.mem_cons_of_mem _ hl)

private def splitClauseFast (lits : List Lit) (base : Nat) : List Clause3 :=
  let d : Lit := ⟨0, false⟩
  if lits.length = 0 then []
  else if lits.length = 1 then [.c1 (lits.getD 0 d)]
  else if lits.length = 2 then [.c2 (lits.getD 0 d) (lits.getD 1 d)]
  else if lits.length = 3 then [.c3 (lits.getD 0 d) (lits.getD 1 d) (lits.getD 2 d)]
  else
    (List.range (lits.length - 2)).map fun j =>
      if j = 0 then .c3 (lits.getD 0 d) (lits.getD 1 d) ⟨base, false⟩
      else if j + 1 = lits.length - 2 then
        .c3 ⟨base + (j - 1), true⟩ (lits.getD (lits.length - 2) d) (lits.getD (lits.length - 1) d)
      else
        .c3 ⟨base + (j - 1), true⟩ (lits.getD (j + 1) d) ⟨base + j, false⟩

private theorem splitClauseFastHead_eq :
    ∀ (rest : List Lit) (firstLit : Lit) (base : Nat),
      splitClauseFast (firstLit :: rest) base = splitClauseHead firstLit rest base := by
  intro rest; induction rest with
  | nil => intro firstLit base; simp [splitClauseFast, splitClauseHead]
  | cons l2 rest2 ih =>
      cases rest2 with
      | nil => intro firstLit base; simp [splitClauseFast, splitClauseHead]
      | cons l3 rest3 =>
          cases rest3 with
          | nil => intro firstLit base; simp [splitClauseFast, splitClauseHead]
          | cons l4 more =>
              intro firstLit base; have ih' := ih ⟨base, true⟩ (base + 1)
              have hl1 : (firstLit :: l2 :: l3 :: l4 :: more).length = more.length + 4 := rfl
              dsimp only [splitClauseFast]
              rw [hl1]; split_ifs <;> try (exfalso; omega)
              rw [show more.length + 4 - 2 = more.length + 2 from by omega, List.range_succ_eq_map,
                List.map_cons]
              simp only [↓reduceIte]; dsimp only [splitClauseHead]; congr 1
              cases more with
              | nil => simp [splitClauseHead]
              | cons l5 rs =>
                  have hl2 : (⟨base, true⟩ :: l3 :: l4 :: l5 :: rs).length = rs.length + 4 := rfl
                  have hls : (l5 :: rs).length = rs.length + 1 := rfl
                  dsimp only [splitClauseFast] at ih'; rw [hl2] at ih'; split_ifs at ih' <;> try (exfalso; omega)
                  rw [← ih', List.map_map]; refine List.map_congr_left fun j hj => ?_
                  have hj_lt : j < (l5 :: rs).length + 1 := List.mem_range.mp hj
                  simp only [Function.comp_def, Nat.succ_eq_add_one] at *; rw [hls] at hj_lt ⊢
                  cases j with
                  | zero =>
                      have h1 : ¬(0 + 1 = 0) := by omega
                      have h2 : ¬(0 + 1 + 1 = rs.length + 1 + 2) := by omega
                      simp only [h1, h2, ↓reduceIte]; rfl
                  | succ k =>
                      by_cases hlast : k = rs.length
                      · subst hlast; split_ifs <;> try (exfalso; omega)
                        rw [show rs.length + 1 + 2 = rs.length + 3 by omega,
                          show rs.length + 1 + 4 - 1 = rs.length + 4 by omega,
                          show rs.length + 4 - 2 = rs.length + 2 by omega,
                          show rs.length + 4 - 1 = rs.length + 3 by omega,
                          show rs.length + 2 - 1 = rs.length + 1 from rfl,
                          show rs.length + 1 - 1 = rs.length from rfl,
                          show base + 1 + rs.length = base + (rs.length + 1) by omega]; rfl
                      · split_ifs <;> try (exfalso; omega)
                        rw [show k + 2 - 1 = k + 1 from rfl, show k + 1 - 1 = k from rfl,
                          show base + 1 + k = base + (k + 1) by omega,
                          show base + 1 + (k + 1) = base + (k + 2) by omega]; rfl

private theorem splitClauseFast_eq (lits : List Lit) (base : Nat) :
    splitClauseFast lits base = splitClause lits base := by
  cases lits with
  | nil => simp [splitClauseFast, splitClause]
  | cons l1 rest => exact splitClauseFastHead_eq rest l1 base

private def polyTime_mkLit {γ : Type} {cg : ValCodec γ} {vFn : γ → Nat} {nFn : γ → Bool}
    (hv : PolyTime cg codecNat vFn) (hn : PolyTime cg codecBool nFn) : PolyTime cg codecLit (fun e => ⟨vFn e, nFn e⟩) :=
  let h := polyTime_pair hv hn; ⟨h.prog, fun e => h.spec e⟩
private def polyTime_c1 {γ : Type} {cg : ValCodec γ} {l1Fn : γ → Lit} (hl1 : PolyTime cg codecLit l1Fn) :
    PolyTime cg codecClause3 (fun e => .c1 (l1Fn e)) :=
  let h := polyTime_listCons hl1 (polyTime_const cg (codecList codecLit) [])
  ⟨h.prog, fun e => by simpa [codecClause3, Clause3.lits] using h.spec e⟩
private def polyTime_c2 {γ : Type} {cg : ValCodec γ} {l1Fn l2Fn : γ → Lit}
    (hl1 : PolyTime cg codecLit l1Fn) (hl2 : PolyTime cg codecLit l2Fn) :
    PolyTime cg codecClause3 (fun e => .c2 (l1Fn e) (l2Fn e)) :=
  let h := polyTime_listCons hl1 (polyTime_listCons hl2 (polyTime_const cg (codecList codecLit) []))
  ⟨h.prog, fun e => by simpa [codecClause3, Clause3.lits] using h.spec e⟩
private def polyTime_c3 {γ : Type} {cg : ValCodec γ} {l1Fn l2Fn l3Fn : γ → Lit}
    (hl1 : PolyTime cg codecLit l1Fn) (hl2 : PolyTime cg codecLit l2Fn) (hl3 : PolyTime cg codecLit l3Fn) :
    PolyTime cg codecClause3 (fun e => .c3 (l1Fn e) (l2Fn e) (l3Fn e)) :=
  let h := polyTime_listCons hl1 (polyTime_listCons hl2 (polyTime_listCons hl3
    (polyTime_const cg (codecList codecLit) [])))
  ⟨h.prog, fun e => by simpa [codecClause3, Clause3.lits] using h.spec e⟩
private def polyTime_splitClauseFast {γ : Type} {cg : ValCodec γ} (cap : Nat)
    {lFn : γ → List Lit} {bFn : γ → Nat} (hl : PolyTime cg (codecList codecLit) lFn) (hb : PolyTime cg codecNat bFn)
    (hcap : ∀ e : γ, (lFn e).length ≤ cap) :
    PolyTime cg (codecList codecClause3) (fun e => splitClauseFast (lFn e) (bFn e)) :=
  let d : Lit := ⟨0, false⟩; let hlen := polyTime_listLen hl; let c0 := polyTime_const cg (codecList codecClause3) []
  let hget0 := polyTime_listGetD d hl (polyTime_const _ codecNat 0)
  let hget1 := polyTime_listGetD d hl (polyTime_const _ codecNat 1)
  let hget2 := polyTime_listGetD d hl (polyTime_const _ codecNat 2)
  let hlim := polyTime_natSub hlen (polyTime_const _ codecNat 2)
  let hrange := polyTime_rangeBounded cap 0 hlim fun e => by
    simp only [Nat.pow_zero, Nat.mul_one]; exact le_trans (Nat.sub_le _ _) (hcap e)
  let cIn := codecProd cg codecNat; let fstIn : PolyTime cIn cg Prod.fst := ⟨.fst, fun _ => rfl⟩
  let sndIn : PolyTime cIn codecNat Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hl' := polyTime_comp hl fstIn; let hb' := polyTime_comp hb fstIn
  let hlen' := polyTime_comp hlen fstIn; let hlim' := polyTime_comp hlim fstIn
  let hj1 := polyTime_natAdd sndIn (polyTime_const _ codecNat 1)
  let hjm1 := polyTime_natSub sndIn (polyTime_const _ codecNat 1)
  let hprev := polyTime_mkLit (polyTime_natAdd hb' hjm1) (polyTime_const _ codecBool true)
  let hnext := polyTime_mkLit (polyTime_natAdd hb' sndIn) (polyTime_const _ codecBool false)
  let hb0 := polyTime_c3 (polyTime_listGetD d hl' (polyTime_const _ codecNat 0))
    (polyTime_listGetD d hl' (polyTime_const _ codecNat 1)) (polyTime_mkLit hb' (polyTime_const _ codecBool false))
  let hblast := polyTime_c3 hprev (polyTime_listGetD d hl' (polyTime_natSub hlen' (polyTime_const _ codecNat 2)))
    (polyTime_listGetD d hl' (polyTime_natSub hlen' (polyTime_const _ codecNat 1)))
  let hbmid := polyTime_c3 hprev (polyTime_listGetD d hl' hj1) hnext
  let hstep := polyTime_ite (polyTime_eq sndIn (polyTime_const _ codecNat 0)) hb0
    (polyTime_ite (polyTime_eq hj1 hlim') hblast hbmid)
  let gStep : γ → Nat → Clause3 := fun e j =>
    if decide (j = 0) = true then .c3 ((lFn e).getD 0 d) ((lFn e).getD 1 d) ⟨bFn e, false⟩
    else if decide (j + 1 = (lFn e).length - 2) = true then
      .c3 ⟨bFn e + (j - 1), true⟩ ((lFn e).getD ((lFn e).length - 2) d) ((lFn e).getD ((lFn e).length - 1) d)
    else .c3 ⟨bFn e + (j - 1), true⟩ ((lFn e).getD (j + 1) d) ⟨bFn e + j, false⟩
  let res := polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 0)) c0
    (polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 1)) (polyTime_listCons (polyTime_c1 hget0) c0)
      (polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 2)) (polyTime_listCons (polyTime_c2 hget0 hget1) c0)
        (polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 3))
          (polyTime_listCons (polyTime_c3 hget0 hget1 hget2) c0) (polyTime_listMap (f := gStep) hrange hstep))))
  ⟨res.prog, fun e => by
    have hs := res.spec e; simp only [hs, splitClauseFast, decide_eq_true_eq]
    split_ifs <;> try rfl
    congr 1; refine List.map_congr_left fun j _ => ?_; dsimp only [gStep, d]
    by_cases hj0 : j = 0
    · simp [hj0]
    · by_cases hjl : j + 1 = (lFn e).length - 2 <;> simp [hj0, hjl]⟩

private def tupleHasWit (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (t : Nat) : Bool :=
  let m := totalSBits sig G.univSize
  let xs := tupleOfIndex G.univSize sig.foArity t
  let cells := maxSNP0TupleCells φ G xs
  (allBoolLists cells.length).any fun vals =>
    qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells vals)) φ

private def rowClauseBlock (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig)
    (t idx : Nat) : List Clause3 :=
  let m := totalSBits sig G.univSize
  let w := max 1 φ.numSAtoms
  let xs := tupleOfIndex G.univSize sig.foArity t
  let cells := maxSNP0TupleCells φ G xs
  let vals := (allBoolLists cells.length).getD idx []
  if qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells vals)) φ then []
  else splitClauseFast (satRowLits cells vals) (m + t * (2 ^ φ.numSAtoms * w) + idx * w)

private def tupleClauses (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (t : Nat) : List Clause3 :=
  let cells := maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)
  if tupleHasWit sig φ G t then (List.range (allBoolLists cells.length).length).flatMap (rowClauseBlock sig φ G t)
  else []

private theorem satRowLits_vars {cells : List Nat} {vals : List Bool} {l : Lit}
    (hl : l ∈ satRowLits cells vals) : l.var ∈ cells := by
  simp only [satRowLits, List.mem_map, List.mem_range] at hl; rcases hl with ⟨i, hi, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
private theorem allBoolLists_length_eq (N : Nat) : (allBoolLists N).length = 2 ^ N := by
  induction N with | zero => simp [allBoolLists] | succ k ih => simp [allBoolLists, ih, Nat.pow_succ]; omega
private theorem tupleClauses_vars_lt (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig)
    {t : Nat} (ht : t < G.univSize ^ sig.foArity) :
    ∀ cl ∈ tupleClauses sig φ G t, ∀ l ∈ cl.lits,
      l.var < totalSBits sig G.univSize + G.univSize ^ sig.foArity * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) := by
  intro cl hcl l hl; dsimp only [tupleClauses] at hcl; split_ifs at hcl
  · rcases List.mem_flatMap.mp hcl with ⟨idx, hidx_mem, hsp⟩
    have hidx := List.mem_range.mp hidx_mem; dsimp only [rowClauseBlock] at hsp
    split_ifs at hsp
    · simp at hsp
    · rw [splitClauseFast_eq] at hsp
      rcases splitClause_vars _ _ cl hsp l hl with ⟨l0, hl0, heq⟩ | ⟨_, hhi⟩
      · have := (maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)).2.2
          l0.var (satRowLits_vars hl0)
        omega
      · have hlen := (maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)).2.1
        have hidx_pow : idx < 2 ^ φ.numSAtoms := by
          rw [allBoolLists_length_eq] at hidx; exact lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) hlen)
        have hrow_len : (satRowLits (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
            ((allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).getD idx
              [])).length ≤ φ.numSAtoms := by simpa [satRowLits] using hlen
        have hrl_max : (satRowLits (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
            ((allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).getD idx
              [])).length ≤ max 1 φ.numSAtoms := le_trans hrow_len (le_max_right _ _)
        have hmul_idx := Nat.mul_le_mul_right (max 1 φ.numSAtoms) (Nat.succ_le_of_lt hidx_pow)
        rw [Nat.succ_eq_add_one] at hmul_idx
        have hmul_t := Nat.mul_le_mul_right (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) (Nat.succ_le_of_lt ht)
        rw [Nat.succ_eq_add_one] at hmul_t
        have h1 : (t + 1) * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) =
            t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + 2 ^ φ.numSAtoms * max 1 φ.numSAtoms := by ring
        have h2 : t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idx * max 1 φ.numSAtoms + max 1 φ.numSAtoms =
            t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + (idx + 1) * max 1 φ.numSAtoms := by ring
        omega
  · simp at hcl

/-- Universal PY91 Theorem 2 `MAX SNP₀ → MAX-3SAT` instance construction. -/
def maxSNP0ToMax3SAT (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) : CNF3Inst where
  numVars := totalSBits sig G.univSize + G.univSize ^ sig.foArity * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms)
  clauses := (List.range (G.univSize ^ sig.foArity)).flatMap (tupleClauses sig φ G)
  vars_lt cl hcl l hl := by
    rcases List.mem_flatMap.mp hcl with ⟨t, ht, hcl_t⟩
    exact tupleClauses_vars_lt sig φ G (List.mem_range.mp ht) cl hcl_t l hl

private def maxSNP0ToMax3SAT_poly (sig : MaxSNPSig) (φ : QFForm sig) :
    PolyTime (relStructCodec sig) codecCNF3Inst (maxSNP0ToMax3SAT sig φ) :=
  let cG := relStructCodec sig; let k := φ.numSAtoms; let w := max 1 k; let stride := 2 ^ k * w
  let D := max (sig.existArities.foldl max 0) sig.foArity; let C := sig.existArities.length + stride + 2
  let hn := relStructUnivSizePoly sig; let hm := polyTime_existOffsetList hn sig.existArities
  let hfoPow := polyTime_natPowConst hn sig.foArity
  let hnv := polyTime_natAdd hm (polyTime_natMul hfoPow (polyTime_const cG codecNat stride))
  have hnv_b : ∀ G : RelStruct sig, (maxSNP0ToMax3SAT sig φ G).numVars ≤ C * ((cG.encode G).size + 1) ^ D := by
    intro G; have hlt := relStructCodec_univSize_lt G; change G.univSize < (cG.encode G).size at hlt
    have hsb := totalSBits_bound sig G.univSize
    have h1 : totalSBits sig G.univSize ≤ sig.existArities.length * ((cG.encode G).size + 1) ^ D :=
      le_trans hsb (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
    have h2 : G.univSize ^ sig.foArity ≤ ((cG.encode G).size + 1) ^ D :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have h3 : G.univSize ^ sig.foArity * stride ≤ stride * ((cG.encode G).size + 1) ^ D := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h2
    have h_c : sig.existArities.length + stride ≤ C := by dsimp only [C]; omega
    have h4 : (sig.existArities.length + stride) * ((cG.encode G).size + 1) ^ D ≤
        C * ((cG.encode G).size + 1) ^ D := Nat.mul_le_mul_right _ h_c
    have h5 : (sig.existArities.length + stride) * ((cG.encode G).size + 1) ^ D =
        sig.existArities.length * ((cG.encode G).size + 1) ^ D + stride * ((cG.encode G).size + 1) ^ D := by ring
    dsimp only [maxSNP0ToMax3SAT]
    exact le_trans (Nat.add_le_add h1 h3) (h5 ▸ h4)
  let hrange := polyTime_rangeBounded 1 sig.foArity hfoPow fun G => by
    have hlt : G.univSize < (cG.encode G).size := relStructCodec_univSize_lt G
    have hle : G.univSize ≤ (cG.encode G).size + 1 := by omega
    simpa [Nat.one_mul] using Nat.pow_le_pow_left hle sig.foArity
  let cT := codecProd cG codecNat
  let hG_t : PolyTime cT (relStructCodec sig) Prod.fst := ⟨.fst, fun _ => rfl⟩
  let ht_t : PolyTime cT codecNat Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hn_t := polyTime_comp hn hG_t; let hm_t := polyTime_comp hm hG_t
  let hxs_t := tupleOfIndexPoly hn_t ht_t sig.foArity
  let hraw_t := polyTime_comp (qfformAtomCellsPoly φ) (polyTime_pair hG_t hxs_t)
  let cR := codecProd cT codecNat; let hm_r := polyTime_comp hm_t (⟨.fst, fun _ => rfl⟩ : PolyTime cR cT Prod.fst)
  let hlt_raw := polyTime_natLt (⟨.snd, fun _ => rfl⟩ : PolyTime cR codecNat Prod.snd) hm_r
  let hlt_m_r : PolyTime cR codecBool (fun r => decide (r.2 < totalSBits sig r.1.1.univSize)) :=
    ⟨hlt_raw.prog, fun r => by dsimp only [totalSBits]; exact hlt_raw.spec r⟩
  let hcells_t : PolyTime cT (codecList codecNat)
      (fun q => maxSNP0TupleCells φ q.1 (tupleOfIndex q.1.univSize sig.foArity q.2)) :=
    polyTime_listDedupNat (polyTime_listFilter hraw_t hlt_m_r)
  let hrows_raw := polyTime_allBoolListsPrefix _ (polyTime_listLen hcells_t) k
  let hrows_t : PolyTime cT (codecList (codecList codecBool))
      (fun q => allBoolLists (maxSNP0TupleCells φ q.1 (tupleOfIndex q.1.univSize sig.foArity q.2)).length) :=
    ⟨hrows_raw.prog, fun q => by
      have hs := hrows_raw.spec q
      have hlen_k : (maxSNP0TupleCells φ q.1 (tupleOfIndex q.1.univSize sig.foArity q.2)).length ≤ k :=
        (maxSNP0TupleCells_props φ q.1 (tupleOfIndex q.1.univSize sig.foArity q.2)).2.1
      simpa [hlen_k] using hs⟩
  let cRow := codecProd cT (codecList codecBool)
  let hsat_row := qfformEvalLookupPoly k 0
    (polyTime_comp hG_t ⟨.fst, fun _ => rfl⟩) (polyTime_comp hxs_t ⟨.fst, fun _ => rfl⟩)
    (polyTime_comp hm_t ⟨.fst, fun _ => rfl⟩) (polyTime_const cRow (codecList codecBool) [])
    (polyTime_comp hcells_t ⟨.fst, fun _ => rfl⟩) (⟨.snd, fun _ => rfl⟩ : PolyTime cRow (codecList codecBool) Prod.snd)
    (fun r => by
      simp only [Nat.pow_zero, Nat.mul_one]
      exact (maxSNP0TupleCells_props φ r.1.1 (tupleOfIndex r.1.1.univSize sig.foArity r.1.2)).2.1) φ
  let hwit_t := polyTime_listAny hrows_t hsat_row
  let hidx_range := polyTime_rangeBounded (2 ^ k) 0 (polyTime_listLen hrows_t) fun q => by
    simp only [Nat.pow_zero, Nat.mul_one, allBoolLists_length_eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (maxSNP0TupleCells_props φ q.1 (tupleOfIndex q.1.univSize sig.foArity q.2)).2.1
  let cIdx := codecProd cT codecNat; let fstIdx : PolyTime cIdx cT Prod.fst := ⟨.fst, fun _ => rfl⟩
  let sndIdx : PolyTime cIdx codecNat Prod.snd := ⟨.snd, fun _ => rfl⟩
  let hvals_i := polyTime_listGetD ([] : List Bool) (polyTime_comp hrows_t fstIdx) sndIdx
  let hcells_i := polyTime_comp hcells_t fstIdx; let hsat_i := polyTime_comp hsat_row (polyTime_pair fstIdx hvals_i)
  let hr_range := polyTime_rangeBounded k 0 (polyTime_listLen hcells_i) fun r => by
    simp only [Nat.pow_zero, Nat.mul_one]
    exact (maxSNP0TupleCells_props φ r.1.1 (tupleOfIndex r.1.1.univSize sig.foArity r.1.2)).2.1
  let hlits_i := polyTime_listMap hr_range (polyTime_mkLit
    (polyTime_listGetD 0 (polyTime_comp hcells_i ⟨.fst, fun _ => rfl⟩) ⟨.snd, fun _ => rfl⟩)
    (polyTime_listGetD false (polyTime_comp hvals_i ⟨.fst, fun _ => rfl⟩) ⟨.snd, fun _ => rfl⟩))
  let hbase_i := polyTime_natAdd (polyTime_natAdd (polyTime_comp hm_t fstIdx)
    (polyTime_natMul (polyTime_comp ht_t fstIdx) (polyTime_const _ codecNat stride)))
    (polyTime_natMul sndIdx (polyTime_const _ codecNat w))
  let hsplit_i := polyTime_splitClauseFast k hlits_i hbase_i fun r => by
    simpa [satRowLits] using (maxSNP0TupleCells_props φ r.1.1 (tupleOfIndex r.1.1.univSize sig.foArity r.1.2)).2.1
  let hblock_i := polyTime_ite hsat_i (polyTime_const cIdx (codecList codecClause3) []) hsplit_i
  let hblock' : PolyTime cIdx (codecList codecClause3) (fun p => rowClauseBlock sig φ p.1.1 p.1.2 p.2) :=
    ⟨hblock_i.prog, fun p => by
      simpa [rowClauseBlock, satRowLits, totalSBits, w, stride, k, List.getD_eq_getElem?_getD] using hblock_i.spec p⟩
  let hwit' : PolyTime cT codecBool (fun q => tupleHasWit sig φ q.1 q.2) :=
    ⟨hwit_t.prog, fun q => by simpa [tupleHasWit, totalSBits] using hwit_t.spec q⟩
  let htup : PolyTime cT (codecList codecClause3) (fun q => tupleClauses sig φ q.1 q.2) :=
    polyTime_ite hwit' (polyTime_listFlatMap hidx_range hblock') (polyTime_const cT (codecList codecClause3) [])
  let hpair : PolyTime cG (codecProd (codecList codecBool) (codecList codecClause3))
      (fun G => (List.replicate (maxSNP0ToMax3SAT sig φ G).numVars false,
        (List.range (G.univSize ^ sig.foArity)).flatMap (tupleClauses sig φ G))) :=
    polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hnv_b) (polyTime_listFlatMap hrange htup)
  ⟨hpair.prog, fun G => by
    have hs := hpair.spec G
    have henc_u : (codecList codecBool).encode (List.replicate (maxSNP0ToMax3SAT sig φ G).numVars false) =
        codecUnaryNat.encode (maxSNP0ToMax3SAT sig φ G).numVars := by simp [codecList, codecUnaryNat, codecBool]
    dsimp only [codecProd] at hs; change hpair.prog.eval (cG.encode G) = _ at hs; rw [henc_u] at hs
    simpa [codecCNF3Inst, codecUnaryNatList, maxSNP0ToMax3SAT] using hs⟩

/-- Canonical `L`-reduction solution pullback `g(G, y) := y[0 .. totalSBits sig G.univSize - 1]`. -/
def max3SATToMaxSNP0Sol (sig : MaxSNPSig) (G : RelStruct sig) (y : List Bool) : List Bool :=
  (List.range (totalSBits sig G.univSize)).map fun i => y.getD i false

private def max3SATToMaxSNP0Sol_poly (sig : MaxSNPSig) :
    PolyTime (codecProd (relStructCodec sig) (codecList codecBool)) (codecList codecBool)
      (fun p => max3SATToMaxSNP0Sol sig p.1 p.2) :=
  let cIn := codecProd (relStructCodec sig) (codecList codecBool)
  let D := sig.existArities.foldl max 0
  let hm := polyTime_existOffsetList (polyTime_comp (relStructUnivSizePoly sig) ⟨.fst, fun _ => rfl⟩) sig.existArities
  let hrange := polyTime_rangeBounded (sig.existArities.length + 1) D hm fun p => by
    have hlt := relStructCodec_univSize_lt p.1; have hsb := totalSBits_bound sig p.1.univSize
    have hsz : ((relStructCodec sig).encode p.1).size ≤ (cIn.encode p).size := by simp [cIn, codecProd, Val.size]; omega
    have hle : p.1.univSize + 1 ≤ (cIn.encode p).size + 1 := by omega
    exact le_trans hsb (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left hle D))
  let hmap := polyTime_listMap hrange (polyTime_listGetD false
    (polyTime_comp (⟨.snd, fun _ => rfl⟩ : PolyTime cIn (codecList codecBool) Prod.snd) ⟨.fst, fun _ => rfl⟩)
    (⟨.snd, fun _ => rfl⟩ : PolyTime _ codecNat Prod.snd))
  ⟨hmap.prog, fun p => hmap.spec p⟩

private def padBoolList (w : Nat) (bs : List Bool) : List Bool := (List.range w).map fun i => bs.getD i false
private def extAssign (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (S : List Bool) : List Bool :=
  let w := max 1 φ.numSAtoms
  S ++ ((List.range (G.univSize ^ sig.foArity)).flatMap fun t =>
    (List.range (2 ^ φ.numSAtoms)).flatMap fun idx =>
      let cells := maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)
      padBoolList w (splitClauseWitness S (satRowLits cells ((allBoolLists cells.length).getD idx []))))
private theorem flatMap_constLen_len {α : Type} (xs : List α) (f : α → List Bool) (L : Nat)
    (hf : ∀ x ∈ xs, (f x).length = L) : (xs.flatMap f).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        hf x List.mem_cons_self, ih fun z hz => hf z (List.mem_cons_of_mem x hz)]; omega
private theorem getD_flatMap_constLen {α : Type} (xs : List α) (f : α → List Bool) (L : Nat)
    (hf : ∀ x ∈ xs, (f x).length = L) (q j : Nat) (hq : q < xs.length) (hj : j < L) :
    (xs.flatMap f).getD (q * L + j) false = (f xs[q]).getD j false := by
  induction xs generalizing q with
  | nil => cases hq
  | cons x xs ih =>
      have hfx := hf x List.mem_cons_self
      cases q with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      | succ q' =>
          have hsub : L ≤ (q' + 1) * L + j :=
            Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos q')) (Nat.le_add_right _ _)
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfx]
          rw [show (q' + 1) * L + j - L = q' * L + j by rw [Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel],
            ← List.getD_eq_getElem?_getD]
          exact ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) q' (by simpa using hq)

private theorem extAssign_spec (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig)
    {S : List Bool} (hS : S.length = totalSBits sig G.univSize) :
    (extAssign sig φ G S).length = (maxSNP0ToMax3SAT sig φ G).numVars ∧
    (∀ c, c < totalSBits sig G.univSize → (extAssign sig φ G S).getD c false = S.getD c false) ∧
    (∀ t idx j, t < G.univSize ^ sig.foArity → idx < 2 ^ φ.numSAtoms → j < max 1 φ.numSAtoms →
      (extAssign sig φ G S).getD (totalSBits sig G.univSize + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) +
        idx * max 1 φ.numSAtoms + j) false =
      (splitClauseWitness S (satRowLits (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
        ((allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).getD idx []))).getD
          j false) := by
  set w := max 1 φ.numSAtoms; set stride := 2 ^ φ.numSAtoms * w
  have hinner : ∀ t : Nat, ((List.range (2 ^ φ.numSAtoms)).flatMap fun idx =>
      padBoolList w (splitClauseWitness S (satRowLits
        (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t))
        ((allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).getD idx [])))).length =
      stride := fun t => by
    rw [flatMap_constLen_len _ _ w (fun _ _ => by simp [padBoolList]), List.length_range]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [extAssign, maxSNP0ToMax3SAT]
    rw [List.length_append, hS, flatMap_constLen_len _ _ stride (fun t _ => hinner t), List.length_range]
  · intro c hc; dsimp only [extAssign]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · intro t idx j ht hidx hj; dsimp only [extAssign]
    have hge : S.length ≤ totalSBits sig G.univSize + t * stride + idx * w + j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hS]
    rw [show totalSBits sig G.univSize + t * stride + idx * w + j - totalSBits sig G.univSize =
      t * stride + (idx * w + j) by omega, ← List.getD_eq_getElem?_getD]
    have hlt_s : idx * w + j < stride := by
      have h1 := Nat.mul_le_mul_right w hidx
      have h2 : idx * w + j < (idx + 1) * w := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le h2 h1
    rw [getD_flatMap_constLen _ _ stride (fun t _ => hinner t) t (idx * w + j) (by simpa using ht) hlt_s]
    simp only [List.getElem_range]
    rw [getD_flatMap_constLen _ _ w (fun _ _ => by simp [padBoolList]) idx j (by simpa using hidx) hj]
    simp only [List.getElem_range, padBoolList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

private theorem list_countP_flatMap {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map fun x => (f x).countP p).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.countP_append, ih]

private theorem list_length_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem list_sum_map_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have ihs := ih fun z hz => h z (List.mem_cons_of_mem x hz)
      simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_map_eq_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  congr 1; exact List.map_congr_left h

private theorem list_sum_drop1_le {α : Type} (xs : List α) (f g : α → Nat) {x₀ : α}
    (hx₀ : x₀ ∈ xs) (hle : ∀ x ∈ xs, f x ≤ g x) (hdrop : f x₀ + 1 ≤ g x₀) :
    (xs.map f).sum + 1 ≤ (xs.map g).sum := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]; rcases List.mem_cons.mp hx₀ with rfl | hmem
      · have := list_sum_map_le_of_pointwise xs f g fun z hz => hle z (List.mem_cons_of_mem x₀ hz); omega
      · have := hle x List.mem_cons_self; have := ih hmem fun z hz => hle z (List.mem_cons_of_mem x hz); omega

private theorem list_sum_drop1_eq {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (f g : α → Nat) {x₀ : α} (hx₀ : x₀ ∈ xs) (heq : ∀ x ∈ xs, x ≠ x₀ → f x = g x) (hdrop : f x₀ + 1 = g x₀) :
    (xs.map f).sum + 1 = (xs.map g).sum := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]; rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
      rcases List.mem_cons.mp hx₀ with rfl | hmem
      · have := list_sum_map_eq_of_pointwise xs f g fun z hz =>
          heq z (List.mem_cons_of_mem x₀ hz) (fun h => hx_not (h ▸ hz)); omega
      · have := heq x List.mem_cons_self (fun h => hx_not (h ▸ hmem))
        have := ih hxs_nd hmem fun z hz hne => heq z (List.mem_cons_of_mem x hz) hne; omega

private theorem satRowLits_any_iff (cells : List Nat) (vals : List Bool) (hv : vals.length = cells.length)
    (b : List Bool) : (satRowLits cells vals).any (Lit.eval b) = true ↔ (cells.map fun c => b.getD c false) ≠ vals := by
  dsimp only [satRowLits]; rw [List.any_eq_true]; constructor
  · rintro ⟨l, hl, hev⟩ heq; rcases List.mem_map.mp hl with ⟨i, hi_mem, rfl⟩
    have hi := List.mem_range.mp hi_mem
    have hci : (cells.map fun c => b.getD c false)[i]? = some (b.getD (cells.getD i 0) false) := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getD_eq_getElem?_getD]; rfl
    have hvi : vals[i]? = some (vals.getD i false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv ▸ hi)]; rfl
    have hboth := congrArg (·[i]?) heq; rw [hci, hvi, Option.some.injEq] at hboth
    dsimp only [Lit.eval] at hev; rw [hboth] at hev
    cases hv0 : vals.getD i false <;> rw [hv0] at hev <;> simp at hev
  · intro hne; by_contra hnone; apply hne
    refine List.ext_getElem (by simpa using hv.symm) fun i hi1 hi2 => ?_
    have hi : i < cells.length := by simpa using hi1
    have hnot : (⟨cells.getD i 0, vals.getD i false⟩ : Lit).eval b = false :=
      Bool.eq_false_iff.mpr fun h => hnone ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩
    have hget : b.getD (cells.getD i 0) false = vals.getD i false := by
      dsimp only [Lit.eval] at hnot
      cases hb0 : b.getD (cells.getD i 0) false <;> cases hv0 : vals.getD i false <;> simp_all
    simpa [List.getD_eq_getElem?_getD, hi, hv ▸ hi] using hget

private theorem clampBits_lookupPrefixAssign_eq_bits {m : Nat} (cells : List Nat) (hnd : cells.Nodup)
    (hcm : ∀ c ∈ cells, c < m) (b : List Bool) :
    ∀ c ∈ cells, clampBits m (lookupPrefixAssign [] cells (cells.map fun q => b.getD q false)) c =
      b.getD c false := by
  intro c hc; dsimp only [clampBits]; simp only [hcm c hc, ↓reduceIte]
  rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
  have hlk := lookupPrefixAssign_nil_of_nodup hnd hi (vals := cells.map fun q => b.getD q false)
  have h1 : cells.getD i 0 = cells[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h2 : (cells.map fun q => b.getD q false).getD i false = b.getD cells[i] false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [h1] at hlk; rw [hlk, h2]

private theorem tupleClauses_bounds (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig)
    {t : Nat} (ht : t < G.univSize ^ sig.foArity) {S : List Bool} (hS : S.length = totalSBits sig G.univSize)
    (y : List Bool) :
    ((tupleClauses sig φ G t).countP (Clause3.eval (extAssign sig φ G S)) +
      (if tupleHasWit sig φ G t = true then 1 else 0) = (tupleClauses sig φ G t).length +
      (if φ.eval G S (tupleOfIndex G.univSize sig.foArity t) = true then 1 else 0)) ∧
    ((tupleClauses sig φ G t).countP (Clause3.eval y) +
      (if tupleHasWit sig φ G t = true then 1 else 0) ≤ (tupleClauses sig φ G t).length +
      (if φ.eval G (max3SATToMaxSNP0Sol sig G y) (tupleOfIndex G.univSize sig.foArity t) = true then 1 else 0)) := by
  set m := totalSBits sig G.univSize; set xs := tupleOfIndex G.univSize sig.foArity t
  set cells := maxSNP0TupleCells φ G xs; set rows := allBoolLists cells.length
  have ⟨hnd, hlen, hcm⟩ := maxSNP0TupleCells_props φ G xs; have hrows_nd := allBoolLists_nodup cells.length
  have hex_S := extAssign_spec sig φ G hS; let Sy := max3SATToMaxSNP0Sol sig G y
  have hSy_len : Sy.length = m := by dsimp only [Sy, max3SATToMaxSNP0Sol, m]; simp
  have hSy_get : ∀ c, c < m → Sy.getD c false = y.getD c false := fun c hc => by
    simp only [Sy, max3SATToMaxSNP0Sol, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_range (by simpa [m] using hc)]; rfl
  by_cases hwit : tupleHasWit sig φ G t = true
  · have hwit' : (rows.any fun vals =>
        qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells vals)) φ) = true := hwit
    have hcl_eq : tupleClauses sig φ G t = (List.range rows.length).flatMap (rowClauseBlock sig φ G t) := by
      dsimp only [tupleClauses]; simp only [hwit, ↓reduceIte]; rfl
    rw [hcl_eq, list_countP_flatMap, list_countP_flatMap, list_length_flatMap]
    simp only [hwit, ↓reduceIte]
    have hvals_len : ∀ idx, idx < rows.length → (rows.getD idx []).length = cells.length := fun idx hidx =>
      mem_allBoolLists_iff.mp (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
                                  exact List.getElem_mem hidx)
    have hidx_lt : ∀ idx, idx < rows.length → idx < 2 ^ φ.numSAtoms := fun idx hidx => by
      rw [allBoolLists_length_eq] at hidx; exact lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) hlen)
    have hS_eval_loc : ∀ b : List Bool, b.length = m →
        qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (cells.map fun c => b.getD c false))) φ =
        φ.eval G b xs := fun b hb => by
      rw [← eval_clampBits_eq_eval φ G xs hb]; refine condScoreMaxSNP0_loc φ G xs _ _ fun c hc => ?_
      have h1 := clampBits_lookupPrefixAssign_eq_bits cells hnd hcm b c hc
      dsimp only [clampBits] at h1 ⊢; simpa [hcm c hc] using h1
    have hne_of_false : ∀ (idx : Nat), idx < rows.length →
        qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idx []))) φ = false →
        satRowLits cells (rows.getD idx []) ≠ [] := fun idx hidx hsat he => by
      have hc0 : cells = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg List.length he; simpa [satRowLits] using this)
      have hrow_nil : rows.getD idx [] = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hvals_len idx hidx, hc0, List.length_nil])
      rcases List.any_eq_true.mp hwit' with ⟨v, hv_mem, hv_sat⟩
      have hvl : v.length = cells.length := mem_allBoolLists_iff.mp hv_mem
      rw [hc0] at hvl; have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hvl
      rw [hv_nil] at hv_sat; rw [hrow_nil] at hsat; simp [hsat] at hv_sat
    have hper_S : ∀ idx ∈ List.range rows.length,
        (rowClauseBlock sig φ G t idx).countP (Clause3.eval (extAssign sig φ G S)) =
        if (satRowLits cells (rows.getD idx [])).any (Lit.eval S) = true ∨
            qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idx []))) φ = true
        then (rowClauseBlock sig φ G t idx).length
        else (rowClauseBlock sig φ G t idx).length - 1 := fun idx hidx_mem => by
      have hidx := List.mem_range.mp hidx_mem
      have hrc : rowClauseBlock sig φ G t idx =
          if qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idx []))) φ = true
          then [] else splitClauseFast (satRowLits cells (rows.getD idx []))
            (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idx * max 1 φ.numSAtoms) := rfl
      rw [hrc]
      by_cases hsat : qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idx []))) φ = true
      · simp only [hsat, ↓reduceIte, or_true, List.countP_nil, List.length_nil]
      · simp only [hsat, Bool.false_eq_true, ↓reduceIte, or_false, splitClauseFast_eq]
        have hlen' : cells.length ≤ φ.numSAtoms := hlen
        have hbits : ∀ i < (satRowLits cells (rows.getD idx [])).length - 3, (extAssign sig φ G S).getD
              (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idx * max 1 φ.numSAtoms + i) false =
            (splitClauseWitness S (satRowLits cells (rows.getD idx []))).getD i false := fun i hi =>
          hex_S.2.2 t idx i ht (hidx_lt idx hidx)
            (by simp only [satRowLits, List.length_map, List.length_range] at hi; omega)
        exact splitClauseWitness_eval S (extAssign sig φ G S) (satRowLits cells (rows.getD idx []))
          (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idx * max 1 φ.numSAtoms)
          (hne_of_false idx hidx (Bool.eq_false_iff.mpr hsat)) hbits fun l hl => by
            dsimp only [Lit.eval]; rw [hex_S.2.1 _ (hcm _ (satRowLits_vars hl))]
    let valsS := cells.map fun c => S.getD c false; let valsSy := cells.map fun c => Sy.getD c false
    constructor
    · cases hS_ev : φ.eval G S xs
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rcases List.getElem_of_mem (mem_allBoolLists_iff.mpr (by simp [valsS]) : valsS ∈ rows) with
          ⟨idxS, hidxS, hgetS⟩
        have hvalsS_at : rows.getD idxS [] = valsS := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxS]; exact hgetS
        have hsatS : qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idxS []))) φ =
            false := by rw [hvalsS_at, hS_eval_loc S hS, hS_ev]
        have hlen_at : 1 ≤ (rowClauseBlock sig φ G t idxS).length := by
          dsimp only [rowClauseBlock]
          change 1 ≤ (if qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idxS []))) φ = true
            then [] else splitClauseFast (satRowLits cells (rows.getD idxS [])) _).length
          simp only [hsatS, Bool.false_eq_true, ↓reduceIte, splitClauseFast_eq, splitClause_length]
          have hrl : 1 ≤ (satRowLits cells (rows.getD idxS [])).length :=
            Nat.pos_of_ne_zero fun h => hne_of_false idxS hidxS hsatS (List.eq_nil_of_length_eq_zero h)
          split_ifs <;> omega
        refine list_sum_drop1_eq (List.range rows.length) List.nodup_range _ _ (List.mem_range.mpr hidxS)
          (fun idx hidx_mem hne => by
            have hidx := List.mem_range.mp hidx_mem; rw [hper_S idx hidx_mem]
            have hneq : (satRowLits cells (rows.getD idx [])).any (Lit.eval S) = true := by
              rw [satRowLits_any_iff cells _ (hvals_len idx hidx) S]; intro hsame
              have hget1 : rows[idx] = valsS := by
                have hgd : rows.getD idx [] = rows[idx]?.getD [] := List.getD_eq_getElem?_getD
                rw [List.getElem?_eq_getElem hidx] at hgd; exact hgd.symm.trans hsame.symm
              exact hne (hrows_nd.getElem_inj_iff.mp (hget1.trans hgetS.symm))
            simp only [hneq, true_or, ↓reduceIte])
          (by
            rw [hper_S idxS (List.mem_range.mpr hidxS)]
            have hfalse : ¬((satRowLits cells (rows.getD idxS [])).any (Lit.eval S) = true ∨
                qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idxS []))) φ =
                  true) := by
              rw [not_or, satRowLits_any_iff cells _ (hvals_len idxS hidxS) S]
              exact ⟨not_not.mpr hvalsS_at.symm, by rw [hsatS]; decide⟩
            simp only [hfalse, ↓reduceIte]; omega)
      · simp only [↓reduceIte]
        have hsum_eq : (List.map (fun idx => (rowClauseBlock sig φ G t idx).countP (Clause3.eval (extAssign sig φ G S)))
            (List.range rows.length)).sum =
            (List.map (fun idx => (rowClauseBlock sig φ G t idx).length) (List.range rows.length)).sum := by
          refine list_sum_map_eq_of_pointwise (List.range rows.length) _ _ fun idx hidx_mem => ?_
          have hidx := List.mem_range.mp hidx_mem; rw [hper_S idx hidx_mem]
          by_cases hsat : qfformEvalBits G xs
              (clampBits m (lookupPrefixAssign [] cells (rows.getD idx []))) φ = true
          · simp only [hsat, or_true, ↓reduceIte]
          · have hneq : (satRowLits cells (rows.getD idx [])).any (Lit.eval S) = true := by
              rw [satRowLits_any_iff cells _ (hvals_len idx hidx) S]; intro hsame
              exact hsat (by rw [← hsame, hS_eval_loc S hS, hS_ev])
            simp only [hneq, true_or, ↓reduceIte]
        rw [hsum_eq]
    · cases hSy_ev : φ.eval G Sy xs
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rcases List.getElem_of_mem (mem_allBoolLists_iff.mpr (by simp [valsSy]) : valsSy ∈ rows) with
          ⟨idxSy, hidxSy, hgetSy⟩
        have hvalsSy_at : rows.getD idxSy [] = valsSy := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxSy]; exact hgetSy
        have hsatSy : qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idxSy []))) φ =
            false := by rw [hvalsSy_at, hS_eval_loc Sy hSy_len, hSy_ev]
        have hne_row := hne_of_false idxSy hidxSy hsatSy
        have hall_false : ∀ l ∈ satRowLits cells (rows.getD idxSy []), l.eval y = false := fun l hl => by
          rw [show l.eval y = l.eval Sy from by dsimp only [Lit.eval]; rw [hSy_get _ (hcm _ (satRowLits_vars hl))]]
          by_contra htrue
          exact absurd hvalsSy_at.symm ((satRowLits_any_iff cells _ (hvals_len idxSy hidxSy) Sy).mp
            (List.any_eq_true.mpr ⟨l, hl, Bool.eq_true_of_not_eq_false htrue⟩))
        have hub_at : (rowClauseBlock sig φ G t idxSy).countP (Clause3.eval y) + 1 ≤
            (rowClauseBlock sig φ G t idxSy).length := by
          have hrc : rowClauseBlock sig φ G t idxSy =
              if qfformEvalBits G xs (clampBits m (lookupPrefixAssign [] cells (rows.getD idxSy []))) φ = true
              then [] else splitClauseFast (satRowLits cells (rows.getD idxSy []))
                (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idxSy * max 1 φ.numSAtoms) := rfl
          rw [hrc]; simp only [hsatSy, Bool.false_eq_true, ↓reduceIte, splitClauseFast_eq]
          have hub := splitClause_unsat_ub (satRowLits cells (rows.getD idxSy []))
            (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idxSy * max 1 φ.numSAtoms) y hne_row hall_false
          have hlen1 : 1 ≤ (splitClause (satRowLits cells (rows.getD idxSy []))
              (m + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) + idxSy * max 1 φ.numSAtoms)).length := by
            rw [splitClause_length]
            have hrl : 1 ≤ (satRowLits cells (rows.getD idxSy [])).length :=
              Nat.pos_of_ne_zero fun h => hne_row (List.eq_nil_of_length_eq_zero h)
            split_ifs <;> omega
          omega
        exact list_sum_drop1_le (List.range rows.length) _ _ (List.mem_range.mpr hidxSy)
          (fun _ _ => List.countP_le_length) hub_at
      · simp only [↓reduceIte]
        have := list_sum_map_le_of_pointwise (List.range rows.length)
          (fun idx => (rowClauseBlock sig φ G t idx).countP (Clause3.eval y))
          (fun idx => (rowClauseBlock sig φ G t idx).length) (fun _ _ => List.countP_le_length)
        omega
  · have hfalse : ∀ b : List Bool, b.length = m → φ.eval G b xs = false := fun b hb => by
      rw [← eval_clampBits_eq_eval φ G xs hb]
      have heq := condScoreMaxSNP0_loc φ G xs (fun c => b.getD c false) (lookupPrefixAssign [] cells
        (cells.map fun c => b.getD c false)) fun c hc => by
        have h1 := clampBits_lookupPrefixAssign_eq_bits cells hnd hcm b c hc
        dsimp only [clampBits] at h1 ⊢; simpa [hcm c hc] using h1.symm
      rw [heq]; refine Bool.eq_false_iff.mpr fun htrue => hwit ?_
      exact List.any_eq_true.mpr ⟨cells.map fun c => b.getD c false,
        mem_allBoolLists_iff.mpr (by simp [cells, xs]), htrue⟩
    have hcl_nil : tupleClauses sig φ G t = [] := by
      simp only [tupleClauses, hwit, Bool.false_eq_true, ↓reduceIte]
    simp [hcl_nil, hwit, hfalse S hS]

private theorem tupleClauses_length_le (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (t : Nat) :
    (tupleClauses sig φ G t).length ≤
      if tupleHasWit sig φ G t = true then 2 ^ φ.numSAtoms * max 1 φ.numSAtoms else 0 := by
  dsimp only [tupleClauses, rowClauseBlock]; split_ifs with hw
  · rw [list_length_flatMap]
    set cells := maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)
    set rows := allBoolLists cells.length
    have hlen := (maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)).2.1
    have hper : ∀ idx ∈ List.range rows.length,
        (if qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
            (clampBits (totalSBits sig G.univSize) (lookupPrefixAssign [] cells (rows.getD idx []))) φ
          then [] else splitClauseFast (satRowLits cells (rows.getD idx []))
            (totalSBits sig G.univSize + t * (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) +
              idx * max 1 φ.numSAtoms)).length ≤ max 1 φ.numSAtoms := fun idx _ => by
      split_ifs
      · exact Nat.zero_le _
      · rw [splitClauseFast_eq, splitClause_length]
        have hsl : (satRowLits cells (rows.getD idx [])).length = cells.length := by simp [satRowLits]
        have hlen' : cells.length ≤ φ.numSAtoms := hlen; rw [hsl]; split_ifs <;> omega
    have hsum := list_sum_map_le_of_pointwise (List.range rows.length) _ (fun _ => max 1 φ.numSAtoms) hper
    have hconst : ((List.range rows.length).map fun _ => max 1 φ.numSAtoms).sum =
        rows.length * max 1 φ.numSAtoms := by simp
    have hrl : rows.length ≤ 2 ^ φ.numSAtoms := by
      rw [allBoolLists_length_eq]; exact Nat.pow_le_pow_right (by decide) hlen
    exact le_trans hsum (hconst ▸ Nat.mul_le_mul_right _ hrl)
  · simp
private theorem list_sum_add_eq {α : Type} (xs : List α) (a b : α → Nat) :
    (xs.map fun t => a t + b t).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with | nil => simp | cons u us ih => simp only [List.map_cons, List.sum_cons, ih]; omega
private theorem lookupPrefixAssign_nil_of_notin (free : List Nat) (vals : List Bool) {c : Nat}
    (hc : c ∉ free) : lookupPrefixAssign [] free vals c = false := by
  simp only [lookupPrefixAssign, List.length_nil, Nat.not_lt_zero, ↓reduceIte]; rw [Bool.eq_false_iff]
  intro hany; rw [List.any_eq_true] at hany; rcases hany with ⟨i, hi, hdec⟩; have hi' := List.mem_range.mp hi
  rw [Bool.and_eq_true, decide_eq_true_eq] at hdec; apply hc
  rw [← hdec.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'

/-- **PY91 Theorem 2 (`MAX SNP₀ ≤_L MAX-3SAT`):** Every `MAX SNP₀` problem `(sig, φ)`
`L`-reduces unconditionally to `MAX-3SAT` with instance-independent constants
`(α = 2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms, β = 1)`. -/
def py91_maxSNP0_lReduces_to_max3sat (sig : MaxSNPSig) (φ : QFForm sig) :
    LReduction (maxSNP0Problem sig φ) max3SAT
      ((2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms : Nat) : Rat) 1 where
  alpha_pos := by positivity
  beta_pos := one_pos
  f := maxSNP0ToMax3SAT sig φ
  f_poly := maxSNP0ToMax3SAT_poly sig φ
  g := max3SATToMaxSNP0Sol sig
  g_poly := max3SATToMaxSNP0Sol_poly sig
  g_valid G _ _ := by simp [maxSNP0Problem, max3SATToMaxSNP0Sol]
  opt_bound G := by
    change RelStruct sig at G
    have hsat := py91_maxSNP0_expectation_satCount sig φ G
    have hwit_eq : (List.range (G.univSize ^ sig.foArity)).countP (tupleHasWit sig φ G) =
        (List.range (G.univSize ^ sig.foArity)).countP (fun t =>
          (allBoolLists (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)).length).any
            fun vals => qfformEvalBits G (tupleOfIndex G.univSize sig.foArity t)
              (lookupPrefixAssign [] (maxSNP0TupleCells φ G (tupleOfIndex G.univSize sig.foArity t)) vals) φ) := by
      congr 1; ext t; dsimp only [tupleHasWit]; congr 1; ext vals
      refine qfformEvalBits_valid_cells G (tupleOfIndex G.univSize sig.foArity t) _ _ φ
        (fun c hc => by dsimp only [clampBits]; simp only [decide_eq_true_eq.mp (List.mem_filter.mp hc).2, ↓reduceIte])
        (fun c hc => ⟨by dsimp only [clampBits]; simp only [Nat.not_lt.mpr hc, ↓reduceIte],
          lookupPrefixAssign_nil_of_notin _ vals fun hmem =>
            by have := (maxSNP0TupleCells_props φ G (tupleOfIndex G.univSize sig.foArity t)).2.2 c hmem; omega⟩)
    have hlen_le : (maxSNP0ToMax3SAT sig φ G).clauses.length ≤
        (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) *
          (List.range (G.univSize ^ sig.foArity)).countP (tupleHasWit sig φ G) := by
      dsimp only [maxSNP0ToMax3SAT]; rw [list_length_flatMap, list_countP_eq_sum_ite, list_mul_sum_eq]
      exact list_sum_map_le_of_pointwise (List.range (G.univSize ^ sig.foArity)) _ _ fun t _ => by
        have hb := tupleClauses_length_le sig φ G t; split_ifs at hb ⊢ <;> simp at hb ⊢ <;> exact hb
    have hnat : max3SAT.optVal (maxSNP0ToMax3SAT sig φ G) ≤
        2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms * (maxSNP0Problem sig φ).optVal G := by
      rw [hwit_eq] at hlen_le
      calc max3SAT.optVal (maxSNP0ToMax3SAT sig φ G)
          ≤ (maxSNP0ToMax3SAT sig φ G).clauses.length := optVal_le_clauses_max3SAT _
        _ ≤ (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) * _ := hlen_le
        _ ≤ (2 ^ φ.numSAtoms * max 1 φ.numSAtoms) * (2 ^ φ.numSAtoms * (maxSNP0Problem sig φ).optVal G) :=
            Nat.mul_le_mul_left _ hsat
        _ = 2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms * (maxSNP0Problem sig φ).optVal G := by
            rw [Nat.two_mul, Nat.pow_add]; ring
    exact_mod_cast hnat
  gap_bound G y hy := by
    change RelStruct sig at G
    let W := (List.range (G.univSize ^ sig.foArity)).countP (tupleHasWit sig φ G)
    let C := (maxSNP0ToMax3SAT sig φ G).clauses.length
    have hsum_y : max3SAT.val (maxSNP0ToMax3SAT sig φ G) y + W ≤
        C + maxSNP0Val sig φ G (max3SATToMaxSNP0Sol sig G y) := by
      dsimp only [max3SAT, maxSNP0ToMax3SAT, maxSNP0Val, W, C]
      rw [list_countP_flatMap, list_length_flatMap, list_countP_eq_sum_ite, list_countP_eq_sum_ite]
      have h1 := list_sum_map_le_of_pointwise (List.range (G.univSize ^ sig.foArity)) _ _ fun t ht =>
        (tupleClauses_bounds sig φ G (List.mem_range.mp ht)
          (S := max3SATToMaxSNP0Sol sig G y) (by simp [max3SATToMaxSNP0Sol]) y).2
      rw [list_sum_add_eq, list_sum_add_eq] at h1; exact h1
    have hsum_S : ∀ S : List Bool, S.length = totalSBits sig G.univSize →
        max3SAT.val (maxSNP0ToMax3SAT sig φ G) (extAssign sig φ G S) + W =
        C + maxSNP0Val sig φ G S := fun S hS => by
      dsimp only [max3SAT, maxSNP0ToMax3SAT, maxSNP0Val, W, C]
      rw [list_countP_flatMap, list_length_flatMap, list_countP_eq_sum_ite, list_countP_eq_sum_ite]
      have h1 := list_sum_map_eq_of_pointwise (List.range (G.univSize ^ sig.foArity)) _ _ fun t ht =>
        (tupleClauses_bounds sig φ G (List.mem_range.mp ht) hS y).1
      rw [list_sum_add_eq, list_sum_add_eq] at h1; exact h1
    rcases (maxSNP0Problem sig φ).optVal_attained G with ⟨Sopt, hSopt_v, hSopt_e⟩
    have hSopt_len : Sopt.length = totalSBits sig G.univSize := by simpa [maxSNP0Problem] using hSopt_v
    have hopt_val : max3SAT.val (maxSNP0ToMax3SAT sig φ G) (extAssign sig φ G Sopt) ≤
        max3SAT.optVal (maxSNP0ToMax3SAT sig φ G) :=
      max3SAT.val_le_optVal (by simp [max3SAT, (extAssign_spec sig φ G hSopt_len).1])
    have hS := hsum_S Sopt hSopt_len
    have hopt_eq : maxSNP0Val sig φ G Sopt = (maxSNP0Problem sig φ).optVal G := hSopt_e
    rw [hopt_eq] at hS
    have hq : ((maxSNP0Problem sig φ).optVal G : Rat) +
          (max3SAT.val (maxSNP0ToMax3SAT sig φ G) y : Rat) ≤
        (max3SAT.optVal (maxSNP0ToMax3SAT sig φ G) : Rat) +
          ((maxSNP0Problem sig φ).val G (max3SATToMaxSNP0Sol sig G y) : Rat) := by
      exact_mod_cast (by
        change (maxSNP0Problem sig φ).optVal G + max3SAT.val (maxSNP0ToMax3SAT sig φ G) y ≤
          max3SAT.optVal (maxSNP0ToMax3SAT sig φ G) + maxSNP0Val sig φ G (max3SATToMaxSNP0Sol sig G y)
        omega : (maxSNP0Problem sig φ).optVal G + max3SAT.val (maxSNP0ToMax3SAT sig φ G) y ≤
          max3SAT.optVal (maxSNP0ToMax3SAT sig φ G) +
            (maxSNP0Problem sig φ).val G (max3SATToMaxSNP0Sol sig G y))
    linarith

end PNP.PY91

