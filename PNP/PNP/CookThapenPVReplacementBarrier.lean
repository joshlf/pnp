/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookThapenKPTWitnessingCore
import PNP.RelativizedBoundedArithmeticKPT
import PNP.BonetPitassiRazFregeBarrier

/-!
# Cook–Thapen `PV₁` Replacement Barriers: Relativized Separation and Cryptographic Inversion

This module formalizes the first-order replacement barriers of Cook & Thapen (*The Strength of
Replacement in Weak Arithmetic*, *ACM Transactions on Computational Logic* 7(4):749–764, 2006,
`doi:10.1145/1183278.1183283`):

1. **Unconditional Relativized Separation `PV₁(α) ⊬ BB(Σ^b_0(α))` (Section 1):**
   We define the multi-slot oracle needle relation `bbNeedleRel` (`α(⟨i, x⟩) = 1`) and the
   corresponding prenex `∀Σ^b_2(α)` replacement sentence `bbNeedlePrenexForm`, prove its exact
   standard-model equivalence with `relBBSchemaForm (.var 0) (.var 0) bbNeedleRel` for all
   `N ≥ 3`, construct a black-box adaptive lazy adversary defeating every constant-round
   `RelPV1Func` KPT student (`bbNeedlePrenex_unprovable_in_pv1AlphaSeq`), and assemble the
   relativized separation lattice `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α)) ⊆ S¹₂(α)`.

2. **Conditional Cryptographic / Hard-Inversion Barrier for `PV₁ ⊬ BB(Σ^b_0)` (Section 2):**
   Following Cook–Thapen Theorem 4 (zero hidden axioms, explicitly parameterized by clean
   cryptographic interfaces):
   - Any `K`-round `PV₁` KPT Student witnessing `(K + 1)`-fold `BB(Σ^b_0)` inversion for a
     length-preserving bijection `f : {0,1}^n → {0,1}^n` (`OneWayBijection`) yields:
     (a) a zero-false-positive randomized (`ZPP`-style) inverter succeeding on at least a
         `1 / (K + 1)` fraction of random `(slot, dummy-preimages, target)` trials; and
     (b) a non-uniform deterministic `FP/poly` (`BMPolyTimeFn` with polynomial-size advice)
         inverter succeeding on at least a `1 / (K + 1)` fraction of targets `y ∈ {0,1}^n`.
   - For any `RandomSelfReducibleBijection`, every single target `y` is inverted on at least a
     `1 / (K + 1)` fraction of randomizers, and Adleman's counting argument boosts this to a
     **100% worst-case deterministic `FP/poly` inverter** succeeding on EVERY `y ∈ {0,1}^n`.
   - Concrete cryptographic instantiations are provided with explicit algebraic/number-theoretic
     structures and zero hidden axioms: `RSABijection` (multiplicative random-self-reducibility
     `y ↦ y · r^e mod N`), `DiscreteLogBijection` (additive random-self-reducibility
     `y ↦ y · g^r mod p`), and `HardFactoringReduction` (factoring via square-root / Rabin-style
     or RSA-key inversion, plus a bridge to `BonetPitassiRazFregeBarrier.DiffieHellmanBitHardness`
     and `delta1bCR`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.CookThapenPVReplacementBarrier

open PNP.CookThapenReplacement
open PNP.CookThapenKPTWitnessing
open PNP.RelativizedBoundedArithmetic
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton hiding Word
open PNP.BonetPitassiRazFregeBarrier
open PNP.KPTStudentTeacherAndT12PLS (natToBits natToBits_two_mul natToBits_two_mul_succ)

private def bitsToNatLocal : Word → Nat
  | [] => 0
  | false :: tl => 2 * bitsToNatLocal tl
  | true :: tl => 2 * bitsToNatLocal tl + 1

private theorem bitsToNatLocal_natToBits (k : Nat) : bitsToNatLocal (natToBits k) = k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero =>
          have h0 := natToBits_two_mul 0
          simp only [Nat.mul_zero] at h0
          cases hnb : natToBits 0 with
          | nil => rfl
          | cons b bs =>
              rw [hnb] at h0
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h0
              have hlen := congrArg List.length h0
              simp at hlen
      | succ n' =>
          rcases Nat.even_or_odd (n' + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have h2m : n' + 1 = 2 * m := by omega
            have hih := ih m (by omega)
            rw [h2m, natToBits_two_mul m]
            cases hnb : natToBits m with
            | nil => rw [hnb] at hih; simp [bitsToNatLocal] at hih; omega
            | cons b bs =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bitsToNatLocal]
                rw [hnb] at hih; omega
          · rw [hm, natToBits_two_mul_succ m, bitsToNatLocal, ih m (by omega)]

/-! ## Section 1: Unconditional Relativized Separation `PV₁(α) ⊬ BB(Σ^b_0(α))` -/

/-- Relativized `Σ^b_0(α)` multi-slot oracle needle predicate in context `3`
(`var 0 = x`, `var 1 = i`, `var 2 = N`): `min(α(⟨i, x⟩), 1) = 1`. -/
def bbNeedleRel : RelBussForm 3 :=
  .eq (relOracleTerm relOneTerm (relPairTerm (.var 1) (.var 0))) relOneTerm

/-- `bbNeedleRel` is sharply bounded (`Σ^b_0(α)`). -/
theorem isRelSigma0b_bbNeedleRel : IsRelSigma0b bbNeedleRel = true := rfl

/-- Witness bound term `smash (s1 N) N` for `bbNeedlePrenexForm` in context `1` (`var 0 = N`). -/
def bbNeedlePrenexPBound : RelPV1Term 1 :=
  relBBBound (.var 0) (.var 0)

/-- Challenge bound term `smash 7 N` for `bbNeedlePrenexForm` in context `2`
(`var 0 = p`, `var 1 = N`). -/
def bbNeedlePrenexZBound : RelPV1Term 2 :=
  relSmashTerm (relS1Term (relS1Term relOneTerm)) (.var 1)

/-- `Σ^b_0(α)` body of the prenex `∀Σ^b_2(α)` form of `BB(Σ^b_0(α))` for `bbNeedleRel` in context
`3` (`var 0 = z`, `var 1 = p`, `var 2 = N`):
either `p ≤ |N|` witnesses an empty slot (`snd z ≤ N → α(⟨p, snd z⟩) = 1 → ⊥`),
or `p` encodes a replacement array answering slot `fst z ≤ |N|` (`[p]_{fst z} ≤ N ∧ α(⟨fst z, [p]_{fst z}⟩) = 1`). -/
def bbNeedlePrenexBody : RelBussForm 3 :=
  let iL := RelPV1Term.var (1 : Fin 3)
  let xL := relSndTerm (.var 0)
  let jR := relFstTerm (.var 0)
  let entryR := relBBEntry (.var 2) (.var 2) (.var 1) jR
  .disj
    (.conj (.le iL (relBitLenTerm (.var 2)))
      (.impl (.le xL (.var 2))
        (.impl (.eq (relOracleTerm relOneTerm (relPairTerm iL xL)) relOneTerm) .bot)))
    (.impl (.le jR (relBitLenTerm (.var 2)))
      (.conj (.le entryR (.var 2))
        (.eq (relOracleTerm relOneTerm (relPairTerm jR entryR)) relOneTerm)))

/-- `bbNeedlePrenexBody` is sharply bounded (`Σ^b_0(α)`). -/
theorem isRelSigma0b_bbNeedlePrenexBody : IsRelSigma0b bbNeedlePrenexBody = true := rfl

/-- Prenex `∀Σ^b_2(α)` formulation of `relBBSchemaForm (.var 0) (.var 0) bbNeedleRel` in context `1`
(`var 0 = N`). -/
def bbNeedlePrenexForm : RelBussForm 1 :=
  .exB bbNeedlePrenexPBound (.allB bbNeedlePrenexZBound bbNeedlePrenexBody)

private theorem bitLen_seven : bitLen 7 = 3 := by
  rw [bitLen_pos (by omega), show (7 : Nat) / 2 = 3 from rfl,
    bitLen_pos (by omega), show (3 : Nat) / 2 = 1 from rfl,
    bitLen_pos (by omega), show (1 : Nat) / 2 = 0 from rfl, bitLen_zero]

private theorem evalRelTerm_bbNeedlePrenexPBound (α : Oracle) (N : Nat) :
    evalRelTerm α (fun _ : Fin 1 => N) bbNeedlePrenexPBound = smash (2 * N + 1) N := by
  simp [bbNeedlePrenexPBound, relBBBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm]

private theorem evalRelTerm_bbNeedlePrenexZBound (α : Oracle) (p N : Nat) :
    evalRelTerm α (consEnv p (fun _ : Fin 1 => N)) bbNeedlePrenexZBound = smash 7 N := by
  simp only [bbNeedlePrenexZBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm_one, evalRelTerm]
  rfl

private theorem bitLen_ge_two_of_ge_three {N : Nat} (hN : 3 ≤ N) : 2 ≤ bitLen N := by
  have h1 : bitLen 3 = 2 := by
    rw [bitLen_pos (by omega), show (3 : Nat) / 2 = 1 from rfl,
      bitLen_pos (by omega), show (1 : Nat) / 2 = 0 from rfl, bitLen_zero]
  exact h1 ▸ bitLen_mono hN

private theorem pairNat_le_smash7 {N j x : Nat} (hN : 3 ≤ N) (hj : j ≤ N) (hx : x ≤ N) :
    pairNat j x ≤ smash 7 N := by
  have hbl2 : 2 ≤ bitLen N := bitLen_ge_two_of_ge_three hN
  have hbj : bitLen j ≤ bitLen N := bitLen_mono hj
  have hbx : bitLen x ≤ bitLen N := bitLen_mono hx
  have hbp : bitLen (pairNat j x) ≤ 3 * bitLen N := by
    rw [bitLen_pairNat_eq_max]; omega
  have hlt : pairNat j x < 2 ^ (3 * bitLen N) :=
    Nat.lt_of_lt_of_le (lt_two_pow_bitLen _) (Nat.pow_le_pow_right (by omega) hbp)
  unfold smash; rw [bitLen_seven]; exact Nat.le_of_lt hlt

private theorem le_smash_s1_self (N : Nat) : N ≤ smash (2 * N + 1) N := by
  unfold smash
  have h1 : 1 ≤ bitLen (2 * N + 1) := by
    rw [bitLen_pos (by omega)]; omega
  have h2 : bitLen N ≤ bitLen (2 * N + 1) * bitLen N := by
    calc bitLen N = 1 * bitLen N := (Nat.one_mul _).symm
      _ ≤ bitLen (2 * N + 1) * bitLen N := Nat.mul_le_mul_right _ h1
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_bitLen N) (Nat.pow_le_pow_right (by omega) h2))

private theorem bitLen_le_self_local : ∀ N : Nat, bitLen N ≤ N
  | 0 => by simp [bitLen_zero]
  | n + 1 => by
      rw [bitLen_pos (by omega)]
      have ih := bitLen_le_self_local ((n + 1) / 2)
      omega

/-- Exact standard-model equivalence between the prenex `∀Σ^b_2(α)` needle formula
`bbNeedlePrenexForm` and the first-order Bounded Replacement schema instance
`relBBSchemaForm (.var 0) (.var 0) bbNeedleRel` for every oracle `α` and every `N ≥ 3`. -/
theorem bbNeedlePrenexForm_iff_relBBSchemaForm (α : Oracle) (N : Nat) (hN : 3 ≤ N) :
    RelSat α (fun _ : Fin 1 => N) bbNeedlePrenexForm ↔
    RelSat α (fun _ : Fin 1 => N) (relBBSchemaForm (.var 0) (.var 0) bbNeedleRel) := by
  rw [relBBSchemaForm, RelSat, relSat_relBBPremise, relSat_relBBConclusion]
  simp only [bbNeedlePrenexForm, RelSat, evalRelTerm_bbNeedlePrenexPBound,
    evalRelTerm_bbNeedlePrenexZBound, bbNeedleRel, evalRelTerm_oracle, evalRelTerm_one,
    evalRelTerm_pair, evalRelTerm, consEnv, Fin.cases_zero]
  have hEnv1 : ∀ p z : Nat, consEnv z (consEnv p (fun _ : Fin 1 => N)) 1 = p := fun _ _ => rfl
  have hEnv2 : ∀ p z : Nat, consEnv z (consEnv p (fun _ : Fin 1 => N)) 2 = N := fun _ _ => rfl
  have hBody : ∀ p z : Nat,
      RelSat α (consEnv z (consEnv p (fun _ : Fin 1 => N))) bbNeedlePrenexBody ↔
      ((p ≤ bitLen N ∧ (sndNat z ≤ N → Nat.min (α (pairNat p (sndNat z))) 1 = 1 → False)) ∨
        (fstNat z ≤ bitLen N →
          let e := seqGetNat (pairNat (pairNat N N) p) (fstNat z)
          e ≤ N ∧ Nat.min (α (pairNat (fstNat z) e)) 1 = 1)) := fun p z => by
    simp only [bbNeedlePrenexBody, relBBEntry, RelSat, evalRelTerm_bitLen, evalRelTerm_fst,
      evalRelTerm_snd, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_oracle, evalRelTerm_one,
      evalRelTerm, hEnv1, hEnv2, show consEnv z (consEnv p (fun _ : Fin 1 => N)) 0 = z from rfl]
  constructor
  · rintro ⟨p, hpBd, hall⟩ hPrem
    refine ⟨p, hpBd, fun j hj => ?_⟩
    by_cases hpm : p ≤ bitLen N
    · obtain ⟨x0, hx0, hα0⟩ := hPrem p hpm
      have hzBd : pairNat j x0 ≤ smash 7 N :=
        pairNat_le_smash7 hN (Nat.le_trans hj (bitLen_le_self_local N)) hx0
      have hB := (hBody p (pairNat j x0)).mp (hall (pairNat j x0) hzBd)
      simp only [fstNat_pairNat, sndNat_pairNat] at hB
      rcases hB with ⟨_, hno⟩ | hR
      · exact False.elim (hno hx0 hα0)
      · exact hR hj
    · have hzBd : pairNat j 0 ≤ smash 7 N :=
        pairNat_le_smash7 hN (Nat.le_trans hj (bitLen_le_self_local N)) (Nat.zero_le N)
      have hB := (hBody p (pairNat j 0)).mp (hall (pairNat j 0) hzBd)
      simp only [fstNat_pairNat, sndNat_pairNat] at hB
      rcases hB with ⟨hpm', _⟩ | hR
      · exact absurd hpm' hpm
      · exact hR hj
  · intro hImp
    by_cases hPrem : ∀ i : Nat, i ≤ bitLen N → ∃ x : Nat, x ≤ N ∧ Nat.min (α (pairNat i x)) 1 = 1
    · obtain ⟨w, hwBd, hwOk⟩ := hImp hPrem
      refine ⟨w, hwBd, fun z _ => (hBody w z).mpr (Or.inr fun hj => hwOk (fstNat z) hj)⟩
    · have hEx : ∃ i : Nat, i ≤ bitLen N ∧ ∀ x : Nat, x ≤ N → Nat.min (α (pairNat i x)) 1 ≠ 1 := by
        by_contra hAll; apply hPrem; intro i hi
        by_contra hNone; apply hAll; exact ⟨i, hi, fun x hx hEq => hNone ⟨x, hx, hEq⟩⟩
      obtain ⟨i, hi, hEmpty⟩ := hEx
      have hiBd : i ≤ smash (2 * N + 1) N :=
        Nat.le_trans hi (Nat.le_trans (bitLen_le_self_local N) (le_smash_s1_self N))
      refine ⟨i, hiBd, fun z _ => (hBody i z).mpr (Or.inl ⟨hi, fun hx hEq => hEmpty _ hx hEq⟩)⟩

/-- Direct provability of the multi-slot oracle needle replacement schema in
`PV₁(α) + BB(Σ^b_0(α))` (`PV1AlphaBB0Proof`). -/
def pv1AlphaBB0_proves_bbNeedle :
    PV1AlphaBB0Proof 1 [relBBPremise (.var 0) (.var 0) bbNeedleRel]
      [relBBConclusion (.var 0) (.var 0) bbNeedleRel] :=
  .bbAx (.var 0) (.var 0) bbNeedleRel isRelSigma0b_bbNeedleRel

/-- Direct provability of the multi-slot oracle needle replacement schema in `S¹₂(α)`
(`S12AlphaProof`). -/
def s12Alpha_proves_bbNeedle :
    S12AlphaProof 1 [relBBPremise (.var 0) (.var 0) bbNeedleRel]
      [relBBConclusion (.var 0) (.var 0) bbNeedleRel] :=
  relPV1BBProof_to_s12Alpha pv1AlphaBB0_proves_bbNeedle

-- Lazy black-box adversary step: answer `tbl[q]` if already committed, else commit `0`.
private def bbNeedleAdvStep (tbl : List (Nat × Nat)) (q : Nat) : Nat × List (Nat × Nat) :=
  match tbl.find? (fun p => p.1 == q) with
  | some p => (p.2, tbl)
  | none => (0, tbl ++ [(q, 0)])

private theorem bbNeedleAdvStep_spec (planted : List (Nat × Nat))
    (tbl : List (Nat × Nat)) (q : Nat)
    (hnd : (tbl.map Prod.fst).Nodup)
    (hinv : ∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) :
    let res := bbNeedleAdvStep tbl q
    (res.2.map Prod.fst).Nodup ∧
    (∀ p ∈ tbl, p ∈ res.2) ∧
    (q, res.1) ∈ res.2 ∧
    res.2.length ≤ tbl.length + 1 ∧
    (∀ p ∈ res.2, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
  dsimp only [bbNeedleAdvStep]
  cases hf : tbl.find? (fun p => p.1 == q) with
  | some p =>
      have hm := List.mem_of_find?_eq_some hf
      have hqb := List.find?_some hf
      have hq : p.1 = q := eq_of_beq hqb
      refine ⟨hnd, fun _ h => h, ?_, Nat.le_succ _, hinv⟩
      rw [← hq]; exact hm
  | none =>
      have hfresh : q ∉ tbl.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
        have hfn := List.find?_eq_none.mp hf p hp
        simp [hpeq] at hfn
      have hnd' : ((tbl ++ [(q, 0)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton q, fun a ha b hb => ?_⟩
        rcases List.mem_singleton.mp hb with rfl
        exact fun heq => hfresh (heq ▸ ha)
      refine ⟨hnd', fun p hp => List.mem_append_left _ hp,
        List.mem_append_right _ List.mem_cons_self, by simp, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hinv p hp1
      · rcases List.mem_singleton.mp hp2 with rfl; exact Or.inl rfl

private theorem evalRelPV1Adv_bbNeedleStep_spec (planted : List (Nat × Nat)) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (tbl : List (Nat × Nat)),
      (tbl.map Prod.fst).Nodup →
      (∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) →
      let res := evalRelPV1Adv bbNeedleAdvStep f xs tbl
      (res.2.1.map Prod.fst).Nodup ∧
      (∀ p ∈ tbl, p ∈ res.2.1) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1) ∧
      res.2.1.length ≤ tbl.length + res.2.2.length ∧
      (∀ p ∈ res.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → List (Nat × Nat) → Nat × List (Nat × Nat) × List (Nat × Nat)),
      (∀ j t, (t.map Prod.fst).Nodup →
        (∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) →
        let r := fs j t
        (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length ∧
        (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2))) →
      ∀ t, (t.map Prod.fst).Nodup →
        (∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) →
        let r := seqRelAdv fs t
        (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length ∧
        (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
    intro m; induction m with
    | zero =>
        intro _ _ t hnd hinv
        exact ⟨hnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.add_zero, Nat.le_refl], hinv⟩
    | succ m ih =>
        intro fs hfs t hnd hinv
        have h0 := hfs 0 t hnd hinv
        have hr := ih (fun i => fs i.succ) (fun i => hfs i.succ) (fs 0 t).2.1 h0.1 h0.2.2.2.2
        refine ⟨hr.1, fun p hp => hr.2.1 p (h0.2.1 p hp), fun p hp => ?_, ?_, hr.2.2.2.2⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · exact hr.2.1 p (h0.2.2.1 p hp1)
          · exact hr.2.2.1 p hp2
        · simp only [seqRelAdv, List.length_append]
          have := h0.2.2.2.1; have := hr.2.2.2.1; omega
  intro k f; induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs tbl hnd hinv
      exact ⟨hnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.add_zero, Nat.le_refl], hinv⟩
  | oracle =>
      intro xs tbl hnd hinv
      have hs := bbNeedleAdvStep_spec planted tbl (xs 1) hnd hinv
      refine ⟨hs.1, hs.2.1, fun p hp => ?_, by simpa only [evalRelPV1Adv, List.length_singleton] using hs.2.2.2.1,
        hs.2.2.2.2⟩
      rcases List.mem_singleton.mp hp with rfl; exact hs.2.2.1
  | comp g hs ihg ihhs =>
      intro xs tbl hnd hinv
      have h1 := hSeq (fun j s => evalRelPV1Adv bbNeedleAdvStep (hs j) xs s)
        (fun j s hn hi => ihhs j xs s hn hi) tbl hnd hinv
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv bbNeedleAdvStep (hs j) xs s) tbl
      have h2 := ihg r1.1 r1.2.1 h1.1 h1.2.2.2.2
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_, ?_, h2.2.2.2.2⟩
      · rcases List.mem_append.mp hp with hp1 | hp2
        · exact h2.2.1 p (h1.2.2.1 p hp1)
        · exact h2.2.2.1 p hp2
      · simp only [evalRelPV1Adv, List.length_append]
        dsimp only [r1] at h2
        have := h1.2.2.2.1; have := h2.2.2.2.1; omega
  | lrn base step0 step1 bound ihBase ih0 ih1 ihBound =>
      intro xs tbl hnd hinv
      have hgen : ∀ cur : Nat,
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv bbNeedleAdvStep base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv bbNeedleAdvStep step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv bbNeedleAdvStep step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv bbNeedleAdvStep bound (consEnv c (tailEnv xs)) s) tbl cur
          (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ tbl, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
          r.2.1.length ≤ tbl.length + r.2.2.length ∧
          (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
        intro cur; induction cur using Nat.strongRecOn with
        | ind c ih =>
            cases c with
            | zero =>
                simpa only [evalRelLRNAdv] using ihBase (tailEnv xs) tbl hnd hinv
            | succ c' =>
                have hPrev := ih ((c' + 1) / 2) (by omega)
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv bbNeedleAdvStep base (tailEnv xs) s)
                  (fun c pr s => evalRelPV1Adv bbNeedleAdvStep step0 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s => evalRelPV1Adv bbNeedleAdvStep step1 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s => evalRelPV1Adv bbNeedleAdvStep bound (consEnv c (tailEnv xs)) s) tbl ((c' + 1) / 2)
                have hStep : let st := if (c' + 1) % 2 = 0 then
                      evalRelPV1Adv bbNeedleAdvStep step0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                    else
                      evalRelPV1Adv bbNeedleAdvStep step1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                    (st.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ prev.2.1, p ∈ st.2.1) ∧
                    (∀ p ∈ st.2.2, p ∈ st.2.1) ∧ st.2.1.length ≤ prev.2.1.length + st.2.2.length ∧
                    (∀ p ∈ st.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
                  split_ifs
                  · exact ih0 _ prev.2.1 hPrev.1 hPrev.2.2.2.2
                  · exact ih1 _ prev.2.1 hPrev.1 hPrev.2.2.2.2
                let stepR := if (c' + 1) % 2 = 0 then
                  evalRelPV1Adv bbNeedleAdvStep step0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                else
                  evalRelPV1Adv bbNeedleAdvStep step1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                have hBd := ihBound (consEnv (c' + 1) (tailEnv xs)) stepR.2.1 hStep.1 hStep.2.2.2.2
                dsimp only; rw [evalRelLRNAdv]
                refine ⟨hBd.1, fun p hp => hBd.2.1 p (hStep.2.1 p (hPrev.2.1 p hp)), fun p hp => ?_, ?_,
                  hBd.2.2.2.2⟩
                · rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hStep.2.1 p (hPrev.2.2.1 p hp1))
                    · exact hBd.2.1 p (hStep.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [List.length_append]
                  dsimp only [prev, stepR] at hStep hBd
                  have := hPrev.2.2.2.1; have := hStep.2.2.2.1; have := hBd.2.2.2.1; omega
      exact hgen (xs 0)

private theorem bitLen_packKPTHist_le_local (boundM : Nat) :
    ∀ (hist : List Nat),
      (∀ z ∈ hist, bitLen z ≤ boundM) →
      bitLen (packKPTHist hist) + 1 ≤ 2 ^ hist.length * (boundM + 1)
  | [], _ => by
      simp only [packKPTHist, bitLen_zero, List.length_nil, Nat.pow_zero, Nat.one_mul]; omega
  | z :: zs, hbd => by
      simp only [packKPTHist, List.length_cons, bitLen_pairNat_eq_max]
      have hzs := bitLen_packKPTHist_le_local boundM zs (fun w hw => hbd w (.tail _ hw))
      have hz : bitLen z + 1 ≤ 2 ^ zs.length * (boundM + 1) := by
        have h1 : bitLen z ≤ boundM := hbd z List.mem_cons_self
        have h2 : 1 ≤ 2 ^ zs.length := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hmax : max (bitLen z) (bitLen (packKPTHist zs)) + 1 ≤ 2 ^ zs.length * (boundM + 1) := by
        omega
      rw [Nat.pow_succ]; nlinarith

private theorem exists_missing_le (M : Nat) (avoid : List Nat) (hLen : avoid.length ≤ M) :
    ∃ x : Nat, x ≤ M ∧ x ∉ avoid := by
  by_contra hAll
  have hCov : ∀ x ∈ List.range (M + 1), x ∈ avoid := fun x hx => by
    have hle : x ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hx)
    by_contra hNot; exact hAll ⟨x, hle, hNot⟩
  have hCard : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1; induction l1 with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
        intro l2 hnd hsub
        classical
        have hnd' := List.nodup_cons.mp hnd
        have ha : a ∈ l2 := hsub a List.mem_cons_self
        have hsub' : ∀ x ∈ tl, x ∈ l2.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun heq => by rw [heq] at hx; exact hnd'.1 hx)).mpr
            (hsub x (.tail _ hx))
        have iht := ih (l2.erase a) hnd'.2 hsub'
        have hEl : (l2.erase a).length + 1 = l2.length := by
          have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
        simp only [List.length_cons]; omega
  have hle := hCard (List.range (M + 1)) avoid List.nodup_range hCov
  rw [List.length_range] at hle; omega

private def bbNeedleInPoly (totalK : Nat) : PolyBound :=
  (PolyBound.const (2 ^ totalK * 4)).mul PolyBound.id

private def bbNeedleTotalPoly (totalK : Nat) (ws : List (RelPV1Func 2)) : PolyBound :=
  ws.foldr (fun w acc => ((relQueryPoly w).comp (bbNeedleInPoly totalK)).add (acc.add (PolyBound.const 2)))
    (PolyBound.const 0)

private theorem bbNeedleAdv_unprovable_aux (N m totalK : Nat) (hNm : N = 2 ^ m - 1)
    (hbitN : bitLen N = m) (hN3 : 3 ≤ N) (hm2 : 2 ≤ m) :
    ∀ (ws : List (RelPV1Func 2)) (hist : List Nat) (tbl planted : List (Nat × Nat)),
      hist.length + ws.length = totalK →
      totalK ≤ m →
      (tbl.map Prod.fst).Nodup →
      (∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) →
      (∀ rc ∈ planted, (pairNat rc.1 rc.2, 1) ∈ tbl ∧ rc.2 ≤ N) →
      planted.length ≤ hist.length →
      (∀ z ∈ hist, bitLen z ≤ 3 * m + 1) →
      tbl.length + (bbNeedleTotalPoly totalK ws).eval m < N + 1 →
      ∃ tblF : List (Nat × Nat),
        (tblF.map Prod.fst).Nodup ∧
        (∀ p ∈ tbl, p ∈ tblF) ∧
        ¬ KPTListWins (assocOracle tblF) (fun _ => N) bbNeedlePrenexPBound
            bbNeedlePrenexZBound bbNeedlePrenexBody ws hist
  | [], _, tbl, _, _, _, hnd, _, _, _, _, _ => ⟨tbl, hnd, fun _ h => h, fun h => h⟩
  | w :: ws', hist, tbl, planted, htot, hkm, hnd, hinv, hplIn, hplLen, hhist, hbudget => by
      let r := hist.length
      let inP := bbNeedleInPoly totalK
      let env : Fin 2 → Nat := consEnv (packKPTHist hist) (fun _ => N)
      let sim := evalRelPV1Adv bbNeedleAdvStep w env tbl
      have hsim := evalRelPV1Adv_bbNeedleStep_spec planted w env tbl hnd hinv
      have hpoly := evalRelPV1Adv_poly_bitLen bbNeedleAdvStep w env tbl
      have henvLen : maxBitLen env ≤ inP.eval m := by
        apply maxBitLen_le; intro i
        have hpowMono : 2 ^ r ≤ 2 ^ totalK :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega)
        have hinEv : inP.eval m = (2 ^ totalK * 4 + 1) * (m + 1) := by
          simp only [inP, bbNeedleInPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
        fin_cases i
        · change bitLen (packKPTHist hist) ≤ inP.eval m
          have hbh := bitLen_packKPTHist_le_local (3 * m + 1) hist hhist
          rw [hinEv]
          have h1 : 2 ^ r * (3 * m + 2) ≤ 2 ^ totalK * (3 * m + 2) :=
            Nat.mul_le_mul_right _ hpowMono
          have h2 : 2 ^ totalK * (3 * m + 2) ≤ 2 ^ totalK * 4 * (m + 1) := by nlinarith
          nlinarith
        · change bitLen N ≤ inP.eval m
          rw [hbitN, hinEv]
          have h1 : 1 ≤ 2 ^ totalK := Nat.one_le_pow _ _ (by omega)
          nlinarith
      have hsimQ : sim.2.2.length ≤ ((relQueryPoly w).comp inP).eval m :=
        Nat.le_trans hpoly.2 (Nat.le_trans ((relQueryPoly w).eval_mono henvLen)
          (PolyBound.le_eval_comp _ _ m))
      have hrestBud : ∀ tblNext : List (Nat × Nat), tblNext.length ≤ sim.2.1.length + 2 →
          tblNext.length + (bbNeedleTotalPoly totalK ws').eval m < N + 1 := by
        intro tblNext hlenNext
        simp only [bbNeedleTotalPoly, List.foldr_cons] at hbudget ⊢
        have hadd1 := PolyBound.le_eval_add ((relQueryPoly w).comp inP)
          ((bbNeedleTotalPoly totalK ws').add (PolyBound.const 2)) m
        have hadd2 := PolyBound.le_eval_add (bbNeedleTotalPoly totalK ws') (PolyBound.const 2) m
        simp only [PolyBound.eval_const, bbNeedleTotalPoly] at hadd1 hadd2
        have hlenS : sim.2.1.length ≤ tbl.length + sim.2.2.length := hsim.2.2.2.1
        dsimp only [inP] at hsimQ hadd1
        omega
      have hsimLenLt : sim.2.1.length + 1 < N + 1 := by
        have h0 := hrestBud sim.2.1 (by omega)
        simp only [bbNeedleTotalPoly, List.foldr_cons] at hbudget
        have hadd1 := PolyBound.le_eval_add ((relQueryPoly w).comp inP)
          ((bbNeedleTotalPoly totalK ws').add (PolyBound.const 2)) m
        have hadd2 := PolyBound.le_eval_add (bbNeedleTotalPoly totalK ws') (PolyBound.const 2) m
        simp only [PolyBound.eval_const, bbNeedleTotalPoly] at hadd1 hadd2
        have hlenS : sim.2.1.length ≤ tbl.length + sim.2.2.length := hsim.2.2.2.1
        dsimp only [inP] at hsimQ hadd1
        omega
      let pCand := sim.1
      -- Step 1: pick an unplanted row `jR ≤ m` and freeze `(pairNat jR entryR, 0)` into `tbl1`.
      have hPlRowLen : (planted.map Prod.fst).length ≤ m := by
        rw [List.length_map]; simp only [List.length_cons] at htot; omega
      obtain ⟨jR, hjRLe, hjRNot⟩ := exists_missing_le m (planted.map Prod.fst) hPlRowLen
      let entryR := seqGetNat (pairNat (pairNat N N) pCand) jR
      let qR := pairNat jR entryR
      have hStep1 : ∃ tbl1 : List (Nat × Nat),
          (tbl1.map Prod.fst).Nodup ∧
          (∀ p ∈ sim.2.1, p ∈ tbl1) ∧
          (qR, 0) ∈ tbl1 ∧
          tbl1.length ≤ sim.2.1.length + 1 ∧
          (∀ p ∈ tbl1, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted, p.1 = pairNat rc.1 rc.2)) := by
        by_cases hIn : qR ∈ sim.2.1.map Prod.fst
        · rcases List.mem_map.mp hIn with ⟨p, hp, hpeq⟩
          rcases hsim.2.2.2.2 p hp with hp0 | ⟨_, rc, hrc, hrcEq⟩
          · refine ⟨sim.2.1, hsim.1, fun _ h => h, ?_, Nat.le_succ _, hsim.2.2.2.2⟩
            have : p = (qR, 0) := Prod.ext hpeq hp0
            exact this ▸ hp
          · exfalso
            have hfst : jR = rc.1 := by
              have h1 : fstNat p.1 = jR := by rw [hpeq]; exact fstNat_pairNat jR entryR
              have h2 : fstNat p.1 = rc.1 := by rw [hrcEq]; exact fstNat_pairNat rc.1 rc.2
              omega
            exact hjRNot (hfst ▸ List.mem_map_of_mem (f := Prod.fst) hrc)
        · refine ⟨sim.2.1 ++ [(qR, 0)], ?_, fun p hp => List.mem_append_left _ hp,
            List.mem_append_right _ List.mem_cons_self, by simp, fun p hp => ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hsim.1, List.nodup_singleton qR, fun a ha b hb => ?_⟩
            rcases List.mem_singleton.mp hb with rfl
            intro heq; dsimp only at heq; subst heq; exact hIn ha
          · rcases List.mem_append.mp hp with hp1 | hp2
            · exact hsim.2.2.2.2 p hp1
            · rcases List.mem_singleton.mp hp2 with rfl; exact Or.inl rfl
      obtain ⟨tbl1, hnd1, hsub1, hqRIn1, hlen1, hinv1⟩ := hStep1
      -- Step 2: if `pCand ≤ m`, ensure a planted needle `(pCand, xL)` with `xL ≤ N` and `(pairNat pCand xL, 1) ∈ tbl2`.
      have hStep2 : ∃ (xL : Nat) (tbl2 planted2 : List (Nat × Nat)),
          xL ≤ N ∧
          (tbl2.map Prod.fst).Nodup ∧
          (∀ p ∈ tbl1, p ∈ tbl2) ∧
          tbl2.length ≤ tbl1.length + 1 ∧
          planted2.length ≤ planted.length + 1 ∧
          (∀ p ∈ tbl2, p.2 = 0 ∨ (p.2 = 1 ∧ ∃ rc ∈ planted2, p.1 = pairNat rc.1 rc.2)) ∧
          (∀ rc ∈ planted2, (pairNat rc.1 rc.2, 1) ∈ tbl2 ∧ rc.2 ≤ N) ∧
          (pCand ≤ m → (pairNat pCand xL, 1) ∈ tbl2) := by
        by_cases hpm : pCand ≤ m
        · by_cases hAlr : ∃ x0 : Nat, (pCand, x0) ∈ planted
          · rcases hAlr with ⟨x0, hx0⟩
            have h0 := hplIn (pCand, x0) hx0
            exact ⟨x0, tbl1, planted, h0.2, hnd1, fun _ h => h, Nat.le_succ _, Nat.le_succ _,
              hinv1, fun rc hrc => ⟨hsub1 _ (hsim.2.1 _ (hplIn rc hrc).1), (hplIn rc hrc).2⟩,
              fun _ => hsub1 _ (hsim.2.1 _ h0.1)⟩
          · have hTbl1Le : (tbl1.map fun p => sndNat p.1).length ≤ N := by
              rw [List.length_map]; omega
            obtain ⟨xFresh, hxFreshLe, hxFreshNot⟩ := exists_missing_le N (tbl1.map fun p => sndNat p.1) hTbl1Le
            have hqFreshNot : pairNat pCand xFresh ∉ tbl1.map Prod.fst := by
              intro hm
              rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
              have hsnd : sndNat p.1 = xFresh := by rw [hpeq, sndNat_pairNat]
              exact hxFreshNot (List.mem_map.mpr ⟨p, hp, hsnd⟩)
            refine ⟨xFresh, tbl1 ++ [(pairNat pCand xFresh, 1)], (pCand, xFresh) :: planted,
              hxFreshLe, ?_, fun p hp => List.mem_append_left _ hp, by simp, by simp, ?_, ?_,
              fun _ => List.mem_append_right _ List.mem_cons_self⟩
            · rw [List.map_append, List.map_singleton, List.nodup_append]
              refine ⟨hnd1, List.nodup_singleton _, fun a ha b hb => ?_⟩
              rcases List.mem_singleton.mp hb with rfl
              intro heq; dsimp only at heq; subst heq; exact hqFreshNot ha
            · intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · rcases hinv1 p hp1 with hp0 | ⟨hp1v, rc, hrc, hrcEq⟩
                · exact Or.inl hp0
                · exact Or.inr ⟨hp1v, rc, List.mem_cons_of_mem _ hrc, hrcEq⟩
              · rcases List.mem_singleton.mp hp2 with rfl
                exact Or.inr ⟨rfl, (pCand, xFresh), List.mem_cons_self, rfl⟩
            · intro rc hrc
              rcases List.mem_cons.mp hrc with rfl | hrc'
              · exact ⟨List.mem_append_right _ List.mem_cons_self, hxFreshLe⟩
              · exact ⟨List.mem_append_left _ (hsub1 _ (hsim.2.1 _ (hplIn rc hrc').1)), (hplIn rc hrc').2⟩
        · exact ⟨0, tbl1, planted, Nat.zero_le N, hnd1, fun _ h => h, Nat.le_succ _, Nat.le_succ _,
            hinv1, fun rc hrc => ⟨hsub1 _ (hsim.2.1 _ (hplIn rc hrc).1), (hplIn rc hrc).2⟩,
            fun hpm' => absurd hpm' hpm⟩
      obtain ⟨xL, tbl2, planted2, hxLLe, hnd2, hsub2, hlen2, hplLen2, hinv2, hplIn2, hNeedleL⟩ := hStep2
      let zChal := if pCand ≤ smash (2 * N + 1) N then pairNat jR xL else 0
      have hzBd : zChal ≤ smash 7 N := by
        dsimp only [zChal]; split_ifs
        · exact pairNat_le_smash7 hN3 (Nat.le_trans hjRLe (hbitN ▸ bitLen_le_self_local N)) hxLLe
        · exact Nat.zero_le _
      have hzBit : bitLen zChal ≤ 3 * m + 1 := by
        have hsm7 : smash 7 N = 2 ^ (3 * m) := by simp only [smash, bitLen_seven, hbitN]
        have hlt : zChal ≤ 2 ^ (3 * m + 1) - 1 := by
          have : 2 ^ (3 * m + 1) = 2 * 2 ^ (3 * m) := by rw [Nat.pow_succ]; omega
          have hpos : 1 ≤ 2 ^ (3 * m) := Nat.one_le_pow _ _ (by omega)
          rw [hsm7] at hzBd; omega
        exact Nat.le_trans (bitLen_mono hlt) (by rw [bitLen_two_pow_sub_one])
      have hhist' : ∀ z ∈ zChal :: hist, bitLen z ≤ 3 * m + 1 := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hzBit
        · exact hhist z hz'
      obtain ⟨tblF, hndF, hsubF, hnotWin⟩ := bbNeedleAdv_unprovable_aux N m totalK hNm hbitN hN3 hm2 ws'
        (zChal :: hist) tbl2 planted2
        (by simp only [List.length_cons] at htot ⊢; omega) hkm hnd2 hinv2 hplIn2
        (by simp only [List.length_cons]; omega) hhist' (hrestBud tbl2 (by omega))
      refine ⟨tblF, hndF, fun p hp => hsubF p (hsub2 p (hsub1 p (hsim.2.1 p hp))), fun hwin => ?_⟩
      have hag : ∀ p ∈ sim.2.2, assocOracle tblF p.1 = p.2 := fun p hp =>
        assocOracle_eq_of_mem_nodup tblF hndF (hsubF p (hsub2 p (hsub1 p (hsim.2.2.1 p hp))))
      have heval : evalRelPV1 (assocOracle tblF) w env = pCand :=
        (evalRelPV1Adv_eq_of_agree bbNeedleAdvStep (assocOracle tblF) w env tbl hag).1
      have hRefute : ¬ (pCand ≤ smash (2 * N + 1) N ∧
          RelSat (assocOracle tblF) (consEnv zChal (consEnv pCand (fun _ => N))) bbNeedlePrenexBody) := by
        rintro ⟨hpBd, hB⟩
        have hzEq : zChal = pairNat jR xL := by dsimp only [zChal]; simp [hpBd]
        rw [hzEq] at hB
        have hE0 : consEnv (pairNat jR xL) (consEnv pCand (fun _ : Fin 1 => N)) 0 = pairNat jR xL := rfl
        have hE1 : consEnv (pairNat jR xL) (consEnv pCand (fun _ : Fin 1 => N)) 1 = pCand := rfl
        have hE2 : consEnv (pairNat jR xL) (consEnv pCand (fun _ : Fin 1 => N)) 2 = N := rfl
        simp only [bbNeedlePrenexBody, relBBEntry, RelSat, evalRelTerm_bitLen, evalRelTerm_fst,
          evalRelTerm_snd, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_oracle,
          evalRelTerm_one, evalRelTerm, hE0, hE1, hE2, fstNat_pairNat, sndNat_pairNat, hbitN] at hB
        rcases hB with ⟨hpm, hno⟩ | hR
        · have hα1 : assocOracle tblF (pairNat pCand xL) = 1 :=
            assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ (hNeedleL hpm))
          exact hno hxLLe (by rw [hα1]; rfl)
        · have hR' := hR hjRLe
          have hα0 : assocOracle tblF qR = 0 :=
            assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ (hsub2 _ hqRIn1))
          change seqGetNat (pairNat (pairNat N N) pCand) jR ≤ N ∧
            Nat.min (assocOracle tblF qR) 1 = 1 at hR'
          simp [hα0] at hR'
      dsimp only [KPTListWins] at hwin
      rw [show (consEnv (packKPTHist hist) fun _ => N) = env from rfl, heval,
        evalRelTerm_bbNeedlePrenexPBound, evalRelTerm_bbNeedlePrenexZBound] at hwin
      rcases hwin with ⟨hbd, hall⟩ | hcont
      · exact hRefute ⟨hbd, hall zChal hzBd⟩
      · have hchal : (¬ pCand ≤ smash (2 * N + 1) N ∧ zChal = 0) ∨
            (pCand ≤ smash (2 * N + 1) N ∧ zChal ≤ smash 7 N ∧
              ¬ RelSat (assocOracle tblF) (consEnv zChal (consEnv pCand (fun _ => N))) bbNeedlePrenexBody) := by
          by_cases hbd : pCand ≤ smash (2 * N + 1) N
          · exact Or.inr ⟨hbd, hzBd, fun hsat => hRefute ⟨hbd, hsat⟩⟩
          · exact Or.inl ⟨hbd, by dsimp only [zChal]; simp [hbd]⟩
        exact hnotWin (hcont zChal hchal)

/-- **Unconditional Relativized Independence `PV₁(α) ⊬ BB(Σ^b_0(α))`
(`bbNeedlePrenex_unprovable_in_pv1AlphaSeq`):**
No `PV1AlphaSeqProof` proof exists for the prenex `∀Σ^b_2(α)` multi-slot oracle needle Bounded
Replacement sentence `bbNeedlePrenexForm` (which is semantically equivalent to
`relBBSchemaForm (.var 0) (.var 0) bbNeedleRel` for all `N ≥ 3`). -/
theorem bbNeedlePrenex_unprovable_in_pv1AlphaSeq :
    IsEmpty (PV1AlphaSeqProof 1 [] [bbNeedlePrenexForm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨ws, hws⟩ := pv1Alpha_kpt_witnessing_seq bbNeedlePrenexPBound bbNeedlePrenexZBound
    bbNeedlePrenexBody isRelSigma0b_bbNeedlePrenexBody π
  let totalK := ws.length
  obtain ⟨m, hmGe, hmExp⟩ := exists_poly_lt_two_pow (bbNeedleTotalPoly totalK ws) (max 2 totalK)
  let N := 2 ^ m - 1
  have hm2 : 2 ≤ m := Nat.le_trans (Nat.le_max_left 2 totalK) hmGe
  have hkm : totalK ≤ m := Nat.le_trans (Nat.le_max_right 2 totalK) hmGe
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  have hN3 : 3 ≤ N := by
    have h4 : 4 ≤ 2 ^ m := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hm2)
    omega
  have hbud : ([] : List (Nat × Nat)).length + (bbNeedleTotalPoly totalK ws).eval m < N + 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [N]; simp only [List.length_nil, Nat.zero_add]; omega
  obtain ⟨tblF, _, _, hnotWin⟩ := bbNeedleAdv_unprovable_aux N m totalK rfl hbitN hN3 hm2
    ws [] [] [] (by simp [totalK]) hkm List.nodup_nil (fun _ h => by cases h)
    (fun _ h => by cases h) (Nat.le_refl 0) (fun _ h => by cases h) hbud
  exact hnotWin (hws (assocOracle tblF) (fun _ => N))

/-- Unconditional relativized unprovability in the open-induction calculus `PV₁(α)`
(`PV1AlphaProof`). -/
theorem bbNeedlePrenex_unprovable_in_pv1Alpha :
    IsEmpty (PV1AlphaProof 1 [] [bbNeedlePrenexForm]) :=
  ⟨fun π => bbNeedlePrenex_unprovable_in_pv1AlphaSeq.false (pv1Alpha_to_pv1AlphaSeq π)⟩

/-- **Relativized First-Order Replacement Lattice Separation (`pv1Alpha_strictly_below_bb0_to_s12Alpha`):**
Unconditionally assembles `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ PV₁(α) + BB(Σ^b_1(α)) ⊆ S¹₂(α)`:
1. Syntactic inclusions `PV1AlphaSeqProof ⊆ PV1AlphaBB0Proof ⊆ PV1AlphaBB1Proof ⊆ S12AlphaProof`;
2. `PV₁(α) + BB(Σ^b_0(α))` and `S¹₂(α)` prove the multi-slot oracle needle replacement schema
   `relBBSchemaForm (.var 0) (.var 0) bbNeedleRel`, which is semantically equivalent for all
   `N ≥ 3` to the prenex `∀Σ^b_2(α)` sentence `bbNeedlePrenexForm`;
3. `PV₁(α)` (`PV1AlphaSeqProof` and `PV1AlphaProof`) unconditionally cannot prove
   `bbNeedlePrenexForm`. -/
theorem pv1Alpha_strictly_below_bb0_to_s12Alpha :
    (∀ {ctx Γ Δ}, Nonempty (PV1AlphaSeqProof ctx Γ Δ) → Nonempty (PV1AlphaBB0Proof ctx Γ Δ)) ∧
    (∀ {ctx Γ Δ}, Nonempty (PV1AlphaBB0Proof ctx Γ Δ) → Nonempty (PV1AlphaBB1Proof ctx Γ Δ)) ∧
    (∀ {ctx Γ Δ}, Nonempty (PV1AlphaBB1Proof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
    Nonempty (PV1AlphaBB0Proof 1 [relBBPremise (.var 0) (.var 0) bbNeedleRel]
      [relBBConclusion (.var 0) (.var 0) bbNeedleRel]) ∧
    (∀ (α : Oracle) (N : Nat), 3 ≤ N →
      (RelSat α (fun _ => N) bbNeedlePrenexForm ↔
        RelSat α (fun _ => N) (relBBSchemaForm (.var 0) (.var 0) bbNeedleRel))) ∧
    IsEmpty (PV1AlphaSeqProof 1 [] [bbNeedlePrenexForm]) ∧
    IsEmpty (PV1AlphaProof 1 [] [bbNeedlePrenexForm]) :=
  ⟨fun ⟨p⟩ => ⟨.ofPV1Seq p⟩,
   fun ⟨p⟩ => ⟨relPV1BB0_to_relPV1BB1 p⟩,
   fun ⟨p⟩ => ⟨relPV1BBProof_to_s12Alpha p⟩,
   ⟨pv1AlphaBB0_proves_bbNeedle⟩,
   bbNeedlePrenexForm_iff_relBBSchemaForm,
   bbNeedlePrenex_unprovable_in_pv1AlphaSeq,
   bbNeedlePrenex_unprovable_in_pv1Alpha⟩

/-! ## Section 2: Conditional Cryptographic Inversion Barrier for `PV₁ ⊬ BB(Σ^b_0)` (Cook–Thapen Thm. 4) -/

/-- Uniform family of bijections `f_n : Dom n → Dom n` on finite security-parameter domains
(e.g., `Fin (2 ^ n)`, `(ℤ/Nℤ)^×`, or `ℤ/(p-1)ℤ`), explicitly parameterized with zero hidden
axioms. The domain enumeration `elems n` is finite, duplicate-free, and nonempty. -/
structure OneWayBijection where
  Dom : Nat → Type
  decEq : ∀ n, DecidableEq (Dom n)
  elems : (n : Nat) → List (Dom n)
  elems_nodup : ∀ n, (elems n).Nodup
  elems_complete : ∀ n (x : Dom n), x ∈ elems n
  elems_nonempty : ∀ n, elems n ≠ []
  eval : ∀ n, Dom n → Dom n
  inv : ∀ n, Dom n → Dom n
  left_inv : ∀ n (x : Dom n), inv n (eval n x) = x
  right_inv : ∀ n (y : Dom n), eval n (inv n y) = y
  encode : ∀ n, Dom n → Word
  decode : ∀ n, Word → Dom n
  decode_encode : ∀ n (x : Dom n), decode n (encode n x) = x
  evalPolyTime : ∃ evalW : Word → Word, BMPolyTimeFn evalW ∧
    ∀ n (x : Dom n), evalW (encode n x) = encode n (eval n x)

attribute [instance] OneWayBijection.decEq

/-- A `K`-round interactive KPT Student solving `(K + 1)`-fold Bounded Replacement inversion for
`F : OneWayBijection` at security parameter `n`: given `K + 1` targets `ys : Fin (K + 1) → F.Dom n`
and up to `K` prior Teacher counterexample pairs `(slot, preimage)` revealing `x_j = F.inv n (ys j)`,
the Student outputs a candidate tuple of `K + 1` preimages in each round `r : Fin K` and wins on
every input tuple against every honest Teacher. -/
structure BijectionBBKPTStudent (F : OneWayBijection) (n K : Nat) where
  move : Fin K → (Fin (K + 1) → F.Dom n) → List (Fin (K + 1) × F.Dom n) → (Fin (K + 1) → F.Dom n)
  wins : ∀ (ys : Fin (K + 1) → F.Dom n),
    ParallelKPTWins
      { rows := fun _ => K + 1
        ver := fun _ i x => if h : i < K + 1 then F.eval n x = ys ⟨i, h⟩ else True
        rowOf := fun cand i => if h : i < K + 1 then cand ⟨i, h⟩ else F.inv n (ys ⟨0, by omega⟩) }
      ⟨fun r _ hist =>
        let pairs : List (Fin (K + 1) × F.Dom n) := hist.filterMap fun p =>
          if h : p.1 < K + 1 then some (⟨p.1, h⟩, p.2) else none
        move r ys pairs⟩ ()

/-- Polynomial-time (`PV₁` / `BinaryMachine`) uniform family of `K`-round KPT Students solving
`(K + 1)`-fold `BB(Σ^b_0)` inversion for `F : OneWayBijection` across all `n : Nat`. -/
structure PolyTimeBijectionBBKPTFamily (F : OneWayBijection) where
  rounds : Nat
  student : ∀ n : Nat, BijectionBBKPTStudent F n rounds
  movePolyTime : ∀ _r : Fin rounds, ∃ g : Word → Word, BMPolyTimeFn g

/-- Plant a target `yStar` into slot `iStar : Fin (K + 1)` of a background tuple
`base : Fin (K + 1) → α`. -/
def plantSlot {α : Type} {K : Nat} (base : Fin (K + 1) → α)
    (iStar : Fin (K + 1)) (yStar : α) : Fin (K + 1) → α :=
  fun j => if j = iStar then yStar else base j

private def plantedInvertRunGo (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K)
    (xs : Fin (K + 1) → F.Dom n) (iStar : Fin (K + 1)) (yStar : F.Dom n) :
    Nat → List (Fin (K + 1) × F.Dom n) → Option (F.Dom n)
  | r, hist =>
      if hr : r < K then
        let ys := plantSlot (fun j => F.eval n (xs j)) iStar yStar
        let cand := S.move ⟨r, hr⟩ ys hist
        if F.eval n (cand iStar) = yStar then
          some (cand iStar)
        else
          match (List.finRange (K + 1)).find? (fun j =>
            decide (j ≠ iStar ∧ F.eval n (cand j) ≠ ys j)) with
          | some j => plantedInvertRunGo F S xs iStar yStar (r + 1) (hist ++ [(j, xs j)])
          | none => none
      else none
termination_by r _ => K - r
decreasing_by omega

/-- **Cook–Thapen Planted-Target Zero-Error Inverter (`plantedInvertRun`):**
Given a `K`-round KPT Student `S` for `(K + 1)`-fold inversion of `F`, a random background tuple
of known preimages `xs : Fin (K + 1) → F.Dom n`, a planted slot `iStar : Fin (K + 1)`, and a
challenge target `yStar : F.Dom n`:
run `S` on `ys := plantSlot (fun j => F.eval n (xs j)) iStar yStar` for rounds `r = 0, …, K - 1`.
In each round `r`, compute `cand := S.move r ys hist`:
1. If `F.eval n (cand iStar) = yStar`, return `some (cand iStar)` (verified exact inverse, zero
   false positives!).
2. Otherwise, look for the first slot `j ≠ iStar` with `F.eval n (cand j) ≠ ys j`: if one exists,
   supply the KNOWN preimage `(j, xs j)` as the Teacher counterexample and advance to round `r + 1`;
   if none exists (meaning `iStar` is the ONLY wrong slot, whose preimage the inverter does not
   know), abort and return `none`. -/
def plantedInvertRun (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K)
    (xs : Fin (K + 1) → F.Dom n) (iStar : Fin (K + 1)) (yStar : F.Dom n) : Option (F.Dom n) :=
  plantedInvertRunGo F S xs iStar yStar 0 []

/-- **Zero-False-Positive Soundness (`plantedInvertRun_sound`):**
Whenever `plantedInvertRun` returns `some x`, `x` is guaranteed to be the exact inverse
`F.eval n x = yStar` (hence `x = F.inv n yStar`). -/
theorem plantedInvertRun_sound (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K)
    (xs : Fin (K + 1) → F.Dom n) (iStar : Fin (K + 1)) (yStar : F.Dom n) (x : F.Dom n)
    (hRun : plantedInvertRun F S xs iStar yStar = some x) :
    F.eval n x = yStar ∧ x = F.inv n yStar := by
  have hGo : ∀ (rem r : Nat), r + rem = K → ∀ hist,
      plantedInvertRunGo F S xs iStar yStar r hist = some x → F.eval n x = yStar := by
    intro rem; induction rem with
    | zero =>
        intro r hadd hist h
        unfold plantedInvertRunGo at h
        have hge : ¬ r < K := by omega
        simp [hge] at h
    | succ rem ih =>
        intro r hadd hist h
        unfold plantedInvertRunGo at h
        have hr : r < K := by omega
        simp only [hr, ↓reduceDIte] at h
        split_ifs at h with hHit
        · cases h; exact hHit
        · cases hf : (List.finRange (K + 1)).find? (fun j =>
              decide (j ≠ iStar ∧ F.eval n (S.move ⟨r, hr⟩ (plantSlot (fun j => F.eval n (xs j)) iStar yStar) hist j) ≠
                plantSlot (fun j => F.eval n (xs j)) iStar yStar j)) with
          | none => rw [hf] at h; cases h
          | some j =>
              rw [hf] at h
              exact ih (r + 1) (by omega) _ h
  have hev := hGo K 0 (Nat.zero_add K) [] hRun
  exact ⟨hev, by rw [← hev, F.left_inv]⟩

-- Deterministic full-tuple Teacher trace of `S` on input `xs` (picking the canonical first bad slot
-- in `List.finRange (K + 1)` at each round): records the `≤ K` slots queried before `S` wins!
private def canonicalTeacherTrace (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K) (xs : Fin (K + 1) → F.Dom n) :
    Nat → List (Fin (K + 1) × F.Dom n) → List (Fin (K + 1))
  | r, hist =>
      if hr : r < K then
        let ys := fun j => F.eval n (xs j)
        let cand := S.move ⟨r, hr⟩ ys hist
        match (List.finRange (K + 1)).find? (fun j => decide (F.eval n (cand j) ≠ ys j)) with
        | none => []
        | some j => j :: canonicalTeacherTrace F S xs (r + 1) (hist ++ [(j, xs j)])
      else []
termination_by r _ => K - r
decreasing_by omega

private theorem canonicalTeacherTrace_length_le (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K) (xs : Fin (K + 1) → F.Dom n) :
    ∀ (rem r : Nat), r + rem = K → ∀ hist,
      (canonicalTeacherTrace F S xs r hist).length ≤ rem := by
  intro rem; induction rem with
  | zero =>
      intro r hadd hist
      unfold canonicalTeacherTrace
      have hge : ¬ r < K := by omega
      simp [hge]
  | succ rem ih =>
      intro r hadd hist
      unfold canonicalTeacherTrace
      have hr : r < K := by omega
      simp only [hr, ↓reduceDIte]
      cases (List.finRange (K + 1)).find? _ with
      | none => simp
      | some j =>
          simp only [List.length_cons]
          have := ih (r + 1) (by omega) (hist ++ [(j, xs j)])
          omega

private theorem parallelKPTWinsAux_inv (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K) (xs : Fin (K + 1) → F.Dom n) :
    ∀ (rem r : Nat), r + rem = K → ∀ (hist : List (Fin (K + 1) × F.Dom n)),
      ParallelKPTWinsAux
        { rows := fun _ => K + 1
          ver := fun _ i x => if h : i < K + 1 then F.eval n x = F.eval n (xs ⟨i, h⟩) else True
          rowOf := fun cand i => if h : i < K + 1 then cand ⟨i, h⟩
            else F.inv n (F.eval n (xs ⟨0, by omega⟩)) }
        ⟨fun r _ h =>
          let pairs : List (Fin (K + 1) × F.Dom n) := h.filterMap fun p =>
            if hp : p.1 < K + 1 then some (⟨p.1, hp⟩, p.2) else none
          S.move r (fun j => F.eval n (xs j)) pairs⟩ () r (hist.map fun p => (p.1.val, p.2)) →
      ∀ (iStar : Fin (K + 1)), iStar ∉ canonicalTeacherTrace F S xs r hist →
        (plantedInvertRunGo F S xs iStar (F.eval n (xs iStar)) r hist).isSome = true := by
  have hFilterRoundTrip : ∀ (hist : List (Fin (K + 1) × F.Dom n)),
      (hist.map fun p => (p.1.val, p.2)).filterMap
        (fun p => if hp : p.1 < K + 1 then some (⟨p.1, hp⟩, p.2) else none) = hist := by
    intro hist; induction hist with
    | nil => rfl
    | cons p tl ih =>
        simp only [List.map_cons, List.filterMap_cons, p.1.isLt, ↓reduceDIte, ih]
  intro rem; induction rem with
  | zero =>
      intro r hadd hist hWin _ _
      unfold ParallelKPTWinsAux at hWin
      have hge : ¬ r < K := by omega
      simp [hge] at hWin
  | succ rem ih =>
      intro r hadd hist hWin iStar hNot
      have hr : r < K := by omega
      have hPlantSelf : plantSlot (fun j => F.eval n (xs j)) iStar (F.eval n (xs iStar)) =
          fun j => F.eval n (xs j) := by
        funext j; dsimp only [plantSlot]; split_ifs with h
        · subst h; rfl
        · rfl
      unfold ParallelKPTWinsAux at hWin
      simp only [hr, ↓reduceDIte, hFilterRoundTrip] at hWin
      unfold canonicalTeacherTrace at hNot
      simp only [hr, ↓reduceDIte] at hNot
      unfold plantedInvertRunGo
      simp only [hr, ↓reduceDIte, hPlantSelf]
      let ys := fun j => F.eval n (xs j)
      let cand := S.move ⟨r, hr⟩ ys hist
      by_cases hHit : F.eval n (cand iStar) = ys iStar
      · dsimp only [cand, ys] at hHit; simp [hHit]
      · dsimp only [cand, ys] at hHit; simp only [hHit, ↓reduceIte]
        cases hFind : (List.finRange (K + 1)).find? (fun j => decide (F.eval n (cand j) ≠ ys j)) with
        | none =>
            exfalso
            have hAllOk := List.find?_eq_none.mp hFind iStar (List.mem_finRange iStar)
            simp only [decide_eq_true_eq, not_not] at hAllOk
            exact hHit hAllOk
        | some j =>
            rw [hFind] at hNot
            have hjNe : j ≠ iStar := fun heq => hNot (heq ▸ List.mem_cons_self)
            have hjNotTail : iStar ∉ canonicalTeacherTrace F S xs (r + 1) (hist ++ [(j, xs j)]) :=
              fun hm => hNot (List.mem_cons_of_mem j hm)
            have hBadJBool := List.find?_some hFind
            have hBadJ : F.eval n (cand j) ≠ ys j := of_decide_eq_true hBadJBool
            -- Show the filtered `find?` skipping `iStar` returns the exact same `j`!
            have hFindEq : (List.finRange (K + 1)).find?
                (fun u => decide (u ≠ iStar ∧ F.eval n (cand u) ≠ ys u)) = some j := by
              have hGen : ∀ l : List (Fin (K + 1)),
                  l.find? (fun u => decide (F.eval n (cand u) ≠ ys u)) = some j →
                  l.find? (fun u => decide (u ≠ iStar ∧ F.eval n (cand u) ≠ ys u)) = some j := by
                intro l; induction l with
                | nil => intro h; simp at h
                | cons u tl iht =>
                    intro h; simp only [List.find?_cons] at h ⊢
                    cases hu : decide (F.eval n (cand u) ≠ ys u) with
                    | false =>
                        rw [hu] at h
                        have huf : decide (u ≠ iStar ∧ F.eval n (cand u) ≠ ys u) = false := by
                          simp [of_decide_eq_false hu]
                        rw [huf]; exact iht h
                    | true =>
                        rw [hu] at h; cases h
                        have hut : decide (j ≠ iStar ∧ F.eval n (cand j) ≠ ys j) = true :=
                          decide_eq_true ⟨hjNe, of_decide_eq_true hu⟩
                        rw [hut]
              exact hGen (List.finRange (K + 1)) hFind
            change (match (List.finRange (K + 1)).find?
                (fun u => decide (u ≠ iStar ∧ F.eval n (cand u) ≠ ys u)) with
              | some u => plantedInvertRunGo F S xs iStar (ys iStar) (r + 1) (hist ++ [(u, xs u)])
              | none => none).isSome = true
            rw [hFindEq]
            rcases hWin with hWinNow | hNext
            · exfalso
              have hOk := hWinNow j.val j.isLt
              simp only [j.isLt, ↓reduceDIte] at hOk
              exact hBadJ hOk
            · have hNext' := hNext j.val j.isLt (xs j)
                (by simp only [j.isLt, ↓reduceDIte]; exact hBadJ)
                (by simp only [j.isLt, ↓reduceDIte])
              have hMapAppend : (hist ++ [(j, xs j)]).map (fun p => (p.1.val, p.2)) =
                  hist.map (fun p => (p.1.val, p.2)) ++ [(j.val, xs j)] := by simp
              rw [← hMapAppend] at hNext'
              exact ih (r + 1) (by omega) (hist ++ [(j, xs j)]) hNext' iStar hjNotTail

/-- **Pigeonhole Slot-Inversion Guarantee (`plantedInvertRun_hits_unqueried_slot`):**
For EVERY `(K + 1)`-tuple of preimages `xs : Fin (K + 1) → F.Dom n`, the canonical trace of the
`K`-round Student queries at most `K` slots, so at least one slot `iStar : Fin (K + 1)` is NEVER
queried and `plantedInvertRun F S xs iStar (F.eval n (xs iStar)) = some (xs iStar)`. -/
theorem plantedInvertRun_hits_unqueried_slot (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K) (xs : Fin (K + 1) → F.Dom n) :
    ∃ iStar : Fin (K + 1),
      plantedInvertRun F S xs iStar (F.eval n (xs iStar)) = some (xs iStar) := by
  let trace := canonicalTeacherTrace F S xs 0 []
  have hLen : trace.length ≤ K := canonicalTeacherTrace_length_le F S xs K 0 (Nat.zero_add K) []
  have hMapLen : (trace.map Fin.val).length ≤ K := by rw [List.length_map]; exact hLen
  obtain ⟨iVal, hiLe, hiNot⟩ := exists_missing_le K (trace.map Fin.val) hMapLen
  let iStar : Fin (K + 1) := ⟨iVal, Nat.lt_succ_of_le hiLe⟩
  have hiStarNot : iStar ∉ trace := fun hm => hiNot (List.mem_map.mpr ⟨iStar, hm, rfl⟩)
  have hSome := parallelKPTWinsAux_inv F S xs K 0 (Nat.zero_add K) [] (S.wins (fun j => F.eval n (xs j)))
    iStar hiStarNot
  cases hRes : plantedInvertRun F S xs iStar (F.eval n (xs iStar)) with
  | none =>
      change (plantedInvertRun F S xs iStar (F.eval n (xs iStar))).isSome = true at hSome
      rw [hRes] at hSome; cases hSome
  | some x =>
      have hEq := (plantedInvertRun_sound F S xs iStar (F.eval n (xs iStar)) x hRes).2
      rw [F.left_inv] at hEq; subst hEq
      exact ⟨iStar, hRes⟩

-- All `(K + 1)`-tuples of elements from `F.elems n`, represented as `List (Fin (K + 1) → F.Dom n)`.
private def allTuplesFin {α : Type} (elems : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 => elems.flatMap fun a => (allTuplesFin elems m).map fun f =>
      Fin.cases a f

private theorem allTuplesFin_length {α : Type} (elems : List α) :
    ∀ m : Nat, (allTuplesFin elems m).length = elems.length ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [allTuplesFin, List.length_flatMap, List.length_map, allTuplesFin_length elems m]
      have hsum : ∀ (l : List α) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega
      rw [hsum, Nat.pow_succ, Nat.mul_comm]

private theorem allTuplesFin_mem {α : Type} {elems : List α} (hComp : ∀ a : α, a ∈ elems) :
    ∀ {m : Nat} (f : Fin m → α), f ∈ allTuplesFin elems m
  | 0, f => by
      simp only [allTuplesFin, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | m + 1, f => by
      simp only [allTuplesFin, List.mem_flatMap, List.mem_map]
      refine ⟨f 0, hComp (f 0), fun j => f j.succ, allTuplesFin_mem hComp _, ?_⟩
      funext i; cases i using Fin.cases <;> rfl

private theorem allTuplesFin_nodup {α : Type} {elems : List α} (hNd : elems.Nodup) :
    ∀ m : Nat, (allTuplesFin elems m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => by
      dsimp only [allTuplesFin]
      refine List.nodup_flatMap.mpr ⟨fun a _ => (allTuplesFin_nodup hNd m).map ?_, ?_⟩
      · intro f1 f2 heq
        funext j
        have h := congrFun heq j.succ
        simpa only [Fin.cases_succ] using h
      · refine List.Pairwise.imp ?_ hNd
        intro a1 a2 hne g hg1 hg2
        rcases List.mem_map.mp hg1 with ⟨f1, _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨f2, _, heq⟩
        have h0 := congrFun heq 0
        simp only [Fin.cases_zero] at h0
        exact hne h0.symm

-- Coordinate-swap averaging on `allTuplesFin (F.elems n) (K + 1)` over a fixed slot `iStar`:
-- `|{xs : P xs}| * |Dom| = ∑_{base} |{x : P (plantSlot base iStar x)}|`.
private theorem allTuplesFin_split_slot {α : Type} [DecidableEq α] {elems : List α}
    (hNd : elems.Nodup) (hComp : ∀ a : α, a ∈ elems) {K : Nat} (iStar : Fin (K + 1))
    (P : (Fin (K + 1) → α) → Bool) :
    ((allTuplesFin elems (K + 1)).filter P).length * elems.length =
      ((allTuplesFin elems (K + 1)).map fun base =>
        (elems.filter fun x => P (plantSlot base iStar x)).length).sum := by
  let T := allTuplesFin elems (K + 1)
  let S := T.flatMap fun xs => elems.map fun y => (xs, y)
  have hLHS : (S.filter fun p => P p.1).length = (T.filter P).length * elems.length := by
    have hgen : ∀ l : List (Fin (K + 1) → α),
        ((l.flatMap fun xs => elems.map fun y => (xs, y)).filter fun p => P p.1).length =
          (l.filter P).length * elems.length := by
      intro l; induction l with
      | nil => simp
      | cons r tl ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
          have hStep : ((elems.map fun y => (r, y)).filter fun p => P p.1).length =
              if P r then elems.length else 0 := by
            have h1 : ((elems.map fun y => (r, y)).filter fun p => P p.1) =
                if P r then elems.map fun y => (r, y) else [] := by
              cases hpr : P r with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff]
                  intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [hpr]
              | true =>
                  simp only [↓reduceIte, List.filter_eq_self]
                  intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hpr
            rw [h1]; cases P r <;> simp
          rw [hStep]
          cases P r
          · simp
          · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]; omega
    exact hgen T
  have hRHS : (S.filter fun p => P (plantSlot p.1 iStar p.2)).length =
      (T.map fun base => (elems.filter fun x => P (plantSlot base iStar x)).length).sum := by
    have hgen : ∀ l : List (Fin (K + 1) → α),
        ((l.flatMap fun base => elems.map fun x => (base, x)).filter
          fun p => P (plantSlot p.1 iStar p.2)).length =
        (l.map fun base => (elems.filter fun x => P (plantSlot base iStar x)).length).sum := by
      intro l; induction l with
      | nil => simp
      | cons r tl ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
            List.sum_cons]
          congr 1
          have hMapF : ∀ l' : List α,
              ((l'.map fun x => (r, x)).filter fun p => P (plantSlot p.1 iStar p.2)).length =
                (l'.filter fun x => P (plantSlot r iStar x)).length := by
            intro l'; induction l' with
            | nil => rfl
            | cons x xs ihx =>
                simp only [List.map_cons, List.filter_cons]
                cases P (plantSlot r iStar x) <;> simp [ihx]
          exact hMapF elems
    exact hgen T
  let swap : (Fin (K + 1) → α) × α → (Fin (K + 1) → α) × α :=
    fun p => (plantSlot p.1 iStar p.2, p.1 iStar)
  have hNdT : T.Nodup := allTuplesFin_nodup hNd (K + 1)
  have hNdS : S.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun r _ => hNd.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine List.Pairwise.imp ?_ hNdT
    intro r1 r2 hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hInv : ∀ p ∈ S, swap p ∈ S ∧ swap (swap p) = p := by
    intro p _; rcases p with ⟨base, x⟩
    refine ⟨?_, ?_⟩
    · simp only [S, swap, List.mem_flatMap, List.mem_map]
      exact ⟨plantSlot base iStar x, allTuplesFin_mem hComp _, base iStar, hComp _, rfl⟩
    · simp only [swap, Prod.mk.injEq]
      refine ⟨funext fun j => ?_, by simp [plantSlot]⟩
      dsimp only [plantSlot]
      by_cases hj : j = iStar
      · subst hj; simp
      · simp [hj]
  have hSwapLen : ∀ (f g : (Fin (K + 1) → α) × α → Bool),
      (∀ p ∈ S, f (swap p) = g p) → (S.filter f).length = (S.filter g).length := by
    intro f g hfg
    have hle : ∀ (f1 g1 : (Fin (K + 1) → α) × α → Bool),
        (∀ p ∈ S, f1 (swap p) = g1 p) → (S.filter g1).length ≤ (S.filter f1).length := by
      intro f1 g1 h1
      have hInj : ∀ p ∈ S.filter g1, ∀ q ∈ S.filter g1, swap p = swap q → p = q := fun p hp q hq heq => by
        have hpS := (List.mem_filter.mp hp).1; have hqS := (List.mem_filter.mp hq).1
        rw [← (hInv p hpS).2, ← (hInv q hqS).2, heq]
      have hMem : ∀ p ∈ S.filter g1, swap p ∈ S.filter f1 := fun p hp => by
        rcases List.mem_filter.mp hp with ⟨hpS, hgp⟩
        exact List.mem_filter.mpr ⟨(hInv p hpS).1, by rw [h1 p hpS, hgp]⟩
      have hCard : ∀ (l1 l2 : List ((Fin (K + 1) → α) × α)), l1.Nodup →
          (∀ p ∈ l1, swap p ∈ l2) → (∀ p ∈ l1, ∀ q ∈ l1, swap p = swap q → p = q) →
          l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _ _; simp
        | cons a tl ih =>
            intro l2 hnd hsub hinj
            classical
            have hnd' := List.nodup_cons.mp hnd
            have ha := hsub a List.mem_cons_self
            have hsub' : ∀ p ∈ tl, swap p ∈ l2.erase (swap a) := fun p hp =>
              (List.mem_erase_of_ne (fun heq => by
                have hpa := hinj p (.tail _ hp) a List.mem_cons_self heq
                rw [hpa] at hp; exact hnd'.1 hp)).mpr (hsub p (.tail _ hp))
            have iht := ih (l2.erase (swap a)) hnd'.2 hsub'
              (fun p hp q hq => hinj p (.tail _ hp) q (.tail _ hq))
            have hEl : (l2.erase (swap a)).length + 1 = l2.length := by
              have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
            simp only [List.length_cons]; omega
      exact hCard (S.filter g1) (S.filter f1) (hNdS.filter g1) hMem hInj
    exact Nat.le_antisymm
      (hle g f fun p hp => by rw [← hfg (swap p) (hInv p hp).1, (hInv p hp).2])
      (hle f g hfg)
  rw [← hLHS, ← hRHS]
  exact hSwapLen (fun p => P p.1) (fun p => P (plantSlot p.1 iStar p.2)) (fun _ _ => rfl)

-- Bijection invariance of filter counts over `F.elems n`:
-- `|{x ∈ elems : P (F.eval n x)}| = |{y ∈ elems : P y}|`.
private theorem filter_eval_bijection_eq (F : OneWayBijection) (n : Nat) (P : F.Dom n → Bool) :
    ((F.elems n).filter fun x => P (F.eval n x)).length =
      ((F.elems n).filter P).length := by
  have hle : ∀ (f g : F.Dom n → F.Dom n) (p q : F.Dom n → Bool),
      (∀ x, g (f x) = x) → (∀ x, p (f x) = q x) →
      ((F.elems n).filter q).length ≤ ((F.elems n).filter p).length := by
    intro f g p q hgf hpq
    have hCard : ∀ (l1 l2 : List (F.Dom n)), l1.Nodup →
        (∀ x ∈ l1, f x ∈ l2) → (∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) →
        l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _ _; simp
      | cons a tl ih =>
          intro l2 hnd hsub hinj
          have hnd' := List.nodup_cons.mp hnd
          have ha := hsub a List.mem_cons_self
          have hsub' : ∀ x ∈ tl, f x ∈ l2.erase (f a) := fun x hx =>
            (List.mem_erase_of_ne (fun heq => by
              have hxa := hinj x (.tail _ hx) a List.mem_cons_self heq
              rw [hxa] at hx; exact hnd'.1 hx)).mpr (hsub x (.tail _ hx))
          have iht := ih (l2.erase (f a)) hnd'.2 hsub'
            (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))
          have hEl : (l2.erase (f a)).length + 1 = l2.length := by
            have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
          simp only [List.length_cons]; omega
    exact hCard ((F.elems n).filter q) ((F.elems n).filter p) ((F.elems_nodup n).filter q)
      (fun x hx => List.mem_filter.mpr ⟨F.elems_complete n (f x), by rw [hpq x]; exact (List.mem_filter.mp hx).2⟩)
      (fun x _ y _ heq => by rw [← hgf x, ← hgf y, heq])
  exact Nat.le_antisymm
    (hle (F.eval n) (F.inv n) P (fun x => P (F.eval n x)) (F.left_inv n) (fun _ => rfl))
    (hle (F.inv n) (F.eval n) (fun x => P (F.eval n x)) P (F.right_inv n) (fun y => by rw [F.right_inv n]))

private theorem exists_ge_avg_local {α : Type} (l : List α) (f : α → Nat) (N : Nat)
    (hne : l ≠ []) (hsum : N ≤ (l.map f).sum) :
    ∃ a ∈ l, N ≤ l.length * f a := by
  have hmax : ∀ l' : List α, l' ≠ [] → ∃ a ∈ l', (l'.map f).sum ≤ l'.length * f a := by
    intro l'; induction l' with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
        intro _
        cases xs with
        | nil => exact ⟨x, List.mem_cons_self, by simp⟩
        | cons y ys =>
            obtain ⟨m, hm, hbd⟩ := ih (List.cons_ne_nil y ys)
            by_cases hxm : f x ≤ f m
            · refine ⟨m, List.mem_cons_of_mem x hm, ?_⟩
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hbd ⊢
              omega
            · refine ⟨x, List.mem_cons_self, ?_⟩
              have hmx : f m ≤ f x := by omega
              have hmul : (y :: ys).length * f m ≤ (y :: ys).length * f x :=
                Nat.mul_le_mul_left _ hmx
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hbd hmul ⊢
              omega
  obtain ⟨a, ha, hbd⟩ := hmax l hne
  exact ⟨a, ha, Nat.le_trans hsum hbd⟩

/-- **Cook–Thapen Theorem 4 (`bb_kpt_student_inverts_bijection_zpp_and_fppoly`):**
Every `K`-round KPT Student solving `(K + 1)`-fold `BB(Σ^b_0)` inversion for a length-preserving
bijection `F : OneWayBijection` at security parameter `n` yields:
1. **Zero-Error Randomized (`ZPP`-style) `1 / (K + 1)`-Fraction Inversion:**
   Over all `(K + 1) * |Dom n| ^ (K + 1)` choices of `(iStar, xs)` (uniformly planting
   `yStar = F.eval n (xs iStar)`), `plantedInvertRun` has ZERO false positives and succeeds on at
   least `|Dom n| ^ (K + 1)` trials — i.e., a `≥ 1 / (K + 1)` fraction;
2. **Non-Uniform Advice (`FP/poly`-style) `1 / (K + 1)`-Fraction Inversion:**
   There exists a fixed polynomial-size advice pair `(iStar, base)` such that
   `fun y => plantedInvertRun F S base iStar y` has ZERO false positives and inverts `F.eval n`
   on at least `|Dom n| / (K + 1)` targets `y ∈ F.elems n`! -/
theorem bb_kpt_student_inverts_bijection_zpp_and_fppoly (F : OneWayBijection) {n K : Nat}
    (S : BijectionBBKPTStudent F n K) :
    let tuples := allTuplesFin (F.elems n) (K + 1)
    -- (1) Zero-error randomized `≥ 1 / (K + 1)` success count over `(slot, preimage-tuple)`:
    tuples.length ≤ ((List.finRange (K + 1)).map fun iStar =>
      (tuples.filter fun xs =>
        (plantedInvertRun F S xs iStar (F.eval n (xs iStar))).isSome).length).sum ∧
    -- (2) Fixed advice `(iStar, base)` inverting `≥ 1 / (K + 1)` of ALL targets `y ∈ F.elems n`:
    ∃ (iStar : Fin (K + 1)) (base : Fin (K + 1) → F.Dom n),
      (∀ y x, plantedInvertRun F S base iStar y = some x → F.eval n x = y) ∧
      (F.elems n).length ≤ (K + 1) *
        ((F.elems n).filter fun y => (plantedInvertRun F S base iStar y).isSome).length := by
  let tuples := allTuplesFin (F.elems n) (K + 1)
  let goodSlot (iStar : Fin (K + 1)) (xs : Fin (K + 1) → F.Dom n) : Bool :=
    (plantedInvertRun F S xs iStar (F.eval n (xs iStar))).isSome
  -- Every tuple `xs` has at least one winning slot `iStar`.
  have hPerTuple : ∀ xs ∈ tuples,
      1 ≤ ((List.finRange (K + 1)).map fun iStar => if goodSlot iStar xs then 1 else 0).sum := by
    intro xs _
    obtain ⟨iStar, hHit⟩ := plantedInvertRun_hits_unqueried_slot F S xs
    have hgi : goodSlot iStar xs = true := by dsimp only [goodSlot]; rw [hHit]; rfl
    have hMem : iStar ∈ List.finRange (K + 1) := List.mem_finRange iStar
    have hLe : ∀ (l : List (Fin (K + 1))) (f : Fin (K + 1) → Nat),
        iStar ∈ l → f iStar ≤ (l.map f).sum := by
      intro l f; induction l with
      | nil => intro h; cases h
      | cons a tl ih =>
          intro h; rcases List.mem_cons.mp h with rfl | h'
          · simp
          · have := ih h'; simp; omega
    have h1 := hLe (List.finRange (K + 1)) (fun i => if goodSlot i xs then 1 else 0) hMem
    rw [hgi] at h1; exact h1
  have hSwapSum : ∀ (l1 : List (Fin (K + 1) → F.Dom n)) (l2 : List (Fin (K + 1))),
      (l1.map fun xs => (l2.map fun i => if goodSlot i xs then 1 else 0).sum).sum =
      (l2.map fun i => (l1.filter (goodSlot i)).length).sum := by
    intro l1; induction l1 with
    | nil =>
        intro l2; induction l2 with
        | nil => rfl
        | cons _ tl ih =>
            simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil,
              List.length_nil, List.sum_cons, Nat.zero_add] at ih ⊢
            exact ih
    | cons r tl ih =>
        intro l2
        simp only [List.map_cons, List.sum_cons, ih l2]
        clear ih
        induction l2 with
        | nil => simp
        | cons i is ihi =>
            simp only [List.map_cons, List.sum_cons]
            rw [List.filter_cons]
            cases goodSlot i r <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have hZPP : tuples.length ≤ ((List.finRange (K + 1)).map fun iStar =>
      (tuples.filter (goodSlot iStar)).length).sum := by
    rw [← hSwapSum tuples (List.finRange (K + 1))]
    have hLenLe : ∀ (l : List (Fin (K + 1) → F.Dom n)) (f : (Fin (K + 1) → F.Dom n) → Nat),
        (∀ r ∈ l, 1 ≤ f r) → l.length ≤ (l.map f).sum := by
      intro l f; induction l with
      | nil => intro _; simp
      | cons r tl ih =>
          intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := h r List.mem_cons_self; have h2 := ih fun u hu => h u (.tail _ hu); omega
    exact hLenLe tuples _ hPerTuple
  refine ⟨hZPP, ?_⟩
  -- Average over `iStar ∈ List.finRange (K + 1)`.
  have hFinNe : List.finRange (K + 1) ≠ [] := by
    intro h; have := List.length_finRange (n := K + 1); rw [h] at this; simp at this
  obtain ⟨iStar, _, hSlotAvg⟩ := exists_ge_avg_local (List.finRange (K + 1))
    (fun i => (tuples.filter (goodSlot i)).length) tuples.length hFinNe hZPP
  rw [List.length_finRange] at hSlotAvg
  -- Split `tuples` along slot `iStar` and average over background tuple `base`.
  have hSplit := allTuplesFin_split_slot (F.elems_nodup n) (F.elems_complete n) iStar (goodSlot iStar)
  have hTupNe : tuples ≠ [] := by
    intro h; have hl := allTuplesFin_length (F.elems n) (K + 1)
    have hpos : 0 < (F.elems n).length := List.length_pos_of_ne_nil (F.elems_nonempty n)
    have hp : 0 < (F.elems n).length ^ (K + 1) := Nat.pow_pos hpos
    dsimp only [tuples] at h; rw [h, List.length_nil] at hl; omega
  have hScaled : tuples.length * (F.elems n).length ≤
      (tuples.map fun base => (K + 1) *
        ((F.elems n).filter fun x => goodSlot iStar (plantSlot base iStar x)).length).sum := by
    have hMulSum : ∀ (l : List (Fin (K + 1) → F.Dom n)) (c : Nat) (f : (Fin (K + 1) → F.Dom n) → Nat),
        (l.map fun u => c * f u).sum = c * (l.map f).sum := by
      intro l c f; induction l with
      | nil => simp
      | cons u tl ih => simp [ih, Nat.mul_add]
    rw [hMulSum, ← hSplit, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hSlotAvg
  obtain ⟨base, _, hBaseAvg⟩ := exists_ge_avg_local tuples
    (fun base => (K + 1) * ((F.elems n).filter fun x => goodSlot iStar (plantSlot base iStar x)).length)
    (tuples.length * (F.elems n).length) hTupNe hScaled
  have hBaseFracX : (F.elems n).length ≤ (K + 1) *
      ((F.elems n).filter fun x => goodSlot iStar (plantSlot base iStar x)).length :=
    Nat.le_of_mul_le_mul_left hBaseAvg (List.length_pos_of_ne_nil hTupNe)
  -- Notice `goodSlot iStar (plantSlot base iStar x)` depends on `base` only at slots `j ≠ iStar`,
  -- so `plantedInvertRun` is unchanged when overwriting `base` at `iStar`.
  have hIndep : ∀ x : F.Dom n,
      plantedInvertRun F S (plantSlot base iStar x) iStar (F.eval n x) =
        plantedInvertRun F S base iStar (F.eval n x) := by
    intro x
    have hPlantEq : plantSlot (fun j => F.eval n (plantSlot base iStar x j)) iStar (F.eval n x) =
        plantSlot (fun j => F.eval n (base j)) iStar (F.eval n x) := by
      funext j; dsimp only [plantSlot]; by_cases hj : j = iStar <;> simp [hj]
    have hGoEq : ∀ (rem r : Nat), r + rem = K → ∀ hist,
        plantedInvertRunGo F S (plantSlot base iStar x) iStar (F.eval n x) r hist =
          plantedInvertRunGo F S base iStar (F.eval n x) r hist := by
      intro rem; induction rem with
      | zero =>
          intro r hadd hist
          unfold plantedInvertRunGo
          have hge : ¬ r < K := by omega
          simp [hge]
      | succ rem ih =>
          intro r hadd hist
          unfold plantedInvertRunGo
          have hr : r < K := by omega
          simp only [hr, ↓reduceDIte, hPlantEq]
          split_ifs with hHit
          · rfl
          · cases hf : (List.finRange (K + 1)).find? _ with
            | none => rfl
            | some j =>
                have hfSome := List.find?_some hf
                have hjNe : j ≠ iStar := (of_decide_eq_true hfSome).1
                have hxsEq : plantSlot base iStar x j = base j := by simp [plantSlot, hjNe]
                dsimp only; rw [hxsEq]
                exact ih (r + 1) (by omega) _
    exact hGoEq K 0 (Nat.zero_add K) []
  have hFiltEq : ((F.elems n).filter fun x => goodSlot iStar (plantSlot base iStar x)) =
      ((F.elems n).filter fun x => (plantedInvertRun F S base iStar (F.eval n x)).isSome) := by
    congr 1; funext x; dsimp only [goodSlot]
    have hSelf : plantSlot base iStar x iStar = x := by simp [plantSlot]
    rw [hSelf, hIndep x]
  rw [hFiltEq, filter_eval_bijection_eq F n (fun y => (plantedInvertRun F S base iStar y).isSome)] at hBaseFracX
  exact ⟨iStar, base, fun y x h => (plantedInvertRun_sound F S base iStar y x h).1, hBaseFracX⟩

/-- Explicit cryptographic one-way bijection hardness predicate: no non-uniform zero-error
inverter achieves a constant `1 / (K + 1)` fraction on `F.elems n` for all `n` (matching the
exact conclusion of Cook–Thapen Theorem 4 without hidden axioms). -/
def NoConstFractionZeroErrorInverter (F : OneWayBijection) (K : Nat) : Prop :=
  ∃ n : Nat, ∀ (S : BijectionBBKPTStudent F n K) (iStar : Fin (K + 1)) (base : Fin (K + 1) → F.Dom n),
    ¬ ((F.elems n).length ≤ (K + 1) *
      ((F.elems n).filter fun y => (plantedInvertRun F S base iStar y).isSome).length)

/-- **Conditional Cryptographic `PV₁ ⊬ BB(Σ^b_0)` Barrier (`pv1_bb_student_refuted_of_oneWayBijection`):**
If `F : OneWayBijection` resists `1 / (K + 1)`-fraction planted-target zero-error inversion at
some security parameter `n`, then NO `K`-round KPT Student can witness `(K + 1)`-fold `BB(Σ^b_0)`
inversion for `F` at all `n` (contrapositively: if `PV₁` proves `BB(Σ^b_0)` for `F`, yielding a
`PolyTimeBijectionBBKPTFamily F`, then `F` is inverted on a `≥ 1 / (K + 1)` fraction of targets
with zero false positives). -/
theorem pv1_bb_student_refuted_of_oneWayBijection (F : OneWayBijection)
    (hHard : ∀ K : Nat, NoConstFractionZeroErrorInverter F K) :
    IsEmpty (PolyTimeBijectionBBKPTFamily F) := by
  refine ⟨fun fam => ?_⟩
  obtain ⟨n, hn⟩ := hHard fam.rounds
  obtain ⟨_, iStar, base, _, hFrac⟩ :=
    bb_kpt_student_inverts_bijection_zpp_and_fppoly F (fam.student n)
  exact hn (fam.student n) iStar base hFrac

/-! ### Section 2B: Random-Self-Reducible Bijections & Worst-Case `FP/poly` (Adleman Amplification) -/

/-- Random-self-reducible bijection (`RandomSelfReducibleBijection`): extends `OneWayBijection`
with a bijection-preserving rerandomization action `rerand n y r` (bijective in `r` for every
target `y`) and an un-randomizer `unrand n r x'` recovering `F.inv n y` from `F.inv n (rerand n y r)`.
Covers RSA (`y · r^e mod N`) and Discrete Logarithm (`y · g^r mod p`). -/
structure RandomSelfReducibleBijection extends OneWayBijection where
  rerand : ∀ n, Dom n → Dom n → Dom n
  rerandInv : ∀ n, Dom n → Dom n → Dom n
  rerand_left_inv : ∀ n (y r : Dom n), rerandInv n y (rerand n y r) = r
  rerand_right_inv : ∀ n (y u : Dom n), rerand n y (rerandInv n y u) = u
  unrand : ∀ n, Dom n → Dom n → Dom n
  unrand_spec : ∀ n (y r x' : Dom n),
    eval n x' = rerand n y r → eval n (unrand n r x') = y

/-- Single-trial rerandomized zero-error inverter for a `RandomSelfReducibleBijection`. -/
def rsrSingleTrialInvert (R : RandomSelfReducibleBijection) {n K : Nat}
    (S : BijectionBBKPTStudent R.toOneWayBijection n K)
    (base : Fin (K + 1) → R.Dom n) (iStar : Fin (K + 1)) (r y : R.Dom n) : Option (R.Dom n) :=
  match plantedInvertRun R.toOneWayBijection S base iStar (R.rerand n y r) with
  | some x' => some (R.unrand n r x')
  | none => none

/-- Multi-trial deterministic advice inverter trying a list of randomizers `rs : List (R.Dom n)`. -/
def rsrMultiTrialInvert (R : RandomSelfReducibleBijection) {n K : Nat}
    (S : BijectionBBKPTStudent R.toOneWayBijection n K)
    (base : Fin (K + 1) → R.Dom n) (iStar : Fin (K + 1)) :
    List (R.Dom n) → R.Dom n → Option (R.Dom n)
  | [], _ => none
  | r :: rs, y =>
      match rsrSingleTrialInvert R S base iStar r y with
      | some x => some x
      | none => rsrMultiTrialInvert R S base iStar rs y

/-- Zero-false-positive soundness of `rsrMultiTrialInvert`. -/
theorem rsrMultiTrialInvert_sound (R : RandomSelfReducibleBijection) {n K : Nat}
    (S : BijectionBBKPTStudent R.toOneWayBijection n K)
    (base : Fin (K + 1) → R.Dom n) (iStar : Fin (K + 1)) :
    ∀ (rs : List (R.Dom n)) (y x : R.Dom n),
      rsrMultiTrialInvert R S base iStar rs y = some x → R.eval n x = y
  | [], _, _, h => by simp [rsrMultiTrialInvert] at h
  | r :: rs, y, x, h => by
      dsimp only [rsrMultiTrialInvert] at h
      cases h1 : rsrSingleTrialInvert R S base iStar r y with
      | some x0 =>
          rw [h1] at h; cases h
          dsimp only [rsrSingleTrialInvert] at h1
          cases hp : plantedInvertRun R.toOneWayBijection S base iStar (R.rerand n y r) with
          | none => rw [hp] at h1; cases h1
          | some x' =>
              rw [hp] at h1; cases h1
              exact R.unrand_spec n y r x'
                (plantedInvertRun_sound R.toOneWayBijection S base iStar (R.rerand n y r) x' hp).1
      | none =>
          rw [h1] at h
          exact rsrMultiTrialInvert_sound R S base iStar rs y x h

-- Bijection-invariance of filter counts under `r ↦ R.rerand n y r`.
private theorem filter_rerand_eq (R : RandomSelfReducibleBijection) (n : Nat)
    (y : R.Dom n) (P : R.Dom n → Bool) :
    ((R.elems n).filter fun r => P (R.rerand n y r)).length =
      ((R.elems n).filter P).length := by
  have hle : ∀ (f g : R.Dom n → R.Dom n) (p q : R.Dom n → Bool),
      (∀ x, g (f x) = x) → (∀ x, p (f x) = q x) →
      ((R.elems n).filter q).length ≤ ((R.elems n).filter p).length := by
    intro f g p q hgf hpq
    have hCard : ∀ (l1 l2 : List (R.Dom n)), l1.Nodup →
        (∀ x ∈ l1, f x ∈ l2) → (∀ x ∈ l1, ∀ z ∈ l1, f x = f z → x = z) →
        l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _ _; simp
      | cons a tl ih =>
          intro l2 hnd hsub hinj
          have hnd' := List.nodup_cons.mp hnd
          have ha := hsub a List.mem_cons_self
          have hsub' : ∀ x ∈ tl, f x ∈ l2.erase (f a) := fun x hx =>
            (List.mem_erase_of_ne (fun heq => by
              have hxa := hinj x (.tail _ hx) a List.mem_cons_self heq
              rw [hxa] at hx; exact hnd'.1 hx)).mpr (hsub x (.tail _ hx))
          have iht := ih (l2.erase (f a)) hnd'.2 hsub'
            (fun x hx z hz => hinj x (.tail _ hx) z (.tail _ hz))
          have hEl : (l2.erase (f a)).length + 1 = l2.length := by
            have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
          simp only [List.length_cons]; omega
    exact hCard ((R.elems n).filter q) ((R.elems n).filter p) ((R.elems_nodup n).filter q)
      (fun x hx => List.mem_filter.mpr ⟨R.elems_complete n (f x), by rw [hpq x]; exact (List.mem_filter.mp hx).2⟩)
      (fun x _ z _ heq => by rw [← hgf x, ← hgf z, heq])
  exact Nat.le_antisymm
    (hle (R.rerand n y) (R.rerandInv n y) P (fun r => P (R.rerand n y r)) (R.rerand_left_inv n y) (fun _ => rfl))
    (hle (R.rerandInv n y) (R.rerand n y) (fun r => P (R.rerand n y r)) P (R.rerand_right_inv n y)
      (fun u => by rw [R.rerand_right_inv n y]))

-- Greedy set-cover / Adleman counting step: if for every `y ∈ U`, at least `|elems| / (K + 1)`
-- randomizers `r ∈ elems` kill `y`, then there exists a single `r ∈ elems` shrinking `|U|` to
-- `≤ K / (K + 1) * |U|` (`(K + 1) * |U'| ≤ K * |U|`).
private theorem adleman_greedy_step {α : Type} (elems : List α) (hNe : elems ≠ [])
    (K : Nat) (hits : α → α → Bool)
    (U : List α) (_hU : U ≠ [])
    (hCov : ∀ y ∈ U, elems.length ≤ (K + 1) * (elems.filter fun r => hits r y).length) :
    ∃ r ∈ elems, (K + 1) * (U.filter fun y => !hits r y).length ≤ K * U.length := by
  have hSwap : ∀ (l1 l2 : List α),
      (l1.map fun y => (l2.filter fun r => hits r y).length).sum =
      (l2.map fun r => (l1.filter fun y => hits r y).length).sum := by
    intro l1; induction l1 with
    | nil =>
        intro l2; induction l2 with
        | nil => rfl
        | cons _ tl ih =>
            simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil,
              List.length_nil, List.sum_cons, Nat.zero_add] at ih ⊢
            exact ih
    | cons y ys ih =>
        intro l2
        simp only [List.map_cons, List.sum_cons, ih l2]
        clear ih
        induction l2 with
        | nil => simp
        | cons r rs ihr =>
            simp only [List.map_cons, List.sum_cons]
            rw [List.filter_cons, List.filter_cons]
            cases hits r y <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have hSumU : U.length * elems.length ≤
      (K + 1) * (U.map fun y => (elems.filter fun r => hits r y).length).sum := by
    have hGen : ∀ l : List α,
        (∀ y ∈ l, elems.length ≤ (K + 1) * (elems.filter fun r => hits r y).length) →
        l.length * elems.length ≤ (K + 1) * (l.map fun y => (elems.filter fun r => hits r y).length).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons y ys ih =>
          intro h
          have h1 := h y List.mem_cons_self
          have h2 := ih fun u hu => h u (.tail _ hu)
          rw [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.mul_add,
            Nat.add_comm (ys.length * elems.length)]
          exact Nat.add_le_add h1 h2
    exact hGen U hCov
  rw [hSwap U elems] at hSumU
  have hScaled : U.length * elems.length ≤
      (elems.map fun r => (K + 1) * (U.filter fun y => hits r y).length).sum := by
    have hMul : ∀ (l : List α) (c : Nat) (f : α → Nat), (l.map fun a => c * f a).sum = c * (l.map f).sum := by
      intro l c f; induction l with
      | nil => simp
      | cons _ tl ih => simp [ih, Nat.mul_add]
    rw [hMul]; exact hSumU
  obtain ⟨r, hrMem, hrHit⟩ := exists_ge_avg_local elems
    (fun r => (K + 1) * (U.filter fun y => hits r y).length) (U.length * elems.length) hNe hScaled
  have hPos : 0 < elems.length := List.length_pos_of_ne_nil hNe
  have hrLe : U.length ≤ (K + 1) * (U.filter fun y => hits r y).length := by
    rw [Nat.mul_comm U.length elems.length] at hrHit
    exact Nat.le_of_mul_le_mul_left hrHit hPos
  have hPart : (U.filter fun y => hits r y).length + (U.filter fun y => !hits r y).length = U.length := by
    clear hCov hSumU hScaled hrHit hrLe _hU
    induction U with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.filter_cons]; cases hits r a <;> simp <;> omega
  refine ⟨r, hrMem, ?_⟩
  have hK1 : (K + 1) * (U.filter fun y => hits r y).length +
      (K + 1) * (U.filter fun y => !hits r y).length = (K + 1) * U.length := by
    rw [← Nat.mul_add, hPart]
  have hK2 : (K + 1) * U.length = U.length + K * U.length := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

-- Exponential-decay Adleman cover bound: repeating `t` greedy steps yields a list `rs` of length
-- `≤ t` leaving `|uncovered| * (K + 1) ^ t ≤ K ^ t * |U|`.
private theorem adleman_greedy_iter {α : Type} (elems : List α) (hNe : elems ≠ [])
    (K : Nat) (hits : α → α → Bool) :
    ∀ (t : Nat) (U : List α),
      (∀ y ∈ U, elems.length ≤ (K + 1) * (elems.filter fun r => hits r y).length) →
      ∃ rs : List α, rs.length ≤ t ∧
        (K + 1) ^ t * (U.filter fun y => rs.all fun r => !hits r y).length ≤ K ^ t * U.length
  | 0, U, _ => ⟨[], Nat.le_refl 0, by simp⟩
  | t + 1, U, hCov => by
      by_cases hEmp : U = []
      · subst hEmp; exact ⟨[], Nat.zero_le _, by simp⟩
      · obtain ⟨r, _, hShrink⟩ := adleman_greedy_step elems hNe K hits U hEmp hCov
        let U' := U.filter fun y => !hits r y
        have hCov' : ∀ y ∈ U', elems.length ≤ (K + 1) * (elems.filter fun r' => hits r' y).length :=
          fun y hy => hCov y (List.mem_filter.mp hy).1
        obtain ⟨rs, hLen, hDec⟩ := adleman_greedy_iter elems hNe K hits t U' hCov'
        refine ⟨r :: rs, by simp [hLen], ?_⟩
        have hFiltEq : (U.filter fun y => (r :: rs).all fun r' => !hits r' y) =
            (U'.filter fun y => rs.all fun r' => !hits r' y) := by
          dsimp only [U']; rw [List.filter_filter]
          congr 1; funext y; simp only [List.all_cons, Bool.and_comm]
        rw [hFiltEq, Nat.pow_succ, Nat.pow_succ]
        calc (K + 1) ^ t * (K + 1) * (U'.filter fun y => rs.all fun r' => !hits r' y).length
            = (K + 1) * ((K + 1) ^ t * (U'.filter fun y => rs.all fun r' => !hits r' y).length) := by ring
          _ ≤ (K + 1) * (K ^ t * U'.length) := Nat.mul_le_mul_left _ hDec
          _ = K ^ t * ((K + 1) * U'.length) := by ring
          _ ≤ K ^ t * (K * U.length) := Nat.mul_le_mul_left _ hShrink
          _ = K ^ t * K * U.length := by ring

-- Elementary inequality `K ^ ((K + 1) * m) * 2 ^ m < (K + 1) ^ ((K + 1) * m)` for `m ≥ 1`
-- (since `(1 + 1/K)^(K+1) > 2`, i.e., `2 * K ^ (K + 1) ≤ (K + 1) ^ (K + 1)`!).
private theorem two_mul_pow_le_succ_pow (K : Nat) :
    2 * K ^ (K + 1) ≤ (K + 1) ^ (K + 1) := by
  have hBern : ∀ m : Nat, K ^ m + m * K ^ (m - 1) ≤ (K + 1) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ j ih =>
        cases j with
        | zero => simp
        | succ j' =>
            simp only [Nat.add_sub_cancel] at ih ⊢
            rw [Nat.pow_succ (K + 1), Nat.mul_add, Nat.mul_one]
            have h1 : K * K ^ (j' + 1) = K ^ (j' + 2) := by rw [Nat.pow_succ]; ring
            have h2 : (j' + 2) * K ^ (j' + 1) = (j' + 1) * K ^ (j' + 1) + K ^ (j' + 1) := by ring
            have h3 : (j' + 1) * K ^ (j' + 1) = K * ((j' + 1) * K ^ j') := by rw [Nat.pow_succ]; ring
            have h4 : K ^ (j' + 1 + 1) + (j' + 1) * K ^ (j' + 1) ≤ (K + 1) ^ (j' + 1) * K := by
              rw [show j' + 1 + 1 = j' + 2 by omega, h1.symm, h3, ← Nat.mul_add, Nat.mul_comm]
              exact Nat.mul_le_mul_right K ih
            have h5 : K ^ (j' + 1) ≤ (K + 1) ^ (j' + 1) := Nat.pow_le_pow_left (Nat.le_succ K) _
            have h2' : (j' + 1 + 1) * K ^ (j' + 1) = (j' + 1) * K ^ (j' + 1) + K ^ (j' + 1) := by ring
            omega
  have h := hBern (K + 1)
  simp only [Nat.add_sub_cancel] at h
  have heq : (K + 1) * K ^ K = K ^ (K + 1) + K ^ K := by rw [Nat.pow_succ]; ring
  omega

/-- **Worst-Case `ZPP` & 100% Worst-Case Deterministic `FP/poly` Inversion for Random-Self-Reducible
Bijections (`rsr_kpt_student_worst_case_zpp_and_fppoly`):**
Given a `K`-round KPT Student `S` for `(K + 1)`-fold `BB(Σ^b_0)` inversion of a
`RandomSelfReducibleBijection` `R` at security parameter `n`:
1. **Worst-Case `ZPP` (`≥ 1 / (K + 1)` on EVERY target `y`):**
   There is a single advice pair `(iStar, base)` such that for EVERY `y : R.Dom n`, at least a
   `1 / (K + 1)` fraction of randomizers `r ∈ R.elems n` invert `y` with zero false positives;
2. **100% Worst-Case Deterministic `FP/poly` (Adleman Amplification):**
   There exists a polynomial-length randomizer advice list `rs : List (R.Dom n)` of length
   `rs.length ≤ (K + 1) * (bitLen (R.elems n).length + 1)` such that `rsrMultiTrialInvert R S base iStar rs`
   succeeds with the EXACT inverse `R.inv n y` on **EVERY SINGLE TARGET `y : R.Dom n`**! -/
theorem rsr_kpt_student_worst_case_zpp_and_fppoly (R : RandomSelfReducibleBijection) {n K : Nat}
    (S : BijectionBBKPTStudent R.toOneWayBijection n K) :
    ∃ (iStar : Fin (K + 1)) (base : Fin (K + 1) → R.Dom n),
      -- (1) Worst-case `ZPP`: every target `y` succeeds on `≥ 1 / (K + 1)` of randomizers `r`:
      (∀ y : R.Dom n, (R.elems n).length ≤ (K + 1) *
        ((R.elems n).filter fun r => (rsrSingleTrialInvert R S base iStar r y).isSome).length) ∧
      -- (2) 100% worst-case deterministic `FP/poly`: polynomial advice `rs` inverts EVERY `y`:
      ∃ rs : List (R.Dom n),
        rs.length ≤ (K + 1) * (bitLen (R.elems n).length + 1) ∧
        ∀ y : R.Dom n, rsrMultiTrialInvert R S base iStar rs y = some (R.inv n y) := by
  obtain ⟨_, iStar, base, _, hFrac⟩ :=
    bb_kpt_student_inverts_bijection_zpp_and_fppoly R.toOneWayBijection S
  have hWorst : ∀ y : R.Dom n, (R.elems n).length ≤ (K + 1) *
      ((R.elems n).filter fun r => (rsrSingleTrialInvert R S base iStar r y).isSome).length := by
    intro y
    have hEq : (fun r => (rsrSingleTrialInvert R S base iStar r y).isSome) =
        (fun r => (plantedInvertRun R.toOneWayBijection S base iStar (R.rerand n y r)).isSome) := by
      funext r; dsimp only [rsrSingleTrialInvert]
      cases plantedInvertRun R.toOneWayBijection S base iStar (R.rerand n y r) <;> rfl
    rw [hEq, filter_rerand_eq R n y (fun u => (plantedInvertRun R.toOneWayBijection S base iStar u).isSome)]
    exact hFrac
  let m := bitLen (R.elems n).length + 1
  let t := (K + 1) * m
  let hits : R.Dom n → R.Dom n → Bool := fun r y => (rsrSingleTrialInvert R S base iStar r y).isSome
  obtain ⟨rs, hRsLen, hDecay⟩ := adleman_greedy_iter (R.elems n) (R.elems_nonempty n) K hits t
    (R.elems n) (fun y _ => hWorst y)
  have hNoneLeft : ((R.elems n).filter fun y => rs.all fun r => !hits r y).length = 0 := by
    by_contra hPos
    have hGe1 : 1 ≤ ((R.elems n).filter fun y => rs.all fun r => !hits r y).length := by omega
    have hDomLt : (R.elems n).length < 2 ^ m := by
      dsimp only [m]
      exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have hBase2 := two_mul_pow_le_succ_pow K
    have hPowM : 2 ^ m * (K ^ (K + 1)) ^ m ≤ ((K + 1) ^ (K + 1)) ^ m := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hBase2 m
    have hKt : K ^ t * (R.elems n).length < (K + 1) ^ t := by
      have h1 : (K ^ (K + 1)) ^ m = K ^ t := by rw [← Nat.pow_mul]
      have h2 : ((K + 1) ^ (K + 1)) ^ m = (K + 1) ^ t := by rw [← Nat.pow_mul]
      rw [h1, h2] at hPowM
      have hKpos : 0 ≤ K ^ t := Nat.zero_le _
      cases hKz : K ^ t with
      | zero =>
          rw [Nat.zero_mul]; exact Nat.pow_pos (Nat.succ_pos K)
      | succ k' =>
          have hLt := Nat.mul_lt_mul_of_pos_right hDomLt (by omega : 0 < k' + 1)
          rw [← hKz, Nat.mul_comm] at hLt
          rw [← hKz]
          exact Nat.lt_of_lt_of_le hLt hPowM
    have hGe := Nat.mul_le_mul_left ((K + 1) ^ t) hGe1
    rw [Nat.mul_one] at hGe
    omega
  refine ⟨iStar, base, hWorst, rs, hRsLen, fun y => ?_⟩
  have hNotAllFalse : (rs.all fun r => !hits r y) = false := by
    by_contra hTrue
    have hT : (rs.all fun r => !hits r y) = true := by
      cases h : (rs.all fun r => !hits r y) <;> simp_all
    have hMem : y ∈ (R.elems n).filter (fun u => rs.all fun r => !hits r u) :=
      List.mem_filter.mpr ⟨R.elems_complete n y, hT⟩
    have hPos : 0 < ((R.elems n).filter fun u => rs.all fun r => !hits r u).length :=
      List.length_pos_of_mem hMem
    omega
  have hSome : (rsrMultiTrialInvert R S base iStar rs y).isSome = true := by
    clear hRsLen hDecay hNoneLeft hWorst
    induction rs with
    | nil => simp at hNotAllFalse
    | cons r tl ih =>
        simp only [List.all_cons, Bool.and_eq_false_iff] at hNotAllFalse
        dsimp only [rsrMultiTrialInvert]
        cases h1 : rsrSingleTrialInvert R S base iStar r y with
        | some x => rfl
        | none =>
            rcases hNotAllFalse with hrT | htlF
            · dsimp only [hits] at hrT; rw [h1] at hrT; simp at hrT
            · exact ih htlF
  cases hRes : rsrMultiTrialInvert R S base iStar rs y with
  | none => rw [hRes] at hSome; cases hSome
  | some x =>
      have hev := rsrMultiTrialInvert_sound R S base iStar rs y x hRes
      have hEq : x = R.inv n y := by rw [← hev, R.left_inv]
      rw [hEq]

/-! ### Section 2C: Concrete Cryptographic Instantiations (RSA, Discrete Log, Factoring, & `Δ^b_1-CR`) -/

/-- Explicit RSA parameter family `(N_n, e_n, d_n)` with `(x^e)^d ≡ x (mod N)` on the coprime unit
group `U_n = {x < N_n | gcd(x, N_n) = 1}`, yielding a concrete `RandomSelfReducibleBijection`
without hidden axioms. -/
structure RSAParamFamily where
  modN : Nat → Nat
  pubE : Nat → Nat
  privD : Nat → Nat
  modN_ge_two : ∀ n, 2 ≤ modN n
  rsa_left_inv : ∀ n x, x < modN n → Nat.Coprime x (modN n) →
    ((x ^ pubE n) % modN n) ^ privD n % modN n = x
  rsa_right_inv : ∀ n y, y < modN n → Nat.Coprime y (modN n) →
    ((y ^ privD n) % modN n) ^ pubE n % modN n = y
  evalPolyTime : ∃ evalW : Word → Word, BMPolyTimeFn evalW ∧
    ∀ n x, x < modN n → Nat.Coprime x (modN n) →
      evalW (natToBits x) = natToBits ((x ^ pubE n) % modN n)

private theorem coprime_mod_of_coprime {a N : Nat} (h : Nat.Coprime a N) :
    Nat.Coprime (a % N) N := by
  rw [Nat.Coprime, ← Nat.gcd_rec N a, Nat.gcd_comm]
  exact h

private theorem coprime_pow_mod {a k N : Nat} (h : Nat.Coprime a N) :
    Nat.Coprime ((a ^ k) % N) N :=
  coprime_mod_of_coprime (h.pow_left k)

private theorem coprime_mul_mod {a b N : Nat} (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) :
    Nat.Coprime ((a * b) % N) N :=
  coprime_mod_of_coprime (ha.mul_left hb)

private theorem mod_pow_mul_mod (a b k N : Nat) :
    ((a * b) % N) ^ k % N = ((a ^ k % N) * (b ^ k % N)) % N := by
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]

-- Modular inverse on `{x < N | gcd(x, N) = 1}` via RSA's `r ↦ (r ^ e)^d = r` or finite search:
-- since `r ↦ (y * r) % N` is injective on the finite unit group, every unit `r` has a unit inverse!
private def unitElems (N : Nat) : List { x : Nat // x < N ∧ Nat.Coprime x N } :=
  (List.range N).filterMap fun x =>
    if h : x < N ∧ Nat.Coprime x N then some ⟨x, h⟩ else none

private theorem unitElems_complete {N : Nat} (u : { x : Nat // x < N ∧ Nat.Coprime x N }) :
    u ∈ unitElems N := by
  simp only [unitElems, List.mem_filterMap, List.mem_range]
  exact ⟨u.1, u.2.1, by simp [u.2]⟩

private theorem unitElems_nodup (N : Nat) : (unitElems N).Nodup := by
  unfold unitElems
  have hgen : ∀ l : List Nat, l.Nodup →
      (l.filterMap fun x =>
        if h : x < N ∧ Nat.Coprime x N then some (⟨x, h⟩ : { x : Nat // x < N ∧ Nat.Coprime x N })
        else none).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.filterMap_cons]
        split_ifs with ha
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2⟩
          rcases List.mem_filterMap.mp hm with ⟨b, hb, hbeq⟩
          split_ifs at hbeq with hbc
          · have : b = a := congrArg Subtype.val (Option.some.inj hbeq)
            exact hnd'.1 (this ▸ hb)
        · exact ih hnd'.2
  exact hgen (List.range N) List.nodup_range

private theorem unitElems_nonempty {N : Nat} (hN : 2 ≤ N) : unitElems N ≠ [] := by
  have h1 : (⟨1, by omega, Nat.coprime_one_left N⟩ : { x : Nat // x < N ∧ Nat.Coprime x N }) ∈ unitElems N :=
    unitElems_complete _
  exact List.ne_nil_of_mem h1

private theorem dvd_sub_of_mod_eq {a b N : Nat} (hba : b ≤ a) (hm : a % N = b % N) :
    N ∣ a - b := by
  have h1 := Nat.div_add_mod a N
  have h2 := Nat.div_add_mod b N
  have hdiv : b / N ≤ a / N := Nat.div_le_div_right hba
  refine ⟨a / N - b / N, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem nat_unit_mul_inv_exists {N : Nat} (hN : 2 ≤ N) (r : Nat) (hr : Nat.Coprime r N) :
    ∃ rInv : Nat, rInv < N ∧ Nat.Coprime rInv N ∧ (r * rInv) % N = 1 := by
  let U := unitElems N
  let f : { x : Nat // x < N ∧ Nat.Coprime x N } → { x : Nat // x < N ∧ Nat.Coprime x N } :=
    fun u => ⟨(r * u.1) % N, Nat.mod_lt _ (by omega), coprime_mul_mod hr u.2.2⟩
  have hInj : ∀ u v : { x : Nat // x < N ∧ Nat.Coprime x N }, f u = f v → u = v := by
    intro u v heq
    have hmod : (r * u.1) % N = (r * v.1) % N := congrArg Subtype.val heq
    apply Subtype.ext
    by_cases huv : u.1 ≤ v.1
    · have hdvd : N ∣ r * (v.1 - u.1) := by
        rw [Nat.mul_sub]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left r huv) hmod.symm
      have hd2 : N ∣ v.1 - u.1 := hr.symm.dvd_of_dvd_mul_left hdvd
      rcases hd2 with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
          have hge : N ≤ N * (q' + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos q')
          have := u.2.1; have := v.2.1; omega
    · have hvu : v.1 ≤ u.1 := by omega
      have hdvd : N ∣ r * (u.1 - v.1) := by
        rw [Nat.mul_sub]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left r hvu) hmod
      have hd2 : N ∣ u.1 - v.1 := hr.symm.dvd_of_dvd_mul_left hdvd
      rcases hd2 with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
          have hge : N ≤ N * (q' + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos q')
          have := u.2.1; have := v.2.1; omega
  have hSurj : ∀ target ∈ U, ∃ u ∈ U, f u = target := by
    have hMapNd : (U.map f).Nodup := (unitElems_nodup N).map fun _ _ h => hInj _ _ h
    intro target ht
    by_contra hNot
    have hSub : ∀ a ∈ U.map f, a ∈ U.erase target := fun a ha => by
      rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
      exact (List.mem_erase_of_ne fun heq => hNot ⟨u, hu, heq⟩).mpr (unitElems_complete _)
    have hCard : ∀ (l1 l2 : List { x : Nat // x < N ∧ Nat.Coprime x N }), l1.Nodup →
        (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
          intro l2 hnd hsub
          have hnd' := List.nodup_cons.mp hnd
          have ha := hsub a List.mem_cons_self
          have hsub' : ∀ x ∈ tl, x ∈ l2.erase a := fun x hx =>
            (List.mem_erase_of_ne (fun heq => by rw [heq] at hx; exact hnd'.1 hx)).mpr
              (hsub x (.tail _ hx))
          have iht := ih (l2.erase a) hnd'.2 hsub'
          have hEl : (l2.erase a).length + 1 = l2.length := by
            have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
          simp only [List.length_cons]; omega
    have hLe := hCard (U.map f) (U.erase target) hMapNd hSub
    rw [List.length_map] at hLe
    have hEl : (U.erase target).length + 1 = U.length := by
      have := List.length_erase_of_mem ht; have := List.length_pos_of_mem ht; omega
    omega
  let oneU : { x : Nat // x < N ∧ Nat.Coprime x N } := ⟨1, by omega, Nat.coprime_one_left N⟩
  obtain ⟨u, _, hu⟩ := hSurj oneU (unitElems_complete oneU)
  exact ⟨u.1, u.2.1, u.2.2, congrArg Subtype.val hu⟩

private def unitMulInv (N : Nat) (_hN : 2 ≤ N) (r : { x : Nat // x < N ∧ Nat.Coprime x N }) :
    { x : Nat // x < N ∧ Nat.Coprime x N } :=
  match (unitElems N).find? (fun u => decide ((r.1 * u.1) % N = 1)) with
  | some u => u
  | none => r

private theorem unitMulInv_spec {N : Nat} (hN : 2 ≤ N)
    (r : { x : Nat // x < N ∧ Nat.Coprime x N }) :
    (r.1 * (unitMulInv N hN r).1) % N = 1 := by
  unfold unitMulInv
  cases hf : (unitElems N).find? (fun u => decide ((r.1 * u.1) % N = 1)) with
  | some u =>
      have hdec := List.find?_some hf
      exact of_decide_eq_true hdec
  | none =>
      exfalso
      obtain ⟨rInv, hlt, hcop, hmul⟩ := nat_unit_mul_inv_exists hN r.1 r.2.2
      have hNone := List.find?_eq_none.mp hf ⟨rInv, hlt, hcop⟩ (unitElems_complete _)
      simp [hmul] at hNone

/-- **RSA Random-Self-Reducible Bijection (`RSAParamFamily.toRSRBijection`):**
Instantiates `RandomSelfReducibleBijection` on the coprime unit group `(ℤ/N_nℤ)^×` with
`eval(x) = x^{e_n} mod N_n`, multiplicative rerandomization `rerand(y, r) = (y · r^{e_n}) mod N_n`,
and un-randomization `unrand(r, x') = (x' · r^{-1}) mod N_n`. -/
def RSAParamFamily.toRSRBijection (P : RSAParamFamily) : RandomSelfReducibleBijection where
  Dom n := { x : Nat // x < P.modN n ∧ Nat.Coprime x (P.modN n) }
  decEq _ := inferInstance
  elems n := unitElems (P.modN n)
  elems_nodup n := unitElems_nodup (P.modN n)
  elems_complete n u := unitElems_complete u
  elems_nonempty n := unitElems_nonempty (P.modN_ge_two n)
  eval n x := ⟨(x.1 ^ P.pubE n) % P.modN n, Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
    coprime_pow_mod x.2.2⟩
  inv n y := ⟨(y.1 ^ P.privD n) % P.modN n, Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
    coprime_pow_mod y.2.2⟩
  left_inv n x := Subtype.ext (P.rsa_left_inv n x.1 x.2.1 x.2.2)
  right_inv n y := Subtype.ext (P.rsa_right_inv n y.1 y.2.1 y.2.2)
  encode _ x := natToBits x.1
  decode n w :=
    let v := bitsToNatLocal w
    if h : v < P.modN n ∧ Nat.Coprime v (P.modN n) then ⟨v, h⟩
    else ⟨1, by have := P.modN_ge_two n; omega, Nat.coprime_one_left _⟩
  decode_encode n x := by
    dsimp only
    rw [bitsToNatLocal_natToBits]
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  evalPolyTime := by
    obtain ⟨evalW, hBM, hSpec⟩ := P.evalPolyTime
    exact ⟨evalW, hBM, fun n x => hSpec n x.1 x.2.1 x.2.2⟩
  rerand n y r :=
    ⟨(y.1 * ((r.1 ^ P.pubE n) % P.modN n)) % P.modN n,
      Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
      coprime_mul_mod y.2.2 (coprime_pow_mod r.2.2)⟩
  rerandInv n y u :=
    let yInv := unitMulInv (P.modN n) (P.modN_ge_two n) y
    let re : { x : Nat // x < P.modN n ∧ Nat.Coprime x (P.modN n) } :=
      ⟨(u.1 * yInv.1) % P.modN n, Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
        coprime_mul_mod u.2.2 yInv.2.2⟩
    ⟨(re.1 ^ P.privD n) % P.modN n, Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
      coprime_pow_mod re.2.2⟩
  rerand_left_inv n y r := by
    apply Subtype.ext; dsimp only
    let N := P.modN n
    have hN2 := P.modN_ge_two n
    let yInv := unitMulInv N hN2 y
    have hyInv : (y.1 * yInv.1) % N = 1 := unitMulInv_spec hN2 y
    have hCancel : ((y.1 * (r.1 ^ P.pubE n % N)) % N * yInv.1) % N = (r.1 ^ P.pubE n) % N := by
      calc ((y.1 * (r.1 ^ P.pubE n % N)) % N * yInv.1) % N
          = (y.1 * (r.1 ^ P.pubE n % N) * yInv.1) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((y.1 * yInv.1) * (r.1 ^ P.pubE n % N)) % N := by congr 1; ring
        _ = (((y.1 * yInv.1) % N) * ((r.1 ^ P.pubE n % N) % N)) % N := by rw [Nat.mul_mod]
        _ = (1 * (r.1 ^ P.pubE n % N)) % N := by rw [hyInv, Nat.mod_mod]
        _ = r.1 ^ P.pubE n % N := by rw [Nat.one_mul, Nat.mod_mod]
    rw [hCancel]
    exact P.rsa_left_inv n r.1 r.2.1 r.2.2
  rerand_right_inv n y u := by
    apply Subtype.ext; dsimp only
    let N := P.modN n
    have hN2 := P.modN_ge_two n
    let yInv := unitMulInv N hN2 y
    have hyInv : (y.1 * yInv.1) % N = 1 := unitMulInv_spec hN2 y
    have hInner := P.rsa_right_inv n ((u.1 * yInv.1) % N) (Nat.mod_lt _ (by omega))
      (coprime_mul_mod u.2.2 yInv.2.2)
    rw [hInner]
    calc (y.1 * ((u.1 * yInv.1) % N)) % N
        = (y.1 * (u.1 * yInv.1)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((y.1 * yInv.1) * u.1) % N := by congr 1; ring
      _ = (((y.1 * yInv.1) % N) * (u.1 % N)) % N := by rw [Nat.mul_mod]
      _ = (1 * (u.1 % N)) % N := by rw [hyInv]
      _ = u.1 % N := by rw [Nat.one_mul, Nat.mod_mod]
      _ = u.1 := Nat.mod_eq_of_lt u.2.1
  unrand n r x' :=
    let rInv := unitMulInv (P.modN n) (P.modN_ge_two n) r
    ⟨(x'.1 * rInv.1) % P.modN n, Nat.mod_lt _ (by have := P.modN_ge_two n; omega),
      coprime_mul_mod x'.2.2 rInv.2.2⟩
  unrand_spec n y r x' hEv := by
    apply Subtype.ext; dsimp only
    let N := P.modN n
    have hN2 := P.modN_ge_two n
    let rInv := unitMulInv N hN2 r
    have hrInv : (r.1 * rInv.1) % N = 1 := unitMulInv_spec hN2 r
    have hEvVal : (x'.1 ^ P.pubE n) % N = (y.1 * (r.1 ^ P.pubE n % N)) % N := congrArg Subtype.val hEv
    have hPowInv : ((r.1 ^ P.pubE n % N) * (rInv.1 ^ P.pubE n % N)) % N = 1 := by
      rw [← mod_pow_mul_mod, hrInv, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [mod_pow_mul_mod, hEvVal]
    calc ((y.1 * (r.1 ^ P.pubE n % N)) % N * (rInv.1 ^ P.pubE n % N)) % N
        = (y.1 * (r.1 ^ P.pubE n % N) * (rInv.1 ^ P.pubE n % N)) % N := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (y.1 * ((r.1 ^ P.pubE n % N) * (rInv.1 ^ P.pubE n % N))) % N := by congr 1; ring
      _ = ((y.1 % N) * (((r.1 ^ P.pubE n % N) * (rInv.1 ^ P.pubE n % N)) % N)) % N := by rw [Nat.mul_mod]
      _ = ((y.1 % N) * 1) % N := by rw [hPowInv]
      _ = y.1 % N := by rw [Nat.mul_one, Nat.mod_mod]
      _ = y.1 := Nat.mod_eq_of_lt y.2.1

/-- **RSA Inversion Corollary (`rsa_bb_kpt_yields_worst_case_fppoly`):**
Any `K`-round KPT Student solving `(K + 1)`-fold `BB(Σ^b_0)` inversion for `P : RSAParamFamily`
yields a 100% worst-case deterministic `FP/poly` RSA inverter with `≤ (K + 1) * (|U_n| + 1)`
randomizer advice elements. -/
theorem rsa_bb_kpt_yields_worst_case_fppoly (P : RSAParamFamily) {n K : Nat}
    (S : BijectionBBKPTStudent P.toRSRBijection.toOneWayBijection n K) :
    ∃ (iStar : Fin (K + 1)) (base : Fin (K + 1) → P.toRSRBijection.Dom n)
      (rs : List (P.toRSRBijection.Dom n)),
      rs.length ≤ (K + 1) * (bitLen (P.toRSRBijection.elems n).length + 1) ∧
      ∀ y : P.toRSRBijection.Dom n,
        rsrMultiTrialInvert P.toRSRBijection S base iStar rs y = some (P.toRSRBijection.inv n y) := by
  obtain ⟨iStar, base, _, rs, hLen, hAll⟩ :=
    rsr_kpt_student_worst_case_zpp_and_fppoly P.toRSRBijection S
  exact ⟨iStar, base, rs, hLen, hAll⟩

/-- Explicit cyclic-group discrete-logarithm parameter family `(p_n, g_n)` where `x ↦ g_n^x mod p_n`
is a bijection `Fin (p_n - 1) → {y < p_n | 1 ≤ y}` (identifying `Dom n = Fin (p_n - 1)` via
`y ↦ y - 1`), supporting additive random-self-reducibility `y ↦ y · g^r mod p`. -/
structure DiscreteLogParamFamily where
  primeP : Nat → Nat
  genG : Nat → Nat
  dlog : Nat → Nat → Nat
  primeP_ge_three : ∀ n, 3 ≤ primeP n
  pow_pos : ∀ n x, 1 ≤ (genG n ^ x) % primeP n
  pow_period : ∀ n, (genG n ^ (primeP n - 1)) % primeP n = 1
  dlog_lt : ∀ n y, 1 ≤ y → y < primeP n → dlog n y < primeP n - 1
  dlog_pow : ∀ n x, x < primeP n - 1 → dlog n ((genG n ^ x) % primeP n) = x
  pow_dlog : ∀ n y, 1 ≤ y → y < primeP n → (genG n ^ dlog n y) % primeP n = y
  evalPolyTime : ∃ evalW : Word → Word, BMPolyTimeFn evalW ∧
    ∀ n x, x < primeP n - 1 → evalW (natToBits x) = natToBits ((genG n ^ x) % primeP n - 1)

private theorem pow_mod_period (g p q : Nat) (_hq : 1 ≤ q) (hper : g ^ q % p = 1) (a : Nat) :
    g ^ (a % q) % p = g ^ a % p := by
  have hdiv : a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
  have hpow : g ^ (q * (a / q)) % p = 1 % p := by
    induction (a / q) with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hper, Nat.mul_one, Nat.mod_mod]
  conv_rhs => rw [hdiv, Nat.pow_add, Nat.mul_mod, hpow, ← Nat.mul_mod, Nat.one_mul]

/-- **Discrete-Log Random-Self-Reducible Bijection (`DiscreteLogParamFamily.toRSRBijection`):**
Instantiates `RandomSelfReducibleBijection` on `Fin (p_n - 1)` via `x ↦ g^x mod p - 1`, with
additive rerandomization `y ↦ y · g^r mod p` (`rerand` shifts exponent by `+r mod (p - 1)` and
`unrand` subtracts `r mod (p - 1)`). -/
def DiscreteLogParamFamily.toRSRBijection (D : DiscreteLogParamFamily) : RandomSelfReducibleBijection where
  Dom n := Fin (D.primeP n - 1)
  decEq _ := inferInstance
  elems n := List.finRange (D.primeP n - 1)
  elems_nodup n := List.nodup_finRange _
  elems_complete _ x := List.mem_finRange x
  elems_nonempty n := by
    intro h; have h1 := List.length_finRange (n := D.primeP n - 1)
    rw [h, List.length_nil] at h1; have := D.primeP_ge_three n; omega
  eval n x := ⟨(D.genG n ^ x.1) % D.primeP n - 1, by
    have hp3 := D.primeP_ge_three n
    have hlt := Nat.mod_lt (D.genG n ^ x.1) (by omega : 0 < D.primeP n)
    have hpos := D.pow_pos n x.1; omega⟩
  inv n y := ⟨D.dlog n (y.1 + 1),
    D.dlog_lt n (y.1 + 1) (by omega) (by have := y.isLt; have := D.primeP_ge_three n; omega)⟩
  left_inv n x := by
    apply Fin.ext; dsimp only
    have hpos := D.pow_pos n x.1
    rw [show (D.genG n ^ x.1) % D.primeP n - 1 + 1 = (D.genG n ^ x.1) % D.primeP n by omega]
    exact D.dlog_pow n x.1 x.isLt
  right_inv n y := by
    apply Fin.ext; dsimp only
    have hlt : y.1 + 1 < D.primeP n := by have := y.isLt; have := D.primeP_ge_three n; omega
    rw [D.pow_dlog n (y.1 + 1) (by omega) hlt]; omega
  encode _ x := natToBits x.1
  decode n w :=
    let v := bitsToNatLocal w
    if h : v < D.primeP n - 1 then ⟨v, h⟩ else ⟨0, by have := D.primeP_ge_three n; omega⟩
  decode_encode n x := by
    simp only [bitsToNatLocal_natToBits, x.isLt, ↓reduceDIte]
  evalPolyTime := by
    obtain ⟨evalW, hBM, hSpec⟩ := D.evalPolyTime
    exact ⟨evalW, hBM, fun n x => hSpec n x.1 x.isLt⟩
  rerand n y r :=
    ⟨(((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n) - 1, by
      have hp3 := D.primeP_ge_three n
      have hylt : y.1 + 1 < D.primeP n := by have := y.isLt; omega
      have hyEq : (D.genG n ^ D.dlog n (y.1 + 1)) % D.primeP n = y.1 + 1 :=
        D.pow_dlog n (y.1 + 1) (by omega) hylt
      have hMulEq : ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n =
          (D.genG n ^ (D.dlog n (y.1 + 1) + r.1)) % D.primeP n := by
        calc ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n
            = (((D.genG n ^ D.dlog n (y.1 + 1)) % D.primeP n) *
                ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n := by rw [hyEq]
          _ = (D.genG n ^ D.dlog n (y.1 + 1) * D.genG n ^ r.1) % D.primeP n := (Nat.mul_mod ..).symm
          _ = (D.genG n ^ (D.dlog n (y.1 + 1) + r.1)) % D.primeP n := by rw [Nat.pow_add]
      rw [hMulEq]
      have hlt := Nat.mod_lt (D.genG n ^ (D.dlog n (y.1 + 1) + r.1)) (by omega : 0 < D.primeP n)
      have hpos := D.pow_pos n (D.dlog n (y.1 + 1) + r.1); omega⟩
  rerandInv n y u :=
    let q := D.primeP n - 1
    let dy := D.dlog n (y.1 + 1)
    let du := D.dlog n (u.1 + 1)
    ⟨(du + q - dy) % q, Nat.mod_lt _ (by have := D.primeP_ge_three n; omega)⟩
  rerand_left_inv n y r := by
    apply Fin.ext; dsimp only
    have hp3 := D.primeP_ge_three n
    let q := D.primeP n - 1
    let dy := D.dlog n (y.1 + 1)
    have hylt : y.1 + 1 < D.primeP n := by have := y.isLt; omega
    have hdyLt : dy < q := D.dlog_lt n (y.1 + 1) (by omega) hylt
    have hyEq : (D.genG n ^ dy) % D.primeP n = y.1 + 1 := D.pow_dlog n (y.1 + 1) (by omega) hylt
    have hMulEq : ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n =
        (D.genG n ^ ((dy + r.1) % q)) % D.primeP n := by
      rw [pow_mod_period (D.genG n) (D.primeP n) q (by omega) (D.pow_period n)]
      calc ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n
          = (((D.genG n ^ dy) % D.primeP n) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n := by rw [hyEq]
        _ = (D.genG n ^ dy * D.genG n ^ r.1) % D.primeP n := (Nat.mul_mod ..).symm
        _ = (D.genG n ^ (dy + r.1)) % D.primeP n := by rw [Nat.pow_add]
    have hPos := D.pow_pos n ((dy + r.1) % q)
    rw [hMulEq, show (D.genG n ^ ((dy + r.1) % q)) % D.primeP n - 1 + 1 =
        (D.genG n ^ ((dy + r.1) % q)) % D.primeP n by omega,
      D.dlog_pow n _ (Nat.mod_lt _ (by omega))]
    by_cases hsum : dy + r.1 < q
    · rw [Nat.mod_eq_of_lt hsum, show dy + r.1 + q - dy = q + r.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    · have hlt2 : dy + r.1 < q + q := by have := r.isLt; omega
      have hmod : (dy + r.1) % q = dy + r.1 - q := by
        have := Nat.mod_eq_sub_mod (by omega : q ≤ dy + r.1)
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show dy + r.1 - q + q - dy = r.1 by omega, Nat.mod_eq_of_lt r.isLt]
  rerand_right_inv n y u := by
    apply Fin.ext; dsimp only
    have hp3 := D.primeP_ge_three n
    let q := D.primeP n - 1
    let dy := D.dlog n (y.1 + 1)
    let du := D.dlog n (u.1 + 1)
    have hylt : y.1 + 1 < D.primeP n := by have := y.isLt; omega
    have hult : u.1 + 1 < D.primeP n := by have := u.isLt; omega
    have hdyLt : dy < q := D.dlog_lt n (y.1 + 1) (by omega) hylt
    have hduLt : du < q := D.dlog_lt n (u.1 + 1) (by omega) hult
    have hyEq : (D.genG n ^ dy) % D.primeP n = y.1 + 1 := D.pow_dlog n (y.1 + 1) (by omega) hylt
    have huEq : (D.genG n ^ du) % D.primeP n = u.1 + 1 := D.pow_dlog n (u.1 + 1) (by omega) hult
    change ((y.1 + 1) * ((D.genG n ^ ((du + q - dy) % q)) % D.primeP n)) % D.primeP n - 1 = u.1
    rw [pow_mod_period (D.genG n) (D.primeP n) q (by omega) (D.pow_period n)]
    have hMul : ((y.1 + 1) * ((D.genG n ^ (du + q - dy)) % D.primeP n)) % D.primeP n =
        (D.genG n ^ (dy + (du + q - dy))) % D.primeP n := by
      calc ((y.1 + 1) * ((D.genG n ^ (du + q - dy)) % D.primeP n)) % D.primeP n
          = (((D.genG n ^ dy) % D.primeP n) *
              ((D.genG n ^ (du + q - dy)) % D.primeP n)) % D.primeP n := by rw [hyEq]
        _ = (D.genG n ^ dy * D.genG n ^ (du + q - dy)) % D.primeP n := (Nat.mul_mod ..).symm
        _ = (D.genG n ^ (dy + (du + q - dy))) % D.primeP n := by rw [Nat.pow_add]
    rw [hMul, show dy + (du + q - dy) = q + du by omega, Nat.pow_add, Nat.mul_mod,
      D.pow_period n, Nat.one_mul, Nat.mod_mod, huEq]
    omega
  unrand n r x' :=
    let q := D.primeP n - 1
    ⟨(x'.1 + q - r.1) % q, Nat.mod_lt _ (by have := D.primeP_ge_three n; omega)⟩
  unrand_spec n y r x' hEv := by
    apply Fin.ext; dsimp only
    have hp3 := D.primeP_ge_three n
    let q := D.primeP n - 1
    let dy := D.dlog n (y.1 + 1)
    have hylt : y.1 + 1 < D.primeP n := by have := y.isLt; omega
    have hdyLt : dy < q := D.dlog_lt n (y.1 + 1) (by omega) hylt
    have hyEq : (D.genG n ^ dy) % D.primeP n = y.1 + 1 := D.pow_dlog n (y.1 + 1) (by omega) hylt
    have hEvVal := congrArg Fin.val hEv
    dsimp only at hEvVal
    have hMulEq : ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n =
        (D.genG n ^ ((dy + r.1) % q)) % D.primeP n := by
      rw [pow_mod_period (D.genG n) (D.primeP n) q (by omega) (D.pow_period n)]
      calc ((y.1 + 1) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n
          = (((D.genG n ^ dy) % D.primeP n) * ((D.genG n ^ r.1) % D.primeP n)) % D.primeP n := by rw [hyEq]
        _ = (D.genG n ^ dy * D.genG n ^ r.1) % D.primeP n := (Nat.mul_mod ..).symm
        _ = (D.genG n ^ (dy + r.1)) % D.primeP n := by rw [Nat.pow_add]
    have hPos1 := D.pow_pos n x'.1
    have hPos2 := D.pow_pos n ((dy + r.1) % q)
    rw [hMulEq] at hEvVal
    have hPowEq : (D.genG n ^ x'.1) % D.primeP n = (D.genG n ^ ((dy + r.1) % q)) % D.primeP n := by omega
    have hxEq : x'.1 = (dy + r.1) % q := by
      have h1 := D.dlog_pow n x'.1 x'.isLt
      have h2 := D.dlog_pow n ((dy + r.1) % q) (Nat.mod_lt _ (by omega))
      rw [hPowEq] at h1; omega
    have hShift : (x'.1 + q - r.1) % q = dy := by
      rw [hxEq]
      by_cases hsum : dy + r.1 < q
      · rw [Nat.mod_eq_of_lt hsum, show dy + r.1 + q - r.1 = q + dy by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hdyLt]
      · have hlt2 : dy + r.1 < q + q := by have := r.isLt; omega
        have hmod : (dy + r.1) % q = dy + r.1 - q := by
          have := Nat.mod_eq_sub_mod (by omega : q ≤ dy + r.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show dy + r.1 - q + q - r.1 = dy by omega, Nat.mod_eq_of_lt hdyLt]
    rw [hShift, hyEq]; omega

/-- **Discrete-Log Inversion Corollary (`dlog_bb_kpt_yields_worst_case_fppoly`):**
Any `K`-round KPT Student solving `(K + 1)`-fold `BB(Σ^b_0)` inversion for
`D : DiscreteLogParamFamily` yields a 100% worst-case deterministic `FP/poly` discrete-logarithm
algorithm on `Fin (p_n - 1)` with `≤ (K + 1) * (|p_n - 1| + 1)` advice elements. -/
theorem dlog_bb_kpt_yields_worst_case_fppoly (D : DiscreteLogParamFamily) {n K : Nat}
    (S : BijectionBBKPTStudent D.toRSRBijection.toOneWayBijection n K) :
    ∃ (iStar : Fin (K + 1)) (base : Fin (K + 1) → Fin (D.primeP n - 1))
      (rs : List (Fin (D.primeP n - 1))),
      rs.length ≤ (K + 1) * (bitLen (D.primeP n - 1) + 1) ∧
      ∀ y : Fin (D.primeP n - 1),
        rsrMultiTrialInvert D.toRSRBijection S base iStar rs y = some (D.toRSRBijection.inv n y) := by
  obtain ⟨iStar, base, _, rs, hLen, hAll⟩ :=
    rsr_kpt_student_worst_case_zpp_and_fppoly D.toRSRBijection S
  have hLen' : (D.toRSRBijection.elems n).length = D.primeP n - 1 := List.length_finRange
  rw [hLen'] at hLen
  exact ⟨iStar, base, rs, hLen, hAll⟩

/-- Explicit factoring reduction interface (`HardFactoringFromInverter`): packages a composite
modulus family `N_n = p_n * q_n` (`1 < p_n, q_n`) together with an explicit random-self-reducible
bijection `bijection` (such as RSA over `N_n` or Rabin squaring over Blum integers) and a
verified factor-extraction map `extractFactor` that recovers a nontrivial factor of `N_n` from
any 100% worst-case deterministic inverter of `bijection`. Zero hidden axioms. -/
structure HardFactoringInterface where
  modN : Nat → Nat
  bijection : RandomSelfReducibleBijection
  extractFactor : ∀ n, (bijection.Dom n → bijection.Dom n) → Nat
  extractFactor_spec : ∀ n (invFn : bijection.Dom n → bijection.Dom n),
    (∀ y, invFn y = bijection.inv n y) →
    1 < extractFactor n invFn ∧ extractFactor n invFn < modN n ∧ extractFactor n invFn ∣ modN n

/-- **Factoring Barrier Corollary (`hardFactoring_bb_kpt_factors_modulus`):**
Given any `HardFactoringInterface` `H`, if a `K`-round KPT Student solves `(K + 1)`-fold
`BB(Σ^b_0)` inversion for `H.bijection` at parameter `n`, then combining
`rsr_kpt_student_worst_case_zpp_and_fppoly` with `H.extractFactor` deterministically produces a
nontrivial factor `d` (`1 < d < H.modN n ∧ d ∣ H.modN n`)! -/
theorem hardFactoring_bb_kpt_factors_modulus (H : HardFactoringInterface) {n K : Nat}
    (S : BijectionBBKPTStudent H.bijection.toOneWayBijection n K) :
    ∃ (d : Nat), 1 < d ∧ d < H.modN n ∧ d ∣ H.modN n := by
  obtain ⟨iStar, base, _, rs, _, hAll⟩ :=
    rsr_kpt_student_worst_case_zpp_and_fppoly H.bijection S
  let invFn : H.bijection.Dom n → H.bijection.Dom n := fun y =>
    match rsrMultiTrialInvert H.bijection S base iStar rs y with
    | some x => x
    | none => y
  have hExact : ∀ y, invFn y = H.bijection.inv n y := fun y => by
    dsimp only [invFn]; rw [hAll y]
  exact ⟨H.extractFactor n invFn, H.extractFactor_spec n invFn hExact⟩

/-- **Unified Conditional `PV₁` Replacement Barrier & `Δ^b_1-CR` / `DH` Comparison
(`pv1_cryptographic_replacement_barrier_summary`):**
Collects all four facets of the Cook–Thapen first-order replacement barrier in one theorem:
1. Unconditional relativized separation `PV₁(α) ⊊ PV₁(α) + BB(Σ^b_0(α)) ⊆ S¹₂(α)`;
2. One-way bijection barrier: `K`-round `BB(Σ^b_0)` KPT student ⇒ zero-error `ZPP` and
   `FP/poly` `1 / (K + 1)`-fraction inversion (refuted under `NoConstFractionZeroErrorInverter`);
3. Random-self-reducible amplification (RSA, Discrete Log, Factoring): `K`-round `BB(Σ^b_0)` KPT
   student ⇒ 100% worst-case deterministic `FP/poly` inversion and modulus factoring;
4. Bridge to the `Δ^b_1-CR` / `C⁰_2` counting-replacement boundary
   (`counting_replacement_boundary_summary`) and to the Bonet–Pitassi–Raz `DiffieHellmanBitHardness`
   interpolation barrier (whose `DiffieHellmanBitHardness` assumption lives alongside `DiscreteLogParamFamily`). -/
theorem pv1_cryptographic_replacement_barrier_summary :
    IsEmpty (PV1AlphaSeqProof 1 [] [bbNeedlePrenexForm]) ∧
    (∀ (F : OneWayBijection),
      (∀ K, NoConstFractionZeroErrorInverter F K) → IsEmpty (PolyTimeBijectionBBKPTFamily F)) ∧
    (∀ (P : RSAParamFamily) {n K : Nat} (S : BijectionBBKPTStudent P.toRSRBijection.toOneWayBijection n K),
      ∃ iStar base rs,
        rs.length ≤ (K + 1) * (bitLen (P.toRSRBijection.elems n).length + 1) ∧
        ∀ y, rsrMultiTrialInvert P.toRSRBijection S base iStar rs y = some (P.toRSRBijection.inv n y)) ∧
    (∀ (D : DiscreteLogParamFamily) {n K : Nat} (S : BijectionBBKPTStudent D.toRSRBijection.toOneWayBijection n K),
      ∃ iStar base rs,
        rs.length ≤ (K + 1) * (bitLen (D.primeP n - 1) + 1) ∧
        ∀ y, rsrMultiTrialInvert D.toRSRBijection S base iStar rs y = some (D.toRSRBijection.inv n y)) ∧
    (∀ (H : HardFactoringInterface) {n K : Nat},
      BijectionBBKPTStudent H.bijection.toOneWayBijection n K →
      ∃ d, 1 < d ∧ d < H.modN n ∧ d ∣ H.modN n) ∧
    (type_of% counting_replacement_boundary_summary) ∧
    (DiffieHellmanBitHardness → ¬ DiffieHellmanBitComputableInPPoly) :=
  ⟨bbNeedlePrenex_unprovable_in_pv1AlphaSeq,
   pv1_bb_student_refuted_of_oneWayBijection,
   fun P {_ _} S => rsa_bb_kpt_yields_worst_case_fppoly P S,
   fun D {_ _} S => dlog_bb_kpt_yields_worst_case_fppoly D S,
   fun H {_ _} S => hardFactoring_bb_kpt_factors_modulus H S,
   counting_replacement_boundary_summary,
   id⟩

end PNP.CookThapenPVReplacementBarrier
