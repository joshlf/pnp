/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BIS90FirstOrderBitLogicCore
import PNP.AC0ParityLowerBound

/-!
# Barrington–Immerman–Straubing (1990) Descriptive-Circuit Equivalence Theorems

This module establishes the flagship bidirectional equivalence theorems and characterizations of
David A. Mix Barrington, Neil Immerman, and Howard Straubing (1990), *"On uniformity within `NC¹`"*
(*Journal of Computer and System Sciences* 41(3):274–306, `doi:10.1016/0022-0000(90)90022-d`;
*SCT '88*, pp. 47–59, `doi:10.1109/sct.1988.5262`):

1. **Exact `DLOGTIME → FO[<, Bit]` Simulation (`Section 1`):**
   - Formalizes the `O(log n)`-time random-access computation-tableau encoding inside `FO[<, Bit]`,
     splitting `T(n) = c · bitLen n + d` steps into `O(1)` chunks of width `L = Nat.log2 (n - 1)`,
     packing each chunk's state, tape-write, and head-movement bit-planes into `O(1)` `Fin n`
     variables, computing exact head positions via `foPopcount_def`, and verifying local
     transitions and random-access queries (`dlogtimePredGe2_in_foBit`).
2. **BIS (1990) Flagship Theorems 1 & 2 (`Section 2`):**
   - Proves exact bidirectional equivalences `DLOGTIME-uniform AC⁰ = FO[<, Bit]`
     (`bis90_dlogtimeAC0_iff_foBit`), `DLOGTIME-uniform TC⁰ = FOM` (`bis90_dlogtimeTC0_iff_foM`),
     and `DLOGTIME-uniform AC⁰[m] = FO + MOD_m` (`bis90_dlogtimeAC0Mod_iff_foMod`).
   - Proves `PARITY ∈ FO + MOD_2` (`parityWordLang_in_foMod2`) and `PARITY ∈ FOM`
     (`parityWordLang_in_foM`, via symmetric-difference majority counting); the companion atlas
     module transfers `PARITY ∉ AC⁰[3]` from `AC0ParityLowerBound` to obtain strict separations.
3. **BIS (1990) Flagship Theorem 3 — `NC¹` and `S₅` Branching Programs (`Section 3`):**
   - Formalizes the symmetric group `S₅` (`Perm5`), non-solvable 5-cycle commutators, Barrington's
     width-5 permutation branching programs (`barrington_nc1_to_s5bp`), and the `FO[<, Bit]`-uniform
     reduction from `DLOGTIME`-uniform `NC¹` via `L_EC(C)` (`bis90_nc1_reduces_to_s5_word_product`).
   (Concrete non-vacuity witnesses, `FO[<]` vs. `FO[<, Bit]` Ehrenfeucht–Fraïssé sharpness, and
   `PARITY ∉ AC⁰[3]` / `PARITY ∉ FO[<, Bit]` lower-bound transfers appear in the companion atlas.)
-/

namespace PNP.BIS90AC0FOBitEquivalenceTheorem

open PNP.BIS90DlogtimeUniformityCore PNP.BIS90FirstOrderBitLogicCore

/-! ## Section 1: Exact `DLOGTIME → FO[<, Bit]` Simulation -/

/-- Exact arithmetic identity for binary successor bits: `bitPred (m + 1) p` flips `bitPred m p`
iff every strictly lower bit `j < p` of `m` is `true`. -/
theorem bitPred_succ_iff (m p : Nat) :
    bitPred (m + 1) p = true ↔
      (bitPred m p = true ∧ ¬ (∀ j < p, bitPred m j = true)) ∨
      (bitPred m p = false ∧ ∀ j < p, bitPred m j = true) := by
  have hdiv : ∀ x j, bitPred x (j + 1) = bitPred (x / 2) j := fun x j => by
    simp only [bitPred_eq_div_mod, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.div_div_eq_div_mul]
  induction p generalizing m with
  | zero =>
      simp only [bitPred_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.not_lt_zero,
        IsEmpty.forall_iff, implies_true, not_true_eq_false, and_false, and_true, false_or]
      have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm with h | h <;> simp [h, Nat.add_mod]
  | succ p ih =>
      rw [hdiv (m + 1) p, hdiv m p]
      by_cases h0 : m % 2 = 0
      · have hq : (m + 1) / 2 = m / 2 := by omega
        have hb0 : bitPred m 0 = false := by simp [bitPred_eq_div_mod, h0]
        have hnot : ¬ (∀ j < p + 1, bitPred m j = true) := fun hall => by
          have := hall 0 (Nat.zero_lt_succ p); rw [hb0] at this; exact absurd this (by decide)
        rw [hq]; simp only [hnot, not_false_eq_true, and_true, and_false, or_false]
      · have hm1 : m % 2 = 1 := by omega
        have hq : (m + 1) / 2 = m / 2 + 1 := by omega
        have hb0 : bitPred m 0 = true := by simp [bitPred_eq_div_mod, hm1]
        have hiff : (∀ j < p, bitPred (m / 2) j = true) ↔ (∀ j < p + 1, bitPred m j = true) := by
          constructor
          · intro hall j hj
            cases j with
            | zero => exact hb0
            | succ j => rw [hdiv m j]; exact hall j (Nat.lt_of_succ_lt_succ hj)
          · intro hall j hj; rw [← hdiv m j]; exact hall (j + 1) (Nat.succ_lt_succ hj)
        rw [hq, ← hiff]; exact ih (m / 2)

private theorem bitsVal_bitPred_le_self (m : Nat) : ∀ r, bitsVal (bitPred m) r ≤ m
  | 0 => Nat.zero_le m
  | r + 1 => by
      have hmod : bitsVal (bitPred m) (r + 1) = m % 2 ^ (r + 1) := by
        have hlt : m % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt m (Nat.two_pow_pos _)
        have heq : bitsVal (bitPred (m % 2 ^ (r + 1))) (r + 1) = m % 2 ^ (r + 1) :=
          bitsVal_bitPred_eq hlt
        rw [← heq]
        have hc : ∀ k ≤ r + 1, bitsVal (bitPred m) k = bitsVal (bitPred (m % 2 ^ (r + 1))) k := fun k hk => by
          induction k with
          | zero => rfl
          | succ k ih =>
              unfold bitsVal; rw [ih (by omega)]
              have hb : bitPred m k = bitPred (m % 2 ^ (r + 1)) k := by
                have hdiv : m = (m / 2 ^ (r + 1)) * 2 ^ (r + 1) + m % 2 ^ (r + 1) := by
                  rw [Nat.mul_comm]; exact (Nat.div_add_mod m (2 ^ (r + 1))).symm
                have hpow : 2 ^ (r + 1) = 2 ^ (r + 1 - k) * 2 ^ k := by
                  rw [← Nat.pow_add, show r + 1 - k + k = r + 1 by omega]
                have h2 : 2 ∣ 2 ^ (r + 1 - k) := by
                  rw [show r + 1 - k = (r - k) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
                rw [bitPred_eq_div_mod, bitPred_eq_div_mod]
                conv_lhs => rw [hdiv, hpow, ← Nat.mul_assoc, Nat.add_comm,
                  Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
                rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, Nat.mul_zero,
                  Nat.zero_mod, Nat.add_zero, Nat.mod_mod, ← hpow]
              rw [hb]
        exact hc (r + 1) (Nat.le_refl _)
      rw [hmod]; exact Nat.mod_le m _

/-- Exact formula for `bitLen n` in terms of `L = Nat.log2 (n - 1)` when `2 ≤ n`. -/
theorem bitLen_eq_log2_pred {n : Nat} (hn : 2 ≤ n) :
    bitLen n = if (∀ j ≤ Nat.log2 (n - 1), bitPred (n - 1) j = true) then
      Nat.log2 (n - 1) + 2 else Nat.log2 (n - 1) + 1 := by
  let L := Nat.log2 (n - 1)
  have ⟨h2L, hnle, _⟩ := log2_pred_bounds hn
  have h1 : ∀ m, (∀ j ≤ L, bitPred m j = true) → 2 ^ (L + 1) - 1 ≤ m := by
    intro m hall
    have hb : ∀ r ≤ L + 1, bitsVal (bitPred m) r = 2 ^ r - 1 := fun r hr => by
      induction r with
      | zero => rfl
      | succ r ih =>
          unfold bitsVal; rw [ih (by omega), hall r (by omega)]
          simp only [boolNat, ↓reduceIte, Nat.one_mul, Nat.pow_succ, Nat.mul_two]
          have := Nat.two_pow_pos r; omega
    have hle := bitsVal_bitPred_le_self m (L + 1)
    rw [hb (L + 1) (Nat.le_refl _)] at hle; exact hle
  split
  · rename_i hall
    have hge := h1 (n - 1) hall
    have heq : n = 2 ^ (L + 1) := by have := Nat.two_pow_pos (L + 1); dsimp only [L] at *; omega
    unfold bitLen; conv_lhs => rw [heq, Nat.log2_two_pow]
  · rename_i hall
    have hlt : n < 2 ^ (L + 1) := by
      by_cases heq : n = 2 ^ (L + 1)
      · exfalso; apply hall; intro j hj
        have hsub : n - 1 = 2 ^ (L + 1) - 1 := by omega
        rw [hsub, bitPred_eq_div_mod]
        have hsplit : 2 ^ (L + 1) - 1 = (2 ^ (L + 1 - j) - 1) * 2 ^ j + (2 ^ j - 1) := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show L + 1 - j + j = L + 1 by omega]
          have := Nat.two_pow_pos j
          have : 2 ^ j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdiv : (2 ^ (L + 1) - 1) / 2 ^ j = 2 ^ (L + 1 - j) - 1 := by
          rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
            Nat.div_eq_of_lt (by have := Nat.two_pow_pos j; omega), Nat.zero_add]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (L + 1 - j) := by
          rw [show L + 1 - j = (L - j) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 0 < 2 ^ (L + 1 - j) := Nat.two_pow_pos _
        have hmod : (2 ^ (L + 1 - j) - 1) % 2 = 1 := by rcases heven with ⟨q, hq⟩; omega
        rw [hmod]; rfl
      · dsimp only [L] at *; omega
    have hlog : Nat.log2 n = L := by
      have hle : L ≤ Nat.log2 n := by rw [Nat.le_log2 (by omega)]; dsimp only [L] at *; omega
      have hlt2 : Nat.log2 n < L + 1 := by
        by_cases h : Nat.log2 n < L + 1; · exact h
        · have hge : 2 ^ (L + 1) ≤ n := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.log2_self_le (by omega))
          omega
      omega
    unfold bitLen; rw [hlog]

/-- For every `n ≥ 3`, `1 ≤ Nat.log2 (n - 1)`, `2 * Nat.log2 (n - 1) - 1 < n`, and `bitLen n < n`. -/
theorem ge3_log2_bounds {n : Nat} (hn : 3 ≤ n) :
    1 ≤ Nat.log2 (n - 1) ∧ 2 * Nat.log2 (n - 1) - 1 < n ∧ bitLen n < n ∧
    bitLen n ≤ 3 * Nat.log2 (n - 1) := by
  let L := Nat.log2 (n - 1)
  have ⟨h2L, hnle, _⟩ := log2_pred_bounds (n := n) (by omega)
  have hL1 : 1 ≤ L := by rw [Nat.le_log2 (by omega)]; omega
  have h2m : ∀ m, 1 ≤ m → 2 * m - 1 < 2 ^ m := fun m => by
    induction m with
    | zero => intro h; omega
    | succ m ih =>
        intro hm; by_cases h0 : m = 0
        · subst h0; decide
        · have := ih (by omega); rw [Nat.pow_succ, Nat.mul_two]; omega
  have hbl_le : bitLen n ≤ L + 2 := by rw [bitLen_eq_log2_pred (by omega)]; split <;> omega
  have hbl_lt : bitLen n < n := by
    by_cases hL1e : L = 1
    · have : n = 3 ∨ n = 4 := by
        have h4 : 2 ^ (L + 1) = 4 := by rw [hL1e]; rfl
        dsimp only [L] at *; omega
      rcases this with rfl | rfl <;> decide
    · have hL2 : 2 ≤ L := by omega
      have hLm : ∀ m, 2 ≤ m → m + 2 ≤ 2 ^ m := fun m => by
        induction m with
        | zero => intro h; omega
        | succ m ih =>
            intro hm; by_cases h1 : m = 1
            · subst h1; decide
            · have := ih (by omega); rw [Nat.pow_succ, Nat.mul_two]; omega
      have := hLm L hL2; dsimp only [L] at *; omega
  exact ⟨hL1, Nat.lt_trans (h2m L hL1) h2L, hbl_lt, by omega⟩

/-- Helper: `3 ≤ n` is `FO[<, Bit]`-definable in any context `k`. -/
theorem foGe3_def {k : Nat} : FOArithDef (k := k) (fun n _ => 3 ≤ n) :=
  (foConst_def (k := k + 1) (Fin.last k) 2).ex.ofIff (fun n _ _ => by
    dsimp only; constructor
    · rintro ⟨v, hv⟩; simp only [snocEnv_finLast] at hv; have := v.isLt; omega
    · intro h; exact ⟨⟨2, by omega⟩, by simp⟩)

/-- Helper: `n = 2` is `FO[<, Bit]`-definable in any context `k`. -/
theorem foEq2_def {k : Nat} : FOArithDef (k := k) (fun n _ => n = 2) :=
  (foGe2_def.and foGe3_def.not).ofIff (fun _ _ _ => by dsimp only; omega)

/-- Definability of `bitLen n` inside `FO[<, Bit]` for all `n ≥ 3`. -/
theorem foBitLen_def {k : Nat} (bl : Fin k) :
    FOArithDef (fun n env => 3 ≤ n → (env bl).val = bitLen n) := by
  let L1 : Fin (k + 1) := Fin.last k
  let m2 : Fin (k + 2) := Fin.last (k + 1)
  let L2 : Fin (k + 2) := L1.castSucc
  let j3 : Fin (k + 3) := Fin.last (k + 2)
  let hAll1 := ((foLe_def j3 L2.castSucc).imp (FODef.bit m2.castSucc j3)).all
  let bl2 : Fin (k + 2) := bl.castSucc.castSucc
  let s3 : Fin (k + 3) := Fin.last (k + 2)
  have hPlus2 := ((foSucc_def L2.castSucc s3).and (foSucc_def s3 bl2.castSucc)).ex
  have hBody := ((foMax_def m2).and
    ((hAll1.and hPlus2).or (hAll1.not.and (foSucc_def L2 bl2)))).ex
  refine (foGe3_def.imp ((foLog2Pred_def L1).and hBody).ex).ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · intro himp hn3
    rcases himp hn3 with ⟨l, hl, m, hm, hbr⟩
    simp only [L1, m2, L2, bl2, snocEnv_finLast, snocEnv_castSucc] at hl hm hbr
    have hmeq : m.val = n - 1 := by omega
    rw [bitLen_eq_log2_pred (by omega), ← hl]
    rcases hbr with ⟨hall, s, hs1, hs2⟩ | ⟨hnot, hsc⟩
    · simp only [s3, snocEnv_finLast] at hs1 hs2
      have hall' : ∀ j ≤ l.val, bitPred (n - 1) j = true := fun j hj => by
        have h1 := hall ⟨j, Nat.lt_of_le_of_lt hj l.isLt⟩
        simp only [j3, snocEnv_finLast] at h1
        rw [← hmeq]; exact h1 hj
      split; · omega
      · rename_i hneg; exact absurd hall' hneg
    · have hnot' : ¬ ∀ j ≤ l.val, bitPred (n - 1) j = true := fun hall => hnot (fun j hj => by
        simp only [j3, snocEnv_finLast] at hj ⊢
        rw [hmeq]; exact hall j.val hj)
      split; · rename_i hpos; exact absurd hpos hnot'
      · omega
  · intro hbl hn3
    have ⟨hL1, _, hblLt, _⟩ := ge3_log2_bounds hn3
    have ⟨_, _, hL1n⟩ := log2_pred_bounds (n := n) (by omega)
    refine ⟨⟨Nat.log2 (n - 1), by omega⟩, by simp [L1], ⟨n - 1, by omega⟩, by simp [m2]; omega, ?_⟩
    have hblEq := hbl hn3
    rw [bitLen_eq_log2_pred (by omega)] at hblEq
    by_cases hall : ∀ j ≤ Nat.log2 (n - 1), bitPred (n - 1) j = true
    · left; refine ⟨fun j hj => ?_, ⟨Nat.log2 (n - 1) + 1, by omega⟩, by simp [L2, L1, s3], ?_⟩
      · simp only [j3, L2, L1, m2, snocEnv_finLast, snocEnv_castSucc] at hj ⊢; exact hall j.val hj
      · simp only [s3, bl2, snocEnv_finLast, snocEnv_castSucc]; rw [hblEq]; split; · rfl
        · rename_i hneg; exact absurd hall hneg
    · right; refine ⟨fun h => hall (fun j hj => by
        have h1 := h ⟨j, by omega⟩
        simp only [j3, L2, L1, m2, snocEnv_finLast, snocEnv_castSucc] at h1; exact h1 hj), ?_⟩
      simp only [L2, L1, bl2, snocEnv_finLast, snocEnv_castSucc]; rw [hblEq]; split
      · rename_i hpos; exact absurd hpos hall
      · rfl

/-- Definability of `bitPred n (env p).val = true` inside `FO[<, Bit]` for all `n ≥ 1`. -/
theorem foBitN_def {k : Nat} (p : Fin k) :
    FOArithDef (fun n env => bitPred n (env p).val = true) := by
  let m1 : Fin (k + 1) := Fin.last k
  let p1 : Fin (k + 1) := p.castSucc
  let j2 : Fin (k + 2) := Fin.last (k + 1)
  have hAllLow := ((FODef.lt j2 p1.castSucc).imp (FODef.bit m1.castSucc j2)).all
  have hBody := (foMax_def m1).and
    (((FODef.bit m1 p1).and hAllLow.not).or ((FODef.bit m1 p1).not.and hAllLow))
  refine hBody.ex.ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨m, hm, hbr⟩
    simp only [m1, p1, snocEnv_finLast, snocEnv_castSucc] at hm hbr
    have hbp : bitPred n (env p).val = bitPred (m.val + 1) (env p).val := congrArg (fun x => bitPred x _) hm.symm
    rw [hbp, bitPred_succ_iff]
    rcases hbr with ⟨hb, hnot⟩ | ⟨hnb, hall⟩
    · left; refine ⟨hb, fun hall => hnot (fun j hj => ?_)⟩
      simp only [j2, snocEnv_finLast] at hj ⊢; exact hall j.val hj
    · right
      refine ⟨by cases h : bitPred m.val (env p).val with | false => rfl | true => exact absurd h hnb, fun j hj => ?_⟩
      have h1 := hall ⟨j, Nat.lt_trans hj (env p).isLt⟩
      simp only [j2, snocEnv_finLast] at h1; exact h1 hj
  · intro hbn
    have hn1 : 1 ≤ n := by have := (env p).isLt; omega
    refine ⟨⟨n - 1, by omega⟩, by simp [m1]; omega, ?_⟩
    have hsucc : bitPred ((n - 1) + 1) (env p).val = true := by rw [Nat.sub_add_cancel hn1]; exact hbn
    rcases (bitPred_succ_iff (n - 1) (env p).val).mp hsucc with ⟨hb, hnot⟩ | ⟨hnb, hall⟩
    · left; refine ⟨by simpa [m1, p1] using hb, fun h => hnot (fun j hj => by
        have h1 := h ⟨j, Nat.lt_trans hj (env p).isLt⟩
        simp only [j2, p1, m1, snocEnv_finLast, snocEnv_castSucc] at h1; exact h1 hj)⟩
    · right; refine ⟨by simp [m1, p1, hnb], fun j hj => ?_⟩
      simp only [j2, p1, m1, snocEnv_finLast, snocEnv_castSucc] at hj ⊢; exact hall j.val hj

/-- Exact finite sum of `m` `Nat` entries. -/
def finNatSum : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finNatSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Chunked sum definability: for `3 ≤ n`, `l = Nat.log2 (n - 1)`, and every `vs i ≤ l`,
the conjunctive relation `3 ≤ n ∧ l = Nat.log2 (n - 1) ∧ (∀ i, vs i ≤ l) ∧
finNatSum vs = q * l + r ∧ r < l` is definable in `FO[<, Bit]`. -/
theorem foSumBounded_def : ∀ {k m : Nat} (vs : Fin m → Fin k) (l r : Fin k) (q : Nat),
    FOArithDef (fun n env =>
      3 ≤ n ∧ (env l).val = Nat.log2 (n - 1) ∧ (∀ i, (env (vs i)).val ≤ (env l).val) ∧
      finNatSum (fun i => (env (vs i)).val) = q * (env l).val + (env r).val ∧
      (env r).val < (env l).val)
  | k, 0, _, l, r, q => by
      have hBase := foGe3_def.and ((foLog2Pred_def l).and ((foZero_def r).and (FODef.lt r l)))
      have hForm : FOArithDef (k := k) (fun n env =>
          3 ≤ n ∧ (env l).val = Nat.log2 (n - 1) ∧ q = 0 ∧ (env r).val = 0 ∧ (env r).val < (env l).val) :=
        if hq : q = 0 then hBase.ofIff (fun _ _ _ => by simp [hq])
        else FODef.false.ofIff (fun _ _ _ => by simp [hq])
      refine hForm.ofIff (fun n _ env => ?_)
      dsimp only [finNatSum]; constructor
      · rintro ⟨hn3, hl, rfl, hr0, hrl⟩
        exact ⟨hn3, hl, fun i => Fin.elim0 i, by simp [hr0], hrl⟩
      · rintro ⟨hn3, hl, _, hsum, hrl⟩
        have hLpos : 1 ≤ (env l).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
        have hq0 : q = 0 := by
          cases q with | zero => rfl | succ q' => rw [Nat.succ_mul] at hsum; omega
        exact ⟨hn3, hl, hq0, by rw [hq0, Nat.zero_mul, Nat.zero_add] at hsum; omega, hrl⟩
  | k, m + 1, vs, l, r, q => by
      let rp : Fin (k + 1) := Fin.last k
      let vsInit : Fin m → Fin (k + 1) := fun i => (vs i.castSucc).castSucc
      let vLast : Fin (k + 1) := (vs (Fin.last m)).castSucc
      let l1 : Fin (k + 1) := l.castSucc; let r1 : Fin (k + 1) := r.castSucc
      have hNoCarry := (foSumBounded_def vsInit l1 rp q).and
        ((foLe_def vLast l1).and ((foPlus_def rp vLast r1).and (FODef.lt r1 l1)))
      have hCarry : FOArithDef (k := k + 1) (fun n env =>
          0 < q ∧
          (3 ≤ n ∧ (env l1).val = Nat.log2 (n - 1) ∧ (∀ i, (env (vsInit i)).val ≤ (env l1).val) ∧
            finNatSum (fun i => (env (vsInit i)).val) = (q - 1) * (env l1).val + (env rp).val ∧
            (env rp).val < (env l1).val) ∧
          (env vLast).val ≤ (env l1).val ∧
          (∃ s : Fin n, (env rp).val + (env vLast).val = s.val ∧ (env l1).val + (env r1).val = s.val) ∧
          (env r1).val < (env l1).val) :=
        if hqp : 0 < q then
          let s2 : Fin (k + 2) := Fin.last (k + 1)
          have hExS := ((foPlus_def rp.castSucc vLast.castSucc s2).and
            (foPlus_def l1.castSucc r1.castSucc s2)).ex
          ((foSumBounded_def vsInit l1 rp (q - 1)).and
            ((foLe_def vLast l1).and (hExS.and (FODef.lt r1 l1)))).ofIff (fun _ _ _ => by
              simp [s2, hqp])
        else FODef.false.ofIff (fun _ _ _ => by simp [hqp])
      refine (hNoCarry.or hCarry).ex.ofIff (fun n _ env => ?_)
      have hAllMerge : (∀ i : Fin m, (env (vs i.castSucc)).val ≤ (env l).val) →
          (env (vs (Fin.last m))).val ≤ (env l).val → ∀ i : Fin (m + 1), (env (vs i)).val ≤ (env l).val :=
        fun hall hvle i => by
          by_cases hi : i.val < m
          · have h1 := hall ⟨i.val, hi⟩; rwa [show (⟨i.val, hi⟩ : Fin m).castSucc = i from Fin.ext rfl] at h1
          · rwa [show i = Fin.last m from Fin.ext (by simp [Fin.last]; have := i.isLt; omega)]
      have hDivEq : ∀ (q1 r1 q2 r2 L : Nat), 0 < L → r1 < L → r2 < L → q1 * L + r1 = q2 * L + r2 → q1 = q2 :=
        fun q1 r1 q2 r2 L hL hr1 hr2 h => by
          have hdiv := congrArg (· / L) h
          rwa [Nat.add_comm (q1 * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr1, Nat.zero_add,
            Nat.add_comm (q2 * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr2, Nat.zero_add] at hdiv
      dsimp only [finNatSum]; constructor
      · rintro ⟨rpv, hbr⟩
        rcases hbr with ⟨⟨hn3, hl, hall, hsum, hrpL⟩, hvle, hpl, hrl⟩ |
          ⟨hqp, ⟨hn3, hl, hall, hsum, hrpL⟩, hvle, ⟨sv, hs1, hs2⟩, hrl⟩
        · simp only [vsInit, vLast, l1, r1, rp, snocEnv_finLast, snocEnv_castSucc] at hl hall hsum hrpL hvle hpl hrl
          exact ⟨hn3, hl, hAllMerge hall hvle, by rw [hsum, ← hpl, Nat.add_assoc], hrl⟩
        · simp only [vsInit, vLast, l1, r1, rp, snocEnv_finLast, snocEnv_castSucc] at hl hall hsum hrpL hvle hs1 hs2 hrl
          have hqmul : q * (env l).val = (q - 1) * (env l).val + (env l).val := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          exact ⟨hn3, hl, hAllMerge hall hvle, by rw [hsum]; omega, hrl⟩
      · rintro ⟨hn3, hl, hall, hsum, hrl⟩
        have ⟨hL1, h2L, _, _⟩ := ge3_log2_bounds hn3
        rw [← hl] at hL1 h2L
        let Sprev := finNatSum (fun i : Fin m => (env (vs i.castSucc)).val)
        let qPrev := Sprev / (env l).val; let rPrev := Sprev % (env l).val
        have hrPrev_lt : rPrev < (env l).val := Nat.mod_lt Sprev (by omega)
        have hSprev_eq : Sprev = qPrev * (env l).val + rPrev := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod Sprev (env l).val).symm
        have hvle : (env (vs (Fin.last m))).val ≤ (env l).val := hall (Fin.last m)
        refine ⟨⟨rPrev, Nat.lt_trans hrPrev_lt (env l).isLt⟩, ?_⟩
        by_cases hlt : rPrev + (env (vs (Fin.last m))).val < (env l).val
        · have hqeq : qPrev = q := hDivEq qPrev (rPrev + (env (vs (Fin.last m))).val) q (env r).val (env l).val
            (by omega) hlt hrl (by dsimp only [Sprev] at hSprev_eq; omega)
          left; refine ⟨⟨hn3, by simpa [l1] using hl, fun i => by simpa [vsInit, l1] using hall i.castSucc,
            by simpa [vsInit, l1, rp, hqeq] using hSprev_eq, by simpa [rp, l1] using hrPrev_lt⟩,
            by simpa [vLast, l1] using hvle, ?_, by simpa [r1, l1] using hrl⟩
          simp only [rp, vLast, r1, snocEnv_finLast, snocEnv_castSucc]
          dsimp only [Sprev] at hSprev_eq; rw [hSprev_eq, hqeq] at hsum; omega
        · have hqeq : qPrev + 1 = q := hDivEq (qPrev + 1) (rPrev + (env (vs (Fin.last m))).val - (env l).val)
            q (env r).val (env l).val (by omega) (by omega) hrl
            (by dsimp only [Sprev] at hSprev_eq; rw [Nat.add_mul, Nat.one_mul]; omega)
          right; refine ⟨hqeq ▸ Nat.zero_lt_succ qPrev,
            ⟨hn3, by simpa [l1] using hl, fun i => by simpa [vsInit, l1] using hall i.castSucc,
             by simpa [vsInit, l1, rp,
               show q - 1 = qPrev by rw [← hqeq]; exact Nat.add_sub_cancel qPrev 1] using hSprev_eq,
             by simpa [rp, l1] using hrPrev_lt⟩,
            by simpa [vLast, l1] using hvle,
            ⟨⟨rPrev + (env (vs (Fin.last m))).val, by omega⟩, by simp [rp, vLast], ?_⟩,
            by simpa [r1, l1] using hrl⟩
          simp only [l1, r1, snocEnv_castSucc]
          dsimp only [Sprev] at hSprev_eq; rw [hSprev_eq, ← hqeq, Nat.add_mul, Nat.one_mul] at hsum; omega

/-- Finite truth-table definability on `n = 2` for any Boolean predicate `P : (Fin k → Fin 2) → Bool`. -/
theorem fo_finite_n2 {k : Nat} (P : (Fin k → Fin 2) → Bool) :
    FOArithDef (k := k) (fun n env =>
      n = 2 ∧ P (fun i => ⟨(env i).val % 2, Nat.mod_lt _ (by decide)⟩) = true) := by
  have hRow : ∀ idx : Fin (2 ^ k), FOArithDef (k := k) (fun n env =>
      n = 2 ∧ (∀ i : Fin k, (env i).val = (decodeTuple (n := 2) (k := k) idx i).val) ∧
      P (decodeTuple (n := 2) (k := k) idx) = true) := fun idx =>
    if hp : P (decodeTuple (n := 2) (k := k) idx) = true then
      (foEq2_def.and (FODef.finAll _ (fun i => foConst_def i (decodeTuple (n := 2) (k := k) idx i).val))).ofIff
        (fun _ _ _ => by simp [hp])
    else FODef.false.ofIff (fun _ _ _ => by simp [hp])
  refine (FODef.finAny _ hRow).ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨idx, hn2, hall, hp⟩
    refine ⟨hn2, ?_⟩
    have heq : (fun i => (⟨(env i).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) =
        decodeTuple (n := 2) (k := k) idx := funext fun i => by
      apply Fin.ext; dsimp only; rw [hall i]
      exact Nat.mod_eq_of_lt (decodeTuple (n := 2) (k := k) idx i).isLt
    rwa [heq]
  · rintro ⟨hn2, hp⟩
    let tup : Fin k → Fin 2 := fun i => ⟨(env i).val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨encodeTuple tup, hn2, fun i => ?_, by rwa [decodeTuple_encodeTuple]⟩
    rw [decodeTuple_encodeTuple]; dsimp only [tup]
    exact (Nat.mod_eq_of_lt (by have := (env i).isLt; omega)).symm

/-- Counts how many indices `u < t` satisfy `P u = true`. -/
def countBoolPrefix (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countBoolPrefix P t + boolNat (P t)

private theorem countBoolPrefix_le (P : Nat → Bool) : ∀ t, countBoolPrefix P t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by unfold countBoolPrefix; have := countBoolPrefix_le P t; cases P t <;> simp [boolNat] <;> omega

private theorem popcountAux_le (x : Nat) : ∀ r, popcountAux x r ≤ r
  | 0 => Nat.le_refl 0
  | r + 1 => by unfold popcountAux; have := popcountAux_le x r; cases bitPred x r <;> simp [boolNat] <;> omega

/-- Signed head position of tape `r` at time `t` from right/left move traces `dr, dl`. -/
def traceHead (dr dl : Nat → Nat → Bool) (r t : Nat) : Int :=
  (countBoolPrefix (dr r) t : Int) - (countBoolPrefix (dl r) t : Int)

/-- Last-write tape lookup on tape `r` at cell `p` before step `t`. -/
def traceTapeBit (wr dr dl : Nat → Nat → Bool) (r : Nat) (p : Int) (t : Nat) : Prop :=
  ∃ t' < t, traceHead dr dl r t' = p ∧ wr r t' = true ∧
    ∀ t'', t' < t'' → t'' < t → traceHead dr dl r t'' ≠ p

private theorem traceTapeBit_succ (wr dr dl : Nat → Nat → Bool) (r : Nat) (p : Int) (u : Nat) :
    traceTapeBit wr dr dl r p (u + 1) ↔
      if p = traceHead dr dl r u then wr r u = true else traceTapeBit wr dr dl r p u := by
  by_cases hp : p = traceHead dr dl r u
  · simp only [hp, ↓reduceIte]; constructor
    · rintro ⟨t', ht', hh', hwr', hno⟩
      by_cases htu : t' = u
      · rw [htu] at hwr'; exact hwr'
      · exact absurd rfl (hno u (by omega) (Nat.lt_succ_self u))
    · intro hwr; exact ⟨u, Nat.lt_succ_self u, rfl, hwr, fun _ _ _ => by omega⟩
  · simp only [hp, ↓reduceIte]; constructor
    · rintro ⟨t', ht', hh', hwr', hno⟩
      have hne : t' ≠ u := fun heq => by rw [heq] at hh'; exact hp hh'.symm
      exact ⟨t', by omega, hh', hwr', fun t'' h1 h2 => hno t'' h1 (by omega)⟩
    · rintro ⟨t', ht', hh', hwr', hno⟩
      refine ⟨t', by omega, hh', hwr', fun t'' h1 h2 => ?_⟩
      by_cases htu : t'' = u
      · rw [htu]; exact fun heq => hp heq.symm
      · exact hno t'' h1 (by omega)

/-- Trace soundness & completeness for a `DlogtimeMachine`: a machine `M` accepts `(n, args)`
at `T = M.timeBound n` iff there exist state/write/right/left traces matching local transitions,
head-difference positions, and last-write tape lookups. -/
theorem dlogtime_trace_iff {k : Nat} (M : DlogtimeMachine k) (n : Nat) (args : Fin k → Fin n) :
    let T := M.timeBound n
    let R := M.numTapes
    M.eval n args = true ↔
      ∃ (st : Nat → Nat) (wr dr dl : Nat → Nat → Bool),
        st 0 = M.initState ∧
        (∀ u ≤ T, st u < M.numStates) ∧
        (∀ r < R, ∀ u < T, ¬ (dr r u = true ∧ dl r u = true)) ∧
        (∀ u < T,
          (M.halt (st u) = true →
            st (u + 1) = st u ∧
            ∀ r < R, (wr r u = true ↔ traceTapeBit wr dr dl r (traceHead dr dl r u) u) ∧
              dr r u = false ∧ dl r u = false) ∧
          (M.halt (st u) = false →
            ∃ (sc : Nat → Bool) (qb : Bool),
              (∀ r < R, sc r = true ↔ traceTapeBit wr dr dl r (traceHead dr dl r u) u) ∧
              (qb = true ↔
                match M.queryOf (st u) with
                | .none => False
                | .argAtTape t a =>
                    ∃ idx < bitLen n,
                      (∀ p < bitLen n, bitPred idx p = true ↔ traceTapeBit wr dr dl t (p : Int) u) ∧
                      bitPred (args a).val idx = true
                | .argAtHead t a =>
                    ∃ p < bitLen n, traceHead dr dl t u = (p : Int) ∧ bitPred (args a).val p = true
                | .lenAtHead t =>
                    ∃ p < bitLen n, traceHead dr dl t u = (p : Int) ∧ bitPred n p = true
                | .headLtBitLen t =>
                    ∃ p < bitLen n, traceHead dr dl t u = (p : Int)) ∧
              let res := M.step (st u) sc qb
              st (u + 1) = res.1 ∧
              ∀ r < R, wr r u = res.2.1 r ∧
                dr r u = decide (res.2.2 r = .right) ∧ dl r u = decide (res.2.2 r = .left))) ∧
        M.accept (st T) = true := by
  intro T R
  let cfg : Nat → DlogtimeConfig := fun u => M.runSteps n args u M.initConfig
  have hcfgStep : ∀ u, cfg (u + 1) = M.stepConfig n args (cfg u) := by
    have hrun : ∀ u c, M.runSteps n args (u + 1) c = M.stepConfig n args (M.runSteps n args u c) := fun u => by
      induction u with
      | zero => intro _; rfl
      | succ u ih => intro c; exact ih (M.stepConfig n args c)
    exact fun u => hrun u M.initConfig
  have hcfgSt : ∀ u, (cfg u).state < M.numStates := fun u => by
    induction u with
    | zero => exact M.hInit
    | succ u ih =>
        rw [hcfgStep u]; unfold DlogtimeMachine.stepConfig
        split; · exact ih
        · exact M.hStepState _ _ _ ih
  have hQueryEquiv : ∀ (c : DlogtimeConfig) (q : Nat) (tBit : Nat → Int → Prop) (hInt : Nat → Int),
      (∀ r < R, ∀ p : Int, tBit r p ↔ c.tape r p = true) →
      (∀ r < R, hInt r = c.head r) → q < M.numStates →
      (evalQuery n args c (M.queryOf q) = true ↔
        match M.queryOf q with
        | .none => False
        | .argAtTape t a =>
            ∃ idx < bitLen n, (∀ p < bitLen n, bitPred idx p = true ↔ tBit t (p : Int)) ∧
              bitPred (args a).val idx = true
        | .argAtHead t a => ∃ p < bitLen n, hInt t = (p : Int) ∧ bitPred (args a).val p = true
        | .lenAtHead t => ∃ p < bitLen n, hInt t = (p : Int) ∧ bitPred n p = true
        | .headLtBitLen t => ∃ p < bitLen n, hInt t = (p : Int)) := by
    intro c q tBit hInt htb hhd hq
    have hqt := M.hQueryTape q hq
    cases hqk : M.queryOf q with
    | none => simp [evalQuery]
    | argAtTape t a =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt; dsimp only [evalQuery, readTapeUnsigned]
        constructor
        · intro hb
          have hlt : bitsVal (fun p => c.tape t (p : Int)) (bitLen n) < bitLen n := by
            by_cases h : bitsVal (fun p => c.tape t (p : Int)) (bitLen n) < bitLen n; · exact h
            · have hlt2 : (args a).val < 2 ^ bitLen n := Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n)
              have hge : bitLen n ≤ bitsVal (fun p => c.tape t (p : Int)) (bitLen n) := by omega
              rw [bitPred_eq_false_of_lt_pow hlt2 hge] at hb; exact absurd hb (by decide)
          refine ⟨bitsVal (fun p => c.tape t (p : Int)) (bitLen n), hlt, fun p hp => ?_, hb⟩
          rw [bitPred_bitsVal hp]; exact (htb t hqt (p : Int)).symm
        · rintro ⟨idx, hidx, hall, hb⟩
          have hEq : bitsVal (fun p => c.tape t (p : Int)) (bitLen n) = idx := by
            have hi2 : idx < 2 ^ bitLen n := Nat.lt_trans hidx (nat_lt_two_pow_self (bitLen n))
            rw [← bitsVal_bitPred_eq hi2]
            have hc : ∀ r ≤ bitLen n,
                bitsVal (fun p => c.tape t (p : Int)) r = bitsVal (bitPred idx) r := fun r hr => by
              induction r with
              | zero => rfl
              | succ r ih =>
                  unfold bitsVal; rw [ih (by omega)]
                  have hiff := (hall r (by omega)).trans (htb t hqt (r : Int))
                  cases hb1 : c.tape t (r : Int) <;> cases hb2 : bitPred idx r <;> simp_all
            exact hc (bitLen n) (Nat.le_refl _)
          rwa [hEq]
    | argAtHead t a =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt; dsimp only [evalQuery]; rw [← hhd t hqt]
        constructor
        · intro hb; split at hb
          · rename_i hge
            have hlt : (hInt t).toNat < bitLen n := by
              by_cases h : (hInt t).toNat < bitLen n; · exact h
              · have hlt2 : (args a).val < 2 ^ bitLen n := Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n)
                have hge2 : bitLen n ≤ (hInt t).toNat := by omega
                rw [bitPred_eq_false_of_lt_pow hlt2 hge2] at hb; exact absurd hb (by decide)
            exact ⟨(hInt t).toNat, hlt, by omega, hb⟩
          · exact absurd hb (by decide)
        · rintro ⟨p, _, hp, hb⟩; rw [hp]; simp [hb]
    | lenAtHead t =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt; dsimp only [evalQuery]; rw [← hhd t hqt]
        constructor
        · intro hb; split at hb
          · rename_i hge
            have hlt : (hInt t).toNat < bitLen n := by
              by_cases h : (hInt t).toNat < bitLen n; · exact h
              · have hge2 : bitLen n ≤ (hInt t).toNat := by omega
                rw [bitPred_eq_false_of_lt_pow (lt_two_pow_bitLen n) hge2] at hb
                exact absurd hb (by decide)
            exact ⟨(hInt t).toNat, hlt, by omega, hb⟩
          · exact absurd hb (by decide)
        · rintro ⟨p, _, hp, hb⟩; rw [hp]; simp [hb]
    | headLtBitLen t =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt; dsimp only [evalQuery]; rw [← hhd t hqt]
        simp only [decide_eq_true_iff]; constructor
        · rintro ⟨hge, hlt⟩; exact ⟨(hInt t).toNat, hlt, by omega⟩
        · rintro ⟨p, hlt, hp⟩; rw [hp]; exact ⟨by omega, by simpa using hlt⟩
  constructor
  · intro heval
    let stepRes : Nat → Nat × (Nat → Bool) × (Nat → Dir) := fun u =>
      M.step (cfg u).state (fun r => (cfg u).tape r ((cfg u).head r))
        (evalQuery n args (cfg u) (M.queryOf (cfg u).state))
    let st : Nat → Nat := fun u => (cfg u).state
    let wr : Nat → Nat → Bool := fun r u =>
      if M.halt (cfg u).state then (cfg u).tape r ((cfg u).head r) else (stepRes u).2.1 r
    let dr : Nat → Nat → Bool := fun r u =>
      if M.halt (cfg u).state then false else decide ((stepRes u).2.2 r = .right)
    let dl : Nat → Nat → Bool := fun r u =>
      if M.halt (cfg u).state then false else decide ((stepRes u).2.2 r = .left)
    have hHead : ∀ u r, traceHead dr dl r u = (cfg u).head r := by
      intro u; induction u with
      | zero => intro r; rfl
      | succ u ih =>
          intro r; rw [hcfgStep u]; unfold traceHead countBoolPrefix DlogtimeMachine.stepConfig
          have h1 : (countBoolPrefix (dr r) u : Int) - (countBoolPrefix (dl r) u : Int) = (cfg u).head r := ih r
          cases hh : M.halt (cfg u).state
          · have hdr : dr r u = decide ((stepRes u).2.2 r = .right) := by
              dsimp only [dr]; simp only [hh, Bool.false_eq_true, ↓reduceIte]
            have hdl : dl r u = decide ((stepRes u).2.2 r = .left) := by
              dsimp only [dl]; simp only [hh, Bool.false_eq_true, ↓reduceIte]
            rw [hdr, hdl]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases hd : (stepRes u).2.2 r <;> simp [moveHead, boolNat] <;> omega
          · have hdr : dr r u = false := by dsimp only [dr]; simp only [hh, ↓reduceIte]
            have hdl : dl r u = false := by dsimp only [dl]; simp only [hh, ↓reduceIte]
            rw [hdr, hdl]; simp only [↓reduceIte, boolNat]; exact h1
    have hTape : ∀ u r p, traceTapeBit wr dr dl r p u ↔ (cfg u).tape r p = true := by
      intro u; induction u with
      | zero => intro r p; simp [traceTapeBit, cfg, DlogtimeMachine.runSteps, DlogtimeMachine.initConfig]
      | succ u ih =>
          intro r p; rw [hcfgStep u]
          have hStepTape : (M.stepConfig n args (cfg u)).tape r p =
              if p = (cfg u).head r then wr r u else (cfg u).tape r p := by
            unfold DlogtimeMachine.stepConfig; dsimp only [wr]
            cases hh : M.halt (cfg u).state
            · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            · simp only [↓reduceIte]; by_cases hp : p = (cfg u).head r <;> simp [hp]
          rw [hStepTape, traceTapeBit_succ, hHead u r]; by_cases hp : p = (cfg u).head r
          · simp [hp]
          · simp [hp, ih r p]
    refine ⟨st, wr, dr, dl, rfl, fun u _ => hcfgSt u, fun r _ u _ ⟨h1, h2⟩ => ?_, fun u _ => ?_, heval⟩
    · dsimp only [dr, dl] at h1 h2
      cases hh : M.halt (cfg u).state <;> simp only [hh, ↓reduceIte] at h1 h2
      · rw [of_decide_eq_true h1] at h2; exact absurd h2 (by decide)
      · exact absurd h1 (by decide)
    · constructor
      · intro hh; dsimp only [st] at hh
        refine ⟨by dsimp only [st]; rw [hcfgStep u]; unfold DlogtimeMachine.stepConfig; simp only [hh, ↓reduceIte],
          fun r _ => ⟨?_, by dsimp only [dr]; simp only [hh, ↓reduceIte],
            by dsimp only [dl]; simp only [hh, ↓reduceIte]⟩⟩
        rw [hHead u r, hTape u r ((cfg u).head r)]; dsimp only [wr]; simp only [hh, ↓reduceIte]
      · intro hh; dsimp only [st] at hh
        refine ⟨fun r => (cfg u).tape r ((cfg u).head r),
          evalQuery n args (cfg u) (M.queryOf (cfg u).state),
          fun r _ => by rw [hHead u r, hTape u r ((cfg u).head r)],
          hQueryEquiv (cfg u) (cfg u).state (fun r p => traceTapeBit wr dr dl r p u)
            (fun r => traceHead dr dl r u) (fun r _ p => hTape u r p) (fun r _ => hHead u r) (hcfgSt u),
          by dsimp only [st]; rw [hcfgStep u]; unfold DlogtimeMachine.stepConfig
             simp only [hh, Bool.false_eq_true, ↓reduceIte],
          fun r _ => by dsimp only [wr, dr, dl]; simp only [hh, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨st, wr, dr, dl, hst0, hstLt, hdisj, hstep, hacc⟩
    have hInv : ∀ u ≤ T,
        st u = (cfg u).state ∧
        (∀ r < R, traceHead dr dl r u = (cfg u).head r) ∧
        (∀ r < R, ∀ p : Int, traceTapeBit wr dr dl r p u ↔ (cfg u).tape r p = true) := by
      intro u; induction u with
      | zero =>
          intro _; refine ⟨hst0, fun _ _ => rfl, fun r _ p => by
            simp [traceTapeBit, cfg, DlogtimeMachine.runSteps, DlogtimeMachine.initConfig]⟩
      | succ u ih =>
          intro hu
          have ⟨hsu, hhu, htu⟩ := ih (by omega)
          have hstU := hstep u (by omega)
          rw [hcfgStep u]
          cases hh : M.halt (st u)
          · rcases hstU.2 hh with ⟨sc, qb, hsc, hqb, hst1, htr1⟩
            have hqEq : qb = evalQuery n args (cfg u) (M.queryOf (cfg u).state) := by
              have hq1 := hQueryEquiv (cfg u) (cfg u).state (fun r p => traceTapeBit wr dr dl r p u)
                (fun r => traceHead dr dl r u) htu hhu (hcfgSt u)
              have hstEq : (cfg u).state = st u := hsu.symm
              rw [hstEq] at hq1 ⊢
              cases hqbv : qb <;> cases hqv : evalQuery n args (cfg u) (M.queryOf (st u))
              · rfl
              · have := hqb.mpr (hq1.mp hqv); rw [hqbv] at this; exact absurd this (by decide)
              · have := hq1.mpr (hqb.mp hqbv); rw [hqv] at this; exact absurd this (by decide)
              · rfl
            have hscEq : ∀ r < R, sc r = (cfg u).tape r ((cfg u).head r) := fun r hr => by
              have h1 : sc r = true ↔ (cfg u).tape r ((cfg u).head r) = true :=
                (hsc r hr).trans (by rw [hhu r hr]; exact htu r hr ((cfg u).head r))
              cases hb1 : sc r <;> cases hb2 : (cfg u).tape r ((cfg u).head r)
              · rfl
              · exact absurd (h1.mpr hb2) (by rw [hb1]; decide)
              · exact absurd (h1.mp hb1) (by rw [hb2]; decide)
              · rfl
            have hloc := M.hStepLocal (st u) sc (fun r => (cfg u).tape r ((cfg u).head r)) qb (hstLt u (by omega)) hscEq
            unfold DlogtimeMachine.stepConfig; rw [← hsu, hh]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [hst1, hloc.1, hqEq, hsu], fun r hr => ?_, fun r hr p => ?_⟩
            · have ⟨_, hdr, hdl⟩ := htr1 r hr
              have ⟨_, hdir⟩ := hloc.2 r hr
              unfold traceHead countBoolPrefix
              have hhr : (countBoolPrefix (dr r) u : Int) - (countBoolPrefix (dl r) u : Int) =
                  (cfg u).head r := hhu r hr
              rw [hdr, hdl, hdir, hqEq, hsu]
              cases (M.step (cfg u).state (fun t => (cfg u).tape t ((cfg u).head t))
                (evalQuery n args (cfg u) (M.queryOf (cfg u).state))).2.2 r <;>
                simp [moveHead, boolNat] <;> omega
            · have ⟨hwr, _, _⟩ := htr1 r hr; have ⟨hwrEq, _⟩ := hloc.2 r hr
              rw [traceTapeBit_succ, hhu r hr]
              by_cases hp : p = (cfg u).head r
              · simp only [hp, ↓reduceIte]; rw [show (M.step (st u) (fun t => (cfg u).tape t ((cfg u).head t))
                  (evalQuery n args (cfg u) (M.queryOf (st u)))).2.1 r = wr r u by rw [hwr, hwrEq, hqEq, hsu]]
              · simp only [hp, ↓reduceIte, htu r hr p]
          · rcases hstU.1 hh with ⟨hst1, htr1⟩
            unfold DlogtimeMachine.stepConfig; rw [← hsu, hh]; simp only [↓reduceIte]
            refine ⟨by rw [hst1, hsu], fun r hr => ?_, fun r hr p => ?_⟩
            · have ⟨_, hdr, hdl⟩ := htr1 r hr
              unfold traceHead countBoolPrefix; rw [hdr, hdl]; simp only [boolNat]; exact hhu r hr
            · have ⟨hwr, _, _⟩ := htr1 r hr; rw [traceTapeBit_succ]
              by_cases hp : p = traceHead dr dl r u
              · simp only [hp, ↓reduceIte]; exact hwr.trans (by rw [← hp]; exact htu r hr p)
              · simp only [hp, ↓reduceIte]; exact htu r hr p
    unfold DlogtimeMachine.eval; rw [← (hInv T (Nat.le_refl T)).1]; exact hacc

private def envSt {C B m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (stVar : Fin C → Fin B → Fin m) (u : Nat) : Nat :=
  let L := (env lVar).val
  if L = 0 then 0
  else if hb : u / L < C then
    bitsVal (fun j => if hj : j < B then bitPred (env (stVar ⟨u / L, hb⟩ ⟨j, hj⟩)).val (u % L) else false) B
  else 0

private def envTr {C R m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (trVar : Fin C → Fin R → Fin m) (r u : Nat) : Bool :=
  let L := (env lVar).val
  if L = 0 then false
  else if hr : r < R then
    if hb : u / L < C then bitPred (env (trVar ⟨u / L, hb⟩ ⟨r, hr⟩)).val (u % L) else false
  else false

private theorem envSt_chunk {C B m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (stVar : Fin C → Fin B → Fin m) (b : Fin C) (off : Nat) (hoff : off < (env lVar).val) :
    envSt env lVar stVar (b.val * (env lVar).val + off) =
      bitsVal (fun j => if hj : j < B then bitPred (env (stVar b ⟨j, hj⟩)).val off else false) B := by
  have hLpos : 0 < (env lVar).val := Nat.lt_of_le_of_lt (Nat.zero_le off) hoff
  have hdiv : (b.val * (env lVar).val + off) / (env lVar).val = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hoff, Nat.zero_add]
  have hmod : (b.val * (env lVar).val + off) % (env lVar).val = off := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  unfold envSt
  simp only [show (env lVar).val ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, hdiv, hmod, b.isLt, Fin.eta]

private theorem envTr_chunk {C R m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (trVar : Fin C → Fin R → Fin m) (r : Fin R) (b : Fin C) (off : Nat) (hoff : off < (env lVar).val) :
    envTr env lVar trVar r.val (b.val * (env lVar).val + off) = bitPred (env (trVar b r)).val off := by
  have hLpos : 0 < (env lVar).val := Nat.lt_of_le_of_lt (Nat.zero_le off) hoff
  have hdiv : (b.val * (env lVar).val + off) / (env lVar).val = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hoff, Nat.zero_add]
  have hmod : (b.val * (env lVar).val + off) % (env lVar).val = off := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  unfold envTr
  simp only [show (env lVar).val ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, hdiv, hmod, r.isLt, b.isLt, Fin.eta]

private theorem countBoolPrefix_envTr {C R m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (trVar : Fin C → Fin R → Fin m) (r : Fin R) (_hL : 1 ≤ (env lVar).val) :
    ∀ (b : Nat) (hb : b < C) (off : Nat), off ≤ (env lVar).val →
      countBoolPrefix (envTr env lVar trVar r.val) (b * (env lVar).val + off) =
      finNatSum (m := b + 1) (fun j =>
        if hj : j.val < b then popcountAux (env (trVar ⟨j.val, Nat.lt_trans hj hb⟩ r)).val (env lVar).val
        else popcountAux (env (trVar ⟨b, hb⟩ r)).val off) := by
  let L := (env lVar).val
  have hBlock : ∀ (b : Nat) (hb : b < C) (off : Nat), off ≤ L →
      countBoolPrefix (envTr env lVar trVar r.val) (b * L + off) =
      countBoolPrefix (envTr env lVar trVar r.val) (b * L) +
      popcountAux (env (trVar ⟨b, hb⟩ r)).val off := fun b hb off hoff => by
    induction off with
    | zero => simp [popcountAux]
    | succ off ih =>
        rw [show b * L + (off + 1) = (b * L + off) + 1 by omega]
        conv_lhs => unfold countBoolPrefix
        conv_rhs => unfold popcountAux
        rw [ih (by omega), envTr_chunk env lVar trVar r ⟨b, hb⟩ off (by omega), Nat.add_assoc]
  intro b; induction b with
  | zero =>
      intro hb off hoff
      simp only [finNatSum, Nat.zero_add, Nat.zero_mul, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
      have := hBlock 0 hb off hoff; simpa [countBoolPrefix] using this
  | succ b ih =>
      intro hb off hoff
      have hcongr : ∀ {m' : Nat} (f g : Fin m' → Nat), (∀ i, f i = g i) → finNatSum f = finNatSum g := by
        intro m' f g hfg; induction m' with
        | zero => rfl | succ m' ih' => unfold finNatSum; rw [ih' _ _ (fun i => hfg i.castSucc), hfg _]
      have hsucc : ∀ {m' : Nat} (f : Fin (m' + 1) → Nat),
          finNatSum f = finNatSum (fun i => f i.castSucc) + f (Fin.last m') := fun _ => rfl
      rw [hBlock (b + 1) hb off hoff, show (b + 1) * L = b * L + L by rw [Nat.add_mul, Nat.one_mul]]
      rw [ih (by omega) L (Nat.le_refl L)]
      conv_rhs => rw [hsucc]
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]; congr 1
      conv_lhs => rw [hsucc]
      conv_rhs => rw [hsucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceDIte]
      congr 1; refine hcongr _ _ (fun j => ?_)
      have hj1 : j.val < b := j.isLt
      have hj2 : j.val < b + 1 := Nat.lt_succ_of_lt hj1
      simp only [hj1, hj2, ↓reduceDIte]

private theorem foPopPrefix_def {C R m : Nat} (trVar : Fin C → Fin R → Fin m)
    (lVar offVar remVar : Fin m) (r : Fin R) (b : Fin C) (q : Nat) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ (env offVar).val ≤ (env lVar).val ∧
      countBoolPrefix (envTr env lVar trVar r.val) (b.val * (env lVar).val + (env offVar).val) =
        q * (env lVar).val + (env remVar).val ∧
      (env remVar).val < (env lVar).val) := by
  let ext := m + (b.val + 1)
  let old : Fin m → Fin ext := fun i => ⟨i.val, by omega⟩
  let vs : Fin (b.val + 1) → Fin ext := fun j => ⟨m + j.val, by omega⟩
  have hPop : ∀ j : Fin (b.val + 1), FOArithDef (k := ext) (fun _ env =>
      if hj : j.val < b.val then
        (env (vs j)).val = popcountAux (env (old (trVar ⟨j.val, Nat.lt_trans hj b.isLt⟩ r))).val (env (old lVar)).val
      else (env (vs j)).val = popcountAux (env (old (trVar b r))).val (env (old offVar)).val) := fun j =>
    if hj : j.val < b.val then
      (foPopcount_def (old (trVar ⟨j.val, Nat.lt_trans hj b.isLt⟩ r)) (old lVar) (vs j)).ofIff
        (fun _ _ _ => by simp [hj])
    else (foPopcount_def (old (trVar b r)) (old offVar) (vs j)).ofIff (fun _ _ _ => by simp [hj])
  have hBody := (foLe_def (old offVar) (old lVar)).and
    ((FODef.finAll _ hPop).and (foSumBounded_def vs (old lVar) (old remVar) q))
  refine hBody.exTuple.ofIff (fun n _ env => ?_)
  have hold : ∀ (v : Fin (b.val + 1) → Fin n) (i : Fin m), appendEnv env v (old i) = env i := fun v i => by
    unfold appendEnv; simp [old, i.isLt]
  have hvs : ∀ (v : Fin (b.val + 1) → Fin n) (j : Fin (b.val + 1)), appendEnv env v (vs j) = v j := fun v j => by
    unfold appendEnv
    have hnot : ¬ (m + j.val < m) := by omega
    simp only [vs, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  dsimp only; constructor
  · rintro ⟨v, hoff, hpops, hn3, hl, _, hsum, hrem⟩
    simp only [hold, hvs] at hoff hpops hl hsum hrem
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    refine ⟨hn3, hl, hoff, ?_, hrem⟩
    rw [countBoolPrefix_envTr env lVar trVar r hL1 b.val b.isLt (env offVar).val hoff, ← hsum]
    have hcongr : ∀ {m' : Nat} (f g : Fin m' → Nat), (∀ i, f i = g i) → finNatSum f = finNatSum g := by
      intro m' f g hfg; induction m' with
      | zero => rfl | succ m' ih' => unfold finNatSum; rw [ih' _ _ (fun i => hfg i.castSucc), hfg _]
    refine hcongr _ _ (fun j => ?_)
    have hj := hpops j
    by_cases hlt : j.val < b.val
    · simp only [hlt, ↓reduceDIte] at hj ⊢; exact hj.symm
    · simp only [hlt, ↓reduceDIte] at hj ⊢; exact hj.symm
  · rintro ⟨hn3, hl, hoff, hcnt, hrem⟩
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    let vf : Fin (b.val + 1) → Fin n := fun j =>
      if hj : j.val < b.val then
        ⟨popcountAux (env (trVar ⟨j.val, Nat.lt_trans hj b.isLt⟩ r)).val (env lVar).val,
          Nat.lt_of_le_of_lt (popcountAux_le _ _) (env lVar).isLt⟩
      else ⟨popcountAux (env (trVar b r)).val (env offVar).val,
        Nat.lt_of_le_of_lt (Nat.le_trans (popcountAux_le _ _) hoff) (env lVar).isLt⟩
    refine ⟨vf, by simpa [hold] using hoff, fun j => ?_, hn3, by simpa [hold] using hl, fun j => ?_, ?_,
      by simpa [hold] using hrem⟩
    · simp only [hold, hvs, vf]; split <;> rfl
    · simp only [hold, hvs, vf]; split
      · exact popcountAux_le _ _
      · exact Nat.le_trans (popcountAux_le _ _) hoff
    · simp only [hold, hvs]
      rw [← hcnt, countBoolPrefix_envTr env lVar trVar r hL1 b.val b.isLt (env offVar).val hoff]
      have hcongr : ∀ {m' : Nat} (f g : Fin m' → Nat), (∀ i, f i = g i) → finNatSum f = finNatSum g := by
        intro m' f g hfg; induction m' with
        | zero => rfl | succ m' ih' => unfold finNatSum; rw [ih' _ _ (fun i => hfg i.castSucc), hfg _]
      refine hcongr _ _ (fun j => ?_); dsimp only [vf]; split <;> rfl

private theorem finNatSum_two (a b : Nat) : finNatSum (m := 2) (fun i => if i.val = 0 then a else b) = a + b := by
  simp [finNatSum]

private theorem appendEnv_old {n m r : Nat} (env : Fin m → Fin n) (v : Fin r → Fin n) (i : Fin m) :
    appendEnv env v ⟨i.val, by omega⟩ = env i := by unfold appendEnv; simp [i.isLt]

private theorem appendEnv_ext {n m r : Nat} (env : Fin m → Fin n) (v : Fin r → Fin n) (j : Fin r) :
    appendEnv env v ⟨m + j.val, by omega⟩ = v j := by
  unfold appendEnv; simp [show ¬ (m + j.val < m) by omega]

private theorem envTr_appendEnv {C R m r n : Nat} (env : Fin m → Fin n) (v : Fin r → Fin n)
    (lVar : Fin m) (tr : Fin C → Fin R → Fin m) :
    envTr (appendEnv env v) ⟨lVar.val, by omega⟩ (fun b t => ⟨(tr b t).val, by omega⟩) = envTr env lVar tr := by
  funext r' u; unfold envTr; simp

private theorem foHeadEq_def {C R m : Nat} (drVar dlVar : Fin C → Fin R → Fin m)
    (lVar off1 off2 : Fin m) (r : Fin R) (b1 b2 : Fin C) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧
      (env off1).val ≤ (env lVar).val ∧ (env off2).val ≤ (env lVar).val ∧
      traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        (b1.val * (env lVar).val + (env off1).val) =
      traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        (b2.val * (env lVar).val + (env off2).val)) := by
  let ext := m + 5
  let old : Fin m → Fin ext := fun i => ⟨i.val, by omega⟩
  let rR1 : Fin ext := ⟨m + 0, by omega⟩; let rL2 : Fin ext := ⟨m + 1, by omega⟩
  let rR2 : Fin ext := ⟨m + 2, by omega⟩; let rL1 : Fin ext := ⟨m + 3, by omega⟩
  let sV : Fin ext := ⟨m + 4, by omega⟩
  let drO : Fin C → Fin R → Fin ext := fun b t => old (drVar b t)
  let dlO : Fin C → Fin R → Fin ext := fun b t => old (dlVar b t)
  let p1 : Fin 2 → Fin ext := fun i => if i.val = 0 then rR1 else rL2
  let p2 : Fin 2 → Fin ext := fun i => if i.val = 0 then rR2 else rL1
  have hCase : ∀ (qR1 : Fin (b1.val + 2)) (qL2 : Fin (b2.val + 2)) (qR2 : Fin (b2.val + 2))
      (qL1 : Fin (b1.val + 2)) (c1 c2 : Fin 2), FOArithDef (k := ext) (fun n env =>
        qR1.val + qL2.val + c1.val = qR2.val + qL1.val + c2.val ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old off1)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) drO r.val) (b1.val * (env (old lVar)).val + (env (old off1)).val) =
            qR1.val * (env (old lVar)).val + (env rR1).val ∧ (env rR1).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old off2)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) dlO r.val) (b2.val * (env (old lVar)).val + (env (old off2)).val) =
            qL2.val * (env (old lVar)).val + (env rL2).val ∧ (env rL2).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old off2)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) drO r.val) (b2.val * (env (old lVar)).val + (env (old off2)).val) =
            qR2.val * (env (old lVar)).val + (env rR2).val ∧ (env rR2).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old off1)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) dlO r.val) (b1.val * (env (old lVar)).val + (env (old off1)).val) =
            qL1.val * (env (old lVar)).val + (env rL1).val ∧ (env rL1).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (∀ i, (env (p1 i)).val ≤ (env (old lVar)).val) ∧
          finNatSum (fun i => (env (p1 i)).val) = c1.val * (env (old lVar)).val + (env sV).val ∧
          (env sV).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (∀ i, (env (p2 i)).val ≤ (env (old lVar)).val) ∧
          finNatSum (fun i => (env (p2 i)).val) = c2.val * (env (old lVar)).val + (env sV).val ∧
          (env sV).val < (env (old lVar)).val)) := fun qR1 qL2 qR2 qL1 c1 c2 =>
    if heq : qR1.val + qL2.val + c1.val = qR2.val + qL1.val + c2.val then
      ((foPopPrefix_def drO (old lVar) (old off1) rR1 r b1 qR1.val).and
        ((foPopPrefix_def dlO (old lVar) (old off2) rL2 r b2 qL2.val).and
          ((foPopPrefix_def drO (old lVar) (old off2) rR2 r b2 qR2.val).and
            ((foPopPrefix_def dlO (old lVar) (old off1) rL1 r b1 qL1.val).and
              ((foSumBounded_def p1 (old lVar) sV c1.val).and
                (foSumBounded_def p2 (old lVar) sV c2.val)))))).ofIff (fun _ _ _ => by simp [heq])
    else FODef.false.ofIff (fun _ _ _ => by simp [heq])
  refine (FODef.finAny _ fun qR1 => FODef.finAny _ fun qL2 => FODef.finAny _ fun qR2 =>
    FODef.finAny _ fun qL1 => FODef.finAny _ fun c1 => FODef.finAny _ fun c2 =>
      hCase qR1 qL2 qR2 qL1 c1 c2).exTuple.ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨v, qR1, qL2, qR2, qL1, c1, c2, hqeq, ⟨hn3, hl, ho1, hR1, _⟩, ⟨_, _, ho2, hL2, _⟩,
      ⟨_, _, _, hR2, _⟩, ⟨_, _, _, hL1, _⟩, ⟨_, _, _, hs1, _⟩, ⟨_, _, _, hs2, _⟩⟩
    simp only [drO, dlO, old, appendEnv_old, envTr_appendEnv] at hl ho1 ho2 hR1 hL2 hR2 hL1 hs1 hs2
    have hp1 : finNatSum (fun i : Fin 2 => (appendEnv env v (p1 i)).val) =
        (appendEnv env v rR1).val + (appendEnv env v rL2).val := by
      rw [show (fun i : Fin 2 => (appendEnv env v (p1 i)).val) =
          (fun i => if i.val = 0 then (appendEnv env v rR1).val else (appendEnv env v rL2).val) from
        funext fun i => by dsimp only [p1]; split <;> rfl, finNatSum_two]
    have hp2 : finNatSum (fun i : Fin 2 => (appendEnv env v (p2 i)).val) =
        (appendEnv env v rR2).val + (appendEnv env v rL1).val := by
      rw [show (fun i : Fin 2 => (appendEnv env v (p2 i)).val) =
          (fun i => if i.val = 0 then (appendEnv env v rR2).val else (appendEnv env v rL1).val) from
        funext fun i => by dsimp only [p2]; split <;> rfl, finNatSum_two]
    rw [hp1] at hs1; rw [hp2] at hs2
    refine ⟨hn3, hl, ho1, ho2, ?_⟩; unfold traceHead
    have hNatEq : countBoolPrefix (envTr env lVar drVar r.val) (b1.val * (env lVar).val + (env off1).val) +
        countBoolPrefix (envTr env lVar dlVar r.val) (b2.val * (env lVar).val + (env off2).val) =
        countBoolPrefix (envTr env lVar drVar r.val) (b2.val * (env lVar).val + (env off2).val) +
        countBoolPrefix (envTr env lVar dlVar r.val) (b1.val * (env lVar).val + (env off1).val) := by
      rw [hR1, hL2, hR2, hL1]
      have h1 : (qR1.val + qL2.val + c1.val) * (env lVar).val =
          qR1.val * (env lVar).val + qL2.val * (env lVar).val + c1.val * (env lVar).val := by
        rw [Nat.add_mul, Nat.add_mul]
      have h2 : (qR2.val + qL1.val + c2.val) * (env lVar).val =
          qR2.val * (env lVar).val + qL1.val * (env lVar).val + c2.val * (env lVar).val := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [hqeq] at h1; omega
    omega
  · rintro ⟨hn3, hl, ho1, ho2, hhead⟩
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    let L := (env lVar).val
    let R1 := countBoolPrefix (envTr env lVar drVar r.val) (b1.val * L + (env off1).val)
    let L2 := countBoolPrefix (envTr env lVar dlVar r.val) (b2.val * L + (env off2).val)
    let R2 := countBoolPrefix (envTr env lVar drVar r.val) (b2.val * L + (env off2).val)
    let L1 := countBoolPrefix (envTr env lVar dlVar r.val) (b1.val * L + (env off1).val)
    have hdivLt : ∀ (f : Nat → Bool) (b' : Nat) (o : Fin m), (env o).val ≤ L →
        countBoolPrefix f (b' * L + (env o).val) / L < b' + 2 := fun f b' o ho => by
      have h1 : countBoolPrefix f (b' * L + (env o).val) ≤ (b' + 1) * L := by
        have := countBoolPrefix_le f (b' * L + (env o).val); rw [Nat.add_mul, Nat.one_mul]; omega
      have := Nat.div_le_div_right (c := L) h1; rw [Nat.mul_div_cancel _ (by omega)] at this; omega
    let qR1 : Fin (b1.val + 2) := ⟨R1 / L, hdivLt _ b1.val off1 ho1⟩
    let qL2 : Fin (b2.val + 2) := ⟨L2 / L, hdivLt _ b2.val off2 ho2⟩
    let qR2 : Fin (b2.val + 2) := ⟨R2 / L, hdivLt _ b2.val off2 ho2⟩
    let qL1 : Fin (b1.val + 2) := ⟨L1 / L, hdivLt _ b1.val off1 ho1⟩
    have hremLt : ∀ x, x % L < n := fun x => Nat.lt_trans (Nat.mod_lt x (by omega)) (env lVar).isLt
    have hcLt : ∀ a b, (a % L + b % L) / L < 2 := fun a b => by
      have h1 := Nat.mod_lt a (by omega : 0 < L); have h2 := Nat.mod_lt b (by omega : 0 < L)
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    let c1v := (R1 % L + L2 % L) / L; let c2v := (R2 % L + L1 % L) / L
    have hNatEq : R1 + L2 = R2 + L1 := by dsimp only [R1, L2, R2, L1, L]; unfold traceHead at hhead; omega
    have hModEq : (R1 % L + L2 % L) % L = (R2 % L + L1 % L) % L := by
      rw [← Nat.add_mod R1 L2 L, ← Nat.add_mod R2 L1 L, hNatEq]
    have hDM : ∀ x, x = (x / L) * L + x % L := fun x => by rw [Nat.mul_comm]; exact (Nat.div_add_mod x L).symm
    have hQeq : qR1.val + qL2.val + c1v = qR2.val + qL1.val + c2v := by
      have h1 := hDM R1; have h2 := hDM L2; have h3 := hDM (R1 % L + L2 % L)
      have h4 := hDM R2; have h5 := hDM L1; have h6 := hDM (R2 % L + L1 % L)
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < L)
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      change R1 / L * L + L2 / L * L + (R1 % L + L2 % L) / L * L =
        R2 / L * L + L1 / L * L + (R2 % L + L1 % L) / L * L; omega
    let v : Fin 5 → Fin n := fun i => match i.val with
      | 0 => ⟨R1 % L, hremLt R1⟩ | 1 => ⟨L2 % L, hremLt L2⟩ | 2 => ⟨R2 % L, hremLt R2⟩
      | 3 => ⟨L1 % L, hremLt L1⟩ | _ => ⟨(R1 % L + L2 % L) % L, hremLt _⟩
    have hv : ∀ j : Fin 5, appendEnv env v ⟨m + j.val, by omega⟩ = v j := appendEnv_ext env v
    refine ⟨v, qR1, qL2, qR2, qL1, ⟨c1v, hcLt R1 L2⟩, ⟨c2v, hcLt R2 L1⟩, hQeq,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using ho1,
        by simp only [drO, old, rR1, appendEnv_old, envTr_appendEnv, hv ⟨0, by decide⟩, v]; exact hDM R1,
        by simp only [old, rR1, appendEnv_old, hv ⟨0, by decide⟩, v]; exact Nat.mod_lt R1 (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using ho2,
        by simp only [dlO, old, rL2, appendEnv_old, envTr_appendEnv, hv ⟨1, by decide⟩, v]; exact hDM L2,
        by simp only [old, rL2, appendEnv_old, hv ⟨1, by decide⟩, v]; exact Nat.mod_lt L2 (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using ho2,
        by simp only [drO, old, rR2, appendEnv_old, envTr_appendEnv, hv ⟨2, by decide⟩, v]; exact hDM R2,
        by simp only [old, rR2, appendEnv_old, hv ⟨2, by decide⟩, v]; exact Nat.mod_lt R2 (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using ho1,
        by simp only [dlO, old, rL1, appendEnv_old, envTr_appendEnv, hv ⟨3, by decide⟩, v]; exact hDM L1,
        by simp only [old, rL1, appendEnv_old, hv ⟨3, by decide⟩, v]; exact Nat.mod_lt L1 (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, fun i => by
          dsimp only [p1]; split
          · simp only [old, rR1, appendEnv_old, hv ⟨0, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt R1 (by omega))
          · simp only [old, rL2, appendEnv_old, hv ⟨1, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt L2 (by omega)),
        ?_, by simp only [old, sV, appendEnv_old, hv ⟨4, by decide⟩, v]; exact Nat.mod_lt _ (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, fun i => by
          dsimp only [p2]; split
          · simp only [old, rR2, appendEnv_old, hv ⟨2, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt R2 (by omega))
          · simp only [old, rL1, appendEnv_old, hv ⟨3, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt L1 (by omega)),
        ?_, by simp only [old, sV, appendEnv_old, hv ⟨4, by decide⟩, v]; exact Nat.mod_lt _ (by omega)⟩⟩
    · rw [show (fun i : Fin 2 => (appendEnv env v (p1 i)).val) = (fun i => if i.val = 0 then R1 % L else L2 % L) from
        funext fun i => by
          dsimp only [p1]; split <;> [simp only [rR1, hv ⟨0, by decide⟩, v]; simp only [rL2, hv ⟨1, by decide⟩, v]],
        finNatSum_two]
      simp only [old, sV, appendEnv_old, hv ⟨4, by decide⟩, v]; exact hDM (R1 % L + L2 % L)
    · rw [show (fun i : Fin 2 => (appendEnv env v (p2 i)).val) = (fun i => if i.val = 0 then R2 % L else L1 % L) from
        funext fun i => by
          dsimp only [p2]; split <;> [simp only [rR2, hv ⟨2, by decide⟩, v]; simp only [rL1, hv ⟨3, by decide⟩, v]],
        finNatSum_two]
      simp only [old, sV, appendEnv_old, hv ⟨4, by decide⟩]; change R2 % L + L1 % L = c2v * L + (R1 % L + L2 % L) % L
      rw [hModEq]; exact hDM (R2 % L + L1 % L)

private theorem foHeadEqNat_def {C R m : Nat} (drVar dlVar : Fin C → Fin R → Fin m)
    (lVar offVar pVar : Fin m) (r : Fin R) (b : Fin C) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧
      (env offVar).val ≤ (env lVar).val ∧ (env pVar).val < bitLen n ∧
      traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        (b.val * (env lVar).val + (env offVar).val) = ((env pVar).val : Int)) := by
  let ext := m + 4
  let old : Fin m → Fin ext := fun i => ⟨i.val, by omega⟩
  let rR : Fin ext := ⟨m + 0, by omega⟩; let rL : Fin ext := ⟨m + 1, by omega⟩
  let rp : Fin ext := ⟨m + 2, by omega⟩; let blV : Fin ext := ⟨m + 3, by omega⟩
  let drO : Fin C → Fin R → Fin ext := fun b' t => old (drVar b' t)
  let dlO : Fin C → Fin R → Fin ext := fun b' t => old (dlVar b' t)
  let pSum : Fin 2 → Fin ext := fun i => if i.val = 0 then rL else rp
  have hQp2 : ∀ qp : Fin 3, FOArithDef (k := ext) (fun _ env =>
      (env rp).val < (env (old lVar)).val ∧
      ((qp.val = 0 ∧ (env (old pVar)).val = (env rp).val) ∨
       (qp.val = 1 ∧ (env (old lVar)).val + (env rp).val = (env (old pVar)).val) ∨
       (qp.val = 2 ∧ (env rp).val = 0 ∧ (env (old lVar)).val + (env (old lVar)).val = (env (old pVar)).val))) :=
    fun qp => match qp with
    | ⟨0, _⟩ => ((FODef.lt rp (old lVar)).and (FODef.eq (old pVar) rp)).ofIff (fun _ _ _ => by simp [Fin.ext_iff])
    | ⟨1, _⟩ => ((FODef.lt rp (old lVar)).and (foPlus_def (old lVar) rp (old pVar))).ofIff (fun _ _ _ => by simp)
    | ⟨2, _⟩ => ((FODef.lt rp (old lVar)).and
        ((foZero_def rp).and (foPlus_def (old lVar) (old lVar) (old pVar)))).ofIff (fun _ _ _ => by simp)
  have hCase : ∀ (qR qL : Fin (b.val + 2)) (qp : Fin 3) (c : Fin 2), FOArithDef (k := ext) (fun n env =>
        qR.val = qL.val + qp.val + c.val ∧
        (3 ≤ n → (env blV).val = bitLen n) ∧ (env (old pVar)).val < (env blV).val ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old offVar)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) drO r.val) (b.val * (env (old lVar)).val + (env (old offVar)).val) =
            qR.val * (env (old lVar)).val + (env rR).val ∧ (env rR).val < (env (old lVar)).val) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (env (old offVar)).val ≤ (env (old lVar)).val ∧
          countBoolPrefix (envTr env (old lVar) dlO r.val) (b.val * (env (old lVar)).val + (env (old offVar)).val) =
            qL.val * (env (old lVar)).val + (env rL).val ∧ (env rL).val < (env (old lVar)).val) ∧
        ((env rp).val < (env (old lVar)).val ∧
          ((qp.val = 0 ∧ (env (old pVar)).val = (env rp).val) ∨
           (qp.val = 1 ∧ (env (old lVar)).val + (env rp).val = (env (old pVar)).val) ∨
           (qp.val = 2 ∧ (env rp).val = 0 ∧ (env (old lVar)).val + (env (old lVar)).val = (env (old pVar)).val))) ∧
        (3 ≤ n ∧ (env (old lVar)).val = Nat.log2 (n - 1) ∧ (∀ i, (env (pSum i)).val ≤ (env (old lVar)).val) ∧
          finNatSum (fun i => (env (pSum i)).val) = c.val * (env (old lVar)).val + (env rR).val ∧
          (env rR).val < (env (old lVar)).val)) := fun qR qL qp c =>
    if heq : qR.val = qL.val + qp.val + c.val then
      ((foBitLen_def blV).and ((FODef.lt (old pVar) blV).and
        ((foPopPrefix_def drO (old lVar) (old offVar) rR r b qR.val).and
          ((foPopPrefix_def dlO (old lVar) (old offVar) rL r b qL.val).and
            ((hQp2 qp).and (foSumBounded_def pSum (old lVar) rR c.val)))))).ofIff (fun _ _ _ => by simp [heq])
    else FODef.false.ofIff (fun _ _ _ => by simp [heq])
  refine (FODef.finAny _ fun qR => FODef.finAny _ fun qL => FODef.finAny _ fun qp =>
    FODef.finAny _ fun c => hCase qR qL qp c).exTuple.ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨v, qR, qL, qp, c, hqeq, hbl, hplt, ⟨hn3, hl, hoff, hRc, _⟩, ⟨_, _, _, hLc, _⟩, ⟨_, hqpBr⟩,
      ⟨_, _, _, hs, _⟩⟩
    simp only [drO, dlO, old, appendEnv_old, envTr_appendEnv] at hbl hplt hl hoff hRc hLc hqpBr hs
    have hpEq : (env pVar).val = qp.val * (env lVar).val + (appendEnv env v rp).val := by
      rcases hqpBr with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h2, h0, he⟩
      · rw [h0]; omega
      · rw [h1, Nat.one_mul]; omega
      · rw [h2, Nat.two_mul]; omega
    have hsum : finNatSum (fun i : Fin 2 => (appendEnv env v (pSum i)).val) =
        (appendEnv env v rL).val + (appendEnv env v rp).val := by
      rw [show (fun i : Fin 2 => (appendEnv env v (pSum i)).val) =
          (fun i => if i.val = 0 then (appendEnv env v rL).val else (appendEnv env v rp).val) from
        funext fun i => by dsimp only [pSum]; split <;> rfl, finNatSum_two]
    rw [hsum] at hs
    refine ⟨hn3, hl, hoff, by rw [← hbl hn3]; exact hplt, ?_⟩
    unfold traceHead; rw [hRc, hLc, hpEq, hqeq]
    have : (qL.val + qp.val + c.val) * (env lVar).val =
        qL.val * (env lVar).val + qp.val * (env lVar).val + c.val * (env lVar).val := by rw [Nat.add_mul, Nat.add_mul]
    omega
  · rintro ⟨hn3, hl, hoff, hpLt, hhead⟩
    have ⟨hL1, _, hblLt, _⟩ := ge3_log2_bounds hn3
    let L := (env lVar).val
    have hLpos : 1 ≤ L := by dsimp only [L]; rw [hl]; exact hL1
    let Rc := countBoolPrefix (envTr env lVar drVar r.val) (b.val * L + (env offVar).val)
    let Lc := countBoolPrefix (envTr env lVar dlVar r.val) (b.val * L + (env offVar).val)
    have hNatEq : Rc = Lc + (env pVar).val := by dsimp only [Rc, Lc, L]; unfold traceHead at hhead; omega
    have hdivLt : ∀ f : Nat → Bool, countBoolPrefix f (b.val * L + (env offVar).val) / L < b.val + 2 := fun f => by
      have h1 : countBoolPrefix f (b.val * L + (env offVar).val) ≤ (b.val + 1) * L := by
        have := countBoolPrefix_le f (b.val * L + (env offVar).val); rw [Nat.add_mul, Nat.one_mul]; omega
      have := Nat.div_le_div_right (c := L) h1; rw [Nat.mul_div_cancel _ (by omega)] at this; omega
    let qR : Fin (b.val + 2) := ⟨Rc / L, hdivLt _⟩; let qL : Fin (b.val + 2) := ⟨Lc / L, hdivLt _⟩
    have hblLe : bitLen n ≤ L + 2 := by
      dsimp only [L]; rw [hl, bitLen_eq_log2_pred (by omega)]; split <;> omega
    let qp : Fin 3 := ⟨(env pVar).val / L, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)⟩
    let cv := (Lc % L + (env pVar).val % L) / L
    have hclt : cv < 2 := by
      have h1 := Nat.mod_lt Lc (by omega : 0 < L); have h2 := Nat.mod_lt (env pVar).val (by omega : 0 < L)
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    have hDM : ∀ x, x = (x / L) * L + x % L := fun x => by rw [Nat.mul_comm]; exact (Nat.div_add_mod x L).symm
    have hModEq : Rc % L = (Lc % L + (env pVar).val % L) % L := by rw [hNatEq, Nat.add_mod]
    have hQeq : qR.val = qL.val + qp.val + cv := by
      have h1 := hDM Rc; have h2 := hDM Lc; have h3 := hDM (env pVar).val; have h4 := hDM (Lc % L + (env pVar).val % L)
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < L)
      rw [Nat.add_mul, Nat.add_mul]
      change Rc / L * L = Lc / L * L + (env pVar).val / L * L + (Lc % L + (env pVar).val % L) / L * L; omega
    have hremLt : ∀ x, x % L < n := fun x => Nat.lt_trans (Nat.mod_lt x (by omega)) (env lVar).isLt
    let v : Fin 4 → Fin n := fun i => match i.val with
      | 0 => ⟨Rc % L, hremLt Rc⟩ | 1 => ⟨Lc % L, hremLt Lc⟩
      | 2 => ⟨(env pVar).val % L, hremLt (env pVar).val⟩ | _ => ⟨bitLen n, hblLt⟩
    have hv : ∀ j : Fin 4, appendEnv env v ⟨m + j.val, by omega⟩ = v j := appendEnv_ext env v
    refine ⟨v, qR, qL, qp, ⟨cv, hclt⟩, hQeq, fun _ => by simp [blV, hv ⟨3, by decide⟩, v],
      by simpa [old, blV, appendEnv_old, hv ⟨3, by decide⟩, v] using hpLt,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using hoff,
        by simp only [drO, old, rR, appendEnv_old, envTr_appendEnv, hv ⟨0, by decide⟩, v]; exact hDM Rc,
        by simp only [old, rR, appendEnv_old, hv ⟨0, by decide⟩, v]; exact Nat.mod_lt Rc (by omega)⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, by simpa [old, appendEnv_old] using hoff,
        by simp only [dlO, old, rL, appendEnv_old, envTr_appendEnv, hv ⟨1, by decide⟩, v]; exact hDM Lc,
        by simp only [old, rL, appendEnv_old, hv ⟨1, by decide⟩, v]; exact Nat.mod_lt Lc (by omega)⟩,
      ⟨by simp only [old, rp, appendEnv_old, hv ⟨2, by decide⟩, v]; exact Nat.mod_lt _ (by omega), ?_⟩,
      ⟨hn3, by simpa [old, appendEnv_old] using hl, fun i => by
          dsimp only [pSum]; split
          · simp only [old, rL, appendEnv_old, hv ⟨1, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt Lc (by omega))
          · simp only [old, rp, appendEnv_old, hv ⟨2, by decide⟩, v]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega)),
        ?_, by simp only [old, rR, appendEnv_old, hv ⟨0, by decide⟩, v]; exact Nat.mod_lt Rc (by omega)⟩⟩
    · have hpDM := hDM (env pVar).val
      rcases (by omega : qp.val = 0 ∨ qp.val = 1 ∨ qp.val = 2) with h0 | h1 | h2
      · left; refine ⟨h0, ?_⟩; simp only [old, rp, appendEnv_old, hv ⟨2, by decide⟩, v]
        dsimp only [qp] at h0; rw [h0, Nat.zero_mul, Nat.zero_add] at hpDM; exact hpDM
      · right; left; refine ⟨h1, ?_⟩; simp only [old, rp, appendEnv_old, hv ⟨2, by decide⟩, v]
        dsimp only [qp] at h1; rw [h1, Nat.one_mul] at hpDM; omega
      · right; right; dsimp only [qp] at h2; rw [h2, Nat.two_mul] at hpDM
        exact ⟨h2, by simp only [rp, hv ⟨2, by decide⟩, v]; omega, by simp only [old, appendEnv_old]; omega⟩
    · rw [show (fun i : Fin 2 => (appendEnv env v (pSum i)).val) =
          (fun i => if i.val = 0 then Lc % L else (env pVar).val % L) from
        funext fun i => by
          dsimp only [pSum]; split <;> [simp only [rL, hv ⟨1, by decide⟩, v]; simp only [rp, hv ⟨2, by decide⟩, v]],
        finNatSum_two]
      simp only [old, rR, appendEnv_old, hv ⟨0, by decide⟩]; change Lc % L + (env pVar).val % L = cv * L + Rc % L
      rw [hModEq]; exact hDM (Lc % L + (env pVar).val % L)

private theorem foTapeBitOfTarget_def {C R m : Nat} (wrVar drVar dlVar : Fin C → Fin R → Fin m)
    (lVar offVar : Fin m) (r : Fin R) (b : Fin C)
    (target : (n : Nat) → (Fin m → Fin n) → Int)
    (extraCond : (n : Nat) → (Fin m → Fin n) → Prop)
    (hHeadEq : ∀ {m' : Nat} (emb : Fin m → Fin m') (xV : Fin m') (b' : Fin C),
      FOArithDef (k := m') (fun n env =>
        3 ≤ n ∧ (env (emb lVar)).val = Nat.log2 (n - 1) ∧ (env xV).val ≤ (env (emb lVar)).val ∧
        extraCond n (fun i => env (emb i)) ∧
        traceHead (envTr env (emb lVar) (fun c t => emb (drVar c t)))
          (envTr env (emb lVar) (fun c t => emb (dlVar c t))) r.val
          (b'.val * (env (emb lVar)).val + (env xV).val) = target n (fun i => env (emb i)))) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ (env offVar).val < (env lVar).val ∧
      extraCond n env ∧
      traceTapeBit (envTr env lVar wrVar) (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        (target n env) (b.val * (env lVar).val + (env offVar).val)) := by
  let ext1 := m + 1; let o1 : Fin m → Fin ext1 := fun i => i.castSucc; let off' : Fin ext1 := Fin.last m
  let ext2 := m + 2; let o2 : Fin m → Fin ext2 := fun i => i.castSucc.castSucc
  let off'2 : Fin ext2 := off'.castSucc; let off'' : Fin ext2 := Fin.last (m + 1)
  have hStepLT : ∀ {k' : Nat} (b1 b2 : Fin C) (x1 x2 : Fin k'),
      FOArithDef (k := k') (fun _ env => b1.val < b2.val ∨ (b1.val = b2.val ∧ (env x1).val < (env x2).val)) :=
    fun b1 b2 x1 x2 =>
      if hlt : b1.val < b2.val then FODef.true.ofIff (fun _ _ _ => by simp [hlt])
      else if heq : b1.val = b2.val then (FODef.lt x1 x2).ofIff (fun _ _ _ => by simp [heq])
      else FODef.false.ofIff (fun _ _ _ => by simp [hlt, heq])
  have hForB' : ∀ b' : Fin C, FOArithDef (k := m) (fun n env =>
      ∃ x' : Fin n, 3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ (env offVar).val < (env lVar).val ∧
        extraCond n env ∧ x'.val < (env lVar).val ∧
        (b'.val < b.val ∨ (b'.val = b.val ∧ x'.val < (env offVar).val)) ∧
        traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val (b'.val * (env lVar).val + x'.val) =
          target n env ∧
        bitPred (env (wrVar b' r)).val x'.val = true ∧
        ∀ b'' : Fin C, ∀ x'' : Fin n, x''.val < (env lVar).val →
          (b'.val < b''.val ∨ (b'.val = b''.val ∧ x'.val < x''.val)) →
          (b''.val < b.val ∨ (b''.val = b.val ∧ x''.val < (env offVar).val)) →
          traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val (b''.val * (env lVar).val + x''.val) ≠
            target n env) := fun b' => by
    have hNoMid : ∀ b'' : Fin C, FOArithDef (k := ext1) (fun n env =>
        ∀ x'' : Fin n, x''.val < (env (o1 lVar)).val →
          (b'.val < b''.val ∨ (b'.val = b''.val ∧ (env off').val < x''.val)) →
          (b''.val < b.val ∨ (b''.val = b.val ∧ x''.val < (env (o1 offVar)).val)) →
          ¬ (3 ≤ n ∧ (env (o1 lVar)).val = Nat.log2 (n - 1) ∧
            x''.val ≤ (env (o1 lVar)).val ∧ extraCond n (fun i => env (o1 i)) ∧
            traceHead (envTr env (o1 lVar) (fun c t => o1 (drVar c t)))
              (envTr env (o1 lVar) (fun c t => o1 (dlVar c t))) r.val (b''.val * (env (o1 lVar)).val + x''.val) =
            target n (fun i => env (o1 i)))) := fun b'' => by
      have hInner := ((FODef.lt off'' (o2 lVar)).and
        ((hStepLT b' b'' off'2 off'').and (hStepLT b'' b off'' (o2 offVar)))).imp
        (hHeadEq o2 off'' b'').not
      refine hInner.all.ofIff (fun n _ env => ?_)
      have htr2 : ∀ x'' (tr : Fin C → Fin R → Fin m),
          envTr (snocEnv env x'') (o2 lVar) (fun c t => o2 (tr c t)) =
          envTr env (o1 lVar) (fun c t => o1 (tr c t)) := fun x'' tr => by
        funext r' u; unfold envTr; simp [o2, o1]
      dsimp only; constructor
      · intro hall x'' hx'' h1 h2; have := hall x''
        simp only [o2, o1, off'2, off'', snocEnv_finLast, snocEnv_castSucc, htr2] at this
        exact this ⟨hx'', h1, h2⟩
      · intro hall x'' ⟨hx'', h1, h2⟩
        simp only [o2, o1, off'2, off'', snocEnv_finLast, snocEnv_castSucc, htr2] at hx'' h1 h2 ⊢
        exact hall x'' hx'' h1 h2
    have hExBody := (FODef.lt (o1 offVar) (o1 lVar)).and
      ((FODef.lt off' (o1 lVar)).and
        ((hStepLT b' b off' (o1 offVar)).and
          ((hHeadEq o1 off' b').and
            ((FODef.bit (o1 (wrVar b' r)) off').and (FODef.finAll _ hNoMid)))))
    refine hExBody.ex.ofIff (fun n _ env => ?_)
    have htr1 : ∀ x' (tr : Fin C → Fin R → Fin m),
        envTr (snocEnv env x') (o1 lVar) (fun c t => o1 (tr c t)) = envTr env lVar tr := fun x' tr => by
      funext r' u; unfold envTr; simp [o1]
    dsimp only; constructor
    · rintro ⟨x', hoff, hx', hlt, ⟨hn3, hl, _, hext, hhd⟩, hwr, hnomid⟩
      simp only [o1, off', snocEnv_finLast, snocEnv_castSucc, htr1] at hoff hx' hlt hl hext hhd hwr hnomid
      refine ⟨x', hn3, hl, hoff, hext, hx', hlt, hhd, hwr, fun b'' x'' hx'' h1 h2 heq => ?_⟩
      exact hnomid b'' x'' hx'' h1 h2 ⟨hn3, hl, Nat.le_of_lt hx'', hext, heq⟩
    · rintro ⟨x', hn3, hl, hoff, hext, hx', hlt, hhd, hwr, hnomid⟩
      refine ⟨x', by simpa [o1] using hoff, by simpa [o1, off'] using hx', by simpa [o1, off'] using hlt,
        ⟨hn3, by simpa [o1] using hl, by simpa [o1, off'] using Nat.le_of_lt hx',
          by simpa [o1] using hext, by simpa [o1, off', htr1] using hhd⟩,
        by simpa [o1, off'] using hwr, fun b'' x'' hx'' h1 h2 ⟨_, _, _, _, heq⟩ => ?_⟩
      simp only [o1, off', snocEnv_finLast, snocEnv_castSucc, htr1] at hx'' h1 h2 heq
      exact hnomid b'' x'' hx'' h1 h2 heq
  have hLex : ∀ {L b1 x1 b2 x2 : Nat}, x1 < L → x2 < L →
      (b1 < b2 ∨ (b1 = b2 ∧ x1 < x2) ↔ b1 * L + x1 < b2 * L + x2) := fun {L b1 x1 b2 x2} hx1 hx2 => by
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · have := Nat.mul_le_mul_right L (show b1 + 1 ≤ b2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · omega
    · intro hlt; by_cases h1 : b1 < b2
      · exact Or.inl h1
      · by_cases h2 : b1 = b2
        · exact Or.inr ⟨h2, by subst h2; omega⟩
        · exfalso; have := Nat.mul_le_mul_right L (show b2 + 1 ≤ b1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine (FODef.finAny _ hForB').ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨b', x', hn3, hl, hoff, hext, hx', hlt, hhd, hwr, hnomid⟩
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    refine ⟨hn3, hl, hoff, hext, b'.val * (env lVar).val + x'.val, (hLex hx' hoff).mp hlt, hhd,
      by rwa [envTr_chunk env lVar wrVar r b' x'.val hx'], fun t'' h1 h2 => ?_⟩
    have hdivLt : t'' / (env lVar).val < C := by
      have hltC : t'' < (b.val + 1) * (env lVar).val := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq : t'' / (env lVar).val < b.val + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hltC)
      have := b.isLt; omega
    let b'' : Fin C := ⟨t'' / (env lVar).val, hdivLt⟩
    let x'' : Fin n := ⟨t'' % (env lVar).val, Nat.lt_trans (Nat.mod_lt t'' (by omega)) (env lVar).isLt⟩
    have ht''Eq : b''.val * (env lVar).val + x''.val = t'' := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod t'' (env lVar).val
    have hx''Lt : x''.val < (env lVar).val := Nat.mod_lt t'' (by omega)
    rw [← ht''Eq]
    exact hnomid b'' x'' hx''Lt ((hLex hx' hx''Lt).mpr (by omega)) ((hLex hx''Lt hoff).mpr (by omega))
  · rintro ⟨hn3, hl, hoff, hext, t', ht', hhd, hwr, hnomid⟩
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    have hdivLt : t' / (env lVar).val < C := by
      have hltC : t' < (b.val + 1) * (env lVar).val := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq : t' / (env lVar).val < b.val + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hltC)
      have := b.isLt; omega
    let b' : Fin C := ⟨t' / (env lVar).val, hdivLt⟩
    let x' : Fin n := ⟨t' % (env lVar).val, Nat.lt_trans (Nat.mod_lt t' (by omega)) (env lVar).isLt⟩
    have ht'Eq : b'.val * (env lVar).val + x'.val = t' := by rw [Nat.mul_comm]; exact Nat.div_add_mod t' (env lVar).val
    have hx'Lt : x'.val < (env lVar).val := Nat.mod_lt t' (by omega)
    refine ⟨b', x', hn3, hl, hoff, hext, hx'Lt, (hLex hx'Lt hoff).mpr (by omega), by rw [ht'Eq]; exact hhd,
      by rw [← envTr_chunk env lVar wrVar r b' x'.val hx'Lt, ht'Eq]; exact hwr,
      fun b'' x'' hx'' h1 h2 => hnomid (b''.val * (env lVar).val + x''.val)
        (by rw [← ht'Eq]; exact (hLex hx'Lt hx'').mp h1) ((hLex hx'' hoff).mp h2)⟩

private theorem foTapeBitAtHead_def {C R m : Nat} (wrVar drVar dlVar : Fin C → Fin R → Fin m)
    (lVar offVar : Fin m) (r : Fin R) (b : Fin C) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ (env offVar).val < (env lVar).val ∧
      traceTapeBit (envTr env lVar wrVar) (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        (traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val
          (b.val * (env lVar).val + (env offVar).val))
        (b.val * (env lVar).val + (env offVar).val)) := by
  have hGen := foTapeBitOfTarget_def wrVar drVar dlVar lVar offVar r b
    (fun _ env => traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r.val
      (b.val * (env lVar).val + (env offVar).val))
    (fun _ env => (env offVar).val ≤ (env lVar).val)
    (fun emb xV b' => (foHeadEq_def (fun c t => emb (drVar c t)) (fun c t => emb (dlVar c t))
        (emb lVar) xV (emb offVar) r b' b).ofIff (fun _ _ env => by
      have htr : ∀ tr : Fin C → Fin R → Fin m,
          envTr env (emb lVar) (fun c t => emb (tr c t)) = envTr (fun i => env (emb i)) lVar tr := fun tr => by
        funext r' u; unfold envTr; rfl
      simp only [htr]))
  exact hGen.ofIff (fun _ _ _ => ⟨fun ⟨a, b', c, _, d⟩ => ⟨a, b', c, d⟩,
    fun ⟨a, b', c, d⟩ => ⟨a, b', c, Nat.le_of_lt c, d⟩⟩)

private theorem foTapeBitAtNat_def {C R m : Nat} (wrVar drVar dlVar : Fin C → Fin R → Fin m)
    (lVar offVar pVar : Fin m) (r : Fin R) (b : Fin C) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ (env offVar).val < (env lVar).val ∧
      (env pVar).val < bitLen n ∧
      traceTapeBit (envTr env lVar wrVar) (envTr env lVar drVar) (envTr env lVar dlVar) r.val
        ((env pVar).val : Int) (b.val * (env lVar).val + (env offVar).val)) :=
  foTapeBitOfTarget_def wrVar drVar dlVar lVar offVar r b
    (fun _ env => ((env pVar).val : Int)) (fun n env => (env pVar).val < bitLen n)
    (fun emb xV b' => foHeadEqNat_def (fun c t => emb (drVar c t)) (fun c t => emb (dlVar c t))
      (emb lVar) xV (emb pVar) r b')

private theorem foTimeBoundSplit_def {m : Nat} (tc td : Nat) (lVar rVar : Fin m) (qT : Nat) :
    FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧
      tc * bitLen n + td = qT * (env lVar).val + (env rVar).val ∧
      (env rVar).val < (env lVar).val) := by
  let ext := m + 1; let o1 : Fin m → Fin ext := fun i => i.castSucc; let oneV : Fin ext := Fin.last m
  have hConstSum : ∀ (K qK : Nat), FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧
      K = qK * (env lVar).val + (env rVar).val ∧ (env rVar).val < (env lVar).val) := fun K qK => by
    have hSumK := ((foConst_def oneV 1).and (foSumBounded_def (fun _ : Fin K => oneV) (o1 lVar) (o1 rVar) qK)).ex
    refine hSumK.ofIff (fun n _ env => ?_)
    have hOnes : ∀ m' : Nat, finNatSum (fun _ : Fin m' => 1) = m' := fun m' => by
      induction m' with | zero => rfl | succ m' ih => unfold finNatSum; rw [ih]
    dsimp only; constructor
    · rintro ⟨one, h1, hn3, hl, _, hsum, hrl⟩
      simp only [o1, oneV, snocEnv_finLast, snocEnv_castSucc] at h1 hl hsum hrl
      have hfun : (fun _ : Fin K => one.val) = (fun _ : Fin K => 1) := funext fun _ => h1
      rw [hfun, hOnes] at hsum; exact ⟨hn3, hl, hsum, hrl⟩
    · rintro ⟨hn3, hl, hK, hrl⟩
      have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
      refine ⟨⟨1, by omega⟩, by simp [oneV], hn3, by simpa [o1] using hl,
        fun _ => by simp only [o1, oneV, snocEnv_finLast, snocEnv_castSucc]; exact hL1, ?_,
        by simpa [o1] using hrl⟩
      simp only [o1, oneV, snocEnv_finLast, snocEnv_castSucc]; rw [hOnes]; exact hK
  let m1 : Fin (m + 1) := Fin.last m; let j2 : Fin (m + 2) := Fin.last (m + 1)
  have hAll1 : FOArithDef (k := m) (fun n env =>
      3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧ ∀ j ≤ Nat.log2 (n - 1), bitPred (n - 1) j = true) := by
    have hIn := ((foLe_def j2 (o1 lVar).castSucc).imp (FODef.bit m1.castSucc j2)).all
    refine (foGe3_def.and ((foLog2Pred_def lVar).and ((foMax_def m1).and hIn).ex)).ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · rintro ⟨hn3, hl, mx, hmx, hall⟩
      simp only [m1, o1, snocEnv_finLast, snocEnv_castSucc] at hmx hall
      refine ⟨hn3, hl, fun j hj => ?_⟩
      have hjLt : j < n := Nat.lt_of_le_of_lt (by rw [← hl] at hj; exact hj) (env lVar).isLt
      have h1 := hall ⟨j, hjLt⟩
      simp only [j2, snocEnv_finLast] at h1
      have hmeq : mx.val = n - 1 := by omega
      rw [← hmeq]; exact h1 (by omega)
    · rintro ⟨hn3, hl, hall⟩
      refine ⟨hn3, hl, ⟨n - 1, by omega⟩, by simp [m1]; omega, fun j hj => ?_⟩
      simp only [j2, m1, o1, snocEnv_finLast, snocEnv_castSucc] at hj ⊢
      exact hall j.val (by omega)
  have hLeOfEq : ∀ {L r K : Nat}, 1 ≤ L → r < L → tc * L + K = qT * L + r → tc ≤ qT := fun {L r K} hL1 hrl heq => by
    by_cases h : tc ≤ qT; · exact h
    · have h1 := Nat.mul_le_mul_right L (show qT + 1 ≤ tc by omega); rw [Nat.add_mul, Nat.one_mul] at h1; omega
  by_cases hle : tc ≤ qT
  · refine ((hAll1.and (hConstSum (2 * tc + td) (qT - tc))).or (hAll1.not.and (hConstSum (tc + td) (qT - tc)))).ofIff
      (fun n _ env => ?_)
    have hSplitQ : qT * (env lVar).val = tc * (env lVar).val + (qT - tc) * (env lVar).val := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
    dsimp only; constructor
    · rintro (⟨⟨hn3, hl, hall⟩, _, _, hK, hrl⟩ | ⟨hnot, hn3, hl, hK, hrl⟩)
      · refine ⟨hn3, hl, ?_, hrl⟩; rw [bitLen_eq_log2_pred (by omega)]; split
        · rw [Nat.mul_add, ← hl]; omega
        · exact absurd hall (by assumption)
      · refine ⟨hn3, hl, ?_, hrl⟩; rw [bitLen_eq_log2_pred (by omega)]; split
        · exact absurd ⟨hn3, hl, by assumption⟩ hnot
        · rw [Nat.mul_add, ← hl]; omega
    · rintro ⟨hn3, hl, hT, hrl⟩; rw [bitLen_eq_log2_pred (by omega)] at hT; split at hT
      · rename_i hall; rw [Nat.mul_add, ← hl] at hT; exact Or.inl ⟨⟨hn3, hl, hall⟩, hn3, hl, by omega, hrl⟩
      · rename_i hneg; rw [Nat.mul_add, ← hl] at hT; exact Or.inr ⟨fun h => hneg h.2.2, hn3, hl, by omega, hrl⟩
  · refine FODef.false.ofIff (fun n _ env => ⟨False.elim, fun ⟨hn3, hl, hT, hrl⟩ => ?_⟩)
    have hL1 : 1 ≤ (env lVar).val := by rw [hl]; exact (ge3_log2_bounds hn3).1
    rw [bitLen_eq_log2_pred (by omega)] at hT; split at hT
    · rw [Nat.mul_add, ← hl] at hT; exact hle (hLeOfEq (K := 2 * tc + td) hL1 hrl (by omega))
    · rw [Nat.mul_add, ← hl] at hT; exact hle (hLeOfEq (K := tc + td) hL1 hrl (by omega))

private theorem envSt_eq_iff {C B m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (stVar : Fin C → Fin B → Fin m) (b : Fin C) (off : Nat) (hoff : off < (env lVar).val)
    (q : Nat) (hq : q < 2 ^ B) :
    envSt env lVar stVar (b.val * (env lVar).val + off) = q ↔
      ∀ j : Fin B, bitPred (env (stVar b j)).val off = bitPred q j.val := by
  rw [envSt_chunk env lVar stVar b off hoff]
  constructor
  · intro heq j
    have h1 := bitPred_bitsVal (f := fun i => if hi : i < B then bitPred (env (stVar b ⟨i, hi⟩)).val off else false)
      (b := B) j.isLt
    rw [heq] at h1; simpa [j.isLt] using h1.symm
  · intro hall
    rw [← bitsVal_bitPred_eq hq]
    have hEq : ∀ r ≤ B, bitsVal (fun i => if hi : i < B then bitPred (env (stVar b ⟨i, hi⟩)).val off else false) r =
        bitsVal (bitPred q) r := fun r hr => by
      induction r with
      | zero => rfl
      | succ r ih =>
          unfold bitsVal; rw [ih (by omega)]
          have hrB : r < B := by omega
          simp only [hrB, ↓reduceDIte, hall ⟨r, hrB⟩]
    exact hEq B (Nat.le_refl B)

private def traceQueryPred {k : Nat} (M : DlogtimeMachine k) (q n : Nat) (args : Fin k → Fin n)
    (wr dr dl : Nat → Nat → Bool) (u : Nat) : Prop :=
  match M.queryOf q with
  | .none => False
  | .argAtTape t a =>
      ∃ idx < bitLen n, (∀ p < bitLen n, bitPred idx p = true ↔ traceTapeBit wr dr dl t (p : Int) u) ∧
        bitPred (args a).val idx = true
  | .argAtHead t a => ∃ p < bitLen n, traceHead dr dl t u = (p : Int) ∧ bitPred (args a).val p = true
  | .lenAtHead t => ∃ p < bitLen n, traceHead dr dl t u = (p : Int) ∧ bitPred n p = true
  | .headLtBitLen t => ∃ p < bitLen n, traceHead dr dl t u = (p : Int)

private def traceNextSt {C B m n : Nat} (env : Fin m → Fin n) (lVar : Fin m)
    (stVar : Fin C → Fin B → Fin m) (b : Fin C) (off qNext : Nat) : Prop :=
  (off + 1 < (env lVar).val ∧ ∀ j : Fin B, bitPred (env (stVar b j)).val (off + 1) = bitPred qNext j.val) ∨
  (off + 1 = (env lVar).val ∧ ∃ hb1 : b.val + 1 < C,
    ∀ j : Fin B, bitPred (env (stVar ⟨b.val + 1, hb1⟩ j)).val 0 = bitPred qNext j.val)

private def traceStepBody {k C B R m n : Nat} (M : DlogtimeMachine k) (env : Fin m → Fin n)
    (argV : Fin k → Fin m) (lVar : Fin m) (stVar : Fin C → Fin B → Fin m)
    (wrVar drVar dlVar : Fin C → Fin R → Fin m) (b : Fin C) (off : Nat) (q : Fin M.numStates) : Prop :=
  let wr := envTr env lVar wrVar; let dr := envTr env lVar drVar; let dl := envTr env lVar dlVar
  let u := b.val * (env lVar).val + off
  (M.halt q.val = true →
    traceNextSt env lVar stVar b off q.val ∧
    ∀ r : Fin R, (bitPred (env (wrVar b r)).val off = true ↔ traceTapeBit wr dr dl r.val (traceHead dr dl r.val u) u) ∧
      bitPred (env (drVar b r)).val off = false ∧ bitPred (env (dlVar b r)).val off = false) ∧
  (M.halt q.val = false →
    ∃ (scIdx : Fin (2 ^ R)) (qb : Fin 2),
      (∀ r : Fin R, bitPred scIdx.val r.val = true ↔ traceTapeBit wr dr dl r.val (traceHead dr dl r.val u) u) ∧
      (qb.val = 1 ↔ traceQueryPred M q.val n (fun a => env (argV a)) wr dr dl u) ∧
      let res := M.step q.val (fun r => bitPred scIdx.val r) (decide (qb.val = 1))
      traceNextSt env lVar stVar b off res.1 ∧
      ∀ r : Fin R, bitPred (env (wrVar b r)).val off = res.2.1 r.val ∧
        bitPred (env (drVar b r)).val off = decide (res.2.2 r.val = .right) ∧
        bitPred (env (dlVar b r)).val off = decide (res.2.2 r.val = .left))

/-- Every `DlogtimeMachine k` is definable on all `n ≥ 2` by a fixed `FO[<, Bit]` formula. -/
theorem dlogtimeMachine_in_foBit {k : Nat} (M : DlogtimeMachine k) :
    FOArithDef (k := k) (fun n args => 2 ≤ n → M.eval n args = true) := by
  let Q := M.numStates; let R := M.numTapes; let B := bitLen Q
  let C := 3 * M.timeCoeff + M.timeConst + 1
  have hCpos : 0 < C := by dsimp only [C]; omega
  let stride := B + 3 * R
  let V := C * stride
  let m := k + (1 + V)
  let argV : Fin k → Fin m := fun a => ⟨a.val, by omega⟩
  let lVar : Fin m := ⟨k, by omega⟩
  have hIdxLt : ∀ (b : Fin C) (d : Nat), d < stride → k + 1 + (b.val * stride + d) < m := fun b d hd => by
    have h1 : (b.val + 1) * stride ≤ C * stride := Nat.mul_le_mul_right stride b.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [m, V]; omega
  let stVar : Fin C → Fin B → Fin m := fun b j => ⟨k + 1 + (b.val * stride + j.val), hIdxLt b j.val (by omega)⟩
  let wrVar : Fin C → Fin R → Fin m := fun b r => ⟨k + 1 + (b.val * stride + (B + r.val)), hIdxLt b _ (by omega)⟩
  let drVar : Fin C → Fin R → Fin m := fun b r => ⟨k + 1 + (b.val * stride + (B + R + r.val)), hIdxLt b _ (by omega)⟩
  let dlVar : Fin C → Fin R → Fin m := fun b r =>
    ⟨k + 1 + (b.val * stride + (B + 2 * R + r.val)), hIdxLt b _ (by omega)⟩
  have hStateEq : ∀ {m' : Nat} (emb : Fin m → Fin m') (q : Fin Q) (b : Fin C) (offV : Fin m'),
      FOArithDef (k := m') (fun _ env =>
        ∀ j : Fin B, bitPred (env (emb (stVar b j))).val (env offV).val = bitPred q.val j.val) :=
    fun emb q b offV =>
      (FODef.finAll _ fun j : Fin B =>
        if hbit : bitPred q.val j.val = true then
          (FODef.bit (emb (stVar b j)) offV).ofIff (fun _ _ _ => by simp [hbit])
        else
          (FODef.bit (emb (stVar b j)) offV).not.ofIff (fun _ _ env => by
            have hf : bitPred q.val j.val = false := by cases h : bitPred q.val j.val <;> simp_all
            simp only [hf]; cases bitPred (env (emb (stVar b j))).val (env offV).val <;> decide))
  have hBitBool : ∀ {m' : Nat} (v x : Fin m') (val : Bool),
      FOArithDef (k := m') (fun _ env => bitPred (env v).val (env x).val = val) := fun v x val =>
    match val with
    | true => FODef.bit v x
    | false => (FODef.bit v x).not.ofIff (fun _ _ env => by
        dsimp only; cases bitPred (env v).val (env x).val <;> decide)
  -- Helper: query bit at `(b, offV)` in context `m + 2` (extra vars: `offT = Fin.last m`, `offV = Fin.last (m + 1)`).
  let m2 := m + 2; let o2 : Fin m → Fin m2 := fun i => i.castSucc.castSucc
  let offTV : Fin m2 := (Fin.last m).castSucc; let offV : Fin m2 := Fin.last (m + 1)
  have hQuery : ∀ (q : Fin Q) (b : Fin C), FOArithDef (k := m2) (fun n env =>
      3 ≤ n ∧ (env (o2 lVar)).val = Nat.log2 (n - 1) ∧ (env offV).val < (env (o2 lVar)).val ∧
      traceQueryPred M q.val n (fun a => env (o2 (argV a)))
        (envTr env (o2 lVar) (fun c r => o2 (wrVar c r)))
        (envTr env (o2 lVar) (fun c r => o2 (drVar c r)))
        (envTr env (o2 lVar) (fun c r => o2 (dlVar c r)))
        (b.val * (env (o2 lVar)).val + (env offV).val)) := fun q b => by
    unfold traceQueryPred
    have hqt := M.hQueryTape q.val q.isLt
    cases hqk : M.queryOf q.val with
    | none => exact FODef.false.ofIff (fun _ _ _ => by simp)
    | argAtTape t a =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
        let tR : Fin R := ⟨t, hqt⟩
        let e2 := m2 + 2; let p2 : Fin m2 → Fin e2 := fun i => i.castSucc.castSucc
        let blE : Fin e2 := (Fin.last m2).castSucc; let idxE : Fin e2 := Fin.last (m2 + 1)
        let e3 := e2 + 1; let p3 : Fin e2 → Fin e3 := fun i => i.castSucc; let pE : Fin e3 := Fin.last e2
        have hAllP := ((FODef.lt pE (p3 blE)).imp
          ((FODef.bit (p3 idxE) pE).iff
            (foTapeBitAtNat_def (fun c r => p3 (p2 (o2 (wrVar c r))))
              (fun c r => p3 (p2 (o2 (drVar c r)))) (fun c r => p3 (p2 (o2 (dlVar c r))))
              (p3 (p2 (o2 lVar))) (p3 (p2 offV)) pE tR b))).all
        have hIn := (foGe3_def.and ((foLog2Pred_def (p2 (o2 lVar))).and
          ((FODef.lt (p2 offV) (p2 (o2 lVar))).and
            ((foBitLen_def blE).and ((FODef.lt idxE blE).and
              ((FODef.bit (p2 (o2 (argV a))) idxE).and hAllP)))))).ex.ex
        refine hIn.ofIff (fun n _ env => ?_)
        have htr3 : ∀ (bl idx p : Fin n) (tr : Fin C → Fin R → Fin m),
            envTr (snocEnv (snocEnv (snocEnv env bl) idx) p) (p3 (p2 (o2 lVar)))
              (fun c r => p3 (p2 (o2 (tr c r)))) =
            envTr env (o2 lVar) (fun c r => o2 (tr c r)) := fun bl idx p tr => by
          funext r' u; unfold envTr; simp [p3, p2]
        dsimp only; constructor
        · rintro ⟨bl, idx, hn3, hl, hoff, hbl, hidx, hbit, hall⟩
          simp only [p2, blE, idxE, snocEnv_finLast, snocEnv_castSucc] at hl hoff hbl hidx hbit hall
          have hblEq := hbl hn3
          refine ⟨hn3, hl, hoff, idx.val, by rw [← hblEq]; exact hidx, fun p hp => ?_, hbit⟩
          have hpLt : p < n := Nat.lt_trans hp (ge3_log2_bounds hn3).2.2.1
          have h1 := hall ⟨p, hpLt⟩ (by simp only [p3, pE, snocEnv_finLast, snocEnv_castSucc]; rw [hblEq]; exact hp)
          simp only [p3, p2, pE, snocEnv_finLast, snocEnv_castSucc, htr3] at h1
          constructor
          · intro hb; exact (h1.mp hb).2.2.2.2
          · intro htb; exact h1.mpr ⟨hn3, hl, hoff, hp, htb⟩
        · rintro ⟨hn3, hl, hoff, idx, hidx, hall, hbit⟩
          have hblLt := (ge3_log2_bounds hn3).2.2.1
          refine ⟨⟨bitLen n, hblLt⟩, ⟨idx, Nat.lt_trans hidx hblLt⟩, hn3, by simpa [p2] using hl,
            by simpa [p2] using hoff, fun _ => by simp [blE], by simp [blE, idxE, hidx],
            by simpa [p2, idxE] using hbit, fun p hp => ?_⟩
          simp only [p3, p2, blE, idxE, pE, snocEnv_finLast, snocEnv_castSucc, htr3] at hp ⊢
          constructor
          · intro hb; exact ⟨hn3, hl, hoff, hp, (hall p.val hp).mp hb⟩
          · intro htb; exact (hall p.val hp).mpr htb.2.2.2.2
    | argAtHead t a =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
        let tR : Fin R := ⟨t, hqt⟩; let p1 : Fin m2 → Fin (m2 + 1) := Fin.castSucc; let pE : Fin (m2 + 1) := Fin.last m2
        refine ((FODef.lt (p1 offV) (p1 (o2 lVar))).and ((foHeadEqNat_def (fun c r => p1 (o2 (drVar c r)))
          (fun c r => p1 (o2 (dlVar c r))) (p1 (o2 lVar)) (p1 offV) pE tR b).and
          (FODef.bit (p1 (o2 (argV a))) pE))).ex.ofIff
          (fun n _ env => by
            have htr1 : ∀ (p : Fin n) (tr : Fin C → Fin R → Fin m),
                envTr (snocEnv env p) (p1 (o2 lVar)) (fun c r => p1 (o2 (tr c r))) =
                envTr env (o2 lVar) (fun c r => o2 (tr c r)) := fun p tr => by funext r' u; unfold envTr; simp [p1]
            dsimp only; constructor
            · rintro ⟨p, hoff, ⟨hn3, hl, _, hpLt, hhd⟩, hbit⟩
              simp only [p1, pE, snocEnv_finLast, snocEnv_castSucc, htr1] at hoff hl hpLt hhd hbit
              exact ⟨hn3, hl, hoff, p.val, hpLt, hhd, hbit⟩
            · rintro ⟨hn3, hl, hoff, p, hpLt, hhd, hbit⟩
              exact ⟨⟨p, Nat.lt_trans hpLt (ge3_log2_bounds hn3).2.2.1⟩, by simpa [p1] using hoff,
                ⟨hn3, by simpa [p1] using hl, by simpa [p1] using Nat.le_of_lt hoff, by simpa [pE] using hpLt,
                  by simpa [p1, pE, htr1] using hhd⟩, by simpa [p1, pE] using hbit⟩)
    | lenAtHead t =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
        let tR : Fin R := ⟨t, hqt⟩; let p1 : Fin m2 → Fin (m2 + 1) := Fin.castSucc; let pE : Fin (m2 + 1) := Fin.last m2
        refine ((FODef.lt (p1 offV) (p1 (o2 lVar))).and ((foHeadEqNat_def (fun c r => p1 (o2 (drVar c r)))
          (fun c r => p1 (o2 (dlVar c r))) (p1 (o2 lVar)) (p1 offV) pE tR b).and (foBitN_def pE))).ex.ofIff
          (fun n _ env => by
            have htr1 : ∀ (p : Fin n) (tr : Fin C → Fin R → Fin m),
                envTr (snocEnv env p) (p1 (o2 lVar)) (fun c r => p1 (o2 (tr c r))) =
                envTr env (o2 lVar) (fun c r => o2 (tr c r)) := fun p tr => by funext r' u; unfold envTr; simp [p1]
            dsimp only; constructor
            · rintro ⟨p, hoff, ⟨hn3, hl, _, hpLt, hhd⟩, hbit⟩
              simp only [p1, pE, snocEnv_finLast, snocEnv_castSucc, htr1] at hoff hl hpLt hhd hbit
              exact ⟨hn3, hl, hoff, p.val, hpLt, hhd, hbit⟩
            · rintro ⟨hn3, hl, hoff, p, hpLt, hhd, hbit⟩
              exact ⟨⟨p, Nat.lt_trans hpLt (ge3_log2_bounds hn3).2.2.1⟩, by simpa [p1] using hoff,
                ⟨hn3, by simpa [p1] using hl, by simpa [p1] using Nat.le_of_lt hoff, by simpa [pE] using hpLt,
                  by simpa [p1, pE, htr1] using hhd⟩, by simpa [pE] using hbit⟩)
    | headLtBitLen t =>
        rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
        let tR : Fin R := ⟨t, hqt⟩; let p1 : Fin m2 → Fin (m2 + 1) := Fin.castSucc; let pE : Fin (m2 + 1) := Fin.last m2
        refine ((FODef.lt (p1 offV) (p1 (o2 lVar))).and (foHeadEqNat_def (fun c r => p1 (o2 (drVar c r)))
          (fun c r => p1 (o2 (dlVar c r))) (p1 (o2 lVar)) (p1 offV) pE tR b)).ex.ofIff
          (fun n _ env => by
            have htr1 : ∀ (p : Fin n) (tr : Fin C → Fin R → Fin m),
                envTr (snocEnv env p) (p1 (o2 lVar)) (fun c r => p1 (o2 (tr c r))) =
                envTr env (o2 lVar) (fun c r => o2 (tr c r)) := fun p tr => by funext r' u; unfold envTr; simp [p1]
            dsimp only; constructor
            · rintro ⟨p, hoff, ⟨hn3, hl, _, hpLt, hhd⟩⟩
              simp only [p1, pE, snocEnv_finLast, snocEnv_castSucc, htr1] at hoff hl hpLt hhd
              exact ⟨hn3, hl, hoff, p.val, hpLt, hhd⟩
            · rintro ⟨hn3, hl, hoff, p, hpLt, hhd⟩
              exact ⟨⟨p, Nat.lt_trans hpLt (ge3_log2_bounds hn3).2.2.1⟩, by simpa [p1] using hoff,
                ⟨hn3, by simpa [p1] using hl, by simpa [p1] using Nat.le_of_lt hoff, by simpa [pE] using hpLt,
                  by simpa [p1, pE, htr1] using hhd⟩⟩)
  -- Helper: next state at `u + 1` equals `qNext`.
  have hNextSt : ∀ (qNext : Fin Q) (b : Fin C), FOArithDef (k := m2) (fun _ env =>
      (env offV).val < (env (o2 lVar)).val ∧
      traceNextSt env (o2 lVar) (fun c j => o2 (stVar c j)) b (env offV).val qNext.val) :=
    fun qNext b => by
      let e1 := m2 + 1; let p1 : Fin m2 → Fin e1 := fun i => i.castSucc; let nx : Fin e1 := Fin.last m2
      have hSame := ((foSucc_def (p1 offV) nx).and ((FODef.lt nx (p1 (o2 lVar))).and
        (hStateEq (fun i => p1 (o2 i)) qNext b nx))).ex
      have hWrap : FOArithDef (k := m2) (fun _ env =>
          (env offV).val + 1 = (env (o2 lVar)).val ∧
          ∃ hb1 : b.val + 1 < C,
            ∀ j : Fin B, bitPred (env (o2 (stVar ⟨b.val + 1, hb1⟩ j))).val 0 = bitPred qNext.val j.val) :=
        if hb1 : b.val + 1 < C then
          ((foSucc_def offV (o2 lVar)).and
            ((foZero_def nx).and (hStateEq (fun i => p1 (o2 i)) qNext ⟨b.val + 1, hb1⟩ nx)).ex).ofIff
            (fun n _ env => by
              dsimp only; constructor
              · rintro ⟨hs, z, hz0, hst⟩
                simp only [p1, nx, snocEnv_finLast, snocEnv_castSucc] at hz0 hst
                exact ⟨hs, hb1, fun j => by rw [← hz0]; exact hst j⟩
              · rintro ⟨hs, _, hst⟩
                have hn1 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (env offV).isLt
                exact ⟨hs, ⟨0, hn1⟩, by simp [nx], fun j => by simpa [p1, nx] using hst j⟩)
        else FODef.false.ofIff (fun _ _ _ => by simp [hb1])
      refine ((FODef.lt offV (o2 lVar)).and (hSame.or hWrap)).ofIff (fun n _ env => ?_)
      dsimp only [traceNextSt]; constructor
      · rintro ⟨hoff, ⟨nxv, hs, hlt, hst⟩ | hwr⟩
        · simp only [p1, nx, snocEnv_finLast, snocEnv_castSucc] at hs hlt hst
          exact ⟨hoff, Or.inl ⟨by omega, fun j => by rw [hs]; exact hst j⟩⟩
        · exact ⟨hoff, Or.inr hwr⟩
      · rintro ⟨hoff, ⟨hlt, hst⟩ | hwr⟩
        · refine ⟨hoff, Or.inl ⟨⟨(env offV).val + 1, Nat.lt_trans hlt (env (o2 lVar)).isLt⟩,
            by simp [p1, nx], by simpa [p1, nx] using hlt, fun j => by simpa [p1, nx] using hst j⟩⟩
        · exact ⟨hoff, Or.inr hwr⟩
  -- Helper: local step condition at `(b, offV)` for fixed `bT : Fin C`.
  have hStepAt : ∀ (bT b : Fin C), FOArithDef (k := m2) (fun n env =>
      3 ≤ n → (env (o2 lVar)).val = Nat.log2 (n - 1) → (env offV).val < (env (o2 lVar)).val →
      (b.val < bT.val ∨ (b.val = bT.val ∧ (env offV).val < (env offTV).val)) →
      (∀ r : Fin R, ¬ (bitPred (env (o2 (drVar b r))).val (env offV).val = true ∧
          bitPred (env (o2 (dlVar b r))).val (env offV).val = true)) ∧
      ∃ q : Fin Q,
        (∀ j : Fin B, bitPred (env (o2 (stVar b j))).val (env offV).val = bitPred q.val j.val) ∧
        traceStepBody M env (fun a => o2 (argV a)) (o2 lVar) (fun c j => o2 (stVar c j))
          (fun c t => o2 (wrVar c t)) (fun c t => o2 (drVar c t)) (fun c t => o2 (dlVar c t))
          b (env offV).val q) :=
    fun bT b => by
      have hStepLT : FOArithDef (k := m2) (fun _ env =>
          b.val < bT.val ∨ (b.val = bT.val ∧ (env offV).val < (env offTV).val)) :=
        if hlt : b.val < bT.val then FODef.true.ofIff (fun _ _ _ => by simp [hlt])
        else if heq : b.val = bT.val then (FODef.lt offV offTV).ofIff (fun _ _ _ => by simp [heq])
        else FODef.false.ofIff (fun _ _ _ => by simp [hlt, heq])
      have hDisj : FOArithDef (k := m2) (fun _ env =>
          ∀ r : Fin R, ¬ (bitPred (env (o2 (drVar b r))).val (env offV).val = true ∧
            bitPred (env (o2 (dlVar b r))).val (env offV).val = true)) :=
        FODef.finAll _ fun r => ((FODef.bit (o2 (drVar b r)) offV).and (FODef.bit (o2 (dlVar b r)) offV)).not
      have hQCase : ∀ q : Fin Q, FOArithDef (k := m2) (fun n env =>
          (∀ j : Fin B, bitPred (env (o2 (stVar b j))).val (env offV).val = bitPred q.val j.val) ∧
          (3 ≤ n → (env (o2 lVar)).val = Nat.log2 (n - 1) → (env offV).val < (env (o2 lVar)).val →
            traceStepBody M env (fun a => o2 (argV a)) (o2 lVar) (fun c j => o2 (stVar c j))
              (fun c t => o2 (wrVar c t)) (fun c t => o2 (drVar c t)) (fun c t => o2 (dlVar c t))
              b (env offV).val q)) :=
        fun q => by
          cases hh : M.halt q.val
          · have hScQb : ∀ (scIdx : Fin (2 ^ R)) (qb : Fin 2), FOArithDef (k := m2) (fun n env =>
                (∀ r : Fin R, (bitPred scIdx.val r.val = true) ↔
                  (3 ≤ n ∧ (env (o2 lVar)).val = Nat.log2 (n - 1) ∧ (env offV).val < (env (o2 lVar)).val ∧
                    traceTapeBit (envTr env (o2 lVar) (fun c t => o2 (wrVar c t)))
                      (envTr env (o2 lVar) (fun c t => o2 (drVar c t)))
                      (envTr env (o2 lVar) (fun c t => o2 (dlVar c t)))
                      r.val (traceHead (envTr env (o2 lVar) (fun c t => o2 (drVar c t)))
                        (envTr env (o2 lVar) (fun c t => o2 (dlVar c t)))
                        r.val (b.val * (env (o2 lVar)).val + (env offV).val))
                      (b.val * (env (o2 lVar)).val + (env offV).val))) ∧
                ((qb.val = 1) ↔
                  (3 ≤ n ∧ (env (o2 lVar)).val = Nat.log2 (n - 1) ∧ (env offV).val < (env (o2 lVar)).val ∧
                    traceQueryPred M q.val n (fun a => env (o2 (argV a)))
                      (envTr env (o2 lVar) (fun c r => o2 (wrVar c r)))
                      (envTr env (o2 lVar) (fun c r => o2 (drVar c r)))
                      (envTr env (o2 lVar) (fun c r => o2 (dlVar c r)))
                      (b.val * (env (o2 lVar)).val + (env offV).val))) ∧
                let res := M.step q.val (fun r => bitPred scIdx.val r) (decide (qb.val = 1))
                ((env offV).val < (env (o2 lVar)).val ∧
                  traceNextSt env (o2 lVar) (fun c j => o2 (stVar c j)) b (env offV).val res.1) ∧
                ∀ r : Fin R,
                  bitPred (env (o2 (wrVar b r))).val (env offV).val = res.2.1 r.val ∧
                  bitPred (env (o2 (drVar b r))).val (env offV).val = decide (res.2.2 r.val = .right) ∧
                  bitPred (env (o2 (dlVar b r))).val (env offV).val = decide (res.2.2 r.val = .left)) :=
              fun scIdx qb =>
                let res := M.step q.val (fun r => bitPred scIdx.val r) (decide (qb.val = 1))
                let qNext : Fin Q := ⟨res.1, M.hStepState q.val _ _ q.isLt⟩
                (FODef.finAll _ fun r : Fin R =>
                  (if hb : bitPred scIdx.val r.val = true then FODef.true.ofIff (fun _ _ _ => by simp [hb])
                   else FODef.false.ofIff (fun _ _ _ => by simp [hb])).iff
                  (foTapeBitAtHead_def (fun c t => o2 (wrVar c t)) (fun c t => o2 (drVar c t))
                    (fun c t => o2 (dlVar c t)) (o2 lVar) offV r b)).and
                (((if hq1 : qb.val = 1 then FODef.true.ofIff (fun _ _ _ => by simp [hq1])
                   else FODef.false.ofIff (fun _ _ _ => by simp [hq1])).iff (hQuery q b)).and
                 ((hNextSt qNext b).and
                  (FODef.finAll _ fun r : Fin R =>
                    (hBitBool (o2 (wrVar b r)) offV (res.2.1 r.val)).and
                    ((hBitBool (o2 (drVar b r)) offV (decide (res.2.2 r.val = .right))).and
                     (hBitBool (o2 (dlVar b r)) offV (decide (res.2.2 r.val = .left)))))))
            have hFull := (hStateEq o2 q b offV).and
              ((foGe3_def.and ((foLog2Pred_def (o2 lVar)).and (FODef.lt offV (o2 lVar)))).imp
                (FODef.finAny _ fun scIdx => FODef.finAny _ fun qb => hScQb scIdx qb))
            refine hFull.ofIff (fun n _ env => ?_)
            dsimp only [traceStepBody]; rw [hh]; constructor
            · rintro ⟨hst, himp⟩; refine ⟨hst, fun hn3 hl hoff => ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩⟩
              rcases himp ⟨hn3, hl, hoff⟩ with ⟨scIdx, qb, hsc, hqb, ⟨_, hnx⟩, htr⟩
              refine ⟨scIdx, qb, fun r => ⟨fun h => ((hsc r).mp h).2.2.2, fun h => (hsc r).mpr ⟨hn3, hl, hoff, h⟩⟩,
                ⟨fun h => (hqb.mp h).2.2.2, fun h => hqb.mpr ⟨hn3, hl, hoff, h⟩⟩, hnx, htr⟩
            · rintro ⟨hst, himp⟩; refine ⟨hst, fun ⟨hn3, hl, hoff⟩ => ?_⟩
              rcases (himp hn3 hl hoff).2 rfl with ⟨scIdx, qb, hsc, hqb, hnx, htr⟩
              refine ⟨scIdx, qb, fun r => ⟨fun h => ⟨hn3, hl, hoff, (hsc r).mp h⟩, fun h => (hsc r).mpr h.2.2.2⟩,
                ⟨fun h => ⟨hn3, hl, hoff, hqb.mp h⟩, fun h => hqb.mpr h.2.2.2⟩, ⟨hoff, hnx⟩, htr⟩
          · have hFull := (hStateEq o2 q b offV).and
              ((foGe3_def.and ((foLog2Pred_def (o2 lVar)).and (FODef.lt offV (o2 lVar)))).imp
                ((hNextSt q b).and
                  (FODef.finAll _ fun r : Fin R =>
                    ((FODef.bit (o2 (wrVar b r)) offV).iff
                      (foTapeBitAtHead_def (fun c t => o2 (wrVar c t)) (fun c t => o2 (drVar c t))
                        (fun c t => o2 (dlVar c t)) (o2 lVar) offV r b)).and
                    ((hBitBool (o2 (drVar b r)) offV false).and (hBitBool (o2 (dlVar b r)) offV false)))))
            refine hFull.ofIff (fun n _ env => ?_)
            dsimp only [traceStepBody]; rw [hh]; constructor
            · rintro ⟨hst, himp⟩; refine ⟨hst, fun hn3 hl hoff => ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩⟩
              rcases himp ⟨hn3, hl, hoff⟩ with ⟨⟨_, hnx⟩, htr⟩
              refine ⟨hnx, fun r => ⟨⟨fun h => ((htr r).1.mp h).2.2.2, fun h => (htr r).1.mpr ⟨hn3, hl, hoff, h⟩⟩,
                (htr r).2⟩⟩
            · rintro ⟨hst, himp⟩; refine ⟨hst, fun ⟨hn3, hl, hoff⟩ => ?_⟩
              rcases (himp hn3 hl hoff).1 rfl with ⟨hnx, htr⟩
              refine ⟨⟨hoff, hnx⟩, fun r => ⟨⟨fun h => ⟨hn3, hl, hoff, (htr r).1.mp h⟩, fun h => (htr r).1.mpr h.2.2.2⟩,
                (htr r).2⟩⟩
      have hOuter := (foGe3_def.and ((foLog2Pred_def (o2 lVar)).and ((FODef.lt offV (o2 lVar)).and hStepLT))).imp
        (hDisj.and (FODef.finAny _ hQCase))
      refine hOuter.ofIff (fun n _ env => ?_)
      dsimp only; constructor
      · intro h hn3 hl hoff hlt
        rcases h ⟨hn3, hl, hoff, hlt⟩ with ⟨hdisj, q, hst, hq⟩
        exact ⟨hdisj, q, hst, hq hn3 hl hoff⟩
      · intro h ⟨hn3, hl, hoff, hlt⟩
        rcases h hn3 hl hoff hlt with ⟨hdisj, q, hst, hq⟩
        exact ⟨hdisj, q, hst, fun _ _ _ => hq⟩
  -- Assemble the `n ≥ 3` existential trace formula in context `k`.
  let m1 := m + 1; let o1 : Fin m → Fin m1 := fun i => i.castSucc; let offT1 : Fin m1 := Fin.last m
  have hForBT : ∀ bT : Fin C, FOArithDef (k := m) (fun n env =>
      ∃ offT : Fin n,
        3 ≤ n ∧ (env lVar).val = Nat.log2 (n - 1) ∧
        M.timeBound n = bT.val * (env lVar).val + offT.val ∧ offT.val < (env lVar).val ∧
        (∀ j : Fin B, bitPred (env (stVar ⟨0, hCpos⟩ j)).val 0 = bitPred M.initState j.val) ∧
        (∃ q : Fin Q, M.accept q.val = true ∧
          ∀ j : Fin B, bitPred (env (stVar bT j)).val offT.val = bitPred q.val j.val) ∧
        ∀ b : Fin C, ∀ off : Fin n, off.val < (env lVar).val →
          (b.val < bT.val ∨ (b.val = bT.val ∧ off.val < offT.val)) →
          (∀ r : Fin R, ¬ (bitPred (env (drVar b r)).val off.val = true ∧
            bitPred (env (dlVar b r)).val off.val = true)) ∧
          ∃ q : Fin Q,
            (∀ j : Fin B, bitPred (env (stVar b j)).val off.val = bitPred q.val j.val) ∧
            traceStepBody M env argV lVar stVar wrVar drVar dlVar b off.val q) :=
    fun bT => by
      have hInit0 := ((foZero_def offV).and (hStateEq o2 ⟨M.initState, M.hInit⟩ ⟨0, hCpos⟩ offV)).ex
      have hAccQ : ∀ q : Fin Q, FOArithDef (k := m1) (fun _ env =>
          M.accept q.val = true ∧
          ∀ j : Fin B, bitPred (env (o1 (stVar bT j))).val (env offT1).val = bitPred q.val j.val) := fun q =>
        if hacc : M.accept q.val = true then (hStateEq o1 q bT offT1).ofIff (fun _ _ _ => by simp [hacc])
        else FODef.false.ofIff (fun _ _ _ => by simp [hacc])
      have hAcc := FODef.finAny _ hAccQ
      have hAllSteps := FODef.finAll _ fun b : Fin C => (hStepAt bT b).all
      have hExOffT := ((foTimeBoundSplit_def M.timeCoeff M.timeConst (o1 lVar) offT1 bT.val).and
        (hInit0.and (hAcc.and hAllSteps))).ex
      refine hExOffT.ofIff (fun n _ env => ?_)
      have htr2 : ∀ (offT off : Fin n) (tr : Fin C → Fin R → Fin m),
          envTr (snocEnv (snocEnv env offT) off) (o2 lVar) (fun c r => o2 (tr c r)) = envTr env lVar tr :=
        fun offT off tr => by funext r' u; unfold envTr; simp [o2]
      dsimp only; constructor
      · rintro ⟨offT, ⟨hn3, hl, htb, hoffT⟩, ⟨z, hz0, hinit⟩, ⟨qA, haccA, hstA⟩, hsteps⟩
        simp only [o1, o2, offT1, offV, snocEnv_finLast, snocEnv_castSucc] at hl htb hoffT hz0 hinit hstA
        refine ⟨offT, hn3, hl, htb, hoffT, fun j => by rw [hz0] at hinit; exact hinit j, ⟨qA, haccA, hstA⟩,
          fun b off hoff hlt => ?_⟩
        have h1 := hsteps b off hn3 (by simpa [o2] using hl) (by simpa [o2, offV] using hoff)
          (by simpa [offV, offTV] using hlt)
        simpa only [traceStepBody, traceNextSt, traceQueryPred, o2, offV, offTV,
          snocEnv_finLast, snocEnv_castSucc, htr2] using h1
      · rintro ⟨offT, hn3, hl, htb, hoffT, hinit, ⟨qA, haccA, hstA⟩, hsteps⟩
        refine ⟨offT, ⟨hn3, by simpa [o1] using hl, by simpa [o1, offT1, DlogtimeMachine.timeBound] using htb,
            by simpa [o1, offT1] using hoffT⟩,
          ⟨⟨0, by omega⟩, by simp [offV], fun j => by simpa [o2, offV] using hinit j⟩,
          ⟨qA, haccA, fun j => by simpa [o1, offT1] using hstA j⟩,
          fun b off hn3' hl' hoff' hlt' => ?_⟩
        simp only [traceStepBody, traceNextSt, traceQueryPred, o2, offV, offTV,
          snocEnv_finLast, snocEnv_castSucc, htr2] at hl' hoff' hlt' ⊢
        exact hsteps b off hoff' hlt'
  have hGe3 : FOArithDef (k := k) (fun n args => 3 ≤ n ∧ M.eval n args = true) := by
    refine (FODef.finAny _ hForBT).exTuple.ofIff (fun n _ args => ?_)
    have hArg : ∀ (vs : Fin (1 + V) → Fin n) (a : Fin k), appendEnv args vs (argV a) = args a := fun vs a => by
      unfold appendEnv; simp [argV, a.isLt]
    dsimp only; constructor
    · rintro ⟨vs, bT, offT, hn3, hl, htb, hoffT, hinit, ⟨qA, haccA, hstA⟩, hsteps⟩
      let env := appendEnv args vs
      have hL1 : 1 ≤ (env lVar).val := by dsimp only [env]; rw [hl]; exact (ge3_log2_bounds hn3).1
      have htb' : M.timeBound n = bT.val * (env lVar).val + offT.val := htb
      have hoffT' : offT.val < (env lVar).val := hoffT
      refine ⟨hn3, (dlogtime_trace_iff M n args).mpr ?_⟩
      let st := envSt env lVar stVar
      let wr := envTr env lVar wrVar
      let dr := envTr env lVar drVar
      let dl := envTr env lVar dlVar
      have hTlt : M.timeBound n < C * (env lVar).val := by
        rw [htb']
        have h1 : (bT.val + 1) * (env lVar).val ≤ C * (env lVar).val := Nat.mul_le_mul_right _ bT.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hStChunk : ∀ (b : Fin C) (off : Nat) (hoff : off < (env lVar).val) (q : Fin Q),
          (∀ j : Fin B, bitPred (env (stVar b j)).val off = bitPred q.val j.val) →
          st (b.val * (env lVar).val + off) = q.val := fun b off hoff q hall =>
        (envSt_eq_iff env lVar stVar b off hoff q.val (Nat.lt_trans q.isLt (lt_two_pow_bitLen Q))).mpr hall
      have hSplitU : ∀ u < M.timeBound n, ∃ (b : Fin C) (off : Fin n),
          b.val * (env lVar).val + off.val = u ∧ off.val < (env lVar).val ∧
          (b.val < bT.val ∨ (b.val = bT.val ∧ off.val < offT.val)) := fun u hu => by
        have hdivLt : u / (env lVar).val < C :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using Nat.lt_trans hu hTlt)
        refine ⟨⟨u / (env lVar).val, hdivLt⟩,
          ⟨u % (env lVar).val, Nat.lt_trans (Nat.mod_lt u (by omega)) (env lVar).isLt⟩,
          by rw [Nat.mul_comm]; exact Nat.div_add_mod u (env lVar).val, Nat.mod_lt u (by omega), ?_⟩
        by_cases h1 : u / (env lVar).val < bT.val
        · exact Or.inl h1
        · by_cases h2 : u / (env lVar).val = bT.val
          · have hdm : u / (env lVar).val * (env lVar).val + u % (env lVar).val = u := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod u (env lVar).val
            exact Or.inr ⟨h2, by dsimp only; rw [h2] at hdm; omega⟩
          · exfalso; have := Nat.mul_le_mul_right (env lVar).val (show bT.val + 1 ≤ u / (env lVar).val by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            have hdm := Nat.div_add_mod u (env lVar).val
            rw [Nat.mul_comm] at hdm; omega
      have hStLt : ∀ u ≤ M.timeBound n, st u < Q := by
        intro u hu
        by_cases huT : u = M.timeBound n
        · rw [huT, htb', hStChunk bT offT.val hoffT' qA hstA]; exact qA.isLt
        · rcases hSplitU u (by omega) with ⟨b, off, huEq, hoffLt, hord⟩
          rcases hsteps b off hoffLt hord with ⟨_, q, hstQ, _, _⟩
          rw [← huEq, hStChunk b off.val hoffLt q hstQ]; exact q.isLt
      refine ⟨st, wr, dr, dl, ?_, hStLt, ?_, ?_, ?_⟩
      · have := hStChunk ⟨0, hCpos⟩ 0 (by omega) ⟨M.initState, M.hInit⟩ hinit
        simpa using this
      · intro r hr u hu
        rcases hSplitU u hu with ⟨b, off, huEq, hoffLt, hord⟩
        have hdisj := (hsteps b off hoffLt hord).1 ⟨r, hr⟩
        dsimp only [dr, dl]; rw [← huEq, envTr_chunk env lVar drVar ⟨r, hr⟩ b off.val hoffLt,
          envTr_chunk env lVar dlVar ⟨r, hr⟩ b off.val hoffLt]
        exact hdisj
      · intro u hu
        rcases hSplitU u hu with ⟨b, off, huEq, hoffLt, hord⟩
        rcases hsteps b off hoffLt hord with ⟨_, q, hstQ, hHalt, hNonHalt⟩
        have hstU : st u = q.val := by rw [← huEq]; exact hStChunk b off.val hoffLt q hstQ
        have hNextEq : ∀ q' : Fin Q,
            ((off.val + 1 < (env lVar).val ∧
              ∀ j : Fin B, bitPred (env (stVar b j)).val (off.val + 1) = bitPred q'.val j.val) ∨
             (off.val + 1 = (env lVar).val ∧ ∃ hb1 : b.val + 1 < C,
               ∀ j : Fin B, bitPred (env (stVar ⟨b.val + 1, hb1⟩ j)).val 0 = bitPred q'.val j.val)) →
            st (u + 1) = q'.val := fun q' hbr => by
          rcases hbr with ⟨hlt1, hst1⟩ | ⟨heq1, hb1, hst1⟩
          · rw [show u + 1 = b.val * (env lVar).val + (off.val + 1) by omega]
            exact hStChunk b (off.val + 1) hlt1 q' hst1
          · rw [show u + 1 = (b.val + 1) * (env lVar).val + 0 by rw [Nat.add_mul, Nat.one_mul]; omega]
            exact hStChunk ⟨b.val + 1, hb1⟩ 0 (by omega) q' hst1
        rw [hstU]; constructor
        · intro hh
          rcases hHalt hh with ⟨hnx, htr⟩
          refine ⟨hNextEq q hnx, fun r hr => ?_⟩
          have hr1 := htr ⟨r, hr⟩
          dsimp only [wr, dr, dl]; rw [← huEq, envTr_chunk env lVar wrVar ⟨r, hr⟩ b off.val hoffLt,
            envTr_chunk env lVar drVar ⟨r, hr⟩ b off.val hoffLt,
            envTr_chunk env lVar dlVar ⟨r, hr⟩ b off.val hoffLt]
          exact hr1
        · intro hh
          rcases hNonHalt hh with ⟨scIdx, qb, hsc, hqb, hnx, htr⟩
          refine ⟨fun r => bitPred scIdx.val r, decide (qb.val = 1), fun r hr => ?_, ?_,
            hNextEq ⟨(M.step q.val (fun r => bitPred scIdx.val r) (decide (qb.val = 1))).1,
              M.hStepState q.val _ _ q.isLt⟩ hnx, fun r hr => ?_⟩
          · rw [← huEq]; exact hsc ⟨r, hr⟩
          · simp only [decide_eq_true_eq]; rw [hqb, ← huEq]
            dsimp only [wr, dr, dl, env]; unfold traceQueryPred; simp only [hArg]
          · dsimp only [wr, dr, dl]; rw [← huEq, envTr_chunk env lVar wrVar ⟨r, hr⟩ b off.val hoffLt,
              envTr_chunk env lVar drVar ⟨r, hr⟩ b off.val hoffLt,
              envTr_chunk env lVar dlVar ⟨r, hr⟩ b off.val hoffLt]
            exact htr ⟨r, hr⟩
      · rw [htb, hStChunk bT offT.val hoffT qA hstA]; exact haccA
    · rintro ⟨hn3, heval⟩
      rcases (dlogtime_trace_iff M n args).mp heval with ⟨st, wr, dr, dl, hst0, hstLt, hdisj, hstep, hacc⟩
      have ⟨hL1, _, _, hbl3L⟩ := ge3_log2_bounds hn3
      have ⟨h2L, _, hL1n⟩ := log2_pred_bounds (n := n) (by omega)
      let L := Nat.log2 (n - 1)
      have hTlt : M.timeBound n < C * L := by
        unfold DlogtimeMachine.timeBound
        have h1 : M.timeCoeff * bitLen n ≤ M.timeCoeff * (3 * L) := Nat.mul_le_mul_left _ hbl3L
        have h2 : M.timeConst ≤ M.timeConst * L := Nat.le_mul_of_pos_right _ hL1
        have h3 : M.timeCoeff * (3 * L) = 3 * M.timeCoeff * L := by rw [← Nat.mul_assoc, Nat.mul_comm M.timeCoeff 3]
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      let bTv := M.timeBound n / L; let offTv := M.timeBound n % L
      have hbTlt : bTv < C := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hTlt)
      have hoffTlt : offTv < L := Nat.mod_lt _ (by omega)
      -- Pack every bit-plane into `Fin n` (`< 2 ^ L < n`).
      let planeVal : Fin V → Nat := fun idx =>
        let b := idx.val / stride
        let d := idx.val % stride
        if d < B then packBitPlane (fun t => st (b * L + t)) d L
        else if d < B + R then packBitPlane (fun t => if wr (d - B) (b * L + t) then 1 else 0) 0 L
        else if d < B + 2 * R then packBitPlane (fun t => if dr (d - B - R) (b * L + t) then 1 else 0) 0 L
        else packBitPlane (fun t => if dl (d - B - 2 * R) (b * L + t) then 1 else 0) 0 L
      have hPlaneLt : ∀ idx : Fin V, planeVal idx < n := fun idx => by
        dsimp only [planeVal]; split
        · exact Nat.lt_trans (packBitPlane_lt _ _ L) h2L
        · split
          · exact Nat.lt_trans (packBitPlane_lt _ _ L) h2L
          · split
            · exact Nat.lt_trans (packBitPlane_lt _ _ L) h2L
            · exact Nat.lt_trans (packBitPlane_lt _ _ L) h2L
      let vs : Fin (1 + V) → Fin n := fun i =>
        if h0 : i.val = 0 then ⟨L, by omega⟩
        else ⟨planeVal ⟨i.val - 1, by omega⟩, hPlaneLt _⟩
      let env := appendEnv args vs
      have hEnvL : (env lVar).val = L := by
        unfold env appendEnv; simp [lVar, vs]
      have hEnvPlane : ∀ (b : Fin C) (d : Nat) (hd : d < stride),
          (env ⟨k + 1 + (b.val * stride + d), hIdxLt b d hd⟩).val =
            planeVal ⟨b.val * stride + d, by
              have h1 : (b.val + 1) * stride ≤ C * stride := Nat.mul_le_mul_right stride b.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [V]; omega⟩ := by
        intro b d hd; unfold env appendEnv
        have hnot : ¬ (k + 1 + (b.val * stride + d) < k) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : k + 1 + (b.val * stride + d) - k = 1 + (b.val * stride + d) := by omega
        simp [vs, hsub]
      have hBpos : 0 < B := by dsimp only [B]; unfold bitLen; omega
      have hPlaneDM : ∀ (b : Fin C) (d : Nat), d < stride →
          (b.val * stride + d) / stride = b.val ∧ (b.val * stride + d) % stride = d := fun b d hd =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]⟩
      have hStBit : ∀ (b : Fin C) (j : Fin B) (t : Nat), t < L →
          bitPred (env (stVar b j)).val t = bitPred (st (b.val * L + t)) j.val := fun b j t ht => by
        have ⟨hd, hm⟩ := hPlaneDM b j.val (by omega)
        rw [hEnvPlane b j.val (by omega)]; dsimp only [planeVal]; rw [hd, hm]
        simp only [j.isLt, ↓reduceIte, bitPred_packBitPlane _ _ _ _ ht]
      have hWrBit : ∀ (b : Fin C) (r : Fin R) (t : Nat), t < L →
          bitPred (env (wrVar b r)).val t = wr r.val (b.val * L + t) := fun b r t ht => by
        have ⟨hd, hm⟩ := hPlaneDM b (B + r.val) (by omega)
        rw [hEnvPlane b (B + r.val) (by omega)]; dsimp only [planeVal]; rw [hd, hm]
        simp only [show ¬ (B + r.val < B) by omega, show B + r.val < B + R by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, bitPred_packBitPlane _ _ _ _ ht]
        cases wr r.val (b.val * L + t) <;> decide
      have hDrBit : ∀ (b : Fin C) (r : Fin R) (t : Nat), t < L →
          bitPred (env (drVar b r)).val t = dr r.val (b.val * L + t) := fun b r t ht => by
        have ⟨hd, hm⟩ := hPlaneDM b (B + R + r.val) (by omega)
        rw [hEnvPlane b (B + R + r.val) (by omega)]; dsimp only [planeVal]; rw [hd, hm]
        simp only [show ¬ (B + R + r.val < B) by omega, show ¬ (B + R + r.val < B + R) by omega,
          show B + R + r.val < B + 2 * R by omega, show B + R + r.val - B - R = r.val by omega, ↓reduceIte,
          bitPred_packBitPlane _ _ _ _ ht]
        cases dr r.val (b.val * L + t) <;> decide
      have hDlBit : ∀ (b : Fin C) (r : Fin R) (t : Nat), t < L →
          bitPred (env (dlVar b r)).val t = dl r.val (b.val * L + t) := fun b r t ht => by
        have ⟨hd, hm⟩ := hPlaneDM b (B + 2 * R + r.val) (by omega)
        rw [hEnvPlane b (B + 2 * R + r.val) (by omega)]; dsimp only [planeVal]; rw [hd, hm]
        simp only [show ¬ (B + 2 * R + r.val < B) by omega, show ¬ (B + 2 * R + r.val < B + R) by omega,
          show ¬ (B + 2 * R + r.val < B + 2 * R) by omega, show B + 2 * R + r.val - B - 2 * R = r.val by omega,
          ↓reduceIte, bitPred_packBitPlane _ _ _ _ ht]
        cases dl r.val (b.val * L + t) <;> decide
      have hTrEq : ∀ r < R, ∀ u < C * L,
          envTr env lVar wrVar r u = wr r u ∧ envTr env lVar drVar r u = dr r u ∧
          envTr env lVar dlVar r u = dl r u := by
        intro r hr u hu
        have hdivLt : u / L < C := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hu)
        let b : Fin C := ⟨u / L, hdivLt⟩
        have huEq : b.val * L + u % L = u := by dsimp only [b]; rw [Nat.mul_comm]; exact Nat.div_add_mod u L
        have huEq' : b.val * (env lVar).val + u % L = u := by rw [hEnvL]; exact huEq
        have hmodLt : u % L < (env lVar).val := by rw [hEnvL]; exact Nat.mod_lt u (by omega)
        refine ⟨?_, ?_, ?_⟩
        · conv_lhs => rw [← huEq']
          rw [envTr_chunk env lVar wrVar ⟨r, hr⟩ b (u % L) hmodLt, hWrBit b ⟨r, hr⟩ (u % L) (by omega), huEq]
        · conv_lhs => rw [← huEq']
          rw [envTr_chunk env lVar drVar ⟨r, hr⟩ b (u % L) hmodLt, hDrBit b ⟨r, hr⟩ (u % L) (by omega), huEq]
        · conv_lhs => rw [← huEq']
          rw [envTr_chunk env lVar dlVar ⟨r, hr⟩ b (u % L) hmodLt, hDlBit b ⟨r, hr⟩ (u % L) (by omega), huEq]
      have hHeadEq : ∀ r < R, ∀ u ≤ C * L,
          traceHead (envTr env lVar drVar) (envTr env lVar dlVar) r u = traceHead dr dl r u := by
        intro r hr u hu
        have hcnt : ∀ (u' : Nat) (f g : Nat → Bool), (∀ t < u', f t = g t) →
            countBoolPrefix f u' = countBoolPrefix g u' := fun u' => by
          induction u' with
          | zero => intros; rfl
          | succ u' ih =>
              intro f g hfg; unfold countBoolPrefix
              rw [ih f g (fun t ht => hfg t (by omega)), hfg u' (Nat.lt_succ_self _)]
        unfold traceHead
        rw [hcnt u _ _ (fun t ht => (hTrEq r hr t (by omega)).2.1),
          hcnt u _ _ (fun t ht => (hTrEq r hr t (by omega)).2.2)]
      have hTapeEq : ∀ r < R, ∀ p : Int, ∀ u ≤ C * L,
          traceTapeBit (envTr env lVar wrVar) (envTr env lVar drVar) (envTr env lVar dlVar) r p u ↔
            traceTapeBit wr dr dl r p u := fun r hr p u hu => by
        unfold traceTapeBit; constructor
        · rintro ⟨t', ht', hh', hwr', hno⟩
          refine ⟨t', ht', by rwa [← hHeadEq r hr t' (by omega)], by rwa [← (hTrEq r hr t' (by omega)).1],
            fun t'' h1 h2 => by rw [← hHeadEq r hr t'' (by omega)]; exact hno t'' h1 h2⟩
        · rintro ⟨t', ht', hh', hwr', hno⟩
          refine ⟨t', ht', by rwa [hHeadEq r hr t' (by omega)], by rwa [(hTrEq r hr t' (by omega)).1],
            fun t'' h1 h2 => by rw [hHeadEq r hr t'' (by omega)]; exact hno t'' h1 h2⟩
      have hTdm : M.timeBound n = bTv * L + offTv := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ L).symm
      refine ⟨vs, ⟨bTv, hbTlt⟩, ⟨offTv, by omega⟩, hn3, hEnvL, by rw [hEnvL]; exact hTdm,
        by rw [hEnvL]; exact hoffTlt, fun j => by simpa [hst0] using hStBit ⟨0, hCpos⟩ j 0 (by omega),
        ⟨⟨st (M.timeBound n), hstLt _ (Nat.le_refl _)⟩, hacc,
          fun j => by rw [hStBit ⟨bTv, hbTlt⟩ j offTv hoffTlt, ← hTdm]⟩, fun b off hoff hlt => ?_⟩
      let u := b.val * L + off.val
      have hoffL : off.val < L := by rw [← hEnvL]; exact hoff
      have huLt : u < M.timeBound n := by
        dsimp only [u]; rw [hTdm]
        rcases hlt with h1 | ⟨h1, h2⟩
        · dsimp only at h1
          have : b.val + 1 ≤ bTv := h1
          have := Nat.mul_le_mul_right L this; rw [Nat.add_mul, Nat.one_mul] at this; omega
        · dsimp only at h1 h2; rw [h1]; omega
      have hNextPack : ∀ qNext : Nat, st (u + 1) = qNext →
          (off.val + 1 < (env lVar).val ∧
            ∀ j : Fin B, bitPred (env (stVar b j)).val (off.val + 1) = bitPred qNext j.val) ∨
          (off.val + 1 = (env lVar).val ∧
            ∃ hb1 : b.val + 1 < C,
              ∀ j : Fin B, bitPred (env (stVar ⟨b.val + 1, hb1⟩ j)).val 0 = bitPred qNext j.val) := by
        intro qNext hst1; rw [hEnvL]
        by_cases hlt1 : off.val + 1 < L
        · left; refine ⟨hlt1, fun j => ?_⟩
          rw [hStBit b j (off.val + 1) hlt1, show b.val * L + (off.val + 1) = u + 1 by omega, hst1]
        · right
          have heq1 : off.val + 1 = L := by omega
          have hb1 : b.val + 1 < C := by
            have h1 : (b.val + 1) * L = u + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
            by_cases hc : b.val + 1 < C; · exact hc
            · have := Nat.mul_le_mul_right L (show C ≤ b.val + 1 by omega); omega
          refine ⟨heq1, hb1, fun j => ?_⟩
          rw [hStBit ⟨b.val + 1, hb1⟩ j 0 (by omega),
            show (b.val + 1) * L + 0 = u + 1 by rw [Nat.add_mul, Nat.one_mul]; omega, hst1]
      refine ⟨fun r => ?_, ⟨st u, hstLt u (Nat.le_of_lt huLt)⟩,
        fun j => hStBit b j off.val hoffL, fun hh => ?_, fun hh => ?_⟩
      · rw [hDrBit b r off.val hoffL, hDlBit b r off.val hoffL]
        exact hdisj r.val r.isLt u huLt
      · rcases (hstep u huLt).1 hh with ⟨hst1, htr1⟩
        refine ⟨hNextPack (st u) hst1, fun r => ?_⟩
        rw [hEnvL, hWrBit b r off.val hoffL, hDrBit b r off.val hoffL, hDlBit b r off.val hoffL,
          hHeadEq r.val r.isLt u (by omega), hTapeEq r.val r.isLt _ u (by omega)]
        exact htr1 r.val r.isLt
      · rcases (hstep u huLt).2 hh with ⟨sc, qb, hsc, hqb, hst1, htr1⟩
        let scIdx : Fin (2 ^ R) := ⟨bitsVal sc R, by
          have hlt2 : ∀ r, bitsVal sc r < 2 ^ r := fun r => by
            induction r with
            | zero => simp [bitsVal]
            | succ r ih => unfold bitsVal; cases sc r <;> simp [boolNat, Nat.pow_succ, Nat.mul_two] <;> omega
          exact hlt2 R⟩
        have hscBit : ∀ r < R, bitPred scIdx.val r = sc r := fun r hr => bitPred_bitsVal hr
        have hloc := M.hStepLocal (st u) (fun r => bitPred scIdx.val r) sc qb (hstLt u (Nat.le_of_lt huLt)) hscBit
        let qbF : Fin 2 := if qb then ⟨1, by decide⟩ else ⟨0, by decide⟩
        have hqbEq : decide (qbF.val = 1) = qb := by cases qb <;> decide
        refine ⟨scIdx, qbF, fun r => ?_, ?_, ?_, fun r => ?_⟩
        · rw [hEnvL, hscBit r.val r.isLt, hHeadEq r.val r.isLt u (by omega), hTapeEq r.val r.isLt _ u (by omega)]
          exact hsc r.val r.isLt
        · have h1 : qbF.val = 1 ↔ qb = true := by cases qb <;> simp [qbF]
          rw [h1, hqb, hEnvL]; unfold traceQueryPred
          have hqt := M.hQueryTape (st u) (hstLt u (Nat.le_of_lt huLt))
          cases hqk : M.queryOf (st u) with
          | none => rfl
          | argAtTape t a =>
              rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
              simp only [hArg]; constructor
              · rintro ⟨idx, hi, hall, hb⟩
                exact ⟨idx, hi, fun p hp => (hall p hp).trans (hTapeEq t hqt (p : Int) u (by omega)).symm, hb⟩
              · rintro ⟨idx, hi, hall, hb⟩
                exact ⟨idx, hi, fun p hp => (hall p hp).trans (hTapeEq t hqt (p : Int) u (by omega)), hb⟩
          | argAtHead t a =>
              rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
              have hhd := hHeadEq t hqt u (by omega); dsimp only [env, u] at hhd
              simp only [hArg, hhd]; rfl
          | lenAtHead t =>
              rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
              have hhd := hHeadEq t hqt u (by omega); dsimp only [env, u] at hhd
              simp only [hhd]; rfl
          | headLtBitLen t =>
              rw [hqk] at hqt; dsimp only [QueryKind.tapeIdx] at hqt
              have hhd := hHeadEq t hqt u (by omega); dsimp only [env, u] at hhd
              simp only [hhd]; rfl
        · rw [hqbEq, hloc.1]; exact hNextPack _ hst1
        · rw [hqbEq, hWrBit b r off.val hoffL, hDrBit b r off.val hoffL, hDlBit b r off.val hoffL,
            (hloc.2 r.val r.isLt).1, (hloc.2 r.val r.isLt).2]
          exact htr1 r.val r.isLt
  -- Combine `n = 2` (`fo_finite_n2`) and `n ≥ 3` (`hGe3`).
  refine (foGe2_def.imp ((fo_finite_n2 (fun args => M.eval 2 args)).or hGe3)).ofIff (fun n _ args => ?_)
  dsimp only; constructor
  · intro himp hn2
    rcases himp hn2 with ⟨rfl, h2⟩ | ⟨_, h3⟩
    · have heq : (fun i => (⟨(args i).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = args :=
        funext fun i => Fin.ext (Nat.mod_eq_of_lt (args i).isLt)
      rwa [heq] at h2
    · exact h3
  · intro heval hn2
    by_cases hn3 : 3 ≤ n
    · exact Or.inr ⟨hn3, heval hn2⟩
    · have hn2eq : n = 2 := by omega
      subst hn2eq; left; refine ⟨rfl, ?_⟩
      have heq : (fun i => (⟨(args i).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = args :=
        funext fun i => Fin.ext (Nat.mod_eq_of_lt (args i).isLt)
      rw [heq]; exact heval (Nat.le_refl 2)

/-- Every `DLOGTIME`-computable predicate on `n ≥ 2` is definable in `FO[<, Bit]`. -/
theorem dlogtimePredGe2_in_foBit {k : Nat} {P : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) :
    FOArithDef (k := k) (fun n args => 2 ≤ n → P n args = true) := by
  rcases hP with ⟨M, _, hM⟩
  exact (dlogtimeMachine_in_foBit M).ofIff (fun n _ args => by
    dsimp only; constructor <;> intro h hn2 <;> [rw [← hM n hn2 args]; rw [hM n hn2 args]] <;> exact h hn2)

/-! ## Section 2: BIS (1990) Flagship Equivalence Theorems (`AC⁰ = FO[<, Bit]`, `TC⁰ = FOM`, `AC⁰[m] = FO + MOD_m`) -/

private def liftMap1 {a b : Nat} (g : Fin a → Fin b) : Fin (a + 1) → Fin (b + 1) :=
  fun i => if h : i.val < a then (g ⟨i.val, h⟩).castSucc else Fin.last b

private def liftMapR (r : Nat) {a b : Nat} (g : Fin a → Fin b) : Fin (a + r) → Fin (b + r) :=
  fun i => if h : i.val < a then ⟨(g ⟨i.val, h⟩).val, by omega⟩ else ⟨b + (i.val - a), by omega⟩

private def substFOM {a b : Nat} (g : Fin a → Fin b) : FOMForm a → FOMForm b
  | .input x => .input (g x)
  | .eq x y => .eq (g x) (g y)
  | .lt x y => .lt (g x) (g y)
  | .bit x y => .bit (g x) (g y)
  | .const c => .const c
  | .not ψ => .not (substFOM g ψ)
  | .and ψ₁ ψ₂ => .and (substFOM g ψ₁) (substFOM g ψ₂)
  | .or ψ₁ ψ₂ => .or (substFOM g ψ₁) (substFOM g ψ₂)
  | .ex ψ => .ex (substFOM (liftMap1 g) ψ)
  | .all ψ => .all (substFOM (liftMap1 g) ψ)
  | .maj r ψ => .maj r (substFOM (liftMapR r g) ψ)

private def substMod {m a b : Nat} (g : Fin a → Fin b) : FOModForm m a → FOModForm m b
  | .input x => .input (g x)
  | .eq x y => .eq (g x) (g y)
  | .lt x y => .lt (g x) (g y)
  | .bit x y => .bit (g x) (g y)
  | .const c => .const c
  | .not ψ => .not (substMod g ψ)
  | .and ψ₁ ψ₂ => .and (substMod g ψ₁) (substMod g ψ₂)
  | .or ψ₁ ψ₂ => .or (substMod g ψ₁) (substMod g ψ₂)
  | .ex ψ => .ex (substMod (liftMap1 g) ψ)
  | .all ψ => .all (substMod (liftMap1 g) ψ)
  | .modQ r ψ => .modQ r (substMod (liftMapR r g) ψ)

private theorem appendEnv_snoc {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n) (v : Fin n) :
    appendEnv env (snocEnv vs v) = snocEnv (appendEnv env vs) v := funext fun i => by
  unfold appendEnv snocEnv
  by_cases h1 : i.val < k
  · simp [h1, show i.val < k + r by omega]
  · by_cases h2 : i.val < k + r
    · simp [h1, h2, show i.val - k < r by omega]
    · simp [h1, h2, show ¬ (i.val - k < r) by omega]

private theorem snoc_appendEnv {n k r : Nat} (env : Fin k → Fin n) (vs : Fin (r + 1) → Fin n) :
    snocEnv (appendEnv env (fun i => vs i.castSucc)) (vs (Fin.last r)) = appendEnv env vs := funext fun i => by
  unfold appendEnv snocEnv
  by_cases h1 : i.val < k
  · simp [h1, show i.val < k + r by omega]
  · by_cases h2 : i.val < k + r
    · simp [h1, h2]
    · simp [h1, h2]; congr 1; exact Fin.ext (by simp [Fin.last]; have := i.isLt; omega)

private theorem liftMap1_snoc {n a b : Nat} (g : Fin a → Fin b) (env : Fin b → Fin n) (v : Fin n) :
    (fun i => snocEnv env v (liftMap1 g i)) = snocEnv (fun i => env (g i)) v := funext fun i => by
  unfold liftMap1 snocEnv; split <;> simp_all

private theorem liftMapR_append {n a b r : Nat} (g : Fin a → Fin b) (env : Fin b → Fin n) (vs : Fin r → Fin n) :
    (fun i => appendEnv env vs (liftMapR r g i)) = appendEnv (fun i => env (g i)) vs := funext fun i => by
  unfold liftMapR appendEnv
  by_cases hlt : i.val < a
  · simp [hlt]
  · simp [hlt, show ¬ (b + (i.val - a) < b) by omega]

private theorem fomOfIff {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOMDef P) (h : ∀ n w env, P n w env ↔ Q n w env) : FOMDef Q :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, fun n w env => (hφ n w env).trans (h n w env)⟩

private theorem fomNot {k : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOMDef P) : FOMDef (fun n w env => ¬ P n w env) :=
  let ⟨φ, hφ⟩ := hP; ⟨.not φ, fun n w env => by simp [evalFOM, ← hφ n w env]⟩

private theorem fomAnd {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOMDef P) (hQ : FOMDef Q) : FOMDef (fun n w env => P n w env ∧ Q n w env) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨.and φ ψ, fun n w env => by simp [evalFOM, hφ n w env, hψ n w env]⟩

private theorem fomOr {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOMDef P) (hQ : FOMDef Q) : FOMDef (fun n w env => P n w env ∨ Q n w env) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨.or φ ψ, fun n w env => by simp [evalFOM, hφ n w env, hψ n w env]⟩

private theorem fomImp {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOMDef P) (hQ : FOMDef Q) : FOMDef (fun n w env => P n w env → Q n w env) :=
  fomOfIff (fomOr (fomNot hP) hQ) (fun _ _ _ => ⟨fun h hp => h.elim (fun hn => absurd hp hn) id,
    fun h => Classical.em _ |>.elim (fun hp => Or.inr (h hp)) Or.inl⟩)

private theorem fomEx {k : Nat} {P : (n : Nat) → BitWord n → (Fin (k + 1) → Fin n) → Prop}
    (hP : FOMDef P) : FOMDef (fun n w env => ∃ v : Fin n, P n w (snocEnv env v)) :=
  let ⟨φ, hφ⟩ := hP; ⟨.ex φ, fun n w env => by simp [evalFOM, finAnyBool_iff, hφ]⟩

private theorem fomExTuple {k : Nat} : ∀ {r : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop},
    FOMDef P → FOMDef (fun n w env => ∃ vs : Fin r → Fin n, P n w (appendEnv env vs))
  | 0, _, hP => fomOfIff hP (fun n _ env => by
      have heq : appendEnv env (Fin.elim0 : Fin 0 → Fin n) = env := funext fun i => by simp [appendEnv]
      exact ⟨fun h => ⟨Fin.elim0, by rwa [heq]⟩, fun ⟨vs, h⟩ => by
        simpa [heq, show vs = Fin.elim0 from funext fun i => Fin.elim0 i] using h⟩)
  | r + 1, _, hP => fomOfIff (fomExTuple (fomEx hP)) (fun _ _ env =>
      ⟨fun ⟨vs, v, hv⟩ => ⟨snocEnv vs v, by rwa [appendEnv_snoc]⟩,
       fun ⟨vs, hvs⟩ => ⟨fun i => vs i.castSucc, vs (Fin.last r), by rwa [snoc_appendEnv]⟩⟩)

private theorem fomAllTuple {k r : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop}
    (hP : FOMDef P) : FOMDef (fun n w env => ∀ vs : Fin r → Fin n, P n w (appendEnv env vs)) :=
  fomOfIff (fomNot (fomExTuple (fomNot hP))) (fun _ _ _ => ⟨fun h vs => Classical.byContradiction fun hn => h ⟨vs, hn⟩,
    fun h ⟨vs, hn⟩ => hn (h vs)⟩)

private theorem fomComp {k m : Nat} (f : Fin k → Fin m)
    {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop} (hP : FOMDef P) :
    FOMDef (fun n w (env : Fin m → Fin n) => P n w (fun i => env (f i))) := by
  have hEval : ∀ {a b : Nat} (g : Fin a → Fin b) (φ : FOMForm a) {n : Nat} (w : BitWord n) (env : Fin b → Fin n),
      evalFOM w env (substFOM g φ) = evalFOM w (fun i => env (g i)) φ := by
    intro a b g φ; induction φ generalizing b with
    | input x => intros; rfl | eq x y => intros; rfl | lt x y => intros; rfl
    | bit x y => intros; rfl | const c => intros; rfl
    | not ψ ih => simp [substFOM, evalFOM, ih]
    | and ψ₁ ψ₂ ih₁ ih₂ => simp [substFOM, evalFOM, ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ => simp [substFOM, evalFOM, ih₁, ih₂]
    | ex ψ ih => intro n w env; simp only [substFOM, evalFOM]; congr 1; funext v; rw [ih, liftMap1_snoc]
    | all ψ ih => intro n w env; simp only [substFOM, evalFOM]; congr 1; funext v; rw [ih, liftMap1_snoc]
    | @maj k' r ψ ih =>
        intro n w env; simp only [substFOM, evalFOM]
        congr 3; unfold countTuples; refine congrArg countFin (funext fun idx => ?_)
        dsimp only; rw [ih, liftMapR_append]
  rcases hP with ⟨φ, hφ⟩; exact ⟨substFOM f φ, fun n w env => by rw [hEval]; exact hφ n w _⟩

private theorem fomToInFOM {L : WordLang}
    (h : FOMDef (k := 0) (fun n w _ => 2 ≤ n → L n w = true)) : InFOM L := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ, fun n hn w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFOM w (emptyEnv n) φ <;> cases hl : L n w
  · rfl
  · exact absurd (hiff.mpr (fun _ => hl)) (by rw [hv]; decide)
  · exact absurd (hiff.mp hv hn) (by rw [hl]; decide)
  · rfl

private theorem fomodOfIff {m k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOModDef m P) (h : ∀ n w env, P n w env ↔ Q n w env) : FOModDef m Q :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, fun n w env => (hφ n w env).trans (h n w env)⟩

private theorem fomodNot {m k : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOModDef m P) : FOModDef m (fun n w env => ¬ P n w env) :=
  let ⟨φ, hφ⟩ := hP; ⟨.not φ, fun n w env => by simp [evalFOMod, ← hφ n w env]⟩

private theorem fomodAnd {m k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOModDef m P) (hQ : FOModDef m Q) : FOModDef m (fun n w env => P n w env ∧ Q n w env) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨.and φ ψ, fun n w env => by simp [evalFOMod, hφ n w env, hψ n w env]⟩

private theorem fomodOr {m k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FOModDef m P) (hQ : FOModDef m Q) : FOModDef m (fun n w env => P n w env ∨ Q n w env) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨.or φ ψ, fun n w env => by simp [evalFOMod, hφ n w env, hψ n w env]⟩

private theorem fomodEx {m k : Nat} {P : (n : Nat) → BitWord n → (Fin (k + 1) → Fin n) → Prop}
    (hP : FOModDef m P) : FOModDef m (fun n w env => ∃ v : Fin n, P n w (snocEnv env v)) :=
  let ⟨φ, hφ⟩ := hP; ⟨.ex φ, fun n w env => by simp [evalFOMod, finAnyBool_iff, hφ]⟩

private theorem fomodExTuple {m k : Nat} : ∀ {r : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop},
    FOModDef m P → FOModDef m (fun n w env => ∃ vs : Fin r → Fin n, P n w (appendEnv env vs))
  | 0, _, hP => fomodOfIff hP (fun n _ env => by
      have heq : appendEnv env (Fin.elim0 : Fin 0 → Fin n) = env := funext fun i => by simp [appendEnv]
      exact ⟨fun h => ⟨Fin.elim0, by rwa [heq]⟩, fun ⟨vs, h⟩ => by
        simpa [heq, show vs = Fin.elim0 from funext fun i => Fin.elim0 i] using h⟩)
  | r + 1, _, hP => fomodOfIff (fomodExTuple (fomodEx hP)) (fun _ _ env =>
      ⟨fun ⟨vs, v, hv⟩ => ⟨snocEnv vs v, by rwa [appendEnv_snoc]⟩,
       fun ⟨vs, hvs⟩ => ⟨fun i => vs i.castSucc, vs (Fin.last r), by rwa [snoc_appendEnv]⟩⟩)

private theorem fomodAllTuple {m k r : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop}
    (hP : FOModDef m P) : FOModDef m (fun n w env => ∀ vs : Fin r → Fin n, P n w (appendEnv env vs)) :=
  fomodOfIff (fomodNot (fomodExTuple (fomodNot hP)))
    (fun _ _ _ => ⟨fun h vs => Classical.byContradiction fun hn => h ⟨vs, hn⟩,
    fun h ⟨vs, hn⟩ => hn (h vs)⟩)

private theorem fomodComp {m k k' : Nat} (f : Fin k → Fin k')
    {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop} (hP : FOModDef m P) :
    FOModDef m (fun n w (env : Fin k' → Fin n) => P n w (fun i => env (f i))) := by
  have hEval : ∀ {a b : Nat} (g : Fin a → Fin b) (φ : FOModForm m a) {n : Nat} (w : BitWord n) (env : Fin b → Fin n),
      evalFOMod w env (substMod g φ) = evalFOMod w (fun i => env (g i)) φ := by
    intro a b g φ; induction φ generalizing b with
    | input x => intros; rfl | eq x y => intros; rfl | lt x y => intros; rfl
    | bit x y => intros; rfl | const c => intros; rfl
    | not ψ ih => simp [substMod, evalFOMod, ih]
    | and ψ₁ ψ₂ ih₁ ih₂ => simp [substMod, evalFOMod, ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ => simp [substMod, evalFOMod, ih₁, ih₂]
    | ex ψ ih => intro n w env; simp only [substMod, evalFOMod]; congr 1; funext v; rw [ih, liftMap1_snoc]
    | all ψ ih => intro n w env; simp only [substMod, evalFOMod]; congr 1; funext v; rw [ih, liftMap1_snoc]
    | @modQ k' r ψ ih =>
        intro n w env; simp only [substMod, evalFOMod]
        congr 3; unfold countTuples; refine congrArg countFin (funext fun idx => ?_)
        dsimp only; rw [ih, liftMapR_append]
  rcases hP with ⟨φ, hφ⟩; exact ⟨substMod f φ, fun n w env => by rw [hEval]; exact hφ n w _⟩

private theorem foAllTuple {k r : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop}
    (hP : FODef P) : FODef (fun n w env => ∀ vs : Fin r → Fin n, P n w (appendEnv env vs)) :=
  (hP.not.exTuple).not.ofIff (fun _ _ _ => ⟨fun h vs => Classical.byContradiction fun hn => h ⟨vs, hn⟩,
    fun h ⟨vs, hn⟩ => hn (h vs)⟩)

private theorem countFin_congr {N : Nat} (f g : Fin N → Bool) (h : ∀ i, f i = g i) :
    countFin f = countFin g := by
  have heq : f = g := funext h; rw [heq]

private theorem countFin_eq_sum : ∀ {N : Nat} (f : Fin N → Bool),
    countFin f = ((List.finRange N).filter (fun i => f i)).length
  | 0, _ => rfl
  | N + 1, f => by
      unfold countFin
      rw [countFin_eq_sum (fun i : Fin N => f i.castSucc), List.finRange_succ_last, List.filter_append,
        List.length_append]
      have hmap : ((List.finRange N).map Fin.castSucc).filter (fun i => f i) =
          ((List.finRange N).filter (fun i => f i.castSucc)).map Fin.castSucc := by
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map]
      cases h : f (Fin.last N) <;> simp [boolNat, h]

private theorem countFin_not {N : Nat} (f : Fin N → Bool) :
    countFin (fun i => !(f i)) + countFin f = N := by
  have haux : ∀ (l : List (Fin N)),
      (l.filter (fun i => !(f i))).length + (l.filter (fun i => f i)).length = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons]; cases f x <;> simp <;> omega
  rw [countFin_eq_sum, countFin_eq_sum, haux, List.length_finRange]

private theorem countFin_lt (N t : Nat) (ht : t ≤ N) :
    countFin (fun i : Fin N => decide (i.val < t)) = t := by
  rw [countFin_eq_sum]
  have haux : ∀ (M : Nat), t ≤ M → ((List.finRange M).filter (fun i => decide (i.val < t))).length = t := by
    intro M; induction M with
    | zero =>
        intro h; have ht0 : t = 0 := by omega
        subst ht0; rfl
    | succ M ih =>
        intro hM; rw [List.finRange_succ_last, List.filter_append, List.length_append]
        have hmap : ((List.finRange M).map Fin.castSucc).filter (fun i => decide (i.val < t)) =
            ((List.finRange M).filter (fun i => decide (i.val < t))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        rw [hmap, List.length_map]
        by_cases hlt : t ≤ M
        · have hf : ¬ (M < t) := by omega
          simp [ih hlt, hf]
        · have heq : t = M + 1 := by omega
          have hAll : ((List.finRange M).filter (fun i => decide (i.val < t))).length = M := by
            have h1 : (List.finRange M).filter (fun i => decide (i.val < t)) = List.finRange M :=
              List.filter_eq_self.mpr (fun i _ => by simp [show i.val < t by omega])
            rw [h1, List.length_finRange]
          rw [hAll, heq]; simp [Fin.val_last]
  exact haux N ht

private theorem countTuples_split {n k : Nat} (P : Fin n → (Fin k → Fin n) → Bool) :
    countTuples (n := n) (r := k + 1) (fun vs => P (vs ⟨0, Nat.zero_lt_succ k⟩) (fun i => vs i.succ)) =
      (List.finRange n).foldl (fun acc y => acc + countTuples (n := n) (r := k) (P y)) 0 := by
  have hpow : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  let idxOf : Fin n → Fin (n ^ k) → Fin (n ^ (k + 1)) := fun y g =>
    ⟨y.val * n ^ k + g.val, by
      have h1 : (y.val + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ y.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
  have hDecIdx : ∀ y g,
      decodeTuple (n := n) (k := k + 1) (idxOf y g) ⟨0, Nat.zero_lt_succ k⟩ = y ∧
      (fun i : Fin k => decodeTuple (n := n) (k := k + 1) (idxOf y g) i.succ) = decodeTuple g := by
    intro y g
    have hEnc : encodeTuple (fun j : Fin (k + 1) =>
        if h0 : j.val = 0 then y else decodeTuple g ⟨j.val - 1, by have := j.isLt; omega⟩) = idxOf y g := by
      apply Fin.ext; unfold encodeTuple encodeTupleVal
      have hSub : (fun i : Fin k => if h0 : i.succ.val = 0 then y
          else decodeTuple g ⟨i.succ.val - 1, by have := i.isLt; omega⟩) = decodeTuple g :=
        funext fun i => by simp [Fin.succ]
      rw [hSub]
      have hId : encodeTupleVal n (decodeTuple g) = g.val :=
        congrArg Fin.val (encodeTuple_decodeTuple (n := n) (k := k) g)
      simp [idxOf, hId]
    have hD := congrArg (decodeTuple (n := n) (k := k + 1)) hEnc
    rw [decodeTuple_encodeTuple] at hD
    refine ⟨by have := congrFun hD ⟨0, Nat.zero_lt_succ k⟩; simpa using this.symm,
      funext fun i => by have := congrFun hD i.succ; simpa using this.symm⟩
  have hCast : ∀ {A B : Nat} (h : A = B) (f : Nat → Bool),
      ((List.finRange A).filter (fun x => f x.val)).length =
      ((List.finRange B).filter (fun x => f x.val)).length := fun h _ => by subst h; rfl
  have hBlock : ∀ (A B : Nat) (f : Nat → Bool),
      ((List.finRange (A + B)).filter (fun x => f x.val)).length =
      ((List.finRange A).filter (fun x => f x.val)).length +
      ((List.finRange B).filter (fun g => f (A + g.val))).length := fun A B f => by
    induction B with
    | zero => simp
    | succ B ihB =>
        rw [hCast (show A + (B + 1) = (A + B) + 1 by omega) f]
        rw [List.finRange_succ_last (n := A + B), List.filter_append, List.length_append]
        rw [List.finRange_succ_last (n := B), List.filter_append, List.length_append]
        have hm1 : ((List.finRange (A + B)).map Fin.castSucc).filter (fun x => f x.val) =
            ((List.finRange (A + B)).filter (fun x => f x.val)).map Fin.castSucc := by rw [List.filter_map]; rfl
        have hm2 : ((List.finRange B).map Fin.castSucc).filter (fun g => f (A + g.val)) =
            ((List.finRange B).filter (fun g => f (A + g.val))).map Fin.castSucc := by rw [List.filter_map]; rfl
        rw [hm1, hm2, List.length_map, List.length_map, ihB]
        simp only [List.filter_cons, List.filter_nil, Fin.val_last]
        by_cases hfb : f (A + B) = true <;> simp [hfb, Nat.add_assoc]
  have hSumRange : ∀ (M : Nat) (f : Nat → Bool),
      ((List.finRange (M * n ^ k)).filter (fun x => f x.val)).length =
      (List.finRange M).foldl (fun acc y => acc +
        ((List.finRange (n ^ k)).filter (fun g => f (y.val * n ^ k + g.val))).length) 0 := fun M f => by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hFoldMap : ∀ (l : List (Fin M)) (acc : Nat),
            (l.map Fin.castSucc).foldl (fun a y => a +
              ((List.finRange (n ^ k)).filter (fun g => f (y.val * n ^ k + g.val))).length) acc =
            l.foldl (fun a y => a +
              ((List.finRange (n ^ k)).filter (fun g => f (y.val * n ^ k + g.val))).length) acc := fun l => by
          induction l with | nil => intro _; rfl | cons x xs ih' => intro a; simp [ih']
        rw [hFoldMap, ← ih, hCast (show (M + 1) * n ^ k = M * n ^ k + n ^ k by rw [Nat.add_mul, Nat.one_mul]) f,
          hBlock (M * n ^ k) (n ^ k) f, Fin.val_last]
  let fNat : Nat → Bool := fun x =>
    if hx : x < n ^ (k + 1) then
      P (decodeTuple ⟨x, hx⟩ ⟨0, Nat.zero_lt_succ k⟩) (fun i => decodeTuple ⟨x, hx⟩ i.succ)
    else false
  unfold countTuples; rw [countFin_eq_sum]
  have hLhs : ((List.finRange (n ^ (k + 1))).filter
      (fun x => P (decodeTuple x ⟨0, Nat.zero_lt_succ k⟩) (fun i => decodeTuple x i.succ))).length =
      ((List.finRange (n ^ (k + 1))).filter (fun x => fNat x.val)).length := by
    congr 1; refine List.filter_congr fun x _ => by simp [fNat, x.isLt]
  rw [hLhs, hCast hpow fNat, hSumRange n fNat]
  have hFoldEq : ∀ (l : List (Fin n)) (acc : Nat),
      l.foldl (fun a y => a + ((List.finRange (n ^ k)).filter (fun g => fNat (y.val * n ^ k + g.val))).length) acc =
      l.foldl (fun a y => a + countFin (fun g : Fin (n ^ k) => P y (decodeTuple g))) acc := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro a; simp only [List.foldl_cons]
        have hInner : ((List.finRange (n ^ k)).filter (fun g => fNat (y.val * n ^ k + g.val))).length =
            countFin (fun g : Fin (n ^ k) => P y (decodeTuple g)) := by
          rw [countFin_eq_sum]; congr 1; refine List.filter_congr fun g _ => ?_
          have hlt : y.val * n ^ k + g.val < n ^ (k + 1) := (idxOf y g).isLt
          dsimp only [fNat]; simp only [hlt, ↓reduceDIte]
          have h1 := hDecIdx y g
          change P (decodeTuple (idxOf y g) ⟨0, Nat.zero_lt_succ k⟩) (fun i => decodeTuple (idxOf y g) i.succ) = _
          rw [h1.1, h1.2]
        rw [hInner]; exact ih _
  exact hFoldEq (List.finRange n) 0

private def lexLtMidBool {n : Nat} : {k : Nat} → (Fin k → Fin n) → Nat → Bool
  | 0, _, _ => false
  | _ + 1, h, q =>
      if (h 0).val < q then true
      else if (h 0).val = q then lexLtMidBool (fun i => h i.succ) q
      else false

private def lexLtMid {n k : Nat} (h : Fin k → Fin n) (q : Nat) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j.val < i.val → (h j).val = q) ∧ (h i).val < q

private theorem lexLtMidBool_iff {n : Nat} : ∀ {k : Nat} (h : Fin k → Fin n) (q : Nat),
    lexLtMidBool h q = true ↔ lexLtMid h q
  | 0, _, _ => by simp [lexLtMidBool, lexLtMid]
  | k + 1, h, q => by
      unfold lexLtMidBool; by_cases hlt : (h 0).val < q
      · simp only [hlt, ↓reduceIte, true_iff]
        exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), hlt⟩
      · by_cases heq : (h 0).val = q
        · simp only [heq, Nat.lt_irrefl, ↓reduceIte]; rw [lexLtMidBool_iff]
          constructor
          · rintro ⟨i, hall, hi⟩
            refine ⟨i.succ, fun j hj => ?_, hi⟩
            cases j using Fin.cases with
            | zero => exact heq
            | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ hj)
          · rintro ⟨i, hall, hi⟩
            cases i using Fin.cases with
            | zero => omega
            | succ i' => exact ⟨i', fun j hj => hall j.succ (Nat.succ_lt_succ hj), hi⟩
        · simp only [hlt, heq, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨i, hall, hi⟩
          cases i using Fin.cases with
          | zero => exact hlt hi
          | succ i' => exact heq (hall 0 (Nat.zero_lt_succ _))

private theorem encodeTuple_mid_odd {n q : Nat} (hn : n = 2 * q + 1) :
    ∀ k, 2 * (encodeTuple (n := n) (fun _ : Fin k => (⟨q, by omega⟩ : Fin n))).val + 1 = n ^ k := by
  intro k; induction k with
  | zero => simp [encodeTuple, encodeTupleVal]
  | succ k ih =>
      unfold encodeTuple encodeTupleVal
      have h1 : encodeTupleVal n (fun _ : Fin k => (⟨q, by omega⟩ : Fin n)) =
          (encodeTuple (n := n) (fun _ : Fin k => (⟨q, by omega⟩ : Fin n))).val := rfl
      rw [h1, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
      have hmul : 2 * (q * n ^ k) + n ^ k = n * n ^ k := by
        rw [← Nat.mul_assoc]; conv_rhs => arg 1; rw [hn]
        rw [Nat.add_mul, Nat.one_mul]
      dsimp only; omega

private theorem lexLtMid_iff_encodeTuple_lt {n : Nat} (q : Fin n) :
    ∀ {k : Nat} (h : Fin k → Fin n),
      lexLtMid h q.val ↔ (encodeTuple h).val < (encodeTuple (fun _ : Fin k => q)).val
  | 0, _ => by simp [lexLtMid, encodeTuple, encodeTupleVal]
  | k + 1, h => by
      let hTail : Fin k → Fin n := fun i => h i.succ
      have hEncH : (encodeTuple h).val = (h 0).val * n ^ k + (encodeTuple hTail).val := rfl
      have hEncQ : (encodeTuple (fun _ : Fin (k + 1) => q)).val =
          q.val * n ^ k + (encodeTuple (fun _ : Fin k => q)).val := rfl
      rw [hEncH, hEncQ, ← lexLtMidBool_iff]; unfold lexLtMidBool
      have hTailLt : (encodeTuple hTail).val < n ^ k := encodeTupleVal_lt hTail
      have hQLt : (encodeTuple (fun _ : Fin k => q)).val < n ^ k := encodeTupleVal_lt (fun _ : Fin k => q)
      by_cases hlt : (h 0).val < q.val
      · simp only [hlt, ↓reduceIte, true_iff]
        have h1 : ((h 0).val + 1) * n ^ k ≤ q.val * n ^ k := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · by_cases heq : (h 0).val = q.val
        · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
          rw [lexLtMidBool_iff, lexLtMid_iff_encodeTuple_lt q hTail]; omega
        · simp only [hlt, heq, ↓reduceIte, Bool.false_eq_true, false_iff]
          have h1 : (q.val + 1) * n ^ k ≤ (h 0).val * n ^ k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem countTuples_lexLtMid {n q k : Nat} (hn : n = 2 * q + 1) :
    2 * countTuples (n := n) (r := k) (fun h => lexLtMidBool h q) + 1 = n ^ k := by
  let qF : Fin n := ⟨q, by omega⟩
  have hMid := encodeTuple_mid_odd hn k
  unfold countTuples
  have hEq : countFin (fun g : Fin (n ^ k) => lexLtMidBool (decodeTuple g) q) =
      countFin (fun g : Fin (n ^ k) => decide (g.val < (encodeTuple (fun _ : Fin k => qF)).val)) := by
    refine countFin_congr _ _ fun g => ?_
    have h1 := (lexLtMidBool_iff (decodeTuple g) q).trans (lexLtMid_iff_encodeTuple_lt qF (decodeTuple g))
    rw [encodeTuple_decodeTuple] at h1
    cases hb : lexLtMidBool (decodeTuple g) q <;> cases hd : decide (g.val < (encodeTuple (fun _ : Fin k => qF)).val)
    · rfl
    · exact absurd (h1.mpr (of_decide_eq_true hd)) (by rw [hb]; decide)
    · exact absurd (decide_eq_true (h1.mp hb)) (by rw [hd]; decide)
    · rfl
  rw [hEq, countFin_lt (n ^ k) _ (Nat.le_of_lt (encodeTuple (fun _ : Fin k => qF)).isLt)]
  exact hMid

/-- Majority padding lemma for `FOM`: if `W` and `T` are definable on `k`-tuples in `FOM`,
then the strict majority `W + 1 ≤ 2 * T` over wired tuples is definable in `FOM` for all `n ≥ 2`. -/
private theorem fom_wired_maj {m k : Nat}
    {Wire Eval : (n : Nat) → BitWord n → (Fin (m + k) → Fin n) → Bool}
    (hW : FOMDef (fun n w env => Wire n w env = true))
    (hE : FOMDef (fun n w env => Eval n w env = true)) :
    FOMDef (k := m) (fun n w env => 2 ≤ n →
      let W := countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h))
      let T := countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h))
      W + 1 ≤ 2 * T) := by
  -- Use `M (k + 1)` over `(y : Fin n, h : Fin k → Fin n)` with exact even/odd padding.
  let m1 := m + (k + 1)
  let yV : Fin m1 := ⟨m, by omega⟩
  let hV : Fin k → Fin m1 := fun i => ⟨m + 1 + i.val, by omega⟩
  let liftEnv : Fin (m + k) → Fin m1 := fun i =>
    if hi : i.val < m then ⟨i.val, by omega⟩ else ⟨m + 1 + (i.val - m), by omega⟩
  have hW1 : FOMDef (k := m1) (fun n w env => Wire n w (fun i => env (liftEnv i)) = true) := fomComp liftEnv hW
  have hE1 : FOMDef (k := m1) (fun n w env => Eval n w (fun i => env (liftEnv i)) = true) := fomComp liftEnv hE
  -- Arithmetic helpers in `m1` via `FO[<, Bit]`.
  have hY0 : FOMDef (k := m1) (fun _ _ env => (env yV).val = 0) := (foZero_def yV).toFOM
  have hY1 : FOMDef (k := m1) (fun _ _ env => (env yV).val = 1) := (foConst_def yV 1).toFOM
  have hPad : FOMDef (k := m1) (fun n _ env =>
      (2 ≤ (env yV).val ∧ (env yV).val ≤ n / 2) ∨
      (n % 2 = 1 ∧ (env yV).val = n / 2 + 1 ∧ lexLtMid (fun i => env (hV i)) ((n - 1) / 2))) := by
    let e3 := m1 + 3; let q3 : Fin e3 := (Fin.last m1).castSucc.castSucc
    let mx3 : Fin e3 := (Fin.last (m1 + 1)).castSucc; let qp3 : Fin e3 := Fin.last (m1 + 2)
    let y3 : Fin e3 := yV.castSucc.castSucc.castSucc
    let h3 : Fin k → Fin e3 := fun i => (hV i).castSucc.castSucc.castSucc
    have hGe2Y : FOArithDef (k := e3) (fun _ env => 2 ≤ (env y3).val) :=
      ((foConst_def (Fin.last e3) 2).and (foLe_def (Fin.last e3) y3.castSucc)).ex.ofIff (fun n _ env => by
        dsimp only; constructor
        · rintro ⟨c, hc, hle⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hc hle; omega
        · intro h; refine ⟨⟨2, by have := (env y3).isLt; omega⟩, by simp, by simpa using h⟩)
    have hLexQ : FOArithDef (k := e3) (fun _ env => lexLtMid (fun i => env (h3 i)) (env q3).val) :=
      have hCoord : ∀ (i j : Fin k),
          FOArithDef (k := e3) (fun _ env => j.val < i.val → (env (h3 j)).val = (env q3).val) :=
        fun i j =>
          if hj : j.val < i.val then (FODef.eq (h3 j) q3).ofIff (fun _ _ _ => by simp [hj, Fin.ext_iff])
          else FODef.true.ofIff (fun _ _ _ => by simp [hj])
      (FODef.finAny _ fun i : Fin k => (FODef.finAll _ (hCoord i)).and (FODef.lt (h3 i) q3)).ofIff
        (fun _ _ _ => by dsimp only [lexLtMid]; rfl)
    have hEvenB := (foSucc_def qp3 q3).and ((foPlus_def qp3 q3 mx3).and (hGe2Y.and (foLe_def y3 q3)))
    have hOddB := (foPlus_def q3 q3 mx3).and ((hGe2Y.and (foLe_def y3 q3)).or ((foSucc_def q3 y3).and hLexQ))
    refine fomOfIff ((foMax_def mx3).and (hEvenB.or hOddB)).ex.ex.ex.toFOM (fun n _ env => ?_)
    dsimp only; constructor
    · rintro ⟨q, mx, qp, hmx, ⟨hqp, hpl, hge2, hle⟩ | ⟨hpl, ⟨hge2, hle⟩ | ⟨hs, hlex⟩⟩⟩
      · simp only [q3, mx3, qp3, y3, snocEnv_finLast, snocEnv_castSucc] at hmx hqp hpl hge2 hle
        exact Or.inl ⟨hge2, by omega⟩
      · simp only [q3, mx3, y3, snocEnv_finLast, snocEnv_castSucc] at hmx hpl hge2 hle
        exact Or.inl ⟨hge2, by omega⟩
      · simp only [q3, mx3, y3, h3, snocEnv_finLast, snocEnv_castSucc] at hmx hpl hs hlex
        exact Or.inr ⟨by omega, by omega, by rwa [show (n - 1) / 2 = q.val by omega]⟩
    · intro h; have hn : 1 ≤ n := by have := (env yV).isLt; omega
      by_cases hev : n % 2 = 0
      · rcases h with ⟨hge2, hle⟩ | ⟨hodd, _⟩
        · refine ⟨⟨n / 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨n / 2 - 1, by omega⟩,
            by simp [mx3]; omega, Or.inl ⟨by simp [qp3, q3]; omega, by simp [qp3, q3, mx3]; omega,
              by simpa [y3] using hge2, by simp [y3, q3]; omega⟩⟩
        · omega
      · refine ⟨⟨n / 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩,
          by simp [mx3]; omega, Or.inr ⟨by simp [q3, mx3]; omega, ?_⟩⟩
        rcases h with ⟨hge2, hle⟩ | ⟨_, heq, hlex⟩
        · exact Or.inl ⟨by simpa [y3] using hge2, by simp [y3, q3]; omega⟩
        · exact Or.inr ⟨by simp [q3, y3]; omega, by simpa [h3, q3, show (n - 1) / 2 = n / 2 by omega] using hlex⟩
  have hBody : FOMDef (k := m1) (fun n w env =>
      ((env yV).val = 0 ∧ Wire n w (fun i => env (liftEnv i)) = true ∧ Eval n w (fun i => env (liftEnv i)) = true) ∨
      ((env yV).val = 1 ∧
        ¬ (Wire n w (fun i => env (liftEnv i)) = true ∧ ¬ Eval n w (fun i => env (liftEnv i)) = true)) ∨
      (2 ≤ (env yV).val ∧ (env yV).val ≤ n / 2) ∨
      (n % 2 = 1 ∧ (env yV).val = n / 2 + 1 ∧ lexLtMid (fun i => env (hV i)) ((n - 1) / 2))) :=
    fomOr (fomAnd hY0 (fomAnd hW1 hE1)) (fomOr (fomAnd hY1 (fomNot (fomAnd hW1 (fomNot hE1)))) hPad)
  rcases hBody with ⟨φ, hφ⟩
  have hMajRaw : FOMDef (k := m) (fun n w env =>
      evalFOM w env (.maj (k + 1) φ) = true) := ⟨.maj (k + 1) φ, fun _ _ _ => Iff.rfl⟩
  refine fomOfIff (fomImp foGe2_def.toFOM hMajRaw) (fun n w env => ?_)
  dsimp only
  have hAppLift : ∀ (y : Fin n) (h : Fin k → Fin n),
      (fun i : Fin (m + k) => appendEnv env (fun j : Fin (k + 1) =>
          if h0 : j.val = 0 then y else h ⟨j.val - 1, by omega⟩) (liftEnv i)) = appendEnv env h := fun y h => by
    funext i; unfold appendEnv liftEnv
    by_cases hi : i.val < m
    · simp [hi]
    · have h1 : ¬ (m + 1 + (i.val - m) < m) := by omega
      have h2 : m + 1 + (i.val - m) - m ≠ 0 := by omega
      have h3 : m + 1 + (i.val - m) - m - 1 = i.val - m := by omega
      simp [hi, h1, h2, h3]
  have hMaj : ∀ hn : 2 ≤ n, evalFOM w env (.maj (k + 1) φ) = true ↔
      countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h)) + 1 ≤
      2 * countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h)) := by
    intro hn
    simp only [evalFOM, decide_eq_true_eq]
    let P : Fin n → (Fin k → Fin n) → Bool := fun y h =>
      evalFOM w (appendEnv env (fun j : Fin (k + 1) => if h0 : j.val = 0 then y else h ⟨j.val - 1, by omega⟩)) φ
    have hSplit : countTuples (n := n) (r := k + 1) (fun vs => evalFOM w (appendEnv env vs) φ) =
        (List.finRange n).foldl (fun acc y => acc + countTuples (n := n) (r := k) (P y)) 0 := by
      have heq : (fun vs : Fin (k + 1) → Fin n => evalFOM w (appendEnv env vs) φ) =
          (fun vs => P (vs ⟨0, Nat.zero_lt_succ k⟩) (fun i => vs i.succ)) := funext fun vs => by
        dsimp only [P]; congr 2; funext j; by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      rw [heq]; exact countTuples_split P
    rw [hSplit]
    let W := countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h))
    let T := countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h))
    let q := n / 2
    let mid := if n % 2 = 0 then 0 else countTuples (n := n) (r := k) (fun h => lexLtMidBool h ((n - 1) / 2))
    have hPy : ∀ (y : Fin n) (h : Fin k → Fin n), P y h = true ↔
        (y.val = 0 ∧ Wire n w (appendEnv env h) = true ∧ Eval n w (appendEnv env h) = true) ∨
        (y.val = 1 ∧ ¬ (Wire n w (appendEnv env h) = true ∧ ¬ Eval n w (appendEnv env h) = true)) ∨
        (2 ≤ y.val ∧ y.val ≤ q) ∨ (n % 2 = 1 ∧ y.val = q + 1 ∧ lexLtMid h ((n - 1) / 2)) := fun y h => by
      dsimp only [P]; rw [hφ]; dsimp only; rw [hAppLift]
      have hyEq : (appendEnv env (fun j : Fin (k + 1) =>
          if h0 : j.val = 0 then y else h ⟨j.val - 1, by omega⟩) yV).val = y.val := by unfold appendEnv; simp [yV]
      have hhEq : (fun i : Fin k => appendEnv env (fun j : Fin (k + 1) =>
          if h0 : j.val = 0 then y else h ⟨j.val - 1, by omega⟩) (hV i)) = h := funext fun i => by
        unfold appendEnv; have h1 : ¬ (m + 1 + i.val < m) := by omega
        have h2 : m + 1 + i.val - m ≠ 0 := by omega
        have h3 : m + 1 + i.val - m - 1 = i.val := by omega
        simp [hV, h1, h2, h3]
      rw [hyEq, hhEq]
    have hConstT : countTuples (n := n) (r := k) (fun _ => true) = n ^ k := by
      unfold countTuples; rw [countFin_eq_sum]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
    have hConstF : countTuples (n := n) (r := k) (fun _ => false) = 0 := by
      unfold countTuples; rw [countFin_eq_sum]; simp
    have hWle : W ≤ n ^ k := by
      unfold W countTuples; rw [countFin_eq_sum]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hBoolEq : ∀ a b : Bool, (a = true ↔ b = true) → a = b := fun a b h => by
      cases a <;> cases b <;> simp_all
    have hSlice : ∀ y : Fin n, countTuples (n := n) (r := k) (P y) =
        if y.val = 0 then T else if y.val = 1 then n ^ k - W + T
        else if y.val ≤ q then n ^ k else if y.val = q + 1 then mid else 0 := fun y => by
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte]; unfold T countTuples; refine countFin_congr _ _ fun g => hBoolEq _ _ ?_
        rw [hPy, Bool.and_eq_true]; simp only [hy0]; constructor
        · rintro (⟨_, hw, he⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3, _⟩)
          · exact ⟨hw, he⟩
          · omega
          · omega
          · omega
        · rintro ⟨hw, he⟩; exact Or.inl ⟨True.intro, hw, he⟩
      · by_cases hy1 : y.val = 1
        · simp only [hy1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          let nf : (Fin k → Fin n) → Bool := fun h => Wire n w (appendEnv env h) && !(Eval n w (appendEnv env h))
          have hEqNot : countTuples (n := n) (r := k) (P y) = countFin (fun g => !(nf (decodeTuple g))) := by
            unfold countTuples; refine countFin_congr _ _ fun g => hBoolEq _ _ ?_
            rw [hPy, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']; simp only [hy1]; constructor
            · rintro (⟨h0, _⟩ | ⟨_, hnot⟩ | ⟨h2, _⟩ | ⟨_, h3, _⟩)
              · omega
              · cases hw : Wire n w (appendEnv env (decodeTuple g))
                · exact Or.inl rfl
                · cases he : Eval n w (appendEnv env (decodeTuple g))
                  · exact absurd ⟨hw, by rw [he]; decide⟩ hnot
                  · exact Or.inr rfl
              · omega
              · omega
            · intro h; refine Or.inr (Or.inl ⟨True.intro, fun ⟨hw, hne⟩ => ?_⟩)
              rcases h with hwf | het
              · rw [hwf] at hw; exact Bool.noConfusion hw
              · exact hne het
          have hNot : countTuples (n := n) (r := k) (P y) + countTuples (n := n) (r := k) nf = n ^ k := by
            rw [hEqNot]; exact countFin_not _
          have hSplitW : T + countTuples (n := n) (r := k) nf = W := by
            unfold T W nf countTuples; rw [countFin_eq_sum, countFin_eq_sum, countFin_eq_sum]
            have hAux : ∀ l : List (Fin (n ^ k)),
                (l.filter (fun g => Wire n w (appendEnv env (decodeTuple g)) &&
                  Eval n w (appendEnv env (decodeTuple g)))).length +
                (l.filter (fun g => Wire n w (appendEnv env (decodeTuple g)) &&
                  !(Eval n w (appendEnv env (decodeTuple g))))).length =
                (l.filter (fun g => Wire n w (appendEnv env (decodeTuple g)))).length := fun l => by
              induction l with
              | nil => rfl
              | cons g gs ih =>
                  simp only [List.filter_cons]
                  cases Wire n w (appendEnv env (decodeTuple g)) <;>
                    cases Eval n w (appendEnv env (decodeTuple g)) <;> simp <;> omega
            exact hAux _
          omega
        · simp only [hy0, hy1, ↓reduceIte]
          by_cases hle : y.val ≤ q
          · simp only [hle, ↓reduceIte]; rw [← hConstT]; unfold countTuples
            exact countFin_congr _ _ fun g => (hPy y (decodeTuple g)).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, hle⟩)))
          · simp only [hle, ↓reduceIte]
            by_cases heq : y.val = q + 1
            · simp only [heq, ↓reduceIte]; dsimp only [mid]
              by_cases hev : n % 2 = 0
              · simp only [hev, ↓reduceIte]; rw [← hConstF]; unfold countTuples
                refine countFin_congr _ _ fun g => hBoolEq _ _ ?_
                rw [hPy]; constructor
                · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨ho, _⟩) <;> omega
                · intro h; exact Bool.noConfusion h
              · simp only [hev, ↓reduceIte]; unfold countTuples
                refine countFin_congr _ _ fun g => hBoolEq _ _ ?_
                rw [hPy, lexLtMidBool_iff]; constructor
                · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, hlx⟩)
                  · omega
                  · omega
                  · omega
                  · exact hlx
                · intro hlx; exact Or.inr (Or.inr (Or.inr ⟨by omega, heq, hlx⟩))
            · simp only [heq, ↓reduceIte]; rw [← hConstF]; unfold countTuples
              refine countFin_congr _ _ fun g => hBoolEq _ _ ?_
              rw [hPy]; constructor
              · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3, _⟩) <;> omega
              · intro h; exact Bool.noConfusion h
    have hFoldSplit : ∀ (M : Nat) (hM : M + 1 ≤ n) (f : Fin n → Nat),
        (List.finRange (M + 1)).foldl (fun acc y => acc + f ⟨y.val, by omega⟩) 0 =
        (List.finRange M).foldl (fun acc y => acc + f ⟨y.val, by omega⟩) 0 + f ⟨M, by omega⟩ := fun M hM f => by
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]; congr 1
      have hm : ∀ (l : List (Fin M)) (acc : Nat),
          (l.map Fin.castSucc).foldl (fun a y => a + f ⟨y.val, by omega⟩) acc =
          l.foldl (fun a y => a + f ⟨y.val, by omega⟩) acc := fun l => by
        induction l with | nil => intro _; rfl | cons x xs ih => intro a; simp [ih]
      exact hm _ 0
    have hSum : ∀ (M : Nat) (hM : M ≤ n),
        (List.finRange M).foldl (fun acc y => acc + countTuples (n := n) (r := k) (P ⟨y.val, by omega⟩)) 0 =
        if M = 0 then 0 else if M = 1 then T
        else if M ≤ q + 1 then (M - 1) * n ^ k - W + 2 * T
        else q * n ^ k - W + 2 * T + mid := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ M ih =>
          intro hM
          rw [hFoldSplit M hM (fun y => countTuples (n := n) (r := k) (P y)), ih (by omega), hSlice ⟨M, by omega⟩]
          dsimp only
          by_cases hM0 : M = 0
          · subst hM0; simp
          · by_cases hM1 : M = 1
            · subst hM1; have hq1 : 1 ≤ q := by omega
              simp [hq1]; omega
            · have hM1ne : M + 1 ≠ 0 ∧ M + 1 ≠ 1 := ⟨by omega, by omega⟩
              simp only [hM0, hM1, hM1ne.1, hM1ne.2, ↓reduceIte]
              by_cases hle : M ≤ q
              · have h1 : M ≤ q + 1 := by omega
                have h2 : M + 1 ≤ q + 1 := by omega
                simp only [hle, h1, h2, Nat.add_sub_cancel, ↓reduceIte]
                have : M * n ^ k = (M - 1) * n ^ k + n ^ k := by
                  conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                have : n ^ k ≤ (M - 1) * n ^ k := Nat.le_mul_of_pos_left _ (by omega)
                omega
              · simp only [hle, ↓reduceIte]
                by_cases hEq : M = q + 1
                · subst hEq; simp [show ¬ (q + 1 + 1 ≤ q + 1) by omega]
                · have h1 : ¬ (M ≤ q + 1) := by omega
                  have h2 : ¬ (M + 1 ≤ q + 1) := by omega
                  simp only [hEq, h1, h2, ↓reduceIte, Nat.add_zero]
    have hN := hSum n (Nat.le_refl n)
    have hFoldId : (List.finRange n).foldl (fun acc y => acc + countTuples (n := n) (r := k) (P y)) 0 =
        (List.finRange n).foldl (fun acc y => acc + countTuples (n := n) (r := k) (P ⟨y.val, y.isLt⟩)) 0 := rfl
    rw [hFoldId, hN]
    have h2 : n ≠ 0 ∧ n ≠ 1 := ⟨by omega, by omega⟩
    simp only [h2.1, h2.2, ↓reduceIte]
    have hPow : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hWleQ : W ≤ q * n ^ k := Nat.le_trans hWle (Nat.le_mul_of_pos_left _ (by omega))
    by_cases hev : n % 2 = 0
    · have hMid0 : mid = 0 := by simp [mid, hev]
      have hNmul : n * n ^ k = 2 * q * n ^ k := by conv_lhs => arg 1; rw [show n = 2 * q by omega]
      split
      · rename_i hle; have hn2 : n = 2 := by omega
        subst hn2; simp only [Nat.reduceSub, Nat.one_mul] at *; rw [hPow]; omega
      · rw [hPow, hNmul, Nat.mul_assoc, hMid0]; omega
    · have hNotLe : ¬ (n ≤ q + 1) := by omega
      have hMid : 2 * mid + 1 = n ^ k := by
        simp only [mid, hev, ↓reduceIte]; exact countTuples_lexLtMid (n := n) (q := (n - 1) / 2) (by omega)
      have hNmul : n * n ^ k = 2 * q * n ^ k + n ^ k := by
        conv_lhs => arg 1; rw [show n = 2 * q + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      simp only [hNotLe, ↓reduceIte]; rw [hPow, hNmul, Nat.mul_assoc]; omega
  constructor
  · intro h hn; exact (hMaj hn).mp (h hn)
  · intro h hn; exact (hMaj hn).mpr (h hn)

private theorem encodeTuple_zero {n k : Nat} (hn : 0 < n) :
    (encodeTuple (n := n) (fun _ : Fin k => (⟨0, hn⟩ : Fin n))).val = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold encodeTuple encodeTupleVal; dsimp only; simp only [Nat.zero_mul, Nat.zero_add]; exact ih

private structure LogicOps (D : {k : Nat} → ((n : Nat) → BitWord n → (Fin k → Fin n) → Prop) → Prop) : Prop where
  ofIff : ∀ {k} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop},
    D P → (∀ n w env, P n w env ↔ Q n w env) → D Q
  not : ∀ {k} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}, D P → D (fun n w env => ¬ P n w env)
  and : ∀ {k} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop},
    D P → D Q → D (fun n w env => P n w env ∧ Q n w env)
  or : ∀ {k} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop},
    D P → D Q → D (fun n w env => P n w env ∨ Q n w env)
  ex : ∀ {k} {P : (n : Nat) → BitWord n → (Fin (k + 1) → Fin n) → Prop},
    D P → D (fun n w env => ∃ v : Fin n, P n w (snocEnv env v))
  exTuple : ∀ {k r} {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop},
    D P → D (fun n w env => ∃ vs : Fin r → Fin n, P n w (appendEnv env vs))
  allTuple : ∀ {k r} {P : (n : Nat) → BitWord n → (Fin (k + r) → Fin n) → Prop},
    D P → D (fun n w env => ∀ vs : Fin r → Fin n, P n w (appendEnv env vs))
  comp : ∀ {k k'} (f : Fin k → Fin k') {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop},
    D P → D (fun n w env => P n w (fun i => env (f i)))
  fromFO : ∀ {k} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}, FODef P → D P

private theorem dlogtimeCircuit_in_logic
    {D : {k : Nat} → ((n : Nat) → BitWord n → (Fin k → Fin n) → Prop) → Prop} (ops : LogicOps D)
    {d k : Nat} (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) (hU : IsDlogtimeUniformFamily C)
    (allowMaj : Bool) (allowMod : Option Nat)
    (hKinds : ∀ n (hn : 2 ≤ n) (g : Fin (n ^ k)), match (C n hn).kind g with
      | .majG => allowMaj = true
      | .modG m' => allowMod = some m'
      | _ => True)
    (hMajOp : allowMaj = true → ∀ {Wire Eval : (n : Nat) → BitWord n → (Fin (k + k) → Fin n) → Bool},
      D (fun n w env => Wire n w env = true) → D (fun n w env => Eval n w env = true) →
      D (fun n w env => 2 ≤ n →
        countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h)) + 1 ≤
        2 * countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h))))
    (hModOp : ∀ m, allowMod = some m → ∀ {Wire Eval : (n : Nat) → BitWord n → (Fin (k + k) → Fin n) → Bool},
      D (fun n w env => Wire n w env = true) → D (fun n w env => Eval n w env = true) →
      D (fun n w env =>
        countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h)) % m ≠ 0)) :
    D (k := 0) (fun n w _ => ∃ hn : 2 ≤ n, (C n hn).eval w = true) := by
  have hKind : ∀ gk : BISGateKind, D (k := k) (fun n _ g => ∀ hn : 2 ≤ n, (C n hn).kind (encodeTuple g) = gk) :=
    fun gk => ops.fromFO ((dlogtimePredGe2_in_foBit (hU.type_dlogtime gk)).ofIff (fun n _ g => by
      dsimp only [directConnType]; constructor <;> intro h1 hn
      · have := h1 hn; simp only [hn, ↓reduceDIte, decide_eq_true_eq] at this; exact this
      · simp only [hn, ↓reduceDIte, decide_eq_true_eq]; exact h1 hn))
  have hWireBool : D (k := k + k) (fun n _ gh =>
      (if hn : 2 ≤ n then (C n hn).wire (encodeTuple (splitPairArgs gh).1) (encodeTuple (splitPairArgs gh).2)
       else false) = true) :=
    ops.fromFO ((foGe2_def.and (dlogtimePredGe2_in_foBit hU.wire_dlogtime)).ofIff (fun n _ gh => by
      dsimp only [directConnWire]; by_cases hn : 2 ≤ n <;> simp [hn]))
  have hInp : D (k := k + 1) (fun n _ gi =>
      ∀ hn : 2 ≤ n, (C n hn).inputIdx (encodeTuple (fun j : Fin k => gi j.castSucc)) = gi (Fin.last k)) :=
    ops.fromFO ((dlogtimePredGe2_in_foBit hU.input_dlogtime).ofIff (fun n _ gi => by
      dsimp only [directConnInput]; constructor <;> intro h1 hn
      · have := h1 hn; simp only [hn, ↓reduceDIte, decide_eq_true_eq] at this; exact this
      · simp only [hn, ↓reduceDIte, decide_eq_true_eq]; exact h1 hn))
  have hStep : ∀ f : Nat, D (k := k) (fun n w g =>
      (if hn : 2 ≤ n then (C n hn).evalFuel w f (encodeTuple g) else false) = true) := by
    intro f; induction f with
    | zero =>
        have hInW := ops.ex (ops.and hInp (ops.fromFO (FODef.input (Fin.last k))))
        have hForm := ops.or (hKind .constT) (ops.or (ops.and (hKind .input) hInW) (ops.or (hKind .neg) (hKind .andG)))
        refine ops.ofIff (ops.and (ops.fromFO foGe2_def) hForm) (fun n w g => ?_)
        dsimp only; by_cases hn : 2 ≤ n
        · rw [dite_eq_left_of_eq_true (eq_true hn)]; constructor
          · rintro ⟨_, hT | ⟨hI, i, hi, hw⟩ | hN | hA⟩
            · unfold BISCircuit.evalFuel; rw [hT hn]
            · unfold BISCircuit.evalFuel; rw [hI hn]
              have hi' : (C n hn).inputIdx (encodeTuple g) = i := by
                have := hi hn; simpa [snocEnv_finLast, snocEnv_castSucc] using this
              rw [hi']; simpa [snocEnv_finLast] using hw
            · unfold BISCircuit.evalFuel; rw [hN hn]
            · unfold BISCircuit.evalFuel; rw [hA hn]
          · intro he; refine ⟨hn, ?_⟩; unfold BISCircuit.evalFuel at he
            cases hk : (C n hn).kind (encodeTuple g) <;> simp only [hk] at he
            · exact Bool.noConfusion he
            · exact Or.inl (fun _ => hk)
            · exact Or.inr (Or.inl ⟨fun _ => hk, (C n hn).inputIdx (encodeTuple g),
                fun _ => by simp [snocEnv_finLast, snocEnv_castSucc], by simpa [snocEnv_finLast] using he⟩)
            · exact Or.inr (Or.inr (Or.inl (fun _ => hk)))
            · exact Or.inr (Or.inr (Or.inr (fun _ => hk)))
            · exact Bool.noConfusion he
            · exact Bool.noConfusion he
            · exact Bool.noConfusion he
        · simp [hn]
    | succ f ih =>
        have hInW := ops.ex (ops.and hInp (ops.fromFO (FODef.input (Fin.last k))))
        have hIhR : D (k := k + k) (fun n w gh =>
            (if hn : 2 ≤ n then (C n hn).evalFuel w f (encodeTuple (splitPairArgs gh).2) else false) = true) :=
          ops.comp (fun i : Fin k => ⟨k + i.val, by omega⟩) ih
        have hEx := ops.exTuple (ops.and hWireBool hIhR)
        have hAll := ops.allTuple (ops.or (ops.not hWireBool) hIhR)
        have hMajBr : D (k := k) (fun n w g => allowMaj = true ∧ (∀ hn : 2 ≤ n, (C n hn).kind (encodeTuple g) = .majG) ∧
            (2 ≤ n → countTuples (n := n) (r := k) (fun h =>
                if hn : 2 ≤ n then (C n hn).wire (encodeTuple (splitPairArgs (appendEnv g h)).1)
                  (encodeTuple (splitPairArgs (appendEnv g h)).2) else false) + 1 ≤
              2 * countTuples (n := n) (r := k) (fun h =>
                (if hn : 2 ≤ n then (C n hn).wire (encodeTuple (splitPairArgs (appendEnv g h)).1)
                  (encodeTuple (splitPairArgs (appendEnv g h)).2) else false) &&
                (if hn : 2 ≤ n then (C n hn).evalFuel w f
                  (encodeTuple (splitPairArgs (appendEnv g h)).2) else false)))) :=
          if hm : allowMaj = true then
            ops.ofIff (ops.and (hKind .majG) (hMajOp hm hWireBool hIhR)) (fun _ _ _ => by simp [hm])
          else ops.ofIff (ops.fromFO FODef.false) (fun _ _ _ => by simp [hm])
        have hModBr : D (k := k) (fun n w g => ∃ m, allowMod = some m ∧
            (∀ hn : 2 ≤ n, (C n hn).kind (encodeTuple g) = .modG m) ∧
            countTuples (n := n) (r := k) (fun h =>
              (if hn : 2 ≤ n then (C n hn).wire (encodeTuple (splitPairArgs (appendEnv g h)).1)
                (encodeTuple (splitPairArgs (appendEnv g h)).2) else false) &&
              (if hn : 2 ≤ n then (C n hn).evalFuel w f
                (encodeTuple (splitPairArgs (appendEnv g h)).2) else false)) % m ≠ 0) :=
          match hmo : allowMod with
          | none => ops.ofIff (ops.fromFO FODef.false) (fun _ _ _ => by simp)
          | some m => ops.ofIff (ops.and (hKind (.modG m)) (hModOp m rfl hWireBool hIhR))
              (fun _ _ _ => ⟨fun ⟨h1, h2⟩ => ⟨m, rfl, h1, h2⟩, fun ⟨m', hm', h1, h2⟩ => by cases hm'; exact ⟨h1, h2⟩⟩)
        have hForm := ops.or (hKind .constT) (ops.or (ops.and (hKind .input) hInW)
          (ops.or (ops.and (hKind .neg) (ops.not hEx))
            (ops.or (ops.and (hKind .andG) hAll)
              (ops.or (ops.and (hKind .orG) hEx) (ops.or hMajBr hModBr)))))
        refine ops.ofIff (ops.and (ops.fromFO foGe2_def) hForm) (fun n w g => ?_)
        have hSplitApp : ∀ h : Fin k → Fin n, splitPairArgs (appendEnv g h) = (g, h) := fun h => by
          unfold splitPairArgs appendEnv; ext i
          · simp [i.isLt]
          · have h1 : ¬ (k + i.val < k) := by omega
            simp [h1]
        have hWCnt : ∀ hn : 2 ≤ n, countTuples (n := n) (r := k) (fun h =>
            if hn' : 2 ≤ n then (C n hn').wire (encodeTuple (splitPairArgs (appendEnv g h)).1)
              (encodeTuple (splitPairArgs (appendEnv g h)).2) else false) =
            countFin (fun hIdx => (C n hn).wire (encodeTuple g) hIdx) := fun hn =>
          countFin_congr _ _ fun x => by dsimp only; rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn]
        have hTCnt : ∀ hn : 2 ≤ n, countTuples (n := n) (r := k) (fun h =>
            (if hn' : 2 ≤ n then (C n hn').wire (encodeTuple (splitPairArgs (appendEnv g h)).1)
              (encodeTuple (splitPairArgs (appendEnv g h)).2) else false) &&
            (if hn' : 2 ≤ n then (C n hn').evalFuel w f (encodeTuple (splitPairArgs (appendEnv g h)).2) else false)) =
            countFin (fun hIdx => (C n hn).wire (encodeTuple g) hIdx && (C n hn).evalFuel w f hIdx) := fun hn =>
          countFin_congr _ _ fun x => by dsimp only; rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn]
        dsimp only; by_cases hn : 2 ≤ n
        · rw [dite_eq_left_of_eq_true (eq_true hn)]; constructor
          · rintro ⟨_, hT | ⟨hI, i, hi, hw⟩ | ⟨hN, hno⟩ | ⟨hA, hall⟩ |
              ⟨hO, ⟨h, hwh, heh⟩⟩ | ⟨_, hM, hmj⟩ | ⟨m, _, hM, hmq⟩⟩
            · unfold BISCircuit.evalFuel; rw [hT hn]
            · unfold BISCircuit.evalFuel; rw [hI hn]
              have hi' : (C n hn).inputIdx (encodeTuple g) = i := by
                have := hi hn; simpa [snocEnv_finLast, snocEnv_castSucc] using this
              rw [hi']; simpa [snocEnv_finLast] using hw
            · unfold BISCircuit.evalFuel; rw [hN hn, Bool.not_eq_true', Bool.eq_false_iff]
              intro hAny; rw [finAnyBool_iff] at hAny; rcases hAny with ⟨hIdx, hbh⟩
              simp only [Bool.and_eq_true] at hbh
              exact hno ⟨decodeTuple hIdx, by rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn, hbh.1],
                by rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn, hbh.2]⟩
            · unfold BISCircuit.evalFuel; rw [hA hn, finAllBool_iff]; intro hIdx
              simp only [Bool.or_eq_true, Bool.not_eq_true']
              cases hw : (C n hn).wire (encodeTuple g) hIdx
              · exact Or.inl rfl
              · right; rcases hall (decodeTuple hIdx) with hnw | heh
                · exact absurd (by rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn, hw]) hnw
                · rw [hSplitApp, encodeTuple_decodeTuple] at heh; simp only [hn, ↓reduceDIte] at heh; exact heh
            · unfold BISCircuit.evalFuel; rw [hO hn, finAnyBool_iff]
              rw [hSplitApp] at hwh heh; simp only [hn, ↓reduceDIte] at hwh heh
              exact ⟨encodeTuple h, by simp [hwh, heh]⟩
            · unfold BISCircuit.evalFuel; rw [hM hn, decide_eq_true_eq]
              have h1 := hmj hn; rwa [hWCnt hn, hTCnt hn] at h1
            · unfold BISCircuit.evalFuel; rw [hM hn, decide_eq_true_eq]
              rwa [hTCnt hn] at hmq
          · intro he; refine ⟨hn, ?_⟩; unfold BISCircuit.evalFuel at he; have ha := hKinds n hn (encodeTuple g)
            cases hk : (C n hn).kind (encodeTuple g) <;> simp only [hk] at he ha
            · exact Bool.noConfusion he
            · exact Or.inl (fun _ => hk)
            · exact Or.inr (Or.inl ⟨fun _ => hk, (C n hn).inputIdx (encodeTuple g),
                fun _ => by simp [snocEnv_finLast, snocEnv_castSucc], by simpa [snocEnv_finLast] using he⟩)
            · refine Or.inr (Or.inr (Or.inl ⟨fun _ => hk, ?_⟩))
              rw [Bool.not_eq_true', Bool.eq_false_iff] at he
              rintro ⟨h, hwh, heh⟩; rw [hSplitApp] at hwh heh; simp only [hn, ↓reduceDIte] at hwh heh
              exact he ((finAnyBool_iff _).mpr ⟨encodeTuple h, by simp [hwh, heh]⟩)
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨fun _ => hk, fun h => ?_⟩)))
              rw [finAllBool_iff] at he; have h2 := he (encodeTuple h)
              rw [hSplitApp]; simp only [hn, ↓reduceDIte]
              cases hw : (C n hn).wire (encodeTuple g) (encodeTuple h)
              · exact Or.inl (by decide)
              · simp only [hw, Bool.not_true, Bool.false_or] at h2; exact Or.inr h2
            · rw [finAnyBool_iff] at he; rcases he with ⟨hIdx, hbh⟩; simp only [Bool.and_eq_true] at hbh
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fun _ => hk, decodeTuple hIdx,
                by rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn, hbh.1],
                by rw [hSplitApp, encodeTuple_decodeTuple]; simp [hn, hbh.2]⟩))))
            · rw [decide_eq_true_eq] at he
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, fun _ => hk, fun _ => ?_⟩)))))
              rw [hWCnt hn, hTCnt hn]; exact he
            · rename_i m'; rw [decide_eq_true_eq] at he
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m', ha, fun _ => hk, ?_⟩)))))
              rw [hTCnt hn]; exact he
        · simp [hn]
  have hAllZ : FODef (k := 0 + k) (fun _ _ vs => ∀ i : Fin k, (vs ⟨i.val, by omega⟩).val = 0) :=
    FODef.finAll (fun i _ _ vs => (vs ⟨i.val, by omega⟩).val = 0) (fun i => foZero_def ⟨i.val, by omega⟩)
  have hStep0 : D (k := 0 + k) (fun n w g =>
      (if hn : 2 ≤ n then (C n hn).evalFuel w d
        (encodeTuple (fun i : Fin k => g ⟨i.val, by omega⟩)) else false) = true) :=
    ops.comp (fun i : Fin k => ⟨i.val, by omega⟩) (hStep d)
  refine ops.ofIff (ops.exTuple (k := 0) (r := k) (ops.and (ops.fromFO hAllZ) hStep0))
    (fun n w env => ?_)
  have hApp0 : ∀ (vs : Fin k → Fin n) (i : Fin k), appendEnv env vs ⟨i.val, by omega⟩ = vs i := fun vs i => by
    unfold appendEnv; simp
  constructor
  · rintro ⟨vs, hz, he⟩
    by_cases hn : 2 ≤ n
    · have hvs0 : vs = fun _ => ⟨0, by omega⟩ := funext fun i => Fin.ext (by have := hz i; rwa [hApp0] at this)
      have hEnc0 : encodeTuple (fun i : Fin k => appendEnv env vs ⟨i.val, by omega⟩) = (C n hn).output := by
        apply Fin.ext
        have : (fun i : Fin k => appendEnv env vs ⟨i.val, by omega⟩) = fun _ => ⟨0, by omega⟩ :=
          funext fun i => by rw [hApp0, hvs0]
        rw [this, encodeTuple_zero (by omega), hU.output_zero n hn]
      simp only [hn, ↓reduceDIte, hEnc0] at he; exact ⟨hn, he⟩
    · simp only [hn, ↓reduceDIte] at he; exact Bool.noConfusion he
  · rintro ⟨hn, he⟩; refine ⟨fun _ => ⟨0, by omega⟩, fun i => by rw [hApp0], ?_⟩
    have hEnc0 : encodeTuple (fun i : Fin k =>
        appendEnv env (fun _ => (⟨0, by omega⟩ : Fin n)) (⟨i.val, by omega⟩ : Fin (0 + k))) =
        (C n hn).output := by
      apply Fin.ext
      have : (fun i : Fin k => appendEnv env (fun _ => (⟨0, by omega⟩ : Fin n)) (⟨i.val, by omega⟩ : Fin (0 + k))) =
          fun _ => ⟨0, by omega⟩ := funext fun i => hApp0 _ i
      rw [this, encodeTuple_zero (by omega), hU.output_zero n hn]
    simp only [hn, ↓reduceDIte, hEnc0]; exact he

private theorem foLogicOps : LogicOps FODef where
  ofIff := @FODef.ofIff
  not := @FODef.not
  and := @FODef.and
  or := @FODef.or
  ex := @FODef.ex
  exTuple := @FODef.exTuple
  allTuple := @foAllTuple
  comp := fun {_ _} f {_} hP => hP.comp f
  fromFO := fun {_ _} h => h

private theorem fomLogicOps : LogicOps FOMDef where
  ofIff := @fomOfIff
  not := @fomNot
  and := @fomAnd
  or := @fomOr
  ex := @fomEx
  exTuple := @fomExTuple
  allTuple := @fomAllTuple
  comp := fun {_ _} f {_} hP => fomComp f hP
  fromFO := fun {_ _} h => h.toFOM

private theorem fomodLogicOps (m : Nat) : LogicOps (FOModDef m) where
  ofIff := @fomodOfIff m
  not := @fomodNot m
  and := @fomodAnd m
  or := @fomodOr m
  ex := @fomodEx m
  exTuple := @fomodExTuple m
  allTuple := @fomodAllTuple m
  comp := fun {_ _} f {_} hP => fomodComp f hP
  fromFO := fun {_ _} h => h.toFOMod m

/-- Converse of `foBit_subset_dlogtimeAC0`: every `DLOGTIME`-uniform `AC⁰` language is in `FO[<, Bit]`. -/
theorem dlogtimeAC0_subset_foBit {L : WordLang} (h : InDlogtimeAC0 L) : InFOBit L := by
  rcases h with ⟨d, k, C, hU, hAC0, hEval⟩
  rcases dlogtimeCircuit_in_logic foLogicOps C hU false none
    (fun n hn g => by have := hAC0 n hn g; cases hk : (C n hn).kind g <;> simp [hk] at this ⊢)
    (fun hm => nomatch hm) (fun _ hmo => nomatch hmo) with ⟨φ, hφ⟩
  refine ⟨φ, fun n hn w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFO w (emptyEnv n) φ <;> cases hl : L n w
  · rfl
  · exact absurd (hiff.mpr ⟨hn, (hEval n hn w).trans hl⟩) (by rw [hv]; decide)
  · rcases hiff.mp hv with ⟨_, hc⟩; rw [hEval n hn w] at hc; exact absurd hc (by rw [hl]; decide)
  · rfl

/-- **BIS (1990) Flagship Theorem 1:** `DLOGTIME`-uniform `AC⁰` equals `FO[<, Bit]`. -/
theorem bis90_dlogtimeAC0_iff_foBit (L : WordLang) : InDlogtimeAC0 L ↔ InFOBit L :=
  ⟨dlogtimeAC0_subset_foBit, foBit_subset_dlogtimeAC0⟩

/-- Converse of `foM_subset_dlogtimeTC0`: every `DLOGTIME`-uniform `TC⁰` language is in `FOM`. -/
theorem dlogtimeTC0_subset_foM {L : WordLang} (h : InDlogtimeTC0 L) : InFOM L := by
  rcases h with ⟨d, k, C, hU, hTC0, hEval⟩
  rcases dlogtimeCircuit_in_logic fomLogicOps C hU true none
    (fun n hn g => by have := hTC0 n hn g; cases hk : (C n hn).kind g <;> simp [hk] at this ⊢)
    (fun _ _ _ hW hE => fom_wired_maj hW hE) (fun _ hmo => nomatch hmo) with ⟨φ, hφ⟩
  refine ⟨φ, fun n hn w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFOM w (emptyEnv n) φ <;> cases hl : L n w
  · rfl
  · exact absurd (hiff.mpr ⟨hn, (hEval n hn w).trans hl⟩) (by rw [hv]; decide)
  · rcases hiff.mp hv with ⟨_, hc⟩; rw [hEval n hn w] at hc; exact absurd hc (by rw [hl]; decide)
  · rfl

/-- **BIS (1990) Flagship Theorem 2 (Threshold):** `DLOGTIME`-uniform `TC⁰` equals `FOM`. -/
theorem bis90_dlogtimeTC0_iff_foM (L : WordLang) : InDlogtimeTC0 L ↔ InFOM L :=
  ⟨dlogtimeTC0_subset_foM, foM_subset_dlogtimeTC0⟩

/-- Converse of `foMod_subset_dlogtimeAC0Mod`: every `DLOGTIME`-uniform `AC⁰[m]` language is in `FO + MOD_m`. -/
theorem dlogtimeAC0Mod_subset_foMod {m : Nat} {L : WordLang} (h : InDlogtimeAC0Mod m L) : InFOMod m L := by
  rcases h with ⟨d, k, C, hU, hMod, hEval⟩
  rcases dlogtimeCircuit_in_logic (fomodLogicOps m) C hU false (some m)
    (fun n hn g => by have := hMod n hn g; cases hk : (C n hn).kind g <;> simp [hk] at this ⊢; exact this.symm)
    (fun hm => nomatch hm)
    (fun m' hmo Wire Eval hW hE => by
      cases hmo; rcases fomodAnd hW hE with ⟨ψ, hψ⟩
      refine ⟨.modQ k ψ, fun n w env => ?_⟩
      simp only [evalFOMod, decide_eq_true_eq]
      have hC : countTuples (n := n) (r := k) (fun h => evalFOMod w (appendEnv env h) ψ) =
          countTuples (n := n) (r := k) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h)) := by
        unfold countTuples; refine countFin_congr _ _ fun x => ?_
        dsimp only; have h1 := hψ n w (appendEnv env (decodeTuple x)); dsimp only at h1
        cases hb1 : evalFOMod w (appendEnv env (decodeTuple x)) ψ <;>
          cases hb2 : (Wire n w (appendEnv env (decodeTuple x)) && Eval n w (appendEnv env (decodeTuple x)))
        · rfl
        · simp only [Bool.and_eq_true] at hb2; exact absurd (h1.mpr hb2) (by rw [hb1]; decide)
        · have ⟨hw, he⟩ := h1.mp hb1; rw [hw, he] at hb2; exact Bool.noConfusion hb2
        · rfl
      rw [hC]) with ⟨φ, hφ⟩
  refine ⟨φ, fun n hn w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFOMod w (emptyEnv n) φ <;> cases hl : L n w
  · rfl
  · exact absurd (hiff.mpr ⟨hn, (hEval n hn w).trans hl⟩) (by rw [hv]; decide)
  · rcases hiff.mp hv with ⟨_, hc⟩; rw [hEval n hn w] at hc; exact absurd hc (by rw [hl]; decide)
  · rfl

/-- **BIS (1990) Flagship Theorem 2 (Modular):** `DLOGTIME`-uniform `AC⁰[m]` equals `FO + MOD_m`. -/
theorem bis90_dlogtimeAC0Mod_iff_foMod (m : Nat) (L : WordLang) : InDlogtimeAC0Mod m L ↔ InFOMod m L :=
  ⟨dlogtimeAC0Mod_subset_foMod, foMod_subset_dlogtimeAC0Mod⟩


/-! ### Section 2c: `PARITY` Definability in `FO + MOD_2` and `FOM` -/

/-- Exact parity language on `BitWord n`: `true` iff an odd number of input bits are `true`. -/
def parityWordLang : WordLang := fun _ w => decide (countFin w % 2 = 1)

private theorem countTuples_one {n : Nat} (P : (Fin 1 → Fin n) → Bool) :
    countTuples (n := n) (r := 1) P = countFin (fun x : Fin n => P (fun _ => x)) := by
  unfold countTuples; rw [countFin_eq_sum, countFin_eq_sum]
  have hCast : ∀ {A B : Nat} (h : A = B) (f : Nat → Bool),
      ((List.finRange A).filter (fun x => f x.val)).length =
      ((List.finRange B).filter (fun x => f x.val)).length := fun h _ => by subst h; rfl
  let fNat : Nat → Bool := fun x => if hx : x < n then P (fun _ => ⟨x, hx⟩) else false
  have h1 : ((List.finRange (n ^ 1)).filter (fun idx => P (decodeTuple idx))).length =
      ((List.finRange (n ^ 1)).filter (fun idx => fNat idx.val)).length := by
    congr 1; refine List.filter_congr fun idx _ => ?_
    have hlt : idx.val < n := Nat.lt_of_lt_of_le idx.isLt (Nat.le_of_eq (Nat.pow_one n))
    simp only [fNat, hlt, ↓reduceDIte]; congr 1; funext i
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi0; apply Fin.ext; unfold decodeTuple decodeTupleVal; simp
  have h2 : ((List.finRange n).filter (fun x => fNat x.val)).length =
      ((List.finRange n).filter (fun x => P (fun _ => x))).length := by
    congr 1; refine List.filter_congr fun x _ => by simp [fNat, x.isLt]
  rw [h1, hCast (Nat.pow_one n) fNat, h2]

/-- `PARITY ∈ FO + MOD_2` via a single unary `MOD_2` quantifier over `input(x)`. -/
theorem parityWordLang_in_foMod2 : InFOMod 2 parityWordLang := by
  refine ⟨.modQ 1 (.input ⟨0, Nat.zero_lt_one⟩), fun n _ w => ?_⟩
  simp only [evalFOMod, parityWordLang, countTuples_one, appendEnv, Nat.not_lt_zero, ↓reduceDIte]
  have := Nat.mod_lt (countFin w) (by decide : 0 < 2)
  cases h : countFin w % 2 <;> simp_all

/-- `PARITY ∈ FOM` (hence `PARITY ∈ DLOGTIME-uniform TC⁰`) via symmetric-difference majority counting. -/
theorem parityWordLang_in_foM : InFOM parityWordLang := by
  let x0 : Fin 2 := ⟨0, by decide⟩; let x1 : Fin 2 := ⟨1, by decide⟩
  have hLtCnt : FOMDef (k := 1) (fun n w env => 2 ≤ n → (env ⟨0, by decide⟩).val < countFin w) := by
    let Wire : (n : Nat) → BitWord n → (Fin (1 + 1) → Fin n) → Bool := fun _ w e =>
      w (e x1) != decide ((e x1).val < (e x0).val)
    let Eval : (n : Nat) → BitWord n → (Fin (1 + 1) → Fin n) → Bool := fun _ w e => w (e x1)
    have hW : FOMDef (fun n w e => Wire n w e = true) :=
      fomOfIff (((FODef.input x1).and (FODef.lt x1 x0).not).or ((FODef.input x1).not.and (FODef.lt x1 x0))).toFOM
        (fun _ w e => by dsimp only [Wire]; cases w (e x1) <;> by_cases h : (e x1).val < (e x0).val <;> simp [h])
    refine fomOfIff (fom_wired_maj (m := 1) (k := 1) hW (FODef.input x1).toFOM) (fun n w env => ?_)
    let c := env ⟨0, by decide⟩
    have hSum : ∀ (l : List (Fin n)), (l.filter (fun x => w x)).length +
        (l.filter (fun x => decide (x.val < c.val) && !(w x))).length =
        (l.filter (fun x => w x && !(decide (x.val < c.val)))).length +
          (l.filter (fun x => decide (x.val < c.val))).length := fun l => by
      induction l with | nil => rfl | cons x xs ih =>
        simp only [List.filter_cons]
        cases w x <;> cases decide (x.val < c.val) <;> simp only [Bool.and_true, Bool.and_false,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hWsp : ∀ (l : List (Fin n)), (l.filter (fun x => w x != decide (x.val < c.val))).length =
        (l.filter (fun x => w x && !(decide (x.val < c.val)))).length +
          (l.filter (fun x => decide (x.val < c.val) && !(w x))).length := fun l => by
      induction l with | nil => rfl | cons x xs ih =>
        simp only [List.filter_cons]
        cases w x <;> cases decide (x.val < c.val) <;> simp only [Bool.and_true, Bool.and_false,
          Bool.not_true, Bool.not_false, Bool.bne_true, Bool.bne_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hEqW : countTuples (n := n) (r := 1) (fun h => Wire n w (appendEnv env h)) =
        countFin (fun x : Fin n => w x != decide (x.val < c.val)) := by
      rw [countTuples_one]; exact countFin_congr _ _ fun x => by simp [Wire, appendEnv, x0, x1, c]
    have hEqT : countTuples (n := n) (r := 1) (fun h => Wire n w (appendEnv env h) && Eval n w (appendEnv env h)) =
        countFin (fun x : Fin n => w x && !(decide (x.val < c.val))) := by
      rw [countTuples_one]; exact countFin_congr _ _ fun x => by
        dsimp only [Wire, Eval, appendEnv, x0, x1, c]; simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.zero_lt_one]
        cases w x <;> cases decide (x.val < c.val) <;> rfl
    have h1 := hSum (List.finRange n); have h2 := hWsp (List.finRange n)
    have hcLt := countFin_lt n c.val (Nat.le_of_lt c.isLt); rw [countFin_eq_sum] at hcLt
    have hCnt : countFin w = ((List.finRange n).filter (fun x => w x)).length := countFin_eq_sum w
    rw [hEqW, hEqT, countFin_eq_sum, countFin_eq_sum]
    constructor <;> intro h hn <;> have := h hn <;> omega
  have hAllOdd : FOMDef (k := 0) (fun n w _ => (∀ x : Fin n, w x = true) ∧ n % 2 = 1) :=
    fomOfIff ((FODef.input (k := 1) ⟨0, by decide⟩).all.and
      ((foMax_def (k := 2) x0).and ((foZero_def (k := 2) x1).and (FODef.bit x0 x1).not)).ex.ex).toFOM
      (fun n w _ => by
        dsimp only; constructor
        · rintro ⟨hall, mx, z, hmx, hz, hnb⟩
          simp only [x0, x1, snocEnv, Nat.zero_lt_one, Nat.lt_irrefl, ↓reduceDIte] at hall hmx hz hnb
          refine ⟨hall, ?_⟩; rw [hz] at hnb; unfold bitPred at hnb; simp at hnb; omega
        · rintro ⟨hall, hodd⟩
          refine ⟨fun x => by simpa [snocEnv] using hall x, ⟨n - 1, by omega⟩, ⟨0, by omega⟩,
            by simp [x0, snocEnv]; omega, by simp [x1, snocEnv], ?_⟩
          simp only [x0, x1, snocEnv, bitPred]; simp; omega)
  have hExOdd : FOMDef (k := 0) (fun n w _ => ∃ c : Fin n, bitPred c.val 0 = true ∧
      (∃ p : Fin n, p.val + 1 = c.val ∧ (2 ≤ n → p.val < countFin w)) ∧ ¬ (2 ≤ n → c.val < countFin w)) := by
    have hBit0 : FODef (k := 1) (fun _ _ e => bitPred (e ⟨0, by decide⟩).val 0 = true) :=
      ((foZero_def (k := 2) x1).and (FODef.bit x0 x1)).ex.ofIff (fun n _ e => by
        dsimp only; constructor
        · rintro ⟨z, hz, hb⟩; simp only [x0, x1, snocEnv] at hz hb; rwa [hz] at hb
        · intro hb; refine ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (e ⟨0, by decide⟩).isLt⟩,
            by simp [x1, snocEnv], by simpa [x0, x1, snocEnv] using hb⟩)
    have hPrev : FOMDef (k := 1) (fun n w e => ∃ p : Fin n,
        p.val + 1 = (e ⟨0, by decide⟩).val ∧ (2 ≤ n → p.val < countFin w)) :=
      fomEx (fomAnd (foSucc_def x1 x0).toFOM (fomComp (fun _ => x1) hLtCnt))
    exact fomEx (fomAnd hBit0.toFOM (fomAnd hPrev (fomNot hLtCnt)))
  refine fomToInFOM (fomOfIff (fomImp foGe2_def.toFOM (fomOr hAllOdd hExOdd)) (fun n w _ => ?_))
  have hLe : countFin w ≤ n := by rw [countFin_eq_sum]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  constructor
  · intro h hn; unfold parityWordLang; rw [decide_eq_true_eq]
    rcases h hn with ⟨hall, hodd⟩ | ⟨c, hc1, ⟨p, hpc, hp⟩, hnc⟩
    · have : countFin w = n := by
        rw [countFin_eq_sum, List.filter_eq_self.mpr (fun x _ => hall x), List.length_finRange]
      omega
    · have h1 := hp hn; have h2 : ¬ (c.val < countFin w) := fun hlt => hnc (fun _ => hlt)
      unfold bitPred at hc1; simp at hc1; omega
  · intro h hn; have hodd : countFin w % 2 = 1 := of_decide_eq_true (h hn)
    by_cases hfull : countFin w = n
    · left; refine ⟨fun x => ?_, by omega⟩
      by_contra hnf; have hnot := countFin_not w
      have hpos : 1 ≤ countFin (fun i => !(w i)) := by
        rw [countFin_eq_sum]; exact List.length_pos_of_mem
          (List.mem_filter.mpr ⟨List.mem_finRange x, by cases hwx : w x <;> simp_all⟩)
      omega
    · right; refine ⟨⟨countFin w, by omega⟩, by unfold bitPred; simp [hodd],
        ⟨⟨countFin w - 1, by omega⟩, by dsimp only; omega, fun _ => by dsimp only; omega⟩,
        fun hlt => by have := hlt hn; dsimp only at this; omega⟩

/-! ## Section 3: BIS (1990) Flagship Theorem 3 — `NC¹` and `S₅` Branching Programs -/

/-- Element of the symmetric group `S₅` packaged as a bijection `Fin 5 → Fin 5` with inverse. -/
structure Perm5 where
  -- Forward permutation on `Fin 5`.
  fn : Fin 5 → Fin 5
  -- Inverse permutation on `Fin 5`.
  invFn : Fin 5 → Fin 5
  -- Left inverse law.
  left_inv : ∀ x, invFn (fn x) = x
  -- Right inverse law.
  right_inv : ∀ x, fn (invFn x) = x

/-- Extensionality for `Perm5`: two permutations are equal iff their forward functions agree. -/
theorem Perm5.ext {p q : Perm5} (h : ∀ x, p.fn x = q.fn x) : p = q := by
  have hfn : p.fn = q.fn := funext h
  have hinv : p.invFn = q.invFn := funext fun y => by
    have := congrArg p.invFn (q.right_inv y); rw [← hfn, p.left_inv] at this; exact this.symm
  cases p; cases q; cases hfn; cases hinv; rfl

/-- Identity permutation in `S₅`. -/
def Perm5.id : Perm5 := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

/-- Group multiplication `(p * q)(x) = p(q(x))` in `S₅`. -/
def Perm5.mul (p q : Perm5) : Perm5 :=
  ⟨fun x => p.fn (q.fn x), fun x => q.invFn (p.invFn x),
    fun x => by simp [p.left_inv, q.left_inv], fun x => by simp [p.right_inv, q.right_inv]⟩

/-- Group inverse in `S₅`. -/
def Perm5.inv (p : Perm5) : Perm5 := ⟨p.invFn, p.fn, p.right_inv, p.left_inv⟩

/-- Group commutator `[a, b] = a · b · a⁻¹ · b⁻¹` in `S₅`. -/
def Perm5.commutator (a b : Perm5) : Perm5 := ((a.mul b).mul a.inv).mul b.inv

/-- Associativity of `S₅` multiplication. -/
theorem Perm5.mul_assoc (a b c : Perm5) : (a.mul b).mul c = a.mul (b.mul c) := Perm5.ext fun _ => rfl
/-- Left identity law in `S₅`. -/
theorem Perm5.id_mul (a : Perm5) : Perm5.id.mul a = a := Perm5.ext fun _ => rfl
/-- Right identity law in `S₅`. -/
theorem Perm5.mul_id (a : Perm5) : a.mul Perm5.id = a := Perm5.ext fun _ => rfl
/-- Left inverse law in `S₅`. -/
theorem Perm5.inv_mul (a : Perm5) : a.inv.mul a = Perm5.id := Perm5.ext fun x => a.left_inv x
/-- Right inverse law in `S₅`. -/
theorem Perm5.mul_inv (a : Perm5) : a.mul a.inv = Perm5.id := Perm5.ext fun x => a.right_inv x

private def mkPerm5 (f g : Fin 5 → Fin 5) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : Perm5 :=
  ⟨f, g, h1, h2⟩

/-- Canonical 5-cycle `(0 1 2 3 4)` in `S₅`. -/
def Perm5.alpha5 : Perm5 :=
  mkPerm5 (fun x => ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
    (fun x => ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩) (by decide) (by decide)

/-- Second 5-cycle `(0 1 3 4 2)` in `S₅` whose commutator with `alpha5` is a 5-cycle. -/
def Perm5.beta5 : Perm5 :=
  mkPerm5 (fun x => match x.val with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 4 | _ => 2)
    (fun x => match x.val with | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | _ => 3) (by decide) (by decide)

/-- Predicate characterizing the 5-cycle conjugacy class in `S₅`. -/
def Perm5.Is5Cycle (p : Perm5) : Prop := ∃ g : Perm5, (g.mul Perm5.alpha5).mul g.inv = p

/-- Every 5-cycle is distinct from the identity permutation. -/
theorem Perm5.Is5Cycle.ne_id {p : Perm5} (hp : p.Is5Cycle) : p ≠ Perm5.id := by
  rcases hp with ⟨g, rfl⟩; intro heq
  have h1 := congrArg (fun q : Perm5 => q.fn (g.fn 0)) heq
  simp only [Perm5.mul, Perm5.inv, Perm5.id, g.left_inv] at h1
  have h2 := congrArg g.invFn h1; simp only [g.left_inv] at h2
  exact absurd h2 (by decide)

/-- The inverse of a 5-cycle is a 5-cycle. -/
theorem Perm5.Is5Cycle.inv {p : Perm5} (hp : p.Is5Cycle) : p.inv.Is5Cycle := by
  let rev : Perm5 := mkPerm5
    (fun x => match x.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1)
    (fun x => match x.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1) (by decide) (by decide)
  have hrev : (rev.mul Perm5.alpha5).mul rev.inv = Perm5.alpha5.inv := Perm5.ext (by decide)
  rcases hp with ⟨g, rfl⟩; refine ⟨g.mul rev, Perm5.ext fun x => ?_⟩
  have h1 := congrArg (fun q : Perm5 => g.fn (q.fn (g.invFn x))) hrev
  simpa [Perm5.mul, Perm5.inv, rev] using h1

/-- Non-solvability witness in `S₅`: `alpha5`, `beta5`, and `[alpha5, beta5]` are all 5-cycles. -/
theorem Perm5.s5_commutator_is5Cycle :
    Perm5.alpha5.Is5Cycle ∧ Perm5.beta5.Is5Cycle ∧ (Perm5.commutator Perm5.alpha5 Perm5.beta5).Is5Cycle := by
  let gB : Perm5 := mkPerm5
    (fun x => match x.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2)
    (fun x => match x.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3) (by decide) (by decide)
  let gC : Perm5 := mkPerm5
    (fun x => match x.val with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | _ => 2)
    (fun x => match x.val with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 3 | _ => 1) (by decide) (by decide)
  exact ⟨⟨Perm5.id, Perm5.ext (by decide)⟩, ⟨gB, Perm5.ext (by decide)⟩, ⟨gC, Perm5.ext (by decide)⟩⟩

/-- Every 5-cycle `σ` in `S₅` is the commutator of two 5-cycles `a, b`. -/
theorem Perm5.exists_5cycle_commutator {σ : Perm5} (hσ : σ.Is5Cycle) :
    ∃ a b : Perm5, a.Is5Cycle ∧ b.Is5Cycle ∧ Perm5.commutator a b = σ := by
  rcases hσ with ⟨g2, rfl⟩
  rcases Perm5.s5_commutator_is5Cycle.2.2 with ⟨g1, h1⟩
  rcases Perm5.s5_commutator_is5Cycle.2.1 with ⟨gb, hb⟩
  let u := g2.mul g1.inv
  refine ⟨(u.mul Perm5.alpha5).mul u.inv, (u.mul Perm5.beta5).mul u.inv,
    ⟨u, rfl⟩, ⟨u.mul gb, Perm5.ext fun x => by
      have := congrArg (fun q : Perm5 => u.fn (q.fn (u.invFn x))) hb
      simpa [Perm5.mul, Perm5.inv] using this⟩, Perm5.ext fun x => ?_⟩
  have hc := congrArg (fun q : Perm5 => g2.fn (g1.invFn (q.fn (g1.fn (g2.invFn x))))) h1
  simp only [Perm5.mul, Perm5.inv, Perm5.commutator, u, g1.left_inv, g1.right_inv, g2.left_inv] at hc ⊢
  exact hc.symm

/-- Single width-5 permutation branching program instruction reading one input bit. -/
structure S5Instruction (n : Nat) where
  -- Input coordinate queried by this instruction.
  var : Fin n
  -- Permutation emitted when `w var = false`.
  onFalse : Perm5
  -- Permutation emitted when `w var = true`.
  onTrue : Perm5

/-- Width-5 permutation branching program (`S₅` word program) over `n`-bit inputs. -/
abbrev S5BranchingProgram (n : Nat) := List (S5Instruction n)

/-- Evaluates an `S₅` branching program on input `w` as the ordered group product. -/
def evalS5BP {n : Nat} (bp : S5BranchingProgram n) (w : BitWord n) : Perm5 :=
  bp.foldl (fun acc ins => acc.mul (if w ins.var then ins.onTrue else ins.onFalse)) Perm5.id

private theorem evalS5BP_foldl_shift {n : Nat} (bp : S5BranchingProgram n) (w : BitWord n) (init : Perm5) :
    bp.foldl (fun acc ins => acc.mul (if w ins.var then ins.onTrue else ins.onFalse)) init =
      init.mul (evalS5BP bp w) := by
  induction bp generalizing init with
  | nil => simp [evalS5BP, Perm5.mul_id]
  | cons ins rest ih =>
      simp only [evalS5BP, List.foldl_cons, Perm5.id_mul] at ih ⊢
      rw [ih, ih (if w ins.var then ins.onTrue else ins.onFalse), Perm5.mul_assoc]

/-- Concatenation of `S₅` branching programs multiplies their evaluated permutations. -/
theorem evalS5BP_append {n : Nat} (bp₁ bp₂ : S5BranchingProgram n) (w : BitWord n) :
    evalS5BP (bp₁ ++ bp₂) w = (evalS5BP bp₁ w).mul (evalS5BP bp₂ w) := by
  unfold evalS5BP; rw [List.foldl_append]; exact evalS5BP_foldl_shift bp₂ w _

private def mulRightS5BP {n : Nat} (hn : 0 < n) (τ : Perm5) : S5BranchingProgram n → S5BranchingProgram n
  | [] => [⟨⟨0, hn⟩, τ, τ⟩]
  | [ins] => [⟨ins.var, ins.onFalse.mul τ, ins.onTrue.mul τ⟩]
  | ins :: rest => ins :: mulRightS5BP hn τ rest

private theorem mulRightS5BP_props {n : Nat} (hn : 0 < n) (τ : Perm5) :
    ∀ (bp : S5BranchingProgram n), 1 ≤ bp.length →
      (mulRightS5BP hn τ bp).length = bp.length ∧
      ∀ w, evalS5BP (mulRightS5BP hn τ bp) w = (evalS5BP bp w).mul τ
  | [], h => absurd h (by simp)
  | [ins], _ => ⟨rfl, fun w => by
      simp only [mulRightS5BP, evalS5BP, List.foldl_cons, List.foldl_nil, Perm5.id_mul]
      cases w ins.var <;> rfl⟩
  | ins :: ins₂ :: rest, _ => by
      have ih := mulRightS5BP_props hn τ (ins₂ :: rest) (Nat.succ_pos _)
      refine ⟨by simp [mulRightS5BP, ih.1], fun w => ?_⟩
      change evalS5BP ([ins] ++ mulRightS5BP hn τ (ins₂ :: rest)) w =
        (evalS5BP ([ins] ++ (ins₂ :: rest)) w).mul τ
      rw [evalS5BP_append, evalS5BP_append, ih.2 w, Perm5.mul_assoc]

/-- **Barrington's Theorem (1989) / BIS90 Theorem 4.1:** every `NC1Circuit` gate at recursion depth
`f` compiles to a width-5 `S₅` branching program of length `1 ≤ L ≤ 4 ^ f` evaluating to `σ` when
the gate outputs `true` and to `Perm5.id` when it outputs `false`. -/
theorem barrington_nc1_to_s5bp {n d k : Nat} (hn : 0 < n) (C : NC1Circuit n d k) :
    ∀ (f : Nat) (g : Fin (n ^ k)) (σ : Perm5), σ.Is5Cycle →
      ∃ bp : S5BranchingProgram n, 1 ≤ bp.length ∧ bp.length ≤ 4 ^ f ∧
        ∀ w : BitWord n, evalS5BP bp w = if C.evalFuel w f g then σ else Perm5.id := by
  intro f; induction f with
  | zero =>
      intro g σ _
      cases hk : C.kind g with
      | constF | or2 =>
          refine ⟨[⟨⟨0, hn⟩, Perm5.id, Perm5.id⟩], Nat.le_refl _, Nat.le_refl _, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
      | constT | neg | and2 =>
          refine ⟨[⟨⟨0, hn⟩, σ, σ⟩], Nat.le_refl _, Nat.le_refl _, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
      | input =>
          refine ⟨[⟨C.inputIdx g, Perm5.id, σ⟩], Nat.le_refl _, Nat.le_refl _, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
  | succ f ih =>
      intro g σ hσ
      have h1le : 1 ≤ 4 ^ (f + 1) := Nat.pow_pos (by decide)
      cases hk : C.kind g with
      | constF =>
          refine ⟨[⟨⟨0, hn⟩, Perm5.id, Perm5.id⟩], Nat.le_refl _, h1le, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
      | constT =>
          refine ⟨[⟨⟨0, hn⟩, σ, σ⟩], Nat.le_refl _, h1le, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
      | input =>
          refine ⟨[⟨C.inputIdx g, Perm5.id, σ⟩], Nat.le_refl _, h1le, fun w => ?_⟩
          simp [NC1Circuit.evalFuel, hk, evalS5BP, Perm5.id_mul]
      | neg =>
          rcases ih (C.leftChild g) σ.inv hσ.inv with ⟨bp, hpos, hle, hev⟩
          have ⟨hml, hme⟩ := mulRightS5BP_props hn σ bp hpos
          refine ⟨mulRightS5BP hn σ bp, by omega, by rw [hml]; exact Nat.le_trans hle (by rw [Nat.pow_succ]; omega),
            fun w => ?_⟩
          rw [hme w, hev w]; simp only [NC1Circuit.evalFuel, hk]
          cases C.evalFuel w f (C.leftChild g) <;> simp [Perm5.inv_mul, Perm5.id_mul]
      | and2 =>
          rcases Perm5.exists_5cycle_commutator hσ with ⟨a, b, ha, hb, hab⟩
          rcases ih (C.leftChild g) a ha with ⟨bp1, hp1, hl1, he1⟩
          rcases ih (C.rightChild g) b hb with ⟨bp2, _, hl2, he2⟩
          rcases ih (C.leftChild g) a.inv ha.inv with ⟨bp3, _, hl3, he3⟩
          rcases ih (C.rightChild g) b.inv hb.inv with ⟨bp4, _, hl4, he4⟩
          refine ⟨bp1 ++ bp2 ++ bp3 ++ bp4, by simp; omega,
            by simp only [List.length_append, Nat.pow_succ]; omega, fun w => ?_⟩
          simp only [evalS5BP_append, he1 w, he2 w, he3 w, he4 w, NC1Circuit.evalFuel, hk]
          cases C.evalFuel w f (C.leftChild g) <;> cases C.evalFuel w f (C.rightChild g) <;>
            simp [Perm5.id_mul, Perm5.mul_id, Perm5.mul_inv, Perm5.commutator] at hab ⊢
          exact hab
      | or2 =>
          rcases Perm5.exists_5cycle_commutator hσ.inv with ⟨a, b, ha, hb, hab⟩
          rcases ih (C.leftChild g) a.inv ha.inv with ⟨bp1, hp1, hl1, he1⟩
          rcases ih (C.rightChild g) b.inv hb.inv with ⟨bp2, hp2, hl2, he2⟩
          rcases ih (C.leftChild g) a ha with ⟨bp3, hp3, hl3, he3⟩
          rcases ih (C.rightChild g) b hb with ⟨bp4, hp4, hl4, he4⟩
          let q1 := mulRightS5BP hn a bp1; let q2 := mulRightS5BP hn b bp2
          let q3 := mulRightS5BP hn a.inv bp3; let q4 := mulRightS5BP hn b.inv bp4
          have ⟨ml1, me1⟩ := mulRightS5BP_props hn a bp1 hp1
          have ⟨ml2, me2⟩ := mulRightS5BP_props hn b bp2 hp2
          have ⟨ml3, me3⟩ := mulRightS5BP_props hn a.inv bp3 hp3
          have ⟨ml4, me4⟩ := mulRightS5BP_props hn b.inv bp4 hp4
          let inner := q1 ++ q2 ++ q3 ++ q4
          have hpos : 1 ≤ inner.length := by simp [inner, q1, ml1]; omega
          have ⟨mlI, meI⟩ := mulRightS5BP_props hn σ inner hpos
          refine ⟨mulRightS5BP hn σ inner, by omega,
            by rw [mlI]; simp only [inner, q1, q2, q3, q4, List.length_append,
              ml1, ml2, ml3, ml4, Nat.pow_succ]; omega, fun w => ?_⟩
          rw [meI w]; simp only [inner, q1, q2, q3, q4, evalS5BP_append, me1, me2, me3, me4, he1 w, he2 w, he3 w, he4 w,
            NC1Circuit.evalFuel, hk]
          cases C.evalFuel w f (C.leftChild g) <;> cases C.evalFuel w f (C.rightChild g) <;>
            simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
              Perm5.id_mul, Perm5.mul_id, Perm5.inv_mul, Perm5.mul_inv]
          · change (Perm5.commutator a b).mul σ = Perm5.id; rw [hab, Perm5.inv_mul]

/-- **BIS (1990) Flagship Theorem 3 (`NC¹` / `S₅` Reduction):** every `DLOGTIME`-uniform `NC¹`
language has `FO[<, Bit]`-definable extended connection language `L_EC(C)` (plus gate-type and
input predicates) and reduces on every length `n ≥ 2` to a polynomial-length (`≤ 4 ^ dFn n`,
`dFn n = O(log n)`) `S₅` branching-program word product. -/
theorem bis90_nc1_reduces_to_s5_word_product {L : WordLang} (h : InDlogtimeNC1 L) :
    ∃ (k pk : Nat) (dFn : Nat → Nat) (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k),
      (∃ c c0, ∀ n, 2 ≤ n → dFn n ≤ c * bitLen n + c0) ∧
      (∀ gk, FOArithDef (fun n args => nc1ConnType C gk n args = true)) ∧
      FOArithDef (fun n args => nc1ConnInput C n args = true) ∧
      FOArithDef (fun n args => extendedConnPath (pk := pk) C n args = true) ∧
      ∀ n (_ : 2 ≤ n) (σ : Perm5), σ.Is5Cycle →
        ∃ bp : S5BranchingProgram n, bp.length ≤ 4 ^ dFn n ∧
          ∀ w : BitWord n, evalS5BP bp w = if L n w then σ else Perm5.id := by
  rcases h with ⟨k, pk, dFn, C, hU, hEval⟩
  refine ⟨k, pk, dFn, C, hU.depth_log,
    fun gk => (foGe2_def.and (dlogtimePredGe2_in_foBit (hU.type_dlogtime gk))).ofIff
      (fun n _ g => by by_cases hn : 2 ≤ n <;> simp [nc1ConnType, hn]),
    (foGe2_def.and (dlogtimePredGe2_in_foBit hU.input_dlogtime)).ofIff
      (fun n _ a => by by_cases hn : 2 ≤ n <;> simp [nc1ConnInput, hn]),
    (foGe2_def.and (dlogtimePredGe2_in_foBit hU.extConn_dlogtime)).ofIff
      (fun n _ a => by by_cases hn : 2 ≤ n <;> simp [extendedConnPath, hn]),
    fun n hn σ hσ => ?_⟩
  rcases barrington_nc1_to_s5bp (by omega) (C n hn) (dFn n) (C n hn).output σ hσ with ⟨bp, _, hle, hev⟩
  exact ⟨bp, hle, fun w => by rw [hev w, ← hEval n hn w]; rfl⟩

end PNP.BIS90AC0FOBitEquivalenceTheorem
